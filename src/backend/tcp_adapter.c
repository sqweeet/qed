/* TCP sockets for std/tcp. A socket never blocks by itself: every call that has
 * to wait does so in `ready`, which knows the deadline of the connection. */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#undef _WIN32_WINNT
#define _WIN32_WINNT 0x0601
#include <winsock2.h>
#include <ws2tcpip.h>
#include <mstcpip.h>
#include <windows.h>
#else
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>
#endif

typedef long long i64;

/* Many connections at once, see waiter/waiter.c. */
typedef struct Waiter Waiter;

/* The order of `NetError` in std/tcp.qed, from 1. */
enum { DONE, TIMEOUT, CLOSED, REFUSED, IN_USE, DENIED, NOT_FOUND, FAILED };

/* ---- What differs between the systems ---- */

#ifdef _WIN32
typedef SOCKET Sock;
#define NO_SOCK INVALID_SOCKET
#define QUIET 0
/* Windows takes one `send` of any size into its own memory at once. Then no
 * deadline would hold, and a slow client could fill that memory. */
#define MOST_SENT (1 << 16)
static int last_error(void) { return WSAGetLastError(); }
static int would_block(int e) { return e == WSAEWOULDBLOCK || e == WSAEINPROGRESS; }
static int interrupted(int e) { return e == WSAEINTR; }
static void shut(Sock s) { closesocket(s); }
static int wait_for(struct pollfd *p, int ms) { return WSAPoll(p, 1, ms); }
static int configure(Sock s) {
    u_long on = 1;
    SetHandleInformation((HANDLE)s, HANDLE_FLAG_INHERIT, 0);
    return ioctlsocket(s, FIONBIO, &on) == 0;
}
static i64 now_ms(void) { return (i64)GetTickCount64(); }
static BOOL CALLBACK begin(PINIT_ONCE once, PVOID arg, PVOID *out) {
    WSADATA data;
    (void)once, (void)arg, (void)out;
    return WSAStartup(MAKEWORD(2, 2), &data) == 0;
}
static int started(void) {
    static INIT_ONCE once = INIT_ONCE_STATIC_INIT;
    return InitOnceExecuteOnce(&once, begin, NULL, NULL) != 0;
}
static int meaning(int e) {
    switch (e) {
    case WSAETIMEDOUT: return TIMEOUT;
    case WSAECONNRESET: case WSAECONNABORTED: case WSAESHUTDOWN: case WSAENOTCONN: return CLOSED;
    case WSAECONNREFUSED: return REFUSED;
    case WSAEADDRINUSE: return IN_USE;
    case WSAEACCES: return DENIED;
    default: return FAILED;
    }
}
#else
typedef int Sock;
#define NO_SOCK (-1)
#define MOST_SENT (1 << 30)
#ifdef MSG_NOSIGNAL
#define QUIET MSG_NOSIGNAL
#else
#define QUIET 0
#endif
static int last_error(void) { return errno; }
static int would_block(int e) { return e == EAGAIN || e == EWOULDBLOCK || e == EINPROGRESS; }
static int interrupted(int e) { return e == EINTR; }
static void shut(Sock s) { close(s); }
static int wait_for(struct pollfd *p, int ms) { return poll(p, 1, ms); }
static int configure(Sock s) {
#ifdef SO_NOSIGPIPE
    int on = 1;
    setsockopt(s, SOL_SOCKET, SO_NOSIGPIPE, &on, sizeof on);
#endif
    int flags = fcntl(s, F_GETFL);
    return flags >= 0 && fcntl(s, F_SETFL, flags | O_NONBLOCK) == 0 && fcntl(s, F_SETFD, FD_CLOEXEC) == 0;
}
static i64 now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (i64)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}
static int started(void) { return 1; }
static int meaning(int e) {
    switch (e) {
    case ETIMEDOUT: return TIMEOUT;
    case ECONNRESET: case EPIPE: case ECONNABORTED: case ENOTCONN: return CLOSED;
    case ECONNREFUSED: return REFUSED;
    case EADDRINUSE: return IN_USE;
    case EACCES: case EPERM: return DENIED;
    default: return FAILED;
    }
}
#endif

/* ---- Common parts ---- */

/* `deadline` is a time of `now_ms`, or 0 for none. Threads may share a
 * connection of a parallel loop, so it is read and written as a whole. */
typedef struct {
    Sock sock;
    i64 deadline;
    const Waiter *home;  /* the last waiter that watched it */
    const struct Layer *layer;
    struct Tls *tls;
} Socket;

/* What comes between a connection and its socket, see tls_adapter.c. Usually
 * nothing. No function waits; `read` and `write` give -WAIT instead. */
typedef struct Layer {
    i64 (*read)(Socket *s, void *to, i64 n);
    i64 (*write)(Socket *s, const void *from, i64 n);
    void (*finish)(Socket *s);
    /* What the last read or write waits for, 0 if a read need not wait. */
    short (*want)(Socket *s, int write);
    void (*close)(Socket *s);
} Layer;

/* Nothing can be done right now. */
enum { WAIT = 100 };

static short want_of(Socket *s, int write) {
    if (s->layer) return s->layer->want(s, write);
    return write ? POLLOUT : POLLIN;
}

/* A time that has run out is over at once: it must not mean "no limit". */
static i64 deadline_after(i64 ms) {
    const i64 most = (i64)1 << 50;
    return now_ms() + (ms < 0 ? 0 : ms > most ? most : ms);
}

/* Data that always arrives in time would never have to wait in `ready`. */
static int is_late(const Socket *s) {
    i64 deadline = __atomic_load_n(&s->deadline, __ATOMIC_RELAXED);
    return deadline && now_ms() >= deadline;
}

/* Waits until the socket can read or write. An error of the socket counts as
 * ready: the call after this one reports it. */
static int ready(Sock sock, short events, i64 deadline) {
    for (;;) {
        i64 left = deadline ? deadline - now_ms() : 1000000;
        if (left < 0) left = 0;
        if (left > 1000000) left = 1000000;
        struct pollfd p = {.fd = sock, .events = events};
        int n = wait_for(&p, (int)left);
        if (n > 0) return DONE;
        if (n < 0 && !interrupted(last_error())) return meaning(last_error());
        if (deadline && now_ms() >= deadline) return TIMEOUT;
    }
}

static Socket *adopt(Sock sock) {
    Socket *s = calloc(1, sizeof *s);
    if (!s || !configure(sock)) {
        free(s);
        shut(sock);
        return NULL;
    }
    s->sock = sock;
    return s;
}

static struct addrinfo *look_up(const char *host, i64 port, int passive, i64 *error) {
    struct addrinfo want = {.ai_socktype = SOCK_STREAM, .ai_family = AF_UNSPEC};
    struct addrinfo *found = NULL;
    char service[16];
    if (!started() || port < 0 || port > 65535) {
        *error = FAILED;
        return NULL;
    }
    snprintf(service, sizeof service, "%d", (int)port);
    if (passive) want.ai_flags = AI_PASSIVE;
    if (getaddrinfo(host && *host ? host : NULL, service, &want, &found) != 0 || !found) {
        *error = NOT_FOUND;
        return NULL;
    }
    return found;
}

/* ---- Listening ---- */

void *qed_tcp_listen(const char *host, i64 port, i64 *error) {
    struct addrinfo *found = look_up(host, port, 1, error);
    Socket *out = NULL;
    for (struct addrinfo *a = found; a && !out; a = a->ai_next) {
        Sock sock = socket(a->ai_family, a->ai_socktype, a->ai_protocol);
        int on = 1;
        if (sock == NO_SOCK) {
            *error = meaning(last_error());
            continue;
        }
#ifdef _WIN32
        /* SO_REUSEADDR would let another program take the port over. */
        setsockopt(sock, SOL_SOCKET, SO_EXCLUSIVEADDRUSE, (const char *)&on, sizeof on);
#else
        setsockopt(sock, SOL_SOCKET, SO_REUSEADDR, &on, sizeof on);
#endif
        if (bind(sock, a->ai_addr, (socklen_t)a->ai_addrlen) != 0 || listen(sock, SOMAXCONN) != 0) {
            *error = meaning(last_error());
            shut(sock);
            continue;
        }
        out = adopt(sock);
        *error = out ? DONE : FAILED;
    }
    if (found) freeaddrinfo(found);
    return out;
}

/* Waits up to `ms`, or forever. */
void *qed_tcp_accept(void *raw, _Bool forever, i64 ms, i64 *error) {
    Socket *listener = raw;
    i64 deadline = forever ? 0 : deadline_after(ms);
    for (;;) {
        Sock sock = accept(listener->sock, NULL, NULL);
        if (sock != NO_SOCK) {
            int on = 1;
            Socket *out = adopt(sock);
            if (out) setsockopt(sock, IPPROTO_TCP, TCP_NODELAY, (const char *)&on, sizeof on);
            *error = out ? DONE : FAILED;
            return out;
        }
        int e = last_error();
        /* The client may be gone again before it is taken. */
        if (interrupted(e) || meaning(e) == CLOSED) continue;
        *error = would_block(e) ? ready(listener->sock, POLLIN, deadline) : meaning(e);
        if (*error != DONE) return NULL;
    }
}

static i64 port_of(const struct sockaddr_storage *a) {
    if (a->ss_family == AF_INET) return ntohs(((const struct sockaddr_in *)a)->sin_port);
    if (a->ss_family == AF_INET6) return ntohs(((const struct sockaddr_in6 *)a)->sin6_port);
    return 0;
}

i64 qed_tcp_port(void *raw) {
    struct sockaddr_storage a;
    socklen_t len = sizeof a;
    if (getsockname(((Socket *)raw)->sock, (struct sockaddr *)&a, &len) != 0) return 0;
    return port_of(&a);
}

/* ---- Connections ---- */

/* Windows asks a closed port of this computer again and again, for two seconds.
 * "localhost" is often ::1 first, where few servers listen: go on at once if
 * there is another address. */
static void ask_once(Sock sock, const struct addrinfo *a) {
#ifdef _WIN32
    if (!a->ai_next || a->ai_family != AF_INET6 || !IN6_IS_ADDR_LOOPBACK(&((struct sockaddr_in6 *)a->ai_addr)->sin6_addr)) return;
    TCP_INITIAL_RTO_PARAMETERS once = {TCP_INITIAL_RTO_UNSPECIFIED_RTT, TCP_INITIAL_RTO_NO_SYN_RETRANSMISSIONS};
    DWORD n = 0;
    WSAIoctl(sock, SIO_TCP_INITIAL_RTO, &once, sizeof once, NULL, 0, &n, NULL, NULL);
#else
    (void)sock, (void)a;
#endif
}

void *qed_tcp_connect(const char *host, i64 port, i64 ms, i64 *error) {
    i64 deadline = deadline_after(ms);
    struct addrinfo *found = look_up(host, port, 0, error);
    Socket *out = NULL;
    for (struct addrinfo *a = found; a && !out; a = a->ai_next) {
        Sock sock = socket(a->ai_family, a->ai_socktype, a->ai_protocol);
        if (sock == NO_SOCK) {
            *error = meaning(last_error());
            continue;
        }
        Socket *s = adopt(sock);
        if (!s) {
            *error = FAILED;
            continue;
        }
        *error = DONE;
        ask_once(sock, a);
        if (connect(sock, a->ai_addr, (socklen_t)a->ai_addrlen) != 0) {
            int e = last_error();
            *error = would_block(e) || interrupted(e) ? ready(sock, POLLOUT, deadline) : meaning(e);
            if (*error == DONE) {
                int failed = 0;
                socklen_t len = sizeof failed;
                getsockopt(sock, SOL_SOCKET, SO_ERROR, (char *)&failed, &len);
                if (failed) *error = meaning(failed);
            }
        }
        if (*error == DONE) {
            int on = 1;
            setsockopt(sock, IPPROTO_TCP, TCP_NODELAY, (const char *)&on, sizeof on);
            out = s;
        } else {
            shut(sock);
            free(s);
        }
    }
    if (found) freeaddrinfo(found);
    return out;
}

/* A time limit for everything that follows, not for a single call: a client
 * that sends one byte at a time cannot stretch it. */
void qed_tcp_deadline(void *raw, _Bool forever, i64 ms) {
    __atomic_store_n(&((Socket *)raw)->deadline, forever ? 0 : deadline_after(ms), __ATOMIC_RELAXED);
}

/* Whether a read would not wait, at the latest after `ms`. */
_Bool qed_tcp_wait(void *raw, i64 ms) {
    Socket *s = raw;
    short want = want_of(s, 0);
    return !want || ready(s->sock, want, deadline_after(ms)) == DONE;
}

/* The number of bytes, 0 at the end, or an error below 0. */
i64 qed_tcp_try_read(void *raw, void *to, i64 n) {
    Socket *s = raw;
    if (n > 1 << 30) n = 1 << 30;
    for (;;) {
        if (is_late(s)) return -TIMEOUT;
        if (s->layer) return s->layer->read(s, to, n);
        i64 got = recv(s->sock, to, (size_t)n, 0);
        if (got >= 0) return got;
        int e = last_error();
        if (!interrupted(e)) return would_block(e) ? -WAIT : -meaning(e);
    }
}

i64 qed_tcp_try_write(void *raw, const void *from, i64 n) {
    Socket *s = raw;
    for (;;) {
        if (is_late(s)) return -TIMEOUT;
        if (s->layer) return s->layer->write(s, from, n);
        i64 sent = send(s->sock, from, (size_t)(n > MOST_SENT ? MOST_SENT : n), QUIET);
        if (sent >= 0) return sent;
        int e = last_error();
        if (!interrupted(e)) return would_block(e) ? -WAIT : -meaning(e);
    }
}

/* Waits until the same call may do more. */
static int again(Socket *s, int write) {
    short want = want_of(s, write);
    return want ? ready(s->sock, want, __atomic_load_n(&s->deadline, __ATOMIC_RELAXED)) : DONE;
}

i64 qed_tcp_read(void *raw, void *to, i64 n) {
    for (;;) {
        i64 got = qed_tcp_try_read(raw, to, n);
        if (got != -WAIT) return got;
        int error = again(raw, 0);
        if (error != DONE) return -error;
    }
}

/* Everything is written, or the result is an error above 0. */
i64 qed_tcp_write(void *raw, const void *from, i64 n) {
    const char *p = from;
    while (n > 0) {
        i64 sent = qed_tcp_try_write(raw, p, n);
        if (sent >= 0) {
            p += sent;
            n -= sent;
            continue;
        }
        int error = sent == -WAIT ? again(raw, 1) : (int)-sent;
        if (error != DONE) return error;
    }
    return DONE;
}

static void finish_socket(Socket *s) {
#ifdef _WIN32
    shutdown(s->sock, SD_SEND);
#else
    shutdown(s->sock, SHUT_WR);
#endif
}

/* Tells the other side that nothing more comes. Reading still works. */
void qed_tcp_finish(void *raw) {
    Socket *s = raw;
    if (s->layer) s->layer->finish(s);
    else finish_socket(s);
}

/* The address of the other side, for a log. The caller frees it. */
char *qed_tcp_peer(void *raw) {
    struct sockaddr_storage a;
    socklen_t len = sizeof a;
    char host[128];
    char *out = calloc(1, 160);
    if (!out) abort();
    if (getpeername(((Socket *)raw)->sock, (struct sockaddr *)&a, &len) != 0) return out;
    if (getnameinfo((struct sockaddr *)&a, len, host, sizeof host, NULL, 0, NI_NUMERICHOST) != 0) return out;
    snprintf(out, 160, a.ss_family == AF_INET6 ? "[%s]:%d" : "%s:%d", host, (int)port_of(&a));
    return out;
}

void qed_tcp_close(void *raw) {
    Socket *s = raw;
    if (!s) return;
    if (s->layer) s->layer->close(s);
    shut(s->sock);
    free(s);
}

/* The object of QED that held a socket. */
void qed_tcp_free(void *object) { free(object); }
