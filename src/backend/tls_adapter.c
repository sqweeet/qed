
/* ---- TLS for std/tls, with OpenSSL ----
 *
 * This text follows tcp_adapter.c and the waiter in one unit. A connection of
 * std/tcp gets a `Layer`, so all that works with a `Conn` works with TLS too. */
#if defined(__has_include)
#if !__has_include(<openssl/ssl.h>)
#error "std/tls needs the headers of OpenSSL"
#endif
#endif
#ifndef _WIN32
#include <arpa/inet.h>
#endif
#include <openssl/err.h>
#include <openssl/ssl.h>
#include <openssl/x509v3.h>
#if OPENSSL_VERSION_NUMBER < 0x30000000L
#error "std/tls needs OpenSSL 3.0 or later"
#endif

/* Threads may share a connection of a parallel loop, and OpenSSL does not allow
 * that. Nobody waits for the network while holding the lock. */
typedef struct Tls {
    SSL *ssl;
    Guard lock;
    short want[2];     /* what the last read and the last write wait for */
    int broken;        /* after a failure nothing may be sent, not even an end */
    int ending;        /* 1: the end has to be sent, 2: it is sent */
} Tls;

static _Thread_local char tls_text[320];

static void say(const char *what, const char *why) {
    snprintf(tls_text, sizeof tls_text, "%s%s%s", what, why ? ": " : "", why ? why : "");
}

/* The oldest error is the cause. */
static void say_error(const char *what) {
    unsigned long e = ERR_get_error();
    say(what, !e ? NULL : ERR_SYSTEM_ERROR(e) ? strerror(ERR_GET_REASON(e)) : ERR_reason_error_string(e));
    ERR_clear_error();
}

/* What went wrong last in this thread. The caller frees it. */
char *qed_tls_problem(void) {
    size_t n = strlen(tls_text) + 1;
    char *out = malloc(n);
    if (!out) abort();
    return memcpy(out, tls_text, n);
}

/* ---- The way to the socket ----
 * The one of OpenSSL uses `write`, and a client that is gone would end the
 * program with SIGPIPE. */

static int bio_done(BIO *b, i64 n, int again) {
    BIO_clear_retry_flags(b);
    if (n >= 0) return (int)n;
    int e = last_error();
    if (would_block(e) || interrupted(e)) BIO_set_flags(b, again | BIO_FLAGS_SHOULD_RETRY);
    return -1;
}

static int bio_write(BIO *b, const char *from, int n) {
    Socket *s = BIO_get_data(b);
    return bio_done(b, send(s->sock, from, (size_t)(n > MOST_SENT ? MOST_SENT : n), QUIET), BIO_FLAGS_WRITE);
}

static int bio_read(BIO *b, char *to, int n) {
    Socket *s = BIO_get_data(b);
    i64 got = recv(s->sock, to, (size_t)n, 0);
    if (got == 0) BIO_set_flags(b, BIO_FLAGS_IN_EOF);
    return bio_done(b, got, BIO_FLAGS_READ);
}

static long bio_ctrl(BIO *b, int what, long n, void *p) {
    (void)n, (void)p;
    if (what == BIO_CTRL_EOF) return BIO_test_flags(b, BIO_FLAGS_IN_EOF) != 0;
    return what == BIO_CTRL_FLUSH || what == BIO_CTRL_DUP || what == BIO_CTRL_PUSH || what == BIO_CTRL_POP;
}

static BIO_METHOD *bio_method;

#ifdef _WIN32
static BOOL CALLBACK make_method(PINIT_ONCE once, PVOID arg, PVOID *out) {
    (void)once, (void)arg, (void)out;
#else
static void make_method(void) {
#endif
    BIO_METHOD *m = BIO_meth_new(BIO_get_new_index() | BIO_TYPE_SOURCE_SINK, "qed");
    if (m && BIO_meth_set_write(m, bio_write) && BIO_meth_set_read(m, bio_read) && BIO_meth_set_ctrl(m, bio_ctrl)) bio_method = m;
#ifdef _WIN32
    return TRUE;
#endif
}

static BIO *bio_of(Socket *s) {
#ifdef _WIN32
    static INIT_ONCE once = INIT_ONCE_STATIC_INIT;
    InitOnceExecuteOnce(&once, make_method, NULL, NULL);
#else
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    pthread_once(&once, make_method);
#endif
    BIO *b = bio_method ? BIO_new(bio_method) : NULL;
    if (!b) return NULL;
    BIO_set_data(b, s);
    BIO_set_init(b, 1);
    return b;
}

/* ---- A connection. The caller of these holds the lock. ---- */

/* An error of OpenSSL as the result of a read or a write. */
static i64 outcome(Tls *t, int result, short *want) {
    switch (SSL_get_error(t->ssl, result)) {
    case SSL_ERROR_WANT_READ: *want = POLLIN; return -WAIT;
    case SSL_ERROR_WANT_WRITE: *want = POLLOUT; return -WAIT;
    case SSL_ERROR_ZERO_RETURN: return 0;
    case SSL_ERROR_SYSCALL: {
        int e = last_error();
        t->broken = 1;
        return e ? -meaning(e) : -CLOSED;
    }
    default:
        t->broken = 1;
        /* An end without the word of the other side: somebody may have cut it. */
        if (ERR_GET_REASON(ERR_peek_error()) == SSL_R_UNEXPECTED_EOF_WHILE_READING) return -CLOSED;
        return -FAILED;
    }
}

static void forget_errors(void) {
    ERR_clear_error();
#ifdef _WIN32
    WSASetLastError(0);
#else
    errno = 0;
#endif
}

/* Sends "nothing more comes". It may have to wait for room. */
static i64 send_end(Tls *t, Socket *s, short *want) {
    if (t->ending != 1) return DONE;
    if (!t->broken && SSL_is_init_finished(t->ssl)) {
        forget_errors();
        int result = SSL_shutdown(t->ssl);
        if (result < 0) {
            int why = SSL_get_error(t->ssl, result);
            if (why == SSL_ERROR_WANT_WRITE) {
                *want = POLLOUT;
                return -WAIT;
            }
            if (why != SSL_ERROR_WANT_READ) t->broken = 1;
        }
    }
    t->ending = 2;
    finish_socket(s);
    return DONE;
}

static i64 tls_read(Socket *s, void *to, i64 n) {
    Tls *t = s->tls;
    size_t got = 0;
    guard_lock(&t->lock);
    i64 out = send_end(t, s, &t->want[0]);
    if (out == DONE) {
        t->want[0] = POLLIN;
        forget_errors();
        int result = t->broken ? 0 : SSL_read_ex(t->ssl, to, (size_t)n, &got);
        out = t->broken ? -CLOSED : result ? (i64)got : outcome(t, result, &t->want[0]);
        ERR_clear_error();
    }
    guard_unlock(&t->lock);
    return out;
}

static i64 tls_write(Socket *s, const void *from, i64 n) {
    Tls *t = s->tls;
    i64 sent = 0, out = 0;
    guard_lock(&t->lock);
    t->want[1] = POLLOUT;
    /* OpenSSL takes one record at a time. */
    while (sent < n && out == 0) {
        size_t took = 0;
        forget_errors();
        if (t->broken || t->ending) out = -CLOSED;
        else if (SSL_write_ex(t->ssl, (const char *)from + sent, (size_t)(n - sent), &took)) sent += (i64)took;
        else if ((out = outcome(t, 0, &t->want[1])) == 0) out = -CLOSED;
    }
    ERR_clear_error();
    guard_unlock(&t->lock);
    /* An error comes again with the next write. */
    return sent ? sent : out;
}

static void tls_finish(Socket *s) {
    Tls *t = s->tls;
    guard_lock(&t->lock);
    if (!t->ending) t->ending = 1;
    send_end(t, s, &t->want[0]);
    guard_unlock(&t->lock);
}

/* What to wait for, or 0 if there are bytes that the system does not know of. */
static short tls_want(Socket *s, int write) {
    Tls *t = s->tls;
    guard_lock(&t->lock);
    short want = !write && t->ending != 1 && SSL_pending(t->ssl) > 0 ? 0 : t->want[write];
    guard_unlock(&t->lock);
    return want;
}

static void tls_close(Socket *s) {
    Tls *t = s->tls;
    short want;
    if (!t->ending) t->ending = 1;
    send_end(t, s, &want);
    SSL_free(t->ssl);
    ERR_clear_error();
    guard_free(&t->lock);
    free(t);
}

static const Layer TLS = {tls_read, tls_write, tls_finish, tls_want, tls_close};

/* ---- Settings ---- */

static SSL_CTX *context(const SSL_METHOD *method) {
    ERR_clear_error();
    SSL_CTX *c = SSL_CTX_new(method);
    if (!c || !SSL_CTX_set_min_proto_version(c, TLS1_2_VERSION)) {
        say_error("cannot start TLS");
        SSL_CTX_free(c);
        return NULL;
    }
    SSL_CTX_set_options(c, SSL_OP_NO_RENEGOTIATION | SSL_OP_NO_COMPRESSION);
    SSL_CTX_set_mode(c, SSL_MODE_ENABLE_PARTIAL_WRITE | SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER | SSL_MODE_RELEASE_BUFFERS);
    /* A table of sessions would only grow. */
    SSL_CTX_set_session_cache_mode(c, SSL_SESS_CACHE_OFF);
    return c;
}

/* Trusts what the system trusts, or only the certificates in `roots`. */
void *qed_tls_client(const char *roots) {
    SSL_CTX *c = context(TLS_client_method());
    if (!c) return NULL;
    int ok;
    if (roots) {
        ok = SSL_CTX_load_verify_file(c, roots);
    } else {
        ok = SSL_CTX_set_default_verify_paths(c);
#ifdef _WIN32
        ok = SSL_CTX_load_verify_store(c, "org.openssl.winstore://");
#endif
    }
    if (!ok) {
        say_error("cannot read the trusted certificates");
        SSL_CTX_free(c);
        return NULL;
    }
    SSL_CTX_set_verify(c, SSL_VERIFY_PEER, NULL);
    return c;
}

/* A key with a password must not make the program ask for it. */
static int no_password(char *to, int n, int write, void *data) {
    (void)to, (void)n, (void)write, (void)data;
    return -1;
}

void *qed_tls_server(const char *chain, const char *key) {
    SSL_CTX *c = context(TLS_server_method());
    if (!c) return NULL;
    /* TLS 1.3 sends tickets after the handshake. A client that only writes never
     * reads them, and closing with unread bytes resets the connection, which
     * throws away what the client sent. */
    SSL_CTX_set_num_tickets(c, 0);
    SSL_CTX_set_default_passwd_cb(c, no_password);
    const char *failed = NULL;
    if (SSL_CTX_use_certificate_chain_file(c, chain) != 1) failed = "cannot read the certificate";
    else if (SSL_CTX_use_PrivateKey_file(c, key, SSL_FILETYPE_PEM) != 1) failed = "cannot read the key";
    else if (SSL_CTX_check_private_key(c) != 1) failed = "the key does not belong to the certificate";
    if (!failed) return c;
    say_error(failed);
    SSL_CTX_free(c);
    return NULL;
}

void qed_tls_keep(void *context) { SSL_CTX_up_ref(context); }
void qed_tls_drop(void *context) { SSL_CTX_free(context); }

/* ---- New connections ---- */

static int is_address(const char *host) {
    unsigned char raw[16];
    return inet_pton(AF_INET, host, raw) == 1 || inet_pton(AF_INET6, host, raw) == 1;
}

/* The certificate has to be for this host. A dot at the end only tells the
 * search for the address that the name is complete. No certificate has it, and
 * a server must not get it (RFC 6066, 3). */
static int expect_host(SSL *ssl, const char *full) {
    X509_VERIFY_PARAM *p = SSL_get0_param(ssl);
    char host[256];
    size_t len = strlen(full);
    if (len > 1 && full[len - 1] == '.') len--;
    if (len >= sizeof host) return 0;
    memcpy(host, full, len);
    host[len] = 0;
    if (is_address(host)) return X509_VERIFY_PARAM_set1_ip_asc(p, host);
    X509_VERIFY_PARAM_set_hostflags(p, X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS);
    return X509_VERIFY_PARAM_set1_host(p, host, 0) && SSL_set_tlsext_host_name(ssl, host);
}

static int wrap(Socket *s, SSL_CTX *c, const char *host) {
    Tls *t = calloc(1, sizeof *t);
    BIO *b = t ? bio_of(s) : NULL;
    if (b) t->ssl = SSL_new(c);
    if (!b || !t->ssl) {
        BIO_free(b);
        free(t);
        return 0;
    }
    SSL_set_bio(t->ssl, b, b);
    if (host) SSL_set_connect_state(t->ssl);
    else SSL_set_accept_state(t->ssl);
    if (host && !expect_host(t->ssl, host)) {
        SSL_free(t->ssl);
        free(t);
        return 0;
    }
    guard_init(&t->lock);
    t->want[0] = POLLIN;
    t->want[1] = POLLOUT;
    s->tls = t;
    s->layer = &TLS;
    return 1;
}

/* The handshake happens with the first read or write, so that a slow client
 * cannot hold the thread that accepts. */
_Bool qed_tls_accept(void *context, void *conn) {
    Socket *s = conn;
    ERR_clear_error();
    if (s->layer) say("the connection has TLS already", NULL);
    else if (wrap(s, context, NULL)) return 1;
    else say_error("cannot start TLS");
    return 0;
}

static int shake(Socket *s, i64 deadline) {
    Tls *t = s->tls;
    for (;;) {
        forget_errors();
        int result = SSL_connect(t->ssl);
        if (result == 1) return 1;
        short want = 0;
        i64 error = outcome(t, result, &want);
        if (error == -WAIT) {
            int waited = ready(s->sock, want, deadline);
            if (waited == DONE) continue;
            say(waited == TIMEOUT ? "timeout" : "the connection failed", NULL);
            t->broken = 1;
            return 0;
        }
        t->broken = 1;
        long verdict = SSL_get_verify_result(t->ssl);
        if (verdict != X509_V_OK) say("the certificate is not trusted", X509_verify_cert_error_string(verdict));
        else if (error == -FAILED) say_error("the handshake failed");
        else say("the server closed the connection", NULL);
        return 0;
    }
}

void *qed_tls_connect(void *context, const char *host, i64 port, i64 ms) {
    i64 error = DONE;
    ERR_clear_error();
    /* A dot in front would accept every name below it. */
    if (!host || !*host || *host == '.') {
        say("this is no host name", NULL);
        return NULL;
    }
    i64 deadline = deadline_after(ms);
    Socket *s = qed_tcp_connect(host, port, ms, &error);
    if (!s) {
        say(error == TIMEOUT ? "timeout" : error == REFUSED ? "nobody listens there" : error == NOT_FOUND ? "no such host" : "cannot connect", NULL);
        return NULL;
    }
    if (!wrap(s, context, host)) say_error("cannot start TLS");
    else if (shake(s, deadline)) return s;
    qed_tcp_close(s);
    return NULL;
}
