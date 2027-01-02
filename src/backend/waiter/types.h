
/* Which engine: a test may ask for POLL_ENGINE on any system. */
#if !defined(POLL_ENGINE) && !defined(__linux__) && !defined(__APPLE__)
#define POLL_ENGINE
#endif
#include <limits.h>
#ifndef _WIN32
#include <pthread.h>
#include <sys/resource.h>
#endif
#if defined(POLL_ENGINE)
#elif defined(__linux__)
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/timerfd.h>
#else
#include <sys/event.h>
#endif

/* ---- Waiting for many connections at once ----
 *
 * A waiter keeps connections that nobody works on and hands each of them to one
 * thread when it can go on or its deadline is over. `Engine` is what the system
 * offers for that, see epoll.h, kqueue.h and poll.h.
 *
 * An engine reports the ticket of a slot and never a pointer: when the report
 * arrives, another thread may have taken the connection already and closed it.
 * A ticket that fits no slot any more is ignored. */

/* The order of `Event` in std/tcp.qed. */
enum { READY, TIMED_OUT, STOPPED };

typedef uint64_t Ticket;

/* What an engine reports besides tickets. A ticket is never this small. */
enum { NOTHING, TIMER, STOP };

#define NEVER INT64_MAX

typedef struct {
    void *item;          /* NULL: the slot is free */
    i64 deadline;
    int heap;            /* the place in `heap`, or -1 without a deadline */
    int next_free;
    Sock sock;
    uint32_t round;      /* changes with every use of the slot */
    char write;
    char filled;         /* a read has something at once */
} Slot;

static __attribute__((noreturn, cold)) void waiter_fails(const char *why) {
    char text[200];
    snprintf(text, sizeof text, "RUNTIME CONTRACT VIOLATION: %s\n", why);
    qed_say(text);
    exit(1);
}

/* ---- Locks ---- */

#ifdef _WIN32
typedef SRWLOCK Guard;
typedef CONDITION_VARIABLE Signal;
static void guard_init(Guard *g) { InitializeSRWLock(g); }
static void guard_free(Guard *g) { (void)g; }
static void guard_lock(Guard *g) { AcquireSRWLockExclusive(g); }
static void guard_unlock(Guard *g) { ReleaseSRWLockExclusive(g); }
#else
typedef pthread_mutex_t Guard;
static void guard_init(Guard *g) { if (pthread_mutex_init(g, NULL)) waiter_fails("cannot create a lock"); }
static void guard_free(Guard *g) { pthread_mutex_destroy(g); }
static void guard_lock(Guard *g) { pthread_mutex_lock(g); }
static void guard_unlock(Guard *g) { pthread_mutex_unlock(g); }
#endif

/* Milliseconds for a system call: -1 waits forever. */
static int time_left(i64 end) {
    if (end == NEVER) return -1;
    i64 left = end - now_ms();
    return left < 0 ? 0 : left > 1000000 ? 1000000 : (int)left;
}

/* ---- The waiter ---- */

#if defined(POLL_ENGINE)
#ifndef _WIN32
typedef pthread_cond_t Signal;
#endif
typedef struct {
    Signal found;            /* there is something in `ready`, or nobody looks */
    Ticket *ready;           /* a ring */
    int ready_cap, ready_at, ready_len;
    struct pollfd *polled;   /* belong to the thread that looks */
    Ticket *tickets;
    int polled_cap;
    int looking, called;
    i64 timer;
    Sock bell;               /* a datagram to itself ends the look */
} Engine;
#elif defined(__linux__)
typedef struct { int poll, timer, stop; } Engine;
#else
typedef struct { int queue; } Engine;
#endif

struct Waiter {
    i64 refs;
    Guard lock;
    Slot *slots;
    int cap, free, parked;
    int *heap;           /* slots by deadline, the earliest first */
    int heap_len;
    i64 armed;           /* the engine reports TIMER at this time */
    int stopped;
    int swept;           /* after the end: where to look for the next one */
    Engine engine;
};

static Ticket ticket_of(const Waiter *w, int slot) {
    return (Ticket)w->slots[slot].round << 32 | (uint32_t)slot;
}
