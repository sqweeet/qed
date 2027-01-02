/* Threads, locks, atomic numbers and channels for std/thread. Objects are
 * counted: every handle holds one reference, a guard holds one as well. */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0601
#endif
#include <windows.h>
#else
#include <errno.h>
#include <pthread.h>
#include <unistd.h>
#ifdef __linux__
#include <sched.h>
#endif
#endif

typedef long long i64;
typedef void (*Entry)(void *);

/* A thread gets what the main thread usually has: macOS would give 512 KB. */
#define STACK_BYTES ((size_t)8 << 20)

static __attribute__((noreturn, cold)) void die(const char *why) {
    printf("RUNTIME CONTRACT VIOLATION: %s\n", why);
    exit(1);
}

static void *zeroed(size_t size) {
    void *p = calloc(1, size);
    if (!p) die("allocation failed");
    return p;
}

/* ---- What differs between the systems ---- */

#ifdef _WIN32
typedef SRWLOCK Lock;
typedef CONDITION_VARIABLE Cond;
typedef HANDLE Handle;
typedef struct { Entry entry; void *arg; } Start;

static DWORD WINAPI trampoline(LPVOID raw) {
    Start start = *(Start *)raw;
    free(raw);
    start.entry(start.arg);
    return 0;
}
static int spawn(Handle *out, Entry entry, void *arg) {
    Start *start = zeroed(sizeof *start);
    start->entry = entry;
    start->arg = arg;
    *out = CreateThread(NULL, STACK_BYTES, trampoline, start, STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
    if (*out) return 1;
    free(start);
    return 0;
}
static void await(Handle h) {
    if (GetThreadId(h) == GetCurrentThreadId()) die("a thread cannot join itself");
    if (WaitForSingleObject(h, INFINITE) != WAIT_OBJECT_0) die("cannot join a thread");
    CloseHandle(h);
}
static void let_go(Handle h) { CloseHandle(h); }
static void lock_init(Lock *l) { InitializeSRWLock(l); }
static void lock_free(Lock *l) { (void)l; }
static void lock(Lock *l) { AcquireSRWLockExclusive(l); }
static void unlock(Lock *l) { ReleaseSRWLockExclusive(l); }
static void cond_init(Cond *c) { InitializeConditionVariable(c); }
static void cond_free(Cond *c) { (void)c; }
static void cond_wait(Cond *c, Lock *l) { SleepConditionVariableSRW(c, l, INFINITE, 0); }
static void wake_one(Cond *c) { WakeConditionVariable(c); }
static void wake_all(Cond *c) { WakeAllConditionVariable(c); }
#else
typedef pthread_mutex_t Lock;
typedef pthread_cond_t Cond;
typedef pthread_t Handle;
typedef struct { Entry entry; void *arg; } Start;

static void *trampoline(void *raw) {
    Start start = *(Start *)raw;
    free(raw);
    start.entry(start.arg);
    return NULL;
}
static int spawn(Handle *out, Entry entry, void *arg) {
    Start *start = zeroed(sizeof *start);
    start->entry = entry;
    start->arg = arg;
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) == 0) {
        pthread_attr_setstacksize(&attr, STACK_BYTES);
        int failed = pthread_create(out, &attr, trampoline, start);
        pthread_attr_destroy(&attr);
        if (!failed) return 1;
    }
    free(start);
    return 0;
}
static void await(Handle h) {
    if (pthread_equal(h, pthread_self())) die("a thread cannot join itself");
    if (pthread_join(h, NULL)) die("cannot join a thread");
}
static void let_go(Handle h) { pthread_detach(h); }
static void lock_init(Lock *l) { if (pthread_mutex_init(l, NULL)) die("cannot create a lock"); }
static void lock_free(Lock *l) { pthread_mutex_destroy(l); }
static void lock(Lock *l) { pthread_mutex_lock(l); }
static void unlock(Lock *l) { pthread_mutex_unlock(l); }
static void cond_init(Cond *c) { if (pthread_cond_init(c, NULL)) die("cannot create a lock"); }
static void cond_free(Cond *c) { pthread_cond_destroy(c); }
static void cond_wait(Cond *c, Lock *l) { pthread_cond_wait(c, l); }
static void wake_one(Cond *c) { pthread_cond_signal(c); }
static void wake_all(Cond *c) { pthread_cond_broadcast(c); }
#endif

/* A value of its own, not NULL, for every thread that is alive. */
static void *self(void) {
#ifdef _WIN32
    return (void *)(uintptr_t)GetCurrentThreadId();
#else
    static __thread char here;
    return &here;
#endif
}

i64 qed_thread_cpus(void) {
#ifdef _WIN32
    SYSTEM_INFO info;
    GetSystemInfo(&info);
    long n = (long)info.dwNumberOfProcessors;
#else
    long n = 0;
#ifdef __linux__
    /* What this process may use, not what the machine has. */
    cpu_set_t set;
    if (sched_getaffinity(0, sizeof set, &set) == 0) n = CPU_COUNT(&set);
#endif
    if (n < 1) n = sysconf(_SC_NPROCESSORS_ONLN);
#endif
    return n < 1 ? 1 : n;
}

/* ---- References ---- */

/* The first field of every shared object. */
typedef struct { i64 refs; } Shared;

void qed_thread_keep(void *raw) {
    __atomic_add_fetch(&((Shared *)raw)->refs, 1, __ATOMIC_RELAXED);
}
/* Was this the last reference? */
static int last(void *raw) {
    return __atomic_sub_fetch(&((Shared *)raw)->refs, 1, __ATOMIC_ACQ_REL) == 0;
}
void qed_thread_free(void *raw) { free(raw); }

/* ---- Threads ---- */

enum { RUNNING, FINISHED, DETACHED };
typedef struct { Handle handle; void *result; int state; } Thread;

void *qed_thread_new(void) { return zeroed(sizeof(Thread)); }
void qed_thread_start(void *raw, Entry entry, void *job) {
    Thread *t = raw;
    if (!spawn(&t->handle, entry, job)) die("cannot start a thread");
}
/* The thread is done. False if nobody can ask for the result any more. */
_Bool qed_thread_finish(void *raw, void *result) {
    Thread *t = raw;
    t->result = result;
    if (__atomic_exchange_n(&t->state, FINISHED, __ATOMIC_ACQ_REL) != DETACHED) return 1;
    free(t);
    return 0;
}
void *qed_thread_join(void *raw) {
    Thread *t = raw;
    await(t->handle);
    void *result = t->result;
    free(t);
    return result;
}
/* The handle goes away. Returns the result if the thread left one. */
void *qed_thread_detach(void *raw) {
    Thread *t = raw;
    let_go(t->handle);
    if (__atomic_exchange_n(&t->state, DETACHED, __ATOMIC_ACQ_REL) != FINISHED) return NULL;
    void *result = t->result;
    free(t);
    return result;
}

/* ---- Mutex ---- */

typedef struct { Shared shared; Lock lock; void *owner; void *guard; } Mutex;

void *qed_mutex_new(void) {
    Mutex *m = zeroed(sizeof *m);
    m->shared.refs = 1;
    lock_init(&m->lock);
    return m;
}
/* The place of the guard, for its creation and its end. */
void *qed_mutex_place(void *raw) { return &((Mutex *)raw)->guard; }
void *qed_mutex_lock(void *raw) {
    Mutex *m = raw;
    /* Before the owner is read: the first call may give this thread the value
     * of a thread that has just ended, and the owner read earlier could still
     * be that thread. After it only this thread stores the value, so a stale
     * read is harmless. */
    void *me = self();
    if (__atomic_load_n(&m->owner, __ATOMIC_RELAXED) == me)
        die("this thread already holds the lock of the Mutex");
    lock(&m->lock);
    __atomic_store_n(&m->owner, me, __ATOMIC_RELAXED);
    qed_thread_keep(m);
    return &m->guard;
}
void qed_mutex_unlock(void *raw) {
    Mutex *m = raw;
    __atomic_store_n(&m->owner, NULL, __ATOMIC_RELAXED);
    unlock(&m->lock);
}
_Bool qed_mutex_leave(void *raw) { return last(raw); }
void qed_mutex_free(void *raw) {
    Mutex *m = raw;
    lock_free(&m->lock);
    free(m->guard);
    free(m);
}

/* ---- Atomic numbers ---- */

typedef struct { Shared shared; i64 value; } Atomic;

void *qed_atomic_new(i64 value) {
    Atomic *a = zeroed(sizeof *a);
    a->shared.refs = 1;
    a->value = value;
    return a;
}
void qed_atomic_leave(void *a) { if (last(a)) free(a); }
i64 qed_atomic_load(void *a) { return __atomic_load_n(&((Atomic *)a)->value, __ATOMIC_SEQ_CST); }
void qed_atomic_store(void *a, i64 n) { __atomic_store_n(&((Atomic *)a)->value, n, __ATOMIC_SEQ_CST); }
i64 qed_atomic_add(void *a, i64 n) { return __atomic_add_fetch(&((Atomic *)a)->value, n, __ATOMIC_SEQ_CST); }
i64 qed_atomic_swap(void *a, i64 n) { return __atomic_exchange_n(&((Atomic *)a)->value, n, __ATOMIC_SEQ_CST); }
_Bool qed_atomic_replace(void *a, i64 old, i64 n) {
    return __atomic_compare_exchange_n(&((Atomic *)a)->value, &old, n, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
}

/* ---- Channels: a ring of `cap` elements that QED code reads and writes ---- */

typedef struct {
    Shared shared;
    Lock lock;
    Cond filled, emptied;
    void *data;
    i64 cap, len, first, readers, writers;
    int closed;
} Channel;

void *qed_channel_new(i64 cap) {
    Channel *c = zeroed(sizeof *c);
    c->shared.refs = 1;
    c->cap = cap;
    lock_init(&c->lock);
    cond_init(&c->filled);
    cond_init(&c->emptied);
    return c;
}
void *qed_channel_place(void *raw) { return &((Channel *)raw)->data; }
/* Waits for room and returns the cell to fill, with the lock held. -1: closed. */
i64 qed_channel_put(void *raw) {
    Channel *c = raw;
    lock(&c->lock);
    while (!c->closed && c->len == c->cap) {
        c->writers++;
        cond_wait(&c->emptied, &c->lock);
        c->writers--;
    }
    if (c->closed) {
        unlock(&c->lock);
        return -1;
    }
    i64 at = c->first + c->len;
    return at >= c->cap ? at - c->cap : at;
}
void qed_channel_filled(void *raw) {
    Channel *c = raw;
    c->len++;
    int wake = c->readers > 0;
    unlock(&c->lock);
    if (wake) wake_one(&c->filled);
}
/* The cell to empty, with the lock held. -1: nothing there (and never will be,
 * if the caller waits). */
i64 qed_channel_take(void *raw, _Bool wait) {
    Channel *c = raw;
    lock(&c->lock);
    while (wait && !c->closed && c->len == 0) {
        c->readers++;
        cond_wait(&c->filled, &c->lock);
        c->readers--;
    }
    if (c->len == 0) {
        unlock(&c->lock);
        return -1;
    }
    return c->first;
}
void qed_channel_emptied(void *raw) {
    Channel *c = raw;
    if (++c->first == c->cap) c->first = 0;
    c->len--;
    int wake = c->writers > 0;
    unlock(&c->lock);
    if (wake) wake_one(&c->emptied);
}
void qed_channel_close(void *raw) {
    Channel *c = raw;
    lock(&c->lock);
    c->closed = 1;
    unlock(&c->lock);
    wake_all(&c->filled);
    wake_all(&c->emptied);
}
i64 qed_channel_len(void *raw) {
    Channel *c = raw;
    lock(&c->lock);
    i64 n = c->len;
    unlock(&c->lock);
    return n;
}
_Bool qed_channel_leave(void *raw) { return last(raw); }
void qed_channel_free(void *raw) {
    Channel *c = raw;
    lock_free(&c->lock);
    cond_free(&c->filled);
    cond_free(&c->emptied);
    free(c);
}

/* ---- Parallel loops: threads take ranges until none are left ---- */

typedef struct { Entry entry; void *job; i64 next, count, step; } Loop;

static void run_loop(void *raw) {
    Loop *loop = raw;
    loop->entry(loop);
}
/* Runs `entry` on up to `cpus` threads and waits for all of them. */
void qed_parallel_run(Entry entry, void *job, i64 count) {
    if (count <= 0) return;
    i64 threads = qed_thread_cpus();
    if (threads > 64) threads = 64;
    if (threads > count) threads = count;
    Loop loop = {entry, job, 0, count, count / (threads * 8)};
    if (loop.step < 1) loop.step = 1;
    Handle started[64];
    i64 n = 0;
    /* This thread works too. Fewer threads do the same work. */
    while (n + 1 < threads && spawn(&started[n], run_loop, &loop)) n++;
    entry(&loop);
    while (n > 0) await(started[--n]);
}
void *qed_parallel_job(void *raw) { return ((Loop *)raw)->job; }
/* The start of the next range, or -1. */
i64 qed_parallel_next(void *raw) {
    Loop *loop = raw;
    i64 at = __atomic_load_n(&loop->next, __ATOMIC_RELAXED);
    do {
        if (at >= loop->count) return -1;
    } while (!__atomic_compare_exchange_n(&loop->next, &at, at + (loop->count - at < loop->step ? loop->count - at : loop->step),
                                          1, __ATOMIC_RELAXED, __ATOMIC_RELAXED));
    return at;
}
i64 qed_parallel_end(void *raw, i64 start) {
    Loop *loop = raw;
    return loop->count - start < loop->step ? loop->count : start + loop->step;
}
