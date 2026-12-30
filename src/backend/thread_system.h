/* What differs between the systems, for std/thread. */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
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

static inline void qed_say(const char *m);

static __attribute__((noreturn, cold)) void die(const char *why) {
    char text[200];
    snprintf(text, sizeof text, "RUNTIME CONTRACT VIOLATION: %s\n", why);
    qed_say(text);
    exit(1);
}

static void *zeroed(size_t size) {
    void *p = calloc(1, size);
    if (!p) die("allocation failed");
    return p;
}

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
    if (WaitForSingleObject(h, INFINITE) != WAIT_OBJECT_0) die("cannot join a thread");
    CloseHandle(h);
}
static void let_go(Handle h) { CloseHandle(h); }
static void lock_init(Lock *l) { InitializeSRWLock(l); }
static void lock_free(Lock *l) { (void)l; }
static void lock(Lock *l) { AcquireSRWLockExclusive(l); }
static int try_lock(Lock *l) { return TryAcquireSRWLockExclusive(l); }
static void unlock(Lock *l) { ReleaseSRWLockExclusive(l); }
static void cond_init(Cond *c) { InitializeConditionVariable(c); }
static void cond_free(Cond *c) { (void)c; }
static void cond_wait(Cond *c, Lock *l) { SleepConditionVariableSRW(c, l, INFINITE, 0); }
static void wake_one(Cond *c) { WakeConditionVariable(c); }
static void wake_all(Cond *c) { WakeAllConditionVariable(c); }
#define GLOBAL_LOCK SRWLOCK_INIT

/* `__thread` of MinGW would need another library. */
static DWORD volatile slot = TLS_OUT_OF_INDEXES;
static DWORD slot_index(void) {
    DWORD at = __atomic_load_n(&slot, __ATOMIC_ACQUIRE);
    if (at != TLS_OUT_OF_INDEXES) return at;
    DWORD made = TlsAlloc(), none = TLS_OUT_OF_INDEXES;
    if (made == TLS_OUT_OF_INDEXES) die("allocation failed");
    if (__atomic_compare_exchange_n(&slot, &none, made, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) return made;
    TlsFree(made);
    return none;
}
static void *thread_value(void) { return TlsGetValue(slot_index()); }
static void set_thread_value(void *p) { TlsSetValue(slot_index(), p); }

/* Without a frame, `longjmp` restores the registers and unwinds nothing: the
 * assembly of QED has no tables for that. */
#define MARK_HERE(home) _setjmp(home, NULL)
#define GO_BACK(home) longjmp(home, 1)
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
    if (pthread_join(h, NULL)) die("cannot join a thread");
}
static void let_go(Handle h) { pthread_detach(h); }
static void lock_init(Lock *l) { if (pthread_mutex_init(l, NULL)) die("cannot create a lock"); }
static void lock_free(Lock *l) { pthread_mutex_destroy(l); }
static void lock(Lock *l) { pthread_mutex_lock(l); }
static int try_lock(Lock *l) { return pthread_mutex_trylock(l) == 0; }
static void unlock(Lock *l) { pthread_mutex_unlock(l); }
static void cond_init(Cond *c) { if (pthread_cond_init(c, NULL)) die("cannot create a lock"); }
static void cond_free(Cond *c) { pthread_cond_destroy(c); }
static void cond_wait(Cond *c, Lock *l) { pthread_cond_wait(c, l); }
static void wake_one(Cond *c) { pthread_cond_signal(c); }
static void wake_all(Cond *c) { pthread_cond_broadcast(c); }
#define GLOBAL_LOCK PTHREAD_MUTEX_INITIALIZER

static __thread void *thread_slot;
static void *thread_value(void) { return thread_slot; }
static void set_thread_value(void *p) { thread_slot = p; }

#define MARK_HERE(home) _setjmp(home)
#define GO_BACK(home) _longjmp(home, 1)
#endif
