/* Allocation shared by generated C and the runtime. */
typedef long long i64;
typedef unsigned long long u64;
typedef struct { void *p; i64 n; } Sl; /* slice header */

#define QLIKELY(c) __builtin_expect(!!(c), 1)

#ifdef QED_CONTAINED
/* The program can go on after the work that failed, see std/thread `attempt`. */
__attribute__((noreturn)) void qed_thread_fail(const char *m);
#endif
/* `m` is NULL if the message is already out. */
static __attribute__((noinline, cold, noreturn)) void qed_die(const char *m) {
#ifdef QED_CONTAINED
    qed_thread_fail(m);
#else
    if (m) printf("%s", m);
    exit(1);
#endif
}
static inline void *qed_calloc(u64 n, u64 size) {
    void *p = calloc(n, size);
    if (!QLIKELY(p != 0)) qed_die("RUNTIME CONTRACT VIOLATION: allocation failed\n");
    return p;
}
/* Storage that the caller fills completely. */
static inline void *qed_malloc(u64 size) {
    void *p = malloc(size);
    if (!QLIKELY(p != 0)) qed_die("RUNTIME CONTRACT VIOLATION: allocation failed\n");
    return p;
}

/* Bump arena: { prev, cursor, capacity } header, then zeroed payload. */
typedef struct Arena { struct Arena *prev; i64 cur, cap; } Arena;
static __attribute__((noinline)) void *qed_arena_grow(void **slot, i64 size) {
    i64 want = size + 24;
    Arena *a = qed_calloc(1, want > 65536 ? want : 65536);
    a->prev = *slot;
    a->cur = want;
    a->cap = want > 65536 ? want : 65536;
    *slot = a;
    return (char *)a + 24;
}
static inline __attribute__((malloc)) void *qed_arena_alloc(void **slot, i64 bytes) {
    if (!QLIKELY((u64)bytes <= 0x7fffffffffffffffULL - 31))
        qed_die("RUNTIME CONTRACT VIOLATION: allocation size overflow\n");
    i64 size = ((bytes < 8 ? 8 : bytes) + 7) & -8;
    Arena *a = *slot;
    if (QLIKELY(a != 0) && QLIKELY((u64)(a->cur + size) <= (u64)a->cap)) {
        void *p = (char *)a + a->cur;
        a->cur += size;
        return p;
    }
    return qed_arena_grow(slot, size);
}
