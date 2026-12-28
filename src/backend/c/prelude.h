/* QED C runtime prelude. No system headers: nothing can clash with user externs. */
typedef long long i64;
typedef unsigned long long u64;
typedef unsigned char u8;
typedef _Bool qbool;
typedef __SIZE_TYPE__ qsize;
/* Slice header. `len` is an lp64 `long`, a different TBAA class than i64 elements. */
typedef struct { void *p; i64 n; } Sl;


#define QLIKELY(c) __builtin_expect(!!(c), 1)
#define QSTR2(x) #x
#define QSTR(x) QSTR2(x)
#define QSYM(name) __asm__(QSTR(__USER_LABEL_PREFIX__) name)

int printf(const char *, ...);
int snprintf(char *, qsize, const char *, ...);
int putchar(int);
void *calloc(qsize, qsize);
void free(void *);
void *memcpy(void *, const void *, qsize);
qsize strlen(const char *);
int strcmp(const char *, const char *);
__attribute__((noreturn)) void exit(int);

static __attribute__((noinline, cold, noreturn)) void qed_die(const char *m) {
    printf("%s", m);
    exit(1);
}

static inline i64 qed_div(i64 a, i64 b) { return b == -1 ? (i64)(0 - (u64)a) : a / b; }
static inline i64 qed_mod(i64 a, i64 b) { return b == -1 ? 0 : a % b; }
static inline i64 qed_shl(i64 a, i64 b) { return (i64)((u64)a << (b & 63)); }
static inline i64 qed_shr(i64 a, i64 b) { return a >> (b & 63); }
static inline i64 qed_f2i(double x) {
#ifdef QED_SAT_F2I /* clang -fno-strict-float-cast-overflow: saturating, NaN -> 0 */
    return (i64)x;
#else
    return x >= 0x1p63 ? 0x7fffffffffffffffLL : x >= -0x1p63 ? (i64)x : x != x ? 0 : -0x7fffffffffffffffLL - 1;
#endif
}

static inline void *qed_calloc(u64 n, u64 size) {
    void *p = calloc(n, size);
    if (!QLIKELY(p != 0)) qed_die("RUNTIME CONTRACT VIOLATION: allocation failed\n");
    return p;
}
static inline void *qed_alloc(i64 n, i64 stride) {
    if (!QLIKELY((u64)n <= (u64)(0x7fffffffffffffffLL / stride)))
        qed_die("RUNTIME CONTRACT VIOLATION: allocation size overflow\n");
    return qed_calloc(n ? n : 1, stride);
}
static inline void qed_slice_free(Sl *s) {
    if (s) { free(s->p); free(s); }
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
static inline void *qed_arena_array(void **slot, i64 n, i64 stride) {
    if (!QLIKELY((u64)n <= (u64)(0x7fffffffffffffffLL / stride)))
        qed_die("RUNTIME CONTRACT VIOLATION: allocation size overflow\n");
    return qed_arena_alloc(slot, n * stride);
}
static __attribute__((noinline)) void qed_arena_destroy(void *chunk) {
    for (Arena *a = chunk; a;) { Arena *prev = a->prev; free(a); a = prev; }
}

static __attribute__((noinline)) void *qed_join(void **slot, i64 k, const char *const *p, const i64 *n) {
    u64 total = 1;
    for (i64 i = 0; i < k; i++) {
        total += (u64)n[i];
        if ((i64)total < 0) qed_die("RUNTIME CONTRACT VIOLATION: allocation size overflow\n");
    }
    char *r = slot ? qed_arena_alloc(slot, total) : qed_calloc(1, total), *w = r;
    for (i64 i = 0; i < k; i++) { memcpy(w, p[i], n[i]); w += n[i]; }
    *w = 0;
    return r;
}
