
/* Operations of generated C. */
/* GCC takes such a pragma only for loops with a condition in their head, and
   without -funroll-loops it leaves these loops alone anyway. */
#ifdef __clang__
#define QED_NO_UNROLL _Pragma("clang loop unroll(disable)")
#else
#define QED_NO_UNROLL
#endif
/* A null string is an empty text. */
static inline i64 qed_len(const char *s) { return (i64)strlen(s ? s : ""); }
static inline int qed_strcmp(const char *a, const char *b) { return strcmp(a ? a : "", b ? b : ""); }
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
static inline i64 qed_f2u(double x) { /* saturating, NaN -> 0 */
    return x >= 0x1p64 ? -1 : x > 0 ? (i64)(u64)x : 0;
}

static inline void *qed_alloc(i64 n, i64 stride) {
    if (!QLIKELY((u64)n <= (u64)(0x7fffffffffffffffLL / stride)))
        qed_die("RUNTIME CONTRACT VIOLATION: allocation size overflow\n");
    return qed_calloc(n ? n : 1, stride);
}
static inline void qed_slice_free(Sl *s) {
    if (s) { free(s->p); free(s); }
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
    char *r = slot ? qed_arena_alloc(slot, total) : qed_malloc(total), *w = r;
    for (i64 i = 0; i < k; i++) { if (n[i]) memcpy(w, p[i], n[i]); w += n[i]; }
    *w = 0;
    return r;
}
