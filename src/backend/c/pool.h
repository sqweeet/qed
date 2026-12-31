
/* Freed objects of 16 to 64 bytes, one list per size, see pool.rs. */
typedef struct __attribute__((may_alias)) Block { struct Block *next; u64 mark; } Block;
typedef struct { Block *first; i64 bytes; } Pool;
#define QED_POOL_LIMIT 1048576
static Pool qed_pools[7];
/* A block has this value in `mark` while it is in a list. */
static inline u64 qed_mark(Block *b) { return (u64)b ^ 0x9e3779b97f4a7c15ULL; }
/* Not inlined: only the result of a call can be `malloc`, memory that no other
   pointer leads to. Without that C reads the fields of a new object again after
   every write to something else. */
static __attribute__((noinline, malloc)) void *qed_take(Pool *pool, i64 size) {
    Block *b = pool->first;
    if (!QLIKELY(b != 0)) return qed_malloc(size);
    pool->first = b->next;
    pool->bytes -= size;
    return b;
}
static inline void *qed_take_zeroed(Pool *pool, i64 size) {
    return __builtin_memset(qed_take(pool, size), 0, size);
}
/* An object may hold the mark by chance, so the list has the last word. */
static __attribute__((noinline, cold)) void qed_not_freed(Pool *pool, Block *b) {
    for (Block *at = pool->first; at; at = at->next)
        if (at == b) qed_die("RUNTIME CONTRACT VIOLATION: object freed twice\n");
}
static inline void qed_give(Pool *pool, void *object, i64 size) {
    Block *b = object;
    if (!b) return;
    if (!QLIKELY(b->mark != qed_mark(b))) qed_not_freed(pool, b);
    if (!QLIKELY(pool->bytes < QED_POOL_LIMIT)) { free(b); return; }
    b->next = pool->first;
    b->mark = qed_mark(b);
    pool->first = b;
    pool->bytes += size;
}
static __attribute__((noinline, cold)) void qed_empty_pools(void) {
    for (int i = 0; i < 7; i++)
        for (Block *b = qed_pools[i].first; b;) { Block *next = b->next; free(b); b = next; }
}
