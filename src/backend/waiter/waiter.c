

/* ---- The heap of deadlines ---- */

static void heap_put(Waiter *w, int at, int slot) {
    w->heap[at] = slot;
    w->slots[slot].heap = at;
}

static void heap_up(Waiter *w, int at, int slot) {
    i64 deadline = w->slots[slot].deadline;
    while (at > 0 && w->slots[w->heap[(at - 1) / 2]].deadline > deadline) {
        heap_put(w, at, w->heap[(at - 1) / 2]);
        at = (at - 1) / 2;
    }
    heap_put(w, at, slot);
}

static void heap_remove(Waiter *w, int at) {
    int moved = w->heap[--w->heap_len];
    if (at == w->heap_len) return;
    i64 deadline = w->slots[moved].deadline;
    for (;;) {
        int child = 2 * at + 1;
        if (child >= w->heap_len) break;
        if (child + 1 < w->heap_len && w->slots[w->heap[child + 1]].deadline < w->slots[w->heap[child]].deadline) child++;
        if (w->slots[w->heap[child]].deadline >= deadline) break;
        heap_put(w, at, w->heap[child]);
        at = child;
    }
    heap_up(w, at, moved);
}

/* ---- Slots. The caller holds the lock. ---- */

static void grow(Waiter *w) {
    int cap = w->cap ? w->cap * 2 : 64;
    Slot *slots = realloc(w->slots, (size_t)cap * sizeof *slots);
    int *heap = realloc(w->heap, (size_t)cap * sizeof *heap);
    if (cap < 0 || !slots || !heap) waiter_fails("allocation failed");
    for (int i = w->cap; i < cap; i++) slots[i] = (Slot){.round = 1, .next_free = i + 1 < cap ? i + 1 : -1};
    w->free = w->cap;
    w->slots = slots;
    w->heap = heap;
    w->cap = cap;
}

static void *take(Waiter *w, int slot) {
    Slot *s = &w->slots[slot];
    void *item = s->item;
    if (s->heap >= 0) heap_remove(w, s->heap);
    s->item = NULL;
    if (++s->round == 0) s->round = 1;
    s->next_free = w->free;
    w->free = slot;
    w->parked--;
    return item;
}

/* The report for the earliest deadline must not come too late. An early one
 * does no harm, so the timer is left alone when that deadline goes away. */
static void arm(Waiter *w) {
    i64 first = w->heap_len ? w->slots[w->heap[0]].deadline : NEVER;
    if (first < w->armed) {
        w->armed = first;
        engine_arm(w, first);
    }
}

/* ---- What std/tcp calls ---- */

/* A program that waits for many connections needs as many open files as it may
 * have. The usual limit is far below that, 256 on macOS. */
static void allow_many_files(void) {
#ifndef _WIN32
    struct rlimit limit;
    if (getrlimit(RLIMIT_NOFILE, &limit) != 0) return;
    rlim_t most = limit.rlim_max;
#ifdef __APPLE__
    if (most > OPEN_MAX) most = OPEN_MAX;
#endif
    if (limit.rlim_cur != RLIM_INFINITY && limit.rlim_cur < most) {
        limit.rlim_cur = most;
        setrlimit(RLIMIT_NOFILE, &limit);
    }
#endif
}

void *qed_waiter_new(void) {
    Waiter *w = calloc(1, sizeof *w);
    if (!w || !started()) waiter_fails("cannot create a waiter");
    allow_many_files();
    w->refs = 1;
    w->free = -1;
    w->armed = NEVER;
    guard_init(&w->lock);
    if (!engine_open(w)) waiter_fails("cannot create a waiter");
    return w;
}

void qed_waiter_keep(void *raw) { __atomic_add_fetch(&((Waiter *)raw)->refs, 1, __ATOMIC_RELAXED); }

/* True for the last handle: it takes everything out and calls `free`. */
_Bool qed_waiter_leave(void *raw) { return __atomic_sub_fetch(&((Waiter *)raw)->refs, 1, __ATOMIC_ACQ_REL) == 0; }

void qed_waiter_free(void *raw) {
    Waiter *w = raw;
    engine_close(w);
    guard_free(&w->lock);
    free(w->slots);
    free(w->heap);
    free(w);
}

/* `item` holds the connection. Both belong to the waiter from now on. */
void qed_waiter_park(void *raw, void *conn, void *item, _Bool write) {
    Waiter *w = raw;
    Socket *s = conn;
    guard_lock(&w->lock);
    if (w->free < 0) grow(w);
    int at = w->free;
    Slot *slot = &w->slots[at];
    w->free = slot->next_free;
    w->parked++;
    slot->item = item;
    slot->sock = s->sock;
    short want = want_of(s, write);
    slot->write = want == POLLOUT;
    slot->filled = !want;
    slot->deadline = __atomic_load_n(&s->deadline, __ATOMIC_RELAXED);
    /* What the system cannot watch must not wait forever, and bytes that TLS has
     * taken already are not reported by the system. */
    if (slot->filled) slot->deadline = 1;
    else if (!w->stopped && !engine_watch(w, s, at)) slot->deadline = 1;
    slot->heap = -1;
    if (slot->deadline) {
        heap_up(w, w->heap_len++, at);
        arm(w);
    }
    guard_unlock(&w->lock);
}

/* Waits for a connection, forever or for `ms`. NULL: there is none in time, or
 * the waiter was stopped and has none left. */
void *qed_waiter_next(void *raw, _Bool forever, i64 ms, i64 *event) {
    Waiter *w = raw;
    i64 end = forever ? NEVER : deadline_after(ms);
    Ticket seen = NOTHING;
    int last = 0;
    for (;;) {
        void *item = NULL;
        guard_lock(&w->lock);
        if (seen == TIMER) w->armed = NEVER;
        uint32_t slot = (uint32_t)seen;
        if (seen > STOP && slot < (uint32_t)w->cap && w->slots[slot].item && ticket_of(w, (int)slot) == seen) {
            *event = READY;
            item = take(w, (int)slot);
        } else if (w->heap_len && w->slots[w->heap[0]].deadline <= now_ms()) {
            *event = w->slots[w->heap[0]].filled ? READY : TIMED_OUT;
            item = take(w, w->heap[0]);
        } else if (w->stopped && w->parked) {
            while (!w->slots[w->swept].item) w->swept = (w->swept + 1) % w->cap;
            *event = STOPPED;
            item = take(w, w->swept);
        }
        /* The next deadline may be over as well: then another thread wakes up. */
        arm(w);
        int done = item || w->stopped || last;
        guard_unlock(&w->lock);
        if (done) return item;
        seen = engine_wait(w, end);
        last = seen == NOTHING && end != NEVER && now_ms() >= end;
    }
}

/* Any item, for the last handle. NULL if there is none. */
void *qed_waiter_empty(void *raw) {
    Waiter *w = raw;
    for (int i = 0; i < w->cap; i++) {
        if (w->slots[i].item) return take(w, i);
    }
    return NULL;
}

i64 qed_waiter_len(void *raw) {
    Waiter *w = raw;
    guard_lock(&w->lock);
    i64 n = w->parked;
    guard_unlock(&w->lock);
    return n;
}

void qed_waiter_stop(void *raw) {
    Waiter *w = raw;
    guard_lock(&w->lock);
    if (!w->stopped) {
        w->stopped = 1;
        engine_stop(w);
    }
    guard_unlock(&w->lock);
}
