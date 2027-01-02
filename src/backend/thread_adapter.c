/* Threads, locks, atomic numbers and channels for std/thread. Objects are
 * counted: every handle holds one reference, a guard holds one as well. */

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

void qed_thread_keep(void *raw) {
    __atomic_add_fetch(&((Shared *)raw)->refs, 1, __ATOMIC_RELAXED);
}
/* Was this the last reference? */
static int last(void *raw) {
    return __atomic_sub_fetch(&((Shared *)raw)->refs, 1, __ATOMIC_ACQ_REL) == 0;
}
void qed_thread_free(void *raw) { free(raw); }

/* ---- Threads ---- */

void *qed_thread_new(void) { return zeroed(sizeof(Thread)); }
static void run_thread(void *raw) {
    Thread *t = raw;
    __atomic_store_n(&t->work, self(), __ATOMIC_RELAXED);
    t->entry(t->job);
    /* `t` may be gone. */
    end_work(self());
    count_thread(-1);
}
void qed_thread_start(void *raw, Entry entry, void *job) {
    Thread *t = raw;
    t->entry = entry;
    t->job = job;
    if (!spawn_counted(&t->handle, run_thread, t)) die("cannot start a thread");
}
/* The thread is done. False if nobody can ask for the result any more. */
_Bool qed_thread_finish(void *raw, void *result) {
    Thread *t = raw;
    t->result = result;
    if (__atomic_exchange_n(&t->state, FINISHED, __ATOMIC_ACQ_REL) != DETACHED) return 1;
    free(t);
    return 0;
}
/* Waits like `await`, but this wait may be told to fail. */
static void await_or_fail(Wait *w, Thread *t) {
    lock(&waiting_lock);
    joining++;
    while (!w->failed && __atomic_load_n(&t->state, __ATOMIC_ACQUIRE) != FINISHED) cond_wait(&ended, &waiting_lock);
    joining--;
    unlock(&waiting_lock);
    if (__atomic_load_n(&t->state, __ATOMIC_ACQUIRE) != FINISHED) lose(w);
}
void *qed_thread_join(void *raw, const char *at) {
    Thread *t = raw;
    if (__atomic_load_n(&t->state, __ATOMIC_ACQUIRE) != FINISHED) {
        Wait wait;
        enter_wait(&wait, JOIN, t, at, NULL);
        if (wait.work->contained) await_or_fail(&wait, t);
        await(t->handle);
        end_wait(&wait);
    } else {
        await(t->handle);
    }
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

/* ---- Work that may fail ---- */

/* Runs `entry(arg)` until it ends or fails. After the jump nothing of this
 * frame is in use, since the registers may have lost it. */
static __attribute__((noinline)) int gets_through(Work *work, Entry entry, void *arg) {
    if (MARK_HERE(work->home)) return 0;
    entry(arg);
    return 1;
}
/* Runs `entry(job)` on this thread. NULL if it failed, otherwise what it gave
 * to `qed_attempt_done`. */
void *qed_attempt(Entry entry, void *job) {
    Work *work = zeroed(sizeof *work);
    void *result = NULL, *call[2] = {job, &result};
    work->outer = self();
    work->contained = 1;
    set_thread_value(work);
    int through = gets_through(work, entry, call);
    if (!through) memcpy(work->outer->why, work->why, REASON);
    end_work(work);
    return through ? result : NULL;
}
void *qed_attempt_job(void *raw) { return ((void **)raw)[0]; }
void qed_attempt_done(void *raw, void *result) { *(void **)((void **)raw)[1] = result; }
/* Why the last `attempt` of this thread failed. */
char *qed_attempt_reason(void) {
    Work *work = self();
    size_t size = strlen(work->why) + 1;
    char *copy = zeroed(size);
    memcpy(copy, work->why, size);
    return copy;
}

/* ---- Mutex ---- */

void *qed_mutex_new(void) {
    Mutex *m = zeroed(sizeof *m);
    m->shared.refs = 1;
    lock_init(&m->sleep);
    cond_init(&m->opened);
    return m;
}
/* The place of the guard, for its creation and its end. */
void *qed_mutex_place(void *raw) { return &((Mutex *)raw)->guard; }

static __attribute__((noinline)) void lock_slowly(Mutex *m, Work *work, const char *at) {
    if (__atomic_load_n(&m->owner, __ATOMIC_RELAXED) == work)
        violation("this thread already holds the lock of the Mutex", at);
    Wait wait;
    enter_wait(&wait, LOCK, m, at, NULL);
    lock(&m->sleep);
    int taken;
    while (!(taken = __atomic_exchange_n(&m->state, CROWDED, __ATOMIC_ACQUIRE) == OPEN) && !wait.failed) cond_wait(&m->opened, &m->sleep);
    unlock(&m->sleep);
    if (!taken) lose(&wait);
    end_wait(&wait);
}
static inline void take(Mutex *m, const char *at) {
    Work *work = self();
    if (__builtin_expect(!try_mutex(m), 0)) lock_slowly(m, work, at);
    __atomic_store_n(&m->owner, work, __ATOMIC_RELAXED);
    m->at = at;
    m->next = work->held;
    work->held = m;
}
void *qed_mutex_lock(void *raw, const char *at) {
    Mutex *m = raw;
    take(m, at);
    if (__builtin_expect(m->poisoned, 0)) {
        unlock_mutex(m);
        violation("the work that held this Mutex failed, so its value may be half changed", at);
    }
    qed_thread_keep(m);
    return &m->guard;
}
/* Locks it in any state. True if the value and its guard are lost: then the
 * caller has to make new ones. The lost guard still counts as a reference. */
_Bool qed_mutex_reset(void *raw, const char *at) {
    Mutex *m = raw;
    take(m, at);
    if (!m->poisoned) {
        qed_thread_keep(m);
        return 0;
    }
    m->guard = NULL;
    return 1;
}
/* The new guard is there. */
void qed_mutex_healed(void *raw) { ((Mutex *)raw)->poisoned = 0; }
_Bool qed_mutex_poisoned(void *raw, const char *at) {
    Mutex *m = raw;
    take(m, at);
    int poisoned = m->poisoned;
    unlock_mutex(m);
    return poisoned;
}
void qed_mutex_unlock(void *raw) { unlock_mutex(raw); }
_Bool qed_mutex_leave(void *raw) { return last(raw); }
void qed_mutex_free(void *raw) {
    Mutex *m = raw;
    lock_free(&m->sleep);
    cond_free(&m->opened);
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
i64 qed_channel_put(void *raw, const char *at) {
    Channel *c = raw;
    lock(&c->lock);
    if (!c->closed && c->len == c->cap) {
        Wait wait;
        enter_wait(&wait, SEND, c, at, &c->lock);
        c->writers++;
        while (!c->closed && c->len == c->cap && !wait.failed) cond_wait(&c->emptied, &c->lock);
        c->writers--;
        if (!c->closed && c->len == c->cap) {
            unlock(&c->lock);
            lose(&wait);
        }
        end_wait(&wait);
    }
    if (c->closed) {
        unlock(&c->lock);
        return -1;
    }
    i64 cell = c->first + c->len;
    return cell >= c->cap ? cell - c->cap : cell;
}
void qed_channel_filled(void *raw) {
    Channel *c = raw;
    __atomic_store_n(&c->len, c->len + 1, __ATOMIC_RELAXED);
    int wake = c->readers > 0;
    unlock(&c->lock);
    if (wake) wake_one(&c->filled);
}
/* The cell to empty, with the lock held. -1: nothing there (and never will be,
 * if the caller waits). */
i64 qed_channel_take(void *raw, _Bool patient, const char *at) {
    Channel *c = raw;
    lock(&c->lock);
    if (patient && !c->closed && c->len == 0) {
        Wait wait;
        enter_wait(&wait, RECV, c, at, &c->lock);
        c->readers++;
        while (!c->closed && c->len == 0 && !wait.failed) cond_wait(&c->filled, &c->lock);
        c->readers--;
        if (!c->closed && c->len == 0) {
            unlock(&c->lock);
            lose(&wait);
        }
        end_wait(&wait);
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
    __atomic_store_n(&c->len, c->len - 1, __ATOMIC_RELAXED);
    int wake = c->writers > 0;
    unlock(&c->lock);
    if (wake) wake_one(&c->emptied);
}
void qed_channel_close(void *raw) {
    Channel *c = raw;
    lock(&c->lock);
    __atomic_store_n(&c->closed, 1, __ATOMIC_RELAXED);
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

/* A part of a loop. If it fails, so does the work that runs the loop. */
static void run_part(void *raw) {
    Loop *loop = raw;
    Work *work = self();
    work->part_of = loop;
    work->contained = loop->contained;
    if (!gets_through(work, loop->entry, loop) && !__atomic_exchange_n(&loop->failed, 1, __ATOMIC_RELAXED))
        memcpy(loop->why, work->why, REASON);
    end_work(work);
    /* `loop` may be gone after this. */
    __atomic_sub_fetch(&loop->running, 1, __ATOMIC_ACQ_REL);
    count_thread(-1);
}
/* Waits for the helpers. Nothing of the loop is in use then. */
static void end_loop(Loop *loop, Work *work) {
    if (loop->started > 0) {
        Wait wait;
        int waits_for = __atomic_load_n(&loop->running, __ATOMIC_ACQUIRE) > 0;
        if (waits_for) enter_wait(&wait, LOOP, loop, loop->at, NULL);
        while (loop->started > 0) await(loop->helpers[--loop->started]);
        if (waits_for) end_wait(&wait);
    }
    work->loops = loop->outer;
}
/* Runs `entry` on up to `cpus` threads and waits for all of them. */
void qed_parallel_run(Entry entry, void *job, i64 count, const char *at) {
    if (count <= 0) return;
    i64 threads = qed_thread_cpus();
    if (threads > 64) threads = 64;
    if (threads > count) threads = count;
    Work *work = self();
    Loop loop = {.entry = entry, .job = job, .count = count, .step = count / (threads * 8), .at = at, .outer = work->loops};
    if (loop.step < 1) loop.step = 1;
    loop.contained = work->contained;
    work->loops = &loop;
    /* This thread works too. Fewer threads do the same work. */
    while (loop.started + 1 < threads) {
        __atomic_add_fetch(&loop.running, 1, __ATOMIC_RELAXED);
        if (!spawn_counted(&loop.helpers[loop.started], run_part, &loop)) {
            __atomic_sub_fetch(&loop.running, 1, __ATOMIC_RELAXED);
            break;
        }
        loop.started++;
    }
    entry(&loop);
    end_loop(&loop, work);
    if (loop.failed) give_up(loop.why);
}
void *qed_parallel_job(void *raw) { return ((Loop *)raw)->job; }
/* The start of the next range, or -1. */
i64 qed_parallel_next(void *raw) {
    Loop *loop = raw;
    i64 at = __atomic_load_n(&loop->next, __ATOMIC_RELAXED);
    do {
        if (__atomic_load_n(&loop->failed, __ATOMIC_RELAXED)) return -1;
        if (at >= loop->count) return -1;
    } while (!__atomic_compare_exchange_n(&loop->next, &at, at + (loop->count - at < loop->step ? loop->count - at : loop->step),
                                          1, __ATOMIC_RELAXED, __ATOMIC_RELAXED));
    return at;
}
i64 qed_parallel_end(void *raw, i64 start) {
    Loop *loop = raw;
    return loop->count - start < loop->step ? loop->count : start + loop->step;
}
