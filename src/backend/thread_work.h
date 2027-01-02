/* Who runs, who waits for whom, and what happens when a check fails.
 *
 * A `Work` stands for what a thread does. `attempt` puts another one on top of
 * it, so a Mutex always knows which work holds it.
 *
 * Whoever has to wait registers first, under `waiting_lock`. From then on it
 * holds what it held and changes nothing until its wait is over. That makes
 * the answers of `stuck` exact: what it reads was written before the writer
 * registered, and a thread that does not wait in here counts as running.
 *
 * Threads that can never go on fail one work that waits, see `give_way`. It may
 * be on another thread, so whoever waits in contained work can be woken. */

typedef struct Mutex Mutex;
typedef struct Loop Loop;
typedef struct Thread Thread;
enum { REASON = 200 }; /* room for the text of a failure */

typedef struct Work {
    struct Work *outer; /* what goes on after this `attempt` */
    Mutex *held;        /* the last one it locked, see Mutex.next */
    Loop *loops;        /* parallel loops that it runs, the innermost first */
    Loop *part_of;      /* the loop that this thread helps */
    int contained;      /* a failure ends only this work */
    jmp_buf home;
    char why[REASON];
} Work;

typedef struct { i64 refs; } Shared; /* the first field of every shared object */

/* `state` is the lock itself. A thread that has to wait sleeps on `opened`, not
 * in a lock of the system, because nothing could wake it there. */
enum { OPEN, LOCKED, CROWDED }; /* CROWDED: maybe somebody sleeps */
struct Mutex {
    Shared shared;
    int state;
    Lock sleep;
    Cond opened;
    Work *owner;
    void *guard;
    Mutex *next;    /* held by the same work */
    const char *at; /* where it was locked */
    int poisoned;   /* its holder failed */
};

typedef struct {
    Shared shared;
    Lock lock;
    Cond filled, emptied;
    void *data;
    i64 cap, len, first, readers, writers;
    int closed;
} Channel;

enum { RUNNING, FINISHED, DETACHED };
struct Thread { Handle handle; void *result; int state; Entry entry; void *job; Work *work; };

struct Loop {
    Entry entry;
    void *job;
    i64 next, count, step;
    i64 running; /* helpers that are not done */
    i64 started;
    const char *at;
    int contained, failed;
    char why[REASON]; /* of the first helper that failed */
    Loop *outer;
    Handle helpers[64];
};

enum { LOCK, SEND, RECV, JOIN, LOOP };
typedef struct Wait {
    int kind;
    void *object;
    const char *at;
    Work *work;
    struct Wait *next, *prev;
    int seen;
    struct Wait *from, *then; /* the search for a circle, and the way around it */
    char *why;  /* it has to fail, with this text. Under `waiting_lock`. */
    int failed; /* the same for the one that waits, under the lock it sleeps with */
} Wait;

static Lock waiting_lock = GLOBAL_LOCK;
static Wait *waits;
static i64 waiting, alive = 1; /* the main thread, and those started here */
static Cond ended = GLOBAL_COND; /* a thread is done, or a `join` has to fail */
static i64 joining;              /* so many wait for `ended` */

static Work *self(void) {
    Work *work = thread_value();
    if (work) return work;
    work = zeroed(sizeof *work);
    set_thread_value(work);
    return work;
}

/* True if no other thread runs. C code of the program may have its own.
 *
 * Then `try_mutex` skips the exchange that would show it what the last holder
 * wrote, so this has to show it instead: whoever reads 1 here sees all that the
 * threads before did, also the state and the value of every Mutex. Each of them
 * wrote that before it left through `change_alive`, and those that leave one
 * after another see each other through `waiting_lock`. The other way is easy:
 * only the thread that is alone can start another one, and starting a thread
 * shows it everything. */
static inline int alone(void) {
#ifdef QED_FOREIGN
    return 0;
#else
    return __atomic_load_n(&alive, __ATOMIC_ACQUIRE) == 1;
#endif
}
/* Under `waiting_lock`. The order is explained at `alone`. */
static void change_alive(int by) {
    __atomic_store_n(&alive, alive + by, __ATOMIC_RELEASE);
}
static inline int try_mutex(Mutex *m) {
    int open = OPEN;
    /* Alone, no atomic exchange is needed. */
    if (alone()) {
        if (__atomic_load_n(&m->state, __ATOMIC_ACQUIRE) != OPEN) return 0;
        __atomic_store_n(&m->state, LOCKED, __ATOMIC_RELAXED);
        return 1;
    }
    return __atomic_compare_exchange_n(&m->state, &open, LOCKED, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED);
}
/* The caller has a reference to `m`: another thread may take the lock and
 * leave the Mutex before this ends. */
static inline void open_mutex(Mutex *m) {
    if (alone()) {
        __atomic_store_n(&m->state, OPEN, __ATOMIC_RELEASE);
        return;
    }
    if (__builtin_expect(__atomic_exchange_n(&m->state, OPEN, __ATOMIC_RELEASE) != CROWDED, 1)) return;
    lock(&m->sleep);
    wake_one(&m->opened);
    unlock(&m->sleep);
}
static void unlock_mutex(Mutex *m) {
    Work *work = m->owner;
    Mutex **at = &work->held;
    while (*at != m) at = &(*at)->next;
    *at = m->next;
    __atomic_store_n(&m->owner, NULL, __ATOMIC_RELAXED);
    open_mutex(m);
}

/* ---- Failures ---- */

static void end_loop(Loop *loop, Work *work);

static void give_reason(char *out, const char *why) {
    static const char title[] = "RUNTIME CONTRACT VIOLATION: ";
    if (strncmp(why, title, sizeof title - 1) == 0) why += sizeof title - 1;
    size_t len = strcspn(why, "\n");
    if (len >= REASON) len = REASON - 1;
    memcpy(out, why, len);
    out[len] = 0;
}

/* Ends the work of this thread, or the program. The frames of the work just
 * disappear: nothing is freed, so nobody can meet memory that is gone. */
static __attribute__((noreturn, cold)) void give_up(const char *why) {
    Work *work = thread_value();
    if (!work || !work->contained) exit(1);
    give_reason(work->why, why);
    /* First, because a helper may wait for one of them. */
    while (work->held) {
        Mutex *m = work->held;
        m->poisoned = 1;
        unlock_mutex(m);
    }
    /* Helpers use what this work owns, also its stack. If they never end, the
     * program does. */
    work->contained = 0;
    while (work->loops) {
        __atomic_store_n(&work->loops->failed, 1, __ATOMIC_RELAXED);
        end_loop(work->loops, work);
    }
    GO_BACK(work->home);
}
/* A check failed. `why` is NULL if the text is already out. */
__attribute__((noreturn, cold)) void qed_thread_fail(const char *why) {
    if (why) qed_say(why);
    give_up(why ? why : "panic");
}
static __attribute__((noreturn, cold)) void violation(const char *what, const char *at) {
    char text[400];
    snprintf(text, sizeof text, "RUNTIME CONTRACT VIOLATION: %s%s%s%s\n", what, at ? " (" : "", at ? at : "", at ? ")" : "");
    qed_thread_fail(text);
}

/* ---- Deadlocks ---- */

static int includes(Work *work, Work *wanted) {
    for (; work; work = work->outer) if (work == wanted) return 1;
    return 0;
}
/* Can this wait never end, as long as all that wait go on waiting? */
static int lasts(Wait *w) {
    if (w->why) return 0;
    switch (w->kind) {
    case LOCK: {
        Work *owner = __atomic_load_n(&((Mutex *)w->object)->owner, __ATOMIC_RELAXED);
        return owner && owner != w->work;
    }
    case SEND: {
        Channel *c = w->object;
        return !__atomic_load_n(&c->closed, __ATOMIC_RELAXED) && __atomic_load_n(&c->len, __ATOMIC_RELAXED) == c->cap;
    }
    case RECV: {
        Channel *c = w->object;
        return !__atomic_load_n(&c->closed, __ATOMIC_RELAXED) && __atomic_load_n(&c->len, __ATOMIC_RELAXED) == 0;
    }
    case JOIN: return __atomic_load_n(&((Thread *)w->object)->state, __ATOMIC_ACQUIRE) != FINISHED;
    default: return __atomic_load_n(&((Loop *)w->object)->running, __ATOMIC_ACQUIRE) > 0;
    }
}
/* Does `w` wait for `next` to do something? */
static int needs(Wait *w, Wait *next) {
    if (w->why) return 0;
    switch (w->kind) {
    case LOCK: {
        /* Only compared: the owner may be gone by now. */
        Work *owner = __atomic_load_n(&((Mutex *)w->object)->owner, __ATOMIC_RELAXED);
        return owner && owner != w->work && includes(next->work, owner);
    }
    case JOIN: return lasts(w) && includes(next->work, __atomic_load_n(&((Thread *)w->object)->work, __ATOMIC_RELAXED));
    case LOOP: {
        Work *work = next->work;
        while (work->outer) work = work->outer;
        return work->part_of == w->object;
    }
    default: return 0; /* anybody could use the channel */
    }
}
/* Do waits lead from `first` back to it? Then `then` leads around the circle.
 * The search is as wide as it is long, so it finds a shortest one. */
static int circle(Wait *first) {
    if (first->kind == SEND || first->kind == RECV) return 0;
    for (Wait *w = waits; w; w = w->next) w->seen = 0;
    first->seen = 1;
    first->from = NULL;
    /* `then` holds the queue of those whose needs are not looked at yet. */
    Wait *end = first;
    first->then = NULL;
    for (Wait *w = first; w; w = w->then) {
        if (needs(w, first)) {
            Wait *then = first;
            for (; w; w = w->from) {
                w->then = then;
                then = w;
            }
            return 1;
        }
        for (Wait *next = waits; next; next = next->next) {
            /* One that has lost needs nobody, so no circle leads through it. */
            if (next->seen || next->why || !needs(w, next)) continue;
            next->seen = 1;
            next->from = w;
            next->then = NULL;
            end->then = next;
            end = next;
        }
    }
    return 0;
}

static size_t describe(char *out, size_t room, Wait *w) {
    static const char *const calls[] = {"lock()", "send()", "recv()", "join()", "a parallel loop"};
    static const char *const reasons[] = {
        "waits for the Mutex locked at ", "waits for room in a full channel", "waits for a value in an empty channel",
        "waits for the end of a thread", "waits for its threads"};
    const char *holder = w->kind == LOCK ? ((Mutex *)w->object)->at : "";
    int n = snprintf(out, room, "  %s: %s %s%s\n", w->at, calls[w->kind], reasons[w->kind], holder);
    return n < 0 ? 0 : (size_t)n < room ? (size_t)n : room - 1;
}
enum { REPORT = 4096 };
/* `around`: the waits of this circle, otherwise all. */
static void report(char *out, const char *title, Wait *around) {
    size_t used = (size_t)snprintf(out, REPORT, "RUNTIME CONTRACT VIOLATION: deadlock: %s\n", title);
    Wait *w = around ? around : waits;
    for (int i = 0; w; i++) {
        if (i == 16) {
            snprintf(out + used, REPORT - used, "  and more\n");
            return;
        }
        used += describe(out + used, REPORT - used, w);
        w = around ? w->then : w->next;
        if (w == around) return;
    }
}
/* Nobody is left who could end one of these waits. */
static int everybody_waits(void) {
#ifdef QED_FOREIGN
    /* C code of the program may have threads that nobody counted. */
    return 0;
#else
    if (waiting == 0 || waiting != alive) return 0;
    for (Wait *w = waits; w; w = w->next) if (!lasts(w)) return 0;
    return 1;
#endif
}

/* Which work fails for a deadlock: the one that began to wait last among those
 * that are contained. NULL if there is none, then the program ends. A parallel
 * loop cannot stop waiting, since its threads use what its work owns. But one
 * of them waits as well, and is contained like the loop. */
static Wait *loser(Wait *around) {
    if (!around) {
        for (Wait *w = waits; w; w = w->next) if (w->work->contained && w->kind != LOOP) return w;
        return NULL;
    }
    for (Wait *w = waits; w; w = w->next) w->seen = 0;
    Wait *w = around;
    do w->seen = 1; while ((w = w->then) != around);
    for (w = waits; w; w = w->next) if (w->seen && w->work->contained && w->kind != LOOP) return w;
    return NULL;
}
/* Decides under `waiting_lock` who fails, with the reason in `text`. A `later`
 * is for `wake_loser`. Any other is awake, so it may be gone once the lock is
 * open: then the caller may only compare what this returns. */
static Wait *give_way(char *text, Wait *around, Wait **later) {
    report(text, around ? "these wait for each other" : "every thread waits", around);
    Wait *w = loser(around);
    if (!w) return NULL;
    w->why = zeroed(strlen(text) + 1);
    strcpy(w->why, text);
    /* No thread takes `waiting_lock` while it holds one of these. */
    if (w->kind == LOCK) {
        Mutex *m = w->object;
        lock(&m->sleep);
        w->failed = 1;
        wake_all(&m->opened);
        unlock(&m->sleep);
    } else if (w->kind == JOIN) {
        w->failed = 1;
        wake_all(&ended);
    } else {
        *later = w;
    }
    return w;
}
/* The rest for a channel, whose lock comes before `waiting_lock`. Every thread
 * waits, so nothing changes in between: until this wakes `w`, it stays. */
static void wake_loser(Wait *w) {
    Channel *c = w->object;
    lock(&c->lock);
    w->failed = 1;
    wake_all(w->kind == SEND ? &c->emptied : &c->filled);
    unlock(&c->lock);
}

/* The text if this wait was chosen to fail. The caller frees it. */
static char *leave_wait(Wait *w) {
    lock(&waiting_lock);
    if (w->prev) w->prev->next = w->next; else waits = w->next;
    if (w->next) w->next->prev = w->prev;
    waiting--;
    char *why = w->why;
    unlock(&waiting_lock);
    return why;
}
static __attribute__((noreturn, cold)) void lose(Wait *w) {
    char text[REPORT];
    char *why = leave_wait(w);
    snprintf(text, sizeof text, "%s", why);
    free(why);
    qed_thread_fail(text);
}
/* It ended well. That counts, even if it was chosen in the same moment. */
static void end_wait(Wait *w) {
    free(leave_wait(w));
}
/* Registers a wait that is about to begin. `held`: the lock of the channel. It
 * may be open for a moment, so the caller looks at the channel afterwards. */
static void enter_wait(Wait *w, int kind, void *object, const char *at, Lock *held) {
    char text[REPORT];
    Wait *later = NULL;
    *w = (Wait){.kind = kind, .object = object, .at = at ? at : "?", .work = self()};
    lock(&waiting_lock);
    w->next = waits;
    if (waits) waits->prev = w;
    waits = w;
    waiting++;
    int stuck = 0;
    Wait *failing = NULL;
    /* A loop waits for many threads, so one wait can close many circles, and
     * each needs a loser. A loser is no part of a circle any more, so this ends:
     * at the latest when `w` itself has to fail. Circles that begin later are
     * found by whoever closes them. */
    while (circle(w)) {
        stuck = 1;
        failing = give_way(text, w, &later);
        if (!failing || failing == w) break;
    }
    if (!stuck && everybody_waits()) {
        stuck = 1;
        failing = give_way(text, NULL, &later);
    }
    unlock(&waiting_lock);
    if (!stuck) return;
    if (held) unlock(held);
    if (failing == w) lose(w);
    if (!failing) {
        end_wait(w);
        qed_thread_fail(text);
    }
    if (later) wake_loser(later);
    if (held) lock(held);
}

/* ---- The life of a thread ---- */

static void count_thread(int by) {
    char text[REPORT];
    Wait *later = NULL;
    lock(&waiting_lock);
    change_alive(by);
    if (by < 0 && joining) wake_all(&ended);
    int stuck = by < 0 && everybody_waits();
    Wait *failing = stuck ? give_way(text, NULL, &later) : NULL;
    unlock(&waiting_lock);
    if (later) wake_loser(later);
    if (stuck && !failing) qed_thread_fail(text);
}
static int spawn_counted(Handle *out, Entry entry, void *arg) {
    count_thread(1);
    if (spawn(out, entry, arg)) return 1;
    lock(&waiting_lock);
    change_alive(-1);
    unlock(&waiting_lock);
    return 0;
}
/* A Mutex that stays locked goes on naming the work that holds it. */
static void end_work(Work *work) {
    set_thread_value(work->outer);
    if (!work->held) free(work);
}
