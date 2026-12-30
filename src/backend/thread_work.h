/* Who runs, who waits for whom, and what happens when a check fails.
 *
 * A `Work` stands for what a thread does. `attempt` puts another one on top of
 * it, so a Mutex always knows which work holds it.
 *
 * Whoever has to wait registers first, under `waiting_lock`. From then on it
 * holds what it held and changes nothing until its wait is over. That makes
 * the answers of `stuck` exact: what it reads was written before the writer
 * registered, and a thread that does not wait in here counts as running. */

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

struct Mutex {
    Shared shared;
    Lock lock;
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
} Wait;

static Lock waiting_lock = GLOBAL_LOCK;
static Wait *waits;
static i64 waiting, alive = 1; /* the main thread, and those started here */

static Work *self(void) {
    Work *work = thread_value();
    if (work) return work;
    work = zeroed(sizeof *work);
    set_thread_value(work);
    return work;
}

static void unlock_mutex(Mutex *m) {
    Work *work = m->owner;
    Mutex **at = &work->held;
    while (*at != m) at = &(*at)->next;
    *at = m->next;
    __atomic_store_n(&m->owner, NULL, __ATOMIC_RELAXED);
    unlock(&m->lock);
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
    if (why) printf("%s", why);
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
/* A chain of waits from `w` back to `first`, kept in `path`. */
static int circle(Wait *w, Wait *first, Wait **path, int depth) {
    path[depth] = w;
    if (needs(w, first)) return depth + 1;
    if (depth + 1 == 32) return 0;
    w->seen = 1;
    for (Wait *next = waits; next; next = next->next) {
        if (next->seen || !needs(w, next)) continue;
        int len = circle(next, first, path, depth + 1);
        if (len) return len;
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
static void report(char *out, const char *title, Wait **path, int len) {
    size_t used = (size_t)snprintf(out, REPORT, "RUNTIME CONTRACT VIOLATION: deadlock: %s\n", title);
    Wait *w = waits;
    for (int i = 0; path ? i < len : w != NULL; i++) {
        if (i == 16) {
            snprintf(out + used, REPORT - used, "  and more\n");
            return;
        }
        used += describe(out + used, REPORT - used, path ? path[i] : w);
        if (!path) w = w->next;
    }
}
/* Nobody is left who could end one of these waits. */
static int everybody_waits(char *out) {
#ifdef QED_FOREIGN
    /* C code of the program may have threads that nobody counted. */
    (void)out;
    return 0;
#else
    if (waiting == 0 || waiting != alive) return 0;
    for (Wait *w = waits; w; w = w->next) if (!lasts(w)) return 0;
    report(out, "every thread waits", NULL, 0);
    return 1;
#endif
}

static void leave_wait(Wait *w) {
    lock(&waiting_lock);
    if (w->prev) w->prev->next = w->next; else waits = w->next;
    if (w->next) w->next->prev = w->prev;
    waiting--;
    unlock(&waiting_lock);
}
/* Registers a wait that is about to begin. `held`: the lock of the channel. */
static void enter_wait(Wait *w, int kind, void *object, const char *at, Lock *held) {
    char text[REPORT];
    Wait *path[32];
    *w = (Wait){.kind = kind, .object = object, .at = at ? at : "?", .work = self()};
    lock(&waiting_lock);
    w->next = waits;
    if (waits) waits->prev = w;
    waits = w;
    waiting++;
    int len = 0;
    if (kind != SEND && kind != RECV) {
        for (Wait *other = waits; other; other = other->next) other->seen = 0;
        len = circle(w, w, path, 0);
        if (len) report(text, "these wait for each other", path, len);
    }
    int stuck = len || everybody_waits(text);
    unlock(&waiting_lock);
    if (!stuck) return;
    leave_wait(w);
    if (held) unlock(held);
    qed_thread_fail(text);
}

/* ---- The life of a thread ---- */

static void count_thread(int by) {
    char text[REPORT];
    lock(&waiting_lock);
    __atomic_store_n(&alive, alive + by, __ATOMIC_RELAXED);
    int stuck = by < 0 && everybody_waits(text);
    unlock(&waiting_lock);
    if (stuck) qed_thread_fail(text);
}
static int spawn_counted(Handle *out, Entry entry, void *arg) {
    count_thread(1);
    if (spawn(out, entry, arg)) return 1;
    lock(&waiting_lock);
    __atomic_store_n(&alive, alive - 1, __ATOMIC_RELAXED);
    unlock(&waiting_lock);
    return 0;
}
/* A Mutex that stays locked goes on naming the work that holds it. */
static void end_work(Work *work) {
    set_thread_value(work->outer);
    if (!work->held) free(work);
}
