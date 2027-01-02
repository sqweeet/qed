
#ifdef POLL_ENGINE
/* Windows: one thread at a time looks at all connections with `poll`, and the
 * others wait for what it finds. The cost of a look grows with the number of
 * connections. */

#ifdef _WIN32
static void signal_init(Signal *s) { InitializeConditionVariable(s); }
static void signal_free(Signal *s) { (void)s; }
static void signal_one(Signal *s) { WakeConditionVariable(s); }
static void signal_all(Signal *s) { WakeAllConditionVariable(s); }
static void signal_wait(Signal *s, Guard *g, int ms) { SleepConditionVariableSRW(s, g, ms < 0 ? INFINITE : (DWORD)ms, 0); }
static int poll_many(struct pollfd *p, int n, int ms) { return WSAPoll(p, (ULONG)n, ms); }
#else
/* Only for tests of this engine on other systems. */
static void signal_init(Signal *s) { pthread_cond_init(s, NULL); }
static void signal_free(Signal *s) { pthread_cond_destroy(s); }
static void signal_one(Signal *s) { pthread_cond_signal(s); }
static void signal_all(Signal *s) { pthread_cond_broadcast(s); }
static void signal_wait(Signal *s, Guard *g, int ms) {
    struct timespec t;
    clock_gettime(CLOCK_REALTIME, &t);
    t.tv_sec += ms / 1000;
    t.tv_nsec += ms % 1000 * 1000000L;
    if (t.tv_nsec >= 1000000000L) t.tv_sec++, t.tv_nsec -= 1000000000L;
    if (ms < 0) pthread_cond_wait(s, g); else pthread_cond_timedwait(s, g, &t);
}
static int poll_many(struct pollfd *p, int n, int ms) { return poll(p, (nfds_t)n, ms); }
#endif

static int engine_open(Waiter *w) {
    Engine *e = &w->engine;
    struct sockaddr_in here = {.sin_family = AF_INET};
    socklen_t len = sizeof here;
    here.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    signal_init(&e->found);
    e->timer = NEVER;
    e->bell = socket(AF_INET, SOCK_DGRAM, 0);
    return e->bell != NO_SOCK && configure(e->bell) && bind(e->bell, (struct sockaddr *)&here, sizeof here) == 0
        && getsockname(e->bell, (struct sockaddr *)&here, &len) == 0 && connect(e->bell, (struct sockaddr *)&here, len) == 0;
}

static void engine_close(Waiter *w) {
    Engine *e = &w->engine;
    shut(e->bell);
    signal_free(&e->found);
    free(e->ready);
    free(e->polled);
    free(e->tickets);
}

/* The thread that looks has to start again with what is new. */
static void engine_call(Engine *e) {
    if (e->looking && !e->called) {
        e->called = 1;
        send(e->bell, "", 1, QUIET);
    }
}

static int engine_watch(Waiter *w, Socket *s, int slot) {
    (void)s, (void)slot;
    engine_call(&w->engine);
    return 1;
}

static void engine_arm(Waiter *w, i64 at) {
    w->engine.timer = at;
    engine_call(&w->engine);
}

static void engine_stop(Waiter *w) {
    engine_call(&w->engine);
    signal_all(&w->engine.found);
}

static void engine_found(Engine *e, Ticket ticket) {
    if (e->ready_len == e->ready_cap) {
        int cap = e->ready_cap ? e->ready_cap * 2 : 64;
        Ticket *ready = malloc((size_t)cap * sizeof *ready);
        if (!ready) waiter_fails("allocation failed");
        for (int i = 0; i < e->ready_len; i++) ready[i] = e->ready[(e->ready_at + i) % e->ready_cap];
        free(e->ready);
        e->ready = ready;
        e->ready_cap = cap;
        e->ready_at = 0;
    }
    e->ready[(e->ready_at + e->ready_len++) % e->ready_cap] = ticket;
}

/* One look at all connections, without the lock while it waits. */
static void engine_look(Waiter *w, i64 end) {
    Engine *e = &w->engine;
    int n = 1;
    if (e->polled_cap < w->cap + 1) {
        e->polled_cap = w->cap + 1;
        e->polled = realloc(e->polled, (size_t)e->polled_cap * sizeof *e->polled);
        e->tickets = realloc(e->tickets, (size_t)e->polled_cap * sizeof *e->tickets);
        if (!e->polled || !e->tickets) waiter_fails("allocation failed");
    }
    e->polled[0] = (struct pollfd){.fd = e->bell, .events = POLLIN};
    for (int i = 0; i < w->cap; i++) {
        Slot *s = &w->slots[i];
        /* A connection in `ready` must not be found twice. */
        if (!s->item || s->write & 2) continue;
        e->polled[n] = (struct pollfd){.fd = s->sock, .events = s->write ? POLLOUT : POLLIN};
        e->tickets[n++] = ticket_of(w, i);
    }
    e->looking = 1;
    i64 until = e->timer < end ? e->timer : end;
    guard_unlock(&w->lock);
    int got = poll_many(e->polled, n, time_left(until));
    guard_lock(&w->lock);
    e->looking = 0;
    if (e->called) {
        char dust[16];
        while (recv(e->bell, dust, sizeof dust, 0) > 0) {}
        e->called = 0;
    }
    for (int i = 1; i < n && got > 0; i++) {
        uint32_t slot = (uint32_t)e->tickets[i];
        if (!e->polled[i].revents || !w->slots[slot].item || ticket_of(w, (int)slot) != e->tickets[i]) continue;
        w->slots[slot].write |= 2;
        engine_found(e, e->tickets[i]);
        signal_one(&e->found);
    }
}

static Ticket engine_wait(Waiter *w, i64 end) {
    Engine *e = &w->engine;
    Ticket out = NOTHING;
    guard_lock(&w->lock);
    while (!out) {
        if (e->ready_len) {
            out = e->ready[e->ready_at];
            e->ready_at = (e->ready_at + 1) % e->ready_cap;
            e->ready_len--;
        } else if (w->stopped) {
            out = STOP;
        } else if (e->timer <= now_ms()) {
            e->timer = NEVER;
            out = TIMER;
        } else if (now_ms() >= end) {
            break;
        } else if (e->looking) {
            signal_wait(&e->found, &w->lock, time_left(end));
        } else {
            engine_look(w, end);
        }
    }
    /* This thread goes away, so another one has to look. */
    if (!e->looking) signal_one(&e->found);
    guard_unlock(&w->lock);
    return out;
}
#endif
