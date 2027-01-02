
#if !defined(POLL_ENGINE) && defined(__linux__)
/* Linux: the kernel wakes one thread for each connection. */

static int engine_add(Engine *e, int fd, uint32_t events, Ticket ticket) {
    struct epoll_event event = {.events = events, .data.u64 = ticket};
    return fd >= 0 && epoll_ctl(e->poll, EPOLL_CTL_ADD, fd, &event) == 0;
}

static int engine_open(Waiter *w) {
    Engine *e = &w->engine;
    e->poll = epoll_create1(EPOLL_CLOEXEC);
    e->timer = timerfd_create(CLOCK_MONOTONIC, TFD_CLOEXEC | TFD_NONBLOCK);
    e->stop = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK);
    /* The timer wakes one thread, the end wakes all of them. */
    return e->poll >= 0 && engine_add(e, e->timer, EPOLLIN | EPOLLET, TIMER) && engine_add(e, e->stop, EPOLLIN, STOP);
}

static void engine_close(Waiter *w) {
    close(w->engine.timer);
    close(w->engine.stop);
    close(w->engine.poll);
}

/* A connection stays in the set after its first time, without being watched. */
static int engine_watch(Waiter *w, Socket *s, int slot) {
    struct epoll_event event = {.events = EPOLLONESHOT | (w->slots[slot].write ? EPOLLOUT : EPOLLIN), .data.u64 = ticket_of(w, slot)};
    int how = s->home == w ? EPOLL_CTL_MOD : EPOLL_CTL_ADD;
    int failed = epoll_ctl(w->engine.poll, how, s->sock, &event);
    /* `home` is a guess: the connection may have been with another waiter in
     * between, and an earlier waiter may have had the address of this one. */
    if (failed && (errno == ENOENT || errno == EEXIST)) {
        how = how == EPOLL_CTL_MOD ? EPOLL_CTL_ADD : EPOLL_CTL_MOD;
        failed = epoll_ctl(w->engine.poll, how, s->sock, &event);
    }
    s->home = failed ? NULL : w;
    return !failed;
}

static void engine_arm(Waiter *w, i64 at) {
    struct itimerspec when = {.it_value = {.tv_sec = at / 1000, .tv_nsec = at % 1000 * 1000000}};
    timerfd_settime(w->engine.timer, TFD_TIMER_ABSTIME, &when, NULL);
}

static void engine_stop(Waiter *w) {
    uint64_t one = 1;
    if (write(w->engine.stop, &one, sizeof one) < 0) waiter_fails("cannot stop a waiter");
}

static Ticket engine_wait(Waiter *w, i64 end) {
    struct epoll_event event;
    int n = epoll_wait(w->engine.poll, &event, 1, time_left(end));
    return n > 0 ? event.data.u64 : NOTHING;
}
#endif
