
#if !defined(POLL_ENGINE) && defined(__APPLE__)
/* macOS: the kernel wakes one thread for each connection. */

static int engine_change(Waiter *w, uintptr_t id, int filter, int flags, unsigned how, i64 data, Ticket ticket) {
    struct kevent change;
    EV_SET(&change, id, filter, flags, how, data, (void *)(uintptr_t)ticket);
    int failed;
    do failed = kevent(w->engine.queue, &change, 1, NULL, 0, NULL) < 0; while (failed && errno == EINTR);
    return !failed;
}

static int engine_open(Waiter *w) {
    w->engine.queue = kqueue();
    if (w->engine.queue < 0) return 0;
    fcntl(w->engine.queue, F_SETFD, FD_CLOEXEC);
    return engine_change(w, STOP, EVFILT_USER, EV_ADD, 0, 0, STOP);
}

static void engine_close(Waiter *w) { close(w->engine.queue); }

static int engine_watch(Waiter *w, Socket *s, int slot) {
    int filter = w->slots[slot].write ? EVFILT_WRITE : EVFILT_READ;
    return engine_change(w, (uintptr_t)s->sock, filter, EV_ADD | EV_ONESHOT, 0, 0, ticket_of(w, slot));
}

static void engine_arm(Waiter *w, i64 at) {
    /* A report that comes too early only sets the timer again. */
    i64 left = at - now_ms();
    left = left < 1 ? 1 : left > 1000000 ? 1000000 : left;
    if (!engine_change(w, TIMER, EVFILT_TIMER, EV_ADD | EV_ONESHOT, 0, left, TIMER)) waiter_fails("cannot set a timer");
}

/* Without EV_CLEAR this wakes every thread, now and later. */
static void engine_stop(Waiter *w) { engine_change(w, STOP, EVFILT_USER, 0, NOTE_TRIGGER, 0, STOP); }

static Ticket engine_wait(Waiter *w, i64 end) {
    struct kevent event;
    int ms = time_left(end);
    struct timespec left = {.tv_sec = ms / 1000, .tv_nsec = ms % 1000 * 1000000L};
    int n = kevent(w->engine.queue, NULL, 0, &event, 1, ms < 0 ? NULL : &left);
    return n > 0 ? (Ticket)(uintptr_t)event.udata : NOTHING;
}
#endif
