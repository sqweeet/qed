/* The message of a failure. What the program printed so far goes out first, so
 * nothing is lost and a terminal shows it in order. One write, so the messages
 * of two threads do not mix. */
static inline void qed_say_text(const char *s, size_t n) {
#ifdef _WIN32
    qed_whole(s, n);
#else
    fwrite(s, 1, n, stderr);
#endif
}

static inline void qed_say(const char *m) {
    fflush(stdout);
    qed_say_text(m, strlen(m));
}
