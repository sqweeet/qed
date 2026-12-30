/* The message of a failure. What the program printed so far goes out first, so
 * nothing is lost and a terminal shows it in order. One call, so the messages
 * of two threads do not mix. */
static inline void qed_say(const char *m) {
    fflush(stdout);
    fputs(m, stderr);
}
