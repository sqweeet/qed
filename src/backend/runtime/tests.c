
/* A test binary runs its tests in order. `qedc test` sets QED_TESTS=from:to to
   run a part of them, for instance the ones after a test that failed. */
static int tests_end = -1;

int qed_rt_first_test(void) {
    const char *range = getenv("QED_TESTS");
    int first = 0;
    if (range && sscanf(range, "%d:%d", &first, &tests_end) != 2) first = 0;
    return first;
}

/* Flushed at once: the next test may crash, and qedc counts these lines. */
void qed_rt_test_passed(const char *title, i64 index) {
    printf("[PASS] %s\n", title);
    fflush(stdout);
    if (index + 1 == tests_end) exit(0);
}
