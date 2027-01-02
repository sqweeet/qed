
/* Text of std/io for stderr: with its line break in one write, so the lines of
 * two threads do not mix. */
void qed_io_eprint(const char *s, long long line) {
    size_t n = strlen(s);
    char small[512], *text = n < sizeof small ? small : line ? malloc(n + 1) : NULL;
    if (line && text) {
        memcpy(text, s, n);
        text[n] = '\n';
        qed_say_text(text, n + 1);
    } else {
        qed_say_text(s, n);
        if (line) qed_say_text("\n", 1);
    }
    if (text != small) free(text);
}
