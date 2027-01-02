/* One write for a whole text to stderr. On Windows the streams of C cannot do
 * that: without a buffer `fwrite` sends pairs of bytes and then the last byte,
 * and text mode cuts what is longer than 5 KB. Another thread could print in
 * between. No headers here, because generated C includes this text too. */
#if defined(_WIN32)
void *qed_whole_stream(unsigned) __asm__("__acrt_iob_func");
int qed_whole_flush(void *) __asm__("fflush");
int qed_whole_number(void *) __asm__("_fileno");
long long qed_whole_handle(int) __asm__("_get_osfhandle");
int qed_whole_write(void *, const void *, unsigned, unsigned *, void *) __asm__("WriteFile");
void *qed_whole_alloc(unsigned long long) __asm__("malloc");
void qed_whole_free(void *) __asm__("free");

static inline void qed_whole(const char *s, unsigned long long n) {
    void *stream = qed_whole_stream(2);
    qed_whole_flush(stream);
    void *file = (void *)qed_whole_handle(qed_whole_number(stream));
    /* A line ends with CR LF, as in text mode. */
    unsigned long long size = n;
    for (unsigned long long i = 0; i < n; i++) size += s[i] == '\n';
    char small[1024], *text = size <= sizeof small ? small : qed_whole_alloc(size);
    const char *from = s;
    if (text) {
        char *to = text;
        for (unsigned long long i = 0; i < n; i++) {
            if (s[i] == '\n') *to++ = '\r';
            *to++ = s[i];
        }
        from = text;
    } else {
        size = n; /* no memory: better with bare line breaks than not at all */
    }
    while (size) {
        unsigned sent = 0;
        if (!qed_whole_write(file, from, size < 1u << 30 ? (unsigned)size : 1u << 30, &sent, (void *)0) || !sent) break;
        from += sent;
        size -= sent;
    }
    if (text != small) qed_whole_free(text);
}
#endif
