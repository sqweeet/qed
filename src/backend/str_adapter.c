/* Pieces of a text for QED std/str and std/strbuf.
 *
 * A str has no stored length, so a piece that starts past its end has to be
 * noticed by looking for the terminator. Looking from the start of the text
 * every time makes cutting a file into lines quadratic. Therefore the texts
 * that were cut last are remembered together with how far they are known to
 * go, and every byte before that point is read once. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* These many bytes are read again on every call, at the start of the text and
 * before the piece, because the memory of a remembered text may be freed and
 * hold a shorter one by now. Only a start more than this far behind such a
 * text, itself longer than this, goes unnoticed. */
#define QED_STR_NEAR 1024
#define QED_STR_SEEN 4

typedef struct QedStrSeen {
    const char *text;
    size_t sure; /* text[0..sure) has no terminator */
} QedStrSeen;

/* QED programs have one thread, so plain statics are enough. __thread would
 * tie Windows programs to another DLL. */
static QedStrSeen *qed_str_seen(const char *text) {
    static QedStrSeen seen[QED_STR_SEEN];
    static unsigned next;
    for (int i = 0; i < QED_STR_SEEN; i++) {
        if (seen[i].text == text) return &seen[i];
    }
    QedStrSeen *entry = &seen[next++ % QED_STR_SEEN];
    entry->text = text;
    entry->sure = 0;
    return entry;
}

/* How many bytes of text[from..to) lie before the terminator, or -1 when the
 * text ends before `from`. Needs 0 <= from <= to and reads nothing behind the
 * terminator. */
int64_t qed_str_piece(const char *text, int64_t from, int64_t to) {
    size_t start = (size_t)from, end = (size_t)to, back = 0;
    QedStrSeen *entry = NULL;
    if (start > QED_STR_NEAR) {
        back = start - QED_STR_NEAR;
        if (memchr(text, 0, QED_STR_NEAR)) return -1;
        entry = qed_str_seen(text);
        if (entry->sure < back) {
            const char *hit = memchr(text + entry->sure, 0, back - entry->sure);
            entry->sure = hit ? (size_t)(hit - text) : back;
            if (hit) return -1;
        }
    }
    const char *hit = memchr(text + back, 0, end - back);
    size_t stop = hit ? (size_t)(hit - text) : end;
    if (entry && (hit || entry->sure < stop)) entry->sure = stop;
    return stop < start ? -1 : (int64_t)(stop - start);
}
