/* Filesystem and stream adapter for QED std/fs, std/io and std/bytes. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE /* getline and getc_unlocked under -std=c99 */
#endif
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#include <fcntl.h>
#include <io.h>
#include <sys/stat.h>
#else
#include <dirent.h>
#include <fcntl.h>
#include <poll.h>
#include <sys/stat.h>
#include <unistd.h>
#endif
#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct QedFsDir {
    int status; /* 0 ok, 1 not found, 2 read error */
#ifdef _WIN32
    HANDLE handle;
    WIN32_FIND_DATAA entry;
    int has_entry;
    int finished;
#else
    DIR *dir;
#endif
} QedFsDir;

static int qed_fs_kind(const char *path) {
    if (!path || !path[0]) return 0;
#ifdef _WIN32
    struct _stat st;
    if (_stat(path, &st) != 0) return 0;
    if ((st.st_mode & _S_IFMT) == _S_IFREG) return 1;
    if ((st.st_mode & _S_IFMT) == _S_IFDIR) return 2;
#else
    struct stat st;
    if (stat(path, &st) != 0) return 0;
    if (S_ISREG(st.st_mode)) return 1;
    if (S_ISDIR(st.st_mode)) return 2;
#endif
    return 0;
}

/* Moves a file or directory and replaces an existing file, on every target. */
int qed_fs_rename(const char *from, const char *to) {
#ifdef _WIN32
    return MoveFileExA(from, to, MOVEFILE_REPLACE_EXISTING | MOVEFILE_COPY_ALLOWED) ? 1 : 0;
#else
    return rename(from, to) == 0;
#endif
}

int qed_fs_is_file(const char *path) {
    return qed_fs_kind(path) == 1 ? 1 : 0;
}

int qed_fs_is_dir(const char *path) {
    return qed_fs_kind(path) == 2 ? 1 : 0;
}

// Inspect the open handle. Seeking to the end of a directory can yield a
// directory cookie rather than a usable byte count on Linux filesystems.
int64_t qed_fs_read_size(FILE *file) {
    if (!file) return -1;
#ifdef _WIN32
    struct _stat64 st;
    if (_fstat64(_fileno(file), &st) != 0 ||
        (st.st_mode & _S_IFMT) != _S_IFREG) return -1;
#else
    struct stat st;
    if (fstat(fileno(file), &st) != 0 || !S_ISREG(st.st_mode)) return -1;
#endif
    return (int64_t)st.st_size;
}

int qed_fs_mkdir(const char *path) {
    if (!path || !path[0]) return 0;
#ifdef _WIN32
    if (CreateDirectoryA(path, NULL)) return 1;
    if (GetLastError() == ERROR_ALREADY_EXISTS && qed_fs_is_dir(path)) return 1;
    return 0;
#else
    if (mkdir(path, 0777) == 0) return 1;
    if (errno == EEXIST && qed_fs_is_dir(path)) return 1;
    return 0;
#endif
}

int qed_fs_remove_file(const char *path) {
    if (!path || !path[0]) return 0;
#ifdef _WIN32
    DWORD attrs = GetFileAttributesA(path);
    if (attrs == INVALID_FILE_ATTRIBUTES) return 0;
    if (attrs & FILE_ATTRIBUTE_DIRECTORY) {
        if (!(attrs & FILE_ATTRIBUTE_REPARSE_POINT)) return 0;
        return RemoveDirectoryA(path) ? 1 : 0;
    }
    return DeleteFileA(path) ? 1 : 0;
#else
    return unlink(path) == 0 ? 1 : 0;
#endif
}

int qed_fs_remove_dir(const char *path) {
    if (!path || !path[0]) return 0;
#ifdef _WIN32
    DWORD attrs = GetFileAttributesA(path);
    if (attrs == INVALID_FILE_ATTRIBUTES ||
        !(attrs & FILE_ATTRIBUTE_DIRECTORY) ||
        (attrs & FILE_ATTRIBUTE_REPARSE_POINT)) {
        return 0;
    }
    return RemoveDirectoryA(path) ? 1 : 0;
#else
    return rmdir(path) == 0 ? 1 : 0;
#endif
}

static int qed_fs_copy_impl(const char *src, const char *dst) {
    if (!src || !dst || !src[0] || !dst[0]) return 0;
    if (!qed_fs_is_file(src)) return 0;
    unsigned char buf[4096];
#ifdef _WIN32
    HANDLE in = CreateFileA(src, GENERIC_READ, FILE_SHARE_READ, NULL,
                            OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    if (in == INVALID_HANDLE_VALUE) return 0;
    HANDLE out = CreateFileA(dst, GENERIC_WRITE, 0, NULL, CREATE_NEW,
                             FILE_ATTRIBUTE_NORMAL, NULL);
    if (out == INVALID_HANDLE_VALUE) {
        CloseHandle(in);
        return 0;
    }
    int ok = 1;
    for (;;) {
        DWORD got = 0;
        if (!ReadFile(in, buf, (DWORD)sizeof(buf), &got, NULL)) { ok = 0; break; }
        if (got == 0) break;
        DWORD off = 0;
        while (off < got) {
            DWORD wrote = 0;
            if (!WriteFile(out, buf + off, got - off, &wrote, NULL) || wrote == 0) {
                ok = 0;
                break;
            }
            off += wrote;
        }
        if (!ok) break;
    }
    if (!CloseHandle(out)) ok = 0;
    CloseHandle(in);
    if (!ok) DeleteFileA(dst);
    return ok ? 1 : 0;
#else
    int in = open(src, O_RDONLY);
    if (in < 0) return 0;
    int out = open(dst, O_WRONLY | O_CREAT | O_EXCL, 0666);
    if (out < 0) {
        close(in);
        return 0;
    }
    int ok = 1;
    for (;;) {
        ssize_t r = read(in, buf, sizeof(buf));
        if (r < 0) {
            if (errno == EINTR) continue;
            ok = 0;
            break;
        }
        if (r == 0) break;
        size_t off = 0;
        while (off < (size_t)r) {
            ssize_t w = write(out, buf + off, (size_t)r - off);
            if (w < 0) {
                if (errno == EINTR) continue;
                ok = 0;
                break;
            }
            if (w == 0) {
                ok = 0;
                break;
            }
            off += (size_t)w;
        }
        if (!ok) break;
    }
    if (close(out) != 0) ok = 0;
    close(in);
    if (!ok) unlink(dst);
    return ok ? 1 : 0;
#endif
}

int qed_fs_copy_file(const char *src, const char *dst) {
    return qed_fs_copy_impl(src, dst);
}

void *qed_fs_dir_open(const char *path) {
    QedFsDir *ctx = (QedFsDir *)calloc(1, sizeof(QedFsDir));
    if (!ctx) return NULL;
    if (!path || !path[0]) {
        ctx->status = 1;
        return ctx;
    }
#ifdef _WIN32
    ctx->handle = INVALID_HANDLE_VALUE;
    DWORD attrs = GetFileAttributesA(path);
    if (attrs == INVALID_FILE_ATTRIBUTES) {
        DWORD err = GetLastError();
        ctx->status = (err == ERROR_FILE_NOT_FOUND || err == ERROR_PATH_NOT_FOUND) ? 1 : 2;
        return ctx;
    }
    if (!(attrs & FILE_ATTRIBUTE_DIRECTORY)) {
        ctx->status = 2;
        return ctx;
    }
    size_t len = strlen(path);
    if (len > (size_t)-1 - 3) { ctx->status = 2; return ctx; }
    char *pat = (char *)malloc(len + 3);
    if (!pat) { ctx->status = 2; return ctx; }
    memcpy(pat, path, len);
    size_t k = len;
    if (pat[k - 1] != '\\' && pat[k - 1] != '/') pat[k++] = '\\';
    pat[k++] = '*';
    pat[k] = '\0';
    HANDLE h = FindFirstFileA(pat, &ctx->entry);
    if (h == INVALID_HANDLE_VALUE) {
        DWORD err = GetLastError();
        free(pat);
        if (err == ERROR_FILE_NOT_FOUND) {
            ctx->finished = 1;
        } else {
            ctx->status = 2;
        }
        return ctx;
    }
    free(pat);
    ctx->handle = h;
    ctx->has_entry = 1;
    return ctx;
#else
    DIR *d = opendir(path);
    if (!d) {
        ctx->status = (errno == ENOENT) ? 1 : 2;
        return ctx;
    }
    ctx->dir = d;
    return ctx;
#endif
}

const char *qed_fs_dir_next(void *p) {
    QedFsDir *ctx = (QedFsDir *)p;
    if (!ctx || ctx->status != 0) return NULL;
    for (;;) {
#ifdef _WIN32
        if (!ctx->has_entry) {
            if (ctx->finished) return NULL;
            if (!FindNextFileA(ctx->handle, &ctx->entry)) {
                DWORD err = GetLastError();
                ctx->finished = 1;
                if (err != ERROR_NO_MORE_FILES) ctx->status = 2;
                return NULL;
            }
        }
        ctx->has_entry = 0;
        const char *name = ctx->entry.cFileName;
#else
        errno = 0;
        struct dirent *entry = readdir(ctx->dir);
        if (!entry) {
            if (errno != 0) ctx->status = 2;
            return NULL;
        }
        const char *name = entry->d_name;
#endif
        if (strcmp(name, ".") == 0 || strcmp(name, "..") == 0) continue;
        return name;
    }
}

int qed_fs_dir_status(void *p) {
    QedFsDir *ctx = (QedFsDir *)p;
    return ctx ? ctx->status : 2;
}

void qed_fs_dir_free(void *p) {
    QedFsDir *ctx = (QedFsDir *)p;
    if (!ctx) return;
#ifdef _WIN32
    if (ctx->handle != NULL && ctx->handle != INVALID_HANDLE_VALUE) FindClose(ctx->handle);
#else
    if (ctx->dir) closedir(ctx->dir);
#endif
    free(ctx);
}

/* --- Streams --- */

void *qed_io_stdin(void) { return stdin; }
void *qed_io_stdout(void) { return stdout; }
void *qed_io_stderr(void) { return stderr; }

/* A prompt printed without a line break must show up before the program waits
 * for the answer. Flushing for a pipe would cost a system call per line. */
static void qed_io_before_wait(FILE *file) {
    static int known = -1;
    if (file != stdin) return;
    int terminal = __atomic_load_n(&known, __ATOMIC_RELAXED);
    if (terminal < 0) {
#ifdef _WIN32
        terminal = _isatty(_fileno(stdin)) != 0;
#else
        terminal = isatty(fileno(stdin)) != 0;
#endif
        __atomic_store_n(&known, terminal, __ATOMIC_RELAXED);
    }
    if (terminal) fflush(stdout);
#ifdef __GLIBC__
    /* A thread that waits inside of the stream would keep its lock, and the
     * end of the program needs that. */
    flockfile(file);
    int empty = file->_IO_read_ptr == file->_IO_read_end && !feof_unlocked(file);
    funlockfile(file);
    struct pollfd wait = {fileno(file), POLLIN, 0};
    if (empty) while (poll(&wait, 1, -1) < 0 && errno == EINTR) {}
#endif
}

static char *qed_io_line_in(FILE *file, char **buffer, size_t *size) {
    char *line = *buffer;
    size_t room = *size;
    qed_io_before_wait(file);
#ifdef _WIN32
    size_t length = 0;
    int c;
    while ((c = getc(file)) != EOF) {
        if (length + 2 > room) {
            size_t bigger = room ? room * 2 : 256;
            char *moved = (char *)realloc(line, bigger);
            if (!moved) abort();
            line = moved;
            room = bigger;
        }
        line[length++] = (char)c;
        if (c == '\n') break;
    }
    *buffer = line;
    *size = room;
    if (length == 0) return NULL;
#else
    errno = 0;
    ssize_t got = getline(&line, &room, file);
    *buffer = line;
    *size = room;
    if (got < 0) {
        if (errno == ENOMEM) abort();
        return NULL;
    }
    size_t length = (size_t)got;
#endif
    if (length && line[length - 1] == '\n') {
        length--;
        if (length && line[length - 1] == '\r') length--;
    }
    char *copy = (char *)malloc(length + 1);
    if (!copy) abort();
    memcpy(copy, line, length);
    copy[length] = 0;
    return copy;
}

/* A copy of the next line without its \n or \r\n for the caller to free, or
 * NULL when nothing is left. The buffer stays for the next line; a second
 * thread that reads at the same time brings its own. */
char *qed_io_line(FILE *file) {
    static char *line;
    static size_t room;
    static char busy;
    if (!__atomic_test_and_set(&busy, __ATOMIC_ACQUIRE)) {
        char *copy = qed_io_line_in(file, &line, &room);
        __atomic_clear(&busy, __ATOMIC_RELEASE);
        return copy;
    }
    char *own = NULL;
    size_t own_room = 0;
    char *copy = qed_io_line_in(file, &own, &own_room);
    free(own);
    return copy;
}

/* At most `most` bytes of the next line for the caller to free. The line break
 * is taken from the stream when it fits and is not part of the text. */
char *qed_io_line_part(FILE *file, int64_t most) {
    int64_t length = 0, room = most < 120 ? most : 120;
    char *text = (char *)malloc((size_t)room + 1);
    if (!text) abort();
    qed_io_before_wait(file);
#ifndef _WIN32
    flockfile(file);
#endif
    while (length < most) {
#ifdef _WIN32
        int c = getc(file);
#else
        int c = getc_unlocked(file);
#endif
        if (c == EOF || c == '\n') break;
        if (length == room) {
            room = room > most / 2 ? most : room * 2;
            text = (char *)realloc(text, (size_t)room + 1);
            if (!text) abort();
        }
        text[length++] = (char)c;
    }
#ifndef _WIN32
    funlockfile(file);
#endif
    text[length] = 0;
    return text;
}

/* Everything left in the stream with a terminator, for the caller to free, or
 * NULL when reading failed. The size of a regular file is only a first guess:
 * pipes have none, and files under /proc report zero. */
char *qed_io_read_all(FILE *file, int64_t *length) {
    int64_t guess = qed_fs_read_size(file);
    size_t room = guess > 0 && (uint64_t)guess < SIZE_MAX / 2 ? (size_t)guess + 2 : 65536;
    size_t used = 0;
    char *text = (char *)malloc(room);
    if (!text) return NULL;
    for (;;) {
        size_t got = fread(text + used, 1, room - used - 1, file);
        used += got;
        if (got == 0) break;
        if (room - used < 2) {
            char *moved = room > SIZE_MAX / 2 ? NULL : (char *)realloc(text, room * 2);
            if (!moved) { free(text); return NULL; }
            text = moved;
            room *= 2;
        }
    }
    if (ferror(file)) { free(text); return NULL; }
    text[used] = 0;
    *length = (int64_t)used;
    return text;
}

/* The same for a path. On failure *length is -1 when the file cannot be opened
 * and -2 when it cannot be read. */
char *qed_fs_read(const char *path, int64_t *length) {
    *length = -1;
    FILE *file = path ? fopen(path, "rb") : NULL;
    if (!file) return NULL;
    char *text = qed_io_read_all(file, length);
    fclose(file);
    if (!text) *length = -2;
    return text;
}

/* Windows changes line ends in text mode, which would damage binary data. */
void qed_io_binary_stdin(void) {
#ifdef _WIN32
    _setmode(_fileno(stdin), _O_BINARY);
#endif
}

/* Writes a whole file. Returns 0, or 1 no such directory, 2 not permitted,
 * 3 no space left, 4 anything else. A full disk may only show at close. */
int64_t qed_fs_write(const char *path, const char *mode, const char *data, int64_t length) {
    errno = 0;
    FILE *file = path ? fopen(path, mode) : NULL;
    int failed = 0;
    if (file) {
        if (length > 0 && fwrite(data, 1, (size_t)length, file) != (size_t)length) failed = errno ? errno : -1;
        if (fclose(file) != 0 && !failed) failed = errno ? errno : -1;
    } else {
        failed = errno ? errno : -1;
    }
    if (!failed) return 0;
    if (failed == ENOENT || failed == ENOTDIR) return 1;
    if (failed == EACCES || failed == EPERM || failed == EROFS || failed == EISDIR) return 2;
    if (failed == ENOSPC || failed == EFBIG) return 3;
    return 4;
}
