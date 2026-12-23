/* Minimal filesystem adapter for QED std/fs. */
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#include <io.h>
#include <sys/stat.h>
#else
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
#endif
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
