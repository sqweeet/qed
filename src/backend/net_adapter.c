/* Minimal synchronous libcurl adapter for QED std/net.
 * No curl_global_init/cleanup: the host process owns libcurl global state.
 * In-memory responses are copied into QED-owned buffers before cleanup.
 * File downloads go to an exclusive sibling file until the transfer succeeds. */
#ifndef _WIN32
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#endif

#include <curl/curl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <limits.h>
#include <errno.h>
#include <sys/stat.h>
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#include <io.h>
#include <fcntl.h>
#else
#include <pthread.h>
#include <unistd.h>
#endif

#define QED_BODY_LIMIT (4u * 1024u * 1024u)
#define QED_HDR_LIMIT  (64u * 1024u)

typedef struct QedHttpCtx {
    CURL *curl;
    struct curl_slist *headers;
    unsigned char *body;
    size_t body_len;
    size_t body_cap;
    unsigned char *hdr;
    size_t hdr_len;
    size_t hdr_cap;
    int too_large;
    int alloc_failed;
    long status;
    long hdr_status;
    FILE *download_fp;
    char *download_tmp;
    const char *download_dest;
    int file_failed;
} QedHttpCtx;

static int grow_buf(unsigned char **buf, size_t *cap, size_t need, size_t limit) {
    if (need > limit) return 0;
    if (*cap >= need) return 1;
    size_t ncap = *cap ? *cap : 256u;
    while (ncap < need) {
        if (ncap > limit / 2u) {
            ncap = limit;
        } else {
            ncap *= 2u;
        }
        if (ncap < need && ncap == limit) break;
    }
    if (ncap < need) return 0;
    unsigned char *p = (unsigned char *)realloc(*buf, ncap);
    if (!p) return 0;
    *buf = p;
    *cap = ncap;
    return 1;
}

static size_t qed_write_cb(char *ptr, size_t size, size_t nmemb, void *userdata) {
    if (size != 0 && nmemb > SIZE_MAX / size) return 0;
    size_t n = size * nmemb;
    QedHttpCtx *ctx = (QedHttpCtx *)userdata;
    if (!ctx || ctx->too_large) return 0;
    if (n > QED_BODY_LIMIT || ctx->body_len > QED_BODY_LIMIT - n) {
        ctx->too_large = 1;
        return 0;
    }
    size_t need = ctx->body_len + n;
    if (!grow_buf(&ctx->body, &ctx->body_cap, need, QED_BODY_LIMIT)) {
        ctx->alloc_failed = 1;
        return 0;
    }
    if (n > 0) memcpy(ctx->body + ctx->body_len, ptr, n);
    ctx->body_len = need;
    return n;
}

static void qed_parse_status_line(QedHttpCtx *ctx, const char *line, size_t n) {
    size_t i = 5;
    ctx->hdr_status = 0;
    while (i < n && line[i] != ' ' && line[i] != '\t' &&
           line[i] != '\r' && line[i] != '\n') {
        i++;
    }
    while (i < n && (line[i] == ' ' || line[i] == '\t')) i++;
    int value = 0;
    int digits = 0;
    while (i < n && digits < 3 && line[i] >= '0' && line[i] <= '9') {
        value = value * 10 + (line[i] - '0');
        i++;
        digits++;
    }
    if (digits == 3) ctx->hdr_status = (long)value;
}

static size_t qed_header_cb(char *ptr, size_t size, size_t nmemb, void *userdata) {
    if (size != 0 && nmemb > SIZE_MAX / size) return 0;
    size_t n = size * nmemb;
    QedHttpCtx *ctx = (QedHttpCtx *)userdata;
    if (!ctx || ctx->too_large) return 0;
    if (n >= 5 && memcmp(ptr, "HTTP/", 5) == 0) {
        /* New response block (100 Continue/CONNECT/final): discard previous. */
        ctx->hdr_len = 0;
        qed_parse_status_line(ctx, ptr, n);
        return n;
    }
    if (n > QED_HDR_LIMIT || ctx->hdr_len > QED_HDR_LIMIT - n) {
        ctx->too_large = 1;
        return 0;
    }
    size_t need = ctx->hdr_len + n;
    if (!grow_buf(&ctx->hdr, &ctx->hdr_cap, need, QED_HDR_LIMIT)) {
        ctx->alloc_failed = 1;
        return 0;
    }
    if (n > 0) memcpy(ctx->hdr + ctx->hdr_len, ptr, n);
    ctx->hdr_len = need;
    return n;
}

static int qed_tls_curl_code(CURLcode code) {
    switch (code) {
        case CURLE_SSL_CONNECT_ERROR:
        case CURLE_SSL_ENGINE_NOTFOUND:
        case CURLE_SSL_ENGINE_SETFAILED:
        case CURLE_SSL_CERTPROBLEM:
        case CURLE_SSL_CIPHER:
        case CURLE_PEER_FAILED_VERIFICATION:
        case CURLE_USE_SSL_FAILED:
        case CURLE_SSL_ENGINE_INITFAILED:
        case CURLE_SSL_CACERT_BADFILE:
        case CURLE_SSL_SHUTDOWN_FAILED:
        case CURLE_SSL_CRL_BADFILE:
        case CURLE_SSL_ISSUER_ERROR:
        case CURLE_SSL_PINNEDPUBKEYNOTMATCH:
        case CURLE_SSL_INVALIDCERTSTATUS:
            return 1;
        default:
            return 0;
    }
}

static void qed_download_cleanup(QedHttpCtx *ctx) {
    if (ctx->download_fp) fclose(ctx->download_fp);
    if (ctx->download_tmp) {
        remove(ctx->download_tmp);
        free(ctx->download_tmp);
    }
    ctx->download_fp = NULL;
    ctx->download_tmp = NULL;
    ctx->download_dest = NULL;
}

/* Keep the temporary file on the same filesystem as the final destination.
 * Do not record its name for cleanup until exclusive creation succeeds. */
static int qed_open_temp(QedHttpCtx *ctx) {
    size_t len = strlen(ctx->download_dest);
    if (len > SIZE_MAX - 40) return 0;
    char *name = malloc(len + 40);
    if (!name) return 0;
    int fd = -1;
#ifdef _WIN32
    for (unsigned i = 0; i < 128; i++) {
        snprintf(name, len + 40, "%s.tmp.%08lx.%08lx.%u", ctx->download_dest,
                 GetCurrentProcessId(), GetTickCount(), i);
        fd = _open(name, _O_CREAT | _O_EXCL | _O_WRONLY | _O_BINARY, _S_IREAD | _S_IWRITE);
        if (fd >= 0 || errno != EEXIST) break;
    }
#else
    memcpy(name, ctx->download_dest, len);
    memcpy(name + len, ".tmp.XXXXXX", sizeof(".tmp.XXXXXX"));
    fd = mkstemp(name);
#endif
    if (fd < 0) {
        free(name);
        return 0;
    }
    ctx->download_tmp = name;
#ifdef _WIN32
    ctx->download_fp = _fdopen(fd, "wb");
    if (!ctx->download_fp) _close(fd);
#else
    ctx->download_fp = fdopen(fd, "wb");
    if (!ctx->download_fp) close(fd);
#endif
    return ctx->download_fp != NULL;
}

static int qed_replace_file(const char *tmp, const char *dest) {
#ifdef _WIN32
    return MoveFileExA(tmp, dest,
                       MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH) ? 1 : 0;
#else
    return rename(tmp, dest) == 0 ? 1 : 0;
#endif
}

static size_t qed_download_write_cb(char *ptr, size_t size, size_t nmemb,
                                    void *userdata) {
    if (size != 0 && nmemb > SIZE_MAX / size) return 0;
    size_t n = size * nmemb;
    QedHttpCtx *ctx = (QedHttpCtx *)userdata;
    if (!ctx || ctx->too_large || ctx->file_failed) return 0;
    /* Non-2xx bodies are ordinary responses; keep the destination untouched. */
    if (ctx->hdr_status < 200 || ctx->hdr_status > 299) return n;
    if ((!ctx->download_fp && !qed_open_temp(ctx)) ||
        (n > 0 && fwrite(ptr, 1, n, ctx->download_fp) != n)) {
        ctx->file_failed = 1;
        return 0;
    }
    return n;
}

static long long qed_http_result_code(QedHttpCtx *ctx, CURLcode res) {
    if (ctx->too_large) return 3;
    if (ctx->alloc_failed) return 4;
    if (ctx->file_failed) return 6;
    if (res == CURLE_OK) return 0;
    if (res == CURLE_OPERATION_TIMEDOUT) return 1;
    if (qed_tls_curl_code(res)) return 2;
    if (res == CURLE_URL_MALFORMAT) return 5;
    return 4;
}

static long long qed_http_finish_status(QedHttpCtx *ctx, CURL *h) {
    long http_code = 0;
    if (curl_easy_getinfo(h, CURLINFO_RESPONSE_CODE, &http_code) != CURLE_OK) {
        return 4;
    }
    if (http_code <= 0) return 4;
    ctx->status = http_code;
    return 0;
}

#define QED_SETOPT(h, opt, val) do { \
    CURLcode _qrc = curl_easy_setopt((h), (opt), (val)); \
    if (_qrc != CURLE_OK) return 4; \
} while (0)

/* The first handle also sets libcurl up, which older versions cannot do in two
 * threads at once. */
static CURL *qed_http_handle(void) {
#ifdef _WIN32
    static SRWLOCK gate = SRWLOCK_INIT;
    AcquireSRWLockExclusive(&gate);
    CURL *handle = curl_easy_init();
    ReleaseSRWLockExclusive(&gate);
#else
    static pthread_mutex_t gate = PTHREAD_MUTEX_INITIALIZER;
    pthread_mutex_lock(&gate);
    CURL *handle = curl_easy_init();
    pthread_mutex_unlock(&gate);
#endif
    return handle;
}

static long long qed_http_prepare(QedHttpCtx *ctx, const char *url,
                                  long long timeout_ms) {
    if (ctx->curl) {
        curl_easy_cleanup(ctx->curl);
        ctx->curl = NULL;
    }
    qed_download_cleanup(ctx);
    ctx->body_len = 0;
    ctx->hdr_len = 0;
    ctx->too_large = 0;
    ctx->alloc_failed = 0;
    ctx->status = 0;
    ctx->hdr_status = 0;
    ctx->file_failed = 0;

    CURL *h = qed_http_handle();
    if (!h) return 4;
    ctx->curl = h;

    QED_SETOPT(h, CURLOPT_URL, url);
    QED_SETOPT(h, CURLOPT_NOSIGNAL, 1L);
    QED_SETOPT(h, CURLOPT_FOLLOWLOCATION, 0L);
    QED_SETOPT(h, CURLOPT_MAXREDIRS, 0L);
    QED_SETOPT(h, CURLOPT_TIMEOUT_MS, (long)timeout_ms);
    QED_SETOPT(h, CURLOPT_CONNECTTIMEOUT_MS, (long)timeout_ms);
    QED_SETOPT(h, CURLOPT_WRITEFUNCTION, qed_write_cb);
    QED_SETOPT(h, CURLOPT_WRITEDATA, ctx);
    QED_SETOPT(h, CURLOPT_HEADERFUNCTION, qed_header_cb);
    QED_SETOPT(h, CURLOPT_HEADERDATA, ctx);
    if (ctx->headers) QED_SETOPT(h, CURLOPT_HTTPHEADER, ctx->headers);
    QED_SETOPT(h, CURLOPT_SSL_VERIFYPEER, 1L);
    QED_SETOPT(h, CURLOPT_SSL_VERIFYHOST, 2L);

#if LIBCURL_VERSION_NUM >= 0x075500
    QED_SETOPT(h, CURLOPT_PROTOCOLS_STR, "http,https");
#else
    QED_SETOPT(h, CURLOPT_PROTOCOLS, (long)(CURLPROTO_HTTP | CURLPROTO_HTTPS));
#endif

    const char *ca = getenv("QED_NET_CA_FILE");
    if (ca && ca[0] != '\0') {
        CURLcode rc = curl_easy_setopt(h, CURLOPT_CAINFO, ca);
        if (rc != CURLE_OK) return 2;
    }
    return 0;
}

void *qed_http_new(void) {
    QedHttpCtx *ctx = (QedHttpCtx *)calloc(1, sizeof(QedHttpCtx));
    return (void *)ctx;
}

void qed_http_free(void *p) {
    QedHttpCtx *ctx = (QedHttpCtx *)p;
    if (!ctx) return;
    if (ctx->curl) curl_easy_cleanup(ctx->curl);
    qed_download_cleanup(ctx);
    if (ctx->headers) curl_slist_free_all(ctx->headers);
    free(ctx->body);
    free(ctx->hdr);
    free(ctx);
}

long long qed_http_add_header(void *p, const char *line) {
    QedHttpCtx *ctx = (QedHttpCtx *)p;
    if (!ctx || !line || line[0] == '\0' ||
        strchr(line, '\r') || strchr(line, '\n')) {
        return 0;
    }
    struct curl_slist *next = curl_slist_append(ctx->headers, line);
    if (!next) return 0;
    ctx->headers = next;
    return 1;
}

long long qed_http_request(void *p, const char *method, const char *url,
                           const char *body, long long body_len,
                           long long timeout_ms) {
    QedHttpCtx *ctx = (QedHttpCtx *)p;
    if (!ctx || !method || !url || body_len < 0 ||
        (body_len > 0 && !body) || timeout_ms < 1 || timeout_ms > 60000) {
        return 4;
    }
    long long rc = qed_http_prepare(ctx, url, timeout_ms);
    if (rc != 0) return rc;
    CURL *h = ctx->curl;

    if (strcmp(method, "GET") == 0) {
        QED_SETOPT(h, CURLOPT_HTTPGET, 1L);
    } else if (strcmp(method, "HEAD") == 0) {
        QED_SETOPT(h, CURLOPT_NOBODY, 1L);
    } else {
        const char *payload = body ? body : "";
        QED_SETOPT(h, CURLOPT_CUSTOMREQUEST, method);
        QED_SETOPT(h, CURLOPT_POSTFIELDSIZE_LARGE, (curl_off_t)body_len);
        QED_SETOPT(h, CURLOPT_POSTFIELDS, payload);
    }

    CURLcode res = curl_easy_perform(h);
    long long code = qed_http_result_code(ctx, res);
    if (code != 0) return code;
    return qed_http_finish_status(ctx, h);
}

long long qed_http_download(void *p, const char *url, const char *path,
                            long long timeout_ms) {
    QedHttpCtx *ctx = (QedHttpCtx *)p;
    if (!ctx || !url || !path || path[0] == '\0' ||
        timeout_ms < 1 || timeout_ms > 60000) {
        return 4;
    }
    long long rc = qed_http_prepare(ctx, url, timeout_ms);
    if (rc != 0) return rc;
    CURL *h = ctx->curl;
    ctx->download_dest = path;

    QED_SETOPT(h, CURLOPT_WRITEFUNCTION, qed_download_write_cb);

    long long code = qed_http_result_code(ctx, curl_easy_perform(h));
    if (code == 0) code = qed_http_finish_status(ctx, h);
    if (code == 0 && ctx->status >= 200 && ctx->status < 300) {
        /* A 204 or a zero-length 200 may never invoke the write callback. */
        if (!ctx->download_fp && !qed_open_temp(ctx)) {
            code = 6;
        } else {
            int failed = ferror(ctx->download_fp);
            if (fclose(ctx->download_fp) != 0) failed = 1;
            ctx->download_fp = NULL;
            if (failed || !qed_replace_file(ctx->download_tmp, path)) {
                code = 6;
            } else {
                free(ctx->download_tmp);
                ctx->download_tmp = NULL;
            }
        }
    }
    qed_download_cleanup(ctx);
    return code;
}

static const char *qed_basename_ptr(const char *path) {
    const char *base = path;
    for (const char *p = path; *p; p++) {
        if (*p == '/' || *p == '\\') base = p + 1;
    }
    return base;
}

static int qed_file_readable(const char *path) {
#ifdef _WIN32
    struct _stat st;
    if (_stat(path, &st) != 0 || (st.st_mode & _S_IFMT) != _S_IFREG) return 0;
#else
    struct stat st;
    if (stat(path, &st) != 0 || !S_ISREG(st.st_mode)) return 0;
#endif
    FILE *probe = fopen(path, "rb");
    if (!probe) return 0;
    if (fclose(probe) != 0) return 0;
    return 1;
}

long long qed_http_upload(void *p, const char *url, const char *field,
                          const char *path, long long timeout_ms) {
    QedHttpCtx *ctx = (QedHttpCtx *)p;
    if (!ctx || !url || !field || !*field || !path || !*path ||
        timeout_ms < 1 || timeout_ms > 60000) return 4;
    const char *name = qed_basename_ptr(path);
    if (!*name || !qed_file_readable(path)) return 6;
    long long code = qed_http_prepare(ctx, url, timeout_ms);
    if (code != 0) return code;

    /* libcurl streams the file and generates the multipart boundary. QED
     * validates the field token and rejects control bytes in the path. */
    CURL *h = ctx->curl;
    curl_mime *mime = curl_mime_init(h);
    if (!mime) return 4;
    curl_mimepart *part = curl_mime_addpart(mime);
    if (!part || curl_mime_filedata(part, path) != CURLE_OK ||
        curl_mime_filename(part, name) != CURLE_OK ||
        curl_mime_name(part, field) != CURLE_OK ||
        curl_mime_type(part, "application/octet-stream") != CURLE_OK ||
        curl_easy_setopt(h, CURLOPT_MIMEPOST, mime) != CURLE_OK) {
        curl_mime_free(mime);
        return 4;
    }
    CURLcode res = curl_easy_perform(h);
    curl_easy_setopt(h, CURLOPT_MIMEPOST, (curl_mime *)NULL);
    curl_mime_free(mime);
    if (res == CURLE_READ_ERROR || res == CURLE_FILE_COULDNT_READ_FILE) return 6;
    code = qed_http_result_code(ctx, res);
    return code ? code : qed_http_finish_status(ctx, h);
}

long long qed_http_status(void *p) {
    QedHttpCtx *ctx = (QedHttpCtx *)p;
    return ctx ? (long long)ctx->status : 0;
}

long long qed_http_body_len(void *p) {
    QedHttpCtx *ctx = (QedHttpCtx *)p;
    return ctx ? (long long)ctx->body_len : 0;
}

void *qed_http_body_ptr(void *p) {
    QedHttpCtx *ctx = (QedHttpCtx *)p;
    return ctx ? (void *)ctx->body : NULL;
}

long long qed_http_headers_len(void *p) {
    QedHttpCtx *ctx = (QedHttpCtx *)p;
    return ctx ? (long long)ctx->hdr_len : 0;
}

void *qed_http_headers_ptr(void *p) {
    QedHttpCtx *ctx = (QedHttpCtx *)p;
    return ctx ? (void *)ctx->hdr : NULL;
}
