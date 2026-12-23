/* Minimal synchronous libcurl adapter for QED std/net.
 * No curl_global_init/cleanup: the host process owns libcurl global state.
 * All response bytes are copied into QED-owned buffers by std/net before
 * qed_http_free; diagnostics never include URL/header/body contents. */
#include <curl/curl.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <limits.h>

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

static size_t qed_header_cb(char *ptr, size_t size, size_t nmemb, void *userdata) {
    if (size != 0 && nmemb > SIZE_MAX / size) return 0;
    size_t n = size * nmemb;
    QedHttpCtx *ctx = (QedHttpCtx *)userdata;
    if (!ctx || ctx->too_large) return 0;
    if (n >= 5 && memcmp(ptr, "HTTP/", 5) == 0) {
        /* New response block (100 Continue/CONNECT/final): discard previous. */
        ctx->hdr_len = 0;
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

static int qed_tls_curl_code(int code) {
    switch (code) {
        case 35: /* CURLE_SSL_CONNECT_ERROR */
        case 51: /* CURLE_SSL_ENGINE_NOTFOUND */
        case 53: /* CURLE_SSL_ENGINE_SETFAILED */
        case 54: /* CURLE_SSL_CERTPROBLEM */
        case 58: /* CURLE_SSL_CIPHER */
        case 59: /* CURLE_PEER_FAILED_VERIFICATION */
        case 60: /* CURLE_SSL_CACERT */
        case 64: /* CURLE_USE_SSL_FAILED */
        case 66: /* CURLE_SSL_ENGINE_INITFAILED */
        case 77: /* CURLE_SSL_CACERT_BADFILE */
        case 80: /* CURLE_SSL_SHUTDOWN_FAILED */
        case 82: /* CURLE_SSL_CRL_BADFILE */
        case 83: /* CURLE_SSL_ISSUER_ERROR */
        case 90: /* CURLE_SSL_PINNEDPUBKEYNOTMATCH */
        case 91: /* CURLE_SSL_INVALIDCERTSTATUS */
        case 98: /* CURLE_SSL_CLIENTCERT */
            return 1;
        default:
            return 0;
    }
}

void *qed_http_new(void) {
    QedHttpCtx *ctx = (QedHttpCtx *)calloc(1, sizeof(QedHttpCtx));
    return (void *)ctx;
}

void qed_http_free(void *p) {
    QedHttpCtx *ctx = (QedHttpCtx *)p;
    if (!ctx) return;
    if (ctx->curl) curl_easy_cleanup(ctx->curl);
    if (ctx->headers) curl_slist_free_all(ctx->headers);
    free(ctx->body);
    free(ctx->hdr);
    free(ctx);
}

long long qed_http_add_header(void *p, const char *line) {
    QedHttpCtx *ctx = (QedHttpCtx *)p;
    if (!ctx || !line) return 0;
    struct curl_slist *next = curl_slist_append(ctx->headers, line);
    if (!next) return 0;
    ctx->headers = next;
    return 1;
}

#define QED_SETOPT(h, opt, val) do { \
    CURLcode _qrc = curl_easy_setopt((h), (opt), (val)); \
    if (_qrc != CURLE_OK) return 4; \
} while (0)

long long qed_http_request(void *p, const char *method, const char *url,
                           const char *body, long long body_len, long long timeout_ms) {
    QedHttpCtx *ctx = (QedHttpCtx *)p;
    if (!ctx || !method || !url || !body || body_len < 0 || timeout_ms < 1 || timeout_ms > 60000) {
        return 4;
    }
    if (ctx->curl) {
        curl_easy_cleanup(ctx->curl);
        ctx->curl = NULL;
    }
    ctx->body_len = 0;
    ctx->hdr_len = 0;
    ctx->too_large = 0;
    ctx->alloc_failed = 0;
    ctx->status = 0;

    CURL *h = curl_easy_init();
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

    if (strcmp(method, "GET") == 0) {
        QED_SETOPT(h, CURLOPT_HTTPGET, 1L);
    } else if (strcmp(method, "HEAD") == 0) {
        QED_SETOPT(h, CURLOPT_NOBODY, 1L);
    } else {
        QED_SETOPT(h, CURLOPT_CUSTOMREQUEST, method);
        QED_SETOPT(h, CURLOPT_POSTFIELDS, body);
#if LIBCURL_VERSION_NUM >= 0x075500
        QED_SETOPT(h, CURLOPT_POSTFIELDSIZE_LARGE, (curl_off_t)body_len);
#else
        if (body_len > (long long)LONG_MAX) return 4;
        QED_SETOPT(h, CURLOPT_POSTFIELDSIZE, (long)body_len);
#endif
    }

    CURLcode res = curl_easy_perform(h);
    if (ctx->too_large) return 3;
    if (ctx->alloc_failed) return 4;
    if (res != CURLE_OK) {
        if (res == CURLE_OPERATION_TIMEDOUT) return 1;
        if (qed_tls_curl_code((int)res)) return 2;
        return 4;
    }
    long http_code = 0;
    if (curl_easy_getinfo(h, CURLINFO_RESPONSE_CODE, &http_code) != CURLE_OK) return 4;
    if (http_code <= 0) return 4;
    ctx->status = http_code;
    return 0;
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
