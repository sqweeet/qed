/* Minimal portable clock/time adapter for QED std/time.
 * Uses only platform APIs; no global mutable state and no allocations. */
#ifndef _WIN32
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#endif

#include <time.h>
#include <stdint.h>
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#else
#include <errno.h>
#endif

#define QED_TIME_ISO_CAP 21
#define QED_TIME_MAX_SLEEP_MS 86400000LL
#define QED_TIME_ISO_MAX 253402300799LL

long long qed_time_unix(void) {
    return (long long)time(NULL);
}

long long qed_time_unix_ms(void) {
#ifdef _WIN32
    FILETIME ft;
    GetSystemTimeAsFileTime(&ft);
    unsigned long long ticks =
        ((unsigned long long)ft.dwHighDateTime << 32) | (unsigned long long)ft.dwLowDateTime;
    return (long long)(ticks / 10000ULL) - 11644473600000LL;
#else
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) != 0) {
        return (long long)time(NULL) * 1000LL;
    }
    return (long long)ts.tv_sec * 1000LL + (long long)(ts.tv_nsec / 1000000L);
#endif
}

long long qed_time_monotonic_ms(void) {
#ifdef _WIN32
    LARGE_INTEGER freq;
    LARGE_INTEGER counter;
    if (!QueryPerformanceFrequency(&freq) || freq.QuadPart <= 0 ||
        !QueryPerformanceCounter(&counter)) {
        return 0;
    }
    long long f = (long long)freq.QuadPart;
    long long c = (long long)counter.QuadPart;
    return (c / f) * 1000LL + ((c % f) * 1000LL) / f;
#else
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0;
    }
    return (long long)ts.tv_sec * 1000LL + (long long)(ts.tv_nsec / 1000000L);
#endif
}

long long qed_time_sleep_ms(long long ms) {
    if (ms < 0 || ms > QED_TIME_MAX_SLEEP_MS) {
        return 1;
    }
#ifdef _WIN32
    Sleep((DWORD)ms);
    return 0;
#else
    struct timespec req;
    struct timespec rem;
    req.tv_sec = (time_t)(ms / 1000LL);
    req.tv_nsec = (long)((ms % 1000LL) * 1000000LL);
    while (nanosleep(&req, &rem) != 0) {
        if (errno != EINTR) {
            return 1;
        }
        req = rem;
    }
    return 0;
#endif
}

static void qed_time_put2(char *p, int v) {
    p[0] = (char)('0' + (v / 10) % 10);
    p[1] = (char)('0' + v % 10);
}

static void qed_time_put4(char *p, int v) {
    p[0] = (char)('0' + (v / 1000) % 10);
    p[1] = (char)('0' + (v / 100) % 10);
    p[2] = (char)('0' + (v / 10) % 10);
    p[3] = (char)('0' + v % 10);
}

static void qed_time_civil_from_days(long long days, int *year, int *month, int *day) {
    long long z = days + 719468LL;
    long long era = z / 146097LL;
    unsigned doe = (unsigned)(z - era * 146097LL);
    unsigned yoe = (doe - doe / 1460u + doe / 36524u - doe / 146096u) / 365u;
    long long y = (long long)yoe + era * 400LL;
    unsigned doy = doe - (365u * yoe + yoe / 4u - yoe / 100u);
    unsigned mp = (5u * doy + 2u) / 153u;
    unsigned d = doy - (153u * mp + 2u) / 5u + 1u;
    unsigned m = mp < 10u ? mp + 3u : mp - 9u;
    y += (m <= 2u) ? 1LL : 0LL;
    *year = (int)y;
    *month = (int)m;
    *day = (int)d;
}

/* Writes YYYY-MM-DDTHH:MM:SSZ (20 chars + NUL) for 1970-01-01..9999-12-31 UTC.
 * Returns 1 on success, 0 for out-of-range input or insufficient buffer. */
long long qed_time_iso_utc(long long seconds, char *buf, long long cap) {
    if (!buf || cap < QED_TIME_ISO_CAP || seconds < 0 || seconds > QED_TIME_ISO_MAX) {
        return 0;
    }
    long long days = seconds / 86400LL;
    long long rem = seconds % 86400LL;
    int year = 0;
    int month = 0;
    int day = 0;
    qed_time_civil_from_days(days, &year, &month, &day);
    if (year < 1970 || year > 9999) {
        return 0;
    }
    int hour = (int)(rem / 3600LL);
    int minute = (int)((rem % 3600LL) / 60LL);
    int second = (int)(rem % 60LL);
    qed_time_put4(buf, year);
    buf[4] = '-';
    qed_time_put2(buf + 5, month);
    buf[7] = '-';
    qed_time_put2(buf + 8, day);
    buf[10] = 'T';
    qed_time_put2(buf + 11, hour);
    buf[13] = ':';
    qed_time_put2(buf + 14, minute);
    buf[16] = ':';
    qed_time_put2(buf + 17, second);
    buf[19] = 'Z';
    buf[20] = '\0';
    return 1;
}
