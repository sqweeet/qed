/* Use the platform generator. Never reseed the host program's rand(). */
#ifdef _WIN32
#define _CRT_RAND_S
#endif
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef __linux__
#include <errno.h>
#include <sys/random.h>
#endif

static uint64_t qed_random_u64(void) {
    uint64_t value;
#if defined(_WIN32)
    unsigned int hi, lo;
    if (rand_s(&hi) || rand_s(&lo)) abort();
    value = ((uint64_t)hi << 32) | lo;
#elif defined(__linux__)
    size_t offset = 0;
    while (offset < sizeof(value)) {
        ssize_t n = getrandom((unsigned char *)&value + offset, sizeof(value) - offset, 0);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) abort();
        offset += (size_t)n;
    }
#else
    arc4random_buf(&value, sizeof(value));
#endif
    return value;
}

/* Unbiased value in [0, bound); bound must be nonzero. */
static uint64_t qed_random_below(uint64_t bound) {
    uint64_t threshold = ((uint64_t)0 - bound) % bound;
    for (;;) {
        uint64_t r = qed_random_u64();
        if (r >= threshold) return r % bound;
    }
}

long long qed_random_range(long long start, long long end) {
    if (start >= end) return start;
    uint64_t span = (uint64_t)end - (uint64_t)start;
    uint64_t u = (uint64_t)start + qed_random_below(span);
    long long result;
    memcpy(&result, &u, sizeof(result));
    return result;
}

long long qed_random_index(long long n) {
    if (n <= 0) return 0;
    return (long long)qed_random_below((uint64_t)n);
}

double qed_random_unit(void) {
    /* 53 uniform bits give exactly representable multiples in [0, 1). */
    return (double)(qed_random_u64() >> 11) * (1.0 / 9007199254740992.0);
}
