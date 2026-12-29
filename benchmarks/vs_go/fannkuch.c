#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int64_t fannkuch(int64_t n) {
    int64_t *perm = calloc(n, 8), *first = calloc(n, 8), *count = calloc(n, 8), most = 0, sum = 0, r = n;
    for (int64_t i = 0; i < n; i++) first[i] = i;
    for (int even = 1;; even = !even) {
        for (; r > 1; r--) count[r - 1] = r;
        memcpy(perm, first, n * 8);
        int64_t flips = 0;
        for (int64_t k; (k = perm[0]) != 0; flips++)
            for (int64_t lo = 0, hi = k; lo < hi; lo++, hi--) { int64_t t = perm[lo]; perm[lo] = perm[hi]; perm[hi] = t; }
        if (flips > most) most = flips;
        sum += even ? flips : -flips;
        for (;; r++) {
            if (r == n) { printf("%lld\n", (long long)sum); return most; }
            int64_t head = first[0];
            for (int64_t i = 0; i < r; i++) first[i] = first[i + 1];
            first[r] = head;
            if (--count[r] > 0) break;
        }
    }
}
int main(void) { printf("%lld\n", (long long)fannkuch(10)); }
