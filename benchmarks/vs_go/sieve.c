#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    int64_t n = 50000000, count = 0;
    unsigned char *composite = calloc(n, 1);
    for (int64_t i = 2; i < n; i++)
        if (!composite[i]) { count++; for (int64_t j = i * i; j < n; j += i) composite[j] = 1; }
    printf("%lld\n", (long long)count);
}
