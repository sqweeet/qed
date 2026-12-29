// Tells whether freed memory was cleared first.
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
void __libc_free(void *p);
static unsigned char *seen; static int64_t size; static bool clean;
void watch(void *p, int64_t n) { seen = p; size = n; clean = false; }
bool wiped(void) { return clean; }
void free(void *p) {
    if (p && p == seen) {
        clean = true;
        for (int64_t i = 0; i < size; i++) clean = clean && seen[i] == 0;
        seen = NULL;
    }
    __libc_free(p);
}
