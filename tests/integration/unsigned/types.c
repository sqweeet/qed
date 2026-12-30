#include <stdint.h>
#include <stddef.h>
typedef struct Header { uint8_t tag; uint64_t id; uint16_t count; uint64_t size; struct Header *next; } Header;
uint64_t c_mix(uint64_t a, uint8_t b, uint64_t c) { return a / b + c; }
uint64_t c_most(void) { return UINT64_MAX; }
uint64_t c_apply(uint64_t (*f)(uint64_t, uint16_t), uint64_t x) { return f(x, 65535); }
uint64_t c_header(Header *h) { return h->id / 3 + h->size + h->tag + h->count; }
uint64_t c_total(uint64_t *items, int64_t n) {
    uint64_t total = 0;
    for (int64_t i = 0; i < n; i++) total += items[i] / 2;
    return total;
}
int64_t c_size(void) { return sizeof(Header); }
double c_float(uint64_t x) { return (double)x; }
