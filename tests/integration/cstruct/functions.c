#include <stdbool.h>
#include <stdint.h>

typedef struct { int64_t a, b; } Pair;
typedef enum { RED = -1, BLUE = 2 } Col;

int ints(Pair a, Pair b, Pair c, Pair d, int e, int f) { return e * 10 + f; }
Col enums(Pair a, Pair b, Pair c, Pair d, Col e, Col f) { return a.a == 1 && b.a == 1 && c.a == 1 && d.b == 2 && e != f ? f : 0; }
int64_t small(Pair a, Pair b, Pair c, Pair d, bool e, int8_t f, uint8_t g, uint16_t h) {
    return a.a + b.a + c.a + d.a + e * 1000000000000 + f * 1000000000 + g * 1000000 + h;
}
uint32_t wide(Pair a, Pair b, Pair c, Pair d, int16_t e, uint32_t f, float g, int h) {
    return (uint32_t)(a.a + b.a + c.a + d.a + e) + f + (uint32_t)(g * 100) + (uint32_t)h;
}
Pair pair(int a, Col b) { return (Pair){a, b}; }
Col call(Col (*f)(Pair, Pair, Pair, Pair, Col, Col, int8_t, int)) {
    Pair p = {1, 2};
    return f(p, p, p, p, RED, BLUE, -3, -100000);
}
