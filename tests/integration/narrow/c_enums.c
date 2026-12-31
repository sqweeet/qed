#include <stdint.h>
#include <stdbool.h>
#include <stdarg.h>
#include <stdio.h>
typedef enum { RED = -1, BLUE = 2, GREEN } Col;
typedef enum { A, B = 2147483647 } Big;
/* What C leaves above a narrow result or argument is undefined. */
int64_t next(Col c) { return 0x7700000000LL | (uint32_t)(c == RED ? BLUE : c == BLUE ? GREEN : RED); }
Col add(Col a, int b) { return (Col)(a + b); }
int mix(int8_t a, uint8_t b, int16_t c, uint16_t d, uint32_t e, bool f, float g, int h) {
    printf("%d %d %d %d %u %d %g %d\n", a, b, c, d, e, f, g, h); fflush(stdout); return h; }
float half(float x) { return x / 2; }
int64_t call(Col (*f)(Col, int8_t, Big)) {
    ((int64_t (*)(int64_t, int64_t, int64_t))f)(0x77ffffffffLL, 0x7705, 0x7700000000LL);
    return f(BLUE, -3, B) + f(RED, 4, A); }
Col pass(Col (*f)(Col, int)) { return f(BLUE, 1); }
int64_t vcall(int n, ...) { va_list l; va_start(l, n); void *p = va_arg(l, void *); va_end(l);
    if (n) return ((Col (*)(Col, int))p)(BLUE, 1);
    return ((int64_t (*)(int64_t, int64_t))p)(0x77ffffffffLL, 0x77fffffffeLL); }
