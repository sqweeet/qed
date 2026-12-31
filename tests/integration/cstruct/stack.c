#include <stdbool.h>
#include <stdint.h>

typedef struct { int64_t a, b; } Pair;
typedef struct { uint8_t a; int16_t b; } Tiny;
typedef struct { double x, y; } Point;
typedef struct { int64_t a, b, c; } Large;
static const Pair p1 = {1, 2}, p2 = {3, 4}, p3 = {5, 6}, p4 = {7, 8};
static const Large big = {10, 20, 30};

int pairs(int (*f)(Pair, Pair, Pair, Pair, uint8_t, int16_t, int, bool)) { return f(p1, p2, p3, p4, 200, -9, -70000, true); }

/* One register is left for a Pair, so all of it goes to the stack. */
bool split(bool (*f)(Pair, Pair, Pair, int8_t, Pair, bool, uint16_t)) { return f(p1, p2, p3, -5, p4, true, 65535); }

Point points(Point (*f)(Point, Point, Point, Point, int8_t, float, uint16_t, float, Tiny, bool)) {
    Point a = {0.5, 1.5}, b = {2.5, 3.5};
    return f(a, b, a, b, -7, -8.25f, 60000, 9.75f, (Tiny){250, -300}, false);
}

Large large(Large (*f)(Large, Large, Pair, Pair, Pair, int, unsigned)) { return f(big, big, p1, p2, p3, -1, 4000000000u); }

/* Leaves garbage above the arguments in registers, as the ABIs allow. */
typedef int64_t (*Wide)(Pair, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int16_t);
int64_t garbage(void *f) { return ((Wide)f)(p1, 0x77fe, 0x7701, 0x77fffffffd, 0x77ffff, 0x77ff, 0x7700, -4); }
