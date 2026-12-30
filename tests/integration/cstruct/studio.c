#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <math.h>
typedef struct { uint8_t r, g, b, a; } Pixel;
typedef struct { float x, y; } Point;
typedef struct { Point at, speed; uint16_t id; int8_t spin; bool live; double age; } Mote;
typedef struct { uint32_t magic; uint16_t w, h; uint8_t depth; int64_t bytes; int16_t offset; } Header;
int64_t c_sizes(int64_t k) {
    switch (k) { case 0: return sizeof(Pixel); case 1: return sizeof(Point); case 2: return sizeof(Mote);
        case 3: return sizeof(Header); case 4: return offsetof(Mote, age); default: return offsetof(Header, bytes); }
}
uint32_t c_hash(const void *p, int64_t n) {
    const uint8_t *b = p; uint32_t h = 2166136261u;
    for (int64_t i = 0; i < n; i++) h = (h ^ b[i]) * 16777619u;
    return h;
}
void c_gradient(Pixel *p, int32_t w, int32_t h) {
    for (int y = 0; y < h; y++) for (int x = 0; x < w; x++)
        p[y * w + x] = (Pixel){ x * 7, y * 11, x * y, 255 - x };
}
void c_invert(Pixel *p, int64_t n) { for (int64_t i = 0; i < n; i++) { p[i].r = 255 - p[i].r; p[i].g = ~p[i].g; p[i].b ^= 255; } }
void c_brighten(Pixel *p, int64_t n, int32_t by) {
    for (int64_t i = 0; i < n; i++) {
        int r = p[i].r + by, g = p[i].g + by, b = p[i].b + by;
        p[i].r = r > 255 ? 255 : r < 0 ? 0 : r; p[i].g = g > 255 ? 255 : g < 0 ? 0 : g; p[i].b = b > 255 ? 255 : b < 0 ? 0 : b;
    }
}
void c_wrap(Pixel *p, int64_t n, uint8_t by) { for (int64_t i = 0; i < n; i++) { p[i].r += by; p[i].g -= by; p[i].b *= by; } }
void c_step(Mote *m, int64_t n, float dt) {
    for (int64_t i = 0; i < n; i++) {
        if (!m[i].live) continue;
        m[i].at.x += m[i].speed.x * dt; m[i].at.y += m[i].speed.y * dt;
        if (m[i].at.x < 0 || m[i].at.x > 10) m[i].speed.x = -m[i].speed.x;
        m[i].speed.y -= 0.5f * dt; m[i].spin += 50; m[i].id += 13107; m[i].age += dt;
        if (m[i].at.y < 0) m[i].live = false;
    }
}
void c_header(Header *h, uint16_t w, uint16_t t) { memset(h, 0, sizeof *h); h->magic = 0xFFFFFFF0u + w; h->w = w; h->h = t; h->depth = 32; h->bytes = (int64_t)w * t * 4; h->offset = -(int16_t)sizeof *h; }
int64_t c_walk(Pixel *p, int64_t n, int64_t (*f)(Pixel *, int64_t)) { int64_t s = 0; for (int64_t i = 0; i < n; i++) s = s * 31 + f(p + i, i); return s; }
bool c_same(const Pixel *a, const Pixel *b, int64_t n) { return memcmp(a, b, n * sizeof *a) == 0; }
