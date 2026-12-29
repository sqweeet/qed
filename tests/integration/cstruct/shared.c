#include <stdint.h>
#include <stdbool.h>
typedef struct { uint8_t r,g,b; } Rgb;
typedef struct { uint8_t t; int32_t n; Rgb c; bool on; void *next; } Mix;
typedef struct { Mix *at; float k; } Holder;
Mix next(Mix m){ m.t++; m.n*=3; m.c.b=m.c.r; m.on=!m.on; return m; }
float poke(Holder h){ *h.at = next(*h.at); return h.k*2; }
void each(void (*f)(Mix), Mix m){ f(m); f(next(m)); }
