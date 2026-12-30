#include <stdint.h>
typedef struct { float x,y; } V; typedef struct {float a; uint8_t b; float c;} P;
V flip(V v){ return (V){v.y,v.x}; }
P pf(P p){ p.b++; p.a=p.c; return p; }
int64_t ap(void *f){ V r=((V(*)(V))f)((V){1,2}); return r.x*10+r.y; }
