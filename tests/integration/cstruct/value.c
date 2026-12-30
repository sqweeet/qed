#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>
typedef struct { float x, y; } Vec2;
typedef struct { float x, y, z; } Vec3;
typedef struct { uint8_t r, g, b, a; } Color;
typedef struct { uint8_t tag; int32_t n; bool on; double d; int16_t s; } Mixed;
typedef struct { Color c; Vec3 at; bool lit; } Light;
typedef struct { int64_t a, b, c; const char *name; } Big;
typedef struct { int8_t one; } Tiny;
typedef struct { uint8_t r, g, b; } Rgb;
typedef struct { double x; int32_t n; } Dn;
typedef struct { float f; int32_t n; } Fn32;
Vec2 v2_add(Vec2 a, Vec2 b){ return (Vec2){a.x+b.x,a.y+b.y}; }
Vec3 v3_scale(Vec3 a, float k){ return (Vec3){a.x*k,a.y*k,a.z*k}; }
Color color_inv(Color c){ return (Color){255-c.r,255-c.g,255-c.b,c.a}; }
Mixed mixed_next(Mixed m){ m.tag++; m.n=-m.n; m.on=!m.on; m.d*=2; m.s--; return m; }
void mixed_edit(Mixed *m){ *m = mixed_next(*m); }
Light light_move(int64_t i, Light l, float dx){ l.at.x+=dx*i; l.lit=!l.lit; l.c=color_inv(l.c); return l; }
Big big_rot(Big b){ int64_t t=b.a; b.a=b.b;b.b=b.c;b.c=t; return b; }
Tiny tiny_neg(Tiny t){ t.one=-t.one; return t; }
Rgb rgb_rot(Rgb c){ return (Rgb){c.g,c.b,c.r}; }
Dn dn_next(Dn d){ d.x+=0.5; d.n--; return d; }
Fn32 fn_next(Fn32 d){ d.f+=0.5f; d.n--; return d; }
int64_t rgb_sum(const Rgb *p, int64_t n){ int64_t s=0; for(int64_t i=0;i<n;i++) s=s*3+p[i].r+2*p[i].g+5*p[i].b; return s; }
float v3_sum(const Vec3 *p, int n){ float s=0; for(int i=0;i<n;i++) s+=p[i].x+10*p[i].y+100*p[i].z; return s; }
void v3_fill(Vec3 *p, int n){ for(int i=0;i<n;i++) p[i]=(Vec3){i,i+.5f,-i}; }
double call_v3(Vec3 (*f)(Vec3, Color), void (*g)(Mixed)){ Vec3 r=f((Vec3){1,2,3},(Color){1,2,3,4}); g((Mixed){9,-9,true,.25,-300}); return r.x+10*r.y+100*r.z; }
Vec3 many(int a,int b,int c,int d,Dn x,Vec3 v,Big g,Color k){ return (Vec3){a+b+c+d+x.x+x.n, v.x+v.y+v.z+g.a+g.b+g.c, k.r+k.g+k.b+k.a}; }
