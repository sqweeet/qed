#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
typedef struct { uint8_t r, g, b; } Rgb;
typedef struct { uint8_t tag; int32_t n; bool on; double d; int16_t s; uint32_t u; int8_t i; uint16_t w; float f; Rgb c; struct { Rgb a; int16_t k; } in; void *p; const char *t; } All;
int64_t all_layout(int i){ static const size_t v[]={sizeof(All),offsetof(All,tag),offsetof(All,n),offsetof(All,on),offsetof(All,d),offsetof(All,s),offsetof(All,u),offsetof(All,i),offsetof(All,w),offsetof(All,f),offsetof(All,c),offsetof(All,in),offsetof(All,in.k),offsetof(All,p),offsetof(All,t),sizeof(Rgb)}; return v[i]; }
void all_edit(All *a){ a->tag++; a->n=INT32_MIN; a->on=!a->on; a->d/=2; a->s=-a->s; a->u=UINT32_MAX; a->i=-128; a->w=65535; a->f=0.1f; a->c=(Rgb){a->c.b,a->c.g,a->c.r}; a->in.a.g=200; a->in.k--; a->p=a; a->t="from C"; }
bool all_same(const All *a){ return a->tag==7&&a->n==-3&&a->on==1&&a->d==2.5&&a->s==-9&&a->u==4000000000u&&a->i==-7&&a->w==60000&&a->f==0.25f&&a->c.r==1&&a->c.g==2&&a->c.b==3&&a->in.a.b==6&&a->in.k==-11&&a->p==0&&!strcmp(a->t,"qed"); }
Rgb *rgb_new(int64_t n){ Rgb *p=malloc(sizeof(Rgb)*n); for(int64_t i=0;i<n;i++) p[i]=(Rgb){i,2*i,3*i}; return p; }
void walk(void (*f)(All*, uint8_t), All *a, int64_t n){ for(int64_t i=0;i<n;i++) f(a+i,i); }
