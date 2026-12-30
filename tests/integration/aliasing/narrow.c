typedef struct { float x, y; } V;
int *same(int *p) { return p; }
V *mid(V *p, long long i) { return p + i; }
float *inner(V *p) { return &p->x; }
void neg(signed char *p, long long n) { for (long long i = 0; i < n; i++) p[i] = (signed char)-p[i]; }
void *whole(void *w) { return w; }
