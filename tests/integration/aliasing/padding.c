#include <string.h>
struct M { unsigned char t; int n; short d; short s; };
long long peek(const void *p) { const unsigned char *c = p; long long bad = 0; for (int i = 1; i < 4; i++) bad += c[i]; return bad; }
long long peek_h(const void *p, long long n) { (void)n; const struct M *m = (const void *)((const char *)p + 8); return m->t + m->n + (long long)m->d + m->s; }
