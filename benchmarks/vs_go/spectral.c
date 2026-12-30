#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static double a(int64_t i, int64_t j) { return 1.0 / (double)((i + j) * (i + j + 1) / 2 + i + 1); }
static void times(const double *v, double *out, int64_t n) {
    for (int64_t i = 0; i < n; i++) { double s = 0; for (int64_t j = 0; j < n; j++) s += a(i, j) * v[j]; out[i] = s; }
}
static void times_transposed(const double *v, double *out, int64_t n) {
    for (int64_t i = 0; i < n; i++) { double s = 0; for (int64_t j = 0; j < n; j++) s += a(j, i) * v[j]; out[i] = s; }
}
int main(void) {
    int64_t n = 2000;
    double *u = calloc(n, 8), *v = calloc(n, 8), *t = calloc(n, 8), uv = 0, vv = 0;
    for (int64_t i = 0; i < n; i++) u[i] = 1;
    for (int r = 0; r < 10; r++) { times(u, t, n); times_transposed(t, v, n); times(v, t, n); times_transposed(t, u, n); }
    for (int64_t i = 0; i < n; i++) { uv += u[i] * v[i]; vv += v[i] * v[i]; }
    printf("%.9f\n", sqrt(uv / vv));
}
