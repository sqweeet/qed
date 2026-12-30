#include <stdio.h>
#include <stdlib.h>
static double **square(long n) {
    double **m = calloc(n, sizeof *m);
    for (long y = 0; y < n; y++) m[y] = calloc(n, 8);
    return m;
}
static double **matrix(long n, double seed) {
    double **m = square(n);
    for (long y = 0; y < n; y++) for (long x = 0; x < n; x++) m[y][x] = seed * (double)(y - x) * (double)(y + x);
    return m;
}
int main(void) {
    long n = 700;
    double seed = 1.0 / n / n, **a = matrix(n, seed), **b = matrix(n, seed), **c = square(n);
    for (long i = 0; i < n; i++)
        for (long k = 0; k < n; k++) { double x = a[i][k]; for (long j = 0; j < n; j++) c[i][j] += x * b[k][j]; }
    printf("%.6f %.6f\n", c[n / 2][n / 2], c[1][n - 1]);
}
