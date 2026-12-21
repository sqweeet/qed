#include <stdint.h>
#include <math.h>

typedef struct {
    double x;
    double y;
} Vec2;

double c_vec_length(const Vec2* v) {
    return sqrt(v->x * v->x + v->y * v->y);
}

double c_dot_product(const double* a, const double* b, int64_t n) {
    double sum = 0.0;
    for (int64_t i = 0; i < n; i++) {
        sum += a[i] * b[i];
    }
    return sum;
}

int32_t c_sign_i32(int32_t x) {
    if (x < 0) return -1;
    if (x > 0) return 1;
    return 0;
}
