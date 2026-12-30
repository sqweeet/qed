/* Decimal text of a double. snprintf and strtod follow the process locale, so
 * the text is brought back to a dot before anyone reads it. */
#include <locale.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* `u64` and `shortest_double` come from runtime/float.h, which goes in front. */

static int64_t qed_fmt_dot(char *text, int64_t length) {
    const char *point = localeconv()->decimal_point;
    size_t width = strlen(point);
    if (width == 0 || (width == 1 && point[0] == '.')) return length;
    char *at = strstr(text, point);
    if (!at) return length;
    at[0] = '.';
    memmove(at + 1, at + width, strlen(at + width) + 1);
    return length - (int64_t)(width - 1);
}

/* The first of 15, 16 and 17 digits that reads back to the same double. Tiny
 * numbers carry fewer digits, so there every precision is tried. */
static int64_t qed_fmt_search(double value, char *out) {
    int digits = fabs(value) < 2.2250738585072014e-308 ? 1 : 15;
    int length;
    for (;; digits++) {
        length = snprintf(out, 40, "%.*g", digits, value);
        if (digits == 17 || strtod(out, NULL) == value) break;
    }
    return qed_fmt_dot(out, length);
}

/* The text of `%.*g` with 15 digits, or with as many as the number needs.
 * Next to a power of two the shortest digits may differ from the rounded ones,
 * and below the normal range fewer digits count. The search handles both. */
int64_t qed_fmt_number(double value, char *out) {
    char digits[20], *w = out;
    int n = 0, exponent;
    u64 bits;
    memcpy(&bits, &value, 8);
    if (value != value) return (int64_t)strlen(strcpy(out, "nan"));
    if (bits >> 63) *w++ = '-';
    bits &= ~(1ull << 63);
    if (bits == 0) {
        *w++ = '0';
        *w = 0;
        return w - out;
    }
    if (bits >> 52 == 0x7ff) return w - out + (int64_t)strlen(strcpy(w, "inf"));
    if (bits >> 52 == 0) return qed_fmt_search(value, out);
    for (u64 d = shortest_double(value, &exponent); d; d /= 10) {
        if (n || d % 10) digits[19 - n++] = (char)('0' + d % 10);
        else exponent++;
    }
    if (n > 15 && !(bits & 0xfffffffffffffu)) return qed_fmt_search(value, out);
    const char *d = digits + 20 - n;
    int point = n + exponent; /* the decimal point follows this many digits */
    if (point < -3 || point > (n > 15 ? n : 15)) {
        *w++ = *d;
        if (n > 1) *w++ = '.';
        for (int i = 1; i < n; i++) *w++ = d[i];
        int e = point > 0 ? point - 1 : 1 - point;
        *w++ = 'e';
        *w++ = point > 0 ? '+' : '-';
        if (e >= 100) *w++ = (char)('0' + e / 100);
        *w++ = (char)('0' + e / 10 % 10);
        *w++ = (char)('0' + e % 10);
    } else {
        if (point <= 0) {
            *w++ = '0';
            *w++ = '.';
            for (int i = point; i < 0; i++) *w++ = '0';
        }
        for (int i = 0; i < n; i++) {
            if (i == point && i) *w++ = '.';
            *w++ = d[i];
        }
        for (int i = n; i < point; i++) *w++ = '0';
    }
    *w = 0;
    return w - out;
}

/* `room` holds the longest possible text, so nothing is cut. */
int64_t qed_fmt_fixed(double value, int64_t digits, char *out, int64_t room) {
    int length = snprintf(out, (size_t)room, "%.*f", (int)digits, value);
    if (length < 0) abort();
    if (isnan(value) || isinf(value)) return qed_fmt_number(value, out);
    return qed_fmt_dot(out, length);
}

/* The nearest double to the decimal number at the start of `text`, which uses
 * a dot whatever the locale says. */
double qed_fmt_parse(const char *text) {
    const char *point = localeconv()->decimal_point;
    if (point[0] == '.' && !point[1]) return strtod(text, NULL);
    size_t length = strspn(text, "+-.0123456789eE");
    size_t width = strlen(point);
    char *copy = (char *)malloc(length + width + 1);
    if (!copy) abort();
    size_t whole = strcspn(text, ".");
    if (whole >= length) {
        memcpy(copy, text, length);
        copy[length] = 0;
    } else {
        memcpy(copy, text, whole);
        memcpy(copy + whole, point, width);
        memcpy(copy + whole + width, text + whole + 1, length - whole - 1);
        copy[length - 1 + width] = 0;
    }
    double value = strtod(copy, NULL);
    free(copy);
    return value;
}
