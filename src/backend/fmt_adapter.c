/* Decimal text of a double. snprintf and strtod follow the process locale, so
 * the text is brought back to a dot before anyone reads it. */
#ifdef _WIN32
#define __USE_MINGW_ANSI_STDIO 1
#endif
#include <locale.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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
int64_t qed_fmt_number(double value, char *out) {
    if (isnan(value)) return (int64_t)strlen(strcpy(out, "nan"));
    if (isinf(value)) return (int64_t)strlen(strcpy(out, value < 0 ? "-inf" : "inf"));
    int digits = fabs(value) < 2.2250738585072014e-308 ? 1 : 15;
    int length;
    for (;; digits++) {
        length = snprintf(out, 40, "%.*g", digits, value);
        if (digits == 17 || strtod(out, NULL) == value) break;
    }
    return qed_fmt_dot(out, length);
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
