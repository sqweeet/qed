/* Text output of print, println and f-strings, the same for every backend.
 * The compiler turns a call into a template and an array of 8-byte values.
 * A value stands at %[<|>][0][width][.precision]kind, where kind is
 *   i integer   f float   s string   b bool   p pointer
 *   F           an f32, passed as a double
 *   x, X, B     an integer in hexadecimal or binary digits
 *   q           a string in quotes, or null; as s a null string is empty
 *   [ and the kind of its elements for a slice, where F takes four bytes and
 *               u, a, h, H, w, W are u8, i8, i16, u16, i32, u32,
 *   , instead of [ leaves out the brackets and the quotes. */
typedef union { i64 i; double f; const void *p; } Value;

typedef struct {
    char *p;
    size_t n, cap;
    char small[512];
} Text;

static void start(Text *t) {
    t->p = t->small;
    t->n = 0;
    t->cap = sizeof t->small;
}

static void reserve(Text *t, size_t more) {
    size_t cap = t->cap;
    if (more <= cap - t->n) return;
    while (cap - t->n < more) cap *= 2;
    char *p = qed_calloc(cap, 1);
    memcpy(p, t->p, t->n);
    if (t->p != t->small) free(t->p);
    t->p = p;
    t->cap = cap;
}

static void put(Text *t, const char *s, size_t n) {
    reserve(t, n);
    memcpy(t->p + t->n, s, n);
    t->n += n;
}

static void put_char(Text *t, char c) { put(t, &c, 1); }

static void put_digits(Text *t, u64 v, unsigned base, const char *names) {
    char digits[64], *s = digits + 64;
    do *--s = names[v % base]; while (v /= base);
    put(t, s, (size_t)(digits + 64 - s));
}

static void put_unsigned(Text *t, u64 v, unsigned base) { put_digits(t, v, base, "0123456789abcdef"); }

static void put_int(Text *t, i64 v) {
    if (v < 0) put_char(t, '-');
    put_unsigned(t, v < 0 ? 0 - (u64)v : (u64)v, 10);
}

/* The shortest text that reads back to x. Plain digits from 1e-4 up to but not
 * including 1e16, otherwise an exponent: 1e+16, 2.5e-07. */
static void put_shortest(Text *t, double x, int single) {
    char digits[20];
    int n = 0, exponent;
    if (x == 0) {
        put_char(t, '0');
        return;
    }
    for (u64 d = single ? shortest_float((float)x, &exponent) : shortest_double(x, &exponent); d; d /= 10) {
        if (n || d % 10) digits[19 - n++] = (char)('0' + d % 10);
        else exponent++;
    }
    const char *d = digits + 20 - n;
    int point = n + exponent; /* the decimal point follows this many digits */
    if (point > 16 || point < -3) {
        put(t, d, 1);
        if (n > 1) put_char(t, '.');
        put(t, d + 1, (size_t)n - 1);
        put(t, point > 0 ? "e+" : "e-", 2);
        int e = point > 0 ? point - 1 : 1 - point;
        if (e < 10) put_char(t, '0');
        put_unsigned(t, (u64)e, 10);
    } else if (point <= 0) {
        put(t, "0.000", (size_t)(2 - point));
        put(t, d, (size_t)n);
    } else {
        put(t, d, (size_t)(n < point ? n : point));
        for (int i = n; i < point; i++) put_char(t, '0');
        if (n > point) {
            put_char(t, '.');
            put(t, d + point, (size_t)(n - point));
        }
    }
}

static void put_float(Text *t, double x, int precision, int single) {
    if (x != x) {
        put(t, "nan", 3);
        return;
    }
    if (signbit(x)) put_char(t, '-');
    x = fabs(x);
    if (x > 0x1.fffffffffffffp1023) {
        put(t, "inf", 3);
    } else if (precision < 0) {
        put_shortest(t, x, single);
    } else {
        char s[512]; /* 309 digits, the point and a precision below 100 */
        size_t n = (size_t)snprintf(s, sizeof s, "%.*f", precision, x);
        /* The point depends on the locale of the process. Ours does not. */
        size_t whole = strspn(s, "0123456789");
        put(t, s, whole);
        if (precision) {
            put_char(t, '.');
            put(t, s + n - precision, (size_t)precision);
        }
    }
}

static void put_quoted(Text *t, const char *s) {
    if (!s) {
        put(t, "null", 4);
        return;
    }
    put_char(t, '"');
    for (; *s; s++) {
        const char *plain = "\"\\\n\r\t", *at = strchr(plain, *s);
        if (at) {
            put_char(t, '\\');
            put_char(t, "\"\\nrt"[at - plain]);
        } else {
            put_char(t, *s);
        }
    }
    put_char(t, '"');
}

static void put_value(Text *t, char kind, Value v, int precision) {
    switch (kind) {
    case 'i': put_int(t, v.i); break;
    case 'U': put_unsigned(t, (u64)v.i, 10); break;
    case 'f': case 'F': put_float(t, v.f, precision, kind == 'F'); break;
    case 'b': put(t, v.i ? "true" : "false", v.i ? 4 : 5); break;
    case 's': if (v.p) put(t, v.p, strlen(v.p)); break;
    case 'q': put_quoted(t, v.p); break;
    case 'x': put_unsigned(t, (u64)v.i, 16); break;
    case 'X': put_digits(t, (u64)v.i, 16, "0123456789ABCDEF"); break;
    case 'B': put_unsigned(t, (u64)v.i, 2); break;
    default:
        put(t, "0x", 2);
        put_unsigned(t, (u64)v.i, 16);
    }
}

static void put_slice(Text *t, char kind, const Sl *slice, int joined) {
    if (!joined) put_char(t, '[');
    for (i64 i = 0; slice && i < slice->n; i++) {
        Value v;
        if (i) put(t, ", ", 2);
        int whole = 1;
        switch (kind) {
        case 'u': v.i = ((const unsigned char *)slice->p)[i]; break;
        case 'a': v.i = ((const signed char *)slice->p)[i]; break;
        case 'h': v.i = ((const short *)slice->p)[i]; break;
        case 'H': v.i = ((const unsigned short *)slice->p)[i]; break;
        case 'w': v.i = ((const int *)slice->p)[i]; break;
        case 'W': v.i = ((const unsigned *)slice->p)[i]; break;
        case 'F': v.f = ((const float *)slice->p)[i]; whole = 0; break;
        default: memcpy(&v, (const char *)slice->p + 8 * i, 8); whole = 0;
        }
        if (kind == 's' && !joined) put_quoted(t, v.p);
        else put_value(t, whole ? 'i' : kind, v, -1);
    }
    if (!joined) put_char(t, ']');
}

/* `zeros` go after the sign. */
static void pad(Text *t, size_t start, size_t width, int right, int zeros) {
    size_t shown = 0;
    for (size_t i = start; i < t->n; i++) shown += (t->p[i] & 0xc0) != 0x80; /* UTF-8 */
    if (shown >= width) return;
    size_t missing = width - shown, at = right ? start : t->n;
    if (zeros) at += t->p[start] == '-';
    reserve(t, missing);
    memmove(t->p + at + missing, t->p + at, t->n - at);
    memset(t->p + at, zeros ? '0' : ' ', missing);
    t->n += missing;
}

static size_t number(const char **f) {
    size_t n = 0;
    while (**f >= '0' && **f <= '9') n = n * 10 + (size_t)(*(*f)++ - '0');
    return n;
}

static void expand(Text *t, const char *f, const Value *v) {
    for (;;) {
        size_t literal = strcspn(f, "%");
        put(t, f, literal);
        f += literal;
        if (!*f++) return;
        if (*f == '%') {
            put_char(t, *f++);
            continue;
        }
        char align = *f == '<' || *f == '>' ? *f++ : 0;
        int zeros = *f == '0';
        size_t start = t->n, width = number(&f);
        int precision = *f == '.' ? (f++, (int)number(&f)) : -1;
        char kind = *f++;
        if (kind == '[' || kind == ',') put_slice(t, *f++, v->p, kind == ',');
        else put_value(t, kind, *v, precision);
        if ((kind == 'f' || kind == 'F') && t->p[t->n - 1] > '9') zeros = 0; /* inf, nan */
        if (width) pad(t, start, width, align ? align == '>' : !strchr("sqb,", kind), zeros);
        v++;
    }
}

/* One write per call keeps lines whole and in order with C printf. `to` is a
 * `Stream` of the compiler: 0 stdout, 1 stderr, 2 the message of a panic. */
void qed_rt_print(const char *f, const Value *v, i64 to) {
    Text t;
    start(&t);
    expand(&t, f, v);
    if (to == 2) fflush(stdout);
    if (to) qed_say_text(t.p, t.n);
    else fwrite(t.p, 1, t.n, stdout);
    if (t.p != t.small) free(t.p);
}

/* A new string from the arena in `slot`, or from calloc without one. */
char *qed_rt_format(const char *f, const Value *v, void **slot) {
    Text t;
    start(&t);
    expand(&t, f, v);
    char *s = slot ? qed_arena_alloc(slot, (i64)t.n + 1) : qed_calloc(t.n + 1, 1);
    memcpy(s, t.p, t.n);
    if (t.p != t.small) free(t.p);
    return s;
}

/* A check of assembly failed. */
__attribute__((noreturn)) void qed_rt_fail(const char *m) {
    qed_die(m);
}
