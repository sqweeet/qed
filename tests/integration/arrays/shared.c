#include <stddef.h>
#include <stdint.h>
#include <string.h>
typedef struct { int16_t x; uint8_t tag; } Cell;
typedef struct { uint8_t id; Cell cells[3]; int32_t sum; } Row;
typedef struct { uint8_t kind; char name[7]; float m[2]; uint8_t odd[3]; int64_t n[2]; uint64_t big[2]; Row rows[2]; double d[1]; int8_t last[5]; } Head;
typedef struct { float at[3]; } Vec3;
typedef struct { uint8_t bytes[20]; int64_t n[2]; } Large;

int64_t layout(int i) {
    static const size_t v[] = {sizeof(Head), offsetof(Head, name), offsetof(Head, m), offsetof(Head, odd), offsetof(Head, n),
        offsetof(Head, big), offsetof(Head, rows), offsetof(Head, d), offsetof(Head, last), sizeof(Row), offsetof(Row, cells),
        offsetof(Row, sum), sizeof(Cell), sizeof(Vec3), sizeof(Large), offsetof(Large, n)};
    return v[i];
}
int64_t distance(const void *a, const void *b) { return (const char *)b - (const char *)a; }

/* Every element has a value of its own, so a wrong offset is seen. */
int64_t wrong(const Head *h) {
    int64_t bad = h->kind != 9;
    for (int i = 0; i < 7; i++) bad += h->name[i] != "header"[i];
    for (int i = 0; i < 2; i++) bad += h->m[i] != 0.5f + i;
    for (int i = 0; i < 3; i++) bad += h->odd[i] != 200 + i;
    for (int i = 0; i < 2; i++) bad += h->n[i] != -1000 - i;
    for (int i = 0; i < 2; i++) bad += h->big[i] != UINT64_MAX - i;
    for (int r = 0; r < 2; r++) {
        bad += h->rows[r].id != 50 + r || h->rows[r].sum != -70000 - r;
        for (int c = 0; c < 3; c++) bad += h->rows[r].cells[c].x != -300 * r - c || h->rows[r].cells[c].tag != 10 * r + c;
    }
    bad += h->d[0] != 2.25;
    for (int i = 0; i < 5; i++) bad += h->last[i] != -100 - i;
    return bad;
}
void edit(Head *h) {
    strcpy(h->name, "from C");
    h->n[1] = 41;
    h->rows[1].cells[2].x = -5;
    h->last[4] = 127;
    h->big[0] = 1;
}
Vec3 cross(Vec3 a, Vec3 b) {
    return (Vec3){{a.at[1] * b.at[2] - a.at[2] * b.at[1], a.at[2] * b.at[0] - a.at[0] * b.at[2], a.at[0] * b.at[1] - a.at[1] * b.at[0]}};
}
Large turn(Large l) {
    for (int i = 0; i < 10; i++) { uint8_t t = l.bytes[i]; l.bytes[i] = l.bytes[19 - i]; l.bytes[19 - i] = t; }
    l.n[0] = -l.n[1];
    return l;
}
void each(void (*f)(Vec3, int64_t), int64_t n) { for (int64_t i = 0; i < n; i++) f((Vec3){{i, i + 0.5f, -i}}, i); }
