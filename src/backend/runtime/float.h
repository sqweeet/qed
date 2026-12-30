/* The shortest decimal that reads back to the same double: Schubfach, by
 * Raffaele Giulietti, in the form published by Alexander Bolz.
 * Needs a 128-bit approximation of 10^k for every k in -292..324. Every 27th
 * one is stored and the rest are products with a power of five. */
#include <string.h>

__extension__ typedef unsigned __int128 u128;

/* 10^(27 * i - 292), rounded up and scaled to use all 128 bits. */
static const u64 POW10[23][2] = {
    {0xff77b1fcbebcdc4fu, 0x25e8e89c13bb0f7bu}, {0xce5d73ff402d98e3u, 0xfb0a3d212dc81290u},
    {0xa6b34ad8c9dfc06fu, 0xf42faa48c0ea481fu}, {0x86a8d39ef77164bcu, 0xae5dff9c02033198u},
    {0xd98ddaee19068c76u, 0x3badd624dd9b0958u}, {0xafbd2350644eeacfu, 0xe5d1929ef90898fbu},
    {0x8df5efabc5979c8fu, 0xca8d3ffa1ef463c2u}, {0xe55990879ddcaabdu, 0xcc420a6a101d0516u},
    {0xb94470938fa89bceu, 0xf808e40e8d5b3e6au}, {0x95a8637627989aadu, 0xdde7001379a44aa9u},
    {0xf1c90080baf72cb1u, 0x5324c68b12dd6339u}, {0xc350000000000000u, 0x0000000000000000u},
    {0x9dc5ada82b70b59du, 0xf020000000000000u}, {0xfee50b7025c36a08u, 0x02f236d04753d5b5u},
    {0xcde6fd5e09abcf26u, 0xed4c0226b55e6f87u}, {0xa6539930bf6bff45u, 0x84db8346b786151du},
    {0x865b86925b9bc5c2u, 0x0b8a2392ba45a9b3u}, {0xd910f7ff28069da4u, 0x1b2ba1518094da05u},
    {0xaf58416654a6babbu, 0x387ac8d1970027b3u}, {0x8da471a9de737e24u, 0x5ceaecfed289e5d3u},
    {0xe4d5e82392a40515u, 0x0fabaf3feaa5334bu}, {0xb8da1662e7b00a17u, 0x3d6a751f3b936244u},
    {0x95527a5202df0ccbu, 0x0f37801e0c43ebc9u},
};

/* Two bits per power: how far its product ends above the rounded value. */
static const u64 EXCESS[20] = {
    0x0110001001450050u, 0x0000014000500400u, 0x5a6959a005040004u, 0x5145115004956996u,
    0x5055155400541551u, 0x0015101404000101u, 0x4000001000415000u, 0x5456590001000000u,
    0x5445414005554155u, 0x5555555555515551u, 0x0055555555555455u, 0x1000144541100001u,
    0x0511100100000400u, 0x9555551441455440u, 0x0010410001154555u, 0x5565655555244004u,
    0x4054001401041502u, 0x0041054041500044u, 0x4040454000000000u, 0x0000000000000001u,
};

static int log2_pow10(int k) { return (k * 1741647) >> 19; }

static u128 pow10_bits(int k) {
    int i = k + 292, base = i / 27, rest = i % 27;
    u64 five = 1;
    u128 high, low;
    if (rest == 0) return (u128)POW10[base][0] << 64 | POW10[base][1];
    for (int n = rest; n; n--) five *= 5;
    int shift = log2_pow10(k) - log2_pow10(k - rest) - rest;
    low = (u128)POW10[base][1] * five;
    high = (u128)POW10[base][0] * five + (u64)(low >> 64);
    return (high << (64 - shift) | (u64)low >> shift) + 1 - (EXCESS[i >> 5] >> 2 * (i & 31) & 3);
}

/* The top of g * x, with the lowest bit set if anything below it is. */
static u64 round_to_odd(u128 g, u64 x) {
    u128 y = (g >> 64) * x + ((u128)(u64)g * x >> 64);
    return (u64)(y >> 64) | ((u64)y > 1);
}

/* Splits c * 2^q, a finite number above zero, into digits * 10^exponent. Below a
 * power of two the neighbour is `closer`: only half as far away. */
static u64 shortest(u64 c, int q, int closer, int *exponent) {
    if (q <= 0 && q > -53 && !(c & ((1ull << -q) - 1))) {
        *exponent = 0; /* a whole number */
        return c >> -q;
    }
    int odd = c & 1;
    int k = (q * 1262611 - (closer ? 524031 : 0)) >> 22;
    int h = q + log2_pow10(-k) + 1;
    u128 g = pow10_bits(-k);
    u64 lower = round_to_odd(g, (4 * c - 2 + closer) << h) + odd;
    u64 value = round_to_odd(g, 4 * c << h);
    u64 upper = round_to_odd(g, (4 * c + 2) << h) - odd;
    u64 s = value / 4;
    if (s >= 10) {
        u64 ten = s / 10;
        int down = lower <= 40 * ten, up = 40 * ten + 40 <= upper;
        if (down != up) {
            *exponent = k + 1;
            return ten + up;
        }
    }
    *exponent = k;
    int down = lower <= 4 * s, up = 4 * s + 4 <= upper;
    if (down != up) return s + up;
    return s + (value > 4 * s + 2 || (value == 4 * s + 2 && (s & 1)));
}

static u64 shortest_double(double x, int *exponent) {
    u64 bits;
    memcpy(&bits, &x, 8);
    u64 fraction = bits & 0xfffffffffffffu;
    int biased = (int)(bits >> 52 & 0x7ff);
    return shortest(biased ? fraction | 1ull << 52 : fraction, (biased ? biased : 1) - 1075,
                    fraction == 0 && biased > 1, exponent);
}

/* The shortest decimal that reads back to the same float. */
static u64 shortest_float(float x, int *exponent) {
    unsigned bits;
    memcpy(&bits, &x, 4);
    unsigned fraction = bits & 0x7fffff;
    int biased = (int)(bits >> 23 & 0xff);
    return shortest(biased ? fraction | 1u << 23 : fraction, (biased ? biased : 1) - 150,
                    fraction == 0 && biased > 1, exponent);
}
