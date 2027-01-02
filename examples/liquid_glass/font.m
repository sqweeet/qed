// Rasterize macOS SF Pro (Medium + Bold) once into a single GPU atlas buffer.
// Layout:
//   [0 .. SLOTS-1]: normalized advance width per glyph (advance / 44.0)
//   [SLOTS + slot * 4096 ..]: 64x64 coverage tile in [0, 1]
// Slot map (256 total):
//   0..95    : SF Pro Medium ASCII 32..127
//   96..191  : SF Pro Bold   ASCII 32..127
//   192..255 : SF Pro Medium Cyrillic U+0410..U+044F (А..я)
#import <AppKit/AppKit.h>
#import <CoreText/CoreText.h>
#include <string.h>

static void bake_glyph(CTFontRef font, UniChar ch, int slot, double *out,
                       CGContextRef ctx, uint8_t *tile) {
    enum { slots = 256, side = 64, area = side * side };
    CGGlyph glyph;
    if (!CTFontGetGlyphsForCharacters(font, &ch, &glyph, 1)) return;
    CGSize advance;
    CTFontGetAdvancesForGlyphs(font, kCTFontOrientationHorizontal, &glyph, &advance, 1);
    out[slot] = advance.width / 44.0;
    memset(tile, 0, area);
    CGPoint origin = CGPointMake(6, 15);
    CTFontDrawGlyphs(font, &glyph, &origin, 1, ctx);
    double *dst = out + slots + (size_t)slot * area;
    for (int p = 0; p < area; ++p) dst[p] = tile[p] / 255.0;
}

int64_t lg_font(double *out, int64_t count) {
    enum { slots = 256, side = 64, area = side * side };
    if (!out || count != slots * (1 + area)) return 0;
    @autoreleasepool {
        uint8_t tile[area];
        CGColorSpaceRef gray = CGColorSpaceCreateDeviceGray();
        CGContextRef ctx = CGBitmapContextCreate(
            tile, side, side, 8, side, gray, (CGBitmapInfo)kCGImageAlphaNone);
        CGColorSpaceRelease(gray);
        if (!ctx) return 0;

        CTFontRef medium = (CTFontRef)[NSFont systemFontOfSize:44 weight:NSFontWeightMedium];
        CTFontRef bold = (CTFontRef)[NSFont systemFontOfSize:44 weight:NSFontWeightSemibold];
        CGContextSetGrayFillColor(ctx, 1, 1);
        CGContextSetShouldSmoothFonts(ctx, false);
        CGContextSetAllowsFontSmoothing(ctx, false);
        CGContextSetShouldAntialias(ctx, true);

        for (int i = 0; i < 96; ++i) {
            // Slot 95 (ASCII 127 DEL is unused): repurpose for middle dot '·' (U+00B7).
            UniChar ch = (i == 95) ? (UniChar)0x00B7 : (UniChar)(32 + i);
            bake_glyph(medium, ch, i, out, ctx, tile);
            bake_glyph(bold, ch, 96 + i, out, ctx, tile);
        }
        for (int i = 0; i < 64; ++i) {
            UniChar ch = (UniChar)(0x0410 + i);
            bake_glyph(medium, ch, 192 + i, out, ctx, tile);
        }

        CGContextRelease(ctx);
        return 1;
    }
}
