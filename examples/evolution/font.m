// Rasterize the macOS system font just once. QED handles layout and uploads
// the advances and coverage to Metal in an ordinary gpu.Buffer.
#import <AppKit/AppKit.h>
#import <CoreText/CoreText.h>

int64_t evo_font(double *out, int64_t count) {
    enum { slots = 192, side = 64, area = side * side };
    if (!out || count != slots * (1 + area)) return 0;
    @autoreleasepool {
        uint8_t tile[area];
        CGColorSpaceRef gray = CGColorSpaceCreateDeviceGray();
        CGContextRef ctx = CGBitmapContextCreate(tile, side, side, 8, side, gray, (CGBitmapInfo)kCGImageAlphaNone);
        CGColorSpaceRelease(gray);
        if (!ctx) return 0;
        CTFontRef font = (CTFontRef)[NSFont systemFontOfSize:44 weight:NSFontWeightMedium];
        CGContextSetGrayFillColor(ctx, 1, 1);
        CGContextSetShouldSmoothFonts(ctx, false);
        CGPoint origin = CGPointMake(4, 14);
        for (int i = 32; i < slots; ++i) {
            UniChar ch = i < 128 ? i : 0x410 + i - 128;
            CGGlyph glyph;
            if (!CTFontGetGlyphsForCharacters(font, &ch, &glyph, 1)) continue;
            CGSize advance;
            CTFontGetAdvancesForGlyphs(font, kCTFontOrientationHorizontal, &glyph, &advance, 1);
            out[i] = advance.width / 44;
            memset(tile, 0, area);
            CTFontDrawGlyphs(font, &glyph, &origin, 1, ctx);
            for (int p = 0; p < area; ++p) out[slots + i * area + p] = tile[p] / 255.0;
        }
        CGContextRelease(ctx);
        return 1;
    }
}
