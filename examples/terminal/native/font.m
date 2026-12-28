// Glyph rasterization through CoreText, which also finds fallback fonts for
// scripts and emoji the main font lacks.
#import <AppKit/AppKit.h>
#import <CoreText/CoreText.h>
#import <Metal/Metal.h>

typedef struct {
    CTFontRef face[4]; // bit 0 bold, bit 1 italic
    int64_t w, h;
    double baseline;
    CGColorSpaceRef rgb;
} Font;

static CTFontRef named(NSString *family, double size) {
    NSArray *members = [NSFontManager.sharedFontManager availableMembersOfFontFamily:family];
    if (!members.count) return NULL;
    CTFontDescriptorRef desc = CTFontDescriptorCreateWithAttributes((CFDictionaryRef)@{
        (id)kCTFontFamilyNameAttribute : family,
        (id)kCTFontStyleNameAttribute : @"Regular"
    });
    CTFontRef font = CTFontCreateWithFontDescriptor(desc, size, NULL);
    CFRelease(desc);
    return font;
}

void font_close(Font *f) {
    if (!f) return;
    for (int i = 0; i < 4; i++) if (f->face[i]) CFRelease(f->face[i]);
    CGColorSpaceRelease(f->rgb);
    free(f);
}

// out: cell width, cell height, underline top, line thickness, strike top.
Font *font_open(const char *family, double points, double scale, double spacing, double *out) {
    @autoreleasepool {
        Font *f = calloc(1, sizeof(*f));
        double size = points * scale;
        CTFontRef base = NULL;
        NSString *wanted = family ? [NSString stringWithUTF8String:family] : nil;
        if (wanted.length) base = named(wanted, size);
        for (NSString *name in @[@"JetBrainsMono Nerd Font Mono", @"JetBrains Mono", @"SF Mono"])
            if (!base) base = named(name, size);
        if (!base) base = (CTFontRef)[[NSFont monospacedSystemFontOfSize:size weight:NSFontWeightRegular] retain];
        f->face[0] = base;
        for (int i = 1; i < 4; i++) {
            CTFontSymbolicTraits traits = (i & 1 ? kCTFontTraitBold : 0) | (i & 2 ? kCTFontTraitItalic : 0);
            f->face[i] = CTFontCreateCopyWithSymbolicTraits(base, size, NULL, traits, traits);
            if (!f->face[i]) f->face[i] = CFRetain(base);
        }
        UniChar m = 'M';
        CGGlyph glyph = 0;
        CGSize advance = CGSizeZero;
        CTFontGetGlyphsForCharacters(base, &m, &glyph, 1);
        CTFontGetAdvancesForGlyphs(base, kCTFontOrientationHorizontal, &glyph, &advance, 1);
        double below = CTFontGetDescent(base) + CTFontGetLeading(base) / 2;
        double natural = CTFontGetAscent(base) + CTFontGetLeading(base) / 2 + below;
        double row = round(natural), slack = (row - natural) / 2;
        f->w = MAX(2, lround(advance.width));
        f->h = MAX(4, lround(row * spacing));
        // Rows are measured from the bottom, as CoreGraphics draws.
        double extra = (f->h - row) / 2;
        f->baseline = round(below - slack);
        f->baseline += f->baseline - below > slack ? floor(extra) : ceil(extra);
        f->rgb = CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
        double thick = MAX(1, ceil(CTFontGetUnderlineThickness(base)));
        double top = f->h - f->baseline;
        out[0] = f->w;
        out[1] = f->h;
        out[2] = MIN(f->h - thick, round(top - CTFontGetUnderlinePosition(base) - thick / 2));
        out[3] = thick;
        out[4] = round(top - CTFontGetXHeight(base) / 2 - thick / 2);
        return f;
    }
}

// Shared storage, so new glyphs land in slots that no queued frame reads.
uint8_t *font_atlas(id<MTLBuffer> buffer) { return buffer.contents; }

// Draw one grapheme across `span` cells into RGBA pixel offsets left and right.
// Returns 0 if nothing was drawn, 1 for coverage and 2 for a color glyph.
int64_t font_draw(Font *f, const int64_t *cps, int64_t n, int64_t style, int64_t span,
                  uint8_t *atlas, int64_t left, int64_t right) {
    @autoreleasepool {
        NSMutableString *text = [NSMutableString string];
        for (int64_t i = 0; i < n; i++) {
            UTF32Char c = (UTF32Char)cps[i];
            unichar pair[2];
            BOOL two = CFStringGetSurrogatePairForLongCharacter(c, pair);
            [text appendString:[NSString stringWithCharacters:pair length:two ? 2 : 1]];
        }
        size_t w = f->w * span, h = f->h, stride = w * 4;
        uint8_t *tile = calloc(h, stride);
        CGContextRef ctx = CGBitmapContextCreate(tile, w, h, 8, stride, f->rgb,
            (CGBitmapInfo)kCGImageAlphaPremultipliedLast | kCGBitmapByteOrder32Big);
        if (!ctx) { free(tile); return 0; }
        NSDictionary *attrs = @{
            (id)kCTFontAttributeName : (id)f->face[style & 3],
            (id)kCTForegroundColorAttributeName : (id)NSColor.whiteColor.CGColor,
            (id)kCTLigatureAttributeName : @0
        };
        NSAttributedString *string = [[[NSAttributedString alloc] initWithString:text attributes:attrs] autorelease];
        CTLineRef line = CTLineCreateWithAttributedString((CFAttributedStringRef)string);
        BOOL color = NO, foreign = NO;
        for (id run in (NSArray *)CTLineGetGlyphRuns(line)) {
            CTFontRef used = (CTFontRef)[(NSDictionary *)CTRunGetAttributes((CTRunRef)run)
                                             objectForKey:(id)kCTFontAttributeName];
            if (CTFontGetSymbolicTraits(used) & kCTFontTraitColorGlyphs) color = YES;
            if (!CFEqual(used, f->face[style & 3])) foreign = YES;
        }
        CGContextSetShouldAntialias(ctx, true);
        CGContextSetShouldSmoothFonts(ctx, false);
        CGContextSetShouldSubpixelPositionFonts(ctx, false);
        double x = 0, y = f->baseline, k = 1;
        CGRect box = CTLineGetBoundsWithOptions(line, kCTLineBoundsUseGlyphPathBounds);
        double advance = CTLineGetTypographicBounds(line, NULL, NULL, NULL);
        // Shrink and center glyphs from other fonts that would not fit.
        if (color || foreign || CGRectGetMaxX(box) > w + 1.5) {
            double need = MAX(advance, CGRectGetMaxX(box));
            if (need > w) k = w / need;
            if (color && box.size.height > h) k = MIN(k, h / box.size.height);
            x = (w - need * k) / 2;
            if (color) y = (h - box.size.height * k) / 2 - box.origin.y * k;
        }
        CGContextTranslateCTM(ctx, x, y);
        CGContextScaleCTM(ctx, k, k);
        CGContextSetTextPosition(ctx, 0, 0);
        CTLineDraw(line, ctx);
        CFRelease(line);
        CGContextRelease(ctx);
        for (size_t row = 0; row < h; row++) {
            memcpy(atlas + (left + row * f->w) * 4, tile + row * stride, f->w * 4);
            if (span == 2) memcpy(atlas + (right + row * f->w) * 4, tile + row * stride + f->w * 4, f->w * 4);
        }
        free(tile);
        return color ? 2 : 1;
    }
}
