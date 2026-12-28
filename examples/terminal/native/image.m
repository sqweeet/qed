// Decode in memory. Only the explicit --image command opens a local file.
#import <Foundation/Foundation.h>
#import <ImageIO/ImageIO.h>
#import <Metal/Metal.h>
#include <zlib.h>

static CGImageRef thumbnail(CGImageSourceRef source, int limit) {
    if (!source || !CGImageSourceGetCount(source)) return NULL;
    NSDictionary *info = [(NSDictionary *)CGImageSourceCopyPropertiesAtIndex(source, 0, NULL) autorelease];
    int64_t w = [info[(id)kCGImagePropertyPixelWidth] longLongValue];
    int64_t h = [info[(id)kCGImagePropertyPixelHeight] longLongValue];
    if (w <= 0 || h <= 0 || w > 32768 || h > 32768 || w * h > 100000000) return NULL;
    NSDictionary *opts = @{
        (id)kCGImageSourceCreateThumbnailFromImageAlways: @YES,
        (id)kCGImageSourceCreateThumbnailWithTransform: @YES,
        (id)kCGImageSourceThumbnailMaxPixelSize: @(MIN(limit, MAX(w, h)))
    };
    return CGImageSourceCreateThumbnailAtIndex(source, 0, (CFDictionaryRef)opts);
}

static CGImageRef rawImage(NSData *data, int64_t w, int64_t h, int bits, BOOL compressed) {
    if (w <= 0 || h <= 0 || w > 16384 || h > 16384 || w * h > 16777216) return NULL;
    size_t stride = w * (bits / 8);
    size_t size = stride * h;
    if (compressed) {
        NSMutableData *decoded = [NSMutableData dataWithLength:size];
        uLongf length = size;
        if (uncompress(decoded.mutableBytes, &length, data.bytes, data.length) != Z_OK || length != size)
            return NULL;
        data = decoded;
    }
    if (data.length != size) return NULL;
    CGDataProviderRef provider = CGDataProviderCreateWithCFData((CFDataRef)data);
    CGColorSpaceRef rgb = CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
    CGImageRef image = CGImageCreate(w, h, 8, bits, stride, rgb,
        (CGBitmapInfo)(bits == 32 ? kCGImageAlphaLast : kCGImageAlphaNone), provider, NULL, true, kCGRenderingIntentDefault);
    CGColorSpaceRelease(rgb);
    CGDataProviderRelease(provider);
    return image;
}

CGImageRef photo_decode(const uint8_t *bytes, int64_t count, int64_t format,
                        int64_t w, int64_t h, int64_t compressed, int64_t *size) {
    @autoreleasepool {
        if (!bytes || count <= 0 || count > 24 * 1024 * 1024) return NULL;
        NSData *encoded = [NSData dataWithBytesNoCopy:(void *)bytes length:count freeWhenDone:NO];
        NSData *data = [[[NSData alloc] initWithBase64EncodedData:encoded options:0] autorelease];
        if (!data.length) return NULL;
        CGImageRef image = NULL;
        if (format == 100 && !compressed) {
            CGImageSourceRef source = CGImageSourceCreateWithData((CFDataRef)data, NULL);
            image = thumbnail(source, 4096);
            if (source) CFRelease(source);
        } else if (format == 24 || format == 32) {
            image = rawImage(data, w, h, (int)format, compressed != 0);
        }
        if (image) {
            size[0] = CGImageGetWidth(image);
            size[1] = CGImageGetHeight(image);
        }
        return image;
    }
}

void photo_close(CGImageRef image) { CGImageRelease(image); }

// The Metal shader reads premultiplied sRGB pixels, top row first.
int64_t photo_draw(CGImageRef image, id<MTLBuffer> buffer, int64_t offset,
                   int64_t width, int64_t height, int64_t stretch) {
    if (!image || !buffer || offset < 0 || width <= 0 || height <= 0 || width > 32768 || height > 32768)
        return 0;
    if (offset > (int64_t)buffer.length / 4 - width * height) return 0;
    uint8_t *pixels = (uint8_t *)buffer.contents + offset * 4;
    CGColorSpaceRef rgb = CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
    CGContextRef ctx = CGBitmapContextCreate(pixels, width, height, 8, width * 4, rgb,
        (CGBitmapInfo)kCGImageAlphaPremultipliedLast | kCGBitmapByteOrder32Big);
    CGColorSpaceRelease(rgb);
    if (!ctx) return 0;
    CGRect box = CGRectMake(0, 0, width, height);
    CGContextClearRect(ctx, box);
    if (!stretch) {
        double w = CGImageGetWidth(image), h = CGImageGetHeight(image);
        double scale = MIN(width / w, height / h);
        box = CGRectMake(0, height - h * scale, w * scale, h * scale);
    }
    CGContextSetInterpolationQuality(ctx, kCGInterpolationHigh);
    CGContextDrawImage(ctx, box, image);
    CGContextRelease(ctx);
    return 1;
}

// Emit a standard Kitty direct transfer, even for JPEGs and HEIC photos.
int64_t photo_print(const char *path) {
    @autoreleasepool {
        NSString *name = [NSString stringWithUTF8String:path];
        if (!name.length) return 1;
        NSURL *url = [NSURL fileURLWithPath:name.stringByExpandingTildeInPath];
        CGImageSourceRef source = CGImageSourceCreateWithURL((CFURLRef)url, NULL);
        CGImageRef image = thumbnail(source, 2048);
        if (source) CFRelease(source);
        if (!image) {
            fprintf(stderr, "lemma: cannot read image: %s\n", path);
            return 1;
        }
        NSMutableData *png = [NSMutableData data];
        CGImageDestinationRef dest = CGImageDestinationCreateWithData((CFMutableDataRef)png, CFSTR("public.png"), 1, NULL);
        if (dest) CGImageDestinationAddImage(dest, image, NULL);
        CGImageRelease(image);
        BOOL ok = dest && CGImageDestinationFinalize(dest);
        if (dest) CFRelease(dest);
        if (!ok || png.length > 18 * 1024 * 1024) {
            fprintf(stderr, "lemma: failed to encode image: %s\n", path);
            return 1;
        }
        NSData *encoded = [png base64EncodedDataWithOptions:0];
        for (NSUInteger pos = 0; pos < encoded.length; pos += 4096) {
            NSUInteger n = MIN(4096, encoded.length - pos);
            printf("\033_G%sm=%d;", pos ? "" : "a=T,f=100,q=2,", pos + n < encoded.length);
            fwrite((const uint8_t *)encoded.bytes + pos, 1, n, stdout);
            fputs("\033\\", stdout);
        }
        putchar('\n');
        return fflush(stdout) || ferror(stdout);
    }
}
