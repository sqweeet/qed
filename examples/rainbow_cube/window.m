// Тонкая Cocoa-прослойка для examples/rainbow_cube: окно + вывод RGBA-буфера.
// Вся 3D-математика и растеризация живут в main.qed.
#import <Cocoa/Cocoa.h>
#include <stdint.h>
#include <time.h>

static NSWindow *g_window;
static NSImageView *g_view;
static int64_t g_w, g_h;
static int g_closed;

@interface QedWinDelegate : NSObject <NSWindowDelegate>
@end
@implementation QedWinDelegate
- (void)windowWillClose:(NSNotification *)n { g_closed = 1; }
@end

// Открывает окно w x h (в точках); буфер — px_w x px_h пикселей (для Retina px = 2 * pt).
int64_t win_open(int64_t w, int64_t h, int64_t px_w, int64_t px_h, const char *title) {
    @autoreleasepool {
        [NSApplication sharedApplication];
        [NSApp setActivationPolicy:NSApplicationActivationPolicyRegular];
        NSRect r = NSMakeRect(0, 0, (CGFloat)w, (CGFloat)h);
        g_window = [[NSWindow alloc] initWithContentRect:r
                                               styleMask:NSWindowStyleMaskTitled | NSWindowStyleMaskClosable |
                                                         NSWindowStyleMaskMiniaturizable
                                                 backing:NSBackingStoreBuffered
                                                   defer:NO];
        [g_window setTitle:[NSString stringWithUTF8String:title]];
        [g_window setReleasedWhenClosed:NO];
        [g_window setDelegate:[QedWinDelegate new]];
        [g_window setBackgroundColor:[NSColor whiteColor]];
        g_view = [[NSImageView alloc] initWithFrame:r];
        [g_view setImageScaling:NSImageScaleAxesIndependently];
        [g_window setContentView:g_view];
        [g_window center];
        [g_window makeKeyAndOrderFront:nil];
        [NSApp finishLaunching];
        [NSApp activateIgnoringOtherApps:YES];
        g_w = px_w;
        g_h = px_h;
    }
    return 1;
}

// Обрабатывает события. Возвращает 0, если окно закрыто или нажат Esc.
int64_t win_poll(void) {
    @autoreleasepool {
        NSEvent *e;
        while ((e = [NSApp nextEventMatchingMask:NSEventMaskAny
                                       untilDate:[NSDate distantPast]
                                          inMode:NSDefaultRunLoopMode
                                         dequeue:YES])) {
            if ([e type] == NSEventTypeKeyDown && [e keyCode] == 53) return 0; // Esc
            [NSApp sendEvent:e];
        }
    }
    return g_closed ? 0 : 1;
}

// Показывает RGBA-буфер (4 байта на пиксель) в окне.
void win_present(const uint8_t *rgba) {
    @autoreleasepool {
        CGColorSpaceRef cs = CGColorSpaceCreateDeviceRGB();
        CFDataRef data = CFDataCreate(NULL, rgba, (CFIndex)(g_w * g_h * 4));
        CGDataProviderRef prov = CGDataProviderCreateWithCFData(data);
        CGImageRef img = CGImageCreate((size_t)g_w, (size_t)g_h, 8, 32, (size_t)(g_w * 4), cs,
                                       kCGImageAlphaNoneSkipLast | kCGBitmapByteOrderDefault, prov, NULL,
                                       false, kCGRenderingIntentDefault);
        NSImage *ns = [[NSImage alloc] initWithCGImage:img size:[g_view bounds].size];
        [g_view setImage:ns];
        [g_view display];
        CGImageRelease(img);
        CGDataProviderRelease(prov);
        CFRelease(data);
        CGColorSpaceRelease(cs);
    }
}

// Монотонное время в секундах.
double win_time(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

// Сохраняет буфер в PPM (для скриншотов без окна: `./cube --shot out.ppm`).
int64_t win_save_ppm(const uint8_t *rgba, int64_t w, int64_t h, const char *path) {
    FILE *f = fopen(path, "wb");
    if (!f) return 0;
    fprintf(f, "P6\n%lld %lld\n255\n", (long long)w, (long long)h);
    for (int64_t i = 0; i < w * h; i++) fwrite(rgba + i * 4, 1, 3, f);
    fclose(f);
    return 1;
}
