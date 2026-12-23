#import "gpu.h"
#import <AppKit/AppKit.h>
#import <QuartzCore/CAMetalLayer.h>

// Polling any window drains AppKit's shared queue. Preserve presses for
// their own window until the caller polls that window.
@interface QGPUWindow : NSWindow
@property(nonatomic) BOOL pendingPress;
@end
@implementation QGPUWindow
@end

void qgpu_release(id obj) {
    @autoreleasepool {
        if ([obj isKindOfClass:NSWindow.class]) [(NSWindow *)obj close];
        [obj release];
    }
}

static void resize(NSWindow *window) {
    NSView *view = window.contentView;
    CAMetalLayer *layer = (CAMetalLayer *)view.layer;
    layer.contentsScale = window.backingScaleFactor;
    CGSize size = [view convertRectToBacking:view.bounds].size;
    if (!CGSizeEqualToSize(size, layer.drawableSize)) layer.drawableSize = size;
}

NSWindow *qgpu_window(QGPU *gpu, const char *title, int64_t width, int64_t height) {
    @autoreleasepool {
        NSString *name = title ? [NSString stringWithUTF8String:title] : nil;
        if (!name || !NSThread.isMainThread) {
            qgpu_fail(gpu, "windows require a UTF-8 title and the main thread");
            return nil;
        }
        if (!NSApp) {
            [NSApplication sharedApplication];
            [NSApp setActivationPolicy:NSApplicationActivationPolicyRegular];
            [NSApp finishLaunching];
        }
        NSWindowStyleMask style = NSWindowStyleMaskTitled | NSWindowStyleMaskClosable |
                                  NSWindowStyleMaskResizable | NSWindowStyleMaskMiniaturizable;
        NSWindow *window = [[QGPUWindow alloc] initWithContentRect:NSMakeRect(0, 0, width, height)
                                  styleMask:style backing:NSBackingStoreBuffered defer:NO];
        if (!window) {
            qgpu_fail(gpu, "could not create window");
            return nil;
        }
        window.releasedWhenClosed = NO;
        window.title = name;
        CAMetalLayer *layer = [CAMetalLayer layer];
        layer.device = gpu->device;
        layer.pixelFormat = MTLPixelFormatBGRA8Unorm;
        window.contentView.layer = layer;
        window.contentView.wantsLayer = YES;
        [window center];
        [window makeKeyAndOrderFront:nil];
        resize(window);
        return window;
    }
}

int64_t qgpu_set_title(QGPU *gpu, NSWindow *window, const char *title) {
    @autoreleasepool {
        NSString *name = title ? [NSString stringWithUTF8String:title] : nil;
        if (![window isKindOfClass:NSWindow.class] || !name) {
            qgpu_fail(gpu, "set_title requires a window and a UTF-8 title");
            return 0;
        }
        window.title = name;
        return 1;
    }
}

// Matches WindowInput in lib.qed, including QED's 8-byte bool fields.
typedef struct {
    double x, y;
    int64_t width, height, inside, down, pressed;
} QGPUWindowInput;

int64_t qgpu_poll(QGPU *gpu, QGPUWindow *window, QGPUWindowInput *input) {
    @autoreleasepool {
        if (![window isKindOfClass:QGPUWindow.class]) {
            qgpu_fail(gpu, "poll requires a window");
            return 0;
        }
        for (;;) {
            NSEvent *event = [NSApp nextEventMatchingMask:NSEventMaskAny untilDate:NSDate.distantPast
                                                   inMode:NSDefaultRunLoopMode dequeue:YES];
            if (!event) break;
            if (event.type == NSEventTypeLeftMouseDown && [event.window isKindOfClass:QGPUWindow.class]) {
                QGPUWindow *target = (QGPUWindow *)event.window;
                NSView *view = target.contentView;
                NSPoint point = [view convertPoint:event.locationInWindow fromView:nil];
                if (NSPointInRect(point, view.bounds)) target.pendingPress = YES;
            }
            if (event.type == NSEventTypeKeyDown && event.window &&
                (event.keyCode == 53 || ((event.modifierFlags & NSEventModifierFlagCommand) &&
                 [event.charactersIgnoringModifiers isEqualToString:@"w"]))) {
                [event.window close];
            } else {
                [NSApp sendEvent:event];
            }
        }
        [NSApp updateWindows];
        if (!window.visible) return 0;
        resize(window);
        NSView *view = window.contentView;
        NSPoint mouse = [view convertPoint:window.mouseLocationOutsideOfEventStream fromView:nil];
        CGSize size = ((CAMetalLayer *)view.layer).drawableSize;
        BOOL inside = window.keyWindow && NSPointInRect(mouse, view.bounds);
        *input = (QGPUWindowInput) {
            mouse.x / MAX(1, NSWidth(view.bounds)), mouse.y / MAX(1, NSHeight(view.bounds)),
            (int64_t)size.width, (int64_t)size.height, inside,
            inside && (NSEvent.pressedMouseButtons & 1), window.pendingPress
        };
        window.pendingPress = NO;
        return 1;
    }
}

id<MTLTexture> qgpu_offscreen(QGPU *gpu, int64_t width, int64_t height) {
    @autoreleasepool {
        MTLTextureDescriptor *desc = [MTLTextureDescriptor
            texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm
            width:width height:height mipmapped:NO];
        desc.storageMode = MTLStorageModeShared;
        desc.usage = MTLTextureUsageRenderTarget;
        id<MTLTexture> texture = [gpu->device newTextureWithDescriptor:desc];
        if (!texture) qgpu_fail(gpu, "could not create offscreen texture");
        return texture;
    }
}

int64_t qgpu_draw(QGPU *gpu, id target, QGPUPipeline *p, id<MTLBuffer> *buffers,
                  int64_t count, int64_t vertices, const double *clear) {
    @autoreleasepool {
        if (!qgpu_validate(gpu, p, buffers, count)) return 0;
        id<CAMetalDrawable> drawable = nil;
        id<MTLTexture> texture = target;
        if ([target isKindOfClass:NSWindow.class]) {
            NSWindow *window = target;
            CAMetalLayer *layer = (CAMetalLayer *)window.contentView.layer;
            drawable = [layer nextDrawable];
            if (!drawable) {
                qgpu_fail(gpu, "window has no drawable");
                return 0;
            }
            texture = drawable.texture;
        }
        MTLRenderPassDescriptor *pass = [MTLRenderPassDescriptor renderPassDescriptor];
        MTLRenderPassColorAttachmentDescriptor *color = pass.colorAttachments[0];
        color.texture = texture;
        color.loadAction = MTLLoadActionClear;
        color.storeAction = MTLStoreActionStore;
        color.clearColor = MTLClearColorMake(clear[0], clear[1], clear[2], clear[3]);
        id<MTLCommandBuffer> cmd = [gpu->queue commandBuffer];
        id<MTLRenderCommandEncoder> enc = [cmd renderCommandEncoderWithDescriptor:pass];
        if (!enc) {
            qgpu_fail(gpu, "could not create render encoder");
            return 0;
        }
        [enc setRenderPipelineState:p->state];
        for (int64_t i = 0; i < count; i++) {
            [enc setVertexBuffer:buffers[i] offset:0 atIndex:i];
            [enc setFragmentBuffer:buffers[i] offset:0 atIndex:i];
        }
        [enc drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:vertices];
        [enc endEncoding];
        if (drawable) [cmd presentDrawable:drawable];
        return qgpu_submit(gpu, cmd);
    }
}

int64_t qgpu_pixels(QGPU *gpu, id<MTLTexture> texture, uint8_t *dst, int64_t size) {
    @autoreleasepool {
        if ([texture isKindOfClass:NSWindow.class]) {
            qgpu_fail(gpu, "read_pixels requires an offscreen surface");
            return 0;
        }
        NSUInteger w = texture.width, h = texture.height;
        if (!dst || (uint64_t)size != w * h * 4) {
            qgpu_fail(gpu, "expected width * height * 4 bytes for RGBA");
            return 0;
        }
        if (!qgpu_wait(gpu)) return 0;
        [texture getBytes:dst bytesPerRow:w * 4 fromRegion:MTLRegionMake2D(0, 0, w, h) mipmapLevel:0];
        for (int64_t i = 0; i < size; i += 4) {
            uint8_t blue = dst[i];
            dst[i] = dst[i + 2];
            dst[i + 2] = blue;
        }
        return 1;
    }
}
