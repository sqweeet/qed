// Windows, tabs, menus and input. Everything becomes an Event for QED, which
// decides what it means.
#import <AppKit/AppKit.h>
#import <Carbon/Carbon.h>
#import <Metal/Metal.h>
#import <QuartzCore/CAMetalLayer.h>

enum { TEXT = 1, KEY, DOWN, UP, MOVE, WHEEL, RESIZE, FOCUS, CLOSE, COMMAND, PREEDIT, PASTE, QUIT };

typedef struct {
    int64_t kind;
    void *win;
    int64_t key, mods, clicks;
    double x, y;
} Event;

typedef struct App { int64_t (*frame)(struct App *, int64_t); } App;

static App *app;
static NSMutableArray *queue;
static char *eventText;

static void push(int64_t kind, NSWindow *win, Event e, NSString *text) {
    e.kind = kind;
    e.win = win;
    [queue addObject:@[[NSData dataWithBytes:&e length:sizeof(e)], text ?: @""]];
}

int64_t term_event(Event *out) {
    @autoreleasepool {
        if (!queue.count) return 0;
        NSArray *item = queue[0];
        [item[0] getBytes:out length:sizeof(*out)];
        free(eventText);
        eventText = strdup([item[1] UTF8String] ?: "");
        [queue removeObjectAtIndex:0];
        return 1;
    }
}

const char *term_event_text(void) { return eventText ?: ""; }

// AppKit loops internally while resizing or tracking a menu. Draw from there.
static BOOL tracking(void) {
    NSRunLoopMode mode = NSRunLoop.currentRunLoop.currentMode;
    return mode && ![mode isEqualToString:NSDefaultRunLoopMode];
}

void term_wake(void) {
    if (!NSApp) return;
    if (tracking()) { app->frame(app, 1); return; }
    [NSApp postEvent:[NSEvent otherEventWithType:NSEventTypeApplicationDefined location:NSZeroPoint
        modifierFlags:0 timestamp:0 windowNumber:0 context:nil subtype:0 data1:0 data2:0] atStart:NO];
}

static int64_t modifiers(NSEvent *e) {
    NSEventModifierFlags f = e.modifierFlags;
    return !!(f & NSEventModifierFlagShift) | !!(f & NSEventModifierFlagOption) << 1 |
           !!(f & NSEventModifierFlagControl) << 2 | !!(f & NSEventModifierFlagCommand) << 3;
}

@interface TermView : NSView <NSTextInputClient> {
@public
    NSMutableAttributedString *marked;
    NSRect caret;
    BOOL optionAlt;
}
@end

@implementation TermView
- (instancetype)initWithFrame:(NSRect)frame {
    if ((self = [super initWithFrame:frame])) {
        marked = [NSMutableAttributedString new];
        self.wantsLayer = YES;
        self.layerContentsRedrawPolicy = NSViewLayerContentsRedrawNever;
        [self registerForDraggedTypes:@[NSPasteboardTypeFileURL, NSPasteboardTypeString]];
        [self addTrackingArea:[[[NSTrackingArea alloc] initWithRect:NSZeroRect
            options:NSTrackingMouseMoved | NSTrackingActiveInKeyWindow | NSTrackingInVisibleRect
            owner:self userInfo:nil] autorelease]];
    }
    return self;
}
- (void)dealloc { [marked release]; [super dealloc]; }
- (CALayer *)makeBackingLayer {
    CAMetalLayer *layer = [CAMetalLayer layer];
    layer.device = [MTLCreateSystemDefaultDevice() autorelease];
    layer.pixelFormat = MTLPixelFormatBGRA8Unorm;
    CGColorSpaceRef srgb = CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
    layer.colorspace = srgb;
    CGColorSpaceRelease(srgb);
    layer.contentsGravity = kCAGravityTopLeft; // do not stretch while resizing
    layer.actions = @{@"contents" : NSNull.null, @"bounds" : NSNull.null, @"position" : NSNull.null};
    return layer;
}
- (BOOL)isFlipped { return YES; }
- (BOOL)acceptsFirstResponder { return YES; }
- (BOOL)mouseDownCanMoveWindow { return NO; }

- (void)fit {
    CAMetalLayer *layer = (CAMetalLayer *)self.layer;
    double scale = self.window.backingScaleFactor ?: 1;
    CGSize size = [self convertRectToBacking:self.bounds].size;
    if (size.width < 1 || size.height < 1) return;
    layer.contentsScale = scale;
    if (!CGSizeEqualToSize(size, layer.drawableSize)) layer.drawableSize = size;
    push(RESIZE, self.window, (Event){0}, nil);
    if (self.window.inLiveResize) app->frame(app, 1);
    else term_wake();
}
- (void)setFrameSize:(NSSize)size { [super setFrameSize:size]; if (self.window) [self fit]; }
- (void)viewDidChangeBackingProperties { [super viewDidChangeBackingProperties]; if (self.window) [self fit]; }

- (void)mouse:(NSEvent *)e kind:(int)kind button:(int)button {
    NSPoint p = [self convertPoint:e.locationInWindow fromView:nil];
    double k = self.window.backingScaleFactor;
    push(kind, self.window, (Event){.key = button, .mods = modifiers(e),
        .clicks = kind == MOVE ? 0 : e.clickCount, .x = p.x * k, .y = p.y * k}, nil);
}
- (void)mouseDown:(NSEvent *)e { [self mouse:e kind:DOWN button:0]; }
- (void)rightMouseDown:(NSEvent *)e { [self mouse:e kind:DOWN button:2]; }
- (void)otherMouseDown:(NSEvent *)e { [self mouse:e kind:DOWN button:1]; }
- (void)mouseUp:(NSEvent *)e { [self mouse:e kind:UP button:0]; }
- (void)rightMouseUp:(NSEvent *)e { [self mouse:e kind:UP button:2]; }
- (void)otherMouseUp:(NSEvent *)e { [self mouse:e kind:UP button:1]; }
- (void)mouseDragged:(NSEvent *)e { [self mouse:e kind:MOVE button:0]; }
- (void)rightMouseDragged:(NSEvent *)e { [self mouse:e kind:MOVE button:2]; }
- (void)otherMouseDragged:(NSEvent *)e { [self mouse:e kind:MOVE button:1]; }
- (void)mouseMoved:(NSEvent *)e { [self mouse:e kind:MOVE button:3]; }
- (void)scrollWheel:(NSEvent *)e {
    NSPoint p = [self convertPoint:e.locationInWindow fromView:nil];
    double k = self.window.backingScaleFactor;
    // Trackpads report points, wheels report lines. `clicks` tells them apart.
    push(WHEEL, self.window, (Event){.key = (int64_t)llround(e.scrollingDeltaY * 1000), .mods = modifiers(e),
        .clicks = e.hasPreciseScrollingDeltas, .x = p.x * k, .y = p.y * k}, nil);
}
- (void)resetCursorRects { [self addCursorRect:self.bounds cursor:NSCursor.IBeamCursor]; }

// Keyboard layouts put the finished text in the event. Only composition needs
// the input method, whose replies may never arrive in a loop AppKit does not run.
static BOOL plainLayout(void) {
    TISInputSourceRef source = TISCopyCurrentKeyboardInputSource();
    if (!source) return YES;
    CFStringRef type = TISGetInputSourceProperty(source, kTISPropertyInputSourceType);
    BOOL plain = type && CFEqual(type, kTISTypeKeyboardLayout);
    CFRelease(source);
    return plain;
}

- (void)keyDown:(NSEvent *)e {
    int64_t mods = modifiers(e);
    NSString *bare = e.charactersIgnoringModifiers ?: @"";
    unichar c = bare.length ? [bare characterAtIndex:0] : 0;
    BOOL special = c < 32 || c == 127 || (c >= 0xF700 && c <= 0xF8FF) || c == 25;
    // An empty string is a dead key, which the input method must see.
    if (!bare.length) special = NO;
    if (!marked.length && (special || (mods & 12) || ((mods & 2) && optionAlt && bare.length)))
        push(KEY, self.window, (Event){.key = e.keyCode, .mods = mods}, bare);
    else if (!marked.length && e.characters.length && plainLayout())
        push(TEXT, self.window, (Event){0}, e.characters);
    else [self interpretKeyEvents:@[e]];
}
- (BOOL)performKeyEquivalent:(NSEvent *)e {
    NSString *s = e.charactersIgnoringModifiers;
    if (modifiers(e) == 8 && s.length == 1) {
        NSInteger n = [s characterAtIndex:0] - '1';
        NSArray<NSWindow *> *tabs = self.window.tabbedWindows;
        if (n == 8) n = tabs.count - 1;
        if (n >= 0 && n < 9 && tabs.count) {
            if (n < (NSInteger)tabs.count) [tabs[n] makeKeyAndOrderFront:nil];
            return YES;
        }
    }
    return [super performKeyEquivalent:e];
}

// Text input, including dead keys and composition for CJK.
static NSString *plain(id s) { return [s isKindOfClass:NSAttributedString.class] ? [s string] : s; }
- (void)insertText:(id)s replacementRange:(NSRange)r {
    [self unmarkText];
    push(TEXT, self.window, (Event){0}, plain(s));
}
- (void)setMarkedText:(id)s selectedRange:(NSRange)a replacementRange:(NSRange)r {
    [marked.mutableString setString:plain(s)];
    push(PREEDIT, self.window, (Event){0}, plain(s));
}
- (void)unmarkText {
    if (!marked.length) return;
    [marked.mutableString setString:@""];
    push(PREEDIT, self.window, (Event){0}, @"");
}
- (BOOL)hasMarkedText { return marked.length > 0; }
- (NSRange)markedRange { return marked.length ? NSMakeRange(0, marked.length) : NSMakeRange(NSNotFound, 0); }
- (NSRange)selectedRange { return NSMakeRange(0, 0); }
- (NSArray *)validAttributesForMarkedText { return @[]; }
- (NSAttributedString *)attributedSubstringForProposedRange:(NSRange)r actualRange:(NSRangePointer)a { return nil; }
- (NSUInteger)characterIndexForPoint:(NSPoint)p { return 0; }
- (NSRect)firstRectForCharacterRange:(NSRange)r actualRange:(NSRangePointer)a {
    return [self.window convertRectToScreen:[self convertRect:caret toView:nil]];
}
- (void)doCommandBySelector:(SEL)s { }

- (NSDragOperation)draggingEntered:(id<NSDraggingInfo>)info { return NSDragOperationCopy; }
- (BOOL)performDragOperation:(id<NSDraggingInfo>)info {
    NSPasteboard *board = info.draggingPasteboard;
    NSArray<NSURL *> *files = [board readObjectsForClasses:@[NSURL.class]
        options:@{NSPasteboardURLReadingFileURLsOnlyKey : @YES}];
    NSMutableArray *parts = [NSMutableArray array];
    for (NSURL *file in files) {
        NSString *quoted = [file.path stringByReplacingOccurrencesOfString:@"'" withString:@"'\\''"];
        [parts addObject:[NSString stringWithFormat:@"'%@' ", quoted]];
    }
    NSString *text = parts.count ? [parts componentsJoinedByString:@""] : [board stringForType:NSPasteboardTypeString];
    if (text) push(PASTE, self.window, (Event){0}, text);
    return text != nil;
}
@end

@interface TermWindow : NSWindow <NSWindowDelegate>
@end
@implementation TermWindow
- (BOOL)windowShouldClose:(id)sender { push(CLOSE, self, (Event){0}, nil); return NO; }
- (void)windowDidBecomeKey:(NSNotification *)n { push(FOCUS, self, (Event){.key = 1}, nil); }
- (void)windowDidResignKey:(NSNotification *)n { push(FOCUS, self, (Event){.key = 0}, nil); }
- (void)windowDidChangeOcclusionState:(NSNotification *)n { push(RESIZE, self, (Event){0}, nil); }
- (void)newWindowForTab:(id)sender { push(COMMAND, self, (Event){.key = 1}, nil); }
- (void)command:(NSMenuItem *)item { push(COMMAND, self, (Event){.key = item.tag}, nil); }
@end

@interface TermDelegate : NSObject <NSApplicationDelegate>
@end
@implementation TermDelegate
// `run` completes the launch, then QED takes over the event loop.
- (void)applicationDidFinishLaunching:(NSNotification *)n {
    [NSApp stop:nil];
    [NSApp postEvent:[NSEvent otherEventWithType:NSEventTypeApplicationDefined location:NSZeroPoint
        modifierFlags:0 timestamp:0 windowNumber:0 context:nil subtype:0 data1:0 data2:0] atStart:YES];
}
- (NSApplicationTerminateReply)applicationShouldTerminate:(NSApplication *)a {
    push(QUIT, a.keyWindow, (Event){0}, nil);
    return NSTerminateCancel;
}
@end

static void item(NSMenu *menu, NSString *title, SEL action, NSString *key, int64_t tag) {
    NSMenuItem *m = [menu addItemWithTitle:title action:action keyEquivalent:key];
    m.tag = tag;
}

static NSMenu *submenu(NSMenu *bar, NSString *title) {
    NSMenuItem *holder = [bar addItemWithTitle:title action:nil keyEquivalent:@""];
    NSMenu *menu = [[[NSMenu alloc] initWithTitle:title] autorelease];
    holder.submenu = menu;
    return menu;
}

static void menus(void) {
    SEL run = @selector(command:);
    NSMenu *bar = [[NSMenu new] autorelease];
    NSMenu *m = submenu(bar, @"Lemma");
    item(m, @"About Lemma", @selector(orderFrontStandardAboutPanel:), @"", 0);
    [m addItem:NSMenuItem.separatorItem];
    item(m, @"Settings…", run, @",", 11);
    item(m, @"Reload Settings", run, @"<", 12);
    [m addItem:NSMenuItem.separatorItem];
    item(m, @"Hide Lemma", @selector(hide:), @"h", 0);
    item(m, @"Quit Lemma", @selector(terminate:), @"q", 0);
    m = submenu(bar, @"Shell");
    item(m, @"New Tab", run, @"t", 1);
    item(m, @"New Window", run, @"n", 2);
    [m addItem:NSMenuItem.separatorItem];
    item(m, @"Close", run, @"w", 3);
    m = submenu(bar, @"Edit");
    item(m, @"Copy", run, @"c", 4);
    item(m, @"Paste", run, @"v", 5);
    item(m, @"Select All", run, @"a", 6);
    [m addItem:NSMenuItem.separatorItem];
    item(m, @"Clear", run, @"k", 10);
    m = submenu(bar, @"View");
    item(m, @"Bigger", run, @"=", 7);
    item(m, @"Smaller", run, @"-", 8);
    item(m, @"Actual Size", run, @"0", 9);
    [m addItem:NSMenuItem.separatorItem];
    item(m, @"Full Screen", @selector(toggleFullScreen:), @"\r", 0);
    m = submenu(bar, @"Window");
    item(m, @"Minimize", @selector(performMiniaturize:), @"m", 0);
    NSApp.windowsMenu = m;
    NSApp.mainMenu = bar;
}

// A dark tile with a prompt and a cursor.
static NSImage *icon(void) {
    return [NSImage imageWithSize:NSMakeSize(512, 512) flipped:NO drawingHandler:^BOOL(NSRect r) {
        NSRect tile = NSInsetRect(r, 50, 50);
        NSBezierPath *shape = [NSBezierPath bezierPathWithRoundedRect:tile xRadius:92 yRadius:92];
        NSGradient *fill = [[[NSGradient alloc]
            initWithStartingColor:[NSColor colorWithSRGBRed:0.17 green:0.19 blue:0.24 alpha:1]
                      endingColor:[NSColor colorWithSRGBRed:0.07 green:0.08 blue:0.10 alpha:1]] autorelease];
        [fill drawInBezierPath:shape angle:-90];
        NSBezierPath *prompt = [NSBezierPath bezierPath];
        [prompt moveToPoint:NSMakePoint(142, 334)];
        [prompt lineToPoint:NSMakePoint(222, 256)];
        [prompt lineToPoint:NSMakePoint(142, 178)];
        prompt.lineWidth = 34;
        prompt.lineCapStyle = NSLineCapStyleRound;
        prompt.lineJoinStyle = NSLineJoinStyleRound;
        [[NSColor colorWithSRGBRed:0.84 green:0.85 blue:0.88 alpha:1] setStroke];
        [prompt stroke];
        [[NSColor colorWithSRGBRed:0.95 green:0.70 blue:0.42 alpha:1] setFill];
        [[NSBezierPath bezierPathWithRoundedRect:NSMakeRect(272, 168, 86, 176) xRadius:10 yRadius:10] fill];
        return YES;
    }];
}

void term_start(App *a) {
    @autoreleasepool {
        app = a;
        queue = [NSMutableArray new];
        // Held keys repeat instead of opening the accent picker.
        [NSUserDefaults.standardUserDefaults registerDefaults:@{@"ApplePressAndHoldEnabled" : @NO}];
        [NSApplication sharedApplication];
        [NSApp setActivationPolicy:NSApplicationActivationPolicyRegular];
        NSApp.delegate = [TermDelegate new];
        NSApp.applicationIconImage = icon();
        menus();
        [NSApp run];
        [NSApp activateIgnoringOtherApps:YES];
    }
}

// A binary started from another terminal is not brought forward by macOS, so
// keys would keep going to that terminal. Ask until it takes, but only during
// launch: later the user may have switched away on purpose.
static BOOL claimFocus(void) {
    static BOOL done;
    static double start;
    if (done) return NO;
    double now = NSProcessInfo.processInfo.systemUptime;
    if (!start) start = now;
    if (NSApp.active || now - start > 2) { done = YES; return NO; }
    ProcessSerialNumber me = {0, kCurrentProcess};
    SetFrontProcessWithOptions(&me, kSetFrontProcessFrontWindowOnly);
    [NSRunningApplication.currentApplication activateWithOptions:NSApplicationActivateAllWindows];
    [NSApp activateIgnoringOtherApps:YES];
    [NSApp.orderedWindows.firstObject makeKeyAndOrderFront:nil];
    return YES;
}

void term_pump(int64_t ms) {
    @autoreleasepool {
        if (claimFocus() && (ms < 0 || ms > 50)) ms = 50;
        NSDate *until = ms < 0 ? NSDate.distantFuture : [NSDate dateWithTimeIntervalSinceNow:ms / 1000.0];
        if (queue.count) until = NSDate.distantPast;
        NSEvent *e;
        while ((e = [NSApp nextEventMatchingMask:NSEventMaskAny untilDate:until
                                          inMode:NSDefaultRunLoopMode dequeue:YES])) {
            [NSApp sendEvent:e];
            until = NSDate.distantPast;
        }
        [NSApp updateWindows];
    }
}

double term_scale(void) { return NSScreen.mainScreen.backingScaleFactor ?: 2; }

NSWindow *term_window(NSWindow *parent, int64_t tab, double width, double height) {
    @autoreleasepool {
        double scale = term_scale();
        NSRect frame = NSMakeRect(0, 0, width / scale, height / scale);
        TermWindow *w = [[TermWindow alloc] initWithContentRect:frame
            styleMask:NSWindowStyleMaskTitled | NSWindowStyleMaskClosable | NSWindowStyleMaskResizable |
                      NSWindowStyleMaskMiniaturizable
            backing:NSBackingStoreBuffered defer:NO];
        w.releasedWhenClosed = NO;
        w.delegate = w;
        w.titlebarAppearsTransparent = YES;
        w.tabbingIdentifier = @"lemma";
        w.collectionBehavior = NSWindowCollectionBehaviorFullScreenPrimary;
        w.contentMinSize = NSMakeSize(160, 80);
        TermView *view = [[[TermView alloc] initWithFrame:frame] autorelease];
        w.contentView = view;
        [w makeFirstResponder:view];
        if (parent && tab) {
            [parent addTabbedWindow:w ordered:NSWindowAbove];
        } else {
            w.tabbingMode = NSWindowTabbingModeDisallowed;
            if (parent) [w setFrameTopLeftPoint:NSMakePoint(NSMinX(parent.frame) + 24, NSMaxY(parent.frame) - 24)];
            else [w center];
        }
        [w makeKeyAndOrderFront:nil];
        w.tabbingMode = NSWindowTabbingModeAutomatic;
        [view fit];
        return w;
    }
}

void term_window_style(NSWindow *w, int64_t bg, double alpha, int64_t optionAlt) {
    @autoreleasepool {
        double r = (bg >> 16 & 255) / 255.0, g = (bg >> 8 & 255) / 255.0, b = (bg & 255) / 255.0;
        BOOL dark = 0.3 * r + 0.59 * g + 0.11 * b < 0.5;
        w.appearance = [NSAppearance appearanceNamed:dark ? NSAppearanceNameDarkAqua : NSAppearanceNameAqua];
        w.opaque = alpha >= 1;
        w.backgroundColor = [NSColor colorWithSRGBRed:r green:g blue:b alpha:alpha];
        TermView *view = (TermView *)w.contentView;
        view.layer.opaque = alpha >= 1;
        view->optionAlt = optionAlt != 0;
    }
}

// out: width and height in pixels, scale, visible, frame interval in ms.
void term_window_info(NSWindow *w, double *out) {
    CGSize size = ((CAMetalLayer *)w.contentView.layer).drawableSize;
    out[0] = size.width;
    out[1] = size.height;
    out[2] = w.backingScaleFactor;
    out[3] = (w.occlusionState & NSWindowOcclusionStateVisible) != 0;
    out[4] = 1000.0 / MAX(30, w.screen.maximumFramesPerSecond) + 1;
}

void term_window_title(NSWindow *w, const char *text) {
    @autoreleasepool {
        NSString *s = [NSString stringWithUTF8String:text ?: ""];
        if (s && ![w.title isEqualToString:s]) w.title = s;
    }
}

void term_window_caret(NSWindow *w, double x, double y, double h) {
    double k = w.backingScaleFactor;
    ((TermView *)w.contentView)->caret = NSMakeRect(x / k, y / k, 1, h / k);
}

void term_window_close(NSWindow *w) {
    @autoreleasepool {
        // Drop events that still name this window.
        for (NSInteger i = queue.count - 1; i >= 0; i--) {
            const Event *e = [queue[i][0] bytes];
            if (e->win == w) [queue removeObjectAtIndex:i];
        }
        w.delegate = nil;
        [w close];
    }
}

int64_t term_confirm(NSWindow *w) {
    @autoreleasepool {
        NSAlert *alert = [[NSAlert new] autorelease];
        alert.messageText = @"A process is still running";
        alert.informativeText = @"Closing the terminal will end it.";
        [alert addButtonWithTitle:@"Close"];
        [alert addButtonWithTitle:@"Cancel"];
        return [alert runModal] == NSAlertFirstButtonReturn;
    }
}

void term_copy(const char *text) {
    @autoreleasepool {
        NSString *s = [NSString stringWithUTF8String:text ?: ""];
        if (!s.length) return;
        [NSPasteboard.generalPasteboard clearContents];
        [NSPasteboard.generalPasteboard setString:s forType:NSPasteboardTypeString];
    }
}

const char *term_clipboard(void) {
    static char *last;
    @autoreleasepool {
        free(last);
        last = strdup([NSPasteboard.generalPasteboard stringForType:NSPasteboardTypeString].UTF8String ?: "");
        return last;
    }
}

void term_open(const char *target) {
    @autoreleasepool {
        NSString *s = [NSString stringWithUTF8String:target ?: ""];
        NSURL *url = [s hasPrefix:@"/"] ? [NSURL fileURLWithPath:s] : [NSURL URLWithString:s];
        if (!url) return;
        if (![NSWorkspace.sharedWorkspace openURL:url] && url.isFileURL)
            [NSWorkspace.sharedWorkspace openURLs:@[url]
                withApplicationAtURL:[NSURL fileURLWithPath:@"/System/Applications/TextEdit.app"]
                configuration:NSWorkspaceOpenConfiguration.configuration completionHandler:nil];
    }
}

void term_attention(void) { if (!NSApp.active) [NSApp requestUserAttention:NSInformationalRequest]; }
