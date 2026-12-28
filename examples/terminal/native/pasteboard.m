// Files and screenshots use the same quoting for Cmd-V and drag-and-drop.
#import <AppKit/AppKit.h>
#include <unistd.h>

static NSString *quote(NSString *path) {
    NSString *escaped = [path stringByReplacingOccurrencesOfString:@"'" withString:@"'\\''"];
    return [NSString stringWithFormat:@"'%@' ", escaped];
}

// Keep the file after paste: a command may use it long after the tab closes.
static NSString *savePNG(NSData *png) {
    if (!png.length) return nil;
    NSString *pattern = [NSTemporaryDirectory() stringByAppendingPathComponent:@"lemma-XXXXXX.png"];
    char *path = strdup(pattern.fileSystemRepresentation);
    int fd = mkstemps(path, 4);
    if (fd < 0) { free(path); return nil; }
    FILE *file = fdopen(fd, "wb");
    BOOL ok = file && fwrite(png.bytes, 1, png.length, file) == png.length;
    if (file) { if (fclose(file)) ok = NO; }
    else close(fd);
    NSString *result = nil;
    if (ok) result = quote([NSString stringWithUTF8String:path]);
    else unlink(path);
    free(path);
    return result;
}

NSString *term_paste_text(NSPasteboard *board) {
    NSArray<NSURL *> *files = [board readObjectsForClasses:@[NSURL.class]
        options:@{NSPasteboardURLReadingFileURLsOnlyKey : @YES}];
    NSMutableArray *parts = [NSMutableArray array];
    for (NSURL *file in files) [parts addObject:quote(file.path)];
    if (parts.count) return [parts componentsJoinedByString:@""];
    NSString *text = [board stringForType:NSPasteboardTypeString];
    if (text.length) return text;
    NSData *png = [board dataForType:NSPasteboardTypePNG];
    if (!png.length) {
        NSData *tiff = [board dataForType:NSPasteboardTypeTIFF];
        if (!tiff.length) return nil;
        NSBitmapImageRep *bitmap = [NSBitmapImageRep imageRepWithData:tiff];
        png = [bitmap representationUsingType:NSBitmapImageFileTypePNG properties:@{}];
    }
    return savePNG(png);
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
        last = strdup(term_paste_text(NSPasteboard.generalPasteboard).UTF8String ?: "");
        return last;
    }
}
