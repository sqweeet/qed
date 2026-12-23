// The QED device owns native objects. Each FFI call drains its own temporary
// objects because a standalone QED application has no Cocoa run loop.
#import "gpu.h"
#include <stdatomic.h>

void qgpu_fail(QGPU *gpu, const char *message) {
    if (gpu && !gpu->error[0])
        snprintf(gpu->error, sizeof(gpu->error), "%s", message ?: "Metal error");
}

const char *qgpu_error(QGPU *gpu) {
    return gpu ? gpu->error : "Metal device unavailable or closed";
}

int64_t qgpu_serial(void) {
    static atomic_int_fast64_t next = 1;
    return atomic_fetch_add(&next, 1);
}

QGPU *qgpu_open(void) {
    @autoreleasepool {
        QGPU *gpu = calloc(1, sizeof(*gpu));
        if (!gpu) return NULL;
        gpu->device = MTLCreateSystemDefaultDevice();
        gpu->queue = [gpu->device newCommandQueue];
        if (!gpu->device) qgpu_fail(gpu, "no Metal device available");
        else if (!gpu->queue) qgpu_fail(gpu, "could not create Metal command queue");
        return gpu;
    }
}

// Keep a bounded number of submissions alive. A host read or wait drains
// all of them, including failures that arrived after an earlier submit.
static void finish_first(QGPU *gpu) {
    id<MTLCommandBuffer> cmd = gpu->pending[0];
    [cmd waitUntilCompleted];
    if (cmd.status == MTLCommandBufferStatusError)
        qgpu_fail(gpu, cmd.error.localizedDescription.UTF8String);
    [cmd release];
    gpu->count--;
    memmove(gpu->pending, gpu->pending + 1, gpu->count * sizeof(cmd));
}

int64_t qgpu_submit(QGPU *gpu, id<MTLCommandBuffer> command) {
    if (gpu->count == QGPU_IN_FLIGHT) finish_first(gpu);
    if (gpu->error[0]) return 0;
    gpu->pending[gpu->count++] = [command retain];
    [command commit];
    return 1;
}

int64_t qgpu_wait(QGPU *gpu) {
    @autoreleasepool {
        while (gpu->count) finish_first(gpu);
        return !gpu->error[0];
    }
}

void qgpu_close(QGPU *gpu) {
    @autoreleasepool {
        [gpu->queue release];
        [gpu->device release];
        free(gpu);
    }
}

static void upload(float *dst, const double *src, int64_t count) {
    for (int64_t i = 0; i < count; i++) dst[i] = (float)src[i];
}

id<MTLBuffer> qgpu_buffer(QGPU *gpu, const double *data, int64_t count) {
    @autoreleasepool {
        if (count <= 0 || (uint64_t)count > gpu->device.maxBufferLength / sizeof(float)) {
            qgpu_fail(gpu, "buffer exceeds Metal device limit");
            return nil;
        }
        id<MTLBuffer> buffer = [gpu->device newBufferWithLength:count * sizeof(float)
                                                       options:MTLResourceStorageModeShared];
        if (!buffer) qgpu_fail(gpu, "could not allocate Metal buffer");
        else if (data) upload(buffer.contents, data, count);
        else memset(buffer.contents, 0, buffer.length);
        return buffer;
    }
}

int64_t qgpu_transfer(QGPU *gpu, id<MTLBuffer> buffer, double *data, int64_t count, int64_t write) {
    @autoreleasepool {
        if (!data || (uint64_t)count != buffer.length / sizeof(float)) {
            qgpu_fail(gpu, "transfer length must match the buffer");
            return 0;
        }
        // A queued copy keeps a new frame's uniforms from overwriting values
        // still being read by the previous frame. The encoder retains staging.
        if (write && gpu->count) {
            id<MTLBuffer> staging = qgpu_buffer(gpu, data, count);
            if (!staging) return 0;
            id<MTLCommandBuffer> cmd = [gpu->queue commandBuffer];
            id<MTLBlitCommandEncoder> enc = [cmd blitCommandEncoder];
            if (!enc) {
                [staging release];
                qgpu_fail(gpu, "could not create buffer copy encoder");
                return 0;
            }
            [enc copyFromBuffer:staging sourceOffset:0 toBuffer:buffer destinationOffset:0 size:buffer.length];
            [enc endEncoding];
            [staging release];
            return qgpu_submit(gpu, cmd);
        }
        if (!qgpu_wait(gpu)) return 0;
        float *values = buffer.contents;
        if (write) upload(values, data, count);
        else for (int64_t i = 0; i < count; i++) data[i] = values[i];
        return 1;
    }
}
