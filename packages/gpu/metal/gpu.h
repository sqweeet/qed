#pragma once
#import <Metal/Metal.h>

enum { QGPU_MAX_BINDINGS = 31, QGPU_IN_FLIGHT = 3 };

typedef struct {
    id<MTLDevice> device;
    id<MTLCommandQueue> queue;
    id<MTLCommandBuffer> pending[QGPU_IN_FLIGHT];
    NSUInteger count;
    char error[4096];
} QGPU;

@interface QGPUPipeline : NSObject {
@public
    id state;
    NSUInteger minimum[QGPU_MAX_BINDINGS];
}
@end

void qgpu_fail(QGPU *gpu, const char *message);
int64_t qgpu_wait(QGPU *gpu);
int64_t qgpu_submit(QGPU *gpu, id<MTLCommandBuffer> command);
BOOL qgpu_validate(QGPU *gpu, QGPUPipeline *pipeline, id<MTLBuffer> *buffers, int64_t count);
