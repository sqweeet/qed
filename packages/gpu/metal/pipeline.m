#import "gpu.h"

@implementation QGPUPipeline
- (void)dealloc {
    [state release];
    [super dealloc];
}
@end

id<MTLLibrary> qgpu_shader(QGPU *gpu, const char *source) {
    @autoreleasepool {
        NSString *text = source ? [NSString stringWithUTF8String:source] : nil;
        if (!text.length) {
            qgpu_fail(gpu, "expected non-empty UTF-8 Metal source");
            return nil;
        }
        NSError *error = nil;
        id<MTLLibrary> lib = [gpu->device newLibraryWithSource:text options:nil error:&error];
        if (!lib) qgpu_fail(gpu, error.localizedDescription.UTF8String);
        return lib;
    }
}

static id<MTLFunction> function(QGPU *gpu, id<MTLLibrary> lib, const char *name, MTLFunctionType type) {
    NSString *entry = name ? [NSString stringWithUTF8String:name] : nil;
    id<MTLFunction> f = entry.length ? [[lib newFunctionWithName:entry] autorelease] : nil;
    if (!f || f.functionType != type) {
        qgpu_fail(gpu, [NSString stringWithFormat:@"missing or wrong shader stage: %@", entry].UTF8String);
        return nil;
    }
    return f;
}

// Reflection checks required slots and the size of a single bound value.
// Dynamic array indexing in the shader remains the caller's responsibility.
static BOOL reflect(QGPU *gpu, QGPUPipeline *p, NSArray<id<MTLBinding>> *bindings) {
    for (id<MTLBinding> binding in bindings) {
        if (!binding.isUsed) continue;
        if (binding.type != MTLBindingTypeBuffer || binding.index >= QGPU_MAX_BINDINGS) {
            qgpu_fail(gpu, "only buffer bindings 0..30 are supported");
            return NO;
        }
        NSUInteger bytes = [(id<MTLBufferBinding>)binding bufferDataSize];
        NSUInteger *minimum = &p->minimum[binding.index];
        *minimum = MAX(*minimum, MAX(1UL, bytes));
    }
    return YES;
}

BOOL qgpu_validate(QGPU *gpu, QGPUPipeline *p, id<MTLBuffer> *buffers, int64_t count) {
    if (count < 0 || count > QGPU_MAX_BINDINGS) {
        qgpu_fail(gpu, "invalid binding count");
        return NO;
    }
    for (int i = 0; i < QGPU_MAX_BINDINGS; i++) {
        if (p->minimum[i] && (i >= count || buffers[i].length < p->minimum[i])) {
            qgpu_fail(gpu, [NSString stringWithFormat:@"missing or undersized buffer at slot %d", i].UTF8String);
            return NO;
        }
    }
    return YES;
}

QGPUPipeline *qgpu_compute(QGPU *gpu, id<MTLLibrary> lib, const char *entry) {
    @autoreleasepool {
        id<MTLFunction> fn = function(gpu, lib, entry, MTLFunctionTypeKernel);
        if (!fn) return nil;
        NSError *error = nil;
        MTLComputePipelineReflection *info = nil;
        QGPUPipeline *p = [QGPUPipeline new];
        p->state = [gpu->device newComputePipelineStateWithFunction:fn
                        options:MTLPipelineOptionBindingInfo reflection:&info error:&error];
        if (!p->state || !reflect(gpu, p, info.bindings)) {
            qgpu_fail(gpu, error.localizedDescription.UTF8String);
            [p release];
            return nil;
        }
        return p;
    }
}

QGPUPipeline *qgpu_render(QGPU *gpu, id<MTLLibrary> lib, const char *vertex, const char *fragment,
                          int64_t alpha) {
    @autoreleasepool {
        MTLRenderPipelineDescriptor *desc = [[MTLRenderPipelineDescriptor new] autorelease];
        desc.vertexFunction = function(gpu, lib, vertex, MTLFunctionTypeVertex);
        desc.fragmentFunction = function(gpu, lib, fragment, MTLFunctionTypeFragment);
        if (!desc.vertexFunction || !desc.fragmentFunction) return nil;
        MTLRenderPipelineColorAttachmentDescriptor *color = desc.colorAttachments[0];
        color.pixelFormat = MTLPixelFormatBGRA8Unorm;
        if (alpha) {
            color.blendingEnabled = YES;
            color.sourceRGBBlendFactor = MTLBlendFactorSourceAlpha;
            color.destinationRGBBlendFactor = MTLBlendFactorOneMinusSourceAlpha;
            color.sourceAlphaBlendFactor = MTLBlendFactorOne;
            color.destinationAlphaBlendFactor = MTLBlendFactorOneMinusSourceAlpha;
        }
        NSError *error = nil;
        MTLRenderPipelineReflection *info = nil;
        QGPUPipeline *p = [QGPUPipeline new];
        p->state = [gpu->device newRenderPipelineStateWithDescriptor:desc
                        options:MTLPipelineOptionBindingInfo reflection:&info error:&error];
        if (!p->state || !reflect(gpu, p, info.vertexBindings) || !reflect(gpu, p, info.fragmentBindings)) {
            qgpu_fail(gpu, error.localizedDescription.UTF8String);
            [p release];
            return nil;
        }
        return p;
    }
}

int64_t qgpu_dispatch(QGPU *gpu, QGPUPipeline *p, id<MTLBuffer> *buffers, int64_t count, int64_t threads) {
    @autoreleasepool {
        if (!qgpu_validate(gpu, p, buffers, count)) return 0;
        id<MTLComputePipelineState> state = p->state;
        id<MTLCommandBuffer> cmd = [gpu->queue commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
        if (!enc) {
            qgpu_fail(gpu, "could not create compute encoder");
            return 0;
        }
        [enc setComputePipelineState:state];
        for (int64_t i = 0; i < count; i++) [enc setBuffer:buffers[i] offset:0 atIndex:i];
        NSUInteger width = MIN((NSUInteger)threads, state.maxTotalThreadsPerThreadgroup);
        [enc dispatchThreads:MTLSizeMake(threads, 1, 1) threadsPerThreadgroup:MTLSizeMake(width, 1, 1)];
        [enc endEncoding];
        return qgpu_submit(gpu, cmd);
    }
}
