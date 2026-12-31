static BOOL compute_storage(BWWindowState *s, NSUInteger bytes, BOOL output) {
    if (s->compute_input.length < bytes)
        s->compute_input = [s->device newBufferWithLength:bytes options:MTLResourceStorageModePrivate];
    if (output && s->compute_output.length < bytes)
        s->compute_output = [s->device newBufferWithLength:bytes options:MTLResourceStorageModePrivate];
    return s->compute_input && (!output || s->compute_output);
}

static BOOL stage_compute(BWWindowState *s, id<MTLCommandBuffer> commands, id<MTLTexture> input,
                          id<MTLBuffer> clear) {
    if (!compute_storage(s, input.width * input.height * 8, !clear)) return NO;
    id<MTLBlitCommandEncoder> copy = [commands blitCommandEncoder];
    if (!copy) return NO;
    if (clear) [copy fillBuffer:clear range:NSMakeRange(0, clear.length) value:0];
    [copy copyFromTexture:input sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0,0,0)
        sourceSize:MTLSizeMake(input.width,input.height,1) toBuffer:s->compute_input destinationOffset:0
        destinationBytesPerRow:input.width*8 destinationBytesPerImage:input.width*input.height*8];
    [copy endEncoding];
    return YES;
}

static BOOL run_compute(BWWindowState *s, id<MTLCommandBuffer> commands, id<MTLComputePipelineState> pipeline,
                        id<MTLTexture> input, id<MTLBuffer> output, id<MTLBuffer> trap,
                        const void *args, NSUInteger size) {
    id<MTLComputeCommandEncoder> encoder = [commands computeCommandEncoder];
    if (!encoder) return NO;
    YugoTrapSlot slot = {trap.gpuAddress};
    YugoDispatch dispatch = {{(uint32_t)input.width, (uint32_t)input.height, 1}, {8,8,1}};
    [encoder setComputePipelineState:pipeline];
    [encoder setBytes:args length:size atIndex:YUGO_ARGUMENTS_BUFFER];
    [encoder setBytes:&slot length:sizeof slot atIndex:YUGO_TRAP_BUFFER];
    [encoder setBytes:&dispatch length:sizeof dispatch atIndex:YUGO_DISPATCH_BUFFER];
    [encoder useResource:trap usage:MTLResourceUsageRead | MTLResourceUsageWrite];
    [encoder useResource:s->compute_input usage:MTLResourceUsageRead];
    [encoder useResource:output usage:MTLResourceUsageRead | MTLResourceUsageWrite];
    [encoder dispatchThreads:MTLSizeMake(input.width,input.height,1) threadsPerThreadgroup:MTLSizeMake(8,8,1)];
    [encoder endEncoding];
    ++s->render_stats.passes;
    ++s->render_stats.video_passes;
    return YES;
}
