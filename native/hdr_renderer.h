static id<MTLTexture> hdr_texture(BWWindowState *s, MTLPixelFormat format, NSUInteger width, NSUInteger height) {
    MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:format
        width:width height:height mipmapped:NO];
    d.usage = MTLTextureUsageRenderTarget | MTLTextureUsageShaderRead;
    d.storageMode = MTLStorageModePrivate;
    return [s->device newTextureWithDescriptor:d];
}
static int32_t encode_hdr(BWWindowState *s, id<MTLCommandBuffer> commands) {
    if (!s->hdr_adaptive || !s->tone.hdr || !s->linear || !s->hdr_dirty) return 0;
    if (!s->hdr_levels) s->hdr_levels = [NSMutableArray array];
    id<MTLTexture> input = s->linear;
    NSUInteger level = 0;
    do {
        // Match the bounded 4x4 loops in hdr_measure/hdr_reduce. Seven levels
        // reach 1x1 even at the maximum 16384x16384 source extent.
        NSUInteger tile = 4;
        NSUInteger width = (input.width + tile - 1) / tile, height = (input.height + tile - 1) / tile;
        if (level >= 7) return fail(@"HDR reduction extent exceeds renderer limit");
        if (level == s->hdr_levels.count) {
            id<MTLTexture> t = hdr_texture(s, MTLPixelFormatRGBA32Float, width, height);
            if (!t) return fail(@"HDR statistics allocation failed");
            [s->hdr_levels addObject:t];
        }
        id<MTLTexture> output = s->hdr_levels[level];
        id<MTLRenderCommandEncoder> encoder = begin(s, commands, output,
            level ? s->hdr_reduce_pipeline : s->hdr_measure_pipeline, (level < 4 ? 49 : 50) + (int)level,
            level ? BW_PASS_HDR_REDUCE : BW_PASS_HDR_MEASURE, 0);
        if (!encoder) return fail(@"Could not encode HDR statistics");
        YugoTexture view = {input.gpuResourceID._impl, (uint32_t)input.width, (uint32_t)input.height};
        [encoder setFragmentBytes:&view length:sizeof view atIndex:YUGO_ARGUMENTS_BUFFER];
        [encoder useResource:input usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
        [encoder drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4]; [encoder endEncoding];
        ++s->render_stats.video_passes; input = output; ++level;
    } while (input.width > 1 || input.height > 1);
    for (int i = 0; i < 2; ++i) if (!s->hdr_history[i]) {
        s->hdr_history[i] = hdr_texture(s, MTLPixelFormatRGBA32Float, 1, 1);
        if (!s->hdr_history[i]) return fail(@"HDR history allocation failed");
    }
    double delta = s->source_pts - s->hdr_previous_pts;
    BOOL reset = !s->hdr_history_valid || !isfinite(delta) || delta <= 0 || delta > 1;
    double rate = s->frame_timing.speed;
    if (!isfinite(rate) || rate <= 0) rate = 1;
    int next = 1 - s->hdr_index;
    id<MTLTexture> previous = s->hdr_history[s->hdr_index], output = s->hdr_history[next];
    BOOL percentile = s->quality.percentile < 100;
    NSUInteger pixels = s->linear.width * s->linear.height;
    if (percentile) {
        if (!s->histogram) s->histogram = [s->device newBufferWithLength:4096 * sizeof(uint32_t)
            options:MTLResourceStorageModePrivate];
        NSUInteger width = (s->linear.width + 3) / 4, height = (s->linear.height + 1) / 2;
        if (!s->hdr_bins || s->hdr_bins.width != width || s->hdr_bins.height != height)
            s->hdr_bins = hdr_texture(s, MTLPixelFormatRGBA16Unorm, width, height);
        if (!s->hdr_bins) return fail(@"HDR histogram allocation failed");
        id<MTLRenderCommandEncoder> encoder = begin(s, commands, s->hdr_bins, s->bins_pipeline, 58, BW_PASS_HDR_MEASURE, 0);
        if (!encoder) return fail(@"Could not encode the HDR histogram");
        video_Main_hdr_bins_arguments args = {.image = {s->linear.gpuResourceID._impl, (uint32_t)s->linear.width, (uint32_t)s->linear.height}};
        [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        [encoder useResource:s->linear usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
        [encoder drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4]; [encoder endEncoding];
        ++s->render_stats.video_passes;
        if (!s->histogram || !stage_compute(s, commands, s->hdr_bins, s->histogram))
            return fail(@"Could not stage the HDR histogram");
        video_Main_hdr_histogram_arguments kernel = {
            .tiles = {s->compute_input.gpuAddress, width * height}, .bins = {s->histogram.gpuAddress, 4096}};
        if (!run_compute(s, commands, s->histogram_pipeline, s->hdr_bins, s->histogram, s->trap, &kernel, sizeof kernel))
            return fail(@"Could not compute the HDR histogram");
    }
    id<MTLRenderCommandEncoder> encoder = begin(s, commands, output,
        percentile ? s->percentile_pipeline : s->hdr_adapt_pipeline, 53, BW_PASS_HDR_ADAPT, 0);
    if (!encoder) return fail(@"Could not encode HDR adaptation");
    video_Main_hdr_adapt_arguments args = {
        .current = {input.gpuResourceID._impl, 1, 1}, .previous = {previous.gpuResourceID._impl, 1, 1},
        .p = {.elapsed = reset ? 0 : (float)(delta / rate), .reset = reset}};
    if (percentile) {
        video_Main_hdr_percentile_arguments selected = {
            .current=args.current, .previous=args.previous, .p=args.p,
            .bins = {s->histogram.gpuAddress, 4096 / 4}, .rank = (uint32_t)ceil(pixels * s->quality.percentile / 100.0)};
        [encoder useResource:s->histogram usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
        [encoder setFragmentBytes:&selected length:sizeof selected atIndex:YUGO_ARGUMENTS_BUFFER];
    } else {
        [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
    }
    [encoder useResource:input usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
    [encoder useResource:previous usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
    [encoder drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4]; [encoder endEncoding];
    ++s->render_stats.video_passes;
    BWGPUFrame *frame = s->current;
    if (!frame->hdr_readback) frame->hdr_readback = [s->device newBufferWithLength:256 options:MTLResourceStorageModeShared];
    if (!frame->hdr_readback) return fail(@"HDR diagnostic allocation failed");
    id<MTLBlitCommandEncoder> copy = [commands blitCommandEncoder];
    if (!copy) return fail(@"Could not encode HDR diagnostics");
    [copy copyFromTexture:output sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0,0,0)
        sourceSize:MTLSizeMake(1,1,1) toBuffer:frame->hdr_readback destinationOffset:0 destinationBytesPerRow:256 destinationBytesPerImage:256];
    [copy endEncoding]; frame->hdr_measured = YES; frame->hdr_generation = s->hdr_generation;
    s->hdr_index = next; s->hdr_previous_pts = s->source_pts; s->hdr_history_valid = YES; s->hdr_dirty = NO;
    return 0;
}
