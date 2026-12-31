#include "../native/window.m"
#include <libplacebo/renderer.h>
#include <libplacebo/shaders/custom.h>
#include <libplacebo/vulkan.h>
#include <sys/resource.h>

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "Comparison failed at line %d: %s\n", __LINE__, #test); exit(1); \
} } while (0)

static BWVideoFrame input;

const BWVideoFrame *comparison_load(int w, int h, int hdr) {
    int bytes = hdr ? 2 : 1, scale = hdr ? 4 : 1;
    size_t y = (size_t) w * h * bytes, size = y + y / 2;
    uint8_t *data = malloc(size);
    CHECK(data && fread(data, 1, size, stdin) == size && fgetc(stdin) == EOF);
    input = (BWVideoFrame){
        .planes = {data, data + y, data + y + y / 4},
        .strides = {w * bytes, w / 2 * bytes, w / 2 * bytes},
        .display_aspect = (double)w / h,
        .color = {
            .width = w, .height = h, .chroma_width = w / 2, .chroma_height = h / 2,
            .subsample_x = 2, .subsample_y = 2, .chroma_origin_x = .5, .chroma_origin_y = .5,
            .sample_bytes = bytes, .sample_mask = hdr ? 1023 : 255,
            .luma_offset = 16 * scale, .luma_scale = 1.f / (219 * scale),
            .chroma_center = 128 * scale, .chroma_scale = 1.f / (224 * scale),
            .kr = hdr ? .2627f : .2126f, .kb = hdr ? .0593f : .0722f,
            .transfer = hdr ? 16 : 13, .primaries = hdr ? 9 : 1,
        },
        .hdr = {.max_cll = hdr ? 1000 : 0, .mastering_max = hdr ? 1000 : 0},
    };
    return &input;
}

int comparison_error(void) {
    fprintf(stderr, "Metal: %s\n", bw_window_error());
    return 1;
}

static void memory_sample(id<MTLDevice> device) {
    struct rusage usage;
    CHECK(getrusage(RUSAGE_SELF, &usage) == 0);
    printf("rss_bytes %ld\n", usage.ru_maxrss);
    printf("metal_bytes %lu\n", (unsigned long)device.currentAllocatedSize);
}

static void save_output(const void *pixels, size_t size) {
    FILE *file = fopen("output.rgba16f", "wb");
    CHECK(file && fwrite(pixels, 1, size, file) == size && fclose(file) == 0);
}

int comparison_metal(BWWindow *window, int warmup, int frames) {
    @autoreleasepool {
        BWWindowState *s = state(window);
        printf("device %s\n", s->device.name.UTF8String);
        for (int i = 0; i < warmup + 2 * frames; i++) {
            bw_window_frame_timing(window, i / 60., 1, 1., 0);
            bw_window_reset_render_stats(window);
            double start = CACurrentMediaTime();
            if (bw_window_present(window, &input) != 0) return comparison_error();
            double wall = CACurrentMediaTime() - start;
            BWRenderStats stats = bw_window_render_stats(window);
            CHECK(stats.gpu_samples == 1 && stats.gpu_seconds > 0);
            if (i >= warmup + frames) printf("gpu_ms %.6f\n", stats.gpu_seconds * 1e3);
            else if (i >= warmup) printf("wall_ms %.6f\n", wall * 1e3);
            if (i == warmup + frames - 1) memory_sample(s->device);
        }
        id<MTLTexture> image = s->offscreen;
        CHECK(image.pixelFormat == MTLPixelFormatRGBA16Float);
        NSUInteger size = image.width * image.height * 8;
        id<MTLBuffer> buffer = [s->device newBufferWithLength:size options:MTLResourceStorageModeShared];
        CHECK(buffer);
        id<MTLCommandBuffer> command = [s->queue commandBuffer];
        id<MTLBlitCommandEncoder> copy = [command blitCommandEncoder];
        [copy copyFromTexture:image sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0,0,0)
            sourceSize:MTLSizeMake(image.width,image.height,1) toBuffer:buffer destinationOffset:0
            destinationBytesPerRow:image.width * 8 destinationBytesPerImage:size];
        [copy endEncoding];
        [command commit];
        [command waitUntilCompleted];
        CHECK(command.status == MTLCommandBufferStatusCompleted);
        save_output(buffer.contents, size);
    }
    return 0;
}

typedef struct {
    VkQueue queue;
    VkCommandPool pool;
    VkQueryPool queries;
    VkCommandBuffer marker[2];
    uint64_t mask;
    double ms_per_tick;
} QueueTimer;

static QueueTimer make_timer(pl_vulkan vk, double period) {
    uint32_t family = vk->queue_graphics.index, n = 0;
    CHECK(family == vk->queue_transfer.index && family == vk->queue_compute.index);
    vkGetPhysicalDeviceQueueFamilyProperties(vk->phys_device, &n, NULL);
    VkQueueFamilyProperties *props = calloc(n, sizeof(*props));
    CHECK(props && family < n);
    vkGetPhysicalDeviceQueueFamilyProperties(vk->phys_device, &n, props);
    uint32_t bits = props[family].timestampValidBits;
    free(props);
    CHECK(bits > 0 && bits <= 64 && period > 0);
    QueueTimer t = {.mask = UINT64_MAX >> (64 - bits), .ms_per_tick = period * 1e-6};
    vkGetDeviceQueue(vk->device, family, 0, &t.queue);
    CHECK(vkCreateQueryPool(vk->device, &(VkQueryPoolCreateInfo){
        .sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO, .queryType = VK_QUERY_TYPE_TIMESTAMP,
        .queryCount = 2}, NULL, &t.queries) == VK_SUCCESS);
    CHECK(vkCreateCommandPool(vk->device, &(VkCommandPoolCreateInfo){
        .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, .queueFamilyIndex = family},
        NULL, &t.pool) == VK_SUCCESS);
    CHECK(vkAllocateCommandBuffers(vk->device, &(VkCommandBufferAllocateInfo){
        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, .commandPool = t.pool,
        .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandBufferCount = 2}, t.marker) == VK_SUCCESS);
    for (int i = 0; i < 2; i++) {
        VkCommandBuffer cmd = t.marker[i];
        CHECK(vkBeginCommandBuffer(cmd, &(VkCommandBufferBeginInfo){
            .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO}) == VK_SUCCESS);
        if (!i) vkCmdResetQueryPool(cmd, t.queries, 0, 2);
        vkCmdWriteTimestamp(cmd, i ? VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT : VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT,
                            t.queries, i);
        CHECK(vkEndCommandBuffer(cmd) == VK_SUCCESS);
    }
    return t;
}

static void mark(pl_vulkan vk, QueueTimer *t, int index) {
    vk->lock_queue(vk, vk->queue_graphics.index, 0);
    CHECK(vkQueueSubmit(t->queue, 1, &(VkSubmitInfo){
        .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1,
        .pCommandBuffers = &t->marker[index]}, VK_NULL_HANDLE) == VK_SUCCESS);
    if (index) CHECK(vkQueueWaitIdle(t->queue) == VK_SUCCESS);
    vk->unlock_queue(vk, vk->queue_graphics.index, 0);
}

static double queue_ms(pl_vulkan vk, QueueTimer *t) {
    uint64_t stamp[2];
    CHECK(vkGetQueryPoolResults(vk->device, t->queries, 0, 2, sizeof stamp, stamp, sizeof *stamp,
        VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT) == VK_SUCCESS);
    double ms = ((stamp[1] - stamp[0]) & t->mask) * t->ms_per_tick;
    CHECK(ms > 0 && ms < 60000);
    return ms;
}

// Request the linear stage explicitly. Without it libplacebo normally scales
// up in the input transfer function when sigmoid is disabled.
static struct pl_hook_res linear_stage(void *priv, const struct pl_hook_params *params) {
    CHECK(params->stage == PL_HOOK_LINEAR);
    *(bool *)priv = true;
    return (struct pl_hook_res){.output = PL_HOOK_SIG_NONE};
}

int comparison_placebo(int w, int h, int warmup, int frames, int deband, int cubic, int ewa, int sigmoid) {
    @autoreleasepool {
        pl_log log = pl_log_create(PL_API_VER, pl_log_params(.log_cb = pl_log_simple,
            .log_priv = stderr, .log_level = PL_LOG_WARN));
        pl_vulkan vk = pl_vulkan_create(log, &(struct pl_vulkan_params){
            .get_proc_addr = vkGetInstanceProcAddr, .queue_count = 1, .no_compute = ewa});
        CHECK(vk);
        VkPhysicalDeviceProperties device;
        vkGetPhysicalDeviceProperties(vk->phys_device, &device);
        printf("device %s\nversion %s\ndriver %u\n", device.deviceName, PL_VERSION, device.driverVersion);
        pl_gpu gpu = vk->gpu;
        pl_renderer rr = pl_renderer_create(log, gpu);
        CHECK(rr);
        bool hdr = input.color.transfer == 16;
        int depth = hdr ? 16 : 8;
        struct pl_frame src = {.num_planes = 3, .repr = pl_color_repr_hdtv,
            .color = hdr ? pl_color_space_hdr10 : pl_color_space_srgb};
        src.repr.bits = (struct pl_bit_encoding){.sample_depth = depth, .color_depth = hdr ? 10 : 8};
        src.color.hdr.min_luma = PL_COLOR_HDR_BLACK;
        src.color.hdr.max_luma = hdr ? 1000 : PL_COLOR_SDR_WHITE;
        if (hdr) {
            src.repr.sys = PL_COLOR_SYSTEM_BT_2020_NC;
            src.color.hdr.max_cll = 1000;
        }
        pl_fmt plane = pl_find_fmt(gpu, PL_FMT_UNORM, 1, depth, depth, PL_FMT_CAP_SAMPLEABLE | PL_FMT_CAP_LINEAR);
        CHECK(plane);
        for (int i = 0; i < 3; i++) {
            src.planes[i] = (struct pl_plane){.components = 1, .component_mapping = {i},
                .texture = pl_tex_create(gpu, pl_tex_params(.format = plane,
                    .w = i ? input.color.chroma_width : input.color.width,
                    .h = i ? input.color.chroma_height : input.color.height,
                    .sampleable = true, .host_writable = true))};
            CHECK(src.planes[i].texture);
        }
        pl_frame_set_chroma_location(&src, PL_CHROMA_CENTER);
        struct pl_frame dst = {.num_planes = 1, .repr = pl_color_repr_rgb, .color = pl_color_space_srgb};
        dst.color.transfer = PL_COLOR_TRC_LINEAR;
        dst.color.hdr.min_luma = PL_COLOR_HDR_BLACK;
        dst.color.hdr.max_luma = hdr ? 100 : PL_COLOR_SDR_WHITE;
        pl_fmt rgba = pl_find_fmt(gpu, PL_FMT_FLOAT, 4, 16, 16, PL_FMT_CAP_RENDERABLE);
        CHECK(rgba && rgba->texel_size == 8);
        dst.planes[0] = (struct pl_plane){.components = 4, .component_mapping = {0,1,2,3},
            .texture = pl_tex_create(gpu, pl_tex_params(.w = w, .h = h, .format = rgba,
                .renderable = true, .host_readable = true))};
        CHECK(dst.planes[0].texture);
        struct pl_deband_params db = {.iterations = 2, .threshold = 3, .radius = 16, .grain = 0};
        struct pl_sigmoid_params sig = {.center = .5, .slope = 7.5};
        struct pl_color_map_params map = pl_color_map_default_params;
        map.tone_mapping_function = &pl_tone_map_bt2390;
        map.tone_constants.knee_offset = .5;
        map.gamut_mapping = &pl_gamut_map_clip;
        struct pl_render_params params = pl_render_default_params;
        params.upscaler = ewa ? &pl_filter_ewa_lanczossharp : &pl_filter_lanczos;
        params.downscaler = &pl_filter_lanczos;
        params.plane_upscaler = cubic ? &pl_filter_catmull_rom : &pl_filter_bilinear;
        params.antiringing_strength = 0;
        params.deband_params = deband ? &db : NULL;
        params.sigmoid_params = sigmoid ? &sig : NULL;
        params.peak_detect_params = NULL;
        params.dither_params = NULL;
        params.color_map_params = &map;
        bool linear_seen = false;
        const struct pl_hook *hook = &(struct pl_hook){.stages = PL_HOOK_LINEAR, .input = PL_HOOK_SIG_NONE,
            .hook = linear_stage, .priv = &linear_seen, .signature = 1};
        if (w > input.color.width && !sigmoid) {
            params.hooks = &hook;
            params.num_hooks = 1;
        }
        QueueTimer timer = make_timer(vk, device.limits.timestampPeriod);
        for (int i = 0; i < warmup + 2 * frames; i++) {
            @autoreleasepool {
                bool timed = i >= warmup + frames;
                if (timed) mark(vk, &timer, 0);
                double start = CACurrentMediaTime();
                for (int j = 0; j < 3; j++)
                    CHECK(pl_tex_upload(gpu, pl_tex_transfer_params(.tex = src.planes[j].texture,
                        .ptr = (void *)input.planes[j])));
                CHECK(pl_render_image(rr, &src, &dst, &params));
                if (timed) {
                    pl_gpu_flush(gpu);
                    mark(vk, &timer, 1);
                }
                pl_gpu_finish(gpu);
                double wall = CACurrentMediaTime() - start;
                CHECK(!pl_gpu_is_failed(gpu) && !pl_renderer_get_errors(rr).errors);
                CHECK(!params.num_hooks || linear_seen);
                if (timed) printf("gpu_ms %.6f\n", queue_ms(vk, &timer));
                else if (i >= warmup) printf("wall_ms %.6f\n", wall * 1e3);
                if (i == warmup + frames - 1) memory_sample(MTLCreateSystemDefaultDevice());
            }
        }
        size_t size = (size_t)w * h * 8;
        void *data = malloc(size);
        CHECK(data && pl_tex_download(gpu, pl_tex_transfer_params(.tex = dst.planes[0].texture, .ptr = data)));
        save_output(data, size);
        free(data);
        vkDestroyCommandPool(vk->device, timer.pool, NULL);
        vkDestroyQueryPool(vk->device, timer.queries, NULL);
        pl_tex_destroy(gpu, &dst.planes[0].texture);
        for (int i = 0; i < 3; i++) pl_tex_destroy(gpu, &src.planes[i].texture);
        pl_renderer_destroy(&rr);
        pl_vulkan_destroy(&vk);
        pl_log_destroy(&log);
    }
    return 0;
}
