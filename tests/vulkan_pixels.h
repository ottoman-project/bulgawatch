#include <assert.h>
void *bw_draw_open(void) { return NULL; }
void bw_draw_close(void *p) { (void)p; }
int32_t bw_draw_prepare(void *p, const video_Main_ColorParameters *c, const video_Main_ToneParameters *t, int32_t w, int32_t h, int32_t s, int32_t f, int32_t d, int32_t n) {
    (void)p; (void)c; (void)t; (void)w; (void)h; (void)s; (void)f; (void)d; (void)n; return BW_FAILED;
}
int32_t bw_draw_video(void *p, const uint8_t *from, uint8_t *to) { (void)p; (void)from; (void)to; return BW_FAILED; }
void bw_draw_masks(void *p, uint8_t *to, int32_t s, int32_t w, int32_t h, const BWOverlayImage *i, int32_t n, float o) { (void)p; (void)to; (void)s; (void)w; (void)h; (void)i; (void)n; (void)o; }
void bw_draw_shapes(void *p, uint8_t *to, int32_t s, int32_t w, int32_t h, const BWOsdPrimitive *i, int32_t n, float o) { (void)p; (void)to; (void)s; (void)w; (void)h; (void)i; (void)n; (void)o; }
#ifndef NO_READING
static void read_image(BWGpu *g, const Image *image, void *to, int bytes) {
    size_t size = (size_t)image->width * (size_t)image->height * (size_t)bytes;
    Block buffer = {0}; Frame *f = &g->frames[CAPTURE]; const Masks none = {0}; const Shapes no_shapes = {0};
    BWScene scene = {.subtitles = &none, .labels = &none, .text = &none, .controls = &no_shapes, .notice = &no_shapes};
    assert(reserve(g, &buffer, size, READ) == 0 && start(g, f, &scene) == 0);
    change(g, image, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, READERS, 0, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_READ_BIT);
    VkBufferImageCopy area = {.imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1}, .imageExtent = {(uint32_t)image->width, (uint32_t)image->height, 1}};
    vkCmdCopyImageToBuffer(f->commands, image->image, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, buffer.buffer, 1, &area);
    change(g, image, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL, VK_PIPELINE_STAGE_2_TRANSFER_BIT, 0, READERS, VK_ACCESS_2_SHADER_SAMPLED_READ_BIT);
    wait_memory(g, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT, VK_PIPELINE_STAGE_2_HOST_BIT, VK_ACCESS_2_HOST_READ_BIT);
    assert(submit(g, f, VK_NULL_HANDLE, VK_NULL_HANDLE) == 0 && wait_for(g, f->serial) == 0);
    memcpy(to, buffer.data, size); drop_block(g, &buffer);
}
static inline void read_pixels(BWWindow *w, uint8_t *to, int bytes) { BWGpu *g = bw_window_gpu(w); read_image(g, &g->offscreen, to, bytes); }
#endif
