#include "linux.h"
#include <ass/ass.h>
#include <errno.h>
#ifdef BW_NO_PROVIDER
#include <png.h>
#else
#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#endif
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#ifndef BW_NO_PROVIDER
static AVPacket *encode(const uint8_t *pixels, int width, int height) {
    const AVCodec *codec = avcodec_find_encoder(AV_CODEC_ID_PNG);
    AVCodecContext *context = codec ? avcodec_alloc_context3(codec) : NULL;
    AVFrame *frame = av_frame_alloc(); AVPacket *packet = av_packet_alloc(); int done = 0;
    if (context && frame && packet) {
        context->width = frame->width = width; context->height = frame->height = height;
        context->pix_fmt = AV_PIX_FMT_RGB24; frame->format = AV_PIX_FMT_RGB24;
        context->time_base = (AVRational){1, 1}; context->color_range = AVCOL_RANGE_JPEG;
        context->color_primaries = AVCOL_PRI_BT709; context->color_trc = AVCOL_TRC_IEC61966_2_1;
        if (!avcodec_open2(context, codec, NULL) && !av_frame_get_buffer(frame, 0)) {
            for (int y = 0; y < height; ++y) for (int x = 0; x < width; ++x) {
                const uint8_t *from = pixels + ((size_t)y * (size_t)width + (size_t)x) * 4;
                uint8_t *to = frame->data[0] + (ptrdiff_t)y * frame->linesize[0] + x * 3;
                to[0] = from[2]; to[1] = from[1]; to[2] = from[0];
            }
            done = !avcodec_send_frame(context, frame) && !avcodec_receive_packet(context, packet);
        }
    }
    av_frame_free(&frame); avcodec_free_context(&context);
    if (!done) av_packet_free(&packet);
    return packet;
}
#endif
static int make_folders(char *path) {
    for (char *at = path + 1; *at; ++at)
        if (*at == '/') { *at = 0; int bad = mkdir(path, 0777) && errno != EEXIST; *at = '/'; if (bad) return BW_FAILED; }
    return mkdir(path, 0777) && errno != EEXIST ? BW_FAILED : 0;
}
int bw_linux_write_png(const uint8_t *pixels, int width, int height, const char *folder, const char *name) {
    char path[4096]; int file = -1;
    snprintf(path, sizeof path, "%s", folder);
    if (make_folders(path)) return BW_FAILED;
    for (int i = 1; file < 0 && i < 10000; ++i) {
        int n = i == 1 ? snprintf(path, sizeof path, "%s/%s.png", folder, name) : snprintf(path, sizeof path, "%s/%s %d.png", folder, name, i);
        if (n < 0 || (size_t)n >= sizeof path) break;
        file = open(path, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0666);
        if (file < 0 && errno != EEXIST) break;
    }
    if (file < 0) return BW_FAILED;
#ifdef BW_NO_PROVIDER
    FILE *stream = fdopen(file, "wb");
    if (!stream) { close(file); unlink(path); return BW_FAILED; }
    png_image image = {.version = PNG_IMAGE_VERSION, .width = (png_uint_32)width,
                       .height = (png_uint_32)height, .format = PNG_FORMAT_BGRA};
    int result = png_image_write_to_stdio(&image, stream, 0, pixels, 0, NULL) ? 0 : BW_FAILED;
    png_image_free(&image);
    if (fclose(stream)) result = BW_FAILED;
#else
    AVPacket *packet = encode(pixels, width, height);
    int result = packet ? 0 : BW_FAILED;
    for (int at = 0; !result && at < packet->size;) {
        ssize_t n = write(file, packet->data + at, (size_t)(packet->size - at));
        if (n < 0 && errno != EINTR) result = BW_FAILED; else if (n > 0) at += (int)n;
    }
    if (close(file)) result = BW_FAILED;
    av_packet_free(&packet);
#endif
    if (result) unlink(path);
    return result;
}

enum { WIDTH = BW_COVER_WIDTH, HEIGHT = BW_COVER_HEIGHT, FRAME = 640, FRAME_TOP = 110 };
static void dot(uint8_t *planes, int x, int y, const uint8_t *rgb, int alpha) {
    if (x < 0 || y < 0 || x >= WIDTH || y >= HEIGHT) return;
    size_t at = (size_t)y * WIDTH + (size_t)x, count = (size_t)WIDTH * HEIGHT;
    static const int order[3] = {1, 2, 0};
    for (int i = 0; i < 3; ++i) { uint8_t *p = planes + (size_t)i * count + at; *p = (uint8_t)((*p * (255 - alpha) + rgb[order[i]] * alpha + 127) / 255); }
}
static void escape(char *to, size_t size, const char *from) {
    size_t n = 0;
    for (; *from && n + 4 < size; ++from) {
        // Braces and backslashes are commands in a subtitle script.
        if (*from == '{' || *from == '}') to[n++] = *from == '{' ? '(' : ')';
        else if (*from == '\\') to[n++] = '/';
        else to[n++] = (unsigned char)*from < 32 ? ' ' : *from;
    }
    to[n] = 0;
}
static void write_text(uint8_t *planes, const char *title, const char *details) {
    ASS_Library *library = ass_library_init(); ASS_Renderer *renderer = library ? ass_renderer_init(library) : NULL;
    static const char header[] = "[Script Info]\nPlayResX: 1920\nPlayResY: 1080\nWrapStyle: 1\n[V4+ Styles]\n"
        "Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, Alignment, MarginL, MarginR, MarginV, Encoding\n"
        "Style: Title,sans-serif,60,&H00F2F2F2,&H00F2F2F2,&H00000000,&H00000000,-1,0,0,0,100,100,0,0,1,0,0,8,160,160,790,1\n"
        "Style: Details,sans-serif,40,&H009E9E9E,&H009E9E9E,&H00000000,&H00000000,0,0,0,0,100,100,0,0,1,0,0,8,160,160,880,1\n"
        "[Events]\nFormat: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text\n";
    char script[4096], first[1000], second[1000];
    escape(first, sizeof first, title); escape(second, sizeof second, details);
    int n = snprintf(script, sizeof script, "%sDialogue: 0,0:00:00.00,0:00:10.00,Title,,0,0,0,,%s\nDialogue: 0,0:00:00.00,0:00:10.00,Details,,0,0,0,,%s\n", header, first, second);
    ASS_Track *track = renderer ? ass_read_memory(library, script, (size_t)n, "UTF-8") : NULL;
    if (track) {
        ass_set_fonts(renderer, NULL, "sans-serif", ASS_FONTPROVIDER_AUTODETECT, NULL, 1);
        ass_set_frame_size(renderer, WIDTH, HEIGHT);
        for (ASS_Image *i = ass_render_frame(renderer, track, 1000, NULL); i; i = i->next) {
            uint8_t rgb[3] = {(uint8_t)(i->color >> 24), (uint8_t)(i->color >> 16), (uint8_t)(i->color >> 8)}; int most = 255 - (int)(i->color & 255);
            for (int y = 0; y < i->h; ++y) for (int x = 0; x < i->w; ++x) {
                int alpha = i->bitmap[y * i->stride + x] * most / 255;
                if (alpha) dot(planes, i->dst_x + x, i->dst_y + y, rgb, alpha);
            }
        }
        ass_free_track(track);
    }
    if (renderer) ass_renderer_done(renderer);
    if (library) ass_library_done(library);
}
int32_t bw_cover(const char *path, uint8_t *planes, const uint8_t *cover, int32_t cover_width, int32_t cover_height) {
    static const uint8_t back[3] = {18, 20, 26}, panel[3] = {33, 38, 46};
    for (int y = 0; y < HEIGHT; ++y) for (int x = 0; x < WIDTH; ++x) dot(planes, x, y, back, 255);
    int left = (WIDTH - FRAME) / 2;
    if (cover && cover_width > 0 && cover_height > 0) {
        double scale = fmin((double)FRAME / cover_width, (double)FRAME / cover_height);
        int width = (int)fmax(1, cover_width * scale), height = (int)fmax(1, cover_height * scale);
        for (int y = 0; y < height; ++y) for (int x = 0; x < width; ++x) {
            int x0 = (int)((int64_t)x * cover_width / width), x1 = (int)((int64_t)(x + 1) * cover_width / width), y0 = (int)((int64_t)y * cover_height / height), y1 = (int)((int64_t)(y + 1) * cover_height / height);
            if (x1 <= x0) x1 = x0 + 1;
            if (y1 <= y0) y1 = y0 + 1;
            uint64_t sum[3] = {0}; uint64_t count = (uint64_t)(x1 - x0) * (uint64_t)(y1 - y0);
            for (int v = y0; v < y1; ++v) for (int u = x0; u < x1; ++u) for (int c = 0; c < 3; ++c) sum[c] += cover[((size_t)v * (size_t)cover_width + (size_t)u) * 4 + (size_t)c];
            uint8_t rgb[3] = {(uint8_t)(sum[0] / count), (uint8_t)(sum[1] / count), (uint8_t)(sum[2] / count)};
            dot(planes, left + (FRAME - width) / 2 + x, FRAME_TOP + (FRAME - height) / 2 + y, rgb, 255);
        }
    } else {
        for (int y = 0; y < FRAME; ++y) for (int x = 0; x < FRAME; ++x) dot(planes, left + x, FRAME_TOP + y, panel, 255);
    }
    char title[1000] = "", details[1000] = "";
#ifndef BW_NO_PROVIDER
    AVFormatContext *input = NULL;
    if (!avformat_open_input(&input, path, NULL, NULL)) {
        AVDictionary *tags = input->metadata;
        if (!av_dict_count(tags) && input->nb_streams) tags = input->streams[0]->metadata;
        AVDictionaryEntry *t = av_dict_get(tags, "title", NULL, 0), *a = av_dict_get(tags, "artist", NULL, 0), *b = av_dict_get(tags, "album", NULL, 0);
        if (t) snprintf(title, sizeof title, "%s", t->value);
        snprintf(details, sizeof details, "%.450s%s%.450s", a ? a->value : "", a && b ? "  \u2014  " : "", b ? b->value : "");
        avformat_close_input(&input);
    }
#endif
    if (!title[0]) {
        const char *name = strrchr(path, '/');
        snprintf(title, sizeof title, "%s", name ? name + 1 : path);
        char *end = strrchr(title, '.');
        if (end && end != title) *end = 0;
    }
    write_text(planes, title, details);
    return 0;
}
