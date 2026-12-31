#ifndef BULGAWATCH_MEDIA_HEADERS_H
#define BULGAWATCH_MEDIA_HEADERS_H
#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#include <libavutil/frame.h>
#include <libavutil/mastering_display_metadata.h>
#include <libavutil/pixdesc.h>
#include <libavutil/error.h>
#include <libavfilter/avfilter.h>
#include <libavfilter/buffersrc.h>
#include <libavfilter/buffersink.h>
#include <libavutil/opt.h>
#include "hardware.h"
#include "hardware_decoder.h"
// AVDictionary is opaque, but raw.as_const requires a sized pointee.
static inline AVDictionaryEntry *bw_dict_get(AVDictionary *dictionary, const char *key) {
    return av_dict_get(dictionary, key, NULL, 0);
}
enum { BW_AVERROR_AGAIN = AVERROR(EAGAIN) };
#endif
