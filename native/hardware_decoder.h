#ifndef BULGAWATCH_HARDWARE_DECODER_H
#define BULGAWATCH_HARDWARE_DECODER_H
#include <stdint.h>

typedef struct BWDecodedFrame {
    void *surface;
    uint8_t *data[2];
    int32_t linesize[2], width, height, deep, locked;
    int64_t number;
} BWDecodedFrame;

BWDecodedFrame *bw_frame_alloc(void);
void bw_frame_clear(BWDecodedFrame *frame);
void bw_frame_free(BWDecodedFrame **frame);
void *bw_hardware_keep(void *surface);
void bw_hardware_drop(void *surface);

typedef struct BWHardwareDecoder BWHardwareDecoder;

typedef struct BWReference { int32_t place, order, number, lasting; } BWReference;
typedef struct BWAvcSets {
    int32_t sequence, profile, level, columns, rows, references, frame_bits, order_kind, order_bits, order_zero, order_outside, order_bottom;
    int32_t cycles, cycle[255], direct8;
    int32_t parameters, cabac, order_present, active[2], weighted, bipred, qp, chroma[2], deblock, constrained, redundant, transform8;
    uint8_t scaling[224];
} BWAvcSets;
typedef struct BWHevcSets {
    int32_t video, sequence, profile, level, layers, width, height, depth, references, order_bits, min_block, block, min_transform, max_transform;
    int32_t inter_depth, intra_depth, amp, sao, temporal, smoothing;
    int32_t set_count, set_size[64], set_before[64], set_used[64], set_delta[1024], long_term, long_count, long_order[32], long_used;
    int32_t parameters, dependent, extra_bits, hiding, cabac_init, active[2], qp, constrained, transform_skip, qp_depth, chroma[2], slice_chroma;
    int32_t weighted, weighted_bi, bypass, rows, across, override_filter, filter_off, beta, tc, list_change, merge_level, header_extension;
    int32_t columns, rows_of_tiles, uniform, across_tiles, widths[20], heights[22]; // Tiles in blocks. WIDTHS and HEIGHTS lack the last ones.
    int32_t pcm_min, pcm_max, pcm_luma, pcm_chroma, pcm_kept;
    int32_t scaled; uint8_t lists[1000]; // Six of 16, 64 and 64, two of 64, in scan order. Then the DC factors, six and two.
} BWHevcSets;
typedef struct BWVp9Header {
    int32_t width, height, depth, profile, key, intra, resilient, shown, motion, high_motion, save, parallel, context, reset, refresh, bias, filter;
    int32_t quant, delta[3], tile_columns, tile_rows, space, full; // DELTA: luma DC, chroma DC, chroma AC. TILE_: base-2 logarithms.
    int32_t level, sharp, adjust, changes, ref_changes, ref_delta[4], mode_changes, mode_delta[2];
    int32_t segmented, map, temporal, data, absolute, enabled[8], value[32];
    uint8_t tree[7], predicted[3];
    int32_t names[3];
    int32_t second, tiles;
} BWVp9Header;
typedef struct BWPicture {
    int32_t area[4];
    int32_t place;
    int32_t again;
    int32_t hidden;
    int32_t order, number, access, idr, idr_id, intra;
    int32_t count; BWReference references[16];
    int32_t lists[3][8]; // Places before, after and long-term. -1 ends each. Only H.265 has them here.
    int32_t set_known, set_bits, set_prior;
    BWAvcSets avc; BWHevcSets hevc; BWVp9Header vp9;
} BWPicture;

BWHardwareDecoder *bw_hardware_decoder_open(int32_t codec, const uint8_t *config, int64_t size, int32_t width, int32_t height,
                                            int32_t deep, int32_t full, int32_t references);
void bw_hardware_decoder_close(BWHardwareDecoder *decoder);
int32_t bw_hardware_decoder_needs_headers(void);
int32_t bw_hardware_decoder_lead(void);
int32_t bw_hardware_decoder_decode(BWHardwareDecoder *decoder, const uint8_t *sample, int64_t size, const BWPicture *about, BWDecodedFrame *picture);
int32_t bw_hardware_decoder_finish(BWHardwareDecoder *decoder, const BWDecodedFrame *picture);
int32_t bw_hardware_decoder_map(BWDecodedFrame *to, const BWDecodedFrame *picture);
#endif
