#include "video_plane.h"
#include <assert.h>
#include <stdio.h>

int main(void) {
    const uint8_t source[] = {1,2,3,4,5,6,255,255,7,8,9,10,11,12};
    uint8_t output[18];
    BWVideoFrame frame = {.planes = {source,source,source}, .strides = {8,4,4},
        .color = {.width=3,.height=2,.chroma_width=2,.chroma_height=1,.sample_bytes=2}};
    assert(bw_video_plane_size(&frame, 0) == 12);
    assert(bw_video_plane_size(&frame, 1) == 4);
    assert(bw_video_plane_size(&frame, 2) == 4);
    memset(output, 0xa5, sizeof output);
    assert(bw_video_copy_plane(output, sizeof output, &frame, 0) == 0);
    for (int i=0; i<12; ++i) assert(output[i] == i+1);
    for (int i=12; i<18; ++i) assert(output[i] == 0xa5);
    frame.planes[0] = source+8; frame.strides[0] = -8;
    assert(bw_video_copy_plane(output, 12, &frame, 0) == 0);
    for (int i=0; i<6; ++i) { assert(output[i] == i+7); assert(output[i+6] == i+1); }
    assert(bw_video_copy_plane(output, 4, &frame, 2) == 0);
    for (int i=0; i<4; ++i) assert(output[i] == i+1);
    memset(output, 0xa5, sizeof output);
    assert(bw_video_copy_plane(output, 11, &frame, 0) == -1);
    frame.strides[0] = 5;
    assert(bw_video_copy_plane(output, sizeof output, &frame, 0) == -1);
    for (int i=0; i<18; ++i) assert(output[i] == 0xa5);
    frame.planes[0] = source; frame.strides[0] = 8; frame.color.sample_bytes=1;
    assert(bw_video_plane_size(&frame, 0) == 6);
    assert(bw_video_copy_plane(output, 6, &frame, 0) == 0);
    assert(memcmp(output, (uint8_t[]){1,2,3,7,8,9}, 6) == 0);
    frame.color.sample_bytes=3; assert(bw_video_plane_size(&frame, 0) == 0);
    frame.color.sample_bytes=2; frame.color.width=16385; assert(bw_video_plane_size(&frame, 0) == 0);
    assert(bw_video_plane_size(&frame, -1) == 0 && bw_video_plane_size(&frame, 3) == 0);
    puts("byte-preserving video staging, negative strides, padding and bounds passed");
    return 0;
}
