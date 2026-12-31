#include <libavcodec/avcodec.h>
#include <libavfilter/avfilter.h>
#include <libavformat/avformat.h>
#include <libavutil/avutil.h>
#include <stdio.h>

int main(void) {
    printf("libavformat: %s\n", avformat_license());
    printf("libavcodec: %s\n", avcodec_license());
    printf("libavfilter: %s\n", avfilter_license());
    printf("libavutil: %s\n", avutil_license());
    return 0;
}
