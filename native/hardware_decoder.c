#include "hardware_decoder.h"
#include <errno.h>
#include <VideoToolbox/VideoToolbox.h>
#include <stdlib.h>

struct BWHardwareDecoder { VTDecompressionSessionRef session; CMVideoFormatDescriptionRef format; };

static void set_number(CFMutableDictionaryRef to, CFStringRef key, int32_t value) {
    CFNumberRef number = CFNumberCreate(NULL, kCFNumberSInt32Type, &value);
    if (number) { CFDictionarySetValue(to, key, number); CFRelease(number); }
}
static CFMutableDictionaryRef dictionary(void) {
    return CFDictionaryCreateMutable(NULL, 0, &kCFTypeDictionaryKeyCallBacks, &kCFTypeDictionaryValueCallBacks);
}

static void output(void *decoder, void *source, OSStatus status, VTDecodeInfoFlags flags, CVImageBufferRef image, CMTime pts, CMTime duration) {
    (void)decoder; (void)flags; (void)pts; (void)duration;
    if (status == noErr && image) *(CVPixelBufferRef *)source = (CVPixelBufferRef)CFRetain(image);
}
void bw_hardware_decoder_close(BWHardwareDecoder *d) {
    if (!d) return;
    if (d->session) { VTDecompressionSessionInvalidate(d->session); CFRelease(d->session); }
    if (d->format) CFRelease(d->format);
    free(d);
}
BWHardwareDecoder *bw_hardware_decoder_open(int32_t codec, const uint8_t *config, int64_t size, int32_t width, int32_t height,
                                            int32_t deep, int32_t full, int32_t references) {
    (void)references;
    if (codec > 1) return NULL;
    const int hevc = codec == 1; BWHardwareDecoder *d = calloc(1, sizeof *d);
    CFMutableDictionaryRef atoms = dictionary(), extensions = dictionary(), wanted = dictionary(), pixels = dictionary(), surface = dictionary();
    CFDataRef record = CFDataCreate(NULL, config, size);
    int ready = 0;
    if (d && atoms && extensions && wanted && pixels && surface && record) {
        CFDictionarySetValue(atoms, hevc ? CFSTR("hvcC") : CFSTR("avcC"), record);
        CFDictionarySetValue(extensions, kCMFormatDescriptionExtension_SampleDescriptionExtensionAtoms, atoms);
        CFDictionarySetValue(wanted, kVTVideoDecoderSpecification_RequireHardwareAcceleratedVideoDecoder, kCFBooleanTrue);
        set_number(pixels, kCVPixelBufferPixelFormatTypeKey, (int32_t)(
            deep ? (full ? kCVPixelFormatType_420YpCbCr10BiPlanarFullRange : kCVPixelFormatType_420YpCbCr10BiPlanarVideoRange) :
                   (full ? kCVPixelFormatType_420YpCbCr8BiPlanarFullRange : kCVPixelFormatType_420YpCbCr8BiPlanarVideoRange)));
        CFDictionarySetValue(pixels, kCVPixelBufferIOSurfacePropertiesKey, surface);
        CFDictionarySetValue(pixels, kCVPixelBufferMetalCompatibilityKey, kCFBooleanTrue);
        VTDecompressionOutputCallbackRecord callback = {output, NULL};
        ready = CMVideoFormatDescriptionCreate(NULL, hevc ? kCMVideoCodecType_HEVC : kCMVideoCodecType_H264, width, height, extensions, &d->format) == noErr &&
            VTDecompressionSessionCreate(NULL, d->format, wanted, pixels, &callback, &d->session) == noErr;
    }
    if (record) CFRelease(record);
    if (surface) CFRelease(surface);
    if (pixels) CFRelease(pixels);
    if (wanted) CFRelease(wanted);
    if (extensions) CFRelease(extensions);
    if (atoms) CFRelease(atoms);
    if (!ready) { bw_hardware_decoder_close(d); return NULL; }
    return d;
}

int32_t bw_hardware_decoder_needs_headers(void) { return 0; }
int32_t bw_hardware_decoder_lead(void) { return 0; }
int32_t bw_hardware_decoder_finish(BWHardwareDecoder *d, const BWDecodedFrame *picture) { (void)d; (void)picture; return 0; }
int32_t bw_hardware_decoder_decode(BWHardwareDecoder *d, const uint8_t *sample, int64_t size, const BWPicture *about, BWDecodedFrame *picture) {
    (void)about;
    bw_frame_clear(picture);
    CMBlockBufferRef block = NULL; CMSampleBufferRef packet = NULL; CVPixelBufferRef image = NULL; const size_t length = (size_t)size;
    // The block borrows the sample, which outlives the synchronous decoding.
    OSStatus status = CMBlockBufferCreateWithMemoryBlock(NULL, (void *)(uintptr_t)sample, length, kCFAllocatorNull, NULL, 0, length, 0, &block);
    if (status == noErr) status = CMSampleBufferCreateReady(NULL, block, d->format, 1, 0, NULL, 1, &length, &packet);
    if (status == noErr) status = VTDecompressionSessionDecodeFrame(d->session, packet, 0, &image, NULL);
    if (packet) CFRelease(packet);
    if (block) CFRelease(block);
    if (status != noErr || !image) { CVPixelBufferRelease(image); return -EIO; }
    picture->surface = image;
    picture->width = (int)CVPixelBufferGetWidth(image); picture->height = (int)CVPixelBufferGetHeight(image);
    return 0;
}
int32_t bw_hardware_decoder_map(BWDecodedFrame *to, const BWDecodedFrame *picture) {
    bw_frame_clear(to);
    CVPixelBufferRef image = picture->surface;
    if (!image) return -EINVAL;
    OSType kind = CVPixelBufferGetPixelFormatType(image);
    int deep = kind == kCVPixelFormatType_420YpCbCr10BiPlanarFullRange || kind == kCVPixelFormatType_420YpCbCr10BiPlanarVideoRange;
    if (CVPixelBufferLockBaseAddress(image, kCVPixelBufferLock_ReadOnly) != kCVReturnSuccess) return -EIO;
    to->surface = bw_hardware_keep(image);
    to->locked = 1;
    for (size_t i = 0; i < 2; ++i) {
        to->data[i] = CVPixelBufferGetBaseAddressOfPlane(image, i);
        to->linesize[i] = (int)CVPixelBufferGetBytesPerRowOfPlane(image, i);
    }
    to->deep = deep;
    to->width = picture->width; to->height = picture->height;
    return 0;
}
