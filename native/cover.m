#import <AppKit/AppKit.h>
#import <AVFoundation/AVFoundation.h>
#include "window.h"

static NSString *text_of(NSArray<AVMetadataItem *> *items, AVMetadataIdentifier identifier) {
    AVMetadataItem *item = [AVMetadataItem metadataItemsFromArray:items filteredByIdentifier:identifier].firstObject;
    NSString *text = [item.stringValue stringByTrimmingCharactersInSet:NSCharacterSet.whitespaceAndNewlineCharacterSet];
    return text.length ? text : nil;
}

static NSArray<AVMetadataItem *> *metadata(NSURL *file) {
    AVURLAsset *asset = [AVURLAsset URLAssetWithURL:file options:nil];
    dispatch_semaphore_t done = dispatch_semaphore_create(0);
    [asset loadValuesAsynchronouslyForKeys:@[@"commonMetadata"] completionHandler:^{ dispatch_semaphore_signal(done); }];
    if (dispatch_semaphore_wait(done, dispatch_time(DISPATCH_TIME_NOW, NSEC_PER_SEC))) { [asset cancelLoading]; return @[]; }
    if ([asset statusOfValueForKey:@"commonMetadata" error:NULL] != AVKeyValueStatusLoaded) return @[];
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
    return asset.commonMetadata;
#pragma clang diagnostic pop
}

static CGImageRef picture(const uint8_t *pixels, int32_t width, int32_t height, CGColorSpaceRef color) {
    CFDataRef data = CFDataCreate(NULL, pixels, (CFIndex)width * height * 4);
    CGDataProviderRef provider = data ? CGDataProviderCreateWithCFData(data) : NULL;
    CGImageRef image = provider ? CGImageCreate(width, height, 8, 32, (size_t)width * 4, color,
        (CGBitmapInfo)kCGImageAlphaNoneSkipLast | kCGBitmapByteOrder32Big, provider, NULL, true, kCGRenderingIntentDefault) : NULL;
    if (provider) CGDataProviderRelease(provider);
    if (data) CFRelease(data);
    return image;
}
static void line(NSString *text, CGFloat y, CGFloat size, NSFontWeight weight, CGFloat white) {
    NSMutableParagraphStyle *style = [NSMutableParagraphStyle new];
    style.alignment = NSTextAlignmentCenter; style.lineBreakMode = NSLineBreakByTruncatingTail;
    [text drawInRect:NSMakeRect(160, y, BW_COVER_WIDTH - 320, size * 1.4) withAttributes:@{
        NSFontAttributeName: [NSFont systemFontOfSize:size weight:weight], NSParagraphStyleAttributeName: style,
        NSForegroundColorAttributeName: [NSColor colorWithSRGBRed:white green:white blue:white alpha:1]}];
}
int32_t bw_cover(const char *path, uint8_t *planes, const uint8_t *cover, int32_t cover_width, int32_t cover_height) {
    @autoreleasepool {
        NSURL *file = [NSURL fileURLWithFileSystemRepresentation:path isDirectory:NO relativeToURL:nil];
        const int width = BW_COVER_WIDTH, height = BW_COVER_HEIGHT;
        CGColorSpaceRef color = CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
        CGContextRef context = CGBitmapContextCreate(NULL, width, height, 8, (size_t)width * 4, color,
            (CGBitmapInfo)kCGImageAlphaNoneSkipLast | kCGBitmapByteOrder32Big);
        CGImageRef image = context && cover ? picture(cover, cover_width, cover_height, color) : NULL;
        CGColorSpaceRelease(color);
        if (!context) return BW_FAILED;
        [NSGraphicsContext saveGraphicsState];
        NSGraphicsContext.currentContext = [NSGraphicsContext graphicsContextWithCGContext:context flipped:NO];
        [[NSColor colorWithSRGBRed:0.07 green:0.08 blue:0.10 alpha:1] setFill];
        NSRectFill(NSMakeRect(0, 0, width, height));
        NSArray<AVMetadataItem *> *items = metadata(file);
        NSRect frame = NSMakeRect(width / 2 - 320, 330, 640, 640);
        if (image) {
            NSSize size = NSMakeSize(cover_width, cover_height);
            double scale = fmin(frame.size.width / size.width, frame.size.height / size.height);
            NSRect fitted = NSMakeRect(NSMidX(frame) - size.width * scale / 2, NSMidY(frame) - size.height * scale / 2,
                                       size.width * scale, size.height * scale);
            CGContextSetInterpolationQuality(context, kCGInterpolationHigh);
            CGContextDrawImage(context, fitted, image);
            CGImageRelease(image);
        } else {
            [[NSColor colorWithSRGBRed:0.13 green:0.15 blue:0.18 alpha:1] setFill];
            [[NSBezierPath bezierPathWithRoundedRect:frame xRadius:36 yRadius:36] fill];
            line(@"\u266B", NSMidY(frame) - 190, 280, NSFontWeightRegular, 0.45);
        }
        NSString *artist = text_of(items, AVMetadataCommonIdentifierArtist), *album = text_of(items, AVMetadataCommonIdentifierAlbumName);
        line(text_of(items, AVMetadataCommonIdentifierTitle) ?: file.lastPathComponent.stringByDeletingPathExtension,
             225, 52, NSFontWeightSemibold, 0.95);
        if (artist || album)
            line(artist && album ? [NSString stringWithFormat:@"%@  \u2014  %@", artist, album] : artist ?: album,
                 160, 34, NSFontWeightRegular, 0.62);
        [NSGraphicsContext restoreGraphicsState];
        const uint8_t *pixels = CGBitmapContextGetData(context);
        size_t count = (size_t)width * height;
        for (size_t i = 0; i < count; ++i) {
            planes[i] = pixels[4 * i + 1]; planes[count + i] = pixels[4 * i + 2]; planes[2 * count + i] = pixels[4 * i];
        }
        CGContextRelease(context);
        return 0;
    }
}
