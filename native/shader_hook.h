#ifndef BULGAWATCH_SHADER_HOOK_H
#define BULGAWATCH_SHADER_HOOK_H
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include "hook.h"
#import <dispatch/dispatch.h>

typedef NS_ENUM(NSUInteger, BWShaderStage) { BWPreScale, BWPostScale, BWDisplay };
typedef NS_ENUM(NSUInteger, BWShaderAux) { BWNoAux, BWSourceAux, BWStageAux };
typedef struct { YugoTexture image, aux; hook_Main_HookParameters p; } BWAuxArguments;
typedef struct { YugoView image, output; hook_Main_HookParameters p; } BWComputeArguments;
_Static_assert(sizeof(BWAuxArguments) == 64 && sizeof(BWComputeArguments) == 64, "shader v2 ABI");

@interface BWShaderHook : NSObject
@property(nonatomic) BWShaderStage stage;
@property(nonatomic) BWShaderAux aux;
@property(nonatomic, strong) id<MTLComputePipelineState> compute;
@property(nonatomic, strong) id<MTLRenderPipelineState> pipeline;
@property(nonatomic, copy) NSArray<NSDictionary *> *sites;
@property(nonatomic, copy) NSString *name;
@property(nonatomic, copy) NSString *path;
@property(nonatomic) hook_Main_HookParameters parameters;
@end
@implementation BWShaderHook
@end

static BWShaderHook *bw_load_shader(id<MTLDevice> device, const char *path,
                                    float p0, float p1, float p2, float p3, NSString **message) {
    NSString *file = path ? [NSString stringWithUTF8String:path] : nil;
    if (!file.length) { *message = @"Invalid shader package path"; return nil; }
    file = [NSURL fileURLWithPath:file].path;
    NSError *error = nil;
    NSDictionary *attributes = [[NSFileManager defaultManager] attributesOfItemAtPath:file error:&error];
    if (!attributes || [attributes fileSize] > 16 * 1024 * 1024) {
        *message = error.localizedDescription ?: @"Shader package exceeds 16 MiB"; return nil;
    }
    NSData *data = [NSData dataWithContentsOfFile:file options:NSDataReadingMappedIfSafe error:&error];
    id package = data ? [NSJSONSerialization JSONObjectWithData:data options:0 error:&error] : nil;
    if (![package isKindOfClass:NSDictionary.class]) {
        *message = @"Invalid shader package"; return nil;
    }
    BOOL v1 = [package[@"version"] isEqual:@1] && [package[@"abi"] isEqual:@"bulga-linear-rgba16f-v1"];
    BOOL v2 = [package[@"version"] isEqual:@2] && [package[@"abi"] isEqual:@"bulga-linear-rgba16f-v2"];
    NSUInteger stage = v1 ? BWDisplay : [@[@"pre-scale", @"post-scale", @"display"] indexOfObject:package[@"stage"] ?: @""];
    NSUInteger aux = v1 ? BWNoAux : [@[@"none", @"source", @"stage"] indexOfObject:package[@"aux"] ?: @""];
    BOOL compute = package[@"kernel"] != nil;
    NSString *fragment = aux ? @"yugo_fragment_Main_hook_aux_fragment" : @"yugo_fragment_Main_hook_fragment";
    BOOL symbols = compute ?
        (v2 && !aux && [package[@"kernel"] isEqual:@"yugo_kernel_Main_hook_kernel"] &&
            !package[@"vertex"] && !package[@"fragment"]) :
        ([package[@"vertex"] isEqual:@"yugo_vertex_Main_hook_corner"] &&
            [package[@"fragment"] isEqual:fragment]);
    if (![package[@"format"] isEqual:@"bulgawatch-yugo-shader"] || (!v1 && !v2) ||
        stage == NSNotFound || aux == NSNotFound || !symbols ||
        ![package[@"source"] isKindOfClass:NSString.class] ||
        ![package[@"name"] isKindOfClass:NSString.class] ||
        ![package[@"traps"] isKindOfClass:NSArray.class]) {
        *message = @"Invalid or incompatible Bulga shader package; compile it with scripts/compile_shader.py"; return nil;
    }
    for (id site in package[@"traps"]) {
        if (![site isKindOfClass:NSDictionary.class] || ![site[@"file"] isKindOfClass:NSString.class] ||
            ![site[@"message"] isKindOfClass:NSString.class] || ![site[@"line"] isKindOfClass:NSNumber.class]) {
            *message = @"Invalid shader trap metadata"; return nil;
        }
    }
    MTLCompileOptions *options = [MTLCompileOptions new];
    options.languageVersion = MTLLanguageVersion3_1;
    if (@available(macOS 15.0, *)) options.mathMode = MTLMathModeSafe;
    else {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
        options.fastMathEnabled = NO;
#pragma clang diagnostic pop
    }
    id<MTLLibrary> library = [device newLibraryWithSource:package[@"source"] options:options error:&error];
    if (!library) { *message = error.localizedDescription; return nil; }
    MTLFunctionConstantValues *constants = [MTLFunctionConstantValues new];
    bool traps = true;
    [constants setConstantValue:&traps type:MTLDataTypeBool atIndex:YUGO_TRAPS_CONSTANT];
    BWShaderHook *result = [BWShaderHook new];
    if (compute) {
        id<MTLFunction> function = [library newFunctionWithName:package[@"kernel"] constantValues:constants error:&error];
        if (function) result.compute = [device newComputePipelineStateWithFunction:function error:&error];
        if (!result.compute) { *message = error.localizedDescription ?: @"Invalid compute pipeline"; return nil; }
    } else {
        MTLRenderPipelineDescriptor *description = [MTLRenderPipelineDescriptor new];
        description.vertexFunction = [library newFunctionWithName:package[@"vertex"] constantValues:constants error:&error];
        description.fragmentFunction = [library newFunctionWithName:package[@"fragment"] constantValues:constants error:&error];
        if (!description.vertexFunction || !description.fragmentFunction) { *message = error.localizedDescription; return nil; }
        description.colorAttachments[0].pixelFormat = MTLPixelFormatRGBA16Float;
        result.pipeline = [device newRenderPipelineStateWithDescriptor:description error:&error];
        if (!result.pipeline) { *message = error.localizedDescription; return nil; }
    }
    result.path = file; result.stage = stage; result.aux = aux;
    result.sites = package[@"traps"]; result.name = package[@"name"];
    result.parameters = (hook_Main_HookParameters){.p0=p0, .p1=p1, .p2=p2, .p3=p3};
    return result;
}
// A worker owns only the device and immutable hook snapshot, never the window.
// Completion is polled on the controlling thread; closing the window never waits.
@interface BWShaderReload : NSObject {
@public
    NSLock *lock;
    BOOL finished;
    NSArray<BWShaderHook *> *replacement;
    NSString *error;
}
@end
@implementation BWShaderReload
- (instancetype)init {
    if ((self = [super init])) lock = [NSLock new];
    return self;
}
@end
static BWShaderReload *bw_reload_shaders(id<MTLDevice> device, NSArray<BWShaderHook *> *snapshot) {
    BWShaderReload *job = [BWShaderReload new];
    dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
        @autoreleasepool {
            NSMutableArray<BWShaderHook *> *loaded = [NSMutableArray array];
            NSString *message = nil;
            for (BWShaderHook *old in snapshot) {
                hook_Main_HookParameters p = old.parameters;
                BWShaderHook *hook = bw_load_shader(device, old.path.UTF8String, p.p0, p.p1, p.p2, p.p3, &message);
                if (!hook) { message = [NSString stringWithFormat:@"Shader reload failed (%@): %@", old.path, message]; break; }
                [loaded addObject:hook];
            }
            [job->lock lock];
            job->replacement = message ? nil : [loaded copy]; job->error = [message copy]; job->finished = YES;
            [job->lock unlock];
        }
    });
    return job;
}
#endif
