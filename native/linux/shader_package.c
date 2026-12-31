#define _GNU_SOURCE
#include "gpu.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MOST_BYTES = 16 << 20, DEEPEST = 32 };
typedef struct { const char *at, *end; } Text;
static void blank(Text *t) { while (t->at < t->end && strchr(" \t\r\n", *t->at) && *t->at) ++t->at; }
static int next_is(Text *t, char c) { blank(t); if (t->at == t->end || *t->at != c) return 0; ++t->at; return 1; }
// Everything that is compared here is plain ASCII, so escapes are kept as they are.
static int string(Text *t, Text *value) {
    if (!next_is(t, '"')) return 0;
    for (value->at = t->at; t->at < t->end && *t->at != '"'; ++t->at) if (*t->at == '\\' && ++t->at == t->end) return 0;
    value->end = t->at;
    return t->at < t->end && *t->at++ == '"';
}
static int skip(Text *t, int depth) {
    Text ignored; blank(t);
    if (t->at == t->end || depth == DEEPEST) return 0;
    if (*t->at == '"') return string(t, &ignored);
    if (*t->at == '{' || *t->at == '[') {
        int object = *t->at++ == '{'; char close = object ? '}' : ']';
        if (next_is(t, close)) return 1;
        do { if ((object && (!string(t, &ignored) || !next_is(t, ':'))) || !skip(t, depth + 1)) return 0; } while (next_is(t, ','));
        return next_is(t, close);
    }
    const char *start = t->at;
    while (t->at < t->end && *t->at && !strchr(",]} \t\r\n", *t->at)) ++t->at;
    return t->at > start;
}
static int is(Text value, const char *text) { return (size_t)(value.end - value.at) == strlen(text) && !memcmp(value.at, text, strlen(text)); }
static int one_of(Text value, const char *const *names, int count) { for (int i = 0; i < count; ++i) if (is(value, names[i])) return i; return -1; }
static int digit(char c) {
    static const char digits[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    const char *found = c ? strchr(digits, c) : NULL; return found ? (int)(found - digits) : -1;
}
static int decode(Text code, BWShaderPackage *package) {
    size_t length = (size_t)(code.end - code.at), bytes = length / 4 * 3;
    if (length < 32 || length % 4) return 0;
    for (const char *p = code.end; p > code.end - 2 && p[-1] == '='; --p) --bytes;
    uint8_t *out = malloc(length / 4 * 3);
    if (!out) return 0;
    for (size_t i = 0; i < length; i += 4) {
        uint32_t bits = 0;
        for (size_t k = 0; k < 4; ++k) {
            int value = i + k >= length - 2 && code.at[i + k] == '=' ? 0 : digit(code.at[i + k]);
            if (value < 0) { free(out); return 0; }
            bits = bits << 6 | (uint32_t)value;
        }
        for (size_t k = 0; k < 3; ++k) out[i / 4 * 3 + k] = (uint8_t)(bits >> (16 - 8 * k));
    }
    package->code = (uint32_t *)out; package->bytes = bytes;
    return bytes % 4 == 0 && package->code[0] == 0x07230203;
}
static int read_package(Text t, BWShaderPackage *package) {
    enum { FORMAT, VERSION, ABI, STAGE, AUX, KERNEL, VERTEX, FRAGMENT, SPIRV, MEMBERS };
    static const char *const members[] = {"format", "version", "abi", "stage", "aux", "kernel", "vertex", "fragment", "spirv"};
    static const char *const stages[] = {"pre-scale", "post-scale", "display"}, *const auxiliary[] = {"none", "source", "stage"};
    Text have[MEMBERS] = {0}; int version = 0;
    if (!next_is(&t, '{')) return 0;
    do {
        Text name;
        if (!string(&t, &name) || !next_is(&t, ':')) return 0;
        int member = one_of(name, members, MEMBERS);
        if (member == VERSION) { blank(&t); Text number = {t.at, NULL}; if (!skip(&t, 0)) return 0; number.end = t.at; version = is(number, "1") ? 1 : is(number, "2") ? 2 : 0; }
        else if (member >= 0) { if (have[member].at || !string(&t, &have[member])) return 0; }
        else if (!skip(&t, 0)) return 0;
    } while (next_is(&t, ','));
    if (!next_is(&t, '}') || !is(have[FORMAT], "bulgawatch-yugo-shader") || !have[SPIRV].at) return 0;
    if (version == 1 && is(have[ABI], "bulga-linear-rgba16f-v1")) { package->stage = BW_DISPLAY; package->aux = BW_NO_AUX; }
    else if (version == 2 && is(have[ABI], "bulga-linear-rgba16f-v2")) {
        int stage = one_of(have[STAGE], stages, 3), aux = one_of(have[AUX], auxiliary, 3);
        if (stage < 0 || aux < 0) return 0;
        package->stage = (BWShaderStage)stage; package->aux = (BWShaderAux)aux;
    } else return 0;
    package->compute = have[KERNEL].at != NULL;
    if (package->compute ? version == 1 || package->aux || have[VERTEX].at || have[FRAGMENT].at || !is(have[KERNEL], "yugo_kernel_Main_hook_kernel") :
        !is(have[VERTEX], "yugo_vertex_Main_hook_corner") ||
        !is(have[FRAGMENT], package->aux ? "yugo_fragment_Main_hook_aux_fragment" : "yugo_fragment_Main_hook_fragment")) return 0;
    return decode(have[SPIRV], package);
}
int32_t bw_read_shader(const char *path, BWShaderPackage *package) {
    *package = (BWShaderPackage){0};
    FILE *file = fopen(path, "rbe"); char message[512];
    if (!file) { snprintf(message, sizeof message, "Could not open the shader package %s", path); return bw_linux_fail(message); }
    char *text = malloc(MOST_BYTES + 1); size_t size = text ? fread(text, 1, MOST_BYTES + 1, file) : 0;
    fclose(file);
    int good = text && size <= MOST_BYTES && read_package((Text){text, text + size}, package);
    free(text);
    if (good) return 0;
    free(package->code); package->code = NULL;
    snprintf(message, sizeof message, "%s is not a shader package for Linux; compile it there with scripts/compile_shader.py", path);
    return bw_linux_fail(message);
}
