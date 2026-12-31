#define _GNU_SOURCE
#include "window.h"
#include "../video_plane.h"
#include "gpu.h"
#include "vulkan_instance.h"
#include "cursor-shape-v1.h"
#include "fractional-scale-v1.h"
#include "idle-inhibit-v1.h"
#include "viewporter.h"
#include <errno.h>
#include <libdecor.h>
#include <linux/input-event-codes.h>
#include <math.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <spawn.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include <wayland-client.h>
#include <wayland-cursor.h>
#include <xkbcommon/xkbcommon.h>

extern char **environ;
enum { QUEUE = 64, BUFFERS = 3, MAX_SIZE = 16384 };
typedef struct { struct wl_buffer *buffer; uint8_t *memory; size_t bytes; int width, height, busy; } Buffer;
typedef struct { struct wl_data_offer *offer; int files; } Offer;
typedef enum { ASK_NOTHING, ASK_FILES, ASK_TIME } Question;
struct BWWindow {
    struct wl_display *display; struct wl_registry *registry; struct wl_compositor *compositor; struct wl_shm *shm;
    struct wl_seat *seat; struct wl_keyboard *keyboard; struct wl_pointer *pointer;
    struct wl_data_device_manager *data_manager; struct wl_data_device *data_device; Offer offered, dragged;
    struct wp_viewporter *viewporter; struct wp_viewport *viewport;
    struct wp_fractional_scale_manager_v1 *scales; struct wp_fractional_scale_v1 *fractional;
    struct zwp_idle_inhibit_manager_v1 *inhibitors; struct zwp_idle_inhibitor_v1 *inhibitor;
    struct wp_cursor_shape_manager_v1 *shapes; struct wp_cursor_shape_device_v1 *shape;
    struct wl_cursor_theme *theme; struct wl_surface *cursor;
    struct wl_surface *surface; struct wl_callback *frame; double frame_requested;
    struct libdecor *decor; struct libdecor_frame *decorated;
    int configured, closed, fullscreen, width, height, usual_width, usual_height; double scale;
    struct xkb_context *xkb; struct xkb_keymap *keymap; struct xkb_state *keys;
    int32_t repeat_rate, repeat_delay; uint32_t repeat_key; double repeat_at;
    uint32_t enter_serial; int inside, pointer_down, pointer_hidden; double x, y;
    BWEvent queue[QUEUE]; int first, count, metrics_due, cancel_due;
    char **opened; int32_t opened_count;
    pid_t child; int child_output; Question question; char *answer; size_t answer_size;
    BWGpu *gpu; BWExtent offscreen;
    int settled, opening; _Atomic int opened_faster; pthread_t opener; char faster[256]; BWGpu *replacement; char problem[512]; float *lut;
    struct { double seconds, pts, speed, step, next_step; uint64_t samples; int64_t generation; int started, seen; } pace;
    Buffer buffers[BUFFERS];
    void *painter; int threads;
    uint8_t *pixels; size_t pixel_bytes; int has_video; video_Main_ColorParameters color; double aspect;
    video_Main_ToneParameters tone; int32_t filter, dither, peak_source;
    uint8_t *picture; size_t picture_bytes; int picture_width, picture_height, picture_dirty, conversion_dirty;
    Masks subtitles, labels, text; uint64_t versions; Shapes controls, notice; float opacity, text_opacity;
    BWPresentation timing, done[4]; int done_count;
    BWExtent capture; pthread_t writer; int writing; _Atomic int written;
    char name[1024], status[64]; int64_t subtitle_delay;
    BWRenderStats stats;
};
static _Thread_local char error_text[512];
int32_t bw_linux_fail(const char *message) { snprintf(error_text, sizeof error_text, "%s", message); return BW_FAILED; }
#define fail bw_linux_fail
const char *bw_window_error(void) { return error_text; }
static double seconds(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec / 1e9; }

static void push(BWWindow *s, int32_t kind, double x, double y) {
    if (s->count && (kind == BW_EVENT_POINTER_MOVE || kind == BW_EVENT_POINTER_DRAG)) {
        BWEvent *last = &s->queue[(s->first + s->count - 1) % QUEUE];
        if (last->kind == kind) { last->x = x; last->y = y; return; }
    }
    if (s->count < QUEUE) s->queue[(s->first + s->count++) % QUEUE] = (BWEvent){kind, x, y};
}

static int pixels_of(const BWWindow *s, int points) { return (int)fmax(1, floor(points * s->scale + 0.5)); }
static void set_title(BWWindow *s) {
    char title[1200];
    int n = snprintf(title, sizeof title, "%s%sBulga", s->name, s->name[0] ? " - " : "");
    if (s->status[0]) snprintf(title + n, sizeof title - (size_t)n, "  \u00b7  %s\u2026", s->status);
    else if (s->subtitle_delay) snprintf(title + n, sizeof title - (size_t)n, "  \u00b7  Subtitles %+.3f s", s->subtitle_delay / 1000.0);
    libdecor_frame_set_title(s->decorated, title);
}
static void configure(struct libdecor_frame *frame, struct libdecor_configuration *configuration, void *data) {
    BWWindow *s = data; int width, height; enum libdecor_window_state state = LIBDECOR_WINDOW_STATE_NONE;
    if (!libdecor_configuration_get_window_state(configuration, &state)) state = LIBDECOR_WINDOW_STATE_NONE;
    if (!libdecor_configuration_get_content_size(configuration, frame, &width, &height)) { width = s->usual_width; height = s->usual_height; }
    if (width < 1 || height < 1) { width = s->usual_width; height = s->usual_height; }
    s->fullscreen = (state & LIBDECOR_WINDOW_STATE_FULLSCREEN) != 0;
    if (libdecor_frame_is_floating(frame)) { s->usual_width = width; s->usual_height = height; }
    if (width != s->width || height != s->height) s->pointer_down = 0;
    s->width = width; s->height = height; s->configured = 1; s->metrics_due = 1;
    struct libdecor_state *next = libdecor_state_new(width, height);
    libdecor_frame_commit(frame, next, configuration);
    libdecor_state_free(next);
}
static void closed(struct libdecor_frame *frame, void *data) { (void)frame; ((BWWindow *)data)->closed = 1; }
static void commit(struct libdecor_frame *frame, void *data) { (void)frame; wl_surface_commit(((BWWindow *)data)->surface); }
static void dismiss(struct libdecor_frame *frame, const char *seat, void *data) { (void)frame; (void)seat; (void)data; }
static struct libdecor_frame_interface frame_events = {.configure = configure, .close = closed, .commit = commit, .dismiss_popup = dismiss};
static void decor_error(struct libdecor *context, enum libdecor_error error, const char *message) {
    (void)context; (void)error; fprintf(stderr, "Window decoration: %s\n", message);
}
static struct libdecor_interface decor_events = {.error = decor_error};
static void scale_changed(void *data, struct wp_fractional_scale_v1 *object, uint32_t scale) {
    BWWindow *s = data; (void)object; s->scale = scale / 120.0; s->metrics_due = 1;
}
static const struct wp_fractional_scale_v1_listener scale_events = {scale_changed};
static void surface_enter(void *data, struct wl_surface *surface, struct wl_output *output) { (void)data; (void)surface; (void)output; }
static void surface_scale(void *data, struct wl_surface *surface, int32_t scale) {
    BWWindow *s = data; (void)surface;
    if (!s->fractional && s->viewport && scale > 0) { s->scale = scale; s->metrics_due = 1; }
}
static void surface_transform(void *data, struct wl_surface *surface, uint32_t transform) { (void)data; (void)surface; (void)transform; }
static const struct wl_surface_listener surface_events = {surface_enter, surface_enter, surface_scale, surface_transform};

static double time_from(const char *text) {
    double total = 0; int parts = 0;
    for (;; ++parts) {
        char *end; double value = strtod(text, &end);
        if (parts > 2 || end == text || text[0] < '0' || text[0] > '9' || !isfinite(value) || value > 1e8 || (parts && value >= 60)) return -1;
        total = total * 60 + value; text = end;
        if (*text != ':') break;
        if (value != floor(value)) return -1;
        ++text;
    }
    while (*text == '\n' || *text == ' ') ++text;
    return *text ? -1 : total;
}

static void ask(BWWindow *s, Question question) {
    if (s->child) return;
    int ends[2];
    if (pipe2(ends, O_CLOEXEC)) return;
    char *files[] = {"zenity", "--file-selection", "--multiple", "--separator=\n", "--title=Open", NULL};
    char *time[] = {"zenity", "--entry", "--title=Go to Time", "--text=Seconds, minutes:seconds or hours:minutes:seconds", NULL};
    posix_spawn_file_actions_t actions;
    posix_spawn_file_actions_init(&actions);
    posix_spawn_file_actions_adddup2(&actions, ends[1], 1);
    char **command = question == ASK_FILES ? files : time; pid_t child;
    int failed = posix_spawnp(&child, command[0], &actions, NULL, command, environ);
    posix_spawn_file_actions_destroy(&actions);
    close(ends[1]);
    if (failed) { close(ends[0]); fprintf(stderr, "Install zenity to choose files and times in a window\n"); return; }
    fcntl(ends[0], F_SETFL, O_NONBLOCK);
    s->child = child; s->child_output = ends[0]; s->question = question;
}
static void open_paths(BWWindow *s, char **paths, int32_t count) {
    for (int32_t i = 0; i < s->opened_count; ++i) free(s->opened[i]);
    free(s->opened);
    s->opened = paths; s->opened_count = count;
    if (count) push(s, BW_EVENT_OPEN, count, 0);
}
static void open_lines(BWWindow *s, char *text, int links) {
    char **paths = NULL; int32_t count = 0; char *next;
    for (char *line = strtok_r(text, "\r\n", &next); line; line = strtok_r(NULL, "\r\n", &next)) {
        if (links) {
            if (strncmp(line, "file://", 7)) continue;
            line = strchr(line + 7, '/');
            if (!line) continue;
            char *to = line;
            for (char *from = line; *from; ++from) {
                unsigned value; int used = 0;
                if (*from == '%' && sscanf(from + 1, "%2x%n", &value, &used) == 1 && used == 2 && value) { *to++ = (char)value; from += 2; }
                else *to++ = *from;
            }
            *to = 0;
        }
        char **more = realloc(paths, (size_t)(count + 1) * sizeof *paths), *copy = strdup(line);
        if (!more || !copy) { free(copy); if (more) paths = more; break; }
        paths = more; paths[count++] = copy;
    }
    open_paths(s, paths, count);
}
static void read_answer(BWWindow *s) {
    if (!s->child) return;
    for (;;) {
        char block[4096]; ssize_t n = read(s->child_output, block, sizeof block);
        if (n < 0 && errno == EINTR) continue;
        if (n < 0 && errno == EAGAIN) return;
        if (n <= 0) break;
        char *more = s->answer_size + (size_t)n < 1 << 20 ? realloc(s->answer, s->answer_size + (size_t)n + 1) : NULL;
        if (!more) break;
        s->answer = more; memcpy(more + s->answer_size, block, (size_t)n); s->answer_size += (size_t)n; more[s->answer_size] = 0;
    }
    close(s->child_output);
    int status = 1;
    waitpid(s->child, &status, 0);
    if (!status && s->answer) {
        if (s->question == ASK_FILES) open_lines(s, s->answer, 0);
        else { double time = time_from(s->answer); if (time >= 0) push(s, BW_EVENT_MEDIA_SEEK, time, 0); }
    }
    free(s->answer); s->answer = NULL; s->answer_size = 0; s->child = 0;
}

static int press(BWWindow *s, uint32_t code, int repeated) {
    xkb_keysym_t key = xkb_keysym_to_lower(xkb_state_key_get_one_sym(s->keys, code + 8));
    int shift = xkb_state_mod_name_is_active(s->keys, XKB_MOD_NAME_SHIFT, XKB_STATE_MODS_EFFECTIVE) > 0;
    int control = xkb_state_mod_name_is_active(s->keys, XKB_MOD_NAME_CTRL, XKB_STATE_MODS_EFFECTIVE) > 0;
    int alt = xkb_state_mod_name_is_active(s->keys, XKB_MOD_NAME_ALT, XKB_STATE_MODS_EFFECTIVE) > 0;
    int kind = BW_EVENT_NONE; double x = 0;
    if (control) {
        if (!repeated && key == XKB_KEY_o) ask(s, ASK_FILES);
        if (key == XKB_KEY_q || key == XKB_KEY_w) push(s, BW_EVENT_QUIT, 0, 0);
        return 0;
    }
    switch (key) {
    case XKB_KEY_Left: case XKB_KEY_Right: {
        double sign = key == XKB_KEY_Left ? -1 : 1;
        if (alt || shift) { kind = BW_EVENT_SKIP; x = sign * (alt ? 60 : 30); }
        else kind = key == XKB_KEY_Left ? BW_EVENT_BACK : BW_EVENT_FORWARD;
        break;
    }
    case XKB_KEY_Up: kind = BW_EVENT_VOLUME_UP; break;
    case XKB_KEY_Down: kind = BW_EVENT_VOLUME_DOWN; break;
    case XKB_KEY_e: kind = shift ? BW_EVENT_FRAME_BACK : BW_EVENT_FRAME_NEXT; break;
    case XKB_KEY_equal: case XKB_KEY_plus: kind = BW_EVENT_SUB_LARGER; break;
    case XKB_KEY_minus: case XKB_KEY_underscore: kind = BW_EVENT_SUB_SMALLER; break;
    case XKB_KEY_u: kind = BW_EVENT_SUB_UP; break;
    case XKB_KEY_j: kind = BW_EVENT_SUB_DOWN; break;
    case XKB_KEY_z: kind = shift ? BW_EVENT_AUDIO_EARLIER : BW_EVENT_SUB_EARLIER; break;
    case XKB_KEY_x: kind = shift ? BW_EVENT_AUDIO_LATER : BW_EVENT_SUB_LATER; break;
    case XKB_KEY_comma: kind = BW_EVENT_LUT_DOWN; break;
    case XKB_KEY_period: kind = BW_EVENT_LUT_UP; break;
    case XKB_KEY_bracketleft: kind = BW_EVENT_SPEED_DOWN; break;
    case XKB_KEY_bracketright: kind = BW_EVENT_SPEED_UP; break;
    default: break;
    }
    if (kind) { push(s, kind, x, 0); return 1; }
    if (repeated) return 0;
    switch (key) {
    case XKB_KEY_q: kind = BW_EVENT_QUIT; break;
    case XKB_KEY_Escape: kind = s->fullscreen ? BW_EVENT_FULLSCREEN : BW_EVENT_QUIT; break;
    case XKB_KEY_space: case XKB_KEY_XF86AudioPlay: case XKB_KEY_XF86AudioPause: kind = BW_EVENT_PAUSE; break;
    case XKB_KEY_f: case XKB_KEY_F11: kind = BW_EVENT_FULLSCREEN; break;
    case XKB_KEY_b: kind = BW_EVENT_LOOP; break;
    case XKB_KEY_g: ask(s, ASK_TIME); break;
    case XKB_KEY_0: kind = BW_EVENT_SUB_STYLE_RESET; break;
    case XKB_KEY_c: kind = shift ? BW_EVENT_SCREENSHOT_PLAIN : BW_EVENT_SCREENSHOT; break;
    case XKB_KEY_r: kind = shift ? BW_EVENT_AUDIO_RESET : BW_EVENT_SUB_RESET; break;
    case XKB_KEY_BackSpace: kind = BW_EVENT_RESTART; break;
    case XKB_KEY_XF86AudioNext: kind = BW_EVENT_NEXT; break;
    case XKB_KEY_XF86AudioPrev: kind = BW_EVENT_PREVIOUS; break;
    case XKB_KEY_XF86AudioStop: kind = BW_EVENT_MEDIA_PAUSE; break;
    case XKB_KEY_n: kind = shift ? BW_EVENT_PREVIOUS : BW_EVENT_NEXT; break;
    case XKB_KEY_s: kind = BW_EVENT_SUBTITLE_TRACK; break;
    case XKB_KEY_a: kind = BW_EVENT_AUDIO_TRACK; break;
    case XKB_KEY_m: case XKB_KEY_XF86AudioMute: kind = BW_EVENT_MUTE; break;
    case XKB_KEY_v: kind = BW_EVENT_SUBTITLES; break;
    case XKB_KEY_backslash: kind = BW_EVENT_SPEED_RESET; break;
    case XKB_KEY_p: kind = BW_EVENT_PITCH; break;
    case XKB_KEY_o: kind = BW_EVENT_OSD; break;
    case XKB_KEY_l: kind = BW_EVENT_LUT_TOGGLE; break;
    case XKB_KEY_h: kind = shift ? BW_EVENT_SHADER_RELOAD : BW_EVENT_SHADER_TOGGLE; break;
    case XKB_KEY_d: if (s->gpu) kind = BW_EVENT_DEBAND; break;
    default: break;
    }
    if (kind) push(s, kind, 0, 0);
    return 0;
}
static void key_map(void *data, struct wl_keyboard *keyboard, uint32_t format, int32_t file, uint32_t size) {
    BWWindow *s = data; (void)keyboard;
    char *text = format == WL_KEYBOARD_KEYMAP_FORMAT_XKB_V1 ? mmap(NULL, size, PROT_READ, MAP_PRIVATE, file, 0) : MAP_FAILED;
    if (text != MAP_FAILED) {
        struct xkb_keymap *map = xkb_keymap_new_from_string(s->xkb, text, XKB_KEYMAP_FORMAT_TEXT_V1, XKB_KEYMAP_COMPILE_NO_FLAGS);
        struct xkb_state *state = map ? xkb_state_new(map) : NULL;
        munmap(text, size);
        if (state) { xkb_state_unref(s->keys); xkb_keymap_unref(s->keymap); s->keymap = map; s->keys = state; }
        else xkb_keymap_unref(map);
    }
    close(file);
}
static void key_enter(void *data, struct wl_keyboard *k, uint32_t serial, struct wl_surface *surface, struct wl_array *keys) {
    (void)data; (void)k; (void)serial; (void)surface; (void)keys;
}
static void key_leave(void *data, struct wl_keyboard *k, uint32_t serial, struct wl_surface *surface) {
    BWWindow *s = data; (void)k; (void)serial; (void)surface; s->repeat_at = 0; s->cancel_due = 1;
}
static void key_event(void *data, struct wl_keyboard *k, uint32_t serial, uint32_t time, uint32_t key, uint32_t state) {
    BWWindow *s = data; (void)k; (void)serial; (void)time;
    if (!s->keys) return;
    if (state != WL_KEYBOARD_KEY_STATE_PRESSED) { if (key == s->repeat_key) s->repeat_at = 0; return; }
    s->repeat_at = 0;
    if (press(s, key, 0) && s->repeat_rate > 0) { s->repeat_key = key; s->repeat_at = seconds() + s->repeat_delay / 1000.0; }
}
static void key_modifiers(void *data, struct wl_keyboard *k, uint32_t serial, uint32_t down, uint32_t latched, uint32_t locked, uint32_t group) {
    BWWindow *s = data; (void)k; (void)serial;
    if (s->keys) xkb_state_update_mask(s->keys, down, latched, locked, 0, 0, group);
}
static void key_repeat(void *data, struct wl_keyboard *k, int32_t rate, int32_t delay) {
    BWWindow *s = data; (void)k; s->repeat_rate = rate; s->repeat_delay = delay;
}
static const struct wl_keyboard_listener keyboard_events = {key_map, key_enter, key_leave, key_event, key_modifiers, key_repeat};

static void show_cursor(BWWindow *s) {
    s->pointer_hidden = 0;
    if (s->shape) { wp_cursor_shape_device_v1_set_shape(s->shape, s->enter_serial, WP_CURSOR_SHAPE_DEVICE_V1_SHAPE_DEFAULT); return; }
    if (!s->theme) s->theme = wl_cursor_theme_load(NULL, 24, s->shm);
    struct wl_cursor *arrow = s->theme ? wl_cursor_theme_get_cursor(s->theme, "left_ptr") : NULL;
    if (!arrow) return;
    if (!s->cursor) s->cursor = wl_compositor_create_surface(s->compositor);
    struct wl_cursor_image *image = arrow->images[0];
    wl_surface_attach(s->cursor, wl_cursor_image_get_buffer(image), 0, 0);
    wl_surface_damage(s->cursor, 0, 0, INT32_MAX, INT32_MAX);
    wl_surface_commit(s->cursor);
    wl_pointer_set_cursor(s->pointer, s->enter_serial, s->cursor, (int32_t)image->hotspot_x, (int32_t)image->hotspot_y);
}
static void pointer_moved(BWWindow *s, wl_fixed_t x, wl_fixed_t y) {
    s->x = wl_fixed_to_double(x); s->y = wl_fixed_to_double(y);
    if (s->pointer_hidden) show_cursor(s);
    push(s, s->pointer_down ? BW_EVENT_POINTER_DRAG : BW_EVENT_POINTER_MOVE, s->x, s->y);
}
static void pointer_enter(void *data, struct wl_pointer *p, uint32_t serial, struct wl_surface *surface, wl_fixed_t x, wl_fixed_t y) {
    BWWindow *s = data; (void)p;
    if (surface != s->surface) return;
    s->inside = 1; s->enter_serial = serial; show_cursor(s); pointer_moved(s, x, y);
}
static void pointer_leave(void *data, struct wl_pointer *p, uint32_t serial, struct wl_surface *surface) {
    BWWindow *s = data; (void)p; (void)serial;
    if (surface != s->surface) return;
    s->inside = 0; push(s, BW_EVENT_POINTER_LEAVE, s->x, s->y);
}
static void pointer_motion(void *data, struct wl_pointer *p, uint32_t time, wl_fixed_t x, wl_fixed_t y) {
    BWWindow *s = data; (void)p; (void)time;
    if (s->inside) pointer_moved(s, x, y);
}
static void pointer_button(void *data, struct wl_pointer *p, uint32_t serial, uint32_t time, uint32_t button, uint32_t state) {
    BWWindow *s = data; (void)p; (void)serial; (void)time;
    if (button != BTN_LEFT) return;
    if (state == WL_POINTER_BUTTON_STATE_PRESSED) {
        if (s->inside) { s->pointer_down = 1; push(s, BW_EVENT_POINTER_DOWN, s->x, s->y); }
    } else if (s->pointer_down) { s->pointer_down = 0; push(s, BW_EVENT_POINTER_UP, s->x, s->y); }
}
static void pointer_axis(void *data, struct wl_pointer *p, uint32_t time, uint32_t axis, wl_fixed_t value) {
    (void)data; (void)p; (void)time; (void)axis; (void)value;
}
// The seat is bound at version 4 so that no later pointer events arrive.
static const struct wl_pointer_listener pointer_events = {.enter = pointer_enter, .leave = pointer_leave,
    .motion = pointer_motion, .button = pointer_button, .axis = pointer_axis};
static void seat_capabilities(void *data, struct wl_seat *seat, uint32_t abilities) {
    BWWindow *s = data;
    if ((abilities & WL_SEAT_CAPABILITY_KEYBOARD) && !s->keyboard) {
        s->keyboard = wl_seat_get_keyboard(seat); wl_keyboard_add_listener(s->keyboard, &keyboard_events, s);
    } else if (!(abilities & WL_SEAT_CAPABILITY_KEYBOARD) && s->keyboard) {
        wl_keyboard_release(s->keyboard); s->keyboard = NULL; s->repeat_at = 0;
    }
    if ((abilities & WL_SEAT_CAPABILITY_POINTER) && !s->pointer) {
        s->pointer = wl_seat_get_pointer(seat); wl_pointer_add_listener(s->pointer, &pointer_events, s);
        if (s->shapes) s->shape = wp_cursor_shape_manager_v1_get_pointer(s->shapes, s->pointer);
    } else if (!(abilities & WL_SEAT_CAPABILITY_POINTER) && s->pointer) {
        if (s->shape) wp_cursor_shape_device_v1_destroy(s->shape);
        wl_pointer_release(s->pointer); s->shape = NULL; s->pointer = NULL; s->inside = 0;
    }
}
static void seat_name(void *data, struct wl_seat *seat, const char *name) { (void)data; (void)seat; (void)name; }
static const struct wl_seat_listener seat_events = {seat_capabilities, seat_name};

static void drop_offer(Offer *offer) { if (offer->offer) wl_data_offer_destroy(offer->offer); *offer = (Offer){0}; }
static void offer_type(void *data, struct wl_data_offer *offer, const char *type) {
    BWWindow *s = data;
    if (offer == s->offered.offer && !strcmp(type, "text/uri-list")) s->offered.files = 1;
}
static void offer_actions(void *data, struct wl_data_offer *offer, uint32_t actions) { (void)data; (void)offer; (void)actions; }
static const struct wl_data_offer_listener offer_events = {offer_type, offer_actions, offer_actions};
static void data_offered(void *data, struct wl_data_device *device, struct wl_data_offer *offer) {
    BWWindow *s = data; (void)device;
    drop_offer(&s->offered);
    s->offered.offer = offer; wl_data_offer_add_listener(offer, &offer_events, s);
}
static void drag_enter(void *data, struct wl_data_device *device, uint32_t serial, struct wl_surface *surface, wl_fixed_t x, wl_fixed_t y, struct wl_data_offer *offer) {
    BWWindow *s = data; (void)device; (void)x; (void)y;
    drop_offer(&s->dragged);
    if (!offer || offer != s->offered.offer) return;
    s->dragged = s->offered; s->offered = (Offer){0};
    int wanted = surface == s->surface && s->dragged.files;
    wl_data_offer_accept(offer, serial, wanted ? "text/uri-list" : NULL);
    if (wl_proxy_get_version((struct wl_proxy *)offer) >= 3)
        wl_data_offer_set_actions(offer, wanted ? WL_DATA_DEVICE_MANAGER_DND_ACTION_COPY : 0, wanted ? WL_DATA_DEVICE_MANAGER_DND_ACTION_COPY : 0);
    if (!wanted) s->dragged.files = 0;
}
static void drag_leave(void *data, struct wl_data_device *device) { (void)device; drop_offer(&((BWWindow *)data)->dragged); }
static void drag_motion(void *data, struct wl_data_device *device, uint32_t time, wl_fixed_t x, wl_fixed_t y) { (void)data; (void)device; (void)time; (void)x; (void)y; }
static void drag_drop(void *data, struct wl_data_device *device) {
    BWWindow *s = data; int ends[2]; (void)device;
    if (s->dragged.files && !pipe2(ends, O_CLOEXEC)) {
        wl_data_offer_receive(s->dragged.offer, "text/uri-list", ends[1]);
        close(ends[1]); wl_display_flush(s->display);
        char *text = NULL; size_t size = 0; double until = seconds() + 1;
        for (;;) {
            struct pollfd wait = {ends[0], POLLIN, 0}; double left = until - seconds();
            if (left <= 0 || poll(&wait, 1, (int)(left * 1000) + 1) <= 0) break;
            char *more = size < 1 << 20 ? realloc(text, size + 4097) : NULL;
            if (!more) break;
            text = more; ssize_t n = read(ends[0], text + size, 4096);
            if (n <= 0) break;
            size += (size_t)n;
        }
        close(ends[0]);
        if (text) { text[size] = 0; open_lines(s, text, 1); free(text); }
        if (wl_proxy_get_version((struct wl_proxy *)s->dragged.offer) >= 3) wl_data_offer_finish(s->dragged.offer);
    }
    drop_offer(&s->dragged);
}
static void clipboard(void *data, struct wl_data_device *device, struct wl_data_offer *offer) {
    BWWindow *s = data; (void)device;
    if (offer && offer == s->offered.offer) drop_offer(&s->offered);
}
static const struct wl_data_device_listener data_events = {data_offered, drag_enter, drag_leave, drag_motion, drag_drop, clipboard};

static void global(void *data, struct wl_registry *r, uint32_t name, const char *type, uint32_t version) {
    BWWindow *s = data;
#define BIND(field, kind, most) if (!strcmp(type, kind.name) && !s->field) s->field = wl_registry_bind(r, name, &kind, version < most ? version : most)
    BIND(compositor, wl_compositor_interface, 6);
    BIND(shm, wl_shm_interface, 1);
    BIND(seat, wl_seat_interface, 4);
    BIND(data_manager, wl_data_device_manager_interface, 3);
    BIND(viewporter, wp_viewporter_interface, 1);
    BIND(scales, wp_fractional_scale_manager_v1_interface, 1);
    BIND(inhibitors, zwp_idle_inhibit_manager_v1_interface, 1);
    BIND(shapes, wp_cursor_shape_manager_v1_interface, 1);
#undef BIND
}
static void global_gone(void *data, struct wl_registry *r, uint32_t name) { (void)data; (void)r; (void)name; }
static const struct wl_registry_listener registry_events = {global, global_gone};

static int32_t show(BWWindow *s, BWPresentation result);
static BWExtent window_size(const BWWindow *s) { return (BWExtent){pixels_of(s, s->width), pixels_of(s, s->height)}; }
static void *load_drivers(void *unused) { bw_vulkan(); return unused; }
BWWindow *bw_window_open(void) {
    BWWindow *s = calloc(1, sizeof *s);
    if (!s) { fail("Window allocation failed"); return NULL; }
    const char *device = getenv("BULGAWATCH_GPU");
    if (device && !*device) device = NULL;
    const int draws = !device || strcasecmp(device, "cpu"); pthread_t drivers; const int loading = draws && !pthread_create(&drivers, NULL, load_drivers, NULL);
    s->scale = 1; s->usual_width = 960; s->usual_height = 540; s->filter = 0; s->dither = 1; s->conversion_dirty = 1;
    s->tone.peak = 100;
    long processors = sysconf(_SC_NPROCESSORS_ONLN);
    s->threads = processors >= 8 ? 6 : processors > 2 ? (int)processors - 1 : 1;
    s->display = wl_display_connect(NULL);
    if (!s->display) { fail("Could not connect to a Wayland desktop"); goto failed; }
    s->xkb = xkb_context_new(XKB_CONTEXT_NO_FLAGS);
    s->painter = bw_draw_open();
    s->registry = wl_display_get_registry(s->display);
    wl_registry_add_listener(s->registry, &registry_events, s);
    if (wl_display_roundtrip(s->display) < 0 || !s->compositor || !s->shm || !s->xkb || !s->painter) { fail("The Wayland desktop lacks a required feature"); goto failed; }
    if (s->seat) wl_seat_add_listener(s->seat, &seat_events, s);
    if (s->seat && s->data_manager) {
        s->data_device = wl_data_device_manager_get_data_device(s->data_manager, s->seat);
        wl_data_device_add_listener(s->data_device, &data_events, s);
    }
    s->surface = wl_compositor_create_surface(s->compositor);
    wl_surface_add_listener(s->surface, &surface_events, s);
    if (s->viewporter) s->viewport = wp_viewporter_get_viewport(s->viewporter, s->surface);
    if (s->viewport && s->scales) {
        s->fractional = wp_fractional_scale_manager_v1_get_fractional_scale(s->scales, s->surface);
        wp_fractional_scale_v1_add_listener(s->fractional, &scale_events, s);
    }
    s->decor = libdecor_new(s->display, &decor_events);
    s->decorated = s->decor ? libdecor_decorate(s->decor, s->surface, &frame_events, s) : NULL;
    if (!s->decorated) { fail("Could not create a window"); goto failed; }
    libdecor_frame_set_app_id(s->decorated, "org.bulgawatch.Bulga");
    libdecor_frame_set_min_content_size(s->decorated, 240, 135);
    set_title(s);
    libdecor_frame_map(s->decorated);
    for (double until = seconds() + 5; !s->configured;) {
        if (libdecor_dispatch(s->decor, 50) < 0 || seconds() > until) { fail("The desktop did not show the window"); goto failed; }
    }
    if (draws) s->gpu = bw_gpu_open(s->display, s->surface, device, 0, 0);
    if (device && !s->gpu && draws) goto failed;
    if (!s->gpu && !device) fprintf(stderr, "Drawing with the CPU: %s\n", error_text);
    s->settled = device != NULL || !s->gpu;
    for (double until = seconds() + 1; s->gpu && bw_gpu_ready(s->gpu, window_size(s)) == 1 && seconds() < until;) usleep(1000);
    if (show(s, (BWPresentation){0}) < 0) goto failed;
    while (s->gpu && bw_gpu_pending(s->gpu)) if (bw_gpu_complete(s->gpu).kind < 0) goto failed; else usleep(500);
    if (loading) pthread_join(drivers, NULL);
    return s;
failed:
    if (loading) pthread_join(drivers, NULL);
    bw_window_close(s);
    return NULL;
}
BWWindow *bw_renderer_open(int32_t width, int32_t height) {
    if (width < 1 || height < 1 || width > MAX_SIZE || height > MAX_SIZE) { fail("Invalid offscreen size"); return NULL; }
    BWWindow *s = calloc(1, sizeof *s);
    if (!s) { fail("Window allocation failed"); return NULL; }
    s->scale = 1; s->offscreen = (BWExtent){width, height}; s->width = width; s->height = height;
    s->gpu = bw_gpu_open(NULL, NULL, getenv("BULGAWATCH_GPU"), width, height);
    if (!s->gpu) { bw_window_close(s); return NULL; }
    return s;
}

BWGpu *bw_window_gpu(BWWindow *s) { return s->gpu; }
static void free_masks(Masks *m) { free(m->images); free(m->bytes); *m = (Masks){0}; }
static void free_buffer(Buffer *b) {
    if (b->buffer) wl_buffer_destroy(b->buffer);
    if (b->memory) munmap(b->memory, b->bytes);
    *b = (Buffer){0};
}
static void finish_writer(BWWindow *s) { if (s->writing) { pthread_join(s->writer, NULL); s->writing = 0; } }
void bw_window_close(BWWindow *s) {
    if (!s) return;
    finish_writer(s);
    if (s->child) { kill(s->child, SIGTERM); close(s->child_output); waitpid(s->child, NULL, 0); free(s->answer); }
    if (s->opening) { pthread_join(s->opener, NULL); bw_gpu_close(s->replacement); }
    free(s->lut);
    bw_gpu_close(s->gpu);
    for (int i = 0; i < BUFFERS; ++i) free_buffer(&s->buffers[i]);
    if (s->display) {
        drop_offer(&s->offered); drop_offer(&s->dragged);
        if (s->inhibitor) zwp_idle_inhibitor_v1_destroy(s->inhibitor);
        if (s->frame) wl_callback_destroy(s->frame);
        if (s->fractional) wp_fractional_scale_v1_destroy(s->fractional);
        if (s->viewport) wp_viewport_destroy(s->viewport);
        if (s->decorated) libdecor_frame_unref(s->decorated);
        if (s->decor) libdecor_unref(s->decor);
        if (s->cursor) wl_surface_destroy(s->cursor);
        if (s->theme) wl_cursor_theme_destroy(s->theme);
        if (s->surface) wl_surface_destroy(s->surface);
        wl_display_flush(s->display);
        wl_display_disconnect(s->display);
    }
    xkb_state_unref(s->keys); xkb_keymap_unref(s->keymap); xkb_context_unref(s->xkb);
    if (s->painter) bw_draw_close(s->painter);
    free_masks(&s->subtitles); free_masks(&s->labels); free_masks(&s->text);
    free(s->controls.items); free(s->notice.items); free(s->pixels); free(s->picture);
    for (int32_t i = 0; i < s->opened_count; ++i) free(s->opened[i]);
    free(s->opened); free(s);
}

static void pump(BWWindow *s, double timeout) {
    if (s->closed || !s->display) return;
    if (s->gpu && bw_gpu_pending(s->gpu)) timeout = fmin(timeout, 0.002);
    if (s->count || s->metrics_due || s->cancel_due) timeout = 0;
    if (s->repeat_at) timeout = fmin(timeout, fmax(0, s->repeat_at - seconds()));
    if (libdecor_dispatch(s->decor, (int)ceil(fmax(0, fmin(timeout, 0.05)) * 1000)) < 0 || wl_display_get_error(s->display)) {
        s->closed = 1; return;
    }
    if (s->repeat_at && seconds() >= s->repeat_at) {
        press(s, s->repeat_key, 1);
        s->repeat_at = seconds() + 1.0 / s->repeat_rate;
    }
    read_answer(s);
    int written = atomic_exchange(&s->written, 0);
    if (written) push(s, BW_EVENT_SCREENSHOT_DONE, written > 0, 0);
}
BWEvent bw_window_poll_event(BWWindow *s, double timeout) {
    pump(s, timeout);
    if (s->closed) return (BWEvent){BW_EVENT_QUIT, 0, 0};
    if (s->cancel_due) { s->cancel_due = 0; s->pointer_down = 0; return (BWEvent){BW_EVENT_POINTER_CANCEL, 0, 0}; }
    if (s->metrics_due) { s->metrics_due = 0; return (BWEvent){BW_EVENT_METRICS, 0, 0}; }
    if (!s->count) return (BWEvent){0};
    BWEvent event = s->queue[s->first];
    s->first = (s->first + 1) % QUEUE; --s->count;
    return event;
}
int32_t bw_window_poll(BWWindow *s, double timeout) { return bw_window_poll_event(s, timeout).kind; }
BWWindowMetrics bw_window_metrics(BWWindow *s) {
    return (BWWindowMetrics){s->width, s->height, s->scale, pixels_of(s, s->width), pixels_of(s, s->height)};
}
int32_t bw_window_fullscreen(BWWindow *s) {
    int32_t wanted = !s->fullscreen;
    if (wanted) libdecor_frame_set_fullscreen(s->decorated, NULL); else libdecor_frame_unset_fullscreen(s->decorated);
    return wanted;
}
void bw_window_keep_awake(BWWindow *s, int32_t active) {
    if (!s->inhibitors || (active != 0) == (s->inhibitor != NULL)) return;
    if (active) s->inhibitor = zwp_idle_inhibit_manager_v1_create_inhibitor(s->inhibitors, s->surface);
    else { zwp_idle_inhibitor_v1_destroy(s->inhibitor); s->inhibitor = NULL; }
}
void bw_window_hide_pointer(BWWindow *s) {
    if (!s->inside || s->pointer_hidden || !s->pointer) return;
    wl_pointer_set_cursor(s->pointer, s->enter_serial, NULL, 0, 0);
    s->pointer_hidden = 1;
}
void bw_window_loading(BWWindow *s, int32_t stage) {
    snprintf(s->status, sizeof s->status, "%s", stage == 1 ? "Opening media" : stage == 2 ? "Loading subtitles" :
        stage == 3 ? "Preparing subtitles" : stage == 4 ? "Buffering" : "");
    set_title(s);
}
void bw_window_subtitle_delay(BWWindow *s, int64_t milliseconds) { s->subtitle_delay = milliseconds; set_title(s); }
void bw_window_name(BWWindow *s, const char *name) { snprintf(s->name, sizeof s->name, "%s", name); set_title(s); }
void bw_window_speed(BWWindow *s, double speed, int32_t preserve_pitch) { (void)s; (void)speed; (void)preserve_pitch; }
const char *bw_window_opened(BWWindow *s, int32_t index) { return index >= 0 && index < s->opened_count ? s->opened[index] : NULL; }

void bw_window_menu(BWWindow *s, BWMenuState state) { (void)s; (void)state; }
void bw_window_menu_track(BWWindow *s, int32_t position, int32_t index, const char *label) { (void)s; (void)position; (void)index; (void)label; }
void bw_window_recent(BWWindow *s, int32_t index, const char *path, int32_t percent) { (void)s; (void)index; (void)path; (void)percent; }
void bw_window_ticker(BWWindow *s, BWTick tick, void *context) { (void)s; (void)tick; (void)context; }

#define NEEDS_GPU "needs a graphics device with Vulkan 1.3"
int32_t bw_window_quality(BWWindow *s, BWQualityOptions q) {
    if (s->gpu) return bw_gpu_quality(s->gpu, q);
    return q.output ? fail("--hdr native and 16-bit output need a graphics device with Vulkan 1.3") : 0;
}
int32_t bw_window_scaler(BWWindow *s, int32_t mode) {
    if (mode < 0 || mode > 2) return fail("Unknown video scaler");
    if (!s->gpu && mode == 2) return fail("--scale ewa-lanczossharp " NEEDS_GPU);
    s->filter = mode; s->conversion_dirty = 1; return 0;
}
int32_t bw_window_dither(BWWindow *s, int32_t mode) {
    if (s->gpu) return bw_gpu_dither(s->gpu, mode);
    if (mode < 0 || mode > 1) return fail("--dither blue-noise " NEEDS_GPU);
    s->dither = mode; s->conversion_dirty = 1; return 0;
}
int32_t bw_window_deband(BWWindow *s, int32_t enabled) { return s->gpu ? bw_gpu_deband(s->gpu, enabled) : enabled ? fail("Debanding " NEEDS_GPU) : 0; }

int32_t bw_window_hdr_adaptive(BWWindow *s, int32_t enabled) { return s->gpu ? bw_gpu_hdr_adaptive(s->gpu, enabled) : 0; }
int32_t bw_window_tone(BWWindow *s, const video_Main_ToneParameters *tone, int32_t peak_source) {
    if (s->gpu) return bw_gpu_tone(s->gpu, tone, peak_source);
    if (memcmp(&s->tone, tone, sizeof *tone)) { s->tone = *tone; s->conversion_dirty = 1; }
    s->peak_source = peak_source; return 0;
}

int32_t bw_window_render_plan(BWWindow *s, const BWRenderPass *passes, int32_t count, const float *weights, int32_t weight_count) {
    return s->gpu ? bw_gpu_plan(s->gpu, passes, count, weights, weight_count) : 0;
}
int32_t bw_window_shader(BWWindow *s, const char *path, float a, float b, float c, float d) {
    return s->gpu ? bw_gpu_shader(s->gpu, path, a, b, c, d) : fail("--shader " NEEDS_GPU);
}
int32_t bw_window_shader_toggle(BWWindow *s) { return s->gpu ? bw_gpu_shader_toggle(s->gpu) : 0; }
int32_t bw_window_shader_reload(BWWindow *s) { return s->gpu ? bw_gpu_shader_reload(s->gpu) : 0; }
int32_t bw_window_shader_poll(BWWindow *s) { return s->gpu ? bw_gpu_shader_poll(s->gpu) : 0; }
int32_t bw_window_lut(BWWindow *s, const float *rgba, int32_t size, video_Main_LutParameters p) {
    if (!s->gpu) return fail("--lut " NEEDS_GPU);
    if (bw_gpu_lut(s->gpu, rgba, size, p) < 0) return BW_FAILED;
    free(s->lut); s->lut = NULL;
    if (s->settled) return 0;
    size_t bytes = (size_t)size * (size_t)size * (size_t)size * 4 * sizeof *s->lut;
    s->lut = malloc(bytes);
    if (s->lut) memcpy(s->lut, rgba, bytes); else s->settled = 1;
    return 0;
}
int32_t bw_window_lut_settings(BWWindow *s, int32_t enabled, float strength) { return s->gpu ? bw_gpu_lut_settings(s->gpu, enabled, strength) : 0; }
int32_t bw_window_frame_limit(BWWindow *s, int32_t frames) {
    return s->gpu ? bw_gpu_frame_limit(s->gpu, frames) : frames < 1 || frames > 2 ? fail("Invalid frame limit") : 0;
}
void bw_window_display_feedback(BWWindow *s, int32_t enabled) { (void)s; (void)enabled; }
int32_t bw_window_profile(BWWindow *s, int32_t enabled) { return s->gpu ? bw_gpu_profile(s->gpu, enabled) : 0; }
const char *bw_window_profile_reason(BWWindow *s) { return s->gpu ? bw_gpu_profile_reason(s->gpu) : "Drawing uses the CPU"; }
BWRenderPassStats bw_window_pass_stats(BWWindow *s, int32_t slot) { return s->gpu ? bw_gpu_pass_stats(s->gpu, slot) : (BWRenderPassStats){0}; }
BWRenderStats bw_window_render_stats(BWWindow *s) { return s->gpu ? bw_gpu_stats(s->gpu) : s->stats; }
void bw_window_reset_render_stats(BWWindow *s) { if (s->gpu) bw_gpu_reset_stats(s->gpu); else s->stats = (BWRenderStats){0}; }

static int32_t copy_masks(BWWindow *s, Masks *m, const BWOverlayImage *images, int32_t count, int32_t width, int32_t height) {
    if (count < 0 || count > 4096 || (count && !images)) return fail("Invalid overlay");
    free_masks(m);
    if (!count) return 0;
    size_t total = 0;
    for (int32_t i = 0; i < count; ++i) {
        const BWOverlayImage *p = &images[i];
        if (!p->mask || p->width < 1 || p->height < 1 || p->width > MAX_SIZE || p->height > MAX_SIZE || p->stride < p->width || p->x < 0 || p->y < 0 ||
            (int64_t)p->x + p->width > width || (int64_t)p->y + p->height > height) return fail("Invalid overlay bitmap");
        total += (size_t)p->width * (size_t)p->height;
        if (total > 64 << 20) return fail("Overlay bitmap limit exceeded");
    }
    m->images = malloc((size_t)count * sizeof *images); m->bytes = malloc(total);
    if (!m->images || !m->bytes) { free_masks(m); return fail("Overlay allocation failed"); }
    memcpy(m->images, images, (size_t)count * sizeof *images);
    uint8_t *to = m->bytes;
    for (int32_t i = 0; i < count; ++i) {
        BWOverlayImage *p = &m->images[i];
        for (int32_t row = 0; row < p->height; ++row)
            memcpy(to + (size_t)row * (size_t)p->width, p->mask + (size_t)row * (size_t)p->stride, (size_t)p->width);
        p->mask = to; p->stride = p->width; to += (size_t)p->width * (size_t)p->height;
    }
    m->size = total; m->version = ++s->versions; m->count = count; m->width = width; m->height = height;
    return 0;
}
int32_t bw_window_overlay(BWWindow *s, const BWOverlayImage *i, int32_t n, int32_t w, int32_t h) { return copy_masks(s, &s->subtitles, i, n, w, h); }
int32_t bw_window_osd_labels(BWWindow *s, const BWOverlayImage *i, int32_t n, int32_t w, int32_t h) { return copy_masks(s, &s->labels, i, n, w, h); }
int32_t bw_window_osd_text(BWWindow *s, const BWOverlayImage *i, int32_t n, int32_t w, int32_t h) { return copy_masks(s, &s->text, i, n, w, h); }
static float unit(float v) { return isfinite(v) ? fmaxf(0, fminf(1, v)) : 0; }
void bw_window_osd_opacity(BWWindow *s, float opacity) { s->opacity = unit(opacity); }
void bw_window_osd_text_opacity(BWWindow *s, float opacity) { s->text_opacity = unit(opacity); }
int32_t bw_window_osd_shapes(BWWindow *s, const BWOsdPrimitive *items, int32_t count, int32_t notice) {
    if (count < 0 || count > 128 || (count && !items)) return fail("Invalid OSD primitives");
    for (int32_t i = 0; i < count; ++i) {
        const video_Main_OsdParameters *p = &items[i].p;
        if (!isfinite(p->x) || !isfinite(p->y) || !isfinite(p->radius) || !(p->width > 0) || !(p->height > 0) || p->kind > 4 ||
            fabsf(p->x) > MAX_SIZE || fabsf(p->y) > MAX_SIZE || p->width > MAX_SIZE || p->height > MAX_SIZE) return fail("Invalid OSD geometry");
    }
    Shapes *to = notice ? &s->notice : &s->controls;
    BWOsdPrimitive *copy = count ? malloc((size_t)count * sizeof *items) : NULL;
    if (count && !copy) return fail("OSD allocation failed");
    if (count) memcpy(copy, items, (size_t)count * sizeof *items);
    free(to->items); to->items = copy; to->count = count;
    return 0;
}

BWExtent bw_window_extent(BWWindow *s, double aspect) {
    BWExtent whole = s->capture.width ? s->capture : window_size(s); int w = whole.width, h = whole.height;
    if (!isfinite(aspect) || aspect <= 0 || w > MAX_SIZE || h > MAX_SIZE) return (BWExtent){0, 0};
    double width = w, height = width / aspect;
    if (height > h) { height = h; width = height * aspect; }
    return (BWExtent){(int32_t)fmax(1, floor(width)), (int32_t)fmax(1, floor(height))};
}

static int32_t draw_picture(BWWindow *s, BWExtent size) {
    if (s->conversion_dirty || size.width != s->picture_width || size.height != s->picture_height) {
        size_t bytes = (size_t)size.width * (size_t)size.height * 4;
        if (bytes > s->picture_bytes) {
            uint8_t *more = realloc(s->picture, bytes);
            if (!more) return fail("Picture allocation failed");
            s->picture = more; s->picture_bytes = bytes;
        }
        if (bw_draw_prepare(s->painter, &s->color, &s->tone, size.width, size.height, size.width * 4, s->filter, s->dither, s->threads) < 0)
            return fail("This video's format or colours are not supported on Linux yet");
        s->picture_width = size.width; s->picture_height = size.height; s->conversion_dirty = 0; s->picture_dirty = 1;
    }
    if (s->picture_dirty && bw_draw_video(s->painter, s->pixels, s->picture) < 0) return fail("Could not convert the picture");
    s->picture_dirty = 0;
    return 0;
}
static int32_t compose(BWWindow *s, uint8_t *to, int width, int height, int controls) {
    int stride = width * 4; BWExtent size = {0, 0};
    if (s->has_video) {
        size = bw_window_extent(s, s->aspect);
        if (size.width < 1 || size.width > width || size.height > height || draw_picture(s, size) < 0) return BW_FAILED;
    }
    int left = (width - size.width) / 2, top = (height - size.height) / 2;
    for (int y = 0; y < height; ++y) {
        uint8_t *row = to + (size_t)y * (size_t)stride;
        if (y < top || y >= top + size.height) { memset(row, 0, (size_t)stride); continue; }
        size_t used = (size_t)size.width * 4;
        memset(row, 0, (size_t)left * 4);
        memcpy(row + left * 4, s->picture + (size_t)(y - top) * used, used);
        memset(row + left * 4 + used, 0, (size_t)(width - left - size.width) * 4);
    }
    Masks *m = &s->subtitles;
    if (m->count && m->width == size.width && m->height == size.height)
        bw_draw_masks(s->painter, to + (size_t)top * (size_t)stride + left * 4, stride, size.width, size.height, m->images, m->count, 1);
    if (!controls) return 0;
    if (s->opacity > 0) {
        if (s->controls.count) bw_draw_shapes(s->painter, to, stride, width, height, s->controls.items, s->controls.count, s->opacity);
        if (s->labels.count) bw_draw_masks(s->painter, to, stride, width, height, s->labels.images, s->labels.count, s->opacity);
    }
    if (s->text_opacity > 0) {
        if (s->notice.count) bw_draw_shapes(s->painter, to, stride, width, height, s->notice.items, s->notice.count, s->text_opacity);
        if (s->text.count) bw_draw_masks(s->painter, to, stride, width, height, s->text.images, s->text.count, s->text_opacity);
    }
    return 0;
}
static void released(void *data, struct wl_buffer *buffer) { (void)buffer; ((Buffer *)data)->busy = 0; }
static const struct wl_buffer_listener buffer_events = {released};
static Buffer *free_slot(BWWindow *s) {
    for (int i = 0; i < BUFFERS; ++i) if (!s->buffers[i].busy) return &s->buffers[i];
    return NULL;
}
static int32_t size_buffer(BWWindow *s, Buffer *b, int width, int height) {
    if (b->buffer && b->width == width && b->height == height) return 0;
    free_buffer(b);
    size_t bytes = (size_t)width * (size_t)height * 4;
    if (bytes > INT32_MAX) return fail("The window is too large");
    int file = memfd_create("bulga-frame", MFD_CLOEXEC | MFD_ALLOW_SEALING);
    if (file < 0 || ftruncate(file, (off_t)bytes)) { if (file >= 0) close(file); return fail("Window memory allocation failed"); }
    fcntl(file, F_ADD_SEALS, F_SEAL_SHRINK);
    void *memory = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_SHARED, file, 0);
    if (memory == MAP_FAILED) { close(file); return fail("Window memory allocation failed"); }
    struct wl_shm_pool *pool = wl_shm_create_pool(s->shm, file, (int32_t)bytes);
    b->buffer = wl_shm_pool_create_buffer(pool, 0, width, height, width * 4, WL_SHM_FORMAT_XRGB8888);
    wl_shm_pool_destroy(pool); close(file);
    wl_buffer_add_listener(b->buffer, &buffer_events, b);
    b->memory = memory; b->bytes = bytes; b->width = width; b->height = height;
    return 0;
}
static void frame_done(void *data, struct wl_callback *callback, uint32_t time) {
    BWWindow *s = data; (void)time;
    wl_callback_destroy(callback);
    if (s->frame == callback) s->frame = NULL;
}
static const struct wl_callback_listener callback_events = {frame_done};
// The desktop asks for the next picture once a refresh. It stops while the window
// is hidden; ten pictures a second then keep playback without sound going.
int32_t bw_window_ready(BWWindow *s) {
    pump(s, 0);
    if (s->gpu) return s->frame && seconds() - s->frame_requested < 0.1 ? 1 : bw_gpu_ready(s->gpu, window_size(s));
    return !free_slot(s) || (s->frame && seconds() - s->frame_requested < 0.1) || s->done_count == 4;
}
static void ask_for_frame(BWWindow *s) {
    if (!s->display) return;
    if (s->viewport) wp_viewport_set_destination(s->viewport, s->width, s->height);
    if (s->frame) wl_callback_destroy(s->frame);
    s->frame = wl_surface_frame(s->surface); s->frame_requested = seconds();
    wl_callback_add_listener(s->frame, &callback_events, s);
}
static BWScene scene_of(BWWindow *s, BWExtent size) {
    return (BWScene){.size = size, .video = bw_window_extent(s, s->has_video ? s->aspect : 1), .subtitles = &s->subtitles, .labels = &s->labels,
        .text = &s->text, .controls = &s->controls, .notice = &s->notice, .opacity = s->opacity, .text_opacity = s->text_opacity};
}

static int32_t show_gpu(BWWindow *s, const BWVideoFrame *frame, BWPresentation result) {
    BWScene scene = scene_of(s, window_size(s));
    ask_for_frame(s);
    int32_t status = bw_gpu_draw(s->gpu, frame, &scene, result);
    if (s->display) wl_display_flush(s->display);
    return status;
}
static int32_t show(BWWindow *s, BWPresentation result) {
    if (s->gpu) return show_gpu(s, NULL, result);
    BWExtent size = window_size(s); Buffer *b = free_slot(s);
    double started = seconds();
    if (size_buffer(s, b, size.width, size.height) < 0 || compose(s, b->memory, size.width, size.height, 1) < 0) return BW_FAILED;
    double spent = seconds() - started;
    s->stats.encode.seconds += spent; s->stats.encode.max_seconds = fmax(s->stats.encode.max_seconds, spent); ++s->stats.encode.samples;
    ask_for_frame(s);
    wl_surface_attach(s->surface, b->buffer, 0, 0);
    wl_surface_damage_buffer(s->surface, 0, 0, size.width, size.height);
    wl_surface_commit(s->surface);
    wl_display_flush(s->display);
    b->busy = 1;
    if (!result.kind) return 0;
    ++s->stats.completed; ++s->stats.shown;
    result.time = seconds(); result.displayed = 1;
    s->done[s->done_count++] = result;
    return 0;
}
void bw_window_frame_timing(BWWindow *s, double pts, int64_t generation, double speed, int32_t paused) {
    s->timing = (BWPresentation){.pts = pts, .generation = generation, .speed = speed, .paused = paused};
}

static void *open_faster(void *data) {
    BWWindow *s = data;
    s->replacement = bw_gpu_open(s->display, s->surface, s->faster, 0, 0);
    if (s->replacement) bw_gpu_prepare(s->replacement);
    else snprintf(s->problem, sizeof s->problem, "%s", error_text);
    atomic_store(&s->opened_faster, 1);
    return NULL;
}
// Pictures can be missing, so the shortest time between two of them counts, once it came several times.
static void learn_step(BWWindow *s, double step) {
    if (!s->pace.next_step || step < 0.9 * s->pace.next_step) { s->pace.next_step = step; s->pace.seen = 0; }
    if (step < 1.1 * s->pace.next_step && ++s->pace.seen == 8) s->pace.step = s->pace.next_step;
}

static int too_slow(BWWindow *s) {
    enum { ENOUGH = 20 };
    const BWPresentation *now = &s->timing; BWRenderStats stats = bw_gpu_stats(s->gpu);
    int goes_on = s->pace.started && !now->paused && now->generation == s->pace.generation && now->speed == s->pace.speed && now->speed > 0 &&
        now->pts > s->pace.pts && stats.gpu_samples >= s->pace.samples;
    if (goes_on) learn_step(s, now->pts - s->pace.pts);
    uint64_t samples = goes_on ? stats.gpu_samples - s->pace.samples : 0;
    int slow = samples >= ENOUGH && s->pace.step > 0 && (stats.gpu_seconds - s->pace.seconds) / (double)samples > 0.95 * s->pace.step / now->speed;
    if (!goes_on || samples >= ENOUGH) { s->pace.seconds = stats.gpu_seconds; s->pace.samples = stats.gpu_samples; }
    s->pace.pts = now->pts; s->pace.speed = now->speed; s->pace.generation = now->generation; s->pace.started = 1;
    return slow;
}

static int32_t use_faster(BWWindow *s) {
    if (s->settled) return 0;
    if (!s->opening) {
        if (!too_slow(s)) return 0;
        s->opening = bw_gpu_find_faster(s->gpu, s->faster) && !pthread_create(&s->opener, NULL, open_faster, s);
        s->settled = !s->opening;
        return 0;
    }
    if (!atomic_load(&s->opened_faster) || s->capture.width) return 0;
    if (s->replacement && bw_gpu_pending(s->gpu)) return 1;
    pthread_join(s->opener, NULL); s->opening = 0; s->settled = 1;
    if (s->replacement && bw_gpu_adopt(s->replacement, s->gpu, s->lut) == 0) {
        fprintf(stderr, "Drawing with %s: %s is too slow for this video\n", bw_gpu_name(s->replacement), bw_gpu_name(s->gpu));
        bw_gpu_close(s->gpu);
        s->gpu = s->replacement;
    } else {
        fprintf(stderr, "Still drawing with %s: %s\n", bw_gpu_name(s->gpu), s->replacement ? error_text : s->problem);
        bw_gpu_close(s->replacement);
    }
    s->replacement = NULL; free(s->lut); s->lut = NULL;
    return 0;
}
int32_t bw_window_takes_surfaces(BWWindow *s) { return s->gpu != NULL; }
int32_t bw_window_present(BWWindow *s, const BWVideoFrame *frame) {
    if (use_faster(s)) return 1;
    int32_t busy = bw_window_ready(s);
    if (busy) return busy;
    if (!isfinite(frame->display_aspect) || frame->display_aspect <= 0) return fail("Invalid frame dimensions");
    BWPresentation result = s->timing; result.kind = BW_PRESENT_VIDEO;
    if (s->gpu) { s->aspect = frame->display_aspect; s->has_video = 1; return show_gpu(s, frame, result); }
    double started = seconds(); size_t total = 0, plane[3];
    for (int i = 0; i < 3; ++i) { plane[i] = bw_video_plane_size(frame, i); if (!plane[i]) return fail("Invalid video plane dimensions"); total += plane[i]; }
    if (total > s->pixel_bytes) {
        uint8_t *more = realloc(s->pixels, total);
        if (!more) return fail("Video allocation failed");
        s->pixels = more; s->pixel_bytes = total;
    }
    for (size_t i = 0, at = 0; i < 3; at += plane[i++])
        if (bw_video_copy_plane(s->pixels + at, plane[i], frame, (int)i) < 0) return fail("Invalid frame plane or stride");
    double spent = seconds() - started;
    s->stats.upload_seconds += spent; s->stats.upload_max_seconds = fmax(s->stats.upload_max_seconds, spent); ++s->stats.upload_samples;
    if (memcmp(&s->color, &frame->color, sizeof s->color)) { s->color = frame->color; s->conversion_dirty = 1; }
    s->aspect = frame->display_aspect; s->has_video = 1; s->picture_dirty = 1;
    return show(s, result);
}
int32_t bw_window_redraw(BWWindow *s) {
    int32_t busy = bw_window_ready(s);
    return busy ? busy : show(s, (BWPresentation){.kind = BW_PRESENT_REDRAW});
}
BWPresentation bw_window_complete(BWWindow *s) {
    if (s->gpu) return bw_gpu_complete(s->gpu);
    if (!s->done_count) return (BWPresentation){0};
    BWPresentation result = s->done[0];
    memmove(s->done, s->done + 1, (size_t)--s->done_count * sizeof *s->done);
    return result;
}
int32_t bw_window_pending(BWWindow *s) { return s->gpu ? bw_gpu_pending(s->gpu) : s->done_count; }
void bw_window_invalidate(BWWindow *s, int32_t clear_video) {
    if (clear_video) { s->has_video = 0; memset(&s->pace, 0, sizeof s->pace); }
    if (s->gpu) bw_gpu_invalidate(s->gpu, clear_video);
}

int32_t bw_window_capture(BWWindow *s, int32_t width, int32_t height) {
    if (width && (!s->has_video || width < 1 || height < 1 || width > MAX_SIZE || height > MAX_SIZE)) return fail("Nothing to capture");
    s->capture = (BWExtent){width, width ? height : 0};
    return 0;
}
static int32_t capture(BWWindow *s, uint8_t *pixels) {
    if (!s->gpu) return compose(s, pixels, s->capture.width, s->capture.height, 0);
    BWScene scene = scene_of(s, s->capture);
    scene.opacity = scene.text_opacity = 0;
    return bw_gpu_capture(s->gpu, &scene, pixels);
}
typedef struct { BWWindow *window; uint8_t *pixels; int width, height; char *folder, *name; } Picture;
static void *write_picture(void *data) {
    Picture *p = data;
    int result = bw_linux_write_png(p->pixels, p->width, p->height, p->folder, p->name);
    atomic_store(&p->window->written, result < 0 ? BW_FAILED : 1);
    free(p->pixels); free(p->folder); free(p->name); free(p);
    return NULL;
}
int32_t bw_window_capture_save(BWWindow *s, const char *folder, const char *name) {
    if (!s->capture.width) return fail("No capture was started");
    finish_writer(s);
    Picture *p = calloc(1, sizeof *p);
    if (!p) return fail("Capture allocation failed");
    *p = (Picture){s, malloc((size_t)s->capture.width * (size_t)s->capture.height * 4), s->capture.width, s->capture.height, strdup(folder), strdup(name)};
    if (p->pixels && p->folder && p->name && capture(s, p->pixels) == 0 && !pthread_create(&s->writer, NULL, write_picture, p)) {
        s->writing = 1; return 0;
    }
    free(p->pixels); free(p->folder); free(p->name); free(p);
    return fail("Could not take the screenshot");
}
