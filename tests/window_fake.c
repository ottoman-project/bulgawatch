#include "window.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
#include <pthread.h>
_Atomic int bw_test_recoveries;
struct BWWindow {
    BWPresentation frame_timing, completions[2];
    BWExtent expected_frame;
    int completion_head, completion_count, frame_limit;
    uint64_t completion_due[2], gpu_started, gpu_last_poll, gpu_gap, gpu_quit;
    const char *gpu_test, *shader_controls, *lut_controls, *audio_tracks_controls;
    int audio_tracks_step; uint64_t audio_tracks_due;
    int lut_loaded, lut_on, lut_updates, lut_step, lut_expected_on, control_draws;
    float lut_strength, lut_expected_strength;
    int shader_count, shader_on, shader_toggles, shader_requests, shader_pending, shader_duplicates, shader_results, shader_failures;
    uint64_t shader_due;
    int gpu_phase, gpu_peak, gpu_shown, gpu_stale, gpu_completed, gpu_busy, gpu_failed;
    int format_reported, configured, dither_configured, phase, ink, active, presented, redrawn, canvas_width, resized;
    int timing, count, delay_updates, no_subtitles;
    int render_test, render_rejection, deband, deband_updates, plan_updates, initial_deband;
    video_Main_ToneParameters tone; int peak_source; int hdr_adaptive;
    int64_t initial_delay, delay;
    int loading, responsive, target_stage, startup_polls, stage_polls, fullscreen, sent_pause;
    uint64_t stage_started, quit_at, last_poll, max_poll_gap;
    int diagnostics, presents, redraws, attempts;
    int defer_redraw, redraw_attempts, ready_attempts;
    const uint8_t *retained_y;
    uint64_t first_redraw, last_present;
    int speed_controls, speed_updates, pitch, speed_subtitles, retime, seek_eof;
    double speed;
    const char *speed_bounds;
    const char *osd, *resume;
    uint64_t last_action;
    int ink_top, saved; BWExtent capture;
    int label_uploads, label_masks, shapes_uploads, text_uploads, text_masks, alpha_updates, text_alpha_updates, osd_done;
    int saved_presents, saved_redraws, saved_text, saved_labels;
    float alpha, text_alpha;
    uint64_t osd_time, shown_at, drag_started, drag_time;
    const char *recovery;
    int recovery_cycles, recovering, recovery_done;

};
static uint64_t real_ns(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}
// A long gap on the helper thread means the whole process may have been
// suspended. Discount that time without hiding stalls in the player loop.
static uint64_t now_ns(void) {
    static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER; static uint64_t last, active = 1000000000;
    pthread_mutex_lock(&lock);
    uint64_t now = real_ns(), step = last ? now - last : 0; last = now;
    uint64_t result = active += step < 20000000 ? step : 20000000;
    pthread_mutex_unlock(&lock);
    return result;
}
static void *keep_time(void *unused) {
    (void)unused;
    for (;;) { now_ns(); nanosleep(&(struct timespec){0, 2000000}, NULL); }
    return NULL;
}
static void start_clock(void) {
    pthread_t thread;
    assert(!pthread_create(&thread, NULL, keep_time, NULL) && !pthread_detach(thread));
}
BWWindow *bw_window_open(void) {
    static pthread_once_t once = PTHREAD_ONCE_INIT; pthread_once(&once, start_clock);
    BWWindow *s = calloc(1, sizeof(BWWindow));
    s->expected_frame = (BWExtent){320, 180};
    const char *size = getenv("BULGAWATCH_TEST_FRAME_SIZE");
    if (size) {
        int parsed = sscanf(size, "%dx%d", &s->expected_frame.width, &s->expected_frame.height);
        assert(parsed == 2 && s->expected_frame.width > 0 && s->expected_frame.height > 0);
    }
    s->frame_limit = 2; s->shader_on = 1; s->shader_controls = getenv("BULGAWATCH_TEST_SHADER_CONTROLS");
    s->audio_tracks_controls = getenv("BULGAWATCH_TEST_AUDIO_TRACKS");
    s->lut_controls = getenv("BULGAWATCH_TEST_LUT_CONTROLS");
    s->gpu_test = getenv("BULGAWATCH_TEST_GPU");
    const char *responsive = getenv("BULGAWATCH_TEST_RESPONSIVE");
    s->render_test = getenv("BULGAWATCH_TEST_RENDER") != NULL;
    s->render_rejection = s->render_test && !strcmp(getenv("BULGAWATCH_TEST_RENDER"), "reject");
    s->osd = getenv("BULGAWATCH_TEST_OSD");
    s->resume = getenv("BULGAWATCH_TEST_RESUME");
    s->recovery = getenv("BULGAWATCH_TEST_REBUFFER");
    s->speed_bounds = getenv("BULGAWATCH_TEST_SPEED_BOUNDS");
    s->speed_controls = getenv("BULGAWATCH_TEST_SPEED_CONTROLS") != NULL;
    s->retime = getenv("BULGAWATCH_TEST_RETIME") != NULL;
    s->seek_eof = getenv("BULGAWATCH_TEST_SEEK_EOF") != NULL;
    s->speed_subtitles = getenv("BULGAWATCH_TEST_SPEED_SUBTITLES") != NULL;
    if (responsive) { s->responsive = 1; s->target_stage = atoi(responsive); }
    const char *delay = getenv("BULGAWATCH_TEST_SUB_DELAY_MS");
    if (delay) { s->timing = 1; s->initial_delay = strtoll(delay, NULL, 10); }
    s->no_subtitles = getenv("BULGAWATCH_TEST_NO_SUBTITLES") != NULL;
    const char *diagnostics = getenv("BULGAWATCH_TEST_DIAGNOSTICS");
    if (diagnostics) {
        s->diagnostics = (!strcmp(diagnostics, "seek") || !strcmp(diagnostics, "seek-defer")) ? 2 :
            !strcmp(diagnostics, "stall") ? 3 : !strcmp(diagnostics, "fail") ? 4 :
            !strcmp(diagnostics, "defer") ? 5 : !strcmp(diagnostics, "defer-seek") ? 6 :
            !strcmp(diagnostics, "defer-quit") ? 7 : !strcmp(diagnostics, "defer-pause") ? 8 :
            !strcmp(diagnostics, "ready-defer") ? 9 : 1;
        s->defer_redraw = s->diagnostics == 5 || !strcmp(diagnostics, "seek-defer");
    }
    return s;
}
void bw_window_loading(BWWindow *s, int32_t stage) {
    s->loading = stage;
    if (s->recovery && s->presents >= 5) {
        if (stage == 4 && !s->recovering) { ++s->recovery_cycles; ++bw_test_recoveries; }
        if (stage != 4 && s->recovering) {
            s->saved_presents = s->presents;
            s->osd_time = now_ns();
        }
        s->recovering = stage == 4;
    }
    if (s->responsive && stage == s->target_stage) s->stage_started = now_ns();
}
void bw_window_close(BWWindow *s) {
    if (s->audio_tracks_controls) {
        assert(s->phase==9 && s->audio_tracks_step==3 && s->speed_updates==3);
        assert(fabs(s->speed-1.1)<1e-8 && !s->pitch);
        if (strcmp(s->audio_tracks_controls,"playing")) assert(s->presents==s->saved_presents);
        if (!strcmp(s->audio_tracks_controls,"disabled")) assert(!s->text_uploads && !s->text_alpha);
        else assert(s->text_uploads && s->text_alpha);
        printf("audio-track-controls mode=%s presents=%d redraws=%d text=%d\n",s->audio_tracks_controls,s->presents,s->redraws,s->text_uploads);
        free(s); return;
    }
    if (s->lut_controls) {
        assert(s->phase==9 && s->lut_step==64);
        assert(s->lut_updates==(s->lut_loaded ? 64 : 0));
        if (!strcmp(s->lut_controls,"disabled")) assert(!s->text_uploads && !s->text_alpha);
        else assert(s->text_uploads && s->text_alpha);
        printf("lut-controls mode=%s updates=%d presents=%d redraws=%d\n",s->lut_controls,s->lut_updates,s->presents,s->redraws);
        free(s); return;
    }
    if (s->shader_controls) {
        assert(s->phase == 9 && s->shader_toggles == 2 && s->shader_on);
        if (!strcmp(s->shader_controls, "no-shaders")) assert(s->shader_requests == 0);
        else if (!strcmp(s->shader_controls, "pending-quit")) assert(s->shader_pending && s->shader_requests == 1);
        else assert(s->shader_results == 2 && s->shader_failures == 1 && s->shader_duplicates == 1);
        assert(!s->shapes_uploads);
        if (!strcmp(s->shader_controls, "disabled")) assert(!s->text_uploads && !s->text_alpha);
        else assert(s->text_uploads >= 2 && s->text_masks > 0);
        printf("shader-controls mode=%s presents=%d redraws=%d toggles=%d reloads=%d failures=%d text=%d\n", s->shader_controls,
            s->presents,s->redraws,s->shader_toggles,s->shader_requests,s->shader_failures,s->text_uploads);
        free(s); return;
    }
    if (s->gpu_test) {
        printf("async-window scenario=%s phase=%d peak=%d busy=%d completed=%d shown=%d stale=%d pending=%d failed=%d gap_ms=%.3f quit_ms=%.3f\n",
            s->gpu_test, s->gpu_phase, s->gpu_peak, s->gpu_busy, s->gpu_completed, s->gpu_shown, s->gpu_stale,
            s->completion_count, s->gpu_failed, s->gpu_gap / 1e6, s->gpu_quit ? (now_ns() - s->gpu_quit) / 1e6 : 0.0);
        free(s); return;
    }
    if (s->recovery) {
        assert(s->recovery_done && s->quit_at);
        assert(now_ns() - s->quit_at < 750000000);
        printf("rebuffer-window mode=%s cycles=%d presents=%d gap_ms=%.3f quit_ms=%.3f\n",
               s->recovery, s->recovery_cycles, s->presents, s->max_poll_gap / 1e6,
               (now_ns() - s->quit_at) / 1e6);
        free(s); return;
    }
    if (s->seek_eof) {
        assert(s->phase == 4 && s->presents == s->count && s->speed_updates == 2);
        puts("seek beyond video EOF released audio and preserved the paused picture");
        free(s); return;
    }
    if (s->retime) {
        assert(s->phase == 14 && s->presents == 72 && s->speed_updates == 14);
        assert(s->speed == 1.0 && !s->pitch);
        puts("retime kept pending frame, paused picture, queued video and EOF");
        free(s); return;
    }
    if (s->render_test) {
        if (s->render_rejection) {
            assert(s->phase == 0 && s->presents == 0);
        } else {
            assert(s->phase == 4 && s->deband == s->initial_deband && s->plan_updates == 3);
            printf("render-toggle presents=%d redraws=%d plans=%d peak=%.0f source=%d hdr=%u adaptive=%d\n",
                s->presents, s->redraws, s->plan_updates, s->tone.peak, s->peak_source, s->tone.hdr, s->hdr_adaptive);
        }
        free(s); return;
    }
    if (s->osd) {
        assert(s->osd_done);
        if (!strcmp(s->osd, "disabled") || !strcmp(s->osd, "messages-disabled"))
            assert(!s->shapes_uploads && !s->label_uploads && !s->text_uploads && !s->alpha_updates && !s->text_alpha_updates);
        else {
            assert(s->shapes_uploads > 0 && s->label_uploads > 0 && s->label_masks >= 2);
            if (!strcmp(s->osd, "paused") || !strcmp(s->osd, "hidden") || !strcmp(s->osd, "idle") || !strcmp(s->osd, "eof") || !strcmp(s->osd, "messages") || !strcmp(s->osd, "buttons"))
                assert(s->text_uploads > 0 && s->text_masks > 0);
            else assert(s->text_uploads == 0 && s->text_masks == 0);
        }
        printf("osd-window mode=%s presents=%d redraws=%d shapes=%d text=%d masks=%d drag_ms=%.3f\n",
               s->osd, s->presents, s->redraws, s->shapes_uploads, s->text_uploads, s->text_masks, s->drag_time / 1e6);
        free(s); return;
    }
    if (s->speed_bounds) {
        assert(s->phase == 6 && s->speed == 1.0 && !s->pitch);
        assert(s->speed_updates == 4 && s->presents == s->saved_presents);
        puts("wide speed bounds, paused stepping, pitch toggle and reset passed");
        free(s); return;
    }
    if (s->speed_controls) {
        assert(s->phase == 12 && s->speed == 1.0 && s->pitch == 1);
        assert(s->speed_updates == 7);
        assert(s->alpha == 0 && s->shapes_uploads == 0 && s->text_uploads > 0 && s->text_masks > 0);
        puts("speed controls, pitch toggle, paused preview, seek and reset passed");
        free(s); return;
    }
    if (s->responsive) {
        assert(s->quit_at && now_ns() - s->quit_at < 2000000000ULL);
        assert(s->startup_polls >= 10 && s->fullscreen);
        assert(s->shapes_uploads == 0 && s->text_masks > 0 && s->redraws > 0);
        if (s->target_stage == 4) assert(s->presents == 1 && s->redraws > 0);
        else assert(!s->presents);
        printf("responsive-window polls=%d gap_ms=%.3f quit_ms=%.3f stage=%d\n",
               s->startup_polls, s->max_poll_gap / 1e6, (now_ns() - s->quit_at) / 1e6, s->loading);
        free(s); return;
    }
    if (s->loading && !(s->no_subtitles && s->presents)) { free(s); return; }
    if (s->resume) { free(s); return; }
    if (s->diagnostics) {
        printf("diagnostics-window presents=%d redraws=%d attempts=%d\n", s->presents, s->redraws, s->attempts);
        free(s); return;
    }
    if (s->no_subtitles) {
        assert(s->delay_updates == 0 && s->phase == 9 && !s->active);
        puts("playback without subtitles passed");
    } else { assert(s->delay_updates > 0); }
    if (s->timing) {
        assert(s->phase == 10);
        puts("playback subtitle delay, paused redraw, reset, seek and resume passed");
    } else if (!s->no_subtitles) {
        assert(s->phase == 9);
        puts("playback subtitle pause, visibility, resize, seek and resume passed");
    }
    free(s);
}
int32_t bw_window_quality(BWWindow *s, BWQualityOptions q) {
    assert(s && q.output >= 0 && q.output <= 2);
    if (s->render_test) printf("renderer-settings strength=%.3f radius=%d grain=%.3f cubic=%d output=%d percentile=%.4f\n",
        q.strength, q.radius, q.grain, q.cubic, q.output, q.percentile);
    return 0;
}
int32_t bw_window_scaler(BWWindow *s, int32_t mode) {
    assert(mode == 0 || mode == 1 || mode == 2);
    s->configured = 1;
    puts(mode == 2 ? "scaler ewa-lanczossharp" : mode == 1 ? "scaler lanczos3" : "scaler bilinear");
    return 0;
}
int32_t bw_window_dither(BWWindow *s, int32_t mode) {
    assert(mode == 0 || mode == 1 || mode == 2);
    s->dither_configured = 1;
    puts(mode == 2 ? "dither blue-noise" : mode == 1 ? "dither ordered" : "dither none");
    return 0;
}
const char *bw_window_error(void) { return "fake window failure"; }
static int media_open, media_printed;
void bw_media_open(void) { assert(!media_open); media_open = 1; media_printed = getenv("BULGAWATCH_TEST_RESUME") != NULL; }
void bw_media_video(const char *title, double duration, int32_t previous, int32_t next) {
    assert(media_open && title);
    if (media_printed) printf("media video title=%s duration=%.1f previous=%d next=%d\n", title, duration, previous, next);
}
void bw_media_state(double position, double rate, int32_t playing) {
    assert(media_open && isfinite(position) && position >= 0 && rate >= 0 && (playing || !rate));
    if (media_printed) printf("media state position=%.1f rate=%.2f playing=%d\n", position, rate, playing);
}
BWEvent bw_media_poll(void) { assert(media_open); return (BWEvent){0}; }
void bw_media_close(void) { assert(media_open); media_open = 0; }
void bw_window_keep_awake(BWWindow *s, int32_t active) { assert(s && (active == 0 || active == 1)); }
void bw_window_hide_pointer(BWWindow *s) { assert(s); }
int32_t bw_window_fullscreen(BWWindow *s) { s->fullscreen = !s->fullscreen; return s->fullscreen; }
void bw_window_subtitle_delay(BWWindow *s, int64_t milliseconds) {
    if (!s->delay_updates) {
        assert(s->resume || milliseconds == s->initial_delay);
        printf("initial subtitle delay %lld ms\n", (long long)milliseconds);
    }
    assert(milliseconds >= -3600000 && milliseconds <= 3600000);
    s->delay = milliseconds;
    ++s->delay_updates;
}
void bw_window_menu(BWWindow *s, BWMenuState m) {
    static BWMenuState last; static int known;
    assert(s && m.track_count >= 0 && m.speed > 0);
    if (!s->resume || (known && !memcmp(&last, &m, sizeof m))) return;
    known = 1; last = m;
    printf("menu ready=%d paused=%d previous=%d next=%d pitch=%d audio=%d muted=%d stream=%d tracks=%d subtitles=%d visible=%d deband=%d lut=%d loop=%d speed=%.2f\n",
        m.ready, m.paused, m.previous, m.next, m.preserve_pitch, m.audio, m.muted, m.audio_stream, m.track_count,
        m.subtitles, m.subtitles_visible, m.deband, m.lut, m.loop, m.speed);
}
void bw_window_menu_track(BWWindow *s, int32_t position, int32_t index, const char *label) {
    assert(s && position >= 0 && label);
    if (s->resume) printf("menu track %d stream=%d label=%s\n", position, index, label);
}

static char open_group[4096], open_path[4096];
static const char *next_group;
static int open_paths(void) {
    if (!next_group) { next_group = getenv("BULGAWATCH_TEST_OPEN"); assert(next_group); }
    size_t length = strcspn(next_group, ";"); assert(length && length < sizeof open_group);
    memcpy(open_group, next_group, length); open_group[length] = 0;
    next_group += length + (next_group[length] != 0);
    int count = 1;
    for (const char *p = open_group; *p; ++p) count += *p == '|';
    return count;
}
const char *bw_window_opened(BWWindow *s, int32_t index) {
    assert(s && index >= 0);
    const char *p = open_group;
    while (index--) { p = strchr(p, '|'); if (!p) return NULL; ++p; }
    size_t length = strcspn(p, "|");
    memcpy(open_path, p, length); open_path[length] = 0;
    return open_path;
}
static BWTick ticker; static void *tick_context;
void bw_window_ticker(BWWindow *s, BWTick tick, void *context) { assert(s && !tick != !ticker); ticker = tick; tick_context = context; }
void bw_window_name(BWWindow *s, const char *name) {
    assert(s && name);
    if (s->resume) printf("window name=%s\n", name);
}
void bw_window_speed(BWWindow *s, double speed, int32_t preserve_pitch) {
    assert(speed >= 0.1 && speed <= 10.0);
    assert(preserve_pitch == 0 || preserve_pitch == 1);
    s->speed = speed; s->pitch = preserve_pitch; ++s->speed_updates;
    printf("playback-speed speed=%.6f pitch=%d\n", speed, preserve_pitch);
}
int32_t bw_window_capture(BWWindow *s, int32_t width, int32_t height) {
    assert(s && !s->capture.width == !!width);
    s->capture = (BWExtent){width, height};
    return 0;
}
int32_t bw_window_capture_save(BWWindow *s, const char *folder, const char *name) {
    assert(s->capture.width);
    printf("screenshot %dx%d ink=%d folder=%s name=%s\n", s->capture.width, s->capture.height, s->ink, folder, name);
    s->saved = 1;
    return 0;
}
void bw_window_recent(BWWindow *s, int32_t index, const char *path, int32_t percent) {
    assert(s && index >= 0 && percent >= 0 && percent <= 100);
    if (s->resume) printf("recent %d percent=%d path=%s\n", index, percent, path ? path : "");
}
static int covers;
int32_t bw_cover(const char *path, uint8_t *planes, const uint8_t *cover, int32_t cover_width, int32_t cover_height) {
    assert(path && *path);
    memset(planes, 90, (size_t)3 * BW_COVER_WIDTH * BW_COVER_HEIGHT);
    if (cover) {
        const uint8_t *p = cover + 4 * ((size_t)cover_height / 2 * cover_width + cover_width / 2);
        printf("art %dx%d %d %d %d\n", cover_width, cover_height, p[0], p[1], p[2]);
    }
    printf("cover %s\n", path); covers = 1;
    return 0;
}
BWExtent bw_window_extent(BWWindow *s, double aspect) {
    assert(aspect > 1.7 && aspect < 1.8);
    if (s && s->capture.width) return s->capture;
    return s && s->resized ? (BWExtent){320,180} : (BWExtent){640,360};
}
int32_t bw_window_overlay(BWWindow *s, const BWOverlayImage *images, int32_t count,
                          int32_t width, int32_t height) {
    s->active = 0; s->ink = 0; s->ink_top = -1;
    s->canvas_width = width;
    for (int i = 0; i < count; ++i) {
        const BWOverlayImage *p = &images[i];
        assert(p->mask && p->width > 0 && p->height > 0 && p->stride >= p->width);
        assert(p->x >= 0 && p->y >= 0 && p->x + p->width <= width && p->y + p->height <= height);
        for (int y = 0; y < p->height; ++y)
            for (int x = 0; x < p->width; ++x)
                if (p->mask[(size_t)y * p->stride + x] && (p->color & 255) < 255) {
                    s->active = 1; ++s->ink;
                    if (s->ink_top < 0 || p->y + y < s->ink_top) s->ink_top = p->y + y;
                }
    }
    return 0;
}
int32_t bw_window_frame_limit(BWWindow *s, int32_t limit) { if (limit < 1 || limit > 2) return BW_FAILED; s->frame_limit = limit; return 0; }
void bw_window_display_feedback(BWWindow *s, int32_t enabled) { (void)s; (void)enabled; }
int32_t bw_window_pending(BWWindow *s) { return s->completion_count; }
void bw_window_frame_timing(BWWindow *s, double pts, int64_t generation, double speed, int32_t paused) {
    s->frame_timing = (BWPresentation){.pts = pts, .generation = generation, .speed = speed, .paused = paused};
}
void bw_window_invalidate(BWWindow *s, int32_t clear_video) {
    (void)clear_video;
    for (int i = 0; i < s->completion_count; ++i) s->completions[(s->completion_head + i) % 2].displayed = 0;
}
BWPresentation bw_window_complete(BWWindow *s) {
    if (!s->completion_count) return (BWPresentation){0};
    if (s->gpu_test && now_ns() < s->completion_due[s->completion_head]) return (BWPresentation){0};
    BWPresentation result = s->completions[s->completion_head];
    s->completion_head = (s->completion_head + 1) % 2; --s->completion_count;
    result.time = real_ns() / 1e9;
    if (s->gpu_test) {
        ++s->gpu_completed;
        if (s->gpu_started && !strcmp(s->gpu_test, "error-paused")) {
            ++s->gpu_failed; result.kind = BW_PRESENT_FAILED; result.displayed = 0;
        } else if (result.displayed) ++s->gpu_shown; else ++s->gpu_stale;
    }
    return result;
}
static void completed(BWWindow *s, int kind) {
    assert(s->completion_count < 2);
    BWPresentation result = kind == BW_PRESENT_VIDEO ? s->frame_timing : (BWPresentation){0};
    result.kind = kind; result.displayed = 1;
    int index = (s->completion_head + s->completion_count++) % 2;
    s->completions[index] = result;
    if (s->gpu_test) {
        if (s->presents >= 4 && !s->gpu_started) s->gpu_started = now_ns();
        s->completion_due[index] = s->gpu_started ? s->gpu_started + 800000000 : 0;
        if (s->completion_count > s->gpu_peak) s->gpu_peak = s->completion_count;
    }
}
int32_t bw_window_ready(BWWindow *s) {
    if (s->gpu_test && s->completion_count >= s->frame_limit) { ++s->gpu_busy; return 1; }
    if (s->recovery && !strcmp(s->recovery, "drawable") && s->presents >= 8) {
        if (!s->stage_started) s->stage_started = now_ns();
        if (now_ns() - s->stage_started < 1400000000) return 1;
    }
    if (s->diagnostics == 9 && ++s->ready_attempts <= 5) { ++s->attempts; return 1; }
    return 0;
}
int32_t bw_window_takes_surfaces(BWWindow *s) { (void)s; return 0; }
int32_t bw_window_present(BWWindow *s, const BWVideoFrame *frame) {
    if (s->gpu_test && s->completion_count >= s->frame_limit) { ++s->gpu_busy; return 1; }
    assert(s->configured && s->dither_configured);
    assert((frame->color.width == s->expected_frame.width && frame->color.height == s->expected_frame.height) ||
           (covers && frame->color.gbr && frame->color.width == BW_COVER_WIDTH && frame->color.height == BW_COVER_HEIGHT));
    if (!s->format_reported) {
        printf("video sample mask %u\n", frame->color.sample_mask);
        s->format_reported = 1;
    }
    ++s->attempts;
    if (s->recovery && !strcmp(s->recovery, "render") && s->attempts == 8) {
        struct timespec delay = {1, 400000000}; nanosleep(&delay, NULL);
    }
    if (s->retime && !s->presents) {
        if (s->attempts == 1) s->retained_y = frame->planes[0];
        assert(frame->planes[0] == s->retained_y);
        if (s->phase < 4) return 1;
    }
    if (s->diagnostics == 5 && s->attempts <= 6) {
        if (s->attempts == 1) s->retained_y = frame->planes[0];
        assert(frame->planes[0] == s->retained_y);
        if (s->attempts <= 5) return 1;
    }
    if (((s->diagnostics == 6 || s->diagnostics == 8) && s->attempts == 1) || s->diagnostics == 7) return 1;
    // The speed fixture has 24 fps and a cue at media seconds 1..2. Keep clear
    // of cue boundaries so sub-millisecond scheduling jitter cannot flip it.
    if (s->speed_subtitles) {
        if (s->presents >= 26 && s->presents <= 45) assert(s->active);
        if (s->presents <= 20 || s->presents >= 50) assert(!s->active);
    }
    if (s->diagnostics == 4 && s->attempts == 3) return BW_FAILED;
    if (s->diagnostics == 3 && s->attempts == 4) {
        struct timespec delay = {0, 250000000}; nanosleep(&delay, NULL);
    }
    ++s->presents;
    s->presented = 1; s->last_present = now_ns();
    completed(s, BW_PRESENT_VIDEO);
    return 0;
}
int32_t bw_window_redraw(BWWindow *s) {
    if (s->gpu_test && s->completion_count >= s->frame_limit) { ++s->gpu_busy; return 1; }
    if (s->defer_redraw && ++s->redraw_attempts <= 3) return 1;
    s->redrawn = 1; ++s->redraws;
    completed(s, BW_PRESENT_REDRAW);
    if (!s->first_redraw) s->first_redraw = now_ns();
    return 0;
}
static int32_t poll_diagnostics(BWWindow *s) {
    if (s->diagnostics == 6 && s->attempts == 1 && !s->phase) {
        s->phase = 1; return BW_EVENT_BACK;
    }
    if (s->diagnostics == 7 && s->attempts >= 20) return BW_EVENT_QUIT;
    if (s->diagnostics == 8 && s->attempts == 1 && !s->phase) {
        s->phase = 1; return BW_EVENT_PAUSE;
    }
    if (s->diagnostics != 2) {
        // OSD can redraw before EOF; use the last actual video presentation.
        if (s->last_present && now_ns() - s->last_present > 150000000) return BW_EVENT_QUIT;
        return BW_EVENT_NONE;
    }
    if (s->phase == 0 && s->presented) {
        s->phase = 1; s->redrawn = 0; return BW_EVENT_PAUSE;
    }
    if (s->phase == 1 && s->redrawn) {
        if (now_ns() - s->first_redraw < 150000000) return BW_EVENT_NONE;
        s->phase = 2; s->presented = 0; s->count = 1; return BW_EVENT_FORWARD;
    }
    if (s->phase == 2 && s->presented) {
        s->presented = 0;
        if (s->count++ < 20) return (s->count & 1) ? BW_EVENT_FORWARD : BW_EVENT_BACK;
        s->phase = 3; s->count = s->presents; return BW_EVENT_PAUSE;
    }
    if (s->phase == 3 && s->presents >= s->count + 3) return BW_EVENT_QUIT;
    return BW_EVENT_NONE;
}
static int32_t poll_timing(BWWindow *s) {
    switch (s->phase) {
    case 0:
        if (s->presented && s->active) { s->phase = 1; s->redrawn = 0; return BW_EVENT_PAUSE; }
        break;
    case 1:
        if (!s->redrawn) break;
        if (s->count++ < 20) { s->redrawn = 0; return BW_EVENT_SUB_LATER; }
        assert(!s->active && s->delay == s->initial_delay + 2000);
        s->phase = 2; s->count = 0;
        break;
    case 2:
        if (!s->redrawn) break;
        if (s->count++ < 20) { s->redrawn = 0; return BW_EVENT_SUB_EARLIER; }
        assert(s->active && s->delay == s->initial_delay);
        s->phase = 3;
        break;
    case 3:
        s->phase = 4; s->redrawn = 0; return BW_EVENT_SUB_LATER;
    case 4:
        if (!s->redrawn) break;
        assert(s->delay == s->initial_delay + 100);
        s->phase = 5; s->count = 0; s->redrawn = 0; return BW_EVENT_SUB_RESET;
    case 5:
        if (!s->redrawn) break;
        assert(s->delay == s->count * 100);
        if (s->count++ < 5) { s->redrawn = 0; return BW_EVENT_SUB_LATER; }
        s->phase = 6;
        break;
    case 6:
        assert(s->delay == 500);
        s->phase = 7; s->presented = 0; return BW_EVENT_FORWARD;
    case 7:
        if (s->presented) {
            assert(s->active && s->delay == 500);
            s->phase = 8; s->presented = 0; return BW_EVENT_BACK;
        }
        break;
    case 8:
        if (s->presented) {
            assert(!s->active && s->delay == 500);
            s->phase = 9; s->presented = 0; return BW_EVENT_PAUSE;
        }
        break;
    case 9:
        if (s->presented && s->active) { assert(s->delay == 500); s->phase = 10; return BW_EVENT_QUIT; }
        break;
    }
    return BW_EVENT_NONE;
}
static int32_t poll_speed_bounds(BWWindow *s) {
    if (s->loading) return BW_EVENT_NONE;
    int low = !strcmp(s->speed_bounds, "low");
    switch (s->phase) {
    case 0:
        if (!s->presents) break;
        s->saved_presents = s->presents; s->redrawn = 0;
        s->phase = 1; return BW_EVENT_PAUSE;
    case 1:
        if (!s->redrawn) break;
        assert(s->speed == (low ? .1 : 10.0));
        s->phase = 2; return low ? BW_EVENT_SPEED_DOWN : BW_EVENT_SPEED_UP;
    case 2:
        assert(s->speed_updates == 1);
        s->redrawn = 0; s->phase = 3; return low ? BW_EVENT_SPEED_UP : BW_EVENT_SPEED_DOWN;
    case 3:
        if (!s->redrawn) break;
        assert(fabs(s->speed - (low ? .2 : 9.9)) < 1e-9);
        s->redrawn = 0; s->phase = 4; return BW_EVENT_PITCH;
    case 4:
        if (!s->redrawn) break;
        assert(!s->pitch);
        s->redrawn = 0; s->phase = 5; return BW_EVENT_SPEED_RESET;
    case 5:
        if (!s->redrawn) break;
        s->phase = 6; return BW_EVENT_QUIT;
    }
    return BW_EVENT_NONE;
}
static int32_t poll_speed(BWWindow *s) {
    if (s->phase == 5 && !s->sent_pause) {
        s->sent_pause = 1; return BW_EVENT_SPEED_UP;
    }
    if (s->loading) return BW_EVENT_NONE;
    switch (s->phase) {
    case 0:
        if (s->presents < 6) break;
        s->count = s->presents; s->phase = 1; return BW_EVENT_SPEED_UP;
    case 1:
        if (s->presents < s->count + 6) break;
        assert(s->speed > 1.29 && s->speed < 1.31 && s->pitch);
        s->count = s->presents; s->phase = 2; return BW_EVENT_PITCH;
    case 2:
        if (s->presents < s->count + 6) break;
        assert(!s->pitch);
        s->redrawn = 0; s->phase = 3; return BW_EVENT_PAUSE;
    case 3:
        if (!s->redrawn) break;
        s->redrawn = 0; s->count = s->presents; s->phase = 4; return BW_EVENT_SPEED_DOWN;
    case 4:
        if (!s->redrawn) break;
        assert(s->presents == s->count && s->speed > 1.19 && s->speed < 1.21);
        s->count = s->presents; s->phase = 5; return BW_EVENT_FORWARD;
    case 5:
        if (s->presents == s->count) break;
        assert(s->presents == s->count + 1 && !s->pitch);
        s->count = s->presents; s->phase = 6; return BW_EVENT_BACK;
    case 6:
        if (s->presents == s->count) break;
        s->redrawn = 0; s->count = s->presents; s->phase = 7; return BW_EVENT_SPEED_RESET;
    case 7:
        if (!s->redrawn) break;
        assert(s->presents == s->count && s->speed == 1.0 && !s->pitch);
        s->redrawn = 0; s->count = s->presents; s->phase = 8; return BW_EVENT_PITCH;
    case 8:
        if (!s->redrawn) break;
        assert(s->presents == s->count && s->pitch);
        s->count = s->presents; s->redrawn = 0; s->phase = 9;
        return BW_EVENT_SPEED_RESET;
    case 9:
        if (!s->redrawn) break;
        assert(s->presents == s->count);
        s->phase = 10; return BW_EVENT_PAUSE;
    case 10:
        if (s->presents < s->count + 6) break;
        s->phase = 12; return BW_EVENT_QUIT;
    }
    return BW_EVENT_NONE;
}
static int32_t poll_retime(BWWindow *s) {
    // Do not wait for audio loading between rapid commands. The fake audio
    // reset is deliberately slow so an older snapshot remains observable.
    switch (s->phase) {
    case 0:
        if (!s->attempts) break;
        s->phase = 1; return BW_EVENT_SPEED_UP;
    case 1: s->phase = 2; return BW_EVENT_PITCH;
    case 2: s->phase = 3; return BW_EVENT_SPEED_DOWN;
    case 3: s->phase = 4; return BW_EVENT_PITCH;
    case 4:
        if (s->presents < 12) break;
        s->redrawn = 0; s->phase = 5; return BW_EVENT_PAUSE;
    case 5:
        if (!s->redrawn) break;
        s->count = s->presents; s->osd_time = now_ns();
        s->phase = 6; return BW_EVENT_SPEED_DOWN;
    case 6:
        assert(s->presents == s->count);
        if (now_ns() - s->osd_time < 150000000) break;
        s->phase = 7; return BW_EVENT_PITCH;
    case 7: s->phase = 8; return BW_EVENT_SPEED_UP;
    case 8:
        assert(s->presents == s->count);
        if (s->loading || now_ns() - s->osd_time < 300000000) break;
        s->count = 0; s->phase = 9; return BW_EVENT_PAUSE;
    case 9:
        if (s->presents < 36) break;
        if (s->count++ == 0) return BW_EVENT_SPEED_UP;
        if (s->count == 3) s->phase = 10;
        return BW_EVENT_PITCH;
    case 10:
        if (s->presents < 48) break;
        s->phase = 11; return BW_EVENT_PITCH;
    case 11:
        if (s->presents < 72 || now_ns() - s->last_present < 200000000) break;
        s->osd_time = now_ns(); s->phase = 12; return BW_EVENT_SPEED_RESET;
    case 12:
        assert(s->presents == 72);
        if (s->loading || now_ns() - s->osd_time < 150000000) break;
        s->osd_time = now_ns(); s->phase = 13; return BW_EVENT_PITCH;
    case 13:
        assert(s->presents == 72);
        if (s->loading || now_ns() - s->osd_time < 150000000) break;
        s->phase = 14; return BW_EVENT_QUIT;
    }
    return BW_EVENT_NONE;
}
static int32_t poll_seek_eof(BWWindow *s) {
    uint64_t now = now_ns();
    switch (s->phase) {
    case 0:
        if (s->presents < 3) break;
        s->count = s->presents; s->osd_time = now;
        s->phase = 1; return BW_EVENT_FORWARD;
    case 1:
        assert(s->presents == s->count);
        if (s->loading || now - s->osd_time < 1300000000) break;
        s->osd_time = now; s->phase = 2; return BW_EVENT_SPEED_UP;
    case 2:
        assert(s->presents == s->count);
        if (s->loading || now - s->osd_time < 1000000000) break;
        s->osd_time = now; s->phase = 3; return BW_EVENT_PAUSE;
    case 3:
        assert(s->presents == s->count);
        if (now - s->osd_time < 150000000) break;
        s->phase = 4; return BW_EVENT_QUIT;
    }
    return BW_EVENT_NONE;
}
static int32_t poll_recovery(BWWindow *s) {
    const uint64_t now = now_ns();
    if (s->last_poll && now - s->last_poll > s->max_poll_gap) s->max_poll_gap = now - s->last_poll;
    s->last_poll = now;
    if (!strcmp(s->recovery, "render") || !strcmp(s->recovery, "drawable") || !strcmp(s->recovery, "video-only")) {
        if (s->presents >= 50) s->recovery_done = 1;
    } else if (s->recovery_cycles) {
        if (!strcmp(s->recovery, "quit")) s->recovery_done = 1;
        if (!s->phase) {
            s->phase = 1; s->count = s->presents; s->stage_started = now;
            if (!strcmp(s->recovery, "pause")) return BW_EVENT_PAUSE;
            if (!strcmp(s->recovery, "speed")) return BW_EVENT_SPEED_UP;
            if (!strcmp(s->recovery, "seek")) return BW_EVENT_FORWARD;
        }
        if (!strcmp(s->recovery, "pause") && s->phase == 1) {
            assert(s->count == s->presents);
            if (now - s->stage_started < 400000000) return BW_EVENT_NONE;
            s->phase = 2; return BW_EVENT_PAUSE;
        }
        if (!strcmp(s->recovery, "speed") && s->phase == 1) {
            s->phase = 2; return BW_EVENT_PITCH;
        }
        if (!s->loading) {
            if (!strcmp(s->recovery, "eof")) {
                if (now - s->osd_time >= 600000000) s->recovery_done = 1;
            } else if (s->presents >= s->saved_presents + 12 &&
                       ((strcmp(s->recovery, "steady") && strcmp(s->recovery, "start")) || s->recovery_cycles >= 2)) s->recovery_done = 1;
        }
    }
    if (s->recovery_done) { s->quit_at = now; return BW_EVENT_QUIT; }
    return BW_EVENT_NONE;
}
int32_t bw_window_poll(BWWindow *s, double timeout) {
    if (timeout > 0) { struct timespec delay = {0, 2000000}; nanosleep(&delay, NULL); }
    if (s->recovery) return poll_recovery(s);
    if (s->responsive) {
        const uint64_t now = now_ns();
        if (s->last_poll && now - s->last_poll > s->max_poll_gap) s->max_poll_gap = now - s->last_poll;
        s->last_poll = now; ++s->startup_polls;
        if (!s->fullscreen) return BW_EVENT_FULLSCREEN;
        if (s->target_stage == 4) {
            if (!s->sent_pause) { s->sent_pause = 1; return BW_EVENT_PAUSE; }
            if (s->presents == 1 && now - s->last_present >= 200000000) { s->quit_at = now; return BW_EVENT_QUIT; }
        } else if (s->target_stage == 3 && s->loading == 3 && ++s->stage_polls >= 10) {
            s->quit_at = now; return BW_EVENT_QUIT;
        } else if (s->target_stage != 3 && s->stage_started && now - s->stage_started >= 300000000) {
            s->quit_at = now; return BW_EVENT_QUIT;
        }
        return BW_EVENT_NONE;
    }
    if (s->render_test) {
        if (s->phase == 0 && s->presents >= 2) {
            s->phase = 1; s->saved_presents = s->presents; s->saved_redraws = s->redraws;
            s->initial_deband = s->deband; return BW_EVENT_PAUSE;
        }
        if (s->phase == 1 && s->redraws > s->saved_redraws) {
            s->phase = 2; s->saved_redraws = s->redraws; return BW_EVENT_DEBAND;
        }
        if (s->phase == 2 && s->redraws > s->saved_redraws) {
            assert(s->presents == s->saved_presents && s->deband != s->initial_deband);
            assert(s->text_alpha == 1 && s->text_masks > 0 && s->alpha == 0);
            s->phase = 3; s->saved_redraws = s->redraws; return BW_EVENT_DEBAND;
        }
        if (s->phase == 3 && s->redraws > s->saved_redraws) {
            assert(s->presents == s->saved_presents && s->deband == s->initial_deband);
            s->phase = 4; return BW_EVENT_QUIT;
        }
        return BW_EVENT_NONE;
    }
    if (s->seek_eof) return poll_seek_eof(s);
    if (s->retime) return poll_retime(s);
    if (s->speed_bounds) return poll_speed_bounds(s);
    if (s->speed_controls) return poll_speed(s);
    if (s->diagnostics) return poll_diagnostics(s);
    if (s->no_subtitles && s->presented) {
        assert(!s->active);
        s->phase = 9; return BW_EVENT_QUIT;
    }
    if (s->timing) return poll_timing(s);
    switch (s->phase) {
    case 0:
        if (s->presented && s->active) { s->phase = 1; s->redrawn = 0; return BW_EVENT_PAUSE; }
        break;
    case 1:
        if (s->redrawn && s->active) { s->phase = 2; s->redrawn = 0; return BW_EVENT_SUBTITLES; }
        break;
    case 2:
        if (s->redrawn && !s->active) { s->phase = 3; s->redrawn = 0; return BW_EVENT_SUBTITLES; }
        break;
    case 3:
        if (s->redrawn && s->active) { s->phase = 4; s->resized = 1; s->redrawn = 0; }
        break;
    case 4:
        if (s->redrawn && s->active && s->canvas_width == 320) {
            s->phase = 5; s->presented = 0; return BW_EVENT_FORWARD;
        }
        break;
    case 5:
        if (s->presented && s->active) { s->phase = 6; s->presented = 0; return BW_EVENT_BACK; }
        break;
    case 6:
        if (s->presented && !s->active) { s->phase = 7; s->presented = 0; return BW_EVENT_PAUSE; }
        break;
    case 7:
        if (s->presented && !s->active) s->phase = 8;
        break;
    case 8:
        if (s->presented && s->active) { s->phase = 9; return BW_EVENT_QUIT; }
        break;
    }
    return BW_EVENT_NONE;
}

BWWindowMetrics bw_window_metrics(BWWindow *s) {
    return s && s->resized ? (BWWindowMetrics){320,180,1,320,180} : (BWWindowMetrics){960,540,1,960,540};
}
static BWEvent pointer(int kind, double x, double y) { return (BWEvent){kind,x,y}; }

static BWEvent play_button(int kind) { return pointer(kind, 32, 510); }
static BWEvent timeline(int kind, double fraction) { return pointer(kind, 24 + 912 * fraction, 478); }
static BWEvent osd_finish(BWWindow *s) { s->osd_done = 1; return pointer(BW_EVENT_QUIT,0,0); }
static BWEvent poll_messages(BWWindow *s, uint64_t now) {
    const int enabled = strcmp(s->osd, "messages-disabled") != 0;
    switch (s->phase) {
    case 0:
        assert(s->alpha == 0 && s->text_alpha == 0 && !s->text_uploads && !s->shapes_uploads && !s->label_uploads);
        s->phase = 1; return pointer(BW_EVENT_PAUSE,0,0);
    case 1:
        assert(s->alpha == 0 && s->text_alpha == enabled);
        s->saved_presents = s->presents; s->saved_redraws = s->redraws;
        s->phase = 2; return pointer(BW_EVENT_SPEED_UP,0,0);
    case 2:
        if (s->redraws == s->saved_redraws || s->loading) break;
        assert(s->presents == s->saved_presents);
        assert(fabs(s->speed - 1.1) < 0.001 && s->text_alpha == enabled && s->alpha == 0);
        s->saved_redraws = s->redraws; s->phase = 3; return pointer(BW_EVENT_PITCH,0,0);
    case 3:
        if (s->redraws == s->saved_redraws || s->loading) break;
        assert(s->presents == s->saved_presents);
        assert(!s->pitch && s->text_alpha == enabled && s->alpha == 0);
        s->phase = 4; return pointer(BW_EVENT_MUTE,0,0);
    case 4: s->phase = 5; return pointer(BW_EVENT_VOLUME_DOWN,0,0);
    case 5: s->phase = 6; return pointer(BW_EVENT_SUBTITLES,0,0);
    case 6: s->phase = 7; return pointer(BW_EVENT_FULLSCREEN,0,0);
    case 7:
        assert(s->fullscreen && s->text_alpha == enabled);
        s->phase = 8; return pointer(BW_EVENT_FULLSCREEN,0,0);
    case 8:
        assert(!s->fullscreen && s->alpha == 0 && s->text_alpha == enabled);
        if (enabled) assert(s->text_uploads >= 8 && s->text_masks > 0);
        s->phase = 9; return play_button(BW_EVENT_POINTER_MOVE);
    case 9:
        assert(s->alpha == enabled && s->text_alpha == enabled && (s->label_uploads > 0) == enabled);
        s->osd_time = now; s->shown_at = real_ns(); s->phase = 10; return pointer(BW_EVENT_POINTER_LEAVE,0,0);
    case 10:
        assert(s->alpha == 0);
        if (now - s->osd_time < 100000000) { if (real_ns() - s->shown_at < 100000000) assert(s->text_alpha == enabled); break; }
        if (now - s->osd_time < 2300000000ULL) break;
        assert(s->text_alpha == 0);
        s->saved_presents = s->presents; s->saved_redraws = s->redraws; s->saved_text = s->text_uploads; s->saved_labels = s->label_uploads;
        s->osd_time = now; s->phase = 11; break;
    case 11:
        if (now - s->osd_time < 350000000) break;
        assert(s->presents == s->saved_presents && s->redraws == s->saved_redraws && s->text_uploads == s->saved_text && s->label_uploads == s->saved_labels);
        s->phase = 12; return play_button(BW_EVENT_POINTER_MOVE);
    case 12:
        assert(s->alpha == enabled && s->text_alpha == 0);
        return osd_finish(s);
    }
    return pointer(BW_EVENT_NONE,0,0);
}

static BWEvent poll_buttons(BWWindow *s, uint64_t now) {
    static const double centers[] = {842, 888, 928};
    if (s->phase % 2 == 0 && s->phase < 6) {
        s->saved_text = s->text_uploads;
        return pointer(BW_EVENT_POINTER_DOWN, centers[s->phase++ / 2], 510);
    }
    if (s->phase < 6) {
        s->osd_time = now;
        BWEvent up = pointer(BW_EVENT_POINTER_UP, centers[s->phase / 2], 510);
        s->phase += 5; return up;
    }
    if (now - s->osd_time < 150000000 || s->loading) return pointer(BW_EVENT_NONE,0,0);
    assert(s->text_uploads > s->saved_text && s->alpha == 1 && s->text_alpha == 1);
    assert(fabs(s->speed - 1.25) < 0.001 && s->pitch);
    assert(s->fullscreen == (s->phase == 10));
    if (s->phase == 10) return osd_finish(s);
    s->phase -= 4; return pointer(BW_EVENT_NONE,0,0);
}
static BWEvent poll_osd(BWWindow *s) {
    uint64_t now = now_ns();
    if (s->presents < 5 && !s->phase) return pointer(BW_EVENT_NONE,0,0);
    if (!strncmp(s->osd, "messages", 8)) return poll_messages(s, now);
    if (!strcmp(s->osd, "buttons")) return poll_buttons(s, now);
    if (!strcmp(s->osd, "hidden")) {
        switch (s->phase) {
        case 0:
            assert(s->alpha == 0 && !s->shapes_uploads && !s->label_uploads);
            s->phase = 1; s->osd_time = now;
            return play_button(BW_EVENT_POINTER_MOVE);
        case 1:
            if (now - s->osd_time < 100000000) break;
            assert(s->alpha == 1); s->phase = 2; s->osd_time = now;
            return pointer(BW_EVENT_PAUSE,0,0);
        case 2:
            if (now - s->osd_time < 2300000000ULL) break;
            assert(s->alpha == 0);
            s->phase = 3; s->osd_time = now;
            return pointer(BW_EVENT_POINTER_MOVE,400,200);
        case 3:
            if (now - s->osd_time < 100000000) break;
            assert(s->alpha == 1); s->phase = 4;
            return pointer(BW_EVENT_POINTER_LEAVE,0,0);
        case 4:
            assert(s->alpha == 0); s->phase = 5; s->osd_time = now;
            return pointer(BW_EVENT_OSD,0,0);
        case 5:
            if (now - s->osd_time < 100000000) break;
            assert(s->alpha == 0); return osd_finish(s);
        }
        return pointer(BW_EVENT_NONE,0,0);
    }
    if (!strcmp(s->osd, "idle")) {
        if (!s->phase) { s->phase = 1; return play_button(BW_EVENT_POINTER_MOVE); }
        if (s->phase == 1) { s->phase = 2; s->osd_time = now; return pointer(BW_EVENT_PAUSE,0,0); }
        if (s->phase == 2 && now - s->osd_time > 2300000000ULL) {
            s->phase = 3; s->osd_time = now; s->saved_presents = s->presents;
            s->saved_redraws = s->redraws; s->saved_text = s->text_uploads; s->saved_labels = s->label_uploads;
        }
        if (s->phase == 3 && now - s->osd_time > 350000000) {
            assert(s->alpha == 0 && s->presents == s->saved_presents);
            assert(s->redraws == s->saved_redraws && s->text_uploads == s->saved_text && s->label_uploads == s->saved_labels);
            return osd_finish(s);
        }
        return pointer(BW_EVENT_NONE,0,0);
    }
    if (!strcmp(s->osd, "eof")) {
        if (!s->phase && now - s->last_present > 1000000000) {
            assert(s->alpha == 0); s->saved_presents = s->presents; s->phase = 1;
            return play_button(BW_EVENT_POINTER_DOWN);
        }
        if (s->phase == 1) { s->phase = 2; return play_button(BW_EVENT_POINTER_UP); }
        if (s->phase == 2 && s->presents > s->saved_presents + 3) return osd_finish(s);
        return pointer(BW_EVENT_NONE,0,0);
    }
    if (!strcmp(s->osd, "paused") && s->phase == 0) {
        s->phase = 1; s->osd_time = now; return pointer(BW_EVENT_PAUSE,0,0);
    }
    if (s->phase <= 1) {
        if (s->phase == 1 && now - s->osd_time < 100000000) return pointer(BW_EVENT_NONE,0,0);
        s->saved_presents = s->presents; s->phase = 2; s->drag_started = real_ns();
        return timeline(BW_EVENT_POINTER_DOWN, .2);
    }
    if (s->phase == 2) { s->phase = 3; return timeline(BW_EVENT_POINTER_DRAG, .8); }
    if (s->phase == 3) {
        s->phase = 4; s->osd_time = now; s->drag_time = real_ns() - s->drag_started;
        if (!strcmp(s->osd, "cancel")) return pointer(BW_EVENT_POINTER_CANCEL,0,0);
        if (!strcmp(s->osd, "leave")) return pointer(BW_EVENT_POINTER_LEAVE,0,0);
        if (!strcmp(s->osd, "resize")) { s->resized = 1; return pointer(BW_EVENT_METRICS,0,0); }
        return timeline(BW_EVENT_POINTER_UP, .4);
    }
    if (s->phase == 4) {
        if (!strcmp(s->osd, "paused")) {
            if (now - s->osd_time < 400000000) return pointer(BW_EVENT_NONE,0,0);
            assert(s->presents >= s->saved_presents + 1 && s->presents <= s->saved_presents + 2);
            s->saved_presents = s->presents; s->phase = 5; s->osd_time = now;
        } else if (s->presents >= s->saved_presents + 6) {
            if (!strcmp(s->osd, "leave") || !strcmp(s->osd, "cancel") || !strcmp(s->osd, "resize")) assert(s->alpha == 0);
            return osd_finish(s);
        }
    }
    if (s->phase == 5 && now - s->osd_time > 250000000) {
        assert(s->presents == s->saved_presents && s->alpha == 1);
        return osd_finish(s);
    }
    return pointer(BW_EVENT_NONE,0,0);
}
static BWEvent poll_gpu(BWWindow *s) {
    uint64_t now = now_ns();
    if (s->gpu_last_poll && now - s->gpu_last_poll > s->gpu_gap) s->gpu_gap = now - s->gpu_last_poll;
    s->gpu_last_poll = now;
    if (s->gpu_started) {
        if (!s->gpu_phase && s->completion_count == 2) {
            s->gpu_phase = 1;
            if (!strcmp(s->gpu_test, "quit")) { s->gpu_quit = now; return (BWEvent){BW_EVENT_QUIT,0,0}; }
            if (!strcmp(s->gpu_test, "seek")) return (BWEvent){BW_EVENT_FORWARD,0,0};
            if (!strcmp(s->gpu_test, "resize")) return (BWEvent){BW_EVENT_METRICS,0,0};
            if (strcmp(s->gpu_test, "eof")) return (BWEvent){BW_EVENT_PAUSE,0,0};
        }
        if (!strcmp(s->gpu_test, "controls") && s->gpu_phase > 0 && s->gpu_phase < 5) {
            const int events[] = {BW_EVENT_SPEED_UP,BW_EVENT_PITCH,BW_EVENT_FORWARD,BW_EVENT_PAUSE};
            return (BWEvent){events[s->gpu_phase++ - 1],0,0};
        }
        if (now - s->gpu_started > 1200000000 && !s->completion_count) {
            s->gpu_quit = now; return (BWEvent){BW_EVENT_QUIT,0,0};
        }
        assert(now - s->gpu_started < 4000000000);
    }
    struct timespec delay = {0, 2000000}; nanosleep(&delay, NULL);
    return (BWEvent){0};
}

static BWEvent poll_shader_controls(BWWindow *s) {
    int paused = strcmp(s->shader_controls,"playing") && strcmp(s->shader_controls,"pending-quit");
    int enabled = strcmp(s->shader_controls,"disabled") != 0;
    switch (s->phase) {
    case 0:
        if (s->presents < 3 || s->loading) break;
        s->phase=1; return pointer(paused ? BW_EVENT_PAUSE : BW_EVENT_NONE,0,0);
    case 1:
        s->saved_presents=s->presents; s->control_draws=s->redraws+s->presents;
        s->phase=2; return pointer(BW_EVENT_SHADER_TOGGLE,0,0);
    case 2:
        if (s->redraws+s->presents==s->control_draws) break;
        assert(s->shader_toggles==1 && (!s->shader_count || !s->shader_on));
        assert(s->text_alpha==enabled);
        s->control_draws=s->redraws+s->presents; s->phase=3; return pointer(BW_EVENT_SHADER_TOGGLE,0,0);
    case 3:
        if (s->redraws+s->presents==s->control_draws) break;
        assert(s->shader_toggles==2 && s->shader_on);
        s->phase=4; return pointer(BW_EVENT_SHADER_RELOAD,0,0);
    case 4:
        if (!s->shader_count || !strcmp(s->shader_controls,"pending-quit")) { s->phase=9; return pointer(BW_EVENT_QUIT,0,0); }
        assert(s->shader_pending && s->shader_requests==1);
        s->phase=5; return pointer(BW_EVENT_SHADER_RELOAD,0,0);
    case 5:
        if (s->shader_results<1) break;
        assert(s->shader_duplicates==1 && !s->shader_failures && s->shader_on);
        s->phase=6; return pointer(BW_EVENT_SHADER_RELOAD,0,0);
    case 6:
        if (s->shader_results<2) break;
        assert(s->shader_failures==1 && s->shader_on && s->text_alpha==enabled);
        if (paused) assert(s->presents==s->saved_presents);
        s->saved_presents=s->presents; s->phase=7;
        return pointer(paused ? BW_EVENT_PAUSE : BW_EVENT_NONE,0,0);
    case 7:
        if (s->presents < s->saved_presents+2) break;
        s->phase=9; return pointer(BW_EVENT_QUIT,0,0);
    }
    return pointer(BW_EVENT_NONE,0,0);
}
static BWEvent poll_lut_controls(BWWindow *s) {
    int paused=strcmp(s->lut_controls,"playing")!=0;
    if (s->phase==0) {
        if (s->presents<3 || s->loading) return pointer(BW_EVENT_NONE,0,0);
        s->phase=1; return pointer(paused ? BW_EVENT_PAUSE : BW_EVENT_NONE,0,0);
    }
    if (s->phase==1) {
        s->saved_presents=s->presents; s->control_draws=s->redraws+s->presents; s->phase=2;
        s->lut_expected_on=1; s->lut_expected_strength=.5f;
    } else if (s->phase==2) {
        if (s->redraws+s->presents==s->control_draws) return pointer(BW_EVENT_NONE,0,0);
        assert(s->text_alpha==(strcmp(s->lut_controls,"disabled")!=0));
        if (s->lut_loaded) {
            assert(s->lut_updates==s->lut_step && s->lut_on==s->lut_expected_on);
            assert(fabsf(s->lut_strength-s->lut_expected_strength)<1e-5f);
        }
        if (s->lut_step==64) {
            if (paused) assert(s->presents==s->saved_presents);
            s->saved_presents=s->presents; s->phase=3;
            return pointer(paused ? BW_EVENT_PAUSE : BW_EVENT_NONE,0,0);
        }
    } else if (s->phase==3) {
        if (s->presents<s->saved_presents+2) return pointer(BW_EVENT_NONE,0,0);
        s->phase=9; return pointer(BW_EVENT_QUIT,0,0);
    }
    int step=s->lut_step++, event=step==0 || step==2 ? BW_EVENT_LUT_TOGGLE : step==1 || (step>=4 && step<34) ? BW_EVENT_LUT_DOWN : BW_EVENT_LUT_UP;
    if (event==BW_EVENT_LUT_TOGGLE) s->lut_expected_on=!s->lut_expected_on;
    else s->lut_expected_strength=fmaxf(0,fminf(1,s->lut_expected_strength+(event==BW_EVENT_LUT_DOWN ? -.05f : .05f)));
    s->control_draws=s->redraws+s->presents; return pointer(event,0,0);
}
static BWEvent poll_audio_tracks(BWWindow *s) {
    if (s->phase==0) {
        if (s->presents<3 || s->loading) return pointer(BW_EVENT_NONE,0,0);
        s->phase=1; return pointer(strcmp(s->audio_tracks_controls,"playing") ? BW_EVENT_PAUSE : BW_EVENT_NONE,0,0);
    }
    if (s->phase==1) { s->saved_presents=s->presents; ++s->phase; return pointer(BW_EVENT_SPEED_UP,0,0); }
    if (s->phase==2) { ++s->phase; return pointer(BW_EVENT_PITCH,0,0); }
    if (s->phase==3) { ++s->phase; return pointer(BW_EVENT_VOLUME_DOWN,0,0); }
    if (s->phase==4) { ++s->phase; return pointer(BW_EVENT_MUTE,0,0); }
    if (s->phase==5) {
        if (s->loading) return pointer(BW_EVENT_NONE,0,0);
        s->phase=6; s->audio_tracks_step=1; s->audio_tracks_due=now_ns()+350000000;
        return pointer(BW_EVENT_AUDIO_TRACK,0,0);
    }
    if (s->phase==6) {
        if (now_ns()<s->audio_tracks_due || s->loading) return pointer(BW_EVENT_NONE,0,0);
        if (s->audio_tracks_step<3) {
            ++s->audio_tracks_step; s->audio_tracks_due=now_ns()+350000000;
            return pointer(BW_EVENT_AUDIO_TRACK,0,0);
        }
        s->phase=7; s->audio_tracks_due=now_ns()+100000000; return pointer(BW_EVENT_MUTE,0,0);
    }
    if (s->phase==7 && now_ns()>=s->audio_tracks_due && !s->loading) { s->phase=9; return pointer(BW_EVENT_QUIT,0,0); }
    return pointer(BW_EVENT_NONE,0,0);
}

static BWEvent poll_resume(BWWindow *s) {
    struct timespec delay = {0, 2000000}; nanosleep(&delay, NULL);
    if (!s->presented) return (BWEvent){0};
    char action = s->resume[s->count];
    if (action == 'w' && now_ns() - s->last_action < 1000000000) return (BWEvent){0};
    s->last_action = now_ns();
    if (!action) return (BWEvent){.kind = BW_EVENT_QUIT};
    ++s->count;
    if (action == 'k') { fflush(NULL); _Exit(9); }
    if (action == 'f' || action == 'b' || action == 'r' || action == 'n' || action == 'N') s->presented = 0;
    if (action == 'o') { printf("overlay ink=%d presents=%d pts=%.3f top=%d\n", s->ink, s->presents, s->frame_timing.pts, s->ink_top); fflush(stdout); }
    if (action == '2') return (BWEvent){BW_EVENT_MENU_SPEED, 2, 0};
    if (s->saved) { s->saved = 0; --s->count; return (BWEvent){BW_EVENT_SCREENSHOT_DONE, 1, 0}; }
    static const struct { char action; int kind; double x; } more[] = {
        {'>', BW_EVENT_SKIP, 30}, {'<', BW_EVENT_SKIP, -30}, {'.', BW_EVENT_FRAME_NEXT, 0}, {',', BW_EVENT_FRAME_BACK, 0},
        {'L', BW_EVENT_LOOP, 0}, {'+', BW_EVENT_SUB_LARGER, 0}, {'-', BW_EVENT_SUB_SMALLER, 0}, {'U', BW_EVENT_SUB_UP, 0},
        {'J', BW_EVENT_SUB_DOWN, 0}, {'0', BW_EVENT_SUB_STYLE_RESET, 0}, {'X', BW_EVENT_AUDIO_LATER, 0},
        {'Z', BW_EVENT_AUDIO_EARLIER, 0}, {'R', BW_EVENT_AUDIO_RESET, 0},
        {'C', BW_EVENT_SCREENSHOT, 0}, {'c', BW_EVENT_SCREENSHOT_PLAIN, 0}, {'!', BW_EVENT_CLEAR_RECENT, 0}};
    for (size_t i = 0; i < sizeof more / sizeof *more; ++i)
        if (action == more[i].action) {
            if (more[i].kind <= BW_EVENT_FRAME_NEXT) s->presented = 0;
            return (BWEvent){more[i].kind, more[i].x, 0};
        }
    if (action == 'O') return (BWEvent){BW_EVENT_OPEN, open_paths(), 0};
    if (action == 'A') return (BWEvent){BW_EVENT_MENU_AUDIO, 2, 0};
    if (action == 'M') {
        int before = s->presents;
        assert(ticker);
        for (uint64_t start = now_ns(); now_ns() - start < 1000000000;) ticker(tick_context, (BWEvent){0});
        printf("menu open presents=%d\n", s->presents - before);
        return (BWEvent){0};
    }
    if (action == 'T') { s->presented = 0; return (BWEvent){BW_EVENT_MEDIA_SEEK, 20, 0}; }
    int kind = action == 'P' ? BW_EVENT_MEDIA_PLAY : action == 'H' ? BW_EVENT_MEDIA_PAUSE : action == 'n' ? BW_EVENT_NEXT : action == 'N' ? BW_EVENT_PREVIOUS : action == 's' ? BW_EVENT_SUBTITLE_TRACK : action == 'f' ? BW_EVENT_FORWARD : action == 'b' ? BW_EVENT_BACK : action == 'p' ? BW_EVENT_PAUSE :
        action == 'r' ? BW_EVENT_RESTART : action == 'v' ? BW_EVENT_SUBTITLES : action == 'x' ? BW_EVENT_SUB_LATER :
        action == 'a' ? BW_EVENT_AUDIO_TRACK : BW_EVENT_NONE;
    return (BWEvent){.kind = kind};
}
BWEvent bw_window_poll_event(BWWindow *s, double timeout) {
    if (s->audio_tracks_controls) { struct timespec delay={0,2000000}; nanosleep(&delay,NULL); return poll_audio_tracks(s); }
    if (s->lut_controls) { struct timespec delay={0,2000000}; nanosleep(&delay,NULL); return poll_lut_controls(s); }
    if (s->shader_controls) {
        struct timespec delay={0,2000000}; nanosleep(&delay,NULL);
        return poll_shader_controls(s);
    }
    if (s->gpu_test) return poll_gpu(s);
    if (s->resume) return poll_resume(s);
    if (s->osd) {
        struct timespec delay = {0, 2000000}; nanosleep(&delay, NULL);
        return poll_osd(s);
    }
    return (BWEvent){.kind = bw_window_poll(s, timeout)};
}
int32_t bw_window_osd_shapes(BWWindow *s, const BWOsdPrimitive *items, int32_t count, int32_t notice) {
    if (notice) assert(count == 0 || count == 1);
    else if (s) ++s->shapes_uploads;
    assert(count >= 0 && count <= 6);
    for (int i = 0; i < count; ++i) {
        const video_Main_OsdParameters *p = &items[i].p;
        assert(isfinite(p->x) && isfinite(p->y) && p->width > 0 && p->height > 0);
        assert(p->canvas_width > 0 && p->canvas_height > 0 && p->kind <= 4);
    }
    return 0;
}
static int32_t check_osd_masks(const BWOverlayImage *items, int32_t count, int32_t width, int32_t height) {
    assert(count >= 0 && count <= 256);
    size_t bytes = 0;
    for (int i = 0; i < count; ++i) {
        const BWOverlayImage *p = &items[i];
        assert(p->mask && p->width > 0 && p->height > 0 && p->stride >= p->width);
        assert(p->x >= 0 && p->y >= 0 && p->x + p->width <= width && p->y + p->height <= height);
        bytes += (size_t)p->width * p->height;
    }
    assert(bytes <= 8 * 1024 * 1024);
    return 0;
}
int32_t bw_window_osd_text(BWWindow *s, const BWOverlayImage *items, int32_t count, int32_t width, int32_t height) {
    if (s) { ++s->text_uploads; s->text_masks += count; }
    return check_osd_masks(items, count, width, height);
}
int32_t bw_window_osd_labels(BWWindow *s, const BWOverlayImage *items, int32_t count, int32_t width, int32_t height) {
    if (s) { ++s->label_uploads; s->label_masks += count; }
    return check_osd_masks(items, count, width, height);
}
void bw_window_osd_opacity(BWWindow *s, float opacity) { assert(opacity >= 0 && opacity <= 1); if (s) { s->alpha = opacity; ++s->alpha_updates; } }
void bw_window_osd_text_opacity(BWWindow *s, float opacity) { assert(opacity >= 0 && opacity <= 1); if (s) { s->text_alpha = opacity; ++s->text_alpha_updates; } }

int32_t bw_window_render_plan(BWWindow *s, const BWRenderPass *p, int32_t count, const float *weights, int32_t weight_count) {
    assert(weight_count >= 0); if (weight_count) assert(weights);
    if (s) ++s->plan_updates; assert(count >= 0 && count <= 32); if (count) assert(p);
    for (int i = 0; i < count; ++i) assert(p[i].width > 0 && p[i].height > 0 && bw_weights_fit(&p[i], weight_count));
    return 0;
}
BWRenderStats bw_window_render_stats(BWWindow *s) {
    if (!s->gpu_test) return (BWRenderStats){.frame_limit=s->frame_limit};
    BWRenderStats stats = {.frame_limit=s->frame_limit,.in_flight=s->completion_count,.in_flight_peak=s->gpu_peak,.gpu_busy=s->gpu_busy,
        .completed=s->gpu_completed,.shown=s->gpu_shown,.stale=s->gpu_stale,.failed=s->gpu_failed};
    stats.encode.samples = stats.submit.samples = s->presents + s->redraws;
    return stats;
}

int32_t bw_window_deband(BWWindow *window, int32_t enabled) { assert(enabled == 0 || enabled == 1); if (window) { window->deband = enabled; ++window->deband_updates; } return 0; }

int32_t bw_window_tone(BWWindow *window, const video_Main_ToneParameters *p, int32_t peak_source) {
    if (window) { window->tone = *p; window->peak_source = peak_source; } assert(p && p->peak >= 100 && p->peak <= 10000); assert(peak_source >= 0 && peak_source <= 4); return 0;
}

int32_t bw_window_shader(BWWindow *s, const char *path, float p0, float p1, float p2, float p3) {
    assert(s && path && *path && isfinite(p0) && isfinite(p1) && isfinite(p2) && isfinite(p3));
    ++s->shader_count;
    printf("shader-hook path=%s params=%.6f,%.6f,%.6f,%.6f\n", path, p0, p1, p2, p3);
    return 0;
}

int32_t bw_window_hdr_adaptive(BWWindow *window, int32_t enabled) { assert(enabled == 0 || enabled == 1); if (window) window->hdr_adaptive = enabled; return window ? 0 : BW_FAILED; }

int32_t bw_window_shader_toggle(BWWindow *s) {
    ++s->shader_toggles; if (!s->shader_count) return 0;
    s->shader_on=!s->shader_on; return s->shader_on ? 1 : 2;
}
int32_t bw_window_shader_reload(BWWindow *s) {
    if (!s->shader_count) return 0;
    if (s->shader_pending) { ++s->shader_duplicates; return 2; }
    ++s->shader_requests; s->shader_pending=1; s->shader_due=now_ns()+100000000; return 1;
}
int32_t bw_window_shader_poll(BWWindow *s) {
    if (!s->shader_pending || now_ns()<s->shader_due) return 0;
    s->shader_pending=0; ++s->shader_results;
    if (s->shader_requests==2) { ++s->shader_failures; return BW_FAILED; }
    return 1;
}

int32_t bw_window_lut(BWWindow *s, const float *rgba, int32_t size, video_Main_LutParameters p) {
    assert(s && rgba && size >= 2 && size <= 65 && p.strength >= 0 && p.strength <= 1);
    s->lut_loaded=1; s->lut_on=1; s->lut_strength=p.strength;
    if (s->lut_controls) { assert(size==2 && p.linear==1 && p.strength==.5f); assert(rgba[0]==0 && rgba[4]==1 && rgba[9]==1 && rgba[18]==1); }
    return 0;
}
int32_t bw_window_lut_settings(BWWindow *s, int32_t enabled, float strength) {
    assert(s && s->lut_loaded && (enabled == 0 || enabled == 1) && strength >= 0 && strength <= 1);
    s->lut_on=enabled; s->lut_strength=strength; ++s->lut_updates; return 0;
}
