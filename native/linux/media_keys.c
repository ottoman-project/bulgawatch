#include <math.h>
#include <stdio.h>
#include <string.h>
#include <systemd/sd-bus.h>
#include <time.h>
#include <unistd.h>
#include "window.h"

#define PATH "/org/mpris/MediaPlayer2"
#define PLAYER "org.mpris.MediaPlayer2.Player"
#define EVERYONE SD_BUS_VTABLE_UNPRIVILEGED
#define CHANGES SD_BUS_VTABLE_PROPERTY_EMITS_CHANGE
enum { QUEUE = 16 };
static const double SLOWEST = 0.1, FASTEST = 10;

static sd_bus *bus;
static BWEvent queue[QUEUE];
static int first, count;
static struct { char title[1024], track[64]; double duration, position, moving, speed, since; int number, previous, next, playing; } now;

static double seconds(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (double)t.tv_sec + (double)t.tv_nsec * 1e-9; }
static double position(void) {
    double at = now.position + (seconds() - now.since) * now.moving;
    return fmax(0, now.duration > 0 ? fmin(at, now.duration) : at);
}
static int64_t microseconds(double s) { return isfinite(s) && fabs(s) < 9e12 ? (int64_t)llround(s * 1e6) : 0; }
static int push(int32_t kind, double x) {
    if (count == QUEUE) return -EBUSY;
    queue[(first + count++) % QUEUE] = (BWEvent){kind, x, 0};
    return 0;
}

static int command(sd_bus_message *m, void *data, sd_bus_error *error) {
    (void)error; int kind = (int)(intptr_t)data;
    int usable = kind == BW_EVENT_NEXT ? now.next : kind == BW_EVENT_PREVIOUS ? now.previous : 1;
    int result = usable ? push(kind, 0) : 0;
    return result < 0 ? result : sd_bus_reply_method_return(m, "");
}
static int nothing(sd_bus_message *m, void *data, sd_bus_error *error) { (void)data; (void)error; return sd_bus_reply_method_return(m, ""); }
static int open_uri(sd_bus_message *m, void *data, sd_bus_error *error) {
    (void)m; (void)data; return sd_bus_error_set(error, SD_BUS_ERROR_NOT_SUPPORTED, "Files cannot be opened this way");
}
static int skip(sd_bus_message *m, void *data, sd_bus_error *error) {
    (void)data; (void)error; int64_t offset; int result = sd_bus_message_read(m, "x", &offset);
    if (result < 0) return result;
    if (now.duration > 0) {
        double target = position() + (double)offset * 1e-6;
        // The specification wants the next file for a target past the end.
        result = target > now.duration && now.next ? push(BW_EVENT_NEXT, 0) : push(BW_EVENT_MEDIA_SEEK, fmax(0, fmin(target, now.duration)));
        if (result < 0) return result;
    }
    return sd_bus_reply_method_return(m, "");
}
static int set_position(sd_bus_message *m, void *data, sd_bus_error *error) {
    (void)data; (void)error; const char *track; int64_t target; int result = sd_bus_message_read(m, "ox", &track, &target);
    if (result < 0) return result;
    if (now.duration > 0 && !strcmp(track, now.track) && target >= 0 && target <= microseconds(now.duration)) result = push(BW_EVENT_MEDIA_SEEK, (double)target * 1e-6);
    return result < 0 ? result : sd_bus_reply_method_return(m, "");
}
static int set_rate(sd_bus *b, const char *path, const char *interface, const char *property, sd_bus_message *value, void *data, sd_bus_error *error) {
    (void)b; (void)path; (void)interface; (void)property; (void)data; (void)error;
    double rate; int result = sd_bus_message_read(value, "d", &rate);
    if (result < 0) return result;
    if (!isfinite(rate) || rate < 0) return -EINVAL;
    return rate == 0 ? push(BW_EVENT_MEDIA_PAUSE, 0) : push(BW_EVENT_MENU_SPEED, fmax(SLOWEST, fmin(rate, FASTEST)));
}

static int number(sd_bus *b, const char *path, const char *interface, const char *property, sd_bus_message *reply, void *data, sd_bus_error *error) {
    (void)b; (void)path; (void)interface; (void)data; (void)error;
    return sd_bus_message_append(reply, "d", !strcmp(property, "MinimumRate") ? SLOWEST : !strcmp(property, "MaximumRate") ? FASTEST : now.speed);
}
static int truth(sd_bus *b, const char *path, const char *interface, const char *property, sd_bus_message *reply, void *data, sd_bus_error *error) {
    (void)b; (void)path; (void)interface; (void)data; (void)error;
    return sd_bus_message_append(reply, "b", !strcmp(property, "CanGoNext") ? now.next : !strcmp(property, "CanGoPrevious") ? now.previous :
        !strcmp(property, "CanSeek") ? now.duration > 0 : !strcmp(property, "CanRaise") || !strcmp(property, "HasTrackList") ? 0 : 1);
}
static int words(sd_bus *b, const char *path, const char *interface, const char *property, sd_bus_message *reply, void *data, sd_bus_error *error) {
    (void)b; (void)path; (void)interface; (void)data; (void)error;
    return sd_bus_message_append(reply, "s", !strcmp(property, "Identity") ? "BulgaWatch" : now.playing < 0 ? "Stopped" : now.playing ? "Playing" : "Paused");
}
static int no_words(sd_bus *b, const char *path, const char *interface, const char *property, sd_bus_message *reply, void *data, sd_bus_error *error) {
    (void)b; (void)path; (void)interface; (void)property; (void)data; (void)error; return sd_bus_message_append(reply, "as", 0);
}
static int place(sd_bus *b, const char *path, const char *interface, const char *property, sd_bus_message *reply, void *data, sd_bus_error *error) {
    (void)b; (void)path; (void)interface; (void)property; (void)data; (void)error; return sd_bus_message_append(reply, "x", microseconds(position()));
}
static int metadata(sd_bus *b, const char *path, const char *interface, const char *property, sd_bus_message *reply, void *data, sd_bus_error *error) {
    (void)b; (void)path; (void)interface; (void)property; (void)data; (void)error;
    if (!now.number) return sd_bus_message_append(reply, "a{sv}", 0);
    if (now.duration <= 0) return sd_bus_message_append(reply, "a{sv}", 2, "mpris:trackid", "o", now.track, "xesam:title", "s", now.title);
    return sd_bus_message_append(reply, "a{sv}", 3, "mpris:trackid", "o", now.track, "xesam:title", "s", now.title, "mpris:length", "x", microseconds(now.duration));
}

#define COMMAND(name, event) SD_BUS_METHOD_WITH_OFFSET(name, "", "", command, event, EVERYONE)
static const sd_bus_vtable application[] = {
    SD_BUS_VTABLE_START(0),
    SD_BUS_METHOD("Raise", "", "", nothing, EVERYONE),
    COMMAND("Quit", BW_EVENT_QUIT),
    SD_BUS_PROPERTY("CanQuit", "b", truth, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("CanRaise", "b", truth, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("HasTrackList", "b", truth, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("Identity", "s", words, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("SupportedUriSchemes", "as", no_words, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("SupportedMimeTypes", "as", no_words, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_VTABLE_END};
static const sd_bus_vtable player[] = {
    SD_BUS_VTABLE_START(0),
    COMMAND("Play", BW_EVENT_MEDIA_PLAY), COMMAND("Pause", BW_EVENT_MEDIA_PAUSE), COMMAND("PlayPause", BW_EVENT_PAUSE), COMMAND("Stop", BW_EVENT_MEDIA_PAUSE),
    COMMAND("Next", BW_EVENT_NEXT), COMMAND("Previous", BW_EVENT_PREVIOUS),
    SD_BUS_METHOD("Seek", "x", "", skip, EVERYONE),
    SD_BUS_METHOD("SetPosition", "ox", "", set_position, EVERYONE),
    SD_BUS_METHOD("OpenUri", "s", "", open_uri, EVERYONE),
    SD_BUS_SIGNAL("Seeked", "x", 0),
    SD_BUS_PROPERTY("PlaybackStatus", "s", words, 0, CHANGES),
    SD_BUS_WRITABLE_PROPERTY("Rate", "d", number, set_rate, 0, CHANGES | EVERYONE),
    SD_BUS_PROPERTY("MinimumRate", "d", number, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("MaximumRate", "d", number, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("Metadata", "a{sv}", metadata, 0, CHANGES),
    SD_BUS_PROPERTY("Position", "x", place, 0, 0),
    SD_BUS_PROPERTY("CanGoNext", "b", truth, 0, CHANGES),
    SD_BUS_PROPERTY("CanGoPrevious", "b", truth, 0, CHANGES),
    SD_BUS_PROPERTY("CanSeek", "b", truth, 0, CHANGES),
    SD_BUS_PROPERTY("CanPlay", "b", truth, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("CanPause", "b", truth, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_PROPERTY("CanControl", "b", truth, 0, SD_BUS_VTABLE_PROPERTY_CONST),
    SD_BUS_VTABLE_END};

void bw_media_open(void) {
    if (bus) return;
    char name[64]; snprintf(name, sizeof name, "org.mpris.MediaPlayer2.BulgaWatch.instance%d", (int)getpid());
    memset(&now, 0, sizeof now); now.playing = -1; now.speed = 1; first = count = 0;
    if (sd_bus_open_user(&bus) < 0) { bus = NULL; return; }
    if (sd_bus_add_object_vtable(bus, NULL, PATH, "org.mpris.MediaPlayer2", application, NULL) < 0 ||
        sd_bus_add_object_vtable(bus, NULL, PATH, PLAYER, player, NULL) < 0 ||
        sd_bus_request_name_async(bus, NULL, name, 0, NULL, NULL) < 0) bw_media_close();
}
// The bus ends the connection of a program that sends other text.
static int is_utf8(const char *text) {
    const uint8_t *p = (const uint8_t *)text;
    while (*p) {
        int more = *p < 0x80 ? 0 : *p >= 0xc2 && *p < 0xe0 ? 1 : (*p & 0xf0) == 0xe0 ? 2 : *p >= 0xf0 && *p < 0xf5 ? 3 : -1;
        if (more < 0 || (*p == 0xe0 && p[1] < 0xa0) || (*p == 0xed && p[1] > 0x9f) || (*p == 0xf0 && p[1] < 0x90) || (*p == 0xf4 && p[1] > 0x8f)) return 0;
        for (++p; more; --more, ++p) if ((*p & 0xc0) != 0x80) return 0;
    }
    return 1;
}
void bw_media_video(const char *title, double duration, int32_t previous, int32_t next) {
    if (!bus) return;
    snprintf(now.title, sizeof now.title, "%s", strlen(title) < sizeof now.title && is_utf8(title) ? title : "Video");
    snprintf(now.track, sizeof now.track, "/org/bulgawatch/track/%d", ++now.number);
    now.duration = isfinite(duration) && duration > 0 ? duration : 0; now.previous = previous != 0; now.next = next != 0;
    now.position = now.moving = 0; now.playing = -1; now.since = seconds();
    sd_bus_emit_properties_changed(bus, PATH, PLAYER, "Metadata", "CanGoNext", "CanGoPrevious", "CanSeek", NULL);
}
void bw_media_state(double at, double rate, int32_t playing) {
    if (!bus) return;
    // Other programs advance the position by themselves too, but do not know about buffering.
    double assumed = now.position + (now.playing > 0 ? (seconds() - now.since) * now.speed : 0);
    int status = now.playing != (playing != 0); double speed = rate > 0 ? rate : now.speed; int faster = speed != now.speed;
    now.position = at; now.moving = rate; now.speed = speed; now.playing = playing != 0; now.since = seconds();
    if (status) sd_bus_emit_properties_changed(bus, PATH, PLAYER, "PlaybackStatus", NULL);
    if (faster) sd_bus_emit_properties_changed(bus, PATH, PLAYER, "Rate", NULL);
    if (fabs(assumed - at) > 0.2) sd_bus_emit_signal(bus, PATH, PLAYER, "Seeked", "x", microseconds(at));
}
BWEvent bw_media_poll(void) {
    for (int i = 0; bus && i < 64 && count < QUEUE; ++i) {
        int result = sd_bus_process(bus, NULL);
        if (result < 0) { bw_media_close(); break; }
        if (!result) break;
    }
    if (!count) return (BWEvent){0};
    BWEvent event = queue[first];
    first = (first + 1) % QUEUE; --count;
    return event;
}
void bw_media_close(void) {
    if (!bus) return;
    bus = sd_bus_flush_close_unref(bus); count = 0;
}
