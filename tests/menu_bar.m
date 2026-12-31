#include "../native/window.m"
#include <assert.h>

@interface FakeDrag : NSObject
@property NSPasteboard *draggingPasteboard;
@end
@implementation FakeDrag
@end
static BOOL drop(BWWindow *w, NSArray *things) {
    FakeDrag *drag = [FakeDrag new];
    drag.draggingPasteboard = [NSPasteboard pasteboardWithUniqueName];
    [drag.draggingPasteboard writeObjects:things];
    NSView *view = state(w)->window.contentView;
    BOOL welcome = [view draggingEntered:(id)drag] == NSDragOperationCopy;
    assert([view performDragOperation:(id)drag] == welcome);
    [drag.draggingPasteboard releaseGlobally];
    return welcome;
}
static NSMenuItem *find(NSMenu *menu, NSString *title) {
    for (NSMenuItem *item in menu.itemArray) {
        if ([item.title isEqual:title]) return item;
        NSMenuItem *inside = item.submenu ? find(item.submenu, title) : nil;
        if (inside) return inside;
    }
    return nil;
}
static void click(NSString *title) {
    NSMenuItem *item = find(NSApp.mainMenu, title);
    if (!item) { printf("missing: %s\n", title.UTF8String); abort(); }
    [item.menu performActionForItemAtIndex:[item.menu indexOfItem:item]];
}
static BWEvent command(BWWindow *w) {
    for (int i = 0; i < 50; ++i) {
        BWEvent e = bw_window_poll_event(w, 0);
        if (e.kind && (e.kind < BW_EVENT_POINTER_MOVE || e.kind > BW_EVENT_METRICS)) return e;
    }
    return (BWEvent){0};
}
static BWWindow *polled;
static int ticks, events;
static void tick(void *context, BWEvent e) {
    assert(context == &ticks); ++ticks; events += e.kind == BW_EVENT_METRICS;
    assert(state(polled)->ticking);
}
static void track(double seconds) {
    NSDate *end = [NSDate dateWithTimeIntervalSinceNow:seconds];
    while (end.timeIntervalSinceNow > 0)
        [NSRunLoop.mainRunLoop runMode:NSEventTrackingRunLoopMode beforeDate:end];
}
int main(void) {
    @autoreleasepool {
        BWWindow *w = polled = bw_window_open();
        assert(w && NSApp.mainMenu.numberOfItems == 7);
        while (bw_window_poll_event(w, .02).kind) {}
        assert(state(w)->window.contentView.registeredDraggedTypes.count);
        assert(!drop(w, @[@"text"]) && !drop(w, @[[NSURL URLWithString:@"https://example.com/a.mkv"]]) && !command(w).kind);
        assert(drop(w, @[[NSURL fileURLWithPath:@"/tmp/Филм 1;|.mkv"], [NSURL fileURLWithPath:@"/tmp"]]));
        BWEvent dropped = command(w);
        assert(dropped.kind == BW_EVENT_OPEN && dropped.x == 2 && !bw_window_opened(w, 2) && !bw_window_opened(w, -1));
        assert(!strcmp(bw_window_opened(w, 0), "/tmp/Филм 1;|.mkv") && !strcmp(bw_window_opened(w, 1), "/tmp"));
        assert(find(NSApp.mainMenu, @"Open…").enabled && !find(NSApp.mainMenu, @"Add Subtitle File…").enabled);
        assert(find(NSApp.mainMenu, @"Pause").enabled && find(NSApp.mainMenu, @"Enter Full Screen").enabled);
        for (NSString *title in @[@"Go to Time…", @"Next Frame", @"Save Screenshot", @"Larger", @"Clear Menu", @"Next Video", @"Mute", @"Show Subtitles", @"Smooth Color Banding", @"Shader Effects"])
            assert(!find(NSApp.mainMenu, title).enabled);
        bw_window_menu_track(w, 0, 1, "[1] English");
        bw_window_menu_track(w, 1, 4, "[4] Български");
        BWMenuState s = {.ready = 1, .next = 1, .previous = 1, .preserve_pitch = 1, .audio = 1, .audio_stream = 4, .track_count = 2,
            .subtitles = 1, .subtitles_visible = 1, .lut = 1, .speed = 1.5};
        bw_window_menu(w, s);
        assert(find(NSApp.mainMenu, @"1.5×").state && !find(NSApp.mainMenu, @"1×").state && find(NSApp.mainMenu, @"Speed (1.5×)"));
        assert(find(NSApp.mainMenu, @"[4] Български").state && !find(NSApp.mainMenu, @"[1] English").state);
        assert(find(NSApp.mainMenu, @"Keep Pitch").state && !find(NSApp.mainMenu, @"Mute").state);
        const struct { const char *title; int kind; double x; } items[] = {
            {"Pause", BW_EVENT_PAUSE, 0}, {"Play from Start", BW_EVENT_RESTART, 0}, {"Back 5 Seconds", BW_EVENT_BACK, 0},
            {"Forward 5 Seconds", BW_EVENT_FORWARD, 0},
            {"Back 30 Seconds", BW_EVENT_SKIP, -30}, {"Forward 30 Seconds", BW_EVENT_SKIP, 30}, {"Next Frame", BW_EVENT_FRAME_NEXT, 0},
            {"Previous Frame", BW_EVENT_FRAME_BACK, 0}, {"Repeat from Here", BW_EVENT_LOOP, 0}, {"Larger", BW_EVENT_SUB_LARGER, 0},
            {"Smaller", BW_EVENT_SUB_SMALLER, 0}, {"Move Up", BW_EVENT_SUB_UP, 0}, {"Move Down", BW_EVENT_SUB_DOWN, 0},
            {"Reset Size and Position", BW_EVENT_SUB_STYLE_RESET, 0}, {"Sound Earlier by 0.05 Seconds", BW_EVENT_AUDIO_EARLIER, 0},
            {"Sound Later by 0.05 Seconds", BW_EVENT_AUDIO_LATER, 0}, {"Reset Sound Delay", BW_EVENT_AUDIO_RESET, 0},
            {"Save Screenshot", BW_EVENT_SCREENSHOT, 0}, {"Save Screenshot without Subtitles", BW_EVENT_SCREENSHOT_PLAIN, 0}, {"Next Video", BW_EVENT_NEXT, 0}, {"Previous Video", BW_EVENT_PREVIOUS, 0},
            {"0.5×", BW_EVENT_MENU_SPEED, .5}, {"3×", BW_EVENT_MENU_SPEED, 3}, {"Slower", BW_EVENT_SPEED_DOWN, 0},
            {"Faster", BW_EVENT_SPEED_UP, 0}, {"Normal Speed", BW_EVENT_SPEED_RESET, 0}, {"Keep Pitch", BW_EVENT_PITCH, 0},
            {"Volume Up", BW_EVENT_VOLUME_UP, 0}, {"Volume Down", BW_EVENT_VOLUME_DOWN, 0}, {"Mute", BW_EVENT_MUTE, 0},
            {"[4] Български", BW_EVENT_MENU_AUDIO, 4}, {"Next Track", BW_EVENT_AUDIO_TRACK, 0},
            {"Show Subtitles", BW_EVENT_SUBTITLES, 0}, {"Next Subtitle Track", BW_EVENT_SUBTITLE_TRACK, 0},
            {"Earlier by 0.1 Seconds", BW_EVENT_SUB_EARLIER, 0}, {"Later by 0.1 Seconds", BW_EVENT_SUB_LATER, 0},
            {"Reset Delay", BW_EVENT_SUB_RESET, 0}, {"Enter Full Screen", BW_EVENT_FULLSCREEN, 0},
            {"Smooth Color Banding", BW_EVENT_DEBAND, 0}, {"Color Table (LUT)", BW_EVENT_LUT_TOGGLE, 0},
            {"Weaker", BW_EVENT_LUT_DOWN, 0}, {"Stronger", BW_EVENT_LUT_UP, 0}, {"Quit BulgaWatch", BW_EVENT_QUIT, 0}};
        for (size_t i = 0; i < sizeof items / sizeof *items; ++i) {
            click(@(items[i].title));
            BWEvent e = command(w);
            if (e.kind != items[i].kind || e.x != items[i].x) { printf("%s sent %d %f\n", items[i].title, e.kind, e.x); return 1; }
        }
        click(@"Mute"); click(@"Pause");
        assert(command(w).kind == BW_EVENT_MUTE && command(w).kind == BW_EVENT_PAUSE && !command(w).kind);
        s.loop = 1; bw_window_menu(w, s); assert(find(NSApp.mainMenu, @"Repeat until Here"));
        s.loop = 2; bw_window_menu(w, s); assert(find(NSApp.mainMenu, @"Stop Repeating").state);
        s.paused = 1; s.muted = 1; s.track_count = 1; s.audio_stream = 1; s.subtitles = 0; s.speed = 1; s.lut = 2;
        bw_window_menu(w, s);
        assert(find(NSApp.mainMenu, @"Play") && find(NSApp.mainMenu, @"Mute").state && !find(NSApp.mainMenu, @"[4] Български"));
        assert(find(NSApp.mainMenu, @"[1] English").state && !find(NSApp.mainMenu, @"Next Track").enabled);
        assert(!find(NSApp.mainMenu, @"Show Subtitles").enabled && !find(NSApp.mainMenu, @"Normal Speed").enabled);
        assert(find(NSApp.mainMenu, @"Color Table (LUT)").enabled && !find(NSApp.mainMenu, @"Color Table (LUT)").state);

        const struct { const char *text; double seconds; } times[] = {{"90", 90}, {" 1:30 ", 90}, {"1:02:03.5", 3723.5}, {"0", 0},
            {"", -1}, {"1:60", -1}, {"1:2:3:4", -1}, {"-5", -1}, {"1.5:00", -1}, {"5m", -1}, {"1:", -1}, {"99:59", 5999}};
        for (size_t i = 0; i < sizeof times / sizeof *times; ++i) assert(time_from(@(times[i].text)) == times[i].seconds);
        click(@"Go to Time…");
        assert(!command(w).kind && state(w)->window.attachedSheet);
        BWMenuBar *asking = state(w)->menu;
        NSButton *go = asking->question.buttons.firstObject;
        assert(!go.enabled);
        asking->answer.stringValue = @"1:05"; [asking controlTextDidChange:[NSNotification notificationWithName:NSControlTextDidChangeNotification object:nil]];
        assert(go.enabled);
        [go performClick:nil];
        BWEvent there = command(w);
        assert(there.kind == BW_EVENT_MEDIA_SEEK && there.x == 65 && !state(w)->window.attachedSheet);

        bw_window_recent(w, 0, NULL, 0);
        bw_window_recent(w, 0, "/tmp/Филм.mkv", 43); bw_window_recent(w, 1, "/tmp/Other.mkv", 0);
        click(@"Other.mkv");
        assert(command(w).kind == BW_EVENT_OPEN && !strcmp(bw_window_opened(w, 0), "/tmp/Other.mkv"));
        assert(find(NSApp.mainMenu, @"Филм.mkv  —  43%"));
        click(@"Clear Menu");
        assert(command(w).kind == BW_EVENT_CLEAR_RECENT);
        bw_window_recent(w, 0, NULL, 0);
        assert(!find(NSApp.mainMenu, @"Other.mkv") && !find(NSApp.mainMenu, @"Clear Menu").enabled);

        click(@"Add Subtitle File…");
        assert(!command(w).kind && state(w)->window.attachedSheet);
        BWMenuBar *bar = state(w)->menu;
        assert(![bar panel:bar shouldEnableURL:[NSURL fileURLWithPath:@"/tmp/a.mkv"]]);
        assert([bar panel:bar shouldEnableURL:[NSURL fileURLWithPath:@"/tmp/a.SRT"]] && [bar panel:bar shouldEnableURL:[NSURL fileURLWithPath:@"/tmp"]]);
        [bar->panel cancel:nil];
        assert(!command(w).kind && !state(w)->window.attachedSheet);
        click(@"Open…");
        assert(!command(w).kind && state(w)->window.attachedSheet);

        bw_window_ticker(w, tick, &ticks);
        for (int i = 0; i < 20; ++i) bw_window_poll_event(w, .005);
        assert(!ticks);
        track(.3);
        assert(ticks > 30 && !events);
        [state(w)->window setContentSize:NSMakeSize(700, 400)];
        track(.1);
        assert(events >= 1);
        bw_window_ticker(w, NULL, NULL);
        int before = ticks;
        track(.1);
        assert(ticks == before);
        printf("menu bar passed, %d ticks\n", ticks);
        bw_window_close(w);
        assert(!NSApp.mainMenu.numberOfItems);
    }
    return 0;
}
