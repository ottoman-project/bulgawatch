enum { BW_MENU_QUEUE = 16 };
static BOOL subtitle_file(NSURL *file) {
    return [@[@"srt", @"ass", @"ssa"] containsObject:file.pathExtension.lowercaseString];
}

static double time_from(NSString *text) {
    NSArray<NSString *> *parts = [[text stringByTrimmingCharactersInSet:NSCharacterSet.whitespaceCharacterSet]
        componentsSeparatedByString:@":"];
    if (parts.count > 3) return -1;
    double seconds = 0;
    for (NSUInteger i = 0; i < parts.count; ++i) {
        const char *digits = parts[i].UTF8String;
        BOOL last = i + 1 == parts.count;
        size_t length = strlen(digits), whole = strspn(digits, "0123456789");
        if (!whole || length > 9) return -1;
        if (whole < length && (!last || digits[whole] != '.' ||
            strspn(digits + whole + 1, "0123456789") != length - whole - 1)) return -1;
        double value = strtod(digits, NULL);
        if (i && value >= 60) return -1;
        seconds = seconds * 60 + value;
    }
    return seconds;
}
@interface BWMenuBar : NSObject <NSOpenSavePanelDelegate, NSTextFieldDelegate> {
@public
    BWEvent queue[BW_MENU_QUEUE];
    int first, count;
    BWMenuState shown;
    BOOL applied;
    NSMenuItem *pause, *restart, *back, *forward, *next, *previous, *speed, *slower, *faster, *normal, *pitch;
    NSMenuItem *add_subtitles;
    NSArray<NSURL *> *opened;
    NSMenu *recents;
    NSMenuItem *screenshot, *plain_screenshot;
    __weak NSWindow *window;
    __weak NSOpenPanel *panel;
    NSAlert *question;
    NSTextField *answer;
    NSMenuItem *far_back, *far_forward, *go, *frame_next, *frame_back, *loop;
    NSMenuItem *larger, *smaller, *higher, *lower, *plain, *audio_earlier, *audio_later, *audio_in_time;
    NSMenuItem *mute, *louder, *quieter, *tracks, *next_track;
    NSMenuItem *subtitles, *next_subtitle, *earlier, *later, *in_time;
    NSMenuItem *fullscreen, *deband, *lut, *weaker, *stronger, *effects, *reload;
}
@end
@implementation BWMenuBar
- (void)push:(BWEvent)event {
    if (count < BW_MENU_QUEUE) queue[(first + count++) % BW_MENU_QUEUE] = event;
}
- (void)choose:(NSMenuItem *)item {
    [self push:(BWEvent){(int32_t)item.tag, [item.representedObject doubleValue], 0}];
}
- (void)open:(NSArray<NSURL *> *)files {
    if (!files.count || count == BW_MENU_QUEUE) return;
    opened = files;
    [self push:(BWEvent){BW_EVENT_OPEN, files.count, 0}];
}
- (void)ask:(NSMenuItem *)item {
    if (panel || !window) return;
    NSOpenPanel *chosen = [NSOpenPanel openPanel];
    BOOL subtitles_only = item == add_subtitles;
    chosen.canChooseDirectories = !subtitles_only;
    chosen.allowsMultipleSelection = !subtitles_only;
    chosen.message = subtitles_only ? @"Choose a subtitle file (SRT, ASS or SSA)" : @"Choose videos, sound files, pictures or a folder";
    if (subtitles_only) chosen.delegate = self;
    panel = chosen;
    [chosen beginSheetModalForWindow:window completionHandler:^(NSModalResponse response) {
        // AppKit keeps the panel, so the weak reference alone would not clear.
        self->panel = nil;
        if (response == NSModalResponseOK) [self open:chosen.URLs];
    }];
}
- (void)reopen:(NSMenuItem *)item { [self open:@[item.representedObject]]; }
- (void)recent:(int32_t)index path:(const char *)path percent:(int32_t)percent {
    if (!path) {
        [recents removeAllItems];
        [recents addItem:NSMenuItem.separatorItem];
        [self add:@"Clear Menu" key:@"" event:BW_EVENT_CLEAR_RECENT to:recents].enabled = NO;
        return;
    }
    if (index < 0 || index > recents.numberOfItems - 2) return;
    NSURL *file = [NSURL fileURLWithFileSystemRepresentation:path isDirectory:NO relativeToURL:nil];
    NSString *title = file.lastPathComponent;
    if (percent > 0) title = [title stringByAppendingFormat:@"  \u2014  %d%%", percent];
    NSMenuItem *item = [recents insertItemWithTitle:title action:@selector(reopen:) keyEquivalent:@"" atIndex:index];
    item.target = self; item.representedObject = file; item.toolTip = file.path;
    recents.itemArray.lastObject.enabled = YES;
}
- (void)go:(id)sender {
    if (panel || question || !window || !shown.ready) return;
    question = [NSAlert new];
    question.messageText = @"Go to Time";
    question.informativeText = @"Seconds, minutes:seconds or hours:minutes:seconds";
    [question addButtonWithTitle:@"Go"].enabled = NO;
    [question addButtonWithTitle:@"Cancel"];
    answer = [[NSTextField alloc] initWithFrame:NSMakeRect(0, 0, 200, 24)];
    answer.placeholderString = @"1:23:45";
    answer.delegate = self;
    question.accessoryView = answer;
    question.window.initialFirstResponder = answer;
    [question beginSheetModalForWindow:window completionHandler:^(NSModalResponse response) {
        double seconds = time_from(self->answer.stringValue);
        self->question = nil; self->answer = nil;
        if (response == NSAlertFirstButtonReturn && seconds >= 0) [self push:(BWEvent){BW_EVENT_MEDIA_SEEK, seconds, 0}];
    }];
}
- (void)controlTextDidChange:(NSNotification *)notification {
    question.buttons.firstObject.enabled = time_from(answer.stringValue) >= 0;
}
- (void)close {
    if (question) [window endSheet:question.window returnCode:NSModalResponseCancel];
    NSOpenPanel *shown_panel = panel;
    panel = nil;
    if (shown_panel) [window endSheet:shown_panel returnCode:NSModalResponseCancel];
}
- (BOOL)panel:(id)sender shouldEnableURL:(NSURL *)url {
    BOOL folder = NO;
    [NSFileManager.defaultManager fileExistsAtPath:url.path isDirectory:&folder];
    return folder || subtitle_file(url);
}
- (BOOL)take:(BWEvent *)event {
    if (!count) return NO;
    *event = queue[first]; first = (first + 1) % BW_MENU_QUEUE; --count;
    return YES;
}
- (NSMenuItem *)add:(NSString *)title key:(NSString *)key event:(int32_t)event to:(NSMenu *)menu {
    NSMenuItem *item = [menu addItemWithTitle:title action:@selector(choose:) keyEquivalent:key];
    item.target = self; item.tag = event;
    item.keyEquivalentModifierMask = 0;
    return item;
}
- (NSMenu *)submenu:(NSString *)title of:(NSMenu *)parent {
    NSMenuItem *item = [parent addItemWithTitle:title action:nil keyEquivalent:@""];
    item.submenu = [[NSMenu alloc] initWithTitle:title];
    item.submenu.autoenablesItems = NO;
    return item.submenu;
}
static NSString *arrow(unichar key) { return [NSString stringWithCharacters:&key length:1]; }
- (void)build {
    NSMenu *bar = [[NSMenu alloc] initWithTitle:@""];
    NSMenu *app = [self submenu:@"BulgaWatch" of:bar];
    [app addItemWithTitle:@"About BulgaWatch" action:@selector(about:) keyEquivalent:@""].target = self;
    [app addItem:NSMenuItem.separatorItem];
    [app addItemWithTitle:@"Hide BulgaWatch" action:@selector(hide:) keyEquivalent:@"h"];
    NSMenuItem *others = [app addItemWithTitle:@"Hide Others" action:@selector(hideOtherApplications:) keyEquivalent:@"h"];
    others.keyEquivalentModifierMask = NSEventModifierFlagCommand | NSEventModifierFlagOption;
    [app addItemWithTitle:@"Show All" action:@selector(unhideAllApplications:) keyEquivalent:@""];
    [app addItem:NSMenuItem.separatorItem];
    [self add:@"Quit BulgaWatch" key:@"q" event:BW_EVENT_QUIT to:app].keyEquivalentModifierMask = NSEventModifierFlagCommand;

    NSMenu *menu = [self submenu:@"File" of:bar];
    [menu addItemWithTitle:@"Open…" action:@selector(ask:) keyEquivalent:@"o"].target = self;
    recents = [self submenu:@"Open Recent" of:menu];
    [self recent:0 path:NULL percent:0];
    add_subtitles = [menu addItemWithTitle:@"Add Subtitle File…" action:@selector(ask:) keyEquivalent:@""];
    add_subtitles.target = self;
    [menu addItem:NSMenuItem.separatorItem];
    screenshot = [self add:@"Save Screenshot" key:@"c" event:BW_EVENT_SCREENSHOT to:menu];
    plain_screenshot = [self add:@"Save Screenshot without Subtitles" key:@"c" event:BW_EVENT_SCREENSHOT_PLAIN to:menu];
    plain_screenshot.keyEquivalentModifierMask = NSEventModifierFlagShift;

    menu = [self submenu:@"Playback" of:bar];
    pause = [self add:@"Pause" key:@" " event:BW_EVENT_PAUSE to:menu];
    restart = [self add:@"Play from Start" key:@"\b" event:BW_EVENT_RESTART to:menu];
    [menu addItem:NSMenuItem.separatorItem];
    back = [self add:@"Back 5 Seconds" key:arrow(NSLeftArrowFunctionKey) event:BW_EVENT_BACK to:menu];
    forward = [self add:@"Forward 5 Seconds" key:arrow(NSRightArrowFunctionKey) event:BW_EVENT_FORWARD to:menu];
    far_back = [self add:@"Back 30 Seconds" key:arrow(NSLeftArrowFunctionKey) event:BW_EVENT_SKIP to:menu];
    far_forward = [self add:@"Forward 30 Seconds" key:arrow(NSRightArrowFunctionKey) event:BW_EVENT_SKIP to:menu];
    far_back.representedObject = @-30; far_forward.representedObject = @30;
    far_back.keyEquivalentModifierMask = far_forward.keyEquivalentModifierMask = NSEventModifierFlagShift;
    go = [menu addItemWithTitle:@"Go to Time…" action:@selector(go:) keyEquivalent:@"g"];
    go.target = self; go.keyEquivalentModifierMask = 0;
    [menu addItem:NSMenuItem.separatorItem];
    frame_back = [self add:@"Previous Frame" key:@"e" event:BW_EVENT_FRAME_BACK to:menu];
    frame_back.keyEquivalentModifierMask = NSEventModifierFlagShift;
    frame_next = [self add:@"Next Frame" key:@"e" event:BW_EVENT_FRAME_NEXT to:menu];
    loop = [self add:@"Repeat from Here" key:@"b" event:BW_EVENT_LOOP to:menu];
    [menu addItem:NSMenuItem.separatorItem];
    next = [self add:@"Next Video" key:@"n" event:BW_EVENT_NEXT to:menu];
    previous = [self add:@"Previous Video" key:@"n" event:BW_EVENT_PREVIOUS to:menu];
    previous.keyEquivalentModifierMask = NSEventModifierFlagShift;
    [menu addItem:NSMenuItem.separatorItem];
    NSMenu *speeds = [self submenu:@"Speed" of:menu];
    speed = menu.itemArray.lastObject;
    for (NSNumber *value in @[@0.5, @0.75, @1.0, @1.25, @1.5, @1.75, @2.0, @3.0]) {
        NSMenuItem *item = [self add:[NSString stringWithFormat:@"%g×", value.doubleValue] key:@""
                               event:BW_EVENT_MENU_SPEED to:speeds];
        item.representedObject = value;
    }
    [speeds addItem:NSMenuItem.separatorItem];
    slower = [self add:@"Slower" key:@"[" event:BW_EVENT_SPEED_DOWN to:speeds];
    faster = [self add:@"Faster" key:@"]" event:BW_EVENT_SPEED_UP to:speeds];
    normal = [self add:@"Normal Speed" key:@"\\" event:BW_EVENT_SPEED_RESET to:speeds];
    pitch = [self add:@"Keep Pitch" key:@"p" event:BW_EVENT_PITCH to:menu];

    menu = [self submenu:@"Audio" of:bar];
    louder = [self add:@"Volume Up" key:arrow(NSUpArrowFunctionKey) event:BW_EVENT_VOLUME_UP to:menu];
    quieter = [self add:@"Volume Down" key:arrow(NSDownArrowFunctionKey) event:BW_EVENT_VOLUME_DOWN to:menu];
    mute = [self add:@"Mute" key:@"m" event:BW_EVENT_MUTE to:menu];
    [menu addItem:NSMenuItem.separatorItem];
    [self submenu:@"Track" of:menu];
    tracks = menu.itemArray.lastObject;
    next_track = [self add:@"Next Track" key:@"a" event:BW_EVENT_AUDIO_TRACK to:menu];
    [menu addItem:NSMenuItem.separatorItem];
    audio_earlier = [self add:@"Sound Earlier by 0.05 Seconds" key:@"z" event:BW_EVENT_AUDIO_EARLIER to:menu];
    audio_later = [self add:@"Sound Later by 0.05 Seconds" key:@"x" event:BW_EVENT_AUDIO_LATER to:menu];
    audio_in_time = [self add:@"Reset Sound Delay" key:@"r" event:BW_EVENT_AUDIO_RESET to:menu];
    for (NSMenuItem *item in @[audio_earlier, audio_later, audio_in_time])
        item.keyEquivalentModifierMask = NSEventModifierFlagShift;

    menu = [self submenu:@"Subtitles" of:bar];
    subtitles = [self add:@"Show Subtitles" key:@"v" event:BW_EVENT_SUBTITLES to:menu];
    next_subtitle = [self add:@"Next Subtitle Track" key:@"s" event:BW_EVENT_SUBTITLE_TRACK to:menu];
    [menu addItem:NSMenuItem.separatorItem];
    earlier = [self add:@"Earlier by 0.1 Seconds" key:@"z" event:BW_EVENT_SUB_EARLIER to:menu];
    later = [self add:@"Later by 0.1 Seconds" key:@"x" event:BW_EVENT_SUB_LATER to:menu];
    in_time = [self add:@"Reset Delay" key:@"r" event:BW_EVENT_SUB_RESET to:menu];
    [menu addItem:NSMenuItem.separatorItem];
    larger = [self add:@"Larger" key:@"=" event:BW_EVENT_SUB_LARGER to:menu];
    smaller = [self add:@"Smaller" key:@"-" event:BW_EVENT_SUB_SMALLER to:menu];
    higher = [self add:@"Move Up" key:@"u" event:BW_EVENT_SUB_UP to:menu];
    lower = [self add:@"Move Down" key:@"j" event:BW_EVENT_SUB_DOWN to:menu];
    plain = [self add:@"Reset Size and Position" key:@"0" event:BW_EVENT_SUB_STYLE_RESET to:menu];

    menu = [self submenu:@"Video" of:bar];
    fullscreen = [self add:@"Enter Full Screen" key:@"f" event:BW_EVENT_FULLSCREEN to:menu];
    [menu addItem:NSMenuItem.separatorItem];
    deband = [self add:@"Smooth Color Banding" key:@"d" event:BW_EVENT_DEBAND to:menu];
    [menu addItem:NSMenuItem.separatorItem];
    lut = [self add:@"Color Table (LUT)" key:@"l" event:BW_EVENT_LUT_TOGGLE to:menu];
    weaker = [self add:@"Weaker" key:@"," event:BW_EVENT_LUT_DOWN to:menu];
    stronger = [self add:@"Stronger" key:@"." event:BW_EVENT_LUT_UP to:menu];
    weaker.indentationLevel = stronger.indentationLevel = 1;
    [menu addItem:NSMenuItem.separatorItem];
    effects = [self add:@"Shader Effects" key:@"h" event:BW_EVENT_SHADER_TOGGLE to:menu];
    reload = [self add:@"Reload Shaders" key:@"h" event:BW_EVENT_SHADER_RELOAD to:menu];
    reload.keyEquivalentModifierMask = NSEventModifierFlagShift;

    menu = [self submenu:@"Window" of:bar];
    menu.autoenablesItems = YES;
    [menu addItemWithTitle:@"Minimize" action:@selector(performMiniaturize:) keyEquivalent:@"m"];
    [menu addItemWithTitle:@"Zoom" action:@selector(performZoom:) keyEquivalent:@""];
    [menu addItemWithTitle:@"Close" action:@selector(performClose:) keyEquivalent:@"w"];
    [NSUserDefaults.standardUserDefaults registerDefaults:@{@"NSFullScreenMenuItemEverywhere": @NO}];
    NSWindow.allowsAutomaticWindowTabbing = NO;
    NSApp.mainMenu = bar;
    NSApp.windowsMenu = menu;
    [self apply:(BWMenuState){.speed = 1}];
}
- (void)about:(id)sender {
    [NSApp orderFrontStandardAboutPanelWithOptions:@{NSAboutPanelOptionApplicationName: @"BulgaWatch",
        NSAboutPanelOptionApplicationVersion: @"", NSAboutPanelOptionVersion: @""}];
}
- (void)apply:(BWMenuState)s {
    if (applied && !memcmp(&s, &shown, sizeof s)) return;
    applied = YES; shown = s;
    BOOL ready = s.ready != 0, sound = ready && s.audio;
    pause.title = s.paused ? @"Play" : @"Pause";
    for (NSMenuItem *item in @[restart, back, forward, far_back, far_forward, go, frame_next, frame_back, loop, speed, pitch, next_subtitle, add_subtitles, screenshot, plain_screenshot, deband]) item.enabled = ready;
    next.enabled = ready && s.next; previous.enabled = ready && s.previous;
    speed.title = [NSString stringWithFormat:@"Speed (%g×)", round(s.speed * 100) / 100];
    for (NSMenuItem *item in speed.submenu.itemArray)
        if (item.tag == BW_EVENT_MENU_SPEED) item.state = fabs([item.representedObject doubleValue] - s.speed) < 0.001;
    normal.enabled = fabs(s.speed - 1) >= 0.001;
    pitch.state = s.preserve_pitch != 0;
    loop.title = s.loop == 0 ? @"Repeat from Here" : s.loop == 1 ? @"Repeat until Here" : @"Stop Repeating";
    loop.state = s.loop == 2;
    audio_earlier.enabled = audio_later.enabled = audio_in_time.enabled = sound;
    louder.enabled = quieter.enabled = mute.enabled = sound;
    mute.state = s.muted != 0;
    NSMenu *list = tracks.submenu;
    while (list.numberOfItems > s.track_count) [list removeItemAtIndex:list.numberOfItems - 1];
    for (NSMenuItem *item in list.itemArray) item.state = [item.representedObject intValue] == s.audio_stream;
    tracks.enabled = sound && s.track_count > 0; next_track.enabled = sound && s.track_count > 1;
    larger.enabled = smaller.enabled = higher.enabled = lower.enabled = plain.enabled =
        subtitles.enabled = earlier.enabled = later.enabled = in_time.enabled = ready && s.subtitles;
    subtitles.state = s.subtitles && s.subtitles_visible;
    deband.state = s.deband != 0;
    lut.enabled = weaker.enabled = stronger.enabled = ready && s.lut;
    lut.state = s.lut == 1;
    effects.enabled = reload.enabled = ready && s.effects;
    effects.state = s.effects == 1;
    fullscreen.title = s.fullscreen ? @"Exit Full Screen" : @"Enter Full Screen";
}
- (void)track:(int32_t)position index:(int32_t)index label:(NSString *)label {
    NSMenu *list = tracks.submenu;
    if (position < 0 || position > list.numberOfItems) return;
    NSMenuItem *item = position < list.numberOfItems ? [list itemAtIndex:position] :
        [self add:@"" key:@"" event:BW_EVENT_MENU_AUDIO to:list];
    item.title = label; item.representedObject = @(index);
    applied = NO;
}
@end
