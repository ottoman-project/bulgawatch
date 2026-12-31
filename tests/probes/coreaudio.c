#include <AudioToolbox/AudioToolbox.h>
#include <stdio.h>
int main(void) {
    AudioComponentDescription desc = {kAudioUnitType_Output, kAudioUnitSubType_DefaultOutput,
                                     kAudioUnitManufacturer_Apple, 0, 0};
    AudioComponent component = AudioComponentFindNext(NULL, &desc);
    if (!component) { puts("DefaultOutput component not found"); return 1; }
    AudioUnit unit = NULL;
    OSStatus code = AudioComponentInstanceNew(component, &unit);
    printf("AudioComponentInstanceNew: %d\n", (int)code);
    if (code) return 2;
    code = AudioUnitInitialize(unit);
    printf("AudioUnitInitialize: %d\n", (int)code);
    if (!code) AudioUnitUninitialize(unit);
    AudioComponentInstanceDispose(unit);
    return code ? 3 : 0;
}
