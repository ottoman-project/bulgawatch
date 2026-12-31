#ifndef BULGAWATCH_PICTURE_SLOTS_H
#define BULGAWATCH_PICTURE_SLOTS_H
#include "shared_picture.h"
#include <vulkan/vulkan.h>
typedef struct BWDeviceOwner {
    void *handle;
    void *(*keep)(void *);
    void (*drop)(void *);
} BWDeviceOwner;
enum { BW_SLOTS = 32 };
#define BW_SLOT_FUNCTIONS(use) use(CreateBuffer) use(DestroyBuffer) use(GetBufferMemoryRequirements) use(AllocateMemory) use(FreeMemory) \
    use(BindBufferMemory) use(GetMemoryHostPointerPropertiesEXT) use(CmdPipelineBarrier2) use(CmdCopyImageToBuffer)
#define BW_VULKAN_FIELD(name) PFN_vk##name name;
typedef struct BWSlots {
    VkDevice device; BWDeviceOwner owner;
    VkPhysicalDeviceMemoryProperties memory; struct { BW_SLOT_FUNCTIONS(BW_VULKAN_FIELD) } vk;
    BWSharedPicture *slots[BW_SLOTS]; int count;
} BWSlots;
int bw_slots_open(BWSlots *slots, VkDevice device, PFN_vkGetDeviceProcAddr find, const VkPhysicalDeviceMemoryProperties *memory, BWDeviceOwner owner);
void bw_slots_close(BWSlots *slots);
BWSharedPicture *bw_slots_take(BWSlots *slots, const int32_t area[4], size_t sample_bytes);
void bw_slots_copy(const BWSlots *slots, VkCommandBuffer commands, const VkImage *images, int count, uint32_t layer, const BWSharedPicture *to, const int32_t area[4]);
#endif
