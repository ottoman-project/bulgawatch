#include "picture_slots.h"
#include <stdlib.h>

typedef struct Slot { VkDevice device; BWDeviceOwner owner; VkBuffer buffer; VkDeviceMemory memory; PFN_vkDestroyBuffer destroy; PFN_vkFreeMemory release; } Slot;

static void drop(BWDeviceOwner *owner) {
    if (owner->handle) owner->drop(owner->handle);
    owner->handle = NULL;
}
static int keep(BWDeviceOwner *to, BWDeviceOwner from) {
    *to = from;
    if (from.handle) to->handle = from.keep(from.handle);
    return !from.handle || to->handle;
}
static void forget(void *data) {
    Slot *s = data;
    s->destroy(s->device, s->buffer, NULL); s->release(s->device, s->memory, NULL);
    drop(&s->owner); free(s);
}
static void retire(BWSlots *s) {
    for (int i = 0; i < s->count; ++i) { atomic_store(&s->slots[i]->retired, 1); bw_shared_disown(s->slots[i]); }
    s->count = 0;
}
int bw_slots_open(BWSlots *s, VkDevice device, PFN_vkGetDeviceProcAddr find, const VkPhysicalDeviceMemoryProperties *memory, BWDeviceOwner owner) {
#define FIND(name) s->vk.name = (PFN_vk##name)find(device, "vk" #name); if (!s->vk.name) return 0;
    BW_SLOT_FUNCTIONS(FIND)
#undef FIND
    s->device = device; s->memory = *memory;
    return keep(&s->owner, owner);
}
void bw_slots_close(BWSlots *s) { retire(s); drop(&s->owner); }

static BWSharedPicture *make(const BWSlots *from, size_t size) {
    const VkExternalMemoryHandleTypeFlagBits kind = VK_EXTERNAL_MEMORY_HANDLE_TYPE_HOST_ALLOCATION_BIT_EXT; VkDevice device = from->device;
    BWSharedPicture *p = bw_shared_create(size); Slot *s = calloc(1, sizeof *s);
    if (!p || !s || !keep(&s->owner, from->owner)) { free(s); if (p) bw_shared_disown(p); return NULL; }
    s->device = device; s->destroy = from->vk.DestroyBuffer; s->release = from->vk.FreeMemory; p->forget = forget; p->writer = s;
    VkMemoryHostPointerPropertiesEXT able = {.sType = VK_STRUCTURE_TYPE_MEMORY_HOST_POINTER_PROPERTIES_EXT};
    VkExternalMemoryBufferCreateInfo shared = {.sType = VK_STRUCTURE_TYPE_EXTERNAL_MEMORY_BUFFER_CREATE_INFO, .handleTypes = kind};
    VkBufferCreateInfo info = {.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .pNext = &shared, .size = p->size, .usage = VK_BUFFER_USAGE_TRANSFER_DST_BIT};
    if (from->vk.GetMemoryHostPointerPropertiesEXT(device, kind, p->data, &able) >= 0 && from->vk.CreateBuffer(device, &info, NULL, &s->buffer) >= 0) {
        VkMemoryRequirements need; from->vk.GetBufferMemoryRequirements(device, s->buffer, &need);
        for (uint32_t type = 0; type < from->memory.memoryTypeCount && need.size <= p->size; ++type) {
            if (!(able.memoryTypeBits & need.memoryTypeBits & 1u << type) || !(from->memory.memoryTypes[type].propertyFlags & VK_MEMORY_PROPERTY_HOST_COHERENT_BIT)) continue;
            VkImportMemoryHostPointerInfoEXT host = {.sType = VK_STRUCTURE_TYPE_IMPORT_MEMORY_HOST_POINTER_INFO_EXT, .handleType = kind, .pHostPointer = p->data};
            VkMemoryAllocateInfo memory = {.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .pNext = &host, .allocationSize = p->size, .memoryTypeIndex = type};
            if (from->vk.AllocateMemory(device, &memory, NULL, &s->memory) < 0) { s->memory = VK_NULL_HANDLE; continue; }
            if (from->vk.BindBufferMemory(device, s->buffer, s->memory, 0) >= 0) return p;
            break;
        }
    }
    bw_shared_disown(p);
    return NULL;
}
BWSharedPicture *bw_slots_take(BWSlots *s, const int32_t area[4], size_t sample_bytes) {
    size_t w = (size_t)area[2], h = (size_t)area[3], pairs = (w * h * sample_bytes + 255) & ~(size_t)255;
    size_t size = pairs + (w + 1) / 2 * ((h + 1) / 2) * 2 * sample_bytes; BWSharedPicture *p = NULL;
    if (s->count && s->slots[0]->size < size) retire(s);
    if (s->count) size = s->slots[0]->size;
    for (int i = 0; i < s->count && !p; ++i) if (!atomic_load(&s->slots[i]->users)) p = s->slots[i];
    if (!p && s->count < BW_SLOTS && (p = make(s, size))) s->slots[s->count++] = p;
    if (p) p->pairs = pairs;
    return p;
}
void bw_slots_copy(const BWSlots *s, VkCommandBuffer commands, const VkImage *images, int count, uint32_t layer, const BWSharedPicture *to, const int32_t area[4]) {
    VkBuffer buffer = ((Slot *)to->writer)->buffer;
    for (int i = 0; i < 2; ++i) {
        VkBufferImageCopy copy = {.bufferOffset = i ? to->pairs : 0,
            .imageSubresource = {count == 2 ? VK_IMAGE_ASPECT_COLOR_BIT : i ? VK_IMAGE_ASPECT_PLANE_1_BIT : VK_IMAGE_ASPECT_PLANE_0_BIT, 0, layer, 1},
            .imageOffset = {i ? area[0] / 2 : area[0], i ? area[1] / 2 : area[1], 0},
            .imageExtent = {(uint32_t)(i ? (area[2] + 1) / 2 : area[2]), (uint32_t)(i ? (area[3] + 1) / 2 : area[3]), 1}};
        s->vk.CmdCopyImageToBuffer(commands, images[count == 2 ? i : 0], VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, buffer, 1, &copy);
    }
    VkBufferMemoryBarrier2 written = {.sType = VK_STRUCTURE_TYPE_BUFFER_MEMORY_BARRIER_2, .srcStageMask = VK_PIPELINE_STAGE_2_COPY_BIT,
        .srcAccessMask = VK_ACCESS_2_TRANSFER_WRITE_BIT, .dstStageMask = VK_PIPELINE_STAGE_2_HOST_BIT, .dstAccessMask = VK_ACCESS_2_HOST_READ_BIT,
        .srcQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED, .dstQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED, .buffer = buffer, .size = VK_WHOLE_SIZE};
    VkDependencyInfo after = {.sType = VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .bufferMemoryBarrierCount = 1, .pBufferMemoryBarriers = &written};
    s->vk.CmdPipelineBarrier2(commands, &after);
}
