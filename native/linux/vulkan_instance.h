#ifndef BULGAWATCH_VULKAN_INSTANCE_H
#define BULGAWATCH_VULKAN_INSTANCE_H
#include <vulkan/vulkan.h>
typedef struct BWVulkan {
    VkInstance instance; VkResult result;
    int windows, colors;
} BWVulkan;
const BWVulkan *bw_vulkan(void);
// Serialize device setup and teardown because driver discovery can race instance creation or destruction.
void bw_vulkan_enter(void);
void bw_vulkan_leave(void);
#endif
