#define VK_USE_PLATFORM_WAYLAND_KHR
#include "vulkan_instance.h"
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

static BWVulkan vulkan; static pthread_once_t once = PTHREAD_ONCE_INIT; static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;

static void make(void) {
    uint32_t version = VK_API_VERSION_1_0, count = 0, used = 0; const char *names[3];
    vkEnumerateInstanceVersion(&version);
    vulkan.result = VK_ERROR_INCOMPATIBLE_DRIVER;
    if (version < VK_API_VERSION_1_3) return;
    if (vkEnumerateInstanceExtensionProperties(NULL, &count, NULL) < 0) count = 0;
    VkExtensionProperties *all = calloc(count + 1, sizeof *all); int surfaces = 0, wayland = 0;
    if (!all || vkEnumerateInstanceExtensionProperties(NULL, &count, all) < 0) count = 0;
    for (uint32_t i = 0; i < count; ++i) {
        surfaces |= !strcmp(all[i].extensionName, VK_KHR_SURFACE_EXTENSION_NAME);
        wayland |= !strcmp(all[i].extensionName, VK_KHR_WAYLAND_SURFACE_EXTENSION_NAME);
        vulkan.colors |= !strcmp(all[i].extensionName, VK_EXT_SWAPCHAIN_COLOR_SPACE_EXTENSION_NAME);
    }
    free(all);
    vulkan.windows = surfaces && wayland; vulkan.colors &= vulkan.windows;
    if (vulkan.windows) { names[used++] = VK_KHR_SURFACE_EXTENSION_NAME; names[used++] = VK_KHR_WAYLAND_SURFACE_EXTENSION_NAME; }
    if (vulkan.colors) names[used++] = VK_EXT_SWAPCHAIN_COLOR_SPACE_EXTENSION_NAME;
    VkApplicationInfo application = {.sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .pApplicationName = "BulgaWatch", .apiVersion = VK_API_VERSION_1_3};
    VkInstanceCreateInfo info = {.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &application, .enabledExtensionCount = used, .ppEnabledExtensionNames = names};
    vulkan.result = vkCreateInstance(&info, NULL, &vulkan.instance);
    if (vulkan.result < 0) vulkan.instance = VK_NULL_HANDLE;
}
const BWVulkan *bw_vulkan(void) { pthread_once(&once, make); return &vulkan; }
void bw_vulkan_enter(void) { bw_vulkan(); pthread_mutex_lock(&lock); }
void bw_vulkan_leave(void) { pthread_mutex_unlock(&lock); }
