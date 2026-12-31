#ifndef BULGAWATCH_SHARED_PICTURE_H
#define BULGAWATCH_SHARED_PICTURE_H
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
enum { BW_SHARED_ALIGNMENT = 65536 };
typedef struct BWSharedPicture {
    uint8_t *data; size_t size, pairs;
    atomic_int owners, users;          // The memory stays while it has owners. A picture in it is in use while it has users.
    atomic_int retired;
    void (*forget)(void *); void *writer;
} BWSharedPicture;
BWSharedPicture *bw_shared_create(size_t size);
void bw_shared_own(BWSharedPicture *p);
void bw_shared_disown(BWSharedPicture *p);
void bw_shared_use(BWSharedPicture *p);
void bw_shared_release(BWSharedPicture *p);
#endif
