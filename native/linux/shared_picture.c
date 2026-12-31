#include "shared_picture.h"
#include <stdlib.h>

BWSharedPicture *bw_shared_create(size_t size) {
    BWSharedPicture *p = calloc(1, sizeof *p);
    if (!p) return NULL;
    p->size = (size + BW_SHARED_ALIGNMENT - 1) / BW_SHARED_ALIGNMENT * BW_SHARED_ALIGNMENT;
    p->data = size ? aligned_alloc(BW_SHARED_ALIGNMENT, p->size) : NULL;
    if (!p->data) { free(p); return NULL; }
    atomic_init(&p->owners, 1);
    return p;
}
void bw_shared_own(BWSharedPicture *p) { atomic_fetch_add(&p->owners, 1); }
void bw_shared_disown(BWSharedPicture *p) {
    if (atomic_fetch_sub(&p->owners, 1) != 1) return;
    if (p->forget) p->forget(p->writer);
    free(p->data); free(p);
}
void bw_shared_use(BWSharedPicture *p) { bw_shared_own(p); atomic_fetch_add(&p->users, 1); }
void bw_shared_release(BWSharedPicture *p) { atomic_fetch_sub(&p->users, 1); bw_shared_disown(p); }
