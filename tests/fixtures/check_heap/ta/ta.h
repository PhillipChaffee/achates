/* The part of mpv's ta allocator a graph of records needs. The definitions
   are in `support.c`, which the test links; the emitted code takes the model
   of each from the runtime or the check, as it does for mpv. */
#ifndef FIX_TA_H
#define FIX_TA_H
#include <stddef.h>

void *ta_alloc_size(void *ta_parent, size_t size);
void *ta_zalloc_size(void *ta_parent, size_t size);
void ta_free(void *ptr);
void ta_set_parent(void *ptr, void *ta_parent);
size_t ta_get_size(void *ptr);
char *ta_asprintf(void *ta_parent, const char *fmt, ...);
#endif
