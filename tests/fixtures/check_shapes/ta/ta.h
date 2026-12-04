/* A stand-in for mpv's ta allocator: what the check harness calls. */
#ifndef FIX_TA_H
#define FIX_TA_H
#include <stdlib.h>
#include <string.h>

static inline void *ta_alloc_size(void *ctx, size_t size)
{
    (void)ctx;
    return malloc(size ? size : 1);
}

static inline void ta_free(void *p) { free(p); }

static inline char *ta_strdup(void *ctx, const char *s)
{
    char *p = ta_alloc_size(ctx, strlen(s) + 1);
    return p ? strcpy(p, s) : NULL;
}
#endif
