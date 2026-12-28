/* The C side of read_file_check.rs: mpv's `stream_read_file2` on the global
   of an mpv core that is created but not initialized, with what its theorem
   (`FileGot`, StreamEquiv/ReadMade.lean) says of the memory the call leaves.
   Built into a static library that read_file_check.rs links with mpv's
   libmpv.a and with malloc, calloc, realloc and free wrapped, so that every
   block the call allocates and leaves is known. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "misc/bstr.h"
#include "mpv/client.h"
#include "player/client.h"
#include "stream/stream.h"
#include "ta/ta_talloc.h"

/* The header of ta.c, as this build lays it out (TA_MEMORY_DEBUGGING is on
   without NDEBUG). rf_init checks it. */
struct ta_header {
    size_t size;
    struct ta_header *prev, *next, *child, *parent;
    void (*destructor)(void *);
    unsigned int canary;
    struct ta_header *leak_next, *leak_prev;
    const char *name;
};
#define HEADER (sizeof(struct ta_header) + 15 & ~(size_t)15)
#define TO_HEADER(p) ((struct ta_header *)((char *)(p) - HEADER))

void *__real_malloc(size_t);
void *__real_calloc(size_t, size_t);
void *__real_realloc(void *, size_t);
void __real_free(void *);

/* The blocks allocated since the call began and not freed, of the calling
   thread. */
static _Thread_local bool watching;
#define MOST 65536
static void *made[MOST];
static int mades;
static bool lost;

static void add(void *p)
{
    if (!watching || !p)
        return;
    if (mades == MOST)
        lost = true;
    else
        made[mades++] = p;
}

static bool drop(void *p)
{
    for (int i = mades; watching && p && i-- > 0;)
        if (made[i] == p) {
            made[i] = made[--mades];
            return true;
        }
    return false;
}

void *__wrap_malloc(size_t n)
{
    void *p = __real_malloc(n);
    add(p);
    return p;
}

void *__wrap_calloc(size_t n, size_t m)
{
    void *p = __real_calloc(n, m);
    add(p);
    return p;
}

void *__wrap_realloc(void *q, size_t n)
{
    void *p = __real_realloc(q, n);
    /* A block from before the call that grows is not a new one. */
    if (p && (!q || drop(q)))
        add(p);
    return p;
}

void __wrap_free(void *p)
{
    drop(p);
    __real_free(p);
}

static mpv_handle *core;

static void destroyed(void *p)
{
    (void)p;
}

/* Makes the core, with its messages off; 0 on success. */
int rf_init(void)
{
    void *a = talloc_new(NULL), *b = talloc_size(a, 77);
    bool same = TO_HEADER(b)->canary == 0xD3ADB3EF && TO_HEADER(b)->size == 77 &&
                TO_HEADER(b)->parent == TO_HEADER(a) && !TO_HEADER(b)->destructor;
    ta_set_destructor(b, destroyed);
    same = same && TO_HEADER(b)->destructor == destroyed;
    talloc_free(a);
    core = mpv_create();
    if (!same || !core || mpv_set_option_string(core, "terminal", "no") < 0)
        return -1;
    return 0;
}

void rf_done(void)
{
    mpv_terminate_destroy(core);
}

/* What a call left, for the claims of `FileGot`. */
struct left {
    int none;       /* `start` is NULL */
    size_t len;
    int others;     /* new blocks that are live, the result's apart */
    int old_same;   /* the caller's blocks and its strings hold what they held */
    int is_new;     /* the result is a block the call allocated */
    int parent;     /* its talloc parent is `ctx`, or none for NULL */
    int bare;       /* it has no destructor */
    int aligned;    /* to 16 bytes */
    int size;       /* `len + 1` bytes */
    int nul;        /* the byte after the text is 0 */
};

/* `stream_read_file2 (filename, ctx, flags, global, max)`, with `ctx` NULL
   if `bare`. The text is copied to `out`, `cap` bytes at most. */
void rf_read(const char *filename, int bare, int flags, int max, unsigned char *out, size_t cap,
             struct left *l)
{
    struct mpv_global *global = mp_client_get_global(core);
    unsigned char *ctx = talloc_size(NULL, 100), *child = talloc_size(ctx, 256);
    size_t flen = strlen(filename) + 1;
    char *name = __real_malloc(flen), *log = *(char **)global;
    memcpy(name, filename, flen);
    memset(ctx, 0x5a, 100);
    memset(child, 0xa5, 256);

    mades = 0;
    lost = false;
    watching = true;
    struct bstr r = stream_read_file2(name, bare ? NULL : ctx, flags, global, max);
    watching = false;

    memset(l, 0, sizeof(*l));
    l->none = !r.start;
    l->len = r.len;
    l->old_same = !memcmp(name, filename, flen) && *(char **)global == log &&
                  talloc_get_size(ctx) == 100 && talloc_get_size(child) == 256;
    for (int i = 0; i < 100; i++)
        l->old_same &= ctx[i] == 0x5a;
    for (int i = 0; i < 256; i++)
        l->old_same &= child[i] == 0xa5;
    struct ta_header *h = r.start ? TO_HEADER(r.start) : NULL;
    l->others = lost ? MOST : mades;
    for (int i = 0; i < mades; i++)
        if (h && made[i] == (void *)h) {
            l->is_new = 1;
            l->others--;
        }
    /* The caller's own child is still there, and nothing else under ctx. */
    int children = 0;
    for (struct ta_header *c = TO_HEADER(ctx)->child; c; c = c->next)
        children++;
    l->old_same &= children == 1 + (h && !bare);
    if (h) {
        l->parent = bare ? !h->parent && !h->prev && !h->next
                         : TO_HEADER(ctx)->child == h && h->parent == TO_HEADER(ctx);
        l->bare = !h->destructor;
        l->aligned = (uintptr_t)r.start % 16 == 0;
        l->size = talloc_get_size(r.start) == r.len + 1;
        l->nul = l->size && !r.start[r.len];
        memcpy(out, r.start, r.len < cap ? r.len : cap);
        if (bare)
            talloc_free(r.start);
    }
    talloc_free(ctx);
    __real_free(name);
}
