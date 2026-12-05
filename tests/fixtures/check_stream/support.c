/* What the stream fixture links: a small talloc with parents, sizes and
   destructors, and a log that prints nothing. */
#include <stdlib.h>
#include <string.h>

#include "common/msg.h"
#include "ta/ta.h"

struct head {
    size_t size;
    struct head *parent, *child, *next;
    void (*destructor)(void *);
};

static struct head *head_of(void *p) { return p ? (struct head *)p - 1 : NULL; }

static void unlink_head(struct head *h)
{
    if (!h->parent)
        return;
    struct head **at = &h->parent->child;
    while (*at != h)
        at = &(*at)->next;
    *at = h->next;
    h->parent = h->next = NULL;
}

void ta_set_parent(void *ptr, void *ta_parent)
{
    struct head *h = head_of(ptr), *p = head_of(ta_parent);
    if (!h)
        return;
    unlink_head(h);
    if (p) {
        h->parent = p;
        h->next = p->child;
        p->child = h;
    }
}

void *ta_alloc_size(void *ta_parent, size_t size)
{
    struct head *h = malloc(sizeof *h + size);
    if (!h)
        return NULL;
    *h = (struct head){.size = size};
    ta_set_parent(h + 1, ta_parent);
    return h + 1;
}

void *ta_zalloc_size(void *ta_parent, size_t size)
{
    void *p = ta_alloc_size(ta_parent, size);
    return p ? memset(p, 0, size) : NULL;
}

void ta_free(void *ptr)
{
    struct head *h = head_of(ptr);
    if (!h)
        return;
    if (h->destructor)
        h->destructor(ptr);
    while (h->child)
        ta_free(h->child + 1);
    unlink_head(h);
    free(h);
}

bool ta_set_destructor(void *ptr, void (*destructor)(void *))
{
    if (!ptr)
        return false;
    head_of(ptr)->destructor = destructor;
    return true;
}

size_t ta_get_size(void *ptr) { return ptr ? head_of(ptr)->size : 0; }

static const int null_log;
struct mp_log *const mp_null_log = (struct mp_log *)&null_log;

void mp_msg(struct mp_log *log, int lev, const char *format, ...)
{
    (void)log;
    (void)lev;
    (void)format;
}

int outside(int x) { return x; }
