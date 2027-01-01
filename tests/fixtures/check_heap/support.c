/* What the heap fixture links: a talloc whose header begins as mpv's does,
   with the parent in the first child only. */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "ta/ta.h"

struct head {
    size_t size;
    struct head *prev, *next, *child, *parent;
    void *pad;
};

static struct head *head_of(void *p) { return p ? (struct head *)p - 1 : NULL; }

static void unlink_head(struct head *h)
{
    if (h->parent) {
        h->parent->child = h->next;
        if (h->next)
            h->next->parent = h->parent;
    }
    if (h->prev)
        h->prev->next = h->next;
    if (h->next)
        h->next->prev = h->prev;
    h->prev = h->next = h->parent = NULL;
}

void ta_set_parent(void *ptr, void *ta_parent)
{
    struct head *h = head_of(ptr), *p = head_of(ta_parent);
    if (!h)
        return;
    unlink_head(h);
    if (p) {
        h->next = p->child;
        if (h->next) {
            h->next->prev = h;
            h->next->parent = NULL;
        }
        p->child = h;
        h->parent = p;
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
    while (h->child)
        ta_free(h->child + 1);
    unlink_head(h);
    free(h);
}

size_t ta_get_size(void *ptr) { return ptr ? head_of(ptr)->size : 0; }

char *ta_asprintf(void *ta_parent, const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    char *s = ta_alloc_size(ta_parent, n + 1);
    if (!s)
        abort();
    va_start(ap, fmt);
    vsnprintf(s, n + 1, fmt, ap);
    va_end(ap);
    return s;
}
