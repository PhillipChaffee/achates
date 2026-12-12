/* What the template for a talloc buffer that grows (src/equiv/tabuf.rs,
   equiv/Equiv/TaBuf.lean) claims of `bstr_xappend`, checked against
   mpv's own misc/bstr.c and ta/ta.c (rmpv formal/.mpv), compiled as they
   are: this file includes them, and the link wraps malloc, calloc,
   realloc and free to count the allocator's calls.

   The theorem's hypotheses: `s->start` is NULL with `s->len` 0, or the
   start of a live talloc allocation whose first `s->len` bytes are the
   vector's (`TaBstr`), and the appended bytes are in another allocation
   than `*s` and its buffer (`TaApart`). What it claims of the memory
   after `bstr_xappend(ctx, s, a)`, which each case checks:
   * `TaBstr`: `s->start` is NULL with `s->len` 0 (nothing appended to
     an empty bstr), or the start of a live talloc allocation whose first
     `s->len` bytes are the old bytes and then those of `a`.
   * `TaGrown`: every allocation but the buffer is still live (its
     destructor did not run) and keeps its size, its parent and its
     bytes, but for the 16 bytes of `*s`; a child of the buffer follows
     the buffer when it moves. Every allocation the call makes and leaves
     live is a talloc allocation: here the buffer, and nothing else.
   Each case also counts the allocator's calls (one malloc for a NULL
   buffer, one realloc to grow an allocation, never a free) and reads the
   buffer's parent after the call: `ctx` for a new buffer, and the old
   parent for one that grows, whatever `ctx` is (ta_realloc_size reads its
   parent argument only for NULL), as the C model's `ta_realloc_size`
   does. A case differs where any of this fails.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     cc -std=c11 -O2 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$B/common \
       -Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free \
       -o xappend_check docs/research/tabuf-check/xappend_check.c \
       $M/common/common.c $M/ta/ta_talloc.c $M/ta/ta_utils.c -lavutil -lm
     ./xappend_check
   A case is `size (held) + appended`: a buffer of `size` bytes holding
   `held`, or NULL, and the bytes appended. It prints, with gcc 13.3 and
   glibc 2.39 on x86-64:
     NULL + 0: TaBstr yes, kept yes, malloc 0, realloc 0, free 0, parent yes, moved no
     NULL + 3: TaBstr yes, kept yes, malloc 1, realloc 0, free 0, parent yes, moved no
     NULL + 3, no ctx: TaBstr yes, kept yes, malloc 1, realloc 0, free 0, parent yes, moved no
     16 (5) + 0: TaBstr yes, kept yes, malloc 0, realloc 0, free 0, parent yes, moved no
     16 (5) + 3: TaBstr yes, kept yes, malloc 0, realloc 0, free 0, parent yes, moved no
     16 (12) + 3: TaBstr yes, kept yes, malloc 0, realloc 0, free 0, parent yes, moved no
     16 (13) + 3: TaBstr yes, kept yes, malloc 0, realloc 1, free 0, parent yes, moved yes
     16 (10) + 10, other ctx: TaBstr yes, kept yes, malloc 0, realloc 1, free 0, parent yes, moved yes
     16 (16) + 1, no ctx: TaBstr yes, kept yes, malloc 0, realloc 1, free 0, parent yes, moved no
     0 (0) + 5: TaBstr yes, kept yes, malloc 0, realloc 1, free 0, parent yes, moved no
     4096 (4096) + 4096: TaBstr yes, kept yes, malloc 0, realloc 1, free 0, parent yes, moved yes
     11 cases, 0 differ
   Built with -DPLANT, two planted bugs in the check's own claims: the
   frame of the struct templates (`UnchangedIn`), under which the call
   makes no block that stays live (no malloc, no realloc), and a buffer
   that grows moving under `ctx`. Then 7 of the 11 cases differ: the two
   that allocate a NULL buffer and the five that grow one; in two of
   those the buffer keeps a parent other than `ctx` ("parent no"). */
/* ta.c first: it includes ta.h without the wrappers that name each
   allocation's source line, which bstr.c's calls then do without. */
#include "ta/ta.c"
#include "misc/bstr.c"

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

/* The allocator's calls, counted between `count_start` and the reads. */
static int n_malloc, n_realloc, n_free;
void *__real_malloc(size_t size);
void *__real_calloc(size_t count, size_t size);
void *__real_realloc(void *ptr, size_t size);
void __real_free(void *ptr);
void *__wrap_malloc(size_t size)
{
    n_malloc++;
    return __real_malloc(size);
}
void *__wrap_calloc(size_t count, size_t size)
{
    n_malloc++;
    return __real_calloc(count, size);
}
void *__wrap_realloc(void *ptr, size_t size)
{
    n_realloc++;
    return __real_realloc(ptr, size);
}
void __wrap_free(void *ptr)
{
    n_free++;
    __real_free(ptr);
}

/* A `struct bstr` inside a talloc allocation, between two members the
   call must not touch. */
struct holder {
    uint64_t before;
    struct bstr b;
    uint64_t after;
};

/* The allocations a case makes besides the buffer, with what they were
   before the call. */
#define MAX_TRACKED 8
#define MAX_BYTES 8192
struct tracked {
    void *ptr;
    size_t size;
    void *parent;
    unsigned char bytes[MAX_BYTES];
    bool freed;
};
static struct tracked tracked[MAX_TRACKED];
static int n_tracked;

/* The parent of `ptr`, or NULL: talloc keeps it on the first child of a
   list of siblings only. */
static void *parent_of(void *ptr)
{
    struct ta_header *h = get_header(ptr);
    while (h->prev)
        h = h->prev;
    return h->parent ? PTR_FROM_HEADER(h->parent) : NULL;
}

static void on_free(void *ptr)
{
    for (int i = 0; i < n_tracked; i++) {
        if (tracked[i].ptr == ptr)
            tracked[i].freed = true;
    }
}

static void track(void *ptr)
{
    struct tracked *t = &tracked[n_tracked++];
    t->ptr = ptr;
    t->size = ta_get_size(ptr);
    t->parent = parent_of(ptr);
    memcpy(t->bytes, ptr, t->size);
    t->freed = false;
    ta_set_destructor(ptr, on_free);
}

/* Whether the allocation `t` is as it was, but for the bytes of `*s` and
   the parent of a child of the buffer, which must be `child_parent`. */
static bool kept(const struct tracked *t, struct holder *h, void *child, void *child_parent)
{
    if (t->freed || ta_get_size(t->ptr) != t->size)
        return false;
    void *want_parent = t->ptr == child ? child_parent : t->parent;
    if (parent_of(t->ptr) != want_parent)
        return false;
    size_t lo = offsetof(struct holder, b), hi = lo + sizeof(struct bstr);
    for (size_t j = 0; j < t->size; j++) {
        bool in_s = t->ptr == (void *)h && j >= lo && j < hi;
        if (!in_s && ((unsigned char *)t->ptr)[j] != t->bytes[j])
            return false;
    }
    return true;
}

enum ctx_kind { CTX_ROOT, CTX_NULL, CTX_OTHER };

struct xcase {
    const char *name;
    int buf_size; /* -1: `s->start` is NULL */
    int len;      /* bytes the buffer holds */
    int n;        /* bytes appended */
    enum ctx_kind ctx;
};

static int differ;

static void run(const struct xcase *c)
{
    n_tracked = 0;
    void *root = talloc_new(NULL);
    void *other = talloc_new(root);
    struct holder *h = talloc_zero(root, struct holder);
    h->before = 0x1111111111111111u;
    h->after = 0x2222222222222222u;
    unsigned char *buf = NULL;
    void *child = NULL;
    if (c->buf_size >= 0) {
        buf = ta_alloc_size(root, c->buf_size);
        for (int i = 0; i < c->buf_size; i++)
            buf[i] = (unsigned char)('a' + i % 26);
        child = ta_alloc_size(buf, 8);
        memset(child, 'c', 8);
    }
    h->b = (struct bstr){buf, c->len};
    unsigned char *src = ta_alloc_size(root, c->n);
    for (int i = 0; i < c->n; i++)
        src[i] = (unsigned char)('A' + i % 26);
    /* Allocated after the buffer, so that it cannot grow in place. */
    void *sib = ta_alloc_size(root, 32);
    memset(sib, 's', 32);
    static unsigned char want[2 * MAX_BYTES];
    if (c->len)
        memcpy(want, buf, c->len);
    memcpy(want + c->len, src, c->n);
    track(root);
    track(other);
    track(h);
    track(src);
    track(sib);
    if (child)
        track(child);
    void *ctx = c->ctx == CTX_ROOT ? root : c->ctx == CTX_OTHER ? other : NULL;
    void *old_parent = buf ? parent_of(buf) : NULL;

    n_malloc = n_realloc = n_free = 0;
    bstr_xappend(ctx, &h->b, (struct bstr){src, c->n});
    int calls_malloc = n_malloc, calls_realloc = n_realloc, calls_free = n_free;

    bool from_null = !buf && c->n > 0;
    bool grows = buf && c->n > 0 && (size_t)c->len + c->n + 1 > (size_t)c->buf_size;
    size_t want_len = (size_t)c->len + c->n;
    bool ta_bstr = !buf && !c->n
        ? h->b.start == NULL && h->b.len == 0
        : h->b.start != NULL && h->b.len == want_len && ta_get_size(h->b.start) >= want_len
            && memcmp(h->b.start, want, want_len) == 0;
    bool all_kept = true;
    for (int i = 0; i < n_tracked; i++)
        all_kept &= kept(&tracked[i], h, child, h->b.start);
#ifdef PLANT
    int want_malloc = 0, want_realloc = 0;
    void *want_bparent = from_null || grows ? ctx : old_parent;
#else
    int want_malloc = from_null, want_realloc = grows;
    void *want_bparent = from_null ? ctx : old_parent;
#endif
    bool calls = calls_malloc == want_malloc && calls_realloc == want_realloc && calls_free == 0;
    bool bparent = !h->b.start || parent_of(h->b.start) == want_bparent;
    bool d = !ta_bstr || !all_kept || !calls || !bparent;
    printf("%s: TaBstr %s, kept %s, malloc %d, realloc %d, free %d, parent %s, moved %s%s\n",
           c->name, ta_bstr ? "yes" : "no", all_kept ? "yes" : "no", calls_malloc, calls_realloc,
           calls_free, bparent ? "yes" : "no", buf && h->b.start != buf ? "yes" : "no",
           d ? ", DIFFERS" : "");
    differ += d;

    void *start = h->b.start;
    bool loose = start && parent_of(start) == NULL;
    talloc_free(root);
    if (loose)
        talloc_free(start);
}

int main(void)
{
    const struct xcase cases[] = {
        {"NULL + 0", -1, 0, 0, CTX_ROOT},
        {"NULL + 3", -1, 0, 3, CTX_ROOT},
        {"NULL + 3, no ctx", -1, 0, 3, CTX_NULL},
        {"16 (5) + 0", 16, 5, 0, CTX_ROOT},
        {"16 (5) + 3", 16, 5, 3, CTX_ROOT},
        {"16 (12) + 3", 16, 12, 3, CTX_ROOT},
        {"16 (13) + 3", 16, 13, 3, CTX_ROOT},
        {"16 (10) + 10, other ctx", 16, 10, 10, CTX_OTHER},
        {"16 (16) + 1, no ctx", 16, 16, 1, CTX_NULL},
        {"0 (0) + 5", 0, 0, 5, CTX_ROOT},
        {"4096 (4096) + 4096", 4096, 4096, 4096, CTX_ROOT},
    };
    int n = (int)(sizeof(cases) / sizeof(cases[0]));
    for (int i = 0; i < n; i++)
        run(&cases[i]);
    printf("%d cases, %d differ\n", n, differ);
    return 0;
}
