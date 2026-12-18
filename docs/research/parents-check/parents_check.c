/* The hypothesis `Equiv.ParentsIn` (equiv/Equiv/Parents.lean;
   src/equiv/parents.rs), checked against mpv's own ta/ta.c and
   misc/bstr.c (rmpv formal/.mpv), compiled as they are: this file
   includes them, and the link wraps malloc, calloc, realloc and free to
   keep the set of blocks the allocator holds.

   The hypothesis, in plain words: every block, live or freed, of any
   kind, names as its parent, if it has one, a block the memory holds.
   The theorem of a function that frees an allocation (`bstr_decode_hex`,
   `stream_env.c`'s `open2`), or calls by name one that frees an
   allocation it made (`stream_memory.c`'s `open2`), assumes it: the C
   model's `ta_free` frees every live allocation whose chain of parents
   reaches the block freed, so an allocation that named a block the
   memory does not hold yet would be freed with the new one; and the
   model's `ta_realloc_size` gives every block whose parent is the
   allocation it moves the new block as its parent, so a block that
   named that number would change with it.

   Why it holds: talloc sets a parent only to a live allocation
   (`ta_alloc_size`, `ta_set_parent`), and `ta_free` frees an
   allocation's children, and theirs, before the allocation itself.
   `ta_realloc_size` may move an allocation, and then it sets its
   children's link to the new place.

   The check: a seeded random walk of 20000 calls on a pool of live
   allocations: `ta_alloc_size` and `ta_zalloc_size` under a member of
   the pool or under none, `ta_set_parent` to a member or to none (never
   to one of the allocation's own descendants, which ta.c forbids),
   `ta_realloc_size`, `ta_free`, and `bstr_decode_hex` under a member or
   none, on hex text that is valid or has a bad byte. After each call,
   every block the allocator holds (a block from malloc, calloc or
   realloc and not freed: talloc's headers) has as its parent, read the
   way talloc keeps it (on the first of a list of siblings), no block or
   a block the allocator holds. The model's `q < m.blocks.size` follows:
   its array of blocks only grows, and holds every block allocated. A
   freed block, or one that is not talloc's, has no counterpart here: in
   the model a new block has no parent (`Mem.alloc`), a parent is set
   only from a live talloc allocation (`Talloc.setParent` of
   `Talloc.block`) or, where `ta_realloc_size` moves an allocation, to
   the new block, and freeing keeps the parent, so its parent is in the
   memory too.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     cc -std=c11 -O2 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$B/common \
       -Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free \
       -o parents_check docs/research/parents-check/parents_check.c \
       $M/common/common.c $M/ta/ta_talloc.c $M/ta/ta_utils.c -lavutil -lm
     ./parents_check
   It prints, with gcc 13.3 and glibc 2.39 on x86-64:
     calls: 20000 (alloc 3998, set_parent 3899, realloc 3636, free 3987, decode_hex 4018: true 2207)
     parent links checked: 69439, largest pool: 37, broken: 0
   and exits with 0. Built with -DPLANT, a planted bug: the walk's
   `ta_free` frees the allocation's own block and not its children's.
   Then the check finds a live allocation whose parent the allocator no
   longer holds, and prints
     broken after call 22: a live allocation's parent is not held
   and exits with 1. */
/* ta.c first: it includes ta.h without the wrappers that name each
   allocation's source line, which bstr.c's calls then do without. */
#include "ta/ta.c"
#include "misc/bstr.c"

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The blocks the allocator holds: the wrappers keep them. */
enum { MAX_HELD = 4096 };
static void *held[MAX_HELD];
static int n_held;

static void hold(void *p)
{
    if (!p)
        return;
    if (n_held == MAX_HELD) {
        printf("more than %d blocks held\n", MAX_HELD);
        exit(2);
    }
    held[n_held++] = p;
}

static void release(void *p)
{
    for (int i = 0; i < n_held; i++) {
        if (held[i] == p) {
            held[i] = held[--n_held];
            return;
        }
    }
}

static int is_held(const void *p)
{
    for (int i = 0; i < n_held; i++) {
        if (held[i] == p)
            return 1;
    }
    return 0;
}

void *__real_malloc(size_t size);
void *__real_calloc(size_t count, size_t size);
void *__real_realloc(void *ptr, size_t size);
void __real_free(void *ptr);
void *__wrap_malloc(size_t size)
{
    void *p = __real_malloc(size);
    hold(p);
    return p;
}
void *__wrap_calloc(size_t count, size_t size)
{
    void *p = __real_calloc(count, size);
    hold(p);
    return p;
}
void *__wrap_realloc(void *ptr, size_t size)
{
    void *p = __real_realloc(ptr, size);
    if (p) {
        release(ptr);
        hold(p);
    }
    return p;
}
void __wrap_free(void *ptr)
{
    release(ptr);
    __real_free(ptr);
}

/* The parent of the header `h`, as talloc keeps it: on the first of a
   list of siblings only. */
static struct ta_header *parent_of(struct ta_header *h)
{
    while (h->prev)
        h = h->prev;
    return h->parent;
}

static long links;

/* Whether every held block's parent is none or a held block. */
static int parents_held(void)
{
    for (int i = 0; i < n_held; i++) {
        struct ta_header *p = parent_of(held[i]);
        if (p) {
            links++;
            if (!is_held(p))
                return 0;
        }
    }
    return 1;
}

/* The walk's live allocations, as talloc's callers name them. */
enum { MAX_POOL = 512 };
static void *pool[MAX_POOL];
static int n_pool, most;

static uint64_t seed = 88172645463325252u;
static unsigned rnd(unsigned n)
{
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return (unsigned)(seed % n);
}

/* A member of the pool, or none one time in `none_in`. */
static void *pick(unsigned none_in)
{
    if (!n_pool || rnd(none_in) == 0)
        return NULL;
    return pool[rnd(n_pool)];
}

static void add(void *p)
{
    if (p && n_pool < MAX_POOL)
        pool[n_pool++] = p;
    if (n_pool > most)
        most = n_pool;
}

/* Drops the members the last call freed. */
static void prune(void)
{
    for (int i = 0; i < n_pool;) {
        if (is_held(PTR_TO_HEADER(pool[i])))
            i++;
        else
            pool[i] = pool[--n_pool];
    }
}

/* Whether `a` is `p` or one of its ancestors. */
static int is_ancestor(void *a, void *p)
{
    for (struct ta_header *h = p ? PTR_TO_HEADER(p) : NULL; h; h = parent_of(h)) {
        if (PTR_FROM_HEADER(h) == a)
            return 1;
    }
    return 0;
}

static void walk_free(void *p)
{
#ifdef PLANT
    /* The planted bug: the allocation's own block is unlinked and freed,
       its children are not. */
    ta_set_parent(p, NULL);
    free(PTR_TO_HEADER(p));
#else
    ta_free(p);
#endif
}

static int n_alloc, n_set, n_realloc, n_free, n_hex, n_hex_true;

static void step(void)
{
    switch (rnd(5)) {
    case 0: {
        void *parent = pick(4);
        add(rnd(2) ? ta_alloc_size(parent, rnd(64)) : ta_zalloc_size(parent, rnd(64)));
        n_alloc++;
        break;
    }
    case 1: {
        void *p = pick(1u << 30);
        void *parent = pick(4);
        if (p && !is_ancestor(p, parent))
            ta_set_parent(p, parent);
        n_set++;
        break;
    }
    case 2: {
        if (!n_pool)
            break;
        int i = (int)rnd(n_pool);
        void *p = ta_realloc_size(NULL, pool[i], 1 + rnd(256));
        if (p)
            pool[i] = p;
        n_realloc++;
        break;
    }
    case 3: {
        void *p = pick(1u << 30);
        if (p)
            walk_free(p);
        n_free++;
        break;
    }
    default: {
        static const char digits[] = "0123456789abcdefABCDEF";
        char hex[33];
        unsigned len = rnd(sizeof hex);
        for (unsigned i = 0; i < len; i++)
            hex[i] = digits[rnd(sizeof digits - 1)];
        if (len && rnd(2))
            hex[rnd(len)] = "g /x"[rnd(4)];
        hex[len] = '\0';
        bstr out = {0};
        if (bstr_decode_hex(pick(4), bstr0(hex), &out)) {
            add(out.start);
            n_hex_true++;
        }
        n_hex++;
        break;
    }
    }
}

int main(void)
{
    enum { CALLS = 20000 };
    for (int i = 0; i < CALLS; i++) {
        step();
        prune();
        if (!parents_held()) {
            printf("broken after call %d: a live allocation's parent is not held\n", i + 1);
            return 1;
        }
    }
    printf("calls: %d (alloc %d, set_parent %d, realloc %d, free %d, decode_hex %d: true %d)\n",
           CALLS, n_alloc, n_set, n_realloc, n_free, n_hex, n_hex_true);
    printf("parent links checked: %ld, largest pool: %d, broken: 0\n", links, most);
    return 0;
}
