/* The contract `Equiv.Host.strList` (equiv/Equiv/StrList.lean;
   src/equiv/links.rs, `mp_get_lavf_protocols` and
   `mp_get_lavf_demuxers`), checked against mpv's own
   common/av_common.c and ta/ta.c (rmpv formal/.mpv) and the system's
   libavformat.

   The contract, in plain words: the C callee returns a new talloc array
   under NULL with no destructor. It holds one pointer per name and then
   NULL. Each pointer points to a C string that is a talloc allocation
   under the array, with no destructor. The names are the ones the
   world's method of the same name returns, in the same order. There are
   fewer than 4096 of them, each shorter than 4096 bytes: the theorems
   of the functions that copy the names into a list of their own need a
   bound, as the model has no allocation of 64 MiB or more. The call
   allocates nothing else that stays live, and changes no allocation it
   did not make. In the model this holds where the call starts in a
   memory whose every block names as its parent, if any, a block of the
   memory (`Equiv.ParentsIn`, which the contract takes): the model's
   `ta_realloc_size` gives every block that names the array as its
   parent the array's new block, so a block that named a number the
   array takes would change. Then every block's parent is in the memory
   after the call too: the array has none, the strings name the array.

   The world's method, in the port: `rmpv_stream::real::avio` asks the
   libavformat the embedding program installs (`AvFormat::protocols`,
   `AvFormat::demuxers`), whose documented answer is the names that
   `avio_enum_protocols (&opaque, 0)` and `av_demuxer_iterate` give, in
   their order. This file's `world_protocols` and `world_demuxers` are
   that answer, written out in C.

   The check: the two C callees, compiled from mpv's text (the build
   below cuts them out of common/av_common.c), run once each. The check
   then compares their lists with the world's names, one by one, and
   reads each talloc header (ta.c is included, so its header struct is
   visible): the array's parent is none, each string's parent is the
   array, and no destructor is set. It counts the names and measures the
   longest. The link wraps malloc, calloc,
   realloc and free to count the blocks the allocator holds: after the
   call, the new blocks are exactly the array and its strings; after
   `talloc_free` of the array, none of them is left.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     sed -n '/^char \*\*mp_get_lavf_demuxers(void)/,/^}/p;/^char \*\*mp_get_lavf_protocols(void)/,/^}/p' \
       $M/common/av_common.c > lavf_lists.inc
     cc -std=c11 -O2 -D_GNU_SOURCE -I$B -I$M -I. \
       -Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free \
       -o lavf_list_check docs/research/contract-check/lavf_list_check.c \
       $M/ta/ta_talloc.c $M/ta/ta_utils.c -lavformat -lavutil
     ./lavf_list_check
   It prints, with gcc 13.3, glibc 2.39 and libavformat 60.16.100 on
   x86-64:
     protocols: 40 names, 0 differ, longest 10 bytes, frame ok
     demuxers: 354 names, 0 differ, longest 23 bytes, frame ok
   and exits with 0. Built with -DPLANT=1, a planted bug in the world:
   it lists the output protocols (`avio_enum_protocols (&opaque, 1)`).
   Then the names differ, and it prints
     protocols: 40 names, 40 differ, longest 10 bytes, frame ok
     demuxers: 354 names, 0 differ, longest 23 bytes, frame ok
   and exits with 1. Built with -DPLANT=2, a planted bug in the C side:
   its strings are allocated under NULL, not under the array. Then it
   prints
     protocols: 40 names, 0 differ, longest 10 bytes, string 0: parent is not the array
     demuxers: 354 names, 0 differ, longest 23 bytes, string 0: parent is not the array
   and exits with 1. Built with -DPLANT=3, a planted bug in the C side:
   with each string it allocates a copy under NULL that nothing frees.
   Then it prints
     protocols: 40 names, 0 differ, longest 10 bytes, the call left 81 new blocks, not 41
     demuxers: 354 names, 0 differ, longest 23 bytes, the call left 709 new blocks, not 355
   and exits with 1. Built with -DPLANT=4, a libavformat whose first
   protocol has a name of 4096 bytes, on both sides. Then it prints
     protocols: 40 names, 0 differ, longest 4096 bytes, a name is too long
     demuxers: 354 names, 0 differ, longest 23 bytes, frame ok
   and exits with 1. Built with -DPLANT=5, a libavformat that gives each
   demuxer 12 times, on both sides. Then it prints
     protocols: 40 names, 0 differ, longest 10 bytes, frame ok
     demuxers: 4248 names, 0 differ, longest 23 bytes, too many names
   and exits with 1. */
#include "ta/ta.c"
#include "ta/ta_talloc.h"

#include <libavformat/avformat.h>
#include <libavformat/avio.h>

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The blocks the allocator holds: the wrappers count them. */
static long n_held;

void *__real_malloc(size_t size);
void *__real_calloc(size_t count, size_t size);
void *__real_realloc(void *ptr, size_t size);
void __real_free(void *ptr);
void *__wrap_malloc(size_t size)
{
    void *p = __real_malloc(size);
    n_held += p != NULL;
    return p;
}
void *__wrap_calloc(size_t count, size_t size)
{
    void *p = __real_calloc(count, size);
    n_held += p != NULL;
    return p;
}
void *__wrap_realloc(void *ptr, size_t size)
{
    void *p = __real_realloc(ptr, size);
    if (p && !ptr)
        n_held++;
    if (!size && ptr && !p)
        n_held--;
    return p;
}
void __wrap_free(void *ptr)
{
    n_held -= ptr != NULL;
    __real_free(ptr);
}

#if defined(PLANT) && PLANT == 2
/* The planted bug of the C side: each string under NULL. */
#undef talloc_strdup
#define talloc_strdup(ctx, s) ta_xstrdup(NULL, s)
#elif defined(PLANT) && PLANT == 3
/* The planted bug of the C side: with each string, a copy under NULL
   that nothing frees. */
#undef talloc_strdup
#define talloc_strdup(ctx, s) (ta_xstrdup(NULL, s), ta_xstrdup(ctx, s))
#endif

#if defined(PLANT) && PLANT == 4
/* The planted libavformat: the first protocol's name is too long. */
static const char *long_name(void **opaque, int output)
{
    static char name[4097];
    void *was = *opaque;
    const char *next = avio_enum_protocols(opaque, output);
    if (was || !next)
        return next;
    memset(name, 'a', sizeof(name) - 1);
    return name;
}
#define avio_enum_protocols long_name
#elif defined(PLANT) && PLANT == 5
/* The planted libavformat: it goes over its demuxers 12 times. */
static int n_walks;
static const AVInputFormat *many(void **iter)
{
    if (!*iter)
        n_walks = 0;
    const AVInputFormat *next = av_demuxer_iterate(iter);
    if (!next && ++n_walks < 12) {
        *iter = NULL;
        next = av_demuxer_iterate(iter);
    }
    return next;
}
#define av_demuxer_iterate many
#endif

/* mpv's mp_get_lavf_demuxers and mp_get_lavf_protocols, cut out of
   common/av_common.c by the build. */
#include "lavf_lists.inc"

#if defined(PLANT) && (PLANT == 2 || PLANT == 3)
#undef talloc_strdup
#define talloc_strdup ta_xstrdup
#endif

/* The contract's bounds of the names and of the bytes of one. */
enum { MANY = 4096, LONG = 4096 };

enum { MAX_NAMES = 4 * MANY };

/* The world's names: what `AvFormat::protocols` returns. */
static int world_protocols(const char **out)
{
    int n = 0;
    void *opaque = NULL;
    const char *name;
#if defined(PLANT) && PLANT == 1
    const int output = 1;
#else
    const int output = 0;
#endif
    while ((name = avio_enum_protocols(&opaque, output)) && n < MAX_NAMES)
        out[n++] = name;
    return n;
}

/* The world's names: what `AvFormat::demuxers` returns. */
static int world_demuxers(const char **out)
{
    int n = 0;
    void *iter = NULL;
    const AVInputFormat *cur;
    while ((cur = av_demuxer_iterate(&iter)) && n < MAX_NAMES)
        out[n++] = cur->name;
    return n;
}

/* The parent of the header `h`, as talloc keeps it: on the first of a
   list of siblings only. */
static struct ta_header *parent_of(struct ta_header *h)
{
    while (h->prev)
        h = h->prev;
    return h->parent;
}

/* Checks the list `list`, which the C callee returned, against the
   world's `n` names `names`, and the blocks the call left (`made`).
   Prints one line; returns whether it all holds. */
static int check(const char *what, char **list, const char **names, int n, long made)
{
    int len = 0;
    while (list[len])
        len++;
    int differ = len > n ? len - n : n - len;
    for (int i = 0; i < len && i < n; i++)
        differ += strcmp(list[i], names[i]) != 0;
    size_t longest = 0;
    for (int i = 0; i < len; i++)
        longest = strlen(list[i]) > longest ? strlen(list[i]) : longest;
    /* Why the frame does not hold, or NULL where it does. */
    const char *bad = NULL;
    static char why[128];
    struct ta_header *h = get_header(list);
    if (parent_of(h)) {
        bad = "the array has a parent";
    } else if (h->destructor) {
        bad = "the array has a destructor";
    } else if (ta_get_size(list) < sizeof(char *) * (size_t)(len + 1)) {
        bad = "the array is too small";
    } else if (len >= MANY) {
        bad = "too many names";
    } else if (longest >= LONG) {
        bad = "a name is too long";
    } else if (made != len + 1) {
        snprintf(why, sizeof(why), "the call left %ld new blocks, not %d", made, len + 1);
        bad = why;
    } else {
        for (int i = 0; i < len && !bad; i++) {
            struct ta_header *s = get_header(list[i]);
            if (parent_of(s) != h) {
                snprintf(why, sizeof(why), "string %d: parent is not the array", i);
                bad = why;
            } else if (s->destructor) {
                snprintf(why, sizeof(why), "string %d: has a destructor", i);
                bad = why;
            }
        }
    }
    long before_free = n_held;
    talloc_free(list);
    if (!bad && n_held != before_free - made)
        bad = "freeing the array left blocks";
    const char *frame = bad ? bad : "frame ok";
    printf("%s: %d names, %d differ, longest %zu bytes, %s\n", what, len, differ, longest, frame);
    return differ == 0 && !bad;
}

int main(void)
{
    static const char *names[MAX_NAMES];
    int ok = 1;

    int n = world_protocols(names);
    long held = n_held;
    char **list = mp_get_lavf_protocols();
    ok &= check("protocols", list, names, n, n_held - held);

    n = world_demuxers(names);
    held = n_held;
    list = mp_get_lavf_demuxers();
    ok &= check("demuxers", list, names, n, n_held - held);

    return ok ? 0 : 1;
}
