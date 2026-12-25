/* What `resize_append` leaves in a talloc buffer, which its theorem claims
   (`Equiv.TaSpace`, equiv/Equiv/TaSpace.lean; src/equiv/taroom.rs), checked
   against mpv's own misc/bstr.c and ta/ta.c (rmpv formal/.mpv), compiled as
   they are: this file includes them.

   The claim, for a `struct bstr` `s` whose `start` is NULL with no bytes or
   a talloc allocation that holds its `len` bytes first, where the allocation
   holds at most max(2^20, 2 * len + 1) bytes (`TaFits`), `len` is below 2^21
   (`TaRoom`) and `min` is at most 2^20. After `resize_append(ctx, s, min)`:
   - `s->len` is as it was, and the first `len` bytes at `s->start` too;
   - the allocation at `s->start` holds `len + min` bytes or more, or
     `s->start` is NULL and `len + min` is 0 (`TaSpace`);
   - it holds at most max(2^20, 2 * (len + min) + 1) bytes (`TaFits` of the
     bytes and the room);
   - where nothing had to move, `s->start` is the pointer it was; where the
     buffer was NULL, the new one is a child of `ctx`; elsewhere its parent is
     the parent it had (`TaGrown`).

   The cases are bound_check.c's: NULL and every buffer of at most 24 bytes,
   with every count it can hold and every `min` of at most 24; and buffers
   near 2^19, 2^20 and 2^21 bytes, with held counts near 0, half the size and
   the size, and a `min` near 0, the room left, the size, 2^19 and 2^20. A
   case whose assumptions do not hold is counted and not judged.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     cc -std=c11 -O2 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$B/common \
       -o room_check docs/research/tabuf-check/room_check.c \
       $M/common/common.c $M/ta/ta_talloc.c $M/ta/ta_utils.c -lavutil -lm
     ./room_check
   With gcc 13.3 and glibc 2.39 on x86-64:
     cases: 9882, judged: 9583, moved: 4795, differ: 0
   It exits with 0. Built with -DPLANT=1, `talloc_realloc_size` gives one
   byte less than `resize_append` asks for: 382 cases differ, those where
   that byte is the room asked for. Built with -DPLANT=2, it allocates a new
   buffer and copies nothing: 6030 cases differ. Either way the program
   exits with 1. */
/* ta.c first: it includes ta.h without the wrappers that name each
   allocation's source line, which bstr.c's calls then do without. */
#include "ta/ta.c"
#ifdef PLANT
#include "ta/ta_talloc.h"
#undef talloc_realloc_size
#if PLANT == 1
#define talloc_realloc_size(ctx, p, n) ta_xrealloc_size(ctx, p, (n) ? (n) - 1 : 0)
#else
#define talloc_realloc_size(ctx, p, n) ta_xalloc_size(ctx, n)
#endif
#endif
#include "misc/bstr.c"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#define MIB ((size_t)1 << 20)

static size_t fits(size_t n)
{
    return 2 * n + 1 > MIB ? 2 * n + 1 : MIB;
}

/* The parent of the allocation at `p`: ta.c keeps it in the first of a
   parent's children only. */
static void *parent_of(void *p)
{
    struct ta_header *h = get_header(p);
    while (h->prev)
        h = h->prev;
    return h->parent ? PTR_FROM_HEADER(h->parent) : NULL;
}

static unsigned long n_cases, n_judged, n_moved, n_differ;

/* One case: a buffer of `size` bytes holding `held` (or NULL, `null`), and
   room asked for `min` bytes. */
static void run(bool null, size_t size, size_t held, size_t min)
{
    n_cases++;
    if (held > size || size > fits(held) || held >= 2 * MIB || min > MIB)
        return;
    n_judged++;
    void *root = talloc_new(NULL), *owner = talloc_new(root), *ctx = talloc_new(root);
    unsigned char *buf = null ? NULL : ta_alloc_size(owner, size);
    for (size_t i = 0; i < size; i++)
        buf[i] = (unsigned char)(i * 7 + 1);
    bstr s = {buf, held};

    resize_append(ctx, &s, min);

    bool ok = s.len == held;
    if (s.start) {
        size_t after = ta_get_size(s.start);
        ok = ok && after >= held + min && after <= fits(held + min);
        for (size_t i = 0; ok && i < held; i++)
            ok = s.start[i] == (unsigned char)(i * 7 + 1);
        ok = ok && parent_of(s.start) == (null ? ctx : owner);
        ok = ok && (size - held < min || s.start == buf);
    } else {
        ok = ok && null && held + min == 0;
    }
    n_moved += s.start != buf;
    n_differ += !ok;
    if (!ok && n_differ <= 5) {
        printf("%s%zu (%zu) + %zu: size %zu, len %zu: DIFFERS\n", null ? "NULL " : "", size, held,
               min, s.start ? ta_get_size(s.start) : 0, s.len);
    }
    talloc_free(root);
}

/* `x + d` where it is a count of at least 0 and at most `top`. */
static bool near(size_t x, long d, size_t top, size_t *out)
{
    if ((d < 0 && x < (size_t)-d) || x + (size_t)d > top)
        return false;
    *out = x + (size_t)d;
    return true;
}

int main(void)
{
    for (size_t min = 0; min <= 24; min++)
        run(true, 0, 0, min);
    run(true, 0, 0, MIB);
    for (size_t size = 0; size <= 24; size++) {
        for (size_t held = 0; held <= size; held++) {
            for (size_t min = 0; min <= 24; min++)
                run(false, size, held, min);
        }
    }
    const size_t sizes[] = {MIB / 2 - 1, MIB / 2, MIB / 2 + 1, MIB - 1, MIB, MIB + 1,
                            2 * MIB - 1, 2 * MIB, 2 * MIB + 1};
    for (size_t i = 0; i < sizeof(sizes) / sizeof(sizes[0]); i++) {
        size_t size = sizes[i];
        const size_t held_bases[] = {0, size / 2, size};
        for (int b = 0; b < 3; b++) {
            for (long d = -2; d <= 2; d++) {
                size_t held, min;
                if (!near(held_bases[b], d, size, &held))
                    continue;
                const size_t min_bases[] = {0, size - held, size, MIB / 2, MIB};
                for (int k = 0; k < 5; k++) {
                    for (long e = -2; e <= 2; e++) {
                        if (near(min_bases[k], e, MIB, &min))
                            run(false, size, held, min);
                    }
                }
            }
        }
    }
    printf("cases: %lu, judged: %lu, moved: %lu, differ: %lu\n", n_cases, n_judged, n_moved,
           n_differ);
    return n_differ != 0;
}
