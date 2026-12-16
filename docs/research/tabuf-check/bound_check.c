/* The bound a talloc buffer's allocation keeps across `bstr_xappend`, which
   the theorem of `bstr_xappend` assumes and gives back (`TaFits`,
   equiv/Equiv/TaBuf.lean; src/equiv/tabuf.rs), checked against mpv's own
   misc/bstr.c and ta/ta.c (rmpv formal/.mpv), compiled as they are: this
   file includes them.

   The claim: if the allocation at `s->start` holds at most
   max(2^20, 2 * s->len + 1) bytes (NULL holds 0), then after
   `bstr_xappend(ctx, s, a)` the allocation at `s->start` holds at most
   max(2^20, 2 * s->len + 1) bytes, with the new `s->len`. So a loop of
   appends keeps it, and with the vector the port gives back below 2^21
   bytes (`TaRoom`) every allocation stays below 2^22 + 2 bytes, under the
   C model's limit of 2^26.

   Why it holds: `resize_append` grows only when `a.len + 1` bytes do not
   fit after `s->len`, to `size + max(a.len + 1, size)`. Where
   `a.len + 1 < size`, the bytes not fitting give `size <= s->len + a.len`,
   so the new size, `2 * size`, is at most twice the new length. Otherwise
   the new size is `size + a.len + 1` with `size <= a.len + 1`, at most
   `2 * a.len + 2`; that is at most twice the new length when `s->len` is
   not 0, and one more when it is.

   The bound the appends round proposed, max(2^20, 2 * s->len), is one byte
   short there: a buffer of 2^19 bytes holding none, with 2^19 bytes
   appended, grows to 2^20 + 1 bytes. Each case says whether that bound
   holds too ("2 len"), where its own assumption held before the call.

   Each case is `size (held) + appended`, a buffer of `size` bytes holding
   `held`, or NULL. The cases: NULL and every buffer of at most 24 bytes,
   with every count it can hold and every count of at most 24 bytes
   appended; and buffers near 2^19, 2^20 and 2^21 bytes, with held counts
   near 0, half the size and the size, and appended counts near 0, the room
   left, the size and 2^19, all below 2^20 (`bstr_xappend`'s theorem
   assumes fewer than 2^20 bytes appended).

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     cc -std=c11 -O2 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$B/common \
       -o bound_check docs/research/tabuf-check/bound_check.c \
       $M/common/common.c $M/ta/ta_talloc.c $M/ta/ta_utils.c -lavutil -lm
     ./bound_check
   It prints each case where a bound breaks, then the totals. With gcc 13.3
   and glibc 2.39 on x86-64:
     524288 (0) + 524288: size 1048577, len 524288, bound 1048577: kept; 2 len 1048576: broken
     524289 (0) + 524289: size 1048579, len 524289, bound 1048579: kept; 2 len 1048578: broken
     1048575 (0) + 1048575: size 2097151, len 1048575, bound 2097151: kept; 2 len 2097150: broken
     cases: 9193, assumption held: 9018, bound kept: 9018, differ: 0
     largest allocation after a call: 4194306 bytes
     2 len: assumption held 8989, kept 8986, broken 3
   The largest allocation is of a buffer that already held more than 2^21
   bytes, which `TaRoom` leaves out.
   It exits with 0. Built with -DPLANT, a planted bug:
   `talloc_realloc_size` asks for half as much again as `resize_append`
   computes. Then 356 of the 9018 cases differ, each with a buffer of
   2^19 - 1 bytes or more, and it exits with 1. */
/* ta.c first: it includes ta.h without the wrappers that name each
   allocation's source line, which bstr.c's calls then do without. */
#include "ta/ta.c"
#ifdef PLANT
#include "ta/ta_talloc.h"
#undef talloc_realloc_size
#define talloc_realloc_size(ctx, p, n) ta_xrealloc_size(ctx, p, (n) + (n) / 2)
#endif
#include "misc/bstr.c"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#define MIB ((size_t)1 << 20)

static size_t max_size(size_t a, size_t b)
{
    return a > b ? a : b;
}

/* The bound of the claim, and the one the appends round proposed. */
static size_t fits(size_t len)
{
    return max_size(MIB, 2 * len + 1);
}
static size_t fits_2len(size_t len)
{
    return max_size(MIB, 2 * len);
}

static unsigned long n_cases, n_held, n_kept, n_differ, n_2len_held, n_2len_kept, n_2len_broken;
static size_t largest;

/* One case: a buffer of `size` bytes holding `held` (or NULL, `null`),
   and `n` bytes appended. A line is printed where a bound breaks. */
static void run(bool null, size_t size, size_t held, size_t n)
{
    n_cases++;
    if (held > size)
        return;
    void *root = talloc_new(NULL);
    unsigned char *buf = NULL;
    if (!null) {
        buf = ta_alloc_size(root, size);
        memset(buf, 'b', size);
    }
    unsigned char *src = ta_alloc_size(root, n ? n : 1);
    memset(src, 'a', n ? n : 1);
    bstr s = {buf, held};
    size_t before = buf ? ta_get_size(buf) : 0;
    bool held_fits = before <= fits(held), held_2len = before <= fits_2len(held);

    bstr_xappend(root, &s, (bstr){src, n});

    size_t after = s.start ? ta_get_size(s.start) : 0;
    if (after > largest)
        largest = after;
    bool kept = after <= fits(s.len), kept_2len = after <= fits_2len(s.len);
    if (held_fits) {
        n_held++;
        n_kept += kept;
        n_differ += !kept || s.len != held + n;
    }
    if (held_2len) {
        n_2len_held++;
        n_2len_kept += kept_2len;
        n_2len_broken += !kept_2len;
    }
    if ((held_fits && !kept) || (held_2len && !kept_2len)) {
        printf("%s%zu (%zu) + %zu: size %zu, len %zu, bound %zu: %s; 2 len %zu: %s%s\n",
               null ? "NULL " : "", size, held, n, after, s.len, fits(s.len),
               held_fits ? (kept ? "kept" : "BROKEN") : "not assumed", fits_2len(s.len),
               held_2len ? (kept_2len ? "kept" : "broken") : "not assumed",
               held_fits && !kept ? ", DIFFERS" : "");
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
    for (size_t n = 0; n <= 24; n++)
        run(true, 0, 0, n);
    for (size_t size = 0; size <= 24; size++) {
        for (size_t held = 0; held <= size; held++) {
            for (size_t n = 0; n <= 24; n++)
                run(false, size, held, n);
        }
    }
    const size_t sizes[] = {MIB / 2 - 1, MIB / 2, MIB / 2 + 1, MIB - 1, MIB, MIB + 1,
                            2 * MIB - 1, 2 * MIB, 2 * MIB + 1};
    const long ds[] = {-2, -1, 0, 1, 2};
    for (size_t i = 0; i < sizeof(sizes) / sizeof(sizes[0]); i++) {
        size_t size = sizes[i];
        size_t held_sizes[16];
        int nh = 0;
        const size_t hbase[] = {0, size / 2, size};
        for (int b = 0; b < 3; b++) {
            for (int d = 0; d < 5; d++) {
                size_t h;
                if (near(hbase[b], ds[d], size, &h)) {
                    bool dup = false;
                    for (int k = 0; k < nh; k++)
                        dup |= held_sizes[k] == h;
                    if (!dup && nh < 16)
                        held_sizes[nh++] = h;
                }
            }
        }
        for (int k = 0; k < nh; k++) {
            size_t held = held_sizes[k];
            const size_t nbase[] = {0, size - held, size, MIB / 2};
            size_t prev[32];
            int np = 0;
            for (int b = 0; b < 4; b++) {
                for (int d = 0; d < 5; d++) {
                    size_t n;
                    if (!near(nbase[b], ds[d], MIB - 1, &n))
                        continue;
                    bool dup = false;
                    for (int j = 0; j < np; j++)
                        dup |= prev[j] == n;
                    if (dup || np >= 32)
                        continue;
                    prev[np++] = n;
                    run(false, size, held, n);
                }
            }
        }
    }
    printf("cases: %lu, assumption held: %lu, bound kept: %lu, differ: %lu\n", n_cases, n_held,
           n_kept, n_differ);
    printf("largest allocation after a call: %zu bytes\n", largest);
    printf("2 len: assumption held %lu, kept %lu, broken %lu\n", n_2len_held, n_2len_kept,
           n_2len_broken);
    return n_differ != 0;
}
