/* The contracts `Equiv.Contract.strdupAppendBuffer` and
   `Equiv.Contract.strndupAppendBuffer` (equiv/Equiv/TaAppend.lean) against
   mpv's own talloc_strdup_append_buffer and talloc_strndup_append_buffer
   (ta/ta_talloc.c, ta/ta_utils.c): for an allocation that holds just a
   string and its NUL, and a string that is not empty, or some bytes with no
   NUL among them, in another object,
     1. the call returns an allocation that holds just the two strings one
        after the other and a NUL,
     2. it is a child of the parent the string had, or of none,
     3. the children of the string are its children, and its destructor is
        the string's: each runs once, when the parent goes,
     4. the call writes nothing else: the bytes appended and a block beside
        them are as they were,
     5. it reads no byte past those appended: they end at a page the check
        may not read.
   Build and run, with $MPV the source tree of mpv 0.41 and $BUILD its
   build directory (for config.h):
     cc -std=c11 -D_GNU_SOURCE -O2 -I$MPV -I$BUILD -o ta_append_check \
        ta_append_check.c $MPV/ta/ta.c $MPV/ta/ta_utils.c \
        $MPV/ta/ta_talloc.c
     ./ta_append_check
   It prints
     400000 cases, 0 differ
   Built with -DPLANT=1, 2 or 3, a planted bug in the call checked: the
   string put over the NUL's place one byte too early, a block one byte
   larger than the text needs, or the parent left out. Each makes the check
   fail. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "ta/ta_talloc.h"

#ifndef PLANT
#define PLANT 0
#endif

enum { MAXLEN = 300 };

static int freed, freed_child;
static void on_free(void *p) { (void)p; freed++; }
static void on_free_child(void *p) { (void)p; freed_child++; }

/* The call checked: `n` bytes at `a`, or the string there. */
static char *call(char *s, const char *a, size_t n, bool counted)
{
#if PLANT == 1
    if (s[0])
        s = ta_realloc_size(NULL, s, ta_get_size(s) - 1);
#endif
    s = counted ? talloc_strndup_append_buffer(s, a, n) : talloc_strdup_append_buffer(s, a);
#if PLANT == 2
    s = ta_realloc_size(NULL, s, ta_get_size(s) + 1);
#elif PLANT == 3
    ta_set_parent(s, NULL);
#endif
    return s;
}

static uint64_t seed = 88172645463325252ull;
static unsigned rnd(unsigned n)
{
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return (unsigned)(seed % n);
}

static void fill(char *p, size_t n)
{
    for (size_t i = 0; i < n; i++)
        p[i] = (char)(1 + rnd(255));
}

int main(void)
{
    long page = sysconf(_SC_PAGESIZE);
    long bad = 0, cases = 0;
    char *area = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (area == MAP_FAILED || mprotect(area + page, page, PROT_NONE))
        return 2;
    for (long i = 0; i < 400000; i++) {
        size_t t = rnd(MAXLEN), u = 1 + rnd(MAXLEN);
        bool counted = rnd(2);
        /* The bytes appended end where the readable page does. */
        char *a = area + page - u - !counted, kept[MAXLEN + 1], want[2 * MAXLEN + 1];
        fill(a, u);
        if (!counted)
            a[u] = 0;
        memcpy(kept, a, u);

        void *parent = rnd(4) ? ta_alloc_size(NULL, 8) : NULL;
        char *beside = ta_alloc_size(NULL, 32);
        memset(beside, 0x5a, 32);
        char *s = ta_alloc_size(parent, t + 1);
        fill(s, t);
        s[t] = 0;
        ta_set_destructor(s, on_free);
        void *child = ta_alloc_size(s, 4);
        ta_set_destructor(child, on_free_child);
        memcpy(want, s, t);
        memcpy(want + t, a, u);
        want[t + u] = 0;

        char *r = call(s, a, u, counted);
        bool ok = ta_get_size(r) == t + u + 1 && memcmp(r, want, t + u + 1) == 0;
        ok = ok && memcmp(a, kept, u) == 0;
        for (int j = 0; j < 32; j++)
            ok = ok && beside[j] == 0x5a;
        freed = freed_child = 0;
        ta_free(parent);
        ok = ok && freed == (parent ? 1 : 0) && freed_child == freed;
        if (!freed)
            ta_free(r);
        ok = ok && freed == 1 && freed_child == 1;
        ta_free(beside);
        cases++;
        if (!ok && bad++ < 3)
            printf("case %ld differs: %zu bytes and %zu\n", i, t, u);
    }
    printf("%ld cases, %ld differ\n", cases, bad);
    return bad != 0;
}
