/* The contract `Equiv.Contract.taAsprintf` (equiv/Equiv/Asprintf.lean)
   against mpv's own ta_asprintf (ta/ta_utils.c) and glibc's vsnprintf: for
   a format of plain bytes, `%s` and `%.*s`, a C string for each `%s`, and
   for each `%.*s` a precision that is not negative and no more than the
   bytes at its pointer,
     1. the call allocates a block that holds just the text and a NUL,
     2. the block is a child of the parent (it goes when the parent goes),
        and has none for a NULL parent,
     3. the text is what `spell` below says: `Contract.Spelled`, clause by
        clause,
     4. the call writes nothing else: the format, the arguments' bytes and
        a block next to them are as they were,
     5. it reads no byte past the precision: the bytes of a `%.*s` end at a
        page the check may not read.
   Build and run, with $MPV the source tree of mpv 0.41 and $BUILD its
   build directory (for config.h):
     cc -std=c11 -D_GNU_SOURCE -O2 -I$MPV -I$BUILD -o ta_asprintf_check \
        ta_asprintf_check.c $MPV/ta/ta.c $MPV/ta/ta_utils.c
     ./ta_asprintf_check
   With gcc 13.3 and glibc 2.39 on x86-64 it prints
     400000 cases, 0 differ
   Built with -DPLANT=1, 2 or 3, a planted bug in the call checked: the
   text cut one byte short, a block one byte larger than the text needs,
   or the parent left out. Each makes the check fail. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "ta/ta.h"

#ifndef PLANT
#define PLANT 0
#endif

/* The format's pieces, and the text they spell. */
enum { MAXARGS = 3, MAXTEXT = 4096 };

struct arg {
    int prec;           /* -1: `%s` */
    const char *p;
    size_t len;         /* the bytes at `p` (before the NUL for `%s`) */
};

/* `Contract.Spelled`. */
static size_t spell(const char *fmt, const struct arg *a, char *out)
{
    size_t n = 0;
    while (*fmt) {
        if (*fmt != '%') {
            out[n++] = *fmt++;
            continue;
        }
        size_t max = a->len;
        if (fmt[1] == 's') {
            fmt += 2;
        } else {
            max = a->prec;
            fmt += 4;
        }
        for (size_t i = 0; i < max && a->p[i]; i++)
            out[n++] = a->p[i];
        a++;
    }
    return n;
}

static int freed;
static void on_free(void *p) { (void)p; freed++; }

/* The call checked, with the arguments in the order the format takes them. */
static char *call(void *parent, const char *fmt, int kinds, const struct arg *a)
{
#if PLANT == 3
    parent = NULL;
#endif
    char *r = NULL;
    switch (kinds) {
#define S(k) a[k].p
#define P(k) a[k].prec, a[k].p
    case 0: r = ta_asprintf(parent, fmt, S(0), S(1), S(2)); break;
    case 1: r = ta_asprintf(parent, fmt, P(0), S(1), S(2)); break;
    case 2: r = ta_asprintf(parent, fmt, S(0), P(1), S(2)); break;
    case 3: r = ta_asprintf(parent, fmt, P(0), P(1), S(2)); break;
    case 4: r = ta_asprintf(parent, fmt, S(0), S(1), P(2)); break;
    case 5: r = ta_asprintf(parent, fmt, P(0), S(1), P(2)); break;
    case 6: r = ta_asprintf(parent, fmt, S(0), P(1), P(2)); break;
    case 7: r = ta_asprintf(parent, fmt, P(0), P(1), P(2)); break;
    }
#if PLANT == 1
    if (r && ta_get_size(r) > 1)
        r = ta_realloc_size(parent, r, ta_get_size(r) - 1);
#elif PLANT == 2
    r = ta_realloc_size(parent, r, ta_get_size(r) + 1);
#endif
    return r;
}

static uint64_t seed = 88172645463325252ull;
static unsigned rnd(unsigned n)
{
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return (unsigned)(seed % n);
}

int main(void)
{
    long page = sysconf(_SC_PAGESIZE);
    long bad = 0, cases = 0;
    /* One region for each argument, its last page not readable. */
    char *area[MAXARGS];
    for (int k = 0; k < MAXARGS; k++) {
        area[k] = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (area[k] == MAP_FAILED || mprotect(area[k] + page, page, PROT_NONE))
            return 2;
    }
    for (long i = 0; i < 400000; i++) {
        char fmt[64], text[MAXTEXT], kept_fmt[64];
        char kept[MAXARGS][256];
        struct arg a[MAXARGS];
        int kinds = rnd(8);
        size_t f = 0;
        for (int k = 0; k < MAXARGS; k++) {
            for (unsigned j = rnd(4); j; j--)
                fmt[f++] = "/a.-x\xff\n"[rnd(7)];
            bool prec = kinds >> k & 1;
            size_t len = rnd(200);
            /* The bytes end where the readable page does. */
            char *p = area[k] + page - len - !prec;
            for (size_t j = 0; j < len; j++) {
                p[j] = (char)rnd(256);
                if (!p[j] && !(prec && rnd(4) == 0))
                    p[j] = 'z';
            }
            if (!prec)
                p[len] = 0;
            a[k] = (struct arg){prec ? (int)(rnd(3) ? len : rnd(len + 1)) : -1, p, len};
            memcpy(kept[k], p, len);
            memcpy(fmt + f, prec ? "%.*s" : "%s", prec ? 4 : 2);
            f += prec ? 4 : 2;
        }
        for (unsigned j = rnd(4); j; j--)
            fmt[f++] = "/a.-x\xff\n"[rnd(7)];
        fmt[f] = 0;
        memcpy(kept_fmt, fmt, f + 1);

        void *parent = rnd(4) ? ta_alloc_size(NULL, 8) : NULL;
        char *beside = ta_alloc_size(NULL, 32);
        memset(beside, 0x5a, 32);
        size_t want = spell(fmt, a, text);
        text[want] = 0;
        char *r = call(parent, fmt, kinds, a);
        bool ok = r && ta_get_size(r) == want + 1 && memcmp(r, text, want + 1) == 0;
        ok = ok && memcmp(fmt, kept_fmt, f + 1) == 0;
        for (int k = 0; k < MAXARGS; k++)
            ok = ok && memcmp(a[k].p, kept[k], a[k].len) == 0;
        for (int j = 0; j < 32; j++)
            ok = ok && beside[j] == 0x5a;
        freed = 0;
        if (r)
            ta_set_destructor(r, on_free);
        ta_free(parent);
        ok = ok && freed == (parent ? 1 : 0);
        if (!parent || !freed)
            ta_free(r);
        ta_free(beside);
        cases++;
        if (!ok && bad++ < 3)
            printf("case %ld differs: kinds %d, %zu bytes expected\n", i, kinds, want);
    }
    printf("%ld cases, %ld differ\n", cases, bad);
    return bad != 0;
}
