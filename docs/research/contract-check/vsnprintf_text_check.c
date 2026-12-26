/* The contract `Equiv.Printf.Contract.vsnprintfText`
   (equiv/Equiv/Spell.lean) against glibc's vsnprintf: for a format of
   plain bytes, `%s` and `%.*s`, a C string for each `%s`, for each `%.*s`
   a precision that is not negative and no more than the bytes at its
   pointer, and `size` writable bytes at `buf` (NULL for a size of 0),
     1. the call returns the length of the text `spell` below says:
        `Contract.Spelled`, clause by clause,
     2. for a size above 0 it writes the first `size - 1` bytes of the
        text, or all of them, and a NUL, and nothing after them,
     3. it writes nothing else: the format, the arguments' bytes and the
        bytes on both sides of what 2 names are as they were,
     4. it reads no byte past a precision, and none past the NUL of a
        `%s`: the bytes of each argument end at a page the check may not
        read.
   Build and run:
     cc -std=c11 -D_GNU_SOURCE -O2 -o vsnprintf_text_check \
        vsnprintf_text_check.c && ./vsnprintf_text_check
   With gcc 13.3 and glibc 2.39 on x86-64 it prints
     400000 cases, 0 differ
   Built with -DPLANT=1, 2 or 3, a planted bug in the call checked: the
   number of bytes stored returned in place of the text's length, a byte
   written after the NUL, or a precision taken as no limit. Each makes the
   check fail (exit 1; the third may also stop at the page it may not
   read). */
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#ifndef PLANT
#define PLANT 0
#endif

enum { MAXARGS = 3, MAXTEXT = 1024, GUARD = 16 };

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

static int wrapped(char *buf, size_t size, const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    int r = vsnprintf(buf, size, fmt, ap);
    va_end(ap);
#if PLANT == 1
    if (size && (size_t)r > size - 1)
        r = (int)size - 1;
#elif PLANT == 2
    if (size && (size_t)r + 1 < size)
        buf[r + 1] = 0;
#endif
    return r;
}

/* The call checked, with the arguments in the order the format takes them. */
static int call(char *buf, size_t size, const char *fmt, int kinds, struct arg *a)
{
#if PLANT == 3
    for (int k = 0; k < MAXARGS; k++)
        a[k].prec = 1 << 20;
#endif
    switch (kinds) {
#define S(k) a[k].p
#define P(k) a[k].prec, a[k].p
    case 0: return wrapped(buf, size, fmt, S(0), S(1), S(2));
    case 1: return wrapped(buf, size, fmt, P(0), S(1), S(2));
    case 2: return wrapped(buf, size, fmt, S(0), P(1), S(2));
    case 3: return wrapped(buf, size, fmt, P(0), P(1), S(2));
    case 4: return wrapped(buf, size, fmt, S(0), S(1), P(2));
    case 5: return wrapped(buf, size, fmt, P(0), S(1), P(2));
    case 6: return wrapped(buf, size, fmt, S(0), P(1), P(2));
    default: return wrapped(buf, size, fmt, P(0), P(1), P(2));
    }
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
        char out[GUARD + MAXTEXT + GUARD], before[sizeof(out)];
        struct arg a[MAXARGS];
        int kinds = (int)rnd(8);
        size_t f = 0;
        for (int k = 0; k < MAXARGS; k++) {
            for (unsigned j = rnd(4); j; j--)
                fmt[f++] = ": \n-x\xff/"[rnd(7)];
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
            a[k] = (struct arg){prec ? (int)(rnd(3) ? len : rnd((unsigned)len + 1)) : -1, p, len};
            memcpy(kept[k], p, len);
            memcpy(fmt + f, prec ? "%.*s" : "%s", prec ? 4 : 2);
            f += prec ? 4 : 2;
        }
        for (unsigned j = rnd(4); j; j--)
            fmt[f++] = ": \n-x\xff/"[rnd(7)];
        fmt[f] = 0;
        memcpy(kept_fmt, fmt, f + 1);
        for (size_t j = 0; j < sizeof(out); j++)
            before[j] = out[j] = (char)rnd(256);

        size_t want = spell(fmt, a, text);
        /* No room, room up to the text's length or so, or more than it. */
        size_t size = rnd(6) == 0 ? 0 : rnd(2) ? rnd((unsigned)want + 3) : rnd(MAXTEXT + 1);
        const char *ps[MAXARGS] = {a[0].p, a[1].p, a[2].p};
        int r = call(size || rnd(2) ? out + GUARD : NULL, size, fmt, kinds, a);
        bool ok = r >= 0 && (size_t)r == want;
        if (size) {
            size_t put = want < size - 1 ? want : size - 1;
            memcpy(before + GUARD, text, put);
            before[GUARD + put] = 0;
        }
        ok = ok && memcmp(out, before, sizeof(out)) == 0;
        ok = ok && memcmp(fmt, kept_fmt, f + 1) == 0;
        for (int k = 0; k < MAXARGS; k++)
            ok = ok && memcmp(ps[k], kept[k], a[k].len) == 0;
        cases++;
        if (!ok && bad++ < 3)
            printf("case %ld differs: kinds %d, size %zu, %zu bytes expected, %d returned\n",
                   i, kinds, size, want, r);
    }
    printf("%ld cases, %ld differ\n", cases, bad);
    return bad != 0;
}
