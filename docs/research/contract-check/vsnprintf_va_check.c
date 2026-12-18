/* The clause of vsnprintf's contract on the va_lists
   (Equiv.Contract.vaKept, equiv/Equiv/Printf.lean) against glibc on
   x86-64.

   bstr_xappend_vasprintf (mpv's misc/bstr.c) hands vsnprintf a va_copy of
   the va_list it was given, ends the copy, and, where the text did not
   fit, formats again through the original. The clause says what that
   relies on: where vsnprintf returns, the arguments of every variadic call
   are where they were, every va_list but the one it was handed holds what
   it held, and that one is not ended (C11 7.21.6.12: "The vsnprintf
   function does not invoke the va_end macro"; on x86-64 va_end does
   nothing) and still belongs to the function that made it (no callee can
   change that).

   Each run makes a real variadic call, as vsnprintf_check.c does: 16
   integer slots and 8 doubles, which a format reads in any interleaving.
   An outer variadic call is live around it with a va_list of its own.
   The inner call copies its va_list twice, formats a random format into
   a buffer of a random size through one copy, ends that copy, and checks
   that the original, the other copy and the outer call's list hold the
   same 24 bytes as before, and that reading every argument again through
   each of them gives what the callers passed. The formats read ints,
   longs, doubles and strings with every flag, width and precision, `*`
   among them; a string conversion reads a slot that holds a string.

   Built with -DPLANT, the inner call hands vsnprintf the original va_list
   instead of the copy, as a body that forgot the va_copy would: the check
   must then report it.

   Build and run:
     cc -O2 -o vsnprintf_va_check vsnprintf_va_check.c && ./vsnprintf_va_check
   It prints, with glibc 2.39 (Ubuntu 2.39-0ubuntu8.12) on x86-64:
     vsnprintf va_lists: 1000000 calls, 0 changed
   and with -DPLANT (exit 1), counting each list or argument it finds moved:
     vsnprintf va_lists: 1000000 calls, 1555914 changed */
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define INTS 16
#define DOUBLES 8
#define OUTER 5

static long ints[INTS];
static double dbls[DOUBLES];
static long outer_ints[OUTER];
static const char *strings[] = {"", "a", "hello", "\"", "tab\there", "\xc3\xa9t\xc3\xa9"};

static uint64_t state = 0x9E3779B97F4A7C15u;

static uint64_t next(void) {
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return state * 0x2545F4914F6CDD1Du;
}

static unsigned below(unsigned n) { return (unsigned)(next() % n); }

/* A format of conversions that read at most INTS integer slots and
   DOUBLES doubles, with the slots a string conversion reads set to
   strings, and text around them. */
static void format(char *fmt, size_t cap) {
    static const char *flags[] = {"", "-", "+", " ", "#", "0", "-+", "#0"};
    static const char *widths[] = {"", "1", "5", "12", "*"};
    static const char *precs[] = {"", ".0", ".3", ".17", ".*"};
    static const char *ints_conv[] = {"d", "i", "u", "x", "X", "o", "c", "ld", "lu", "lx",
                                      "zu", "hhd", "hd", "lld", "jd"};
    static const char *dbl_conv[] = {"f", "e", "g", "a", "E", "G", "A", "F"};
    unsigned nints = 0, ndoubles = 0;
    size_t len = 0;
    unsigned convs = below(6);
    fmt[0] = 0;
    for (unsigned k = 0; k < convs; k++) {
        char conv[64];
        unsigned kind = below(4); /* integer, double, string, %% */
        const char *c = kind == 0 ? ints_conv[below(15)] : kind == 1 ? dbl_conv[below(8)] : "s";
        const char *w = widths[below(5)];
        const char *p = kind == 0 && c[0] == 'c' ? "" : precs[below(5)];
        unsigned stars = (w[0] == '*') + (p[0] == '.' && p[1] == '*');
        if (kind == 3) {
            snprintf(conv, sizeof conv, "%%%%");
        } else {
            if (nints + stars + (kind != 1) > INTS || (kind == 1 && ndoubles >= DOUBLES))
                continue;
            /* The slots of `*` come first, then the value's. */
            for (unsigned s = 0; s < stars; s++)
                ints[nints++] = (long)below(40) - 5;
            snprintf(conv, sizeof conv, "%%%s%s%s%s", kind == 2 ? flags[below(2)] : flags[below(8)],
                     w, p, c);
            if (kind == 1)
                ndoubles++;
            else if (kind == 2)
                ints[nints++] = (long)(intptr_t)strings[below(6)];
            else
                nints++;
        }
        if (len + strlen(conv) + 4 >= cap)
            break;
        len += (size_t)snprintf(fmt + len, cap - len, "%s%s", below(2) ? "x " : "", conv);
    }
}

static long changed;

static void same_bytes(const void *before, va_list now, const char *what, const char *fmt) {
    if (memcmp(before, now, sizeof(va_list)) != 0) {
        if (changed < 5)
            printf("changed: %s, after \"%s\"\n", what, fmt);
        changed++;
    }
}

/* Reads every argument of the inner call through `ap`: the 16 slots, then
   the 8 doubles. */
static int reads_all(va_list ap) {
    int ok = 1;
    for (int k = 0; k < INTS; k++)
        ok &= va_arg(ap, long) == ints[k];
    for (int k = 0; k < DOUBLES; k++) {
        double d = va_arg(ap, double);
        ok &= memcmp(&d, &dbls[k], sizeof d) == 0;
    }
    return ok;
}

static va_list *outer_ap;
static unsigned char outer_before[sizeof(va_list)];

static void inner(const char *fmt, ...) {
    va_list ap, other, copy;
    unsigned char ap_before[sizeof(va_list)], other_before[sizeof(va_list)];
    char buf[96];
    va_start(ap, fmt);
    va_copy(other, ap);
    va_copy(copy, ap);
    memcpy(ap_before, ap, sizeof(va_list));
    memcpy(other_before, other, sizeof(va_list));
#ifdef PLANT
    vsnprintf(buf, below(sizeof buf), fmt, ap);
#else
    vsnprintf(buf, below(sizeof buf), fmt, copy);
#endif
    va_end(copy);
    same_bytes(ap_before, ap, "the original va_list", fmt);
    same_bytes(other_before, other, "another copy", fmt);
    same_bytes(outer_before, *outer_ap, "the outer call's va_list", fmt);
    if (!reads_all(ap) || !reads_all(other)) {
        if (changed < 5)
            printf("moved: an argument, after \"%s\"\n", fmt);
        changed++;
    }
    va_end(other);
    va_end(ap);
}

static void outer(int n, ...) {
    va_list o;
    va_start(o, n);
    outer_ap = &o;
    memcpy(outer_before, o, sizeof(va_list));
    char fmt[200];
    format(fmt, sizeof fmt);
    inner(fmt, ints[0], ints[1], ints[2], ints[3], ints[4], ints[5], ints[6], ints[7], ints[8],
          ints[9], ints[10], ints[11], ints[12], ints[13], ints[14], ints[15], dbls[0], dbls[1],
          dbls[2], dbls[3], dbls[4], dbls[5], dbls[6], dbls[7]);
    for (int k = 0; k < n; k++) {
        if (va_arg(o, long) != outer_ints[k]) {
            if (changed < 5)
                printf("moved: an argument of the outer call, after \"%s\"\n", fmt);
            changed++;
        }
    }
    va_end(o);
}

int main(void) {
    const long calls = 1000000;
    for (long c = 0; c < calls; c++) {
        for (int k = 0; k < INTS; k++)
            ints[k] = (long)next();
        for (int k = 0; k < DOUBLES; k++) {
            uint64_t bits = next();
            memcpy(&dbls[k], &bits, sizeof bits);
        }
        for (int k = 0; k < OUTER; k++)
            outer_ints[k] = (long)next();
        outer(OUTER, outer_ints[0], outer_ints[1], outer_ints[2], outer_ints[3], outer_ints[4]);
    }
    printf("vsnprintf va_lists: %ld calls, %ld changed\n", calls, changed);
    return changed != 0;
}
