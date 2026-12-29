/* The contract `Equiv.Contract.strtoll` (equiv/Equiv/Contracts.lean)
   against glibc: where `p` holds a C string and `e` is 8 writable bytes,
   libc's strtoll (p, e, base) returns the value of the port's model
   (rmpv's `clib::strtoll`, copied below as `port`), writes no byte but
   the 8 at `e`, for a base of 0 or 2 to 36 leaves there `p` moved by
   the bytes the number took (the port's `consumed`), and for any other
   base writes no byte at all, not even at `e`.
   mpv's build calls `__isoc23_strtoll` (`nm` on misc/bstr.c's object:
   glibc 2.38 and later rename `strtoll` so under `_GNU_SOURCE`, which
   also takes a `0b` prefix), so this check calls that symbol by name.
   `strtol` has the same contract, for a `long` is a `long long` here
   (stream_file.c reads the number of an fd:// URL with it): each case runs
   `__isoc23_strtol` too, in the same way.
   Build and run:
     cc -std=c11 -O2 -fno-builtin -o strtoll_check strtoll_check.c
     ./strtoll_check
   It prints, with glibc 2.39 (Ubuntu 2.39-0ubuntu8.12) on x86-64:
     locale C: 3271294 cases, 0 differ
     locale C.UTF-8: 3271294 cases, 0 differ
   Each case also checks that glibc wrote no byte of the string's buffer
   and nothing next to `*e`. Two planted bugs show the check can fail.
   Built with -DPLANT, the model takes no `0b` prefix (glibc's `strtoll`
   before C23): 84 cases differ in each locale. Built with -DPLANT_END,
   the strtoll called stores `p` at `e` for a base it does not take, as a
   libc that ends every call by setting `*endptr` would: 503276
   cases differ in each locale. */
#define _GNU_SOURCE
#include <locale.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

long long __isoc23_strtoll(const char *nptr, char **endptr, int base);
long __isoc23_strtol(const char *nptr, char **endptr, int base);
_Static_assert(sizeof(long) == sizeof(long long), "a long is a long long");

/* The libc under check: glibc's, or with -DPLANT_END one that also stores
   `nptr` at `*endptr` for a base it does not take. */
static long long libc_strtoll(const char *nptr, char **endptr, int base) {
#ifdef PLANT_END
    if (base < 0 || base == 1 || base > 36) {
        long long v = __isoc23_strtoll(nptr, endptr, base);
        *endptr = (char *)nptr;
        return v;
    }
#endif
    return __isoc23_strtoll(nptr, endptr, base);
}
static long long libc_strtol(const char *nptr, char **endptr, int base) {
    return __isoc23_strtol(nptr, endptr, base);
}
typedef long long number(const char *nptr, char **endptr, int base);

/* rmpv crates/misc/src/clib.rs, as it is. */
static unsigned char cstr_at(const unsigned char *s, size_t len, size_t i) {
    return i < len ? s[i] : 0;
}
static int port_isspace(unsigned char c) {
    return c == ' ' || (c >= '\t' && c <= '\r');
}
static unsigned char port_tolower(unsigned char c) {
    return c >= 'A' && c <= 'Z' ? c + 32 : c;
}
static unsigned digit_value(unsigned char c) {
    if (c >= '0' && c <= '9')
        return c - '0';
    if (c >= 'a' && c <= 'z')
        return c - 'a' + 10;
    if (c >= 'A' && c <= 'Z')
        return c - 'A' + 10;
    return 36;
}
static int is_prefix(unsigned char next, unsigned char lower, int base, int prefix_base) {
    return (base == 0 || base == prefix_base) && port_tolower(next) == lower;
}

struct strtoll_r {
    long long value;
    size_t consumed;
};

static struct strtoll_r port(const unsigned char *s, size_t len, int base) {
    struct strtoll_r r = {0, 0};
    if (base < 0 || base == 1 || base > 36)
        return r;
    size_t i = 0;
    while (port_isspace(cstr_at(s, len, i)))
        i++;
    int negative = 0;
    if (cstr_at(s, len, i) == '-') {
        negative = 1;
        i++;
    } else if (cstr_at(s, len, i) == '+') {
        i++;
    }
    int b = base, prefixed = 0;
#ifdef PLANT
    int binary_prefix = 0;
#else
    int binary_prefix = 1;
#endif
    if (cstr_at(s, len, i) != '0') {
        b = base == 0 ? 10 : base;
    } else {
        unsigned char next = cstr_at(s, len, i + 1);
        if (is_prefix(next, 'x', base, 16)) {
            b = 16;
            i += 2;
            prefixed = 1;
        } else if (binary_prefix && is_prefix(next, 'b', base, 2)) {
            b = 2;
            i += 2;
            prefixed = 1;
        } else {
            b = base == 0 ? 8 : base;
        }
    }
    uint64_t cutoff = UINT64_MAX / (unsigned)b, cutlim = UINT64_MAX % (unsigned)b, acc = 0;
    int overflow = 0;
    size_t end = i;
    for (;;) {
        unsigned d = digit_value(cstr_at(s, len, end));
        if (d >= (unsigned)b)
            break;
        if (acc > cutoff || (acc == cutoff && d > cutlim))
            overflow = 1;
        else
            acc = acc * (unsigned)b + d;
        end++;
    }
    if (end == i) {
        r.consumed = prefixed ? i - 1 : 0;
        return r;
    }
    r.consumed = end;
    uint64_t limit = negative ? (uint64_t)1 << 63 : ((uint64_t)1 << 63) - 1;
    if (overflow || acc > limit)
        r.value = negative ? INT64_MIN : INT64_MAX;
    else
        r.value = negative ? (long long)(0 - acc) : (long long)acc;
    return r;
}

static long cases, differ;
static const int bases[] = {0, 2, 8, 10, 16, 36, 1, -1, 37, 3, 7, 35, 0x10000};

/* One string of `len` bytes, with a NUL after it, in a buffer between
   two guard bytes, and `endptr` in a buffer of its own. */
static void with(number *f, const unsigned char *str, size_t len) {
    unsigned char buf[96];
    memset(buf, 0xa5, sizeof buf);
    memcpy(buf + 8, str, len);
    buf[8 + len] = 0;
    unsigned char before[96];
    for (size_t k = 0; k < sizeof bases / sizeof bases[0]; k++) {
        int base = bases[k];
        char *ends[3];
        char *sentinel = (char *)&ends[2];
        ends[0] = ends[2] = 0;
        ends[1] = sentinel;
        memcpy(before, buf, sizeof buf);
        long long v = f((char *)buf + 8, &ends[1], base);
        struct strtoll_r r = port(buf + 8, len, base);
        int ok_base = base == 0 || (base >= 2 && base <= 36);
        int bad = v != r.value || memcmp(before, buf, sizeof buf) != 0 || ends[0] || ends[2];
        if (ok_base && ends[1] != (char *)buf + 8 + r.consumed)
            bad = 1;
        if (!ok_base && ends[1] != sentinel)
            bad = 1;
        cases++;
        if (bad) {
            if (differ < 5)
                printf("  differ: \"%.*s\" base %d: glibc %lld end %td, port %lld end %zu\n",
                       (int)len, str, base, v,
                       ends[1] == sentinel ? (ptrdiff_t)-1 : ends[1] - (char *)buf - 8, r.value,
                       r.consumed);
            differ++;
        }
    }
}

static void one(const unsigned char *str, size_t len) {
    with(libc_strtoll, str, len);
    with(libc_strtol, str, len);
}

static uint32_t seed = 12345;
static unsigned char next_byte(void) {
    seed = seed * 1103515245u + 12345u;
    return (unsigned char)(seed >> 16);
}

static long run(const char *loc) {
    if (!setlocale(LC_ALL, loc)) {
        printf("locale %s: not installed\n", loc);
        return 1;
    }
    cases = differ = 0;
    seed = 12345;
    /* Every string of one and two bytes. */
    for (int i = 0; i < 256; i++) {
        unsigned char s[2] = {(unsigned char)i, 0};
        one(s, 1);
        for (int j = 0; j < 256; j++) {
            s[1] = (unsigned char)j;
            one(s, 2);
        }
    }
    /* Words: prefixes, signs, space, the limits and one past them. */
    static const char *words[] = {
        "0x", "0X1f", "0b", "0B101", "0b2", "0x g", " \t\n\v\f\r-12z", "+0", "-0x8000000000000000",
        "9223372036854775807", "9223372036854775808", "-9223372036854775808",
        "-9223372036854775809", "18446744073709551616", "99999999999999999999999",
        "0x7fffffffffffffff", "0x10000000000000000", "-0b1", "  +", "- 1", "0777", "08",
        "zz", "ZZZZZZZZZZZZZZ", "1b", "0xx", "000000000000000000000000000000000001"};
    for (size_t i = 0; i < sizeof words / sizeof words[0]; i++)
        one((const unsigned char *)words[i], strlen(words[i]));
    /* Random strings of signs, prefixes, digits and letters. */
    static const char alphabet[] = "0123456789abcxyzABXZ+- \tbB";
    for (int t = 0; t < 60000; t++) {
        unsigned char s[40];
        size_t len = next_byte() % 40;
        for (size_t i = 0; i < len; i++)
            s[i] = (unsigned char)alphabet[next_byte() % (sizeof alphabet - 1)];
        one(s, len);
    }
    printf("locale %s: %ld cases, %ld differ\n", loc, cases, differ);
    return differ;
}

int main(void) {
    long bad = run("C");
    bad += run("C.UTF-8");
    return bad != 0;
}
