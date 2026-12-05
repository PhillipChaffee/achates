/* The contract `Equiv.Contract.strncasecmp` (equiv/Equiv/Contracts.lean)
   against glibc: on the bytes the contract's `Upto` allows, libc's
   strncasecmp returns what the port's model (rmpv's `clib::strncasecmp`,
   copied below as `port`) returns. C fixes only the sign; the contract
   claims the value, so the value is compared.
   Build and run:
     cc -std=c11 -O2 -fno-builtin -o strncasecmp_check strncasecmp_check.c
     ./strncasecmp_check
   (-fno-builtin: every call is glibc's, none folded by the compiler.)
   It prints, with glibc 2.39 (Ubuntu 2.39-0ubuntu8.12) on x86-64:
     locale C: 66322 cases, 0 differ
     locale C.UTF-8: 66322 cases, 0 differ
     locale en_US.UTF-8: not installed
     locale en_US.ISO-8859-1: not installed
   An 8-bit locale where it is installed differs (tolower(0xC4) is 0xE4
   in ISO-8859-1), which is why the contract names the locales. */
#include <locale.h>
#include <stdio.h>
#include <string.h>
#include <strings.h>

/* rmpv crates/misc/src/clib.rs, as it is. */
static unsigned char cstr_at(const unsigned char *s, size_t len, size_t i) {
    return i < len ? s[i] : 0;
}
static unsigned char port_tolower(unsigned char c) {
    return c >= 'A' && c <= 'Z' ? c + 32 : c;
}
static int port(const unsigned char *a, size_t alen, const unsigned char *b, size_t blen,
                size_t n) {
    for (size_t i = 0; i < n; i++) {
        unsigned char c1 = port_tolower(cstr_at(a, alen, i));
        unsigned char c2 = port_tolower(cstr_at(b, blen, i));
        if (c1 != c2)
            return (int)c1 - (int)c2;
        if (c1 == 0)
            return 0;
    }
    return 0;
}

static long cases, differ;

/* One case: `a` holds `alen` bytes and `b` `blen`, each followed by a
   NUL in memory, which `Upto` allows for any n. */
static void one(const unsigned char *a, size_t alen, const unsigned char *b, size_t blen,
                size_t n) {
    unsigned char x[64], y[64];
    memcpy(x, a, alen);
    x[alen] = 0;
    memcpy(y, b, blen);
    y[blen] = 0;
    int c = strncasecmp((const char *)x, (const char *)y, n);
    int r = port(x, alen, y, blen, n);
    cases++;
    if (c != r) {
        if (differ < 5)
            printf("  differ: n %zu c %d port %d (first bytes %02x %02x)\n", n, c, r,
                   alen ? a[0] : 0, blen ? b[0] : 0);
        differ++;
    }
}

static void run(const char *loc) {
    if (!setlocale(LC_CTYPE, loc)) {
        printf("locale %s: not installed\n", loc);
        return;
    }
    cases = differ = 0;
    /* Every pair of bytes, n = 1. */
    for (int i = 1; i < 256; i++)
        for (int j = 1; j < 256; j++) {
            unsigned char a = (unsigned char)i, b = (unsigned char)j;
            one(&a, 1, &b, 1, 1);
        }
    /* Lengths, NULs inside, n below, at and past the ends, the same
       bytes in both. */
    static const char *words[] = {"", "a", "A", "abc", "ABD", "aBc", "ab\0cd", "AB\0xy",
                                  "http", "HTTP://", "\xc4\xd6", "\xe4\xf6"};
    static const size_t lens[] = {0, 1, 1, 3, 3, 3, 5, 5, 4, 7, 2, 2};
    size_t nw = sizeof lens / sizeof lens[0];
    for (size_t i = 0; i < nw; i++)
        for (size_t j = 0; j < nw; j++)
            for (size_t n = 0; n <= 8; n++)
                one((const unsigned char *)words[i], lens[i], (const unsigned char *)words[j],
                    lens[j], n);
    /* The same pointer. */
    const char *s = "Same";
    cases++;
    if (strncasecmp(s, s, 4) != port((const unsigned char *)s, 4, (const unsigned char *)s, 4, 4))
        differ++;
    printf("locale %s: %ld cases, %ld differ\n", loc, cases, differ);
}

int main(void) {
    run("C");
    run("C.UTF-8");
    run("en_US.UTF-8");
    run("en_US.ISO-8859-1");
    return 0;
}
