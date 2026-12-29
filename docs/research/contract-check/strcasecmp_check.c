/* The contract `Equiv.Contract.strcasecmp` (equiv/Equiv/Contracts.lean)
   against glibc: where `p` and `q` hold C strings (`IsCStr`: the bytes of
   a slice, then a NUL), libc's strcasecmp returns what the port's model
   (rmpv's `clib::strcasecmp`, which is `strncasecmp` with the count
   `usize::MAX`, copied below as `port`) returns. C fixes only the sign;
   the contract claims the value, so the value is compared.
   glibc picks an SSE or AVX version of strcasecmp by the CPU, which reads
   16 or 32 bytes at a time and takes another path near the end of a page,
   so besides every pair of bytes the check compares long strings that
   differ at each position, and strings that end at the end of a page.
   Build and run:
     cc -std=c11 -O2 -fno-builtin -o strcasecmp_check strcasecmp_check.c
     ./strcasecmp_check
   (-fno-builtin: every call is glibc's, none folded by the compiler.)
   It prints, with glibc 2.39 (Ubuntu 2.39-0ubuntu8.12) on x86-64:
     locale C: 73883 cases, 0 differ
     locale C.UTF-8: 73883 cases, 0 differ
     locale en_US.UTF-8: not installed
     locale en_US.ISO-8859-1: not installed
   An 8-bit locale where it is installed differs (tolower(0xC4) is 0xE4
   in ISO-8859-1), which is why the contract names the locales. */
#define _DEFAULT_SOURCE
#include <locale.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <strings.h>
#include <sys/mman.h>
#include <unistd.h>

/* rmpv crates/misc/src/clib.rs, as it is: strcasecmp (a, b) is
   strncasecmp (a, b, usize::MAX). */
static unsigned char cstr_at(const unsigned char *s, size_t len, size_t i) {
    return i < len ? s[i] : 0;
}
static unsigned char port_tolower(unsigned char c) {
    return c >= 'A' && c <= 'Z' ? c + 32 : c;
}
static int port(const unsigned char *a, size_t alen, const unsigned char *b, size_t blen) {
    for (size_t i = 0; i < SIZE_MAX; i++) {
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

/* Compares glibc and the port on `x` and `y`, which hold `alen` and
   `blen` bytes followed by a NUL. */
static void compare(const unsigned char *x, size_t alen, const unsigned char *y, size_t blen) {
    int c = strcasecmp((const char *)x, (const char *)y);
    int r = port(x, alen, y, blen);
    cases++;
    if (c != r) {
        if (differ < 5)
            printf("  differ: lengths %zu %zu c %d port %d (first bytes %02x %02x)\n", alen,
                   blen, c, r, alen ? x[0] : 0, blen ? y[0] : 0);
        differ++;
    }
}

/* One case: `a` holds `alen` bytes and `b` `blen`, each copied to a
   buffer with a NUL after it. */
static void one(const unsigned char *a, size_t alen, const unsigned char *b, size_t blen) {
    unsigned char x[512], y[512];
    memcpy(x, a, alen);
    x[alen] = 0;
    memcpy(y, b, blen);
    y[blen] = 0;
    compare(x, alen, y, blen);
}

static uint32_t seed = 12345;
static unsigned char next_byte(void) {
    seed = seed * 1103515245u + 12345u;
    return (unsigned char)(seed >> 16);
}

/* A byte that is not NUL, mostly letters of either case. */
static unsigned char letter(void) {
    unsigned char r = next_byte();
    if (r < 160)
        return (unsigned char)('a' + r % 26);
    if (r < 240)
        return (unsigned char)('A' + r % 26);
    return (unsigned char)(r | 1);
}

/* Long strings: the same text in mixed case, then a difference (another
   byte, a NUL, or the end of one string) at every position up to 300. */
static void long_strings(void) {
    unsigned char a[400], b[400];
    for (size_t len = 1; len <= 300; len++) {
        for (size_t i = 0; i < len; i++) {
            a[i] = letter();
            unsigned char l = port_tolower(a[i]);
            b[i] = (l >= 'a' && l <= 'z' && (next_byte() & 1)) ? (unsigned char)(l - 32) : a[i];
        }
        one(a, len, b, len);
        unsigned char keep = b[len - 1];
        for (int k = 0; k < 4; k++) {
            b[len - 1] = next_byte();
            one(a, len, b, len);
        }
        b[len - 1] = keep;
        one(a, len, b, len - 1);
        one(a, len - 1, b, len);
    }
}

/* Strings that end at the end of a page whose next page is not mapped,
   at every length up to 80, against every other: a read past the NUL
   would fault. */
static void page_ends(void) {
    long page = sysconf(_SC_PAGESIZE);
    unsigned char *m = mmap(NULL, 4 * (size_t)page, PROT_READ | PROT_WRITE,
                            MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED)
        return;
    mprotect(m + page, (size_t)page, PROT_NONE);
    mprotect(m + 3 * page, (size_t)page, PROT_NONE);
    unsigned char *e1 = m + page, *e2 = m + 3 * page;
    for (size_t la = 0; la <= 80; la++)
        for (size_t lb = 0; lb <= 80; lb++) {
            unsigned char *x = e1 - la - 1, *y = e2 - lb - 1;
            for (size_t i = 0; i < la; i++)
                x[i] = letter();
            for (size_t i = 0; i < lb; i++)
                y[i] = i < la && (next_byte() & 3) ? x[i] ^ (next_byte() & 0x20) : letter();
            x[la] = 0;
            y[lb] = 0;
            compare(x, la, y, lb);
        }
    munmap(m, 4 * (size_t)page);
}

static void run(const char *loc) {
    if (!setlocale(LC_CTYPE, loc)) {
        printf("locale %s: not installed\n", loc);
        return;
    }
    cases = differ = 0;
    seed = 12345;
    /* Every pair of one-byte strings. */
    for (int i = 1; i < 256; i++)
        for (int j = 1; j < 256; j++) {
            unsigned char a = (unsigned char)i, b = (unsigned char)j;
            one(&a, 1, &b, 1);
        }
    /* Lengths, NULs inside (the slice then holds them; both stop at the
       first), and the same bytes in both. */
    static const char *words[] = {"", "a", "A", "abc", "ABX", "aBc", "ab\0cd", "AB\0xy",
                                  "utf8", "UTF-8", "utf-8", "Utf8", "\xc4\xd6", "\xe4\xf6"};
    static const size_t lens[] = {0, 1, 1, 3, 3, 3, 5, 5, 4, 5, 5, 4, 2, 2};
    size_t nw = sizeof lens / sizeof lens[0];
    for (size_t i = 0; i < nw; i++)
        for (size_t j = 0; j < nw; j++)
            one((const unsigned char *)words[i], lens[i], (const unsigned char *)words[j],
                lens[j]);
    long_strings();
    page_ends();
    /* The same pointer. */
    const char *s = "Same";
    compare((const unsigned char *)s, 4, (const unsigned char *)s, 4);
    printf("locale %s: %ld cases, %ld differ\n", loc, cases, differ);
}

int main(void) {
    run("C");
    run("C.UTF-8");
    run("en_US.UTF-8");
    run("en_US.ISO-8859-1");
    return 0;
}
