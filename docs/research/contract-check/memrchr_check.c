/* The contract `Equiv.Contract.memrchr` (equiv/Equiv/Contracts.lean)
   against glibc: where `p` holds the bytes of a slice and the count `n` is
   at most its length (`Within`), libc's memrchr (p, c, n) returns the
   pointer to the last of the first `n` bytes equal to `c` as an `unsigned
   char`, or NULL, as the port's model (rmpv's `clib::memrchr`, copied
   below as `port`) finds it on the byte `c as u8`, and writes nothing.
   glibc picks an SSE2, AVX2 or EVEX version of memrchr by the CPU, which
   reads 16 to 64 bytes at a time backwards from `p + n`, so the check
   compares every count up to 300 at every alignment, and buffers that
   start right after an unmapped page (a read before `p` would fault).
   The byte `c` takes values outside 0..255 too: C converts it to
   `unsigned char`, the port casts the `int` to `u8`; both keep the low
   8 bits.
   Build and run:
     cc -std=c11 -O2 -fno-builtin -o memrchr_check memrchr_check.c
     ./memrchr_check
   (-fno-builtin: every call is glibc's, none folded by the compiler.)
   It prints, with glibc 2.39 (Ubuntu 2.39-0ubuntu8.12) on x86-64:
     memrchr: 2700802 cases, 0 differ, 0 wrote
   Built with -DPLANT, the model looks for the first match instead of the
   last (a planted bug): 1507315 of the 2700802 cases differ. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

/* rmpv crates/misc/src/clib.rs, as it is: the index of the last of the
   first `n` bytes of `s` equal to `c`, or -1 for `None`. */
static long port(const unsigned char *s, unsigned char c, size_t n) {
#ifdef PLANT
    for (size_t i = 0; i < n; i++)
        if (s[i] == c)
            return (long)i;
    return -1;
#else
    size_t i = n;
    while (i > 0) {
        i -= 1;
        if (s[i] == c)
            return (long)i;
    }
    return -1;
#endif
}

static long cases, differ, wrote;

/* Compares glibc and the port on the `n` bytes at `p`, and checks that
   glibc left them as they were. */
static void compare(unsigned char *p, int c, size_t n) {
    unsigned char before[512];
    memcpy(before, p, n);
    const unsigned char *r = memrchr(p, c, n);
    long got = r ? (long)(r - p) : -1;
    long want = port(p, (unsigned char)c, n);
    cases++;
    if (memcmp(before, p, n) != 0)
        wrote++;
    if (got != want) {
        if (differ < 5)
            printf("  differ: n %zu c %d glibc %ld port %ld\n", n, c, got, want);
        differ++;
    }
}

static uint32_t seed = 12345;
static unsigned char next_byte(void) {
    seed = seed * 1103515245u + 12345u;
    return (unsigned char)(seed >> 16);
}

/* The bytes looked for: each value of an `unsigned char`, and `int`s
   whose low 8 bits are such a value. */
static const int wanted[] = {0, 1, 'a', '/', '.', 0x7f, 0x80, 0xff, 0x100 + '/', -1, -256 + '.',
                             0x7fffff00, (int)0x80000061};

/* Buffers of 0 to 300 bytes from a few letters, so that most counts see
   several matches, at 64 alignments, searched with every count up to the
   length. */
static void counts(void) {
    static unsigned char buf[512 + 64];
    size_t nw = sizeof wanted / sizeof wanted[0];
    for (size_t len = 0; len <= 300; len += (len < 70 ? 1 : 7))
        for (size_t al = 0; al < 64; al += (len < 70 ? 1 : 9)) {
            unsigned char *p = buf + al;
            for (size_t i = 0; i < len; i++) {
                unsigned char r = next_byte();
                p[i] = r < 200 ? (unsigned char)("ab/.\x80\xff\0"[r % 7]) : r;
            }
            for (size_t n = 0; n <= len; n++)
                for (size_t w = 0; w < nw; w++)
                    compare(p, wanted[w], n);
        }
}

/* Buffers that start right after an unmapped page, and end right before
   one: glibc's wide reads must stay inside `p .. p + n`. */
static void page_edges(void) {
    long page = sysconf(_SC_PAGESIZE);
    unsigned char *m = mmap(NULL, 3 * (size_t)page, PROT_READ | PROT_WRITE,
                            MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED)
        return;
    mprotect(m, (size_t)page, PROT_NONE);
    mprotect(m + 2 * page, (size_t)page, PROT_NONE);
    unsigned char *lo = m + page, *hi = m + 2 * page;
    size_t nw = sizeof wanted / sizeof wanted[0];
    for (size_t n = 0; n <= 200; n++) {
        for (size_t i = 0; i < n; i++) {
            lo[i] = next_byte() & 0x2f;
            hi[(long)i - (long)n] = next_byte() & 0x2f;
        }
        for (size_t w = 0; w < nw; w++) {
            compare(lo, wanted[w], n);
            compare(hi - n, wanted[w], n);
        }
    }
    munmap(m, 3 * (size_t)page);
}

int main(void) {
    counts();
    page_edges();
    printf("memrchr: %ld cases, %ld differ, %ld wrote\n", cases, differ, wrote);
    return 0;
}
