/* The bound on the argument that the theorem of `bstr_sanitize_utf8_latin1`
   assumes (`h_s_small : s_s.length < Equiv.allocBound`,
   src/equiv/short.rs), checked against mpv's own misc/bstr.c (rmpv
   formal/.mpv), compiled as it is: this file includes it, and ta/ta.c for an
   allocation's parent.

   The hypothesis, in plain words: the argument is shorter than 2^20 bytes
   (1 MiB). It is a limit of the C model and not of mpv: the function
   copies its argument into a talloc buffer that grows, with two bytes for
   each byte that is no UTF-8, and the model's allocator refuses 64 MiB or
   more, a result that agrees with nothing; the theorems of the callees
   that grow the buffer (`bstr_xappend`, `mp_append_utf8_bstr`) ask that it
   stays below 2 MiB. So the claim to check is that the bound hides no
   difference: on an argument of any length, mpv's
   `bstr_sanitize_utf8_latin1` gives what the port gives. Where the port
   gives `None` (every byte is part of a UTF-8 sequence), C returns its
   argument, the same pointer and length. Where the port gives a vector, C
   returns those bytes in an allocation under the talloc parent it was
   given.

   The port (rmpv crates/misc/src/bstr.rs, `bstr_sanitize_utf8_latin1`,
   with `bstr_decode_utf8`, `decode_utf8_sequence`, `check_decoded_utf8`
   and common.rs's `mp_append_utf8_bstr`), written out here as `port`, on a
   buffer of its own, with none of mpv's code.

   The cases: the empty argument; 20000 seeded random arguments of 1 to 12
   bytes over 17 bytes that start, continue and break UTF-8 sequences; and
   arguments of 2^20 - 1, 2^20, 2^20 + 1, 2^21 + 3, 2^24 + 1 and 2^26 + 5
   bytes, each in five shapes: ASCII only; only bytes that are no UTF-8
   (the result is twice as long); three-byte sequences with a bad byte at
   the start, in the middle and at the end; ASCII with a sequence cut off
   at the end; and random bytes of the 17.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     cc -std=c11 -O2 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$B/common \
       -o sanitize_check docs/research/sanitize-check/sanitize_check.c \
       $M/common/common.c $M/ta/ta_talloc.c $M/ta/ta_utils.c -lavutil -lm
     ./sanitize_check
   With gcc 13.3 and glibc 2.39 on x86-64 it prints
     cases: 20031, kept: 471, copied: 19560, bytes compared: 510739535, differ: 0
   and exits with 0. Built with -DPLANT, a planted bug: `resize_append`
   gives up where the allocation it must grow holds 2^21 bytes or more, as
   if a limit of the model were the code's. Then 11 of the 12 cases of
   2^21 + 3 bytes or more that copy differ, no shorter one does, and it
   exits with 1. */
#include <setjmp.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "ta/ta.c"

#ifdef PLANT
static jmp_buf gave_up;
#undef SIZE_MAX
#define SIZE_MAX ((size_t)1 << 22)
#define abort() longjmp(gave_up, 1)
#endif
#include "misc/bstr.c"
#ifdef PLANT
#undef abort
#endif

/* The parent of `ptr`, or NULL: talloc keeps it on the first child of a
   list of siblings only. */
static void *parent_of(void *ptr)
{
    struct ta_header *h = get_header(ptr);
    while (h->prev)
        h = h->prev;
    return h->parent ? PTR_FROM_HEADER(h->parent) : NULL;
}

/* The port's vector. */
static unsigned char *vec;
static size_t vec_len, vec_cap;

static void push(const unsigned char *p, size_t n)
{
    if (vec_len + n > vec_cap) {
        vec_cap = 2 * (vec_len + n);
        vec = realloc(vec, vec_cap);
        if (!vec)
            exit(2);
    }
    memcpy(vec + vec_len, p, n);
    vec_len += n;
}

static unsigned log2_of(uint32_t v)
{
    unsigned n = 0;
    while (v >>= 1)
        n++;
    return n;
}

/* `bstr_decode_utf8` of the port on the `len` bytes at `s`, not empty: the
   code point or a negative code, and in `*used` the bytes it took where
   the result is not negative. */
static int port_decode(const unsigned char *s, size_t len, size_t *used)
{
    uint32_t first = s[0];
    *used = 1;
    if (first < 128)
        return (int)first;
    int bytes = 7 - (int)log2_of((first ^ 255) & 255);
    if (bytes < 2 || bytes > 4)
        return -1;
    uint32_t cp = first & (127u >> bytes);
    size_t pos = 1;
    for (int n = 1; n < bytes; n++) {
        if (pos == len || (s[pos] & 0xC0) != 0x80)
            return -2;
        cp = (cp << 6) | (s[pos] & 0x3Fu);
        pos++;
    }
    if (cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF))
        return -1;
    uint32_t min = bytes == 2 ? 0x80 : 1u << (5 * bytes - 4);
    if (cp < min)
        return -3;
    *used = pos;
    return (int)cp;
}

/* The port's `mp_append_utf8_bstr`. */
static void port_put(uint32_t cp)
{
    unsigned char data[8];
    size_t n = 0;
    if (cp < 0x80) {
        data[n++] = (unsigned char)cp;
    } else {
        unsigned bytes = (log2_of(cp | 1) + 4) / 5;
        unsigned shift = (bytes - 1) * 6;
        data[n++] = (unsigned char)((256 - (256 >> bytes)) | (cp >> shift));
        while (shift >= 6) {
            shift -= 6;
            data[n++] = (unsigned char)(0x80 | ((cp >> shift) & 0x3f));
        }
    }
    push(data, n);
}

/* The port's `bstr_sanitize_utf8_latin1`: false for `None`, else the
   vector in `vec`. */
static bool port(const unsigned char *s, size_t len)
{
    vec_len = 0;
    bool replaced = false;
    size_t at = 0, first_ok = 0;
    while (at < len) {
        size_t used;
        if (port_decode(s + at, len - at, &used) >= 0) {
            at += used;
        } else {
            push(s + first_ok, at - first_ok);
            port_put(s[at]);
            replaced = true;
            at += 1;
            first_ok = at;
        }
    }
    if (!replaced)
        return false;
    if (first_ok != len)
        push(s + first_ok, len - first_ok);
    return true;
}

static long cases, kept, copied, compared, differ;

static void one(unsigned char *s, size_t len)
{
    cases++;
    bool some = port(s, len);
    void *ctx = talloc_new(NULL);
    bool same;
#ifdef PLANT
    if (setjmp(gave_up)) {
        same = false;
    } else
#endif
    {
        struct bstr r = bstr_sanitize_utf8_latin1(ctx, (struct bstr){s, len});
        if (!some) {
            kept++;
            same = r.start == s && r.len == len;
        } else {
            copied++;
            compared += (long)vec_len;
            same = r.start != s && r.len == vec_len && r.start &&
                   memcmp(r.start, vec, vec_len) == 0 && parent_of(r.start) == ctx;
        }
    }
    if (!same) {
        differ++;
        if (differ <= 20)
            printf("differ: %zu bytes, the port %s\n", len, some ? "copies" : "keeps");
    }
    talloc_free(ctx);
}

static uint64_t seed = 0x9e3779b97f4a7c15u;

static uint64_t next(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
}

static const unsigned char letters[17] = {
    0x00, 0x41, 0x7f, 0x80, 0x82, 0x90, 0xa0, 0xac, 0xbf,
    0xc0, 0xc2, 0xe0, 0xe2, 0xed, 0xf0, 0xf4, 0xff,
};

int main(void)
{
    unsigned char small[12];
    one(small, 0);
    for (int i = 0; i < 20000; i++) {
        size_t len = 1 + next() % 12;
        for (size_t k = 0; k < len; k++)
            small[k] = letters[next() % 17];
        one(small, len);
    }

    static const size_t sizes[] = {
        ((size_t)1 << 20) - 1, (size_t)1 << 20,        ((size_t)1 << 20) + 1,
        ((size_t)1 << 21) + 3, ((size_t)1 << 24) + 1, ((size_t)1 << 26) + 5,
    };
    for (size_t k = 0; k < sizeof(sizes) / sizeof(sizes[0]); k++) {
        size_t len = sizes[k];
        unsigned char *big = malloc(len);
        if (!big)
            return 2;
        for (int shape = 0; shape < 5; shape++) {
            if (shape == 0) {
                memset(big, 'a', len);
            } else if (shape == 1) {
                memset(big, 0xff, len);
            } else if (shape == 2) {
                static const unsigned char euro[3] = {0xe2, 0x82, 0xac};
                for (size_t i = 0; i < len; i++)
                    big[i] = euro[i % 3];
                big[0] = big[len / 2] = big[len - 1] = 0x80;
            } else if (shape == 3) {
                memset(big, 'a', len);
                big[len - 2] = 0xe2;
                big[len - 1] = 0x82;
            } else {
                for (size_t i = 0; i < len; i++)
                    big[i] = letters[next() % 17];
            }
            one(big, len);
        }
        free(big);
    }

    printf("cases: %ld, kept: %ld, copied: %ld, bytes compared: %ld, differ: %ld\n", cases, kept,
           copied, compared, differ);
    return differ ? 1 : 0;
}
