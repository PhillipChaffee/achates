/* What the theorem of `mp_url_escape` (stream/stream.c; src/equiv/optstr.rs)
   assumes of its argument `const char *ok`, checked against mpv's own
   stream/stream.c (rmpv formal/.mpv): the build cuts the function and its
   two tables out of it.

   * What it assumes (`Equiv.OptCStr`): `ok` is NULL where the port's
     argument is `None`, and else points to a C string that holds the
     bytes of the port's slice. mpv's callers pass two literals and no
     NULL; the header allows NULL.
   * What it says: the C side returns a new talloc allocation under
     `talloc_ctx` that holds the port's bytes and a NUL. `ta.c` is
   included, so that the check reads the allocation's header.

   The port's function is written here from rmpv crates/stream/src/stream.rs.
   The sets are NULL, the empty string, mpv's two literals, and 200 random
   strings, a fourth of them after a `~`; each with the URLs of one byte
   (255) and 200 random ones, from a fixed seed.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     sed -n '/^static const char hex_digits/p;/^static const char url_default_ok/,/;$/p;/^char \*mp_url_escape(/,/^}/p' \
       $M/stream/stream.c > url_escape.inc
     cc -std=c11 -O2 -D_GNU_SOURCE -I$B -I$M -I. \
       -o optstr_check docs/research/optstr-check/optstr_check.c \
       $M/ta/ta_talloc.c $M/ta/ta_utils.c
     ./optstr_check
   It prints, with gcc 13.3 and glibc 2.39 on x86-64:
     NULL: 455 calls, 0 differ
     a string: 92365 calls, 0 differ
   and exits with 0. Built with -DPLANT=1, a planted bug in the port: it
   takes `None` for the set `~`. Built with -DPLANT=2, a planted bug in the
   relation: the C side gets NULL where the port has an argument. Each
   then has calls that differ, and it exits with 1. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "ta/ta.c"
#include "ta/ta_talloc.h"

#ifndef PLANT
#define PLANT 0
#endif

#include "url_escape.inc"

/* `url_escape_as_is` of crates/stream/src/stream.rs; `ok` is NULL for
   `None`. */
static bool port_as_is(char c, const char *ok, bool negate)
{
    if (ok && negate)
        return !strchr(ok + 1, c);
    return strchr(url_default_ok, c) || (ok && strchr(ok, c));
}

/* `mp_url_escape` there; returns the length. */
static size_t port_url_escape(const char *url, const char *ok, char *rv)
{
#if PLANT == 1
    ok = ok ? ok : "~";
#endif
    static const char digits[] = "0123456789ABCDEF";
    bool negate = ok && ok[0] == '~';
    size_t n = 0;
    for (; *url; url++) {
        unsigned char c = *url;
        if (port_as_is(*url, ok, negate)) {
            rv[n++] = *url;
        } else {
            rv[n++] = '%';
            rv[n++] = digits[c / 16];
            rv[n++] = digits[c % 16];
        }
    }
    return n;
}

enum { LONGEST = 40 };

static long n_calls[2], n_differ[2];

static void check(const char *url, const char *ok)
{
    char want[3 * LONGEST + 1];
    size_t len = port_url_escape(url, ok, want);
    void *ctx = talloc_new(NULL);
    char *got = mp_url_escape(ctx, url, PLANT == 2 ? NULL : ok);
    bool same = get_header(got)->parent == get_header(ctx) && strlen(got) == len && !memcmp(got, want, len);
    talloc_free(ctx);
    n_calls[!!ok]++;
    n_differ[!!ok] += !same;
}

static unsigned next_random(void)
{
    static uint32_t state = 1;
    state = state * 1103515245u + 12345u;
    return state >> 16;
}

static void fill(char *s)
{
    size_t len = next_random() % LONGEST;
    for (size_t i = 0; i < len; i++)
        s[i] = 1 + next_random() % 255;
    s[len] = 0;
}

static void check_set(const char *ok)
{
    char url[LONGEST + 1] = {0};
    for (int c = 1; c < 256; c++) {
        url[0] = c;
        url[1] = 0;
        check(url, ok);
    }
    for (int i = 0; i < 200; i++) {
        fill(url);
        check(url, ok);
    }
}

int main(void)
{
    check_set(NULL);
    check_set("");
    check_set("~|%");
    check_set(":/?#[]@!$&'()*+,;=%");
    for (int i = 0; i < 200; i++) {
        char ok[LONGEST + 2] = "~";
        fill(ok + (i % 4 == 0));
        check_set(ok);
    }
    printf("NULL: %ld calls, %ld differ\n", n_calls[0], n_differ[0]);
    printf("a string: %ld calls, %ld differ\n", n_calls[1], n_differ[1]);
    return n_differ[0] || n_differ[1];
}
