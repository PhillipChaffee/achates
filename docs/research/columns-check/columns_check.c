/* What the theorem of `parse_line` (stream/cookies.c; src/equiv/columns.rs,
   equiv/Equiv/Columns.lean) assumes and says of its argument
   `char *cols[7]`, checked against mpv's own stream/cookies.c (rmpv
   formal/.mpv), compiled as it is but for one name: the build renames the
   call of `parse_line` in `load_cookies_from` to `checked_parse_line`,
   which is this file's and calls mpv's `parse_line`.

   * What it assumes (`Equiv.PtrSlots`, `Equiv.ApartAt`): `cols` points to
     7 pointers the C side may write, aligned to 8 bytes, which need not
     hold any; their 56 bytes are apart from the C string that `*ptr`
     points into, with its NUL, and from the 8 bytes of `ptr` itself, and
     those are apart from the string. Checked at each call mpv's own
     caller makes; the 7 pointers are filled with a pattern first, as
     nothing reads what was there.
   * What it says (`Equiv.ColumnsAre`): the result and `*ptr` are the
     port's, and each of the 7 pointers points as far into the string as
     the port's offset says, or the port's offset is the one it was given
     and the pointer is the one that was there. The port's function,
     written here from rmpv crates/stream/src/cookies.rs, is given two
     different arrays of offsets, as the theorem holds for each.

   The files are 20000 texts of up to 60 bytes, most of them letters, tabs
   and newlines, from a fixed seed.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     sed 's/if (parse_line(/if (checked_parse_line(/' $M/stream/cookies.c > cookies_hooked.c
     cc -std=c11 -O2 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$M/stream -I. \
       -o columns_check docs/research/columns-check/columns_check.c \
       $M/misc/bstr.c $M/common/common.c $M/ta/ta.c $M/ta/ta_talloc.c \
       $M/ta/ta_utils.c -lavutil -lm
     ./columns_check
   It prints, with gcc 13.3 and glibc 2.39 on x86-64:
     parse_line: 178817 calls, 4769 lines of seven columns
     hypotheses: 0 calls outside
     relation: 0 calls differ
   and exits with 0. Built with -DPLANT=1, a planted bug in the caller: the
   array lies on the string's own bytes. All calls are then outside the
   hypotheses, and it exits with 1 without a call of `parse_line`. Built
   with -DPLANT=2, a planted bug in the port's function: it stores the
   offset of a column before it looks at the byte that ends the column
   before. Then 174048 calls differ, and it exits with 1. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef PLANT
#define PLANT 0
#endif

static int checked_parse_line(char **ptr, char *cols[7]);
#include "cookies_hooked.c"

/* The text the C side reads as the cookie file, and its string. */
static char file[64];
static char *text;
static size_t text_size;

static long n_calls, n_lines, n_outside, n_differ;

bstr stream_read_file2(const char *filename, void *talloc_ctx, int flags,
                       struct mpv_global *global, int max_size)
{
    return bstrdup(talloc_ctx, bstr0(file));
}

void mp_msg(struct mp_log *log, int lev, const char *format, ...)
{
}

/* `parse_line` of crates/stream/src/cookies.rs. */
static int port_parse_line(const char *data, size_t *ptr, size_t cols[7])
{
    cols[0] = *ptr;
    for (int col = 1; col < 7; col++) {
        while (data[*ptr] > 31)
            *ptr += 1;
#if PLANT == 2
        cols[col] = *ptr + 1;
#endif
        if (!data[*ptr])
            return 0;
        *ptr += 1;
        if (data[*ptr - 1] != 9)
            return 0;
        cols[col] = *ptr;
    }
    return 1;
}

static bool apart(const void *a, size_t size_a, const void *b, size_t size_b)
{
    uintptr_t x = (uintptr_t)a, y = (uintptr_t)b;
    return x + size_a <= y || y + size_b <= x;
}

static int checked_parse_line(char **ptr, char *cols[7])
{
    /* The caller's string starts where its first call does. */
    if (!text) {
        text = *ptr;
        text_size = strlen(text) + 1;
    }
#if PLANT == 1
    cols = (char **)(((uintptr_t)text + 7) & ~(uintptr_t)7);
#endif
    n_calls++;
    bool holds = (uintptr_t)cols % sizeof(char *) == 0
        && *ptr >= text && *ptr < text + text_size
        && apart(cols, 7 * sizeof(char *), text, text_size)
        && apart(cols, 7 * sizeof(char *), ptr, sizeof(*ptr))
        && apart(ptr, sizeof(*ptr), text, text_size);
    if (!holds) {
        n_outside++;
        *ptr = text + text_size - 1;
        return 0;
    }

    char *was[7];
    memset(was, 0xAA, sizeof(was));
    memcpy(cols, was, sizeof(was));
    size_t start = *ptr - text;
    int res = parse_line(ptr, cols);
    n_lines += res;

    bool same = true;
    for (size_t given = 0; given < 2; given++) {
        size_t x[7], y[7], at = start;
        for (int i = 0; i < 7; i++)
            x[i] = y[i] = given * (100 + i);
        same &= port_parse_line(text, &at, y) == res && text + at == *ptr;
        for (int i = 0; i < 7; i++) {
            bool points = cols[i] == text + y[i];
            bool kept = y[i] == x[i] && cols[i] == was[i];
            same &= points || kept;
        }
    }
    n_differ += !same;
    return res;
}

static unsigned next_random(void)
{
    static uint32_t state = 1;
    state = state * 1103515245u + 12345u;
    return state >> 16;
}

int main(void)
{
    static const char bytes[] = {'a', 'T', 't', ' ', '\t', '\t', '\t', '\t', '\n', 31, (char)200};
    for (int i = 0; i < 20000; i++) {
        size_t len = next_random() % 60;
        for (size_t k = 0; k < len; k++)
            file[k] = bytes[next_random() % sizeof(bytes)];
        file[len] = 0;
        text = NULL;
        void *ctx = talloc_new(NULL);
        load_cookies_from(ctx, NULL, NULL, "cookies.txt");
        talloc_free(ctx);
    }
    printf("parse_line: %ld calls, %ld lines of seven columns\n", n_calls, n_lines);
    printf("hypotheses: %ld calls outside\n", n_outside);
    printf("relation: %ld calls differ\n", n_differ);
    return n_outside || n_differ;
}
