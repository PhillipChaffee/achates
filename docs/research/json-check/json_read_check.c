/* What the templates for a function that reads a tagged tree off a text
   (src/equiv/tree_read.rs, equiv/Equiv/Read.lean, equiv/Equiv/SimRead.lean)
   assume and claim of `read_id`, `read_str`, `read_sub` and `json_parse`,
   checked at every call that mpv's own misc/json.c makes of them, on random
   texts. The build renames the four definitions, so that each call, also
   one of the readers' own, goes through the checks here.

   The hypotheses, checked before each call:
   H1 (`h_src_str`, `h_src_pos`, `h_src_small`) the cursor is in the text
      or at its NUL; the text is shorter than 1 MiB;
   H2 (`h_dst_src`, `h_dst_text`, `h_src_apart`) the 16 bytes of the node,
      the 8 of the cursor and the text with its NUL lie apart;
   H3 (`h_p_errno_dst`, `h_p_errno_src`, `h_p_errno_text`) `errno`'s 4 bytes
      lie apart from all three;
   H4 (`Equiv.NotStatic`) none of the four is in the program's own static
      objects or string literals.
   That the three may be written (`Equiv.Host.Writable`) is so because the
   reader is given them to write; a text in read-only memory would crash.

   The claims (`Equiv.Read.Gives`), checked after each call:
   C1 the result is 0 or -1;
   C2 the text is as long as before, up to the byte before the cursor of
      the call it is as it was, and the cursor has not gone back and is at
      most at the NUL;
   C3 the 16 bytes on either side of the node are as they were (only a
      part of the frame that the theorem states, `Equiv.Read.GrownBy`);
   C4 (`Equiv.Read.Stays`) where the result is 0, the node reads the same,
      to its leaves, from a copy of its 16 bytes at another place, and
      whatever the text holds from its new cursor on.
   Of the node where the result is -1, nothing is claimed: json.c says that
   it is invalid then.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     sed -E 's/^(static )?int (read_id|read_str|read_sub|json_parse)\(/\1int real_\2(/' \
       $M/misc/json.c > json_hooked.c
     cc -std=c11 -O2 -D_GNU_SOURCE -I. -I$B -I$M -I$M/misc -I$M/include -I$B/common \
       -o json_read_check docs/research/json-check/json_read_check.c \
       $M/misc/bstr.c $M/common/common.c $M/ta/ta.c $M/ta/ta_talloc.c \
       $M/ta/ta_utils.c -lavutil -lm
     ./json_read_check
   It prints, with gcc 13.3 and glibc 2.39 on x86-64:
     read_id: 107394 calls, 58125 gave a node
     read_str: 126170 calls, 90594 gave a node
     read_sub: 180114 calls, 42073 gave a node
     json_parse: 403102 calls, 180801 gave a node
     65357 strings lie in the text
     0 differ
   Five planted bugs, each of which makes it exit 1: built with
   -DPLANT_TEXT, no byte of the text is taken to change (385667 differ);
   with -DPLANT_STAY, a node is taken not to depend on the text before its
   cursor either (104172 differ); with -DPLANT_APART, the first node lies
   in the text (110637 differ, all from H2 on); with -DPLANT_ERRNO,
   `errno` is taken to be the text's first bytes (816780 differ); with
   -DPLANT_STATIC, the cursor is a static variable (816780 differ). */
#include <errno.h>
#include <float.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "misc/json.h"

static int read_id(void *ta_parent, struct mpv_node *dst, char **src);
static int read_str(void *ta_parent, struct mpv_node *dst, char **src);
static int read_sub(void *ta_parent, struct mpv_node *dst, char **src, int max_depth);

#include "json_hooked.c"

#define ROUNDS 200000
#define BOUND (1 << 20)

static char *text;
static size_t len;
static long bad, calls[4], given[4], in_place;

static unsigned long long seed = 1;
static unsigned rnd(unsigned n)
{
    seed = seed * 6364136223846793005ull + 1442695040888963407ull;
    return (unsigned)(seed >> 33) % n;
}

static void fail(const char *what)
{
    if (bad++ < 5)
        printf("differs: %s, on `%s`\n", what, text);
}

static int apart(const void *a, size_t n, const void *b, size_t k)
{
    return (const char *)a + n <= (const char *)b || (const char *)b + k <= (const char *)a;
}

/* The node to its leaves, as text. */
static void dump(FILE *f, const struct mpv_node *n)
{
    switch (n->format) {
    case MPV_FORMAT_STRING:
        fprintf(f, "s%zu:%s;", strlen(n->u.string), n->u.string);
        break;
    case MPV_FORMAT_FLAG:
        fprintf(f, "f%d;", n->u.flag);
        break;
    case MPV_FORMAT_INT64:
        fprintf(f, "i%lld;", (long long)n->u.int64);
        break;
    case MPV_FORMAT_DOUBLE:
        fprintf(f, "d%a;", n->u.double_);
        break;
    case MPV_FORMAT_NODE_ARRAY:
    case MPV_FORMAT_NODE_MAP:
        fprintf(f, "%c%d[", n->format == MPV_FORMAT_NODE_MAP ? 'm' : 'a', n->u.list->num);
        for (int i = 0; i < n->u.list->num; i++) {
            if (n->format == MPV_FORMAT_NODE_MAP)
                fprintf(f, "k%s=", n->u.list->keys[i]);
            dump(f, &n->u.list->values[i]);
        }
        fprintf(f, "]");
        break;
    default:
        fprintf(f, "n%d;", (int)n->format);
    }
}

static char *dumped(const struct mpv_node *n)
{
    char *s = NULL;
    size_t k = 0;
    FILE *f = open_memstream(&s, &k);
    dump(f, n);
    fclose(f);
    return s;
}

/* The program's image: its code, literals and static objects. */
extern const char __executable_start[], _end[];

static int is_static(const void *p, size_t n)
{
    return !apart(p, n, __executable_start, _end - __executable_start);
}

static int inside(const struct mpv_node *n)
{
    if (n->format == MPV_FORMAT_STRING)
        return !apart(n->u.string, 1, text, len + 1);
    return 0;
}

static int checked(int which, void *up, struct mpv_node *dst, char **src, int max_depth)
{
    calls[which]++;
    char *at = *src;
    if (at < text || at > text + len || text[len] || len >= BOUND)
        fail("H1");
    if (!apart(dst, 16, src, 8) || !apart(dst, 16, text, len + 1) || !apart(src, 8, text, len + 1))
        fail("H2");
    const void *e = &errno;
#ifdef PLANT_ERRNO
    e = text;
#endif
    if (!apart(e, 4, dst, 16) || !apart(e, 4, src, 8) || !apart(e, 4, text, len + 1))
        fail("H3");
    if (is_static(dst, 16) || is_static(src, 8) || is_static(text, len + 1) || is_static(e, 4))
        fail("H4");
    char *before = malloc(len + 1);
    memcpy(before, text, len + 1);
    int r = which == 0   ? real_read_id(up, dst, src)
            : which == 1 ? real_read_str(up, dst, src)
            : which == 2 ? real_read_sub(up, dst, src, max_depth)
                         : real_json_parse(up, dst, src, max_depth);
    if (r != 0 && r != -1)
        fail("C1");
    size_t kept = at - text;
#ifdef PLANT_TEXT
    kept = len + 1;
#endif
    if (memcmp(before, text, kept) || text[len] || *src < at || *src > text + len)
        fail("C2");
    if (r == 0) {
        given[which]++;
        in_place += which < 2 && inside(dst);
        char *one = dumped(dst);
        struct mpv_node moved = *dst;
        char *now = malloc(len + 1);
        memcpy(now, text, len + 1);
        size_t from = *src - text;
#ifdef PLANT_STAY
        from = 0;
#endif
        for (size_t i = from; i < len; i++)
            text[i] = "x\"\\ ]"[rnd(5)];
        char *two = dumped(&moved);
        if (strcmp(one, two))
            fail("C4");
        memcpy(text, now, len + 1);
        free(now);
        free(one);
        free(two);
    }
    free(before);
    return r;
}

static int read_id(void *up, struct mpv_node *dst, char **src)
{
    return checked(0, up, dst, src, 0);
}

static int read_str(void *up, struct mpv_node *dst, char **src)
{
    return checked(1, up, dst, src, 0);
}

static int read_sub(void *up, struct mpv_node *dst, char **src, int max_depth)
{
    return checked(2, up, dst, src, max_depth);
}

int json_parse(void *up, struct mpv_node *dst, char **src, int max_depth)
{
    return checked(3, up, dst, src, max_depth);
}

/* A random text: a value of JSON with mpv's extensions, some of whose
   bytes are then changed. */
static void put(char *b, size_t cap, size_t *n, const char *s)
{
    size_t k = strlen(s);
    if (*n + k < cap) {
        memcpy(b + *n, s, k);
        *n += k;
    }
}

static void value(char *b, size_t cap, size_t *n, int d)
{
    static const char *const leaves[] = {
        "null", "true", "false", "12", "-7", "1.5e3", "-", "99999999999999999999", "\"\"", "\"abc\"",
        "\"a\\nb\"", "\"\\u0041\\u0000z\"", "\"\\\"q\\\\\"", "\"\\u00zz\"", "\"\\ud83d\\ude00\"", "nan",
        "inf", "\"open", "1e400",
    };
    static const char *const keys[] = {
        "a", "key1", "_x", "\"k\"", "\"k\\tk\"", "\"\\u0000\"", "a ", "1", "k_9 ",
    };
    static const char *const gaps[] = {"", "", " ", "\n\t "};
    unsigned what = rnd(d ? 4 : 2);
    put(b, cap, n, gaps[rnd(4)]);
    if (what < 2) {
        put(b, cap, n, leaves[rnd(sizeof(leaves) / sizeof(leaves[0]))]);
        return;
    }
    put(b, cap, n, what == 2 ? "[" : "{");
    for (unsigned i = rnd(6); i > 0; i--) {
        if (what == 3) {
            put(b, cap, n, gaps[rnd(4)]);
            put(b, cap, n, keys[rnd(sizeof(keys) / sizeof(keys[0]))]);
            put(b, cap, n, gaps[rnd(4)]);
            put(b, cap, n, rnd(4) ? ":" : "=");
        }
        value(b, cap, n, d - 1);
        put(b, cap, n, gaps[rnd(4)]);
        if (i > 1 || rnd(4) == 0)
            put(b, cap, n, ",");
    }
    put(b, cap, n, gaps[rnd(4)]);
    put(b, cap, n, what == 2 ? "]" : "}");
}

int main(void)
{
    static char buf[4096];
    for (long i = 0; i < ROUNDS; i++) {
        size_t n = 0;
        value(buf, sizeof(buf), &n, 4);
        buf[n] = 0;
        for (unsigned k = rnd(3) ? 0 : 1 + rnd(3); k > 0 && n > 0; k--)
            buf[rnd(n)] = "\"\\[]{},:=x1- \n"[rnd(14)];
        len = n;
        text = malloc(len + 1);
        memcpy(text, buf, len + 1);
        unsigned char room[48];
        memset(room, 0x5a, sizeof(room));
        void *up = rnd(8) ? talloc_new(NULL) : NULL;
#ifdef PLANT_STATIC
        static
#endif
        char *cursor;
        cursor = text;
        struct mpv_node *dst = (void *)(room + 16);
#ifdef PLANT_APART
        if (len > 64)
            dst = (void *)(text + 32 - (uintptr_t)text % 8);
#endif
        json_parse(up, dst, &cursor, 1 + rnd(6));
        for (int k = 0; k < 16; k++)
            if (room[k] != 0x5a || room[32 + k] != 0x5a)
                fail("C3");
        talloc_free(up);
        free(text);
    }
    static const char *const names[] = {"read_id", "read_str", "read_sub", "json_parse"};
    for (int k = 0; k < 4; k++)
        printf("%s: %ld calls, %ld gave a node\n", names[k], calls[k], given[k]);
    printf("%ld strings lie in the text\n%ld differ\n", in_place, bad);
    return bad != 0;
}
