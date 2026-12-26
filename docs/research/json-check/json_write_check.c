/* What the templates for a tree a C function writes as JSON
   (src/equiv/treearg.rs, src/equiv/tastr.rs, equiv/Equiv/SimWriteTree.lean,
   equiv/Equiv/TaStr.lean) assume and claim of `json_append` and
   `json_append_str`, checked against mpv's own misc/json.c, misc/bstr.c
   and ta/ta.c (rmpv formal/.mpv), compiled as they are.

   The hypotheses, each checked before a call on random trees of every
   kind of node, to depth 4:
   H1 (`Equiv.memWithout`) no node, list, array or string of the tree is in
      the allocation of the `struct bstr`, of the `char *` or of the buffer;
   H2 (`Equiv.Json.Printed`) a `double` that is a NaN has no sign bit. The C
      model has one NaN. The check is over the bits: the text `%f` gives a
      `double` is the text it gives the same `double` with a NaN's bits
      put to the one quiet NaN, for every double but a NaN with its sign
      bit set, for which it is not;
   H3 (`h_src_small`) the text of the tree is shorter than 1 MiB, and
      (`Equiv.TaFits`, `Equiv.TaRoom`) the buffer's allocation at most
      1 MiB or twice its text and one byte;
   H4 (`Equiv.TaStr`) `*dst` is NULL, or the start of a talloc allocation
      with the string and then a NUL.

   The claims, checked after every call:
   C1 the bytes the buffer held are its first bytes still, and `len` is
      their number and that of the bytes appended (`Equiv.TaBstr`);
   C2 every byte of the tree is as it was (`Equiv.LiveKept`);
   C3 the buffer is the one before or a new allocation (`Equiv.TaFresh`),
      it fits its text (`Equiv.TaFits`), and its talloc parent is the one
      it had;
   C4 of `json_append_str`: `*dst` is the start of that buffer
      (`Equiv.TaStrOut`), and the 8 bytes on either side of the pointer are
      as they were (`Equiv.TaStrGrown`);
   C5 the text is what the same call appends to nothing, and what a string
      holds after its first NUL is not kept (`Equiv.Loop.cnt`).
   The theorem of `json_append_str` does not say that a NUL follows the
   text, since no theorem of a function that appends to a talloc buffer
   says so. mpv's code writes one after every append; the check counts the
   calls after which it is there.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     cc -std=c11 -O2 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$B/common \
       -o json_write_check docs/research/json-check/json_write_check.c \
       $M/misc/bstr.c $M/common/common.c $M/ta/ta_talloc.c \
       $M/ta/ta_utils.c -lavutil -lm
     ./json_write_check
   It prints, with gcc 13.3 and glibc 2.39 on x86-64:
     doubles: 1000000, 175312 of them a NaN with its sign
     json_append_str: 100000 calls, 39885 moved the buffer, 183 left it NULL, 99817 left a NUL after it
     0 differ
   Three planted bugs, each of which makes it exit 1: built with
   -DPLANT_ALIAS, a string of the tree may be the buffer itself (9989
   differ); with -DPLANT_NAN the sign of a NaN is not excepted (175312
   differ); with -DPLANT_STAY the buffer is taken not to move (39885
   differ). */
#include "ta/ta.c"
#include "misc/json.c"

#include <float.h>
#include <stdio.h>

static uint64_t state = 88172645463325252u;
static uint64_t rnd(uint64_t n)
{
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state % n;
}

static int differ;
#define CLAIM(what, holds)                                      \
    do {                                                        \
        if (!(holds)) {                                         \
            if (differ++ < 5)                                   \
                printf("differs: %s\n", what);                  \
        }                                                       \
    } while (0)

/* H2: the text of a double and of its bits with a NaN made the one NaN. */
static uint64_t some_bits(void)
{
    static const uint64_t special[] = {
        0, 1ull << 63, 0x7ff0000000000000, 0xfff0000000000000,
        0x7ff8000000000000, 0xfff8000000000000, 0x7ff0000000000001,
        0xfff0000000000001, 1, 0x7fefffffffffffff,
    };
    uint64_t r = rnd(4);
    uint64_t bits = rnd(UINT64_MAX);
    if (r == 0)
        return special[rnd(sizeof(special) / sizeof(special[0]))];
    if (r == 1)
        return bits | 0x7ff0000000000000;
    return bits;
}

static double of_bits(uint64_t bits)
{
    double d;
    memcpy(&d, &bits, 8);
    return d;
}

static int n_signed_nan;
static void check_double(void)
{
    uint64_t bits = some_bits();
    bool is_nan = (bits & INT64_MAX) > 0x7ff0000000000000;
    bool excepted = is_nan && bits >> 63;
    char as_it_is[400], one_nan[400];
    snprintf(as_it_is, sizeof(as_it_is), "%f", of_bits(bits));
    snprintf(one_nan, sizeof(one_nan), "%f",
             of_bits(is_nan ? 0x7ff8000000000000 : bits));
    bool same = !strcmp(as_it_is, one_nan);
    n_signed_nan += excepted;
#ifdef PLANT_NAN
    excepted = false;
#endif
    CLAIM("H2, the text of a double", same == !excepted);
}

/* The tree's allocations, with their bytes before a call. */
#define MAX_PARTS 4096
static struct part {
    void *ptr;
    size_t size;
    void *copy;
} parts[MAX_PARTS];
static int n_parts;

static void *part(void *ctx, size_t size)
{
    void *p = ta_zalloc_size(ctx, size);
    mp_assert(n_parts < MAX_PARTS);
    parts[n_parts++] = (struct part){p, size, NULL};
    return p;
}

static char *some_string(void *ctx)
{
    size_t n = rnd(12);
    char *s = part(ctx, n + 1);
    for (size_t i = 0; i < n; i++)
        s[i] = rnd(3) ? "ab\"\\\n\t/"[rnd(7)] : (char)(1 + rnd(255));
    return s;
}

static void some_node(void *ctx, struct mpv_node *n, int depth)
{
    static const mpv_format leaves[] = {
        MPV_FORMAT_NONE, MPV_FORMAT_STRING, MPV_FORMAT_FLAG,
        MPV_FORMAT_INT64, MPV_FORMAT_DOUBLE, MPV_FORMAT_BYTE_ARRAY,
    };
    bool list = depth > 0 && rnd(2);
    n->format = !list ? leaves[rnd(rnd(8) ? 5 : 6)]
              : rnd(2) ? MPV_FORMAT_NODE_ARRAY : MPV_FORMAT_NODE_MAP;
    switch (n->format) {
    case MPV_FORMAT_STRING:
        n->u.string = some_string(ctx);
        break;
    case MPV_FORMAT_FLAG:
        n->u.flag = rnd(3);
        break;
    case MPV_FORMAT_INT64:
        n->u.int64 = (int64_t)rnd(UINT64_MAX) >> rnd(64);
        break;
    case MPV_FORMAT_DOUBLE: {
        uint64_t bits = some_bits();
        n->u.double_ = of_bits(isnan(of_bits(bits)) ? bits & INT64_MAX : bits);
        break;
    }
    case MPV_FORMAT_NODE_ARRAY:
    case MPV_FORMAT_NODE_MAP: {
        struct mpv_node_list *l = n->u.list = part(ctx, sizeof(*l));
        l->num = rnd(5);
        l->values = part(ctx, (l->num + 1) * sizeof(l->values[0]));
        if (n->format == MPV_FORMAT_NODE_MAP)
            l->keys = part(ctx, (l->num + 1) * sizeof(l->keys[0]));
        for (int i = 0; i < l->num; i++) {
            some_node(ctx, &l->values[i], depth - 1);
            if (l->keys)
                l->keys[i] = some_string(ctx);
        }
        break;
    }
    default:
        break;
    }
}

static void keep_tree(void *ctx)
{
    for (int i = 0; i < n_parts; i++) {
        parts[i].copy = ta_xmemdup(ctx, parts[i].ptr, parts[i].size);
    }
}

static void check_tree(void)
{
    for (int i = 0; i < n_parts; i++)
        CLAIM("C2, a byte of the tree",
              !memcmp(parts[i].copy, parts[i].ptr, parts[i].size));
}

/* The parent of `ptr`: talloc keeps it on the first of its siblings. */
static void *parent_of(void *ptr)
{
    struct ta_header *h = get_header(ptr);
    while (h->prev)
        h = h->prev;
    return h->parent ? PTR_FROM_HEADER(h->parent) : NULL;
}

/* H1: no part of the tree is in the allocation at `str`. */
static bool outside(char *str)
{
    size_t room = ta_get_size(str);
    for (int i = 0; i < n_parts; i++) {
        char *p = parts[i].ptr;
        if (str && p < str + room && str < p + parts[i].size)
            return false;
    }
    return true;
}

static bool fits(size_t size, size_t len)
{
    size_t twice = 2 * len + 1;
    return size <= (twice > (1 << 20) ? twice : 1 << 20);
}

/* A `char *` between two words the call must not touch. */
struct holder {
    uint64_t before;
    char *str;
    uint64_t after;
};

static int n_moved, n_nul, n_null, n_calls;
static void check_call(void)
{
    void *ctx = talloc_new(NULL);
    n_parts = 0;
    struct mpv_node *src = part(ctx, sizeof(*src));
    some_node(ctx, src, rnd(5));
    int indent = (int)rnd(4) - 1;

    /* The buffer: NULL, or a string with room after it, and bytes after
       its NUL that are not its. */
    void *owner = talloc_new(ctx);
    size_t room = 1 + rnd(200), len = 0;
    char *str = NULL;
    if (rnd(8)) {
        str = ta_zalloc_size(owner, room);
        len = rnd(room);
        memset(str, 'x', room);
        str[len] = 0;
    }
#ifdef PLANT_ALIAS
    if (len && src->format == MPV_FORMAT_STRING) {
        src->u.string = str;
        parts[1] = (struct part){str, len + 1, NULL};
    }
#endif
    CLAIM("H1, a part of the tree in the buffer", outside(str));
    if (!outside(str)) {
        /* The call would read what it writes. */
        talloc_free(ctx);
        return;
    }
    char *held = ta_xmemdup(ctx, str ? str : "", len + 1);
    keep_tree(ctx);

    bstr alone = {0};
    int r_alone = json_append(&alone, src, indent);
    CLAIM("H3, the text", alone.len < 1 << 20);

    struct holder h = {rnd(UINT64_MAX), str, rnd(UINT64_MAX)}, was = h;
    int r = json_append_str(&h.str, src, indent);
    n_calls++;
    size_t all = len + alone.len;
    CLAIM("C1, the result", r == r_alone);
    CLAIM("C4, a byte beside the pointer",
          h.before == was.before && h.after == was.after);
    if (h.str) {
        CLAIM("C3, the allocation", fits(ta_get_size(h.str), all));
        CLAIM("C3, the parent", parent_of(h.str) == (str ? owner : NULL));
        CLAIM("C1, the bytes held", !memcmp(h.str, held, len));
        CLAIM("C5, the bytes appended",
              !alone.len || !memcmp(h.str + len, alone.start, alone.len));
        n_nul += ta_get_size(h.str) > all && !h.str[all];
    } else {
        CLAIM("C1, a NULL buffer", !str && !all);
        n_null++;
    }
    n_moved += h.str != str;
#ifdef PLANT_STAY
    CLAIM("the buffer stays (planted)", h.str == str);
#endif
    check_tree();
    if (!str)
        talloc_free(h.str);
    talloc_free(alone.start);
    talloc_free(ctx);
}

int main(void)
{
    for (int i = 0; i < 1000000; i++)
        check_double();
    printf("doubles: 1000000, %d of them a NaN with its sign\n", n_signed_nan);
    for (int i = 0; i < 100000; i++)
        check_call();
    printf("json_append_str: %d calls, %d moved the buffer, %d left it NULL, %d left a "
           "NUL after it\n", n_calls, n_moved, n_null, n_nul);
    printf("%d differ\n", differ);
    return differ != 0;
}
