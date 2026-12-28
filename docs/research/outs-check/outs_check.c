/* What the template for a truth value and a `struct bstr` written through
   a pointer (src/equiv/truthout.rs, equiv/Equiv/Outs.lean) claims of
   `bstr_decode_hex`, `mp_parse_escape` and `mp_append_escaped_string`,
   checked against mpv's own ta/ta.c, misc/bstr.c and common/common.c
   (rmpv formal/.mpv), compiled as they are: this file includes them, and
   the link wraps malloc, calloc, realloc and free to count the
   allocator's calls.

   What each theorem claims, which each case checks against the port's
   result for its arguments, written in each case from the port's code
   (rmpv crates/misc/src/bstr.rs and common.rs):
   * `bstr_decode_hex(ctx, hex, &out)` against the port's
     `Option<Vec<u8>>`: true where the port returns `Some(v)`, and then
     `out` is a view of a live talloc allocation under `ctx` holding the
     bytes of `v`; false where it returns `None`, and then `out` holds
     what it held and nothing the call allocated is left (as many frees
     as mallocs).
   * `mp_parse_escape(ctx, &dst, &code)` against the port's `(bool,
     &[u8])` and the vector it gives back: the C side's result is the
     port's first half, and `code` after is the port's second half, on
     both paths; `dst` is a talloc buffer holding the port's vector.
     Where the C side returns false, `code` after is not always `code`
     before, whatever mpv's comment says: for a first half of a UTF-16
     surrogate pair and a bad second half, mpv has moved `code` past the
     first half, and so has the port.
   * `mp_append_escaped_string(ctx, &dst, &src)` against the port's
     `Option<&[u8]>` and its vector: true where the port returns
     `Some(rest)`, and then `src` after is `rest`; false where it returns
     `None`, and then `src` is as it was. After it `dst` is a talloc
     buffer holding the port's vector, or it is a view: `dst` held no
     allocation, `src` has no escape before its end or its first '"',
     and `dst` holds the port's vector but points into the bytes that
     `src` viewed at the call (`Equiv.FirstView`). mpv leaves such a
     view because its "guarantee copy" compares `dst->start` with
     `src->start` after it moved `src` on. The check prints "yes" for a
     buffer and "view" for a view that is as the theorem says.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     cc -std=c11 -O2 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$B/common \
       -Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free \
       -o outs_check docs/research/outs-check/outs_check.c \
       $M/ta/ta_talloc.c $M/ta/ta_utils.c -lavutil -lm
     ./outs_check
   It prints, with gcc 13.3 and glibc 2.39 on x86-64, "yes" for each
   case but these, and then the count:
     mp_append_escaped_string NULL + abc: view
     mp_append_escaped_string NULL + abc"x: view
     mp_append_escaped_string NULL + x: view
     27 cases, 3 views, 0 differ
   Built with -DPLANT, three planted bugs in the check's own claims: the
   output of `bstr_decode_hex` written where it returns false too (as
   `(bstr){0}`), `code` kept wherever `mp_parse_escape` returns false
   (mpv's comment), and no view after `mp_append_escaped_string`: `dst`
   is claimed a talloc buffer after every call. Then 8 of the 27 cases
   differ: the 4 where `bstr_decode_hex` returns false, the surrogate
   case of `mp_parse_escape`, and the 3 "view" cases. The program exits
   with 1 where a case differs, and with 0 otherwise. */
/* ta.c first: it includes ta.h without the wrappers that name each
   allocation's source line, which bstr.c's calls then do without. */
#include "ta/ta.c"
#include "misc/bstr.c"
#include "common/common.c"

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* The allocator's calls, counted between `count_start` and the reads. */
static int n_malloc, n_free;
void *__real_malloc(size_t size);
void *__real_calloc(size_t count, size_t size);
void *__real_realloc(void *ptr, size_t size);
void __real_free(void *ptr);
void *__wrap_malloc(size_t size)
{
    n_malloc++;
    return __real_malloc(size);
}
void *__wrap_calloc(size_t count, size_t size)
{
    n_malloc++;
    return __real_calloc(count, size);
}
void *__wrap_realloc(void *ptr, size_t size)
{
    if (!ptr)
        n_malloc++;
    return __real_realloc(ptr, size);
}
void __wrap_free(void *ptr)
{
    if (ptr)
        n_free++;
    __real_free(ptr);
}
static void count_start(void)
{
    n_malloc = n_free = 0;
}

static int cases, views, differ;

/* The parent of `ptr`, or NULL: talloc keeps it on the first child of a
   list of siblings only. */
static void *parent_of(void *ptr)
{
    struct ta_header *h = get_header(ptr);
    while (h->prev)
        h = h->prev;
    return h->parent ? PTR_FROM_HEADER(h->parent) : NULL;
}

static int same(bstr a, const char *b, size_t blen)
{
    return a.len == blen && (blen == 0 || memcmp(a.start, b, blen) == 0);
}

/* `b` is the start of a live talloc allocation holding `want`, or NULL
   with no bytes (`TaBstr`), and not in the block of the `n` bytes at
   `lo`, the bytes the other `struct bstr` viewed: the buffer before or a
   block the call made (`TaFresh`). */
static int ta_holds(bstr b, const char *want, size_t wlen, const char *lo, size_t n)
{
    if (!b.start)
        return wlen == 0;
    if ((const char *)b.start >= lo && (const char *)b.start <= lo + n)
        return 0;
    return ta_get_size(b.start) >= b.len && same(b, want, wlen);
}

static void report(const char *fn, const char *label, int claims, int view)
{
    cases++;
    if (!claims)
        differ++;
    else if (view)
        views++;
    printf("%s %s: %s\n", fn, label, !claims ? "DIFFERS" : view ? "view" : "yes");
}

/* `bstr_decode_hex` on `hex`; the port returns `Some` of the `vlen`
   bytes `v`, or `None` where `v` is NULL. */
static void decode_hex(const char *hex, const char *v, size_t vlen)
{
    void *ctx = talloc_new(NULL);
    static char sentinel[] = "sentinel";
    bstr out = {(unsigned char *)sentinel, 7};
    count_start();
    bool r = bstr_decode_hex(ctx, bstr0(hex), &out);
    int left = n_malloc - n_free;
    int claims;
    if (v) {
        claims = r && same(out, v, vlen) && out.start && parent_of(out.start) == ctx;
    } else {
#ifdef PLANT
        claims = !r && out.start == NULL && out.len == 0 && left == 0;
#else
        claims = !r && out.start == (unsigned char *)sentinel && out.len == 7 && left == 0;
#endif
    }
    report("bstr_decode_hex", hex, claims, 0);
    talloc_free(ctx);
}

/* `mp_parse_escape` on `code`, `dst` holding "pre" or NULL; the port
   returns `ok` and `rest`, and appends the `alen` bytes `app`. */
static void parse_escape(const char *code, bool held, bool ok, const char *rest,
                         const char *app, size_t alen)
{
    void *ctx = talloc_new(NULL);
    bstr dst = {0};
    if (held)
        bstr_xappend(ctx, &dst, bstr0("pre"));
    char want[64];
    size_t wlen = held ? 3 : 0;
    memcpy(want, "pre", wlen);
    memcpy(want + wlen, app, alen);
    wlen += alen;
    char *copy = talloc_strdup(ctx, code);
    bstr c = bstr0(copy);
    bool r = mp_parse_escape(ctx, &dst, &c);
    int code_ok = same(c, rest, strlen(rest)) && (!c.len || c.start >= (unsigned char *)copy);
#ifdef PLANT
    if (!r)
        code_ok = same(c, code, strlen(code));
#endif
    int claims = r == ok && code_ok && ta_holds(dst, want, wlen, copy, strlen(code));
    char label[80];
    snprintf(label, sizeof label, "%s%s", held ? "pre + " : "NULL + ", code);
    report("mp_parse_escape", label, claims, 0);
    talloc_free(ctx);
}

/* `mp_append_escaped_string` on `src`, `dst` holding "pre" or NULL; the
   port returns `Some(rest)` where `ok`, `None` otherwise, and its vector
   holds what it held and the `alen` bytes `app`. */
static void append_escaped(const char *src, bool held, bool ok, const char *rest,
                           const char *app, size_t alen)
{
    void *ctx = talloc_new(NULL);
    bstr dst = {0};
    if (held)
        bstr_xappend(ctx, &dst, bstr0("pre"));
    char want[64];
    size_t wlen = held ? 3 : 0;
    memcpy(want, "pre", wlen);
    memcpy(want + wlen, app, alen);
    wlen += alen;
    /* The bytes of `src` after two others in their block: a view into
       them is no talloc allocation's start. */
    char *copy = talloc_asprintf(ctx, "zz%s", src);
    bstr s = bstr_cut(bstr0(copy), 2);
    bool r = mp_append_escaped_string(ctx, &dst, &s);
    int src_ok = ok ? same(s, rest, strlen(rest))
                    : s.start == (unsigned char *)copy + 2 && s.len == strlen(src);
    /* `Equiv.FirstView`: only where `dst` held nothing and no escape
       comes before the end or the first quote. */
    size_t plain = strcspn(src, "\"\\");
    int view = !held && src[plain] != '\\' && same(dst, want, wlen)
               && dst.start >= (unsigned char *)copy + 2
               && dst.start + dst.len <= (unsigned char *)copy + 2 + strlen(src);
#ifdef PLANT
    view = 0;
#endif
    int claims = r == ok && src_ok
                 && (view || ta_holds(dst, want, wlen, copy, strlen(src) + 2));
    char label[80];
    snprintf(label, sizeof label, "%s%s", held ? "pre + " : "NULL + ", src);
    report("mp_append_escaped_string", label, claims, view);
    talloc_free(ctx);
}

int main(void)
{
    decode_hex("", "", 0);
    decode_hex("a", "", 0);
    decode_hex("0a", "\x0a", 1);
    decode_hex("0A1b", "\x0a\x1b", 2);
    decode_hex("123", "\x12", 1);
    decode_hex("zz", NULL, 0);
    decode_hex("0g", NULL, 0);
    decode_hex("00 1", NULL, 0);
    decode_hex("ffx0", NULL, 0);

    parse_escape("n", true, true, "", "\n", 1);
    parse_escape("nX", false, true, "X", "\n", 1);
    parse_escape("x41z", true, true, "z", "A", 1);
    parse_escape("x4", true, false, "x4", "", 0);
    parse_escape("xzz", true, false, "xzz", "", 0);
    parse_escape("u00e9", true, true, "", "\xc3\xa9", 2);
    parse_escape("ud83d\\ude00", true, true, "", "\xf0\x9f\x98\x80", 4);
    parse_escape("ud83dX", true, false, "ud83dX", "", 0);
    parse_escape("ud83d\\u0041", true, false, "u0041", "", 0);
    parse_escape("q", true, false, "q", "", 0);

    append_escaped("abc", true, true, "", "abc", 3);
    append_escaped("abc\"x", true, true, "\"x", "abc", 3);
    append_escaped("a\\nb", false, true, "", "a\nb", 3);
    append_escaped("a\\qb", true, false, "", "a", 1);
    append_escaped("abc", false, true, "", "abc", 3);
    append_escaped("abc\"x", false, true, "\"x", "abc", 3);
    append_escaped("x", false, true, "", "x", 1);
    append_escaped("ab\\\"", false, true, "", "ab\"", 3);

    printf("%d cases, %d views, %d differ\n", cases, views, differ);
    return differ != 0;
}
