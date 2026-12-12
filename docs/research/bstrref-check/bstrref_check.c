/* What the template for a `struct bstr *` parameter (src/equiv/bstrref.rs,
   equiv/Equiv/BstrRef.lean) assumes of the C side, and the reasons it
   gives for the functions it leaves, checked against mpv's own
   misc/bstr.c and misc/path_utils.c (rmpv formal/.mpv at d11ffba),
   compiled as they are: this file includes them.

   Before each call the output's 16 bytes are filled with 0xAA. A case
   counts as "written" when any of them changed.

   * Outputs the template takes, which the C side must write on every
     path, to the bstr the port returns for them:
     - bstr_splitchar (str, &rest, c): `rest` is `str` from just after the
       first `c`, or empty at the end of `str` when there is none;
     - bstr_eatstart (&s, prefix) and bstr_eatstart0 (&s, prefix): `s` is
       the rest after `prefix` when `s` starts with it, else as it was.
     A case differs where the bytes after the call are not that bstr.
   * Outputs the template refuses (`check_outputs`, "writes ... only on
     some paths"), which the C side leaves as they were on some path:
     - bstr_decode_utf8 (s, &out_next): left on bytes that are not UTF-8
       and on the empty string;
     - bstr_split_utf8 (str, &out_next): left on the same;
     - split_ext (path, &root): left where the name has no extension;
     - mp_split_proto (path, &out_url): left where `path` is no URL.
     A case differs where the C side wrote the output on such a path, or
     left it on another.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     cc -std=c11 -O2 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$B/common \
       -o bstrref_check docs/research/bstrref-check/bstrref_check.c \
       $M/common/common.c $M/ta/ta.c $M/ta/ta_talloc.c $M/ta/ta_utils.c \
       -lavutil -lm
     ./bstrref_check
   It prints, with gcc 13.3 and glibc 2.39 on x86-64:
     bstr_splitchar: 6 cases, 6 written, 0 differ
     bstr_eatstart: 5 cases, 0 differ
     bstr_eatstart0: 3 cases, 0 differ
     bstr_decode_utf8: 4 cases, 2 written, 2 left, 0 differ
     bstr_split_utf8: 4 cases, 2 written, 2 left, 0 differ
     split_ext: 5 cases, 2 written, 3 left, 0 differ
     mp_split_proto: 4 cases, 2 written, 2 left, 0 differ
   Built with -DPLANT, two planted bugs in the check's own model: `rest`
   starts at the `c` (one byte early), and every output is expected
   written. The 4 splitchar cases where `c` occurs and every left case
   (9) then differ. */
#include "misc/bstr.c"
#include "misc/path_utils.c"

#include <stdio.h>

#ifdef PLANT
#define AFTER_SEP 0
#define LEFT_OK 0
#else
#define AFTER_SEP 1
#define LEFT_OK 1
#endif

static struct bstr fill(void)
{
    struct bstr b;
    memset(&b, 0xAA, sizeof(b));
    return b;
}

static bool written(struct bstr b)
{
    struct bstr f = fill();
    return memcmp(&b, &f, sizeof(b)) != 0;
}

static bool same(struct bstr a, struct bstr b)
{
    return a.start == b.start && a.len == b.len;
}

static int differ;

static void report(const char *name, int cases, int wrote, int left, int d, bool lefts)
{
    if (lefts)
        printf("%s: %d cases, %d written, %d left, %d differ\n", name, cases, wrote, left, d);
    else if (wrote >= 0)
        printf("%s: %d cases, %d written, %d differ\n", name, cases, wrote, d);
    else
        printf("%s: %d cases, %d differ\n", name, cases, d);
    differ += d;
}

static void check_splitchar(void)
{
    const char *cases[] = {"a,b", "abc", ",x", "x,", ",,", ""};
    int n = 0, wrote = 0, d = 0;
    for (size_t k = 0; k < sizeof(cases) / sizeof(cases[0]); k++) {
        struct bstr str = bstr0(cases[k]);
        struct bstr rest = fill();
        bstr_splitchar(str, &rest, ',');
        const char *sep = memchr(str.start, ',', str.len);
        size_t pos = sep ? (size_t)(sep - (const char *)str.start) + AFTER_SEP : str.len;
        struct bstr want = {str.start + pos, str.len - pos};
        n++;
        wrote += written(rest);
        d += !same(rest, want);
    }
    report("bstr_splitchar", n, wrote, 0, d, false);
}

static void check_eatstart(void)
{
    const char *cases[][2] = {{"hello", "he"}, {"hello", "x"}, {"hello", ""},
                              {"", ""}, {"he", "hello"}};
    int n = 0, d = 0;
    for (size_t k = 0; k < sizeof(cases) / sizeof(cases[0]); k++) {
        struct bstr s = bstr0(cases[k][0]), p = bstr0(cases[k][1]);
        struct bstr s0 = s;
        bool r = bstr_eatstart(&s, p);
        bool starts = p.len <= s0.len && memcmp(s0.start, p.start, p.len) == 0;
        struct bstr want = starts ? (struct bstr){s0.start + p.len, s0.len - p.len} : s0;
        n++;
        d += r != starts || !same(s, want);
    }
    report("bstr_eatstart", n, -1, 0, d, false);
    const char *zero[][2] = {{"hello", "he"}, {"hello", "x"}, {"", ""}};
    n = 0;
    d = 0;
    for (size_t k = 0; k < sizeof(zero) / sizeof(zero[0]); k++) {
        struct bstr s = bstr0(zero[k][0]);
        struct bstr s0 = s;
        size_t plen = strlen(zero[k][1]);
        bool r = bstr_eatstart0(&s, zero[k][1]);
        bool starts = plen <= s0.len && memcmp(s0.start, zero[k][1], plen) == 0;
        struct bstr want = starts ? (struct bstr){s0.start + plen, s0.len - plen} : s0;
        n++;
        d += r != starts || !same(s, want);
    }
    report("bstr_eatstart0", n, -1, 0, d, false);
}

/* One case of an output the C side writes on some paths only: `wants`
   says whether this path writes it. */
static void tally(struct bstr out, bool wants, int *wrote, int *left, int *d)
{
    bool w = written(out);
    *wrote += w;
    *left += !w;
    *d += w != (wants || !LEFT_OK);
}

static void check_utf8(void)
{
    const char *cases[] = {"\xff", "", "a", "\xc3\xa9x"};
    bool wants[] = {false, false, true, true};
    int wrote = 0, left = 0, d = 0;
    for (size_t k = 0; k < 4; k++) {
        struct bstr out = fill();
        bstr_decode_utf8(bstr0(cases[k]), &out);
        tally(out, wants[k], &wrote, &left, &d);
    }
    report("bstr_decode_utf8", 4, wrote, left, d, true);
    wrote = left = d = 0;
    for (size_t k = 0; k < 4; k++) {
        struct bstr out = fill();
        bstr_split_utf8(bstr0(cases[k]), &out);
        tally(out, wants[k], &wrote, &left, &d);
    }
    report("bstr_split_utf8", 4, wrote, left, d, true);
}

static void check_paths(void)
{
    const char *exts[] = {"file", "dir/x.", "a.txt", "dir/b.tar.gz", "dir.d/file"};
    bool ext_wants[] = {false, false, true, true, false};
    int wrote = 0, left = 0, d = 0;
    for (size_t k = 0; k < 5; k++) {
        struct bstr root = fill();
        split_ext(bstr0(exts[k]), &root);
        tally(root, ext_wants[k], &wrote, &left, &d);
    }
    report("split_ext", 5, wrote, left, d, true);
    const char *urls[] = {"file.mkv", "/abs/path", "http://host/x", "ytdl://y"};
    bool url_wants[] = {false, false, true, true};
    wrote = left = d = 0;
    for (size_t k = 0; k < 4; k++) {
        struct bstr out = fill();
        mp_split_proto(bstr0(urls[k]), &out);
        tally(out, url_wants[k], &wrote, &left, &d);
    }
    report("mp_split_proto", 4, wrote, left, d, true);
}

int main(void)
{
    check_splitchar();
    check_eatstart();
    check_utf8();
    check_paths();
    return differ != 0;
}
