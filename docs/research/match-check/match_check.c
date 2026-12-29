/* The bound on the language tag that the theorem of `mp_match_lang` assumes
   (`h_lang_small : s_lang.length < Equiv.allocBound`, src/equiv/short.rs
   `takes_apart`), checked against mpv's own misc/language.c (rmpv
   formal/.mpv), compiled as it is: this file includes it.

   The hypothesis, in plain words: `lang` is shorter than 2^20 bytes
   (1 MiB). It is a limit of the C model and not of mpv: `mp_match_lang`
   keeps a view of 16 bytes for each part of `lang` in a talloc array, and
   the model's allocator refuses 64 MiB or more, a result that agrees with
   nothing. The port keeps the parts in a vector. So the claim to check is
   that the bound hides no difference: on a tag of any length, mpv's
   `mp_match_lang` returns what the port returns.

   The port (rmpv crates/misc/src/language.rs, `mp_match_lang`), written out
   here as `port`, on mpv's own table of languages: it differs from the C in
   that it takes the parts by their offsets and has no talloc context.

   From 2147484 parts on (4 MiB or more) C's `(lang_parts_n - part) * 1000`
   overflows an `int`, which is undefined, and the theorem asks nothing of
   the port there; no case here has that many. The strings of the list have
   no bound in the theorem.

   The cases: 200000 seeded random pairs of a list of 0 to 4 tags (or a NULL
   list) and a tag of 0 to 12 bytes, from the letters `e`, `n`, `g`, `E`,
   `f`, `r` and `-`, a tag of the list being the tag itself one time in
   four; and tags of 2^20 - 1, 2^20, 2^20 + 1, 2^21 + 3 and 2^22 - 2 bytes,
   each as one part, with a `-` at three places, and with a `-` at every
   second byte, against a list of `en`, the tag without its last part, the
   tag with another last byte, and the tag.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     cc -std=c11 -O2 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$B/common \
       -o match_check docs/research/match-check/match_check.c \
       $M/misc/bstr.c $M/misc/path_utils.c $M/common/common.c $M/ta/ta.c \
       $M/ta/ta_talloc.c $M/ta/ta_utils.c -lavutil -lm
     ./match_check
   With gcc 13.3 and glibc 2.39 on x86-64 it prints
     cases: 200060, with a match: 75655, differ: 0
   and exits with 0. Built with -DPLANT, a planted bug: the function sees at
   most 2^20 - 1 bytes of a string, as if the bound were the code's. Then 26
   of the 48 cases of 2^20 bytes or more differ, no shorter one does, and it
   exits with 1. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "misc/bstr.h"
#ifdef PLANT
static bstr first_mebibyte(bstr s)
{
    if (s.len >= (size_t)1 << 20)
        s.len = ((size_t)1 << 20) - 1;
    return s;
}
#define bstr0(s) first_mebibyte(bstr0(s))
#endif
#include "misc/language.c"
#undef bstr0

struct view {
    const char *start;
    size_t len;
};

/* `bstrcasecmp` in the C locale, as the port has it. */
static int fold(unsigned char c)
{
    return c >= 'A' && c <= 'Z' ? c + 32 : c;
}

static int compare(struct view a, struct view b)
{
    size_t n = a.len < b.len ? a.len : b.len;
    for (size_t i = 0; i < n; i++) {
        int d = fold((unsigned char)a.start[i]) - fold((unsigned char)b.start[i]);
        if (d || !a.start[i])
            return d;
    }
    return a.len == b.len ? 0 : a.len > b.len ? 1 : -1;
}

static struct view usual_name(struct view s)
{
    size_t lower = 0, upper = MP_ARRAY_SIZE(langmap);
    while (lower < upper) {
        size_t i = (lower + upper) / 2;
        int d = compare(s, (struct view){langmap[i].match.s, langmap[i].match.l});
        if (d < 0)
            upper = i;
        else if (d > 0)
            lower = i + 1;
        else
            return (struct view){langmap[i].canonical.s, langmap[i].canonical.l};
    }
    return s;
}

/* The next part of `rest`, after any `-` it starts with, taken off it. */
static struct view split(struct view *rest)
{
    while (rest->len && *rest->start == '-') {
        rest->start++;
        rest->len--;
    }
    struct view s = {rest->start, 0};
    while (s.len < rest->len && s.start[s.len] != '-')
        s.len++;
    rest->start += s.len;
    rest->len -= s.len;
    return s;
}

struct pair {
    size_t start, len;
};

static struct view part_of(const char *lang, const struct pair *parts, size_t i)
{
    return (struct view){lang + parts[i].start, parts[i].len};
}

/* The port's `mp_match_lang`. */
static int port(char **langs, const char *lang)
{
    struct view rest = {lang, strlen(lang)};
    struct pair *parts = malloc((rest.len + 1) * sizeof(*parts));
    if (!parts)
        exit(2);
    int n = 0;
    while (rest.len) {
        struct view s = split(&rest);
        parts[n++] = (struct pair){(size_t)(s.start - lang), s.len};
    }
    int best = 0;
    for (int idx = 0; n && langs && langs[idx]; idx++) {
        rest = (struct view){langs[idx], strlen(langs[idx])};
        int part = 0, score = 0;
        while (rest.len) {
            struct view s = split(&rest);
            if (part == 0) {
                if (compare(usual_name(part_of(lang, parts, 0)), usual_name(s)))
                    break;
                score = INT32_MAX - idx;
            } else if (part >= n) {
                break;
            } else if (compare(part_of(lang, parts, (size_t)part), s)) {
                score -= 1000;
            }
            part++;
        }
        score -= (n - part) * 1000;
        if (score > best)
            best = score;
    }
    free(parts);
    return best;
}

static long cases, matched, differ;

static void one(char **langs, const char *lang)
{
    int c = mp_match_lang(langs, lang), r = port(langs, lang);
    cases++;
    matched += c > 0;
    if (c != r) {
        differ++;
        if (differ <= 20)
            printf("differ: a tag of %zu bytes: C %d, the port %d\n", strlen(lang), c, r);
    }
}

static uint64_t seed = 0x9e3779b97f4a7c15u;

static uint64_t next(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
}

static void tag(char *out)
{
    static const char letters[] = "engEfr--";
    size_t len = next() % 13;
    for (size_t k = 0; k < len; k++)
        out[k] = letters[next() % 8];
    out[len] = 0;
}

static void long_tag(size_t len, int shape)
{
    char *lang = malloc(len + 1), *cut = malloc(len + 1), *other = malloc(len + 1);
    if (!lang || !cut || !other)
        exit(2);
    memset(lang, 'a', len);
    lang[len] = 0;
    if (shape == 1)
        lang[2] = lang[len / 2] = lang[len - 2] = '-';
    for (size_t k = 1; shape == 2 && k < len; k += 2)
        lang[k] = '-';
    memcpy(cut, lang, len + 1);
    memcpy(other, lang, len + 1);
    char *last = strrchr(cut, '-');
    if (last)
        *last = 0;
    other[len - 1] = 'b';
    char en[] = "en";
    one((char *[]){en, NULL}, lang);
    one((char *[]){en, cut, NULL}, lang);
    one((char *[]){en, other, NULL}, lang);
    one((char *[]){en, cut, lang, NULL}, lang);
    free(lang);
    free(cut);
    free(other);
}

int main(void)
{
    for (int i = 0; i < 200000; i++) {
        char lang[13], text[4][13];
        char *langs[5] = {0};
        tag(lang);
        size_t n = next() % 5;
        for (size_t k = 0; k < n; k++) {
            if (next() % 4)
                tag(text[k]);
            else
                memcpy(text[k], lang, sizeof(lang));
            langs[k] = text[k];
        }
        one(n || next() % 2 ? langs : NULL, lang);
    }
    static const size_t sizes[] = {
        ((size_t)1 << 20) - 1, (size_t)1 << 20, ((size_t)1 << 20) + 1,
        ((size_t)1 << 21) + 3, ((size_t)1 << 22) - 2,
    };
    for (size_t s = 0; s < sizeof(sizes) / sizeof(sizes[0]); s++)
        for (int shape = 0; shape < 3; shape++)
            long_tag(sizes[s], shape);
    printf("cases: %ld, with a match: %ld, differ: %ld\n", cases, matched, differ);
    return differ ? 1 : 0;
}
