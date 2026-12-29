/* What the templates over a static array of structs
   (src/equiv/entry.rs, src/equiv/sides/sims_rows.rs,
   equiv/Equiv/SimRows.lean) say of `lang_compare`, of glibc's `bsearch`
   and of `canonicalize`, checked against mpv's own misc/language.c (rmpv
   formal/.mpv), compiled as it is: this file includes it. A macro puts
   the check between `canonicalize` and `bsearch`, and between `bsearch`
   and `lang_compare`; `bsearch` is the inline one of
   bits/stdlib-bsearch.h.

   * The array (`Equiv.IsRows`): an entry is 8 bytes, the port's fields
     one after another (`match_s`, `match_l`, `canonical_s`,
     `canonical_l`) with no padding, and each of the two lengths is at
     most 3, its array's.
   * What the theorem of `lang_compare` assumes (`Equiv.BstrIn` and
     `Equiv.Entry`): its first argument points to a `struct bstr` whose
     bytes are outside the struct, and its second to the start of one of
     the 206 entries. Checked at each call `bsearch` makes.
   * What the theorem of `bsearch` says: it goes over the same entries, in
     the same order, as the loop of the port's `canonicalize`, written
     here from rmpv crates/misc/src/language.rs, and ends at an entry of
     the same index, or at null where the port's loop finds nothing.
   * What the theorem of `canonicalize` says: the view it returns holds
     the bytes the port returns.

   The keys are every `match` and `canonical` string of the array, each as
   it is, in upper case, and with a byte more or less, and a few others.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     cc -std=c11 -O2 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$B/common \
       -o entry_check docs/research/entry-check/entry_check.c \
       $M/misc/bstr.c $M/misc/path_utils.c $M/common/common.c $M/ta/ta.c \
       $M/ta/ta_talloc.c $M/ta/ta_utils.c -lavutil -lm
     ./entry_check
   It prints, with gcc 13.3 and glibc 2.39 on x86-64:
     entries: 206 of 206 laid out as the port's
     lang_compare: 12329 calls, 0 outside the hypotheses
     canonicalize: 1656 keys, 0 differ
   Three planted bugs in the check's own model: with -DPLANT=1,
   `lang_compare` gets a pointer one byte into an entry (all 1656 first
   calls are then outside the hypotheses); with -DPLANT=2, the port's loop
   rounds the middle up (1620 keys differ); with -DPLANT=3, the port's
   `lang_compare` takes byte 4 for the length of `match`, which is byte 3
   (584 keys differ). The program exits with 1 where a case differs, and
   with 0 otherwise. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef PLANT
#define PLANT 0
#endif

typedef int (*compare_fn)(const void *key, const void *entry);
static void *checked_bsearch(const void *key, const void *base, size_t count, size_t size,
                             compare_fn compare);
#define bsearch checked_bsearch
#include "misc/language.c"
#undef bsearch

#define ENTRIES MP_ARRAY_SIZE(langmap)

/* The entries a search looks at, in order, and where it ends: the index of
   the entry found, or -1. */
struct walk {
    size_t looked[64];
    int count;
    int found;
};

static struct walk c_walk;
static compare_fn c_compare;
static const char *c_table;
static int calls, outside;

/* What stands between `bsearch` and `lang_compare`. */
static int checked_compare(const void *key, const void *entry)
{
    calls++;
    entry = (const char *)entry + (PLANT == 1);
    const bstr *k = key;
    uintptr_t at = (uintptr_t)entry - (uintptr_t)c_table;
    uintptr_t lo = (uintptr_t)k, start = (uintptr_t)k->start;
    bool apart = start + k->len <= lo || start >= lo + sizeof(*k);
    if (at % sizeof(langmap[0]) || at / sizeof(langmap[0]) >= ENTRIES || !apart) {
        outside++;
        return 0;
    }
    c_walk.looked[c_walk.count++] = at / sizeof(langmap[0]);
    return c_compare(key, entry);
}

static void *checked_bsearch(const void *key, const void *base, size_t count, size_t size,
                             compare_fn compare)
{
    c_walk = (struct walk){.found = -1};
    c_compare = compare;
    c_table = base;
    void *r = bsearch(key, base, count, size, checked_compare);
    if (r)
        c_walk.found = ((const char *)r - c_table) / size;
    return r;
}

/* The bytes of entry `i`, as the port's fields. */
static const unsigned char *entry_bytes(size_t i)
{
    return (const unsigned char *)&langmap[i];
}

/* The port's `lang_compare`: `match_s[..match_l]` of the entry. */
static int port_compare(bstr key, size_t i)
{
    const unsigned char *e = entry_bytes(i);
    return bstrcasecmp(key, (bstr){(unsigned char *)e, e[PLANT == 3 ? 4 : 3]});
}

/* The port's `canonicalize`. */
static bstr port_canonicalize(bstr lang, struct walk *w)
{
    *w = (struct walk){.found = -1};
    size_t lower = 0, upper = ENTRIES;
    while (lower < upper) {
        size_t idx = (lower + upper + (PLANT == 2 && upper - lower > 1)) / 2;
        w->looked[w->count++] = idx;
        int comparison = port_compare(lang, idx);
        if (comparison < 0) {
            upper = idx;
        } else if (comparison > 0) {
            lower = idx + 1;
        } else {
            const unsigned char *e = entry_bytes(idx);
            w->found = idx;
            return (bstr){(unsigned char *)e + 4, e[7]};
        }
    }
    return lang;
}

static int keys, differ;

static void check(const char *text, size_t len)
{
    unsigned char copy[8];
    memcpy(copy, text, len);
    bstr key = {copy, len};
    struct walk port;
    bstr want = port_canonicalize(key, &port);
    bstr got = canonicalize(key);
    keys++;
    if (got.len != want.len || memcmp(got.start, want.start, got.len) != 0 ||
        c_walk.found != port.found || c_walk.count != port.count ||
        memcmp(c_walk.looked, port.looked, port.count * sizeof(port.looked[0])) != 0)
        differ++;
}

/* The key as it is, in upper case, and a byte longer and shorter. */
static void check_forms(const char *text, size_t len)
{
    char buf[8] = {0};
    memcpy(buf, text, len);
    check(buf, len);
    check(buf, len - 1);
    buf[len] = 'x';
    check(buf, len + 1);
    for (size_t i = 0; i < len; i++)
        buf[i] = buf[i] - 'a' + 'A';
    check(buf, len);
}

int main(void)
{
    int laid_out = 0;
    for (size_t i = 0; i < ENTRIES; i++) {
        const struct lang *l = &langmap[i];
        const unsigned char *e = entry_bytes(i);
        laid_out += sizeof(*l) == 8 && memcmp(e, l->match.s, 3) == 0 && e[3] == l->match.l &&
                    memcmp(e + 4, l->canonical.s, 3) == 0 && e[7] == l->canonical.l &&
                    e[3] <= 3 && e[7] <= 3;
        check_forms(l->match.s, l->match.l);
        check_forms(l->canonical.s, l->canonical.l);
    }
    const char *others[] = {"", "a", "zz", "zzz", "en-u", "\xff\xff", "0", "{{{"};
    for (size_t i = 0; i < MP_ARRAY_SIZE(others); i++)
        check(others[i], strlen(others[i]));
    printf("entries: %d of %zu laid out as the port's\n", laid_out, ENTRIES);
    printf("lang_compare: %d calls, %d outside the hypotheses\n", calls, outside);
    printf("canonicalize: %d keys, %d differ\n", keys, differ);
    return laid_out != ENTRIES || outside || differ;
}
