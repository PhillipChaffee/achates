/* The contracts `Equiv.Contract.avDictSet` (equiv/Equiv/AvDict.lean),
   `Equiv.Contract.avDictGet` and `Equiv.Contract.avDictFree`
   (equiv/Equiv/AvioOpen.lean), checked against the system's libavutil.

   The contracts, in plain words. A dictionary is the list of its entries,
   and NULL is the empty one. `av_dict_set (pm, key, value, 0)`, for a key
   and a value that are C strings, takes the first entry whose key is the
   same but for the case of ASCII letters out, puts the last entry in its
   place, and adds the new entry at the end, with the bytes of the key and
   the value as they are now. `av_dict_get (dict, "", t,
   AV_DICT_IGNORE_SUFFIX)` returns the first entry for a NULL `t`, the next
   one for an entry, and NULL after the last; an entry is a `char *key` at
   byte 0 and a `char *value` at byte 8. `av_dict_free (pm)` ends the
   dictionary and sets the pointer to NULL. Of the program's memory the
   three write the pointer at `pm` only.

   Their callers in stream/ are `mp_setup_av_network_options`, `cookies.c`
   and `open_f` of stream_lavf.c, by way of `mp_set_avdict` and
   `mp_avdict_print_unset` of common/av_common.c.

   The check keeps the list next to 2000 dictionaries, in this program,
   after the port's text (`av_dict_set` and `without_entry` of the port's
   crates/stream/src/av_common.rs), and walks the dictionary after each of
   the up to 24 calls. The keys are from a small set, in either case, so
   about half the calls replace an entry; a key or a value can be empty, and
   holds any byte but NUL. The key's and the value's own bytes are written
   over after each call.

   Build and run, from the achates repository:
     cc -std=c11 -O2 -D_GNU_SOURCE -o av_dict_check \
       docs/research/contract-check/av_dict_check.c -lavutil
     ./av_dict_check
   It exits with 0 when nothing differs. Built with -DPLANT=1, a planted
   bug, the list compares keys with the case; with -DPLANT=2 the entries
   after the one taken out move up by one; with -DPLANT=3 the call for a new
   key writes a byte of the program's memory; with -DPLANT=4 the walk ends
   before the last entry. Each exits with 1.

   Run on 2026-12-27 with libavutil 58.29.100: 2000 dictionaries, 23750
   sets, 11175 of them of a key the dictionary has, 0 differ; 92544 differ
   with PLANT=1, 58437 with PLANT=2, 12575 with PLANT=3, 23750 with
   PLANT=4. */
#include <libavutil/dict.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>

enum { BLOCKS = 16, DICTS = 2000, CALLS = 24, TEXT = 40 };

static uint8_t *block[BLOCKS], *copy[BLOCKS];
static size_t size_of[BLOCKS];

static void snapshot(void)
{
    for (int i = 0; i < BLOCKS; i++)
        memcpy(copy[i], block[i], size_of[i]);
}

static int stray(void)
{
    for (int i = 0; i < BLOCKS; i++)
        if (memcmp(copy[i], block[i], size_of[i]))
            return 1;
    return 0;
}

static int differ;
static void bad(const char *what)
{
    if (differ++ < 5)
        printf("  %s\n", what);
}

/* The port's dictionary. */
struct entry { char key[TEXT], value[TEXT]; };
static struct entry list[CALLS];
static int count;

static void port_set(const char *key, const char *value)
{
#if defined(PLANT) && PLANT == 1
    int (*same)(const char *, const char *) = strcmp;
#else
    int (*same)(const char *, const char *) = strcasecmp;
#endif
    int i = 0;
    while (i < count && same(list[i].key, key))
        i++;
    if (i < count) {
#if defined(PLANT) && PLANT == 2
        memmove(&list[i], &list[i + 1], (count - i - 1) * sizeof(list[0]));
        count--;
#else
        list[i] = list[--count];
#endif
    }
    strcpy(list[count].key, key);
    strcpy(list[count++].value, value);
}

static void walk(AVDictionary *d)
{
    AVDictionaryEntry *t = NULL;
    snapshot();
    for (int i = 0;; i++) {
        t = av_dict_get(d, "", t, AV_DICT_IGNORE_SUFFIX);
#if defined(PLANT) && PLANT == 4
        if (t && i == count - 1)
            t = NULL;
#endif
        if (!t || i >= count) {
            if (t || i != count)
                bad("another number of entries");
            break;
        }
        char *kv[2];
        memcpy(kv, t, sizeof(kv));
        if (strcmp(kv[0], list[i].key) || strcmp(kv[1], list[i].value))
            bad("another entry");
    }
    if (stray())
        bad("av_dict_get wrote the program's memory");
}

static const char *const keys[] = {
    "", "a", "ab", "user_agent", "headers", "cookies", "tls_verify", "\xe4", "timeout", "rtsp_transport",
};

int main(void)
{
    srand(1);
    for (int i = 0; i < BLOCKS; i++) {
        size_of[i] = 1 + rand() % 5000;
        block[i] = malloc(size_of[i]);
        copy[i] = malloc(size_of[i]);
        for (size_t j = 0; j < size_of[i]; j++)
            block[i][j] = rand();
    }
    int sets = 0, replaced = 0;
    for (int k = 0; k < DICTS; k++) {
        AVDictionary *d = NULL;
        count = 0;
        walk(d);
        for (int n = rand() % (CALLS + 1); n > 0; n--) {
            char *key = malloc(TEXT), *value = malloc(TEXT);
            strcpy(key, keys[rand() % (sizeof(keys) / sizeof(keys[0]))]);
            for (char *p = key; *p; p++)
                if (*p >= 'a' && *p <= 'z' && rand() % 3 == 0)
                    *p -= 32;
            size_t len = rand() % TEXT;
            for (size_t i = 0; i < len; i++)
                value[i] = 1 + rand() % 255;
            value[len] = 0;
            int had = count;
            port_set(key, value);
            sets++;
            replaced += count == had;
            snapshot();
            if (av_dict_set(&d, key, value, 0) < 0)
                bad("av_dict_set had no memory");
#if defined(PLANT) && PLANT == 3
            if (count != had)
                block[3][0] ^= 1;
#endif
            if (stray())
                bad("av_dict_set wrote the program's memory");
            if (!d)
                bad("no dictionary after av_dict_set");
            memset(key, 'x', TEXT - 1);
            memset(value, 'x', TEXT - 1);
            free(key);
            free(value);
            walk(d);
        }
        snapshot();
        av_dict_free(&d);
        if (d || stray())
            bad("av_dict_free left more than a NULL");
    }
    printf("av_dict: %d dictionaries, %d sets, %d of them of a key it has, %d differ\n", DICTS, sets,
           replaced, differ);
    return differ != 0;
}
