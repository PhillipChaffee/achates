/* What the theorems of the ICY reader and of the tags take of the memory
   their arguments lie in, at mpv's compiled C (libmpv.a of rmpv's
   formal/.mpv-build, the build the emitted C is checked against). These are
   hypotheses, not contracts: each must hold of what mpv's own functions
   leave, or the theorems say nothing of a second call.

   - `IcyAt` (equiv/Equiv/SimIcy.lean), of mp_icy_add_header, mp_icy_process
     and mp_icy_get_metadata: the struct is a talloc allocation of 4168
     bytes, its members where the emitted C reads them; `headers.start` and
     `packet.start` are NULL or two different allocations under the struct,
     with no child and no destructor, and hold their `len` bytes. The
     headers' has at most 1 MiB, or twice the headers' bytes and one more;
     the packet's at most 1 MiB.
   - of mp_icy_process: in the state ICY_META the bytes collected and those
     still to come are at most 4080, the metadata buffer's size without its
     last byte; and `state` is one of the three.
   - `Tags.Holds` (equiv/Equiv/Tags.lean and SimTags.lean), of
     mp_tags_set_bstr: the struct is a talloc allocation; `keys` and
     `values` are NULL, or arrays under it with room for `num_keys` pointers,
     each the start of an allocation of its own under the struct that holds a
     C string; none of these has a destructor or a child. Neither the key
     nor the value is in one of them (`Outside`), at each call from
     network.c and at the check's own.

   The check makes 200 ICY readers and gives each 200 random header lines,
   blocks of a stream, resets and questions for the metadata, and looks at
   the struct after each; the headers go past 1 MiB in one reader. One case
   is outside the hypothesis, and the last line but one of the output shows
   it: mp_icy_reset sets the headers' length to 0 and keeps their buffer, so
   after more than 512 KiB of headers and a reset the buffer is longer than
   the bound, until as many bytes are there again. It does
   3000 random steps each on 100 tags with every function of common/tags.c
   that changes tags, and looks at the tags after each. No other file of mpv
   writes the members of a `struct mp_tags`.

   Build and run (the include and library flags of the mpv build):
     B=/home/user/rmpv/formal/.mpv-build
     cc -std=gnu11 -O1 @$B/harness.rsp -o icy_state_check \
       docs/research/contract-check/icy_state_check.c \
       $B/libmpv.a @$B/harness-link.rsp -Wl,--wrap=mp_tags_set_bstr
     ./icy_state_check
   It exits with 0 when nothing differs. Built with -DPLANT=1, a planted
   bug, a value of the tags is put under another value; with -DPLANT=2 the
   check takes the metadata buffer for 16 bytes shorter; with -DPLANT=3 a
   header is appended with its allocation moved out from under the struct.
   Each exits with 1.

   Run on 2026-12-28 with mpv's build of formal/.mpv: 790890 checks of the
   reader and 27324551 of tags, 0 differ, at 26665 calls of mp_tags_set_bstr
   from network.c; 581156 differ with PLANT=1, 3837 with PLANT=2 and 39024
   with PLANT=3. 2440610 bytes of headers and a reset leave a buffer of
   2560704 bytes. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "common/tags.h"
#include "misc/bstr.h"
#include "mpv/client.h"
#include "player/client.h"
#include "stream/network.h"
#include "stream/stream.h"
#include "ta/ta_talloc.h"

#ifndef PLANT
#define PLANT 0
#endif

/* The header of ta.c in this build; main checks it. */
struct ta_header {
    size_t size;
    struct ta_header *prev, *next, *child, *parent;
    void (*destructor)(void *);
    unsigned int canary;
    struct ta_header *leak_next, *leak_prev;
    const char *name;
};
#define HEADER ((sizeof(struct ta_header) + 15) & ~(size_t)15)
#define TO_HEADER(p) ((struct ta_header *)((char *)(p) - HEADER))

/* The struct of network.c, as the emitted C reads it. */
struct icy {
    uint64_t metaint, data_read;
    uint32_t state;
    size_t pending, pos;
    char buf[4081];
    bstr headers, packet;
    bool dirty;
};
_Static_assert(sizeof(struct icy) == 4168, "size");
_Static_assert(offsetof(struct icy, state) == 16, "state");
_Static_assert(offsetof(struct icy, pending) == 24, "pending");
_Static_assert(offsetof(struct icy, buf) == 40, "buf");
_Static_assert(offsetof(struct icy, headers) == 4128, "headers");
_Static_assert(offsetof(struct icy, packet) == 4144, "packet");
_Static_assert(offsetof(struct icy, dirty) == 4160, "dirty");
_Static_assert(sizeof(struct mp_tags) == 24 && offsetof(struct mp_tags, num_keys) == 16, "tags");

static int checks, differ;

static void expect(bool ok, const char *what)
{
    checks++;
    if (!ok && differ++ < 5)
        printf("  differs: %s\n", what);
}

/* `p` is an allocation right under `parent`, with no child and no destructor. */
static bool leaf_under(void *p, void *parent)
{
    struct ta_header *h = TO_HEADER(p), *f = h;
    if (h->canary != 0xD3ADB3EF || h->child || h->destructor)
        return false;
    while (f->prev)
        f = f->prev;
    return f->parent == TO_HEADER(parent);
}

static void check_buffer(struct icy *i, bstr b, size_t most, const char *what)
{
    if (!b.start) {
        expect(!b.len, what);
        return;
    }
    expect(leaf_under(b.start, i), what);
    size_t size = talloc_get_size(b.start);
    expect(b.len <= size && size <= most, what);
}

static void check_icy(struct mp_icy *p)
{
    struct icy *i = (struct icy *)p;
    size_t mib = 1 << 20, twice = 2 * i->headers.len + 1;
    expect(talloc_get_size(i) == 4168, "the struct's size");
    check_buffer(i, i->headers, twice > mib ? twice : mib, "the headers' buffer");
    check_buffer(i, i->packet, mib, "the packet's buffer");
    expect(!i->headers.start || i->headers.start != i->packet.start, "two buffers");
    expect(i->state <= 2, "the state");
    size_t room = PLANT == 2 ? 4064 : 4080;
    expect(i->state != 2 || (i->pending && i->pos + i->pending <= room), "the metadata's size");
}

static void check_tags(struct mp_tags *t)
{
    char **lists[] = {t->keys, t->values};
    size_t n = t->num_keys;
    expect(t->num_keys >= 0 && talloc_get_size(t) == sizeof(*t), "the tags' struct");
    for (int l = 0; l < 2; l++) {
        if (!lists[l]) {
            expect(!n, "an array for each list that is not empty");
            continue;
        }
        expect(leaf_under(lists[l], t) && talloc_get_size(lists[l]) >= n * sizeof(char *), "an array");
        for (size_t k = 0; k < n; k++) {
            char *s = lists[l][k];
            expect(leaf_under(s, t), "a string under the struct");
            expect(memchr(s, 0, talloc_get_size(s)), "a C string");
            for (size_t j = 0; j < k; j++)
                if (lists[l][j] == s)
                    expect(false, "a string of its own");
            if (l && t->keys[k] == s)
                expect(false, "a value that is no key");
        }
    }
}

/* `b` has no byte of the allocation at `p`. */
static bool apart(void *p, bstr b)
{
    unsigned char *q = p;
    return !q || !b.len || b.start + b.len <= q || q + talloc_get_size(q) <= b.start;
}

static int sets;

void __real_mp_tags_set_bstr(struct mp_tags *t, bstr key, bstr value);
void __wrap_mp_tags_set_bstr(struct mp_tags *t, bstr key, bstr value)
{
    sets++;
    check_tags(t);
    bstr args[] = {key, value};
    for (int a = 0; a < 2; a++) {
        bool ok = apart(t, args[a]) && apart(t->keys, args[a]) && apart(t->values, args[a]);
        for (int n = 0; n < t->num_keys; n++)
            ok = ok && apart(t->keys[n], args[a]) && apart(t->values[n], args[a]);
        expect(ok, "the key and the value apart from the tags");
    }
    __real_mp_tags_set_bstr(t, key, value);
}

static void quiet(void *ctx, const char *buf, size_t len)
{
    (void)ctx, (void)buf, (void)len;
}

static int below(int n)
{
    return rand() % n;
}

static bstr some_bytes(void *ta, int most)
{
    int n = below(most + 1);
    unsigned char *b = talloc_size(ta, n + 1);
    for (int i = 0; i < n; i++)
        b[i] = "abcXYZ :;'=\n\r\xc3\xa9\xff"[below(17)];
    return (bstr){b, n};
}

static bstr a_header(void *ta, int k, bool big)
{
    const char *names[] = {"Icy-Name", "icy-genre", "ICY-Br", "Icy-MetaInt", "Content-Type", "Icy-"};
    if (big)
        return bstr0(talloc_asprintf(ta, "Icy-Url: %0*d", 40000, k));
    int n = below(6);
    if (n == 3)
        return bstr0(talloc_asprintf(ta, "%s: %d", names[n], below(200) - 3));
    bstr v = some_bytes(ta, 40);
    return bstr0(talloc_asprintf(ta, "%s: %.*s", names[n], BSTR_P(v)));
}

/* A block of a stream whose metadata, where it falls right, has a title. */
static bstr a_block(void *ta)
{
    bstr b = some_bytes(ta, 3000);
    for (size_t at = 0; at + 40 < b.len; at += 1 + below(300)) {
        b.start[at] = below(5) ? below(4) : below(256);
        memcpy(b.start + at + 1, "StreamTitle='a \xe9 b';", 19);
    }
    return b;
}

static void icy_readers(struct stream *s)
{
    for (int r = 0; r < 200; r++) {
        void *ta = talloc_new(NULL);
        struct mp_icy *icy = mp_icy_new(ta);
        check_icy(icy);
        for (int k = 0; k < 200; k++) {
            void *tmp = talloc_new(NULL);
            switch (below(12)) {
            case 0:
            case 1:
            case 2:
                mp_icy_add_header(icy, a_header(tmp, k, r == 0));
#if PLANT == 3
                if (((struct icy *)icy)->headers.start)
                    talloc_steal(ta, ((struct icy *)icy)->headers.start);
#endif
                break;
            case 3:
                if (r && !below(8))
                    mp_icy_reset(icy);
                break;
            case 4: {
                struct mp_tags *t = r ? mp_icy_get_metadata(icy, s) : NULL;
                if (t)
                    check_tags(t);
                talloc_free(t);
                break;
            }
            default: {
                bstr b = a_block(tmp);
                mp_icy_process(icy, (char *)b.start, b.len, quiet, NULL);
            }
            }
            talloc_free(tmp);
            check_icy(icy);
        }
        if (r == 0) {
            struct icy *i = (struct icy *)icy;
            size_t had = i->headers.len;
            mp_icy_reset(icy);
            printf("icy_state: %zu bytes of headers and a reset leave a buffer of %zu bytes\n", had,
                   talloc_get_size(i->headers.start));
        }
        talloc_free(ta);
    }
}

static char *a_key(void *ta)
{
    return talloc_asprintf(ta, "%c%d", "kK"[below(2)], below(12));
}

static void tags(void)
{
    char *filter[] = {"k1", "k*", "K3", NULL};
    for (int r = 0; r < 100; r++) {
        void *ta = talloc_new(NULL);
        struct mp_tags *t = talloc_zero(ta, struct mp_tags), *u = talloc_zero(ta, struct mp_tags);
        for (int k = 0; k < 3000; k++) {
            void *tmp = talloc_new(NULL);
            switch (below(12)) {
            case 0:
                mp_tags_remove_str(t, a_key(tmp));
                break;
            case 1:
                mp_tags_remove_bstr(t, bstr0(a_key(tmp)));
                break;
            case 2:
                if (!below(10))
                    mp_tags_clear(t);
                break;
            case 3:
                mp_tags_replace(u, t);
                break;
            case 4:
                mp_tags_merge(t, u);
                break;
            case 5: {
                struct mp_tags *old = u;
                u = below(2) ? mp_tags_dup(ta, t) : mp_tags_filtered(ta, t, filter);
                talloc_free(old);
                break;
            }
            case 6:
                mp_tags_set_str(t, a_key(tmp), a_key(tmp));
                break;
            default:
                mp_tags_set_bstr(t, bstr0(a_key(tmp)), some_bytes(tmp, 60));
            }
#if PLANT == 1
            if (t->num_keys > 1)
                talloc_steal(t->values[0], t->values[1]);
#endif
            talloc_free(tmp);
            check_tags(t);
            check_tags(u);
#if PLANT == 1
            if (t->num_keys > 1)
                talloc_steal(t, t->values[1]);
#endif
        }
        talloc_free(ta);
    }
}

static void destroyed(void *p)
{
    (void)p;
}

int main(void)
{
    void *a = talloc_new(NULL), *b = talloc_size(a, 77);
    ta_set_destructor(b, destroyed);
    if (TO_HEADER(b)->size != 77 || TO_HEADER(b)->canary != 0xD3ADB3EF ||
        TO_HEADER(b)->parent != TO_HEADER(a) || TO_HEADER(b)->destructor != destroyed)
        return 2;
    talloc_free(a);

    srand(1);
    mpv_handle *h = mpv_create();
    if (!h || mpv_set_option_string(h, "terminal", "no") < 0)
        return 2;
    struct stream *s = stream_create("memory://x", STREAM_READ | STREAM_ORIGIN_DIRECT, NULL,
                                     mp_client_get_global(h));
    if (!s)
        return 2;
    icy_readers(s);
    int of_icy = checks;
    printf("icy_state: %d calls of mp_tags_set_bstr from network.c\n", sets);
    tags();
    free_stream(s);
    mpv_destroy(h);
    printf("icy_state: %d checks of the reader, %d of tags, %d differ\n", of_icy, checks - of_icy, differ);
    return differ != 0;
}
