/* What the theorems over block ownership say of a `struct stream` and of a
   backend's functions (equiv/stream/StreamEquiv/Tree*.lean), against mpv's
   compiled C (libmpv.a of rmpv's formal/.mpv-build, the build the emitted C
   is checked against).

   The claims, in plain words:

   T1  `Tree`: the struct, its ring, its backend's `priv`, and the same of
       every stream that the `priv` keeps, are each a talloc allocation of
       its own, no two of them one, and as long as the relation says (224
       bytes for the struct, `buffer_mask + 1` for the ring);
   T2  `Tree`, `KeptIn`: the strings of a stream, the array of stream_concat.c
       and the bytes of stream_bstr.c are in none of those;
   T3  `WriteFits`, `CtxAt`: only a stream of stream_file.c or stream_lavf.c
       has a `write_buffer`, and the AVIOContext of the latter is in none of
       those allocations. avio_context_check.c (../contract-check) has what
       a call writes of the context: this test sees only what the program
       allocates, and libavformat's own memory is not;
   F1  `Fills`: a backend's `fill_buffer` is asked for more than 0 bytes, at
       a buffer in none of those allocations but the stream's own ring;
   F2  it returns at most what it was asked for, and an error is -1 or a
       number libavformat gives; it writes of the buffer the bytes it says
       it read and no more;
   F3  `AfterBare`, `Moved`: it writes nothing of its own struct and its own
       ring, but its `priv` and what the streams it wraps own; every other
       allocation is as before and still live, and a new one is a ring;
   S1  `Seeks`: a backend's `seek` writes only what `Tree` lists;
   S2  `Sizes`: its `get_size` writes only the `priv` and what that wraps,
       not its own struct (`SameBlock`);
   W1  `Writes`: its `write_buffer` returns at most what it was asked to
       write, and writes only what `Tree` lists;
   A1  `After`, `Handed`: each function of stream.c the test calls leaves
       every allocation it does not own as it was, writes of the caller's
       buffer what it says it read, and makes no allocation but rings;
       stream_read_complete makes one more, a child of the caller's
       allocation, as long as the bytes and a NUL.

   That the port's functions do the same to the port's stream is not checked
   here: rmpv's stream difftests run both sides.

   The test opens streams of a file, of a client's callbacks, of memory and
   of libavformat, a slice and an AES-CTR stream over them, and a
   concatenation of all, two levels deep. It puts a function of its own
   before each backend's function, so every call mpv's code makes through a
   stream's pointers is checked, and it takes a copy of every allocation
   before each call. mp_msg is left out by the link (the theorems take it
   for a call that changes nothing they see).

   Build and run, from an empty directory (the test writes a file there):
     B=/home/user/rmpv/formal/.mpv-build
     W=-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free,--wrap=mp_msg
     cc @$B/harness.rsp $W -o stream_tree_check stream_tree_check.c \
        $B/libmpv.a @$B/harness-link.rsp
     ./stream_tree_check
   It prints, with mpv's build of formal/.mpv on x86-64:
     T1: 112996 checks, 0 differ
     T2: 36806 checks, 0 differ
     T3: 19204 checks, 0 differ
     F1: 5508 checks, 0 differ
     F2: 8262 checks, 0 differ
     F3: 2754 checks, 0 differ
     S1: 456 checks, 0 differ
     S2: 829 checks, 0 differ
     W1: 60 checks, 0 differ
     A1: 6892 checks, 0 differ
   and exits 0. Built with -DPLANT=1 the hook of `fill_buffer` writes one
   byte past those a slice's read returned (F2), with -DPLANT=2 the hook of
   `get_size` counts a seek in the stream's own struct (S2), with -DPLANT=3
   the hook of `seek` writes a byte of the stream's URL (S1), with -DPLANT=4
   a stream of bytes gets a `write_buffer` (T3): each run finds it and exits
   1. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "common/global.h"
#include "mpv/client.h"
#include "mpv/stream_cb.h"
#include "player/client.h"
#include "stream/stream.h"
#include "ta/ta_talloc.h"

#ifndef PLANT
#define PLANT 0
#endif

extern const stream_info_t stream_info_cb, stream_info_slice, stream_info_aes_ctr;
struct stream *stream_concat_open(struct mpv_global *global, struct mp_cancel *c,
                                  struct stream **streams, int num_streams);
struct stream *stream_memory_open(struct mpv_global *global, void *data, int len);

/* The records of the backends' .c files that keep streams or bytes; copied
   from there. */
struct priv_slice { int64_t slice_start, slice_max_end; struct stream *inner; };
struct priv_aes { struct stream *inner; struct AVAES *aes; uint8_t iv[16]; };
struct priv_concat { struct stream **streams; int num_streams; int64_t size; int cur; };
struct priv_bstr { bstr data; };

/* --- the allocations of mpv's code --- */

/* talloc keeps a header before each allocation; it is no part of the C
   model's block, and changes when a sibling is freed. */
#define HEADER 80

struct block { char *p; size_t n; };
static struct block blocks[1 << 16];
static int num_blocks;
static bool counting = true;

void *__real_malloc(size_t n);
void *__real_calloc(size_t k, size_t n);
void *__real_realloc(void *p, size_t n);
void __real_free(void *p);

static void add(void *p, size_t n) {
    if (!p || !counting)
        return;
    if (num_blocks == 1 << 16)
        abort();
    blocks[num_blocks++] = (struct block){p, n};
}
static void del(void *p) {
    for (int i = num_blocks - 1; p && i >= 0; i--) {
        if (blocks[i].p == p) {
            blocks[i] = blocks[--num_blocks];
            return;
        }
    }
}
void *__wrap_malloc(size_t n) { void *p = __real_malloc(n); add(p, n); return p; }
void *__wrap_calloc(size_t k, size_t n) {
    void *p = __real_calloc(k, n);
    add(p, k * n);
    return p;
}
void *__wrap_realloc(void *p, size_t n) {
    del(p);
    void *q = __real_realloc(p, n);
    add(q, n);
    return q;
}
void __wrap_free(void *p) { del(p); __real_free(p); }
void __wrap_mp_msg(struct mp_log *log, int lev, const char *format, ...) {
    (void)log; (void)lev; (void)format;
}

/* --- reports --- */

enum { T1, T2, T3, F1, F2, F3, S1, S2, W1, A1, CLAIMS };
static const char *const claim[] = {"T1", "T2", "T3", "F1", "F2", "F3", "S1", "S2", "W1", "A1"};
static long checks[CLAIMS], differ[CLAIMS];

static void expect(bool ok, int c, const char *what) {
    checks[c]++;
    if (!ok && differ[c]++ < 3)
        printf("%s differs: %s\n", claim[c], what);
}

/* --- the streams and what they own --- */

struct rec {
    struct stream *s;
    int (*fill)(struct stream *, void *, int);
    int (*write)(struct stream *, void *, int);
    int (*seek)(struct stream *, int64_t);
    int64_t (*size)(struct stream *);
};
static struct rec recs[256];
static int num_recs;
static struct rec *rec_of(struct stream *s) {
    for (int i = 0; i < num_recs; i++)
        if (recs[i].s == s)
            return &recs[i];
    abort();
}

/* The list `N` of `Tree`: the struct, the ring, the `priv`, and all that
   the streams it wraps own. */
struct owned { void *p[1024]; int n; };

static bool is(struct stream *s, const char *name) { return !strcmp(s->info->name, name); }

static void own(struct owned *o, struct stream *s) {
    if (o->n + 3 > 1024)
        abort();
    o->p[o->n++] = s;
    o->p[o->n++] = s->buffer;
    if (is(s, "lavf") || is(s, "ffmpeg")) /* the AVIOContext is libavformat's */
        return;
    o->p[o->n++] = s->priv;
    if (is(s, "slice")) {
        own(o, ((struct priv_slice *)s->priv)->inner);
    } else if (is(s, "aes-ctr")) {
        own(o, ((struct priv_aes *)s->priv)->inner);
    } else if (is(s, "concat")) {
        struct priv_concat *p = s->priv;
        for (int i = 0; i < p->num_streams; i++)
            own(o, p->streams[i]);
    }
}

/* The allocation that holds the byte at `q`, or -1. */
static int holder(const void *q) {
    for (int i = 0; i < num_blocks; i++)
        if ((const char *)q >= blocks[i].p && (const char *)q < blocks[i].p + blocks[i].n)
            return i;
    return -1;
}
static bool in_owned(const struct owned *o, const void *q) {
    int h = q ? holder(q) : -1;
    for (int i = 0; h >= 0 && i < o->n; i++)
        if (blocks[h].p + HEADER == (char *)o->p[i])
            return true;
    return false;
}

static void check_tree_at(const struct owned *o, struct stream *s) {
    expect(ta_get_size(s) == 224 && sizeof *s == 224, T1, "the struct is an allocation of 224 bytes");
    expect(ta_get_size(s->buffer) == (size_t)s->buffer_mask + 1, T1, "the ring's length");
    expect(s->requested_buffer_size >= 0 && s->requested_buffer_size <= 1 << 24, T1,
           "the size asked for the ring");
    const char *strs[] = {s->url, s->path, s->effective_url, s->mime_type, s->server_filename,
                          s->demuxer, s->lavf_type};
    for (int i = 0; i < 7; i++)
        if (strs[i])
            expect(!in_owned(o, strs[i]), T2, "a string in none of the stream's allocations");
    bool lavf = is(s, "lavf") || is(s, "ffmpeg");
    expect(!s->write_buffer || lavf || is(s, "file") || is(s, "fd"), T3,
           "a write_buffer of the backend's own");
    if (lavf)
        expect(!in_owned(o, s->priv), T3, "the context in none of the stream's allocations");
    if (is(s, "slice")) {
        expect(ta_get_size(s->priv) == 24, T1, "the slice's priv");
        check_tree_at(o, ((struct priv_slice *)s->priv)->inner);
    } else if (is(s, "aes-ctr")) {
        expect(ta_get_size(s->priv) == 32, T1, "the AES stream's priv");
        check_tree_at(o, ((struct priv_aes *)s->priv)->inner);
    } else if (is(s, "concat")) {
        struct priv_concat *p = s->priv;
        expect(ta_get_size(p) == 32, T1, "the concatenation's priv");
        expect(p->cur >= 0 && p->cur < p->num_streams && p->num_streams < 1 << 20, T1, "cur");
        expect(!in_owned(o, p->streams), T2, "the array of streams");
        for (int i = 0; i < p->num_streams; i++)
            check_tree_at(o, p->streams[i]);
    } else if (is(s, "memory")) {
        struct priv_bstr *p = s->priv;
        expect(ta_get_size(p) == 16, T1, "the bytes' priv");
        expect(!in_owned(o, p->data.start), T2, "the bytes");
    }
}
static void check_tree(struct stream *s) {
    struct owned o = {0};
    own(&o, s);
    for (int i = 0; i < o.n; i++) {
        int h = holder(o.p[i]);
        expect(h >= 0 && blocks[h].p + HEADER == (char *)o.p[i], T1, "an allocation of its own");
        for (int j = 0; j < i; j++)
            if (o.p[i] == o.p[j])
                expect(false, T1, "two of them are one");
    }
    check_tree_at(&o, s);
}

/* --- the frame --- */

struct snap { int n; struct block b[1 << 11]; char *copy[1 << 11]; };

static struct snap *take(void) {
    counting = false;
    struct snap *a = __real_malloc(sizeof *a);
    a->n = num_blocks;
    if (a->n > 1 << 11)
        abort();
    for (int i = 0; i < a->n; i++) {
        a->b[i] = blocks[i];
        a->copy[i] = __real_malloc(blocks[i].n + 1);
        memcpy(a->copy[i], blocks[i].p, blocks[i].n);
    }
    counting = true;
    return a;
}

/* Whether every allocation of `a` but those of `may` is still live and as it
   was, but for the `n` bytes at `buf`, and every new one is in `now` or is
   `extra`. */
static bool same(struct snap *a, const struct owned *may, const struct owned *now,
                 const char *buf, long n, const void *extra) {
    bool ok = true;
    for (int i = 0; i < a->n; i++) {
        char *p = a->b[i].p;
        bool free_to = false, live = false;
        for (int j = 0; j < may->n; j++)
            free_to |= p + HEADER == (char *)may->p[j];
        for (int j = 0; j < num_blocks; j++)
            live |= blocks[j].p == p && blocks[j].n == a->b[i].n;
        if (!free_to) {
            ok &= live;
            for (size_t k = HEADER; live && ok && k < a->b[i].n; k++)
                if (p[k] != a->copy[i][k] && !(p + k >= buf && p + k < buf + n))
                    ok = false;
        }
        __real_free(a->copy[i]);
    }
    for (int j = 0; j < num_blocks; j++) {
        bool known = blocks[j].p + HEADER == (char *)extra;
        for (int i = 0; i < a->n; i++)
            known |= a->b[i].p == blocks[j].p;
        for (int i = 0; i < now->n; i++)
            known |= blocks[j].p + HEADER == (char *)now->p[i];
        ok &= known;
    }
    __real_free(a);
    return ok;
}

/* `o` without `p`. */
static struct owned less(struct owned o, const void *p) {
    for (int i = 0; i < o.n; i++)
        if (o.p[i] == p)
            o.p[i--] = o.p[--o.n];
    return o;
}

/* --- what stands before each backend's function --- */

static int hook_fill(struct stream *s, void *buf, int len) {
    struct owned before = {0}, after = {0};
    own(&before, s);
    before = less(before, s->buffer);
    check_tree(s);
    expect(len > 0, F1, "more than 0 bytes asked for");
    expect(!in_owned(&before, buf) && !in_owned(&before, (char *)buf + len - 1), F1,
           "the buffer is in none of the stream's allocations");
    char *was = __real_malloc(len);
    memcpy(was, buf, len);
    struct snap *a = take();
    int r = rec_of(s)->fill(s, buf, len);
#if PLANT == 1
    if (is(s, "slice") && r > 0 && r < len)
        ((char *)buf)[r] ^= 1;
#endif
    expect(r <= len, F2, "at most what was asked for");
    expect(r >= -1 || is(s, "lavf") || is(s, "ffmpeg") || is(s, "aes-ctr") || is(s, "concat") ||
               is(s, "slice"), F2, "an error is -1");
    long n = r > 0 ? r : 0;
    expect(!memcmp(was + n, (char *)buf + n, len - n), F2, "no byte past those it read");
    __real_free(was);
    own(&after, s);
    after = less(after, s->buffer);
    before = less(before, s);
    expect(same(a, &before, &after, buf, n, NULL), F3, "nothing else changed");
    return r;
}

static int hook_write(struct stream *s, void *buf, int len) {
    struct owned before = {0}, after = {0};
    own(&before, s);
    expect(len > 0 && !in_owned(&before, buf), W1, "bytes in none of the stream's allocations");
    struct snap *a = take();
    int r = rec_of(s)->write(s, buf, len);
    expect(r <= len, W1, "at most what was asked");
    own(&after, s);
    expect(same(a, &before, &after, NULL, 0, NULL), W1, "nothing else changed");
    return r;
}

static int hook_seek(struct stream *s, int64_t pos) {
    struct owned before = {0}, after = {0};
    own(&before, s);
    check_tree(s);
    struct snap *a = take();
    int r = rec_of(s)->seek(s, pos);
#if PLANT == 3
    s->url[0] ^= 1;
#endif
    own(&after, s);
    expect(same(a, &before, &after, NULL, 0, NULL), S1, "nothing else changed");
    return r;
}

static int64_t hook_size(struct stream *s) {
    struct owned before = {0}, after = {0};
    own(&before, s);
    struct snap *a = take();
    int64_t r = rec_of(s)->size(s);
#if PLANT == 2
    s->total_stream_seeks++;
#endif
    own(&after, s);
    before = less(before, s);
    expect(same(a, &before, &after, NULL, 0, NULL), S2, "nothing else changed");
    return r;
}

/* Puts them before the functions of `s` and of all it wraps, and has each
   ask for a ring of `ask` bytes. */
static void hook(struct stream *s, int ask) {
    recs[num_recs++] = (struct rec){s, s->fill_buffer, s->write_buffer, s->seek, s->get_size};
    if (s->fill_buffer) s->fill_buffer = hook_fill;
    if (s->write_buffer) s->write_buffer = hook_write;
#if PLANT == 4
    if (is(s, "memory")) s->write_buffer = hook_write;
#endif
    if (s->seek) s->seek = hook_seek;
    if (s->get_size) s->get_size = hook_size;
    s->requested_buffer_size = ask;
    stream_drop_buffers(s);
    if (is(s, "slice")) {
        hook(((struct priv_slice *)s->priv)->inner, ask);
    } else if (is(s, "aes-ctr")) {
        hook(((struct priv_aes *)s->priv)->inner, ask);
    } else if (is(s, "concat")) {
        struct priv_concat *p = s->priv;
        for (int i = 0; i < p->num_streams; i++)
            hook(p->streams[i], ask);
    }
}

/* --- the streams of the test --- */

enum { SIZE = 5000 };
static unsigned char data[SIZE];

struct client { int64_t pos; int reads; };
static int64_t c_read(void *cookie, char *buf, uint64_t n) {
    struct client *c = cookie;
    if (++c->reads % 13 == 0)
        return -1;
    uint64_t left = SIZE - c->pos;
    n = MPMIN(MPMIN(n, left), 700);
    memcpy(buf, data + c->pos, n);
    c->pos += n;
    return n;
}
static int64_t c_seek(void *cookie, int64_t off) {
    if (off > SIZE)
        return -1;
    return ((struct client *)cookie)->pos = off;
}
static int64_t c_size(void *cookie) { (void)cookie; return SIZE; }
static void c_close(void *cookie) { (void)cookie; }
static struct client clients[64];
static int num_clients;
static int c_open(void *user, char *uri, mpv_stream_cb_info *info) {
    (void)user; (void)uri;
    info->cookie = &clients[num_clients++];
    info->read_fn = c_read;
    info->seek_fn = c_seek;
    info->size_fn = c_size;
    info->close_fn = c_close;
    return 0;
}

static struct mpv_global *global;

static struct stream *open_url(const char *url, int flags) {
    struct stream *s = NULL;
    struct stream_open_args args = {
        .global = global, .url = url, .flags = flags | STREAM_ORIGIN_DIRECT};
    if (stream_create_with_args(&args, &s) != STREAM_OK || !s) {
        printf("cannot open %s\n", url);
        exit(2);
    }
    return s;
}

static struct stream *open_nth(int k) {
    char url[256], hex[65];
    switch (k) {
    case 0: return open_url("check.bin", STREAM_READ);
    case 1: return open_url("ckcb://x", STREAM_READ);
    case 2: return stream_memory_open(global, data, SIZE);
    case 3: return open_url("lavf://file:check.bin", STREAM_READ);
    case 4: return open_url("slice://100-3000@check.bin", STREAM_READ);
    case 5: return open_url("slice://7@ckcb://x", STREAM_READ);
    case 6: case 7:
        for (int i = 0; i < 64; i++)
            hex[i] = "0123456789abcdef"[(i * 7 + 3) % 16];
        hex[64] = 0;
        snprintf(url, sizeof url, "aes-ctr://%.32s:%.32s@%s", hex, hex + 32,
                 k == 6 ? "check.bin" : "slice://5-4000@ckcb://x");
        return open_url(url, STREAM_READ);
    default: {
        struct stream *sub[] = {open_nth(0), open_nth(4), open_nth(1), open_nth(7), open_nth(3)};
        return stream_concat_open(global, NULL, sub, 5);
    }
    }
}

static uint64_t seed = 1;
static unsigned below(unsigned n) {
    seed = seed * 6364136223846793005u + 1442695040888963407u;
    return (seed >> 33) % n;
}

/* One call of a function of stream.c on `s`, checked. */
static void step(struct stream *s, void *ctx) {
    static char buf[1 << 14];
    enum { PAD = 64 };
    int len = below(below(2) ? 9000 : 40);
    struct owned before = {0}, after = {0};
    own(&before, s);
    check_tree(s);
    memset(buf, 0x55, sizeof buf);
    int op = below(11);
    s->allow_partial_read = below(2);
    struct snap *a = take();
    long n = 0;
    bstr all = {0};
    switch (op) {
    case 0: n = stream_read_partial(s, buf + PAD, len); break;
    case 1: n = stream_read(s, buf + PAD, len); break;
    case 2: n = stream_read_peek(s, buf + PAD, len); break;
    case 3: stream_peek(s, len); break;
    case 4: stream_read_char(s); break;
    case 5: stream_seek(s, below(12000)); break;
    case 6: stream_seek_skip(s, below(12000)); break;
    case 7: stream_skip_bom(s); break;
    case 8: stream_drop_buffers(s); break;
    case 9: stream_get_size(s); break;
    default:
        all = stream_read_complete(s, ctx, 3000 + below(20000));
        break;
    }
    expect(n <= len, A1, "at most what was asked for");
    bool around = true;
    for (int i = 0; i < 1 << 14; i++)
        around &= (i >= PAD && i < PAD + n) || buf[i] == 0x55;
    expect(around, A1, "no byte of the buffer's past those it read");
    own(&after, s);
    expect(same(a, &before, &after, NULL, 0, all.start), A1, "nothing else changed");
    if (all.start) {
        expect(ta_get_size(all.start) == all.len + 1 && !all.start[all.len], A1,
               "as long as the bytes and a NUL");
        /* mpv's ta_get_parent returns the parent's header. */
        expect((char *)ta_get_parent(all.start) == (char *)ctx - HEADER, A1,
               "a child of the caller's");
        talloc_free(all.start);
    }
    check_tree(s);
}

int main(void) {
    for (int i = 0; i < SIZE; i++)
        data[i] = i < 3 ? "\xEF\xBB\xBF"[i] : i * 31 + i / 256;
    FILE *f = fopen("check.bin", "wb");
    if (!f || fwrite(data, 1, SIZE, f) != SIZE || fclose(f))
        return 2;
    mpv_handle *h = mpv_create();
    if (!h || mpv_set_option_string(h, "terminal", "no") < 0 ||
        mpv_stream_cb_add_ro(h, "ckcb", NULL, c_open) < 0)
        return 2;
    /* The core's thread allocates while it starts. What it does is no part
       of a call the test makes, so wait until it is still. */
    for (int still = 0, n = -1; still < 20; usleep(10000)) {
        still = n == num_blocks ? still + 1 : 0;
        n = num_blocks;
    }
    global = mp_client_get_global(h);
    void *ctx = talloc_size(NULL, 1);

    static const int asks[] = {1, 2048, 5000, 40000};
    for (int round = 0; round < 4; round++) {
        for (int k = 0; k <= 8; k++) {
            struct stream *s = open_nth(k);
            if (!s)
                return 2;
            num_recs = 0;
            hook(s, asks[round]);
            for (int i = 0; i < 60; i++)
                step(s, ctx);
            free_stream(s);
        }
    }

    struct stream *out = open_url("check.out", STREAM_WRITE);
    num_recs = 0;
    hook(out, 2048);
    for (int i = 0; i < 20; i++) {
        struct owned o = {0};
        own(&o, out);
        struct snap *a = take();
        int len = below(3000), r = stream_write_buffer(out, data, len);
        expect(r <= len && same(a, &o, &o, NULL, 0, NULL), A1, "a write");
    }
    free_stream(out);

    long bad = 0;
    for (int i = 0; i < CLAIMS; i++) {
        printf("%s: %ld checks, %ld differ\n", claim[i], checks[i], differ[i]);
        bad += differ[i] + !checks[i];
    }
    mpv_terminate_destroy(h);
    return bad != 0;
}
