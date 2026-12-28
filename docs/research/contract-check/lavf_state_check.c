/* What the theorems of stream_lavf.c, cookies.c, av_common.c and
   stream_aes_ctr.c take of their arguments, at mpv's own calls, against
   mpv's compiled C (libmpv.a of rmpv's formal/.mpv-build, the build the
   emitted C is checked against). These are hypotheses, not contracts: each
   must hold where mpv calls the function.

   - open_f: the stream is one that stream_create_instance has just made
     (`Newborn`, equiv/stream/StreamEquiv/Opening.lean): an allocation of its
     own of 224 bytes, with no `priv`, no ring, no function, the URL a copy
     in another allocation. NULL stands for a dictionary without entries.
   - write_buffer, control and read_icy: the `AVIOContext` in `priv` is in
     none of the allocations of the stream and holds no part of them
     (`Outside`). (That the stream is as `Tree` says is checked by
     docs/research/stream-check/stream_tree_check.c.)
   - mp_setup_av_network_options: the pointer to the dictionary is not in
     `target_fmt` nor in `global`; `target_fmt` is NULL or a C string.
   - mp_set_avdict: the list is NULL, or has a string for each key and then
     NULL; neither the array nor a string is where the dictionary's pointer
     lies.
   - load_cookies_from and cookies_lavf: `talloc_ctx` is a talloc
     allocation and is neither the file name's nor `global`; `global` starts
     with a pointer. load_cookies_from reads the file with a `max_size` of
     999 or more, the premise of `Contract.readFile`.
   - parse_url: `priv` is an allocation of its own under the stream.
   - apply_keystream: the state is one that av_aes_init made of a key.

   The check puts its own `open` in front of stream_lavf.c's, and wraps
   mp_setup_av_network_options, mp_set_avdict, cookies_lavf,
   stream_read_file2 and three functions of libavutil's AES at link time,
   which sees every call from another file. It opens
   streams of libavformat for a file, a missing file, `data:` and `rtsp:`,
   reads, writes and asks them, with the options at their defaults and all
   set, opens AES-CTR streams, and plays a file and an `rtsp:` URL, which
   go through demux_lavf.c.

   Build and run (the include and library flags of the mpv build):
     B=/home/user/rmpv/formal/.mpv-build
     W=mp_setup_av_network_options,--wrap=mp_set_avdict,--wrap=cookies_lavf
     W=$W,--wrap=stream_read_file2,--wrap=av_aes_alloc
     W=$W,--wrap=av_aes_init,--wrap=av_aes_crypt
     cc -std=gnu11 -O1 @$B/harness.rsp -o lavf_state_check \
       docs/research/contract-check/lavf_state_check.c \
       $B/libmpv.a @$B/harness-link.rsp -Wl,--wrap=$W
     ./lavf_state_check
   It exits with 0 when nothing differs. Built with -DPLANT=1, a planted
   bug, the spying open sets a position before it looks; with -DPLANT=2 the
   list of options loses its last value; with -DPLANT=3 the cookies are read
   with a `max_size` of 998. Each exits with 1.

   Run on 2026-12-28 with mpv's build of formal/.mpv: 291 checks at 10
   opens, 2 calls of mp_setup_av_network_options from demux_lavf.c, 14 of
   mp_set_avdict, 5 of cookies_lavf and 6 of av_aes_crypt, 0 differ; 10
   differ with PLANT=1, 7 with PLANT=2 and 5 with PLANT=3. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include <libavformat/avio.h>
#include <libavutil/aes.h>
#include <libavutil/dict.h>

#include "common/global.h"
#include "common/tags.h"
#include "misc/bstr.h"
#include "mpv/client.h"
#include "player/client.h"
#include "stream/stream.h"
#include "ta/ta_talloc.h"

#ifndef PLANT
#define PLANT 0
#endif

extern const stream_info_t stream_info_ffmpeg_unsafe;
extern const stream_info_t stream_info_aes_ctr;

static int checks, differ;

static void expect(bool ok, const char *what)
{
    __atomic_add_fetch(&checks, 1, __ATOMIC_RELAXED);
    if (!ok && __atomic_fetch_add(&differ, 1, __ATOMIC_RELAXED) < 8)
        printf("  differs: %s\n", what);
}

/* `n` bytes at `p` have none in common with the `k` at `q`. */
static bool apart(const void *p, size_t n, const void *q, size_t k)
{
    uintptr_t a = (uintptr_t)p, b = (uintptr_t)q;
    return !p || !q || a + n <= b || b + k <= a;
}

/* The word that ta.c keeps in the header of each allocation in this build,
   7 words before the start (main checks it). */
static bool talloced(const void *p)
{
    unsigned canary;
    memcpy(&canary, (const char *)p - 80 + 48, sizeof(canary));
    return canary == 0xD3ADB3EF;
}

static int setups, lists, cookies, reads, crypts;
static _Thread_local bool in_cookies;

void __real_mp_setup_av_network_options(AVDictionary **, const char *, struct mpv_global *, struct mp_log *);
void __wrap_mp_setup_av_network_options(AVDictionary **dict, const char *fmt, struct mpv_global *g,
                                        struct mp_log *log)
{
    setups++;
    expect(dict && apart(dict, 8, fmt, fmt ? strlen(fmt) + 1 : 0), "setup: the format apart from the pointer");
    expect(g && apart(dict, 8, g, sizeof(*g)) && *(void **)g, "setup: the global");
    __real_mp_setup_av_network_options(dict, fmt, g, log);
}

void __real_mp_set_avdict(AVDictionary **, char **);
void __wrap_mp_set_avdict(AVDictionary **dict, char **kv)
{
    lists++;
    int n = 0;
    for (; kv && kv[n]; n++)
        expect(apart(dict, 8, kv[n], strlen(kv[n]) + 1), "a string apart from the pointer");
    if (PLANT == 2 && n)
        n--;
    expect(n % 2 == 0, "a value for each key");
    expect(apart(dict, 8, kv, (n + 1) * sizeof(*kv)), "the array apart from the pointer");
    __real_mp_set_avdict(dict, kv);
}

char *__real_cookies_lavf(void *, struct mpv_global *, struct mp_log *, const char *);
char *__wrap_cookies_lavf(void *ctx, struct mpv_global *g, struct mp_log *log, const char *file)
{
    cookies++;
    expect(ctx && talloced(ctx) && ctx != (void *)g, "cookies: the talloc context");
    expect(!file || apart(ctx, talloc_get_size(ctx) + 1, file, strlen(file) + 1), "cookies: the file name");
    expect(g && *(void **)g, "cookies: the global");
    in_cookies = true;
    char *r = __real_cookies_lavf(ctx, g, log, file);
    in_cookies = false;
    return r;
}

struct bstr __real_stream_read_file2(const char *, void *, int, struct mpv_global *, int);
struct bstr __wrap_stream_read_file2(const char *name, void *ctx, int flags, struct mpv_global *g, int max)
{
    if (in_cookies) {
        reads++;
        if (PLANT == 3)
            max = 998;
        expect(max >= 999, "cookies: max_size");
        expect(ctx && talloced(ctx) && ctx != (void *)g && ctx != (void *)name, "cookies: what is read");
    }
    return __real_stream_read_file2(name, ctx, flags, g, max);
}

/* The AES states, and whether each has a key. */
static struct { void *a; bool keyed; } states[64];
static int num_states;

struct AVAES *__real_av_aes_alloc(void);
struct AVAES *__wrap_av_aes_alloc(void)
{
    struct AVAES *a = __real_av_aes_alloc();
    if (num_states < 64) {
        states[num_states].a = a;
        states[num_states++].keyed = false;
    }
    return a;
}

/* The newest state at `a`: a freed one's place may be used again. */
static int state_of(void *a)
{
    int i = num_states - 1;
    while (i >= 0 && states[i].a != a)
        i--;
    return i;
}

int __real_av_aes_init(struct AVAES *, const uint8_t *, int, int);
int __wrap_av_aes_init(struct AVAES *a, const uint8_t *key, int bits, int decrypt)
{
    int i = state_of(a), r = __real_av_aes_init(a, key, bits, decrypt);
    expect(i >= 0 && !states[i].keyed && !decrypt, "aes: init of a new state");
    if (i >= 0)
        states[i].keyed = r >= 0;
    return r;
}

void __real_av_aes_crypt(struct AVAES *, uint8_t *, const uint8_t *, int, uint8_t *, int);
void __wrap_av_aes_crypt(struct AVAES *a, uint8_t *dst, const uint8_t *src, int n, uint8_t *iv, int decrypt)
{
    crypts++;
    int i = state_of(a);
    expect(i >= 0 && states[i].keyed, "aes: a state with a key");
    expect(dst == src && !iv && !decrypt && n > 0, "aes: in place, forward, with no iv");
    __real_av_aes_crypt(a, dst, src, n, iv, decrypt);
}

static int opens;

static int spy_open(struct stream *s)
{
    opens++;
#if PLANT == 1
    s->pos = 1;
#endif
    expect(talloced(s) && talloc_get_size(s) == 224, "open: the stream is an allocation");
    expect(!s->priv && !s->buffer && !s->buffer_mask, "open: no priv and no ring");
    expect(!s->fill_buffer && !s->write_buffer && !s->seek && !s->get_size && !s->control && !s->close,
           "open: no function");
    expect(!s->pos && !s->eof && !s->buf_start && !s->buf_cur && !s->buf_end, "open: no position");
    expect(!s->effective_url && !s->mime_type && !s->server_filename && !s->demuxer && !s->lavf_type,
           "open: no text but the URL and the path");
    expect(s->url && talloced(s->url) && strlen(s->url) + 8 < 1 << 20, "open: the URL");
    expect(s->log && s->global && s->info->stream_origin, "open: log, global and info");
    expect(av_dict_count(NULL) == 0, "open: NULL is the empty dictionary");
    return stream_info_ffmpeg_unsafe.open(s);
}

/* `priv` in none of the stream's allocations. */
static void check_context(struct stream *s)
{
    AVIOContext *pb = s->priv;
    expect(pb, "context: there");
    struct { const void *p; size_t n; } own[] = {
        {s, sizeof(*s)}, {s->buffer, (size_t)s->buffer_mask + 1},
        {s->url, strlen(s->url) + 1}, {s->path, s->path ? strlen(s->path) + 1 : 0},
        {s->global, sizeof(*s->global)}, {s->info, sizeof(*s->info)},
    };
    for (size_t i = 0; i < sizeof(own) / sizeof(own[0]); i++)
        expect(apart(pb, sizeof(*pb), own[i].p, own[i].n), "context: in no allocation of the stream");
}

static void use(struct mpv_global *g, const char *url, int flags, bool ok)
{
    static stream_info_t spy;
    spy = stream_info_ffmpeg_unsafe;
    spy.open = spy_open;
    struct stream *s = NULL;
    struct stream_open_args args = {.global = g, .url = url, .flags = flags | STREAM_ORIGIN_DIRECT, .sinfo = &spy};
    int r = stream_create_with_args(&args, &s);
    expect(ok == (r == STREAM_OK && s), url);
    if (s && s->priv) {
        check_context(s);
        char buf[5000];
        if (flags & STREAM_WRITE) {
            memset(buf, 'x', sizeof(buf));
            expect(stream_write_buffer(s, buf, sizeof(buf)) == sizeof(buf), "write");
        } else {
            stream_read(s, buf, sizeof(buf));
            expect(stream_control(s, STREAM_CTRL_HAS_AVSEEK, NULL) != STREAM_OK, "has_avseek");
            struct mp_tags *tags = NULL;
            stream_control(s, STREAM_CTRL_GET_METADATA, &tags);
            talloc_free(tags);
        }
        check_context(s);
    }
    free_stream(s);
}

static void aes(struct mpv_global *g, const char *file)
{
    static const char *const keys[] = {
        "00112233445566778899aabbccddeeff",
        "00112233445566778899aabbccddeeff0011223344556677",
        "00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff",
    };
    for (int i = 0; i < 3; i++) {
        char url[512], buf[9000];
        snprintf(url, sizeof(url), "aes-ctr://%s:%032d@%s", keys[i], i, file);
        struct stream *s = stream_create(url, STREAM_READ | STREAM_ORIGIN_DIRECT, NULL, g);
        expect(s && s->info == &stream_info_aes_ctr, "aes-ctr:// opens");
        if (!s)
            continue;
        expect(talloced(s->priv) && talloc_get_size(s->priv) == 32 &&
                   apart(s->priv, 32, s, sizeof(*s)) && apart(s->priv, 32, s->path, strlen(s->path) + 1),
               "aes: priv is an allocation of its own");
        while (stream_read(s, buf, sizeof(buf)) == sizeof(buf))
            ;
        free_stream(s);
    }
}

static void put32(uint8_t *p, uint32_t v)
{
    memcpy(p, &v, 4);
}

/* A WAV file of 0.1 s with a title. */
static void wav(const char *path)
{
    uint8_t b[44 + 26 + 1600] = "RIFF....WAVEfmt ";
    put32(b + 4, sizeof(b) - 8);
    put32(b + 16, 16);
    put32(b + 20, 1 | 1 << 16);
    put32(b + 24, 8000);
    put32(b + 28, 16000);
    put32(b + 32, 2 | 16 << 16);
    memcpy(b + 36, "LIST", 4);
    put32(b + 40, 18);
    memcpy(b + 44, "INFOINAM", 8);
    put32(b + 52, 6);
    memcpy(b + 56, "title", 6);
    memcpy(b + 62, "data", 4);
    put32(b + 66, 1600);
    FILE *f = fopen(path, "wb");
    if (!f || fwrite(b, sizeof(b), 1, f) != 1 || fclose(f))
        exit(2);
}

static void play(mpv_handle *h, const char *url)
{
    const char *cmd[] = {"loadfile", url, NULL};
    if (mpv_command(h, cmd) < 0)
        exit(2);
    for (;;) {
        mpv_event *e = mpv_wait_event(h, 20);
        if (e->event_id == MPV_EVENT_END_FILE || e->event_id == MPV_EVENT_NONE)
            break;
    }
}

int main(void)
{
    void *a = talloc_size(NULL, 9);
    if (!talloced(a))
        return 2;
    talloc_free(a);
    char dir[] = "/tmp/lavf_state_XXXXXX", file[64], jar[64], url[128];
    if (!mkdtemp(dir))
        return 2;
    snprintf(file, sizeof(file), "%s/a.wav", dir);
    snprintf(jar, sizeof(jar), "%s/cookies", dir);
    wav(file);
    FILE *f = fopen(jar, "w");
    fputs("a.b\tTRUE\t/\tFALSE\t0\tname\tvalue\n", f);
    fclose(f);
    for (int k = 0; k < 2; k++) {
        mpv_handle *h = mpv_create();
        const char *set[][2] = {
            {"terminal", "no"}, {"vo", "null"}, {"ao", "null"}, {"demuxer", "lavf"},
            {"cookies", "yes"}, {"cookies-file", jar}, {"http-header-fields", "A: 1,B: 2"},
            {"referrer", "r"}, {"http-proxy", "p"}, {"stream-lavf-o", "k=v,l=w"},
            {"demuxer-lavf-o", "probesize=5000"}, {"tls-ca-file", "~/ca"},
        };
        for (size_t i = 0; i < (k ? sizeof(set) / sizeof(set[0]) : 4); i++)
            if (mpv_set_option_string(h, set[i][0], set[i][1]) < 0)
                return 2;
        struct mpv_global *g = mp_client_get_global(h);
        snprintf(url, sizeof(url), "lavf://file:%s", file);
        use(g, url, STREAM_READ, true);
        snprintf(url, sizeof(url), "lavf://file:%s/none", dir);
        use(g, url, STREAM_READ, false);
        snprintf(url, sizeof(url), "lavf://file:%s/out", dir);
        use(g, url, STREAM_WRITE, true);
        use(g, "lavf://data:text/plain,abc", STREAM_READ, true);
        use(g, "lavf://rtsp://127.0.0.1:1/x", STREAM_READ, true);
        aes(g, file);
        if (mpv_initialize(h) < 0)
            return 2;
        play(h, file);
        play(h, "rtsp://127.0.0.1:1/x");
        mpv_terminate_destroy(h);
    }
    snprintf(url, sizeof(url), "rm -r %s", dir);
    if (system(url))
        return 2;
    printf("lavf_state: %d opens, %d setups from elsewhere, %d lists, %d cookies, %d reads, %d crypts\n",
           opens, setups, lists, cookies, reads, crypts);
    printf("lavf_state: %d checks, %d differ\n", checks, differ);
    bool all = opens && setups && lists && cookies && reads && crypts;
    expect(all, "each call was seen");
    return differ != 0;
}
