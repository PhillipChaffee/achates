/* What the theorems of stream.c's reads and seeks ask of their callers,
   against the calls mpv makes while it plays (libmpv.a of rmpv's
   formal/.mpv-build, the build the emitted C is checked against).

   The link puts a function of this file before each function of stream.c
   that another file calls. Each call checks what the theorem of the function
   takes of it, in plain words:

   B1  the caller may write `len` bytes at its buffer (it is touched here),
       none of them in the stream's struct, ring or `priv`, or in those of a
       stream it wraps (`Host.Writable`, `Outside`);
   B2  `len` is not negative (`stream_write_buffer`'s `h_len`; the reads
       assert it or return);
   R1  the size asked for the ring is at most 2^24 (`h_ask`), and the
       stream's `requested_buffer_size` is between 0 and 2^24 (`RingAsk`);
   C1  stream_read_complete: the parent is NULL or a talloc allocation, and
       none of the stream's (`TallocParent`, `Outside`);
   C2  it asks for no allocation of 2^26 bytes or more (`AsksRoom`);
   C3  of a stream opened for partial reads, the bytes left are not 2^32 k
       nor one less, for k >= 1 (`LeftOver`).

   `R1` and `C2` leave out calls that mpv can make:
     - demux_lavf.c's pre-read of a format it cannot seek in asks
       stream_peek for 2^16, 2^17, .. 2^28 bytes, as long as the stream has
       them: the last 4 of 13 are above the bound. It is 1 of the 3 calls of
       stream_peek; demux_sbr.c's asks for an option's value, 128 unless the
       user sets it; stream_read_peek's asks for what its caller does, at
       most 10 MiB (demux_lavf.c's probe);
     - `requested_buffer_size` is the option stream-buffer-size, which a user
       may set up to 512 MiB; it is 128 KiB by default;
     - stream_read_complete is asked for more than 2^26 bytes at most by
       5 of its 8 calls (encode_lavc.c, demux_lavf.c, demux_mf.c, demux_sbr.c,
       and stream_read_file2 by its callers' word): those calls are left out
       for a file that long, and are in for a shorter one. The other 3 ask
       for at most 1000000.

   Build and run, from an empty directory:
     sh stream_calls_check.sh
   which makes the media with ffmpeg, builds this file, and plays each. It
   prints, with mpv's build of formal/.mpv on x86-64 (the numbers of calls
   change from run to run, as mpv's demuxer has a thread of its own):
     stream_read_partial: 224 calls
     stream_read: 646 calls
     stream_peek: 0 calls
     stream_read_peek: 184 calls
     stream_read_char_fallback: 4 calls
     stream_write_buffer: 0 calls
     stream_skip_bom: 35 calls
     stream_seek: 319 calls
     stream_seek_skip: 660 calls
     stream_read_complete: 20 calls
     stream_drop_buffers: 0 calls
     largest allocation of stream_read_complete: below 2^26
     streams of a backend the relation does not have: 0
     broken: 0
   and exits 0. No file here reaches the calls of stream_peek (see R1), of
   stream_write_buffer (encode_lavc.c's log of a first pass: a string and
   its strlen) and of stream_drop_buffers from outside; stream_tree_check.c
   calls the three. Run with the argument `plant` (-DPLANT), the test makes three calls of its own
   that break a hypothesis (a peek of 2^25 bytes, a read into the stream's
   own ring, a read of all under the stream's own `priv`); the run reports
   3 and exits 1. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "common/common.h"
#include "common/global.h"
#include "mpv/client.h"
#include "player/client.h"
#include "stream/stream.h"
#include "ta/ta_talloc.h"

struct priv_slice { int64_t slice_start, slice_max_end; struct stream *inner; };
struct priv_aes { struct stream *inner; };
struct priv_concat { struct stream **streams; int num_streams; };

#define ASK (1 << 24)
#define ROOM (1 << 26)

enum { PARTIAL, READ, PEEK, READ_PEEK, CHAR, WRITE, BOM, SEEK, SEEK_SKIP, COMPLETE, DROP, FNS };
static const char *const fn_name[] = {
    "stream_read_partial", "stream_read", "stream_peek", "stream_read_peek",
    "stream_read_char_fallback", "stream_write_buffer", "stream_skip_bom", "stream_seek",
    "stream_seek_skip", "stream_read_complete", "stream_drop_buffers"};
static _Atomic long calls[FNS], broken, other_backend;

static void expect(bool ok, int f, const char *what) {
    if (!ok) {
        broken++;
        printf("broken: %s: %s\n", fn_name[f], what);
    }
}

/* Whether `[p, p + n)` and an allocation of the stream's have a byte in
   common. */
static bool meets(const char *p, size_t n, const void *a) {
    size_t k = a ? ta_get_size((void *)a) : 0;
    return a && p < (const char *)a + k && (const char *)a < p + n;
}
static bool in_stream(struct stream *s, const char *p, size_t n) {
    if (meets(p, n, s) || meets(p, n, s->buffer))
        return true;
    const char *b = s->info->name;
    if (!strcmp(b, "slice"))
        return meets(p, n, s->priv) || in_stream(((struct priv_slice *)s->priv)->inner, p, n);
    if (!strcmp(b, "aes-ctr"))
        return meets(p, n, s->priv) || in_stream(((struct priv_aes *)s->priv)->inner, p, n);
    if (!strcmp(b, "concat")) {
        struct priv_concat *c = s->priv;
        for (int i = 0; i < c->num_streams; i++)
            if (in_stream(c->streams[i], p, n))
                return true;
        return meets(p, n, c);
    }
    if (!strcmp(b, "file") || !strcmp(b, "memory") || !strcmp(b, "stream_callback"))
        return meets(p, n, s->priv);
    return false;
}

/* What every theorem takes of the stream. */
static void enter(int f, struct stream *s) {
    static const char *const known[] = {"file", "slice", "aes-ctr", "concat", "memory", "lavf",
                                        "ffmpeg", "stream_callback"};
    calls[f]++;
    bool is_known = false;
    for (size_t i = 0; i < MP_ARRAY_SIZE(known); i++)
        is_known |= !strcmp(s->info->name, known[i]);
    if (!is_known && s->fill_buffer)
        other_backend++;
    expect(s->requested_buffer_size >= 0 && s->requested_buffer_size <= ASK, f,
           "requested_buffer_size");
}
static void buffer(int f, struct stream *s, volatile char *buf, int len) {
    expect(len >= 0, f, "a negative length");
    if (len <= 0)
        return;
    expect(!in_stream(s, (const char *)buf, len), f, "the buffer is the stream's own memory");
    for (int i = 0; i < len; i += 512)
        buf[i] = buf[i];
    buf[len - 1] = buf[len - 1];
}

int __real_stream_read_partial(stream_t *s, void *buf, int n);
int __real_stream_read(stream_t *s, void *buf, int n);
int __real_stream_peek(stream_t *s, int n);
int __real_stream_read_peek(stream_t *s, void *buf, int n);
int __real_stream_read_char_fallback(stream_t *s);
int __real_stream_write_buffer(stream_t *s, void *buf, int n);
int __real_stream_skip_bom(stream_t *s);
bool __real_stream_seek(stream_t *s, int64_t pos);
bool __real_stream_seek_skip(stream_t *s, int64_t pos);
void __real_stream_drop_buffers(stream_t *s);
bstr __real_stream_read_complete(stream_t *s, void *ctx, int max);
void *__real_ta_xrealloc_size(void *parent, void *p, size_t n);

int __wrap_stream_read_partial(stream_t *s, void *buf, int n) {
    enter(PARTIAL, s);
    buffer(PARTIAL, s, buf, n);
    return __real_stream_read_partial(s, buf, n);
}
int __wrap_stream_read(stream_t *s, void *buf, int n) {
    enter(READ, s);
    buffer(READ, s, buf, n);
    return __real_stream_read(s, buf, n);
}
int __wrap_stream_peek(stream_t *s, int n) {
    enter(PEEK, s);
    expect(n <= ASK, PEEK, "more than 2^24 bytes asked for");
    return __real_stream_peek(s, n);
}
int __wrap_stream_read_peek(stream_t *s, void *buf, int n) {
    enter(READ_PEEK, s);
    buffer(READ_PEEK, s, buf, n);
    expect(n <= ASK, READ_PEEK, "more than 2^24 bytes asked for");
    return __real_stream_read_peek(s, buf, n);
}
int __wrap_stream_read_char_fallback(stream_t *s) {
    enter(CHAR, s);
    return __real_stream_read_char_fallback(s);
}
int __wrap_stream_write_buffer(stream_t *s, void *buf, int n) {
    enter(WRITE, s);
    buffer(WRITE, s, buf, n);
    return __real_stream_write_buffer(s, buf, n);
}
int __wrap_stream_skip_bom(stream_t *s) {
    enter(BOM, s);
    return __real_stream_skip_bom(s);
}
bool __wrap_stream_seek(stream_t *s, int64_t pos) {
    enter(SEEK, s);
    return __real_stream_seek(s, pos);
}
bool __wrap_stream_seek_skip(stream_t *s, int64_t pos) {
    enter(SEEK_SKIP, s);
    return __real_stream_seek_skip(s, pos);
}
void __wrap_stream_drop_buffers(stream_t *s) {
    enter(DROP, s);
    __real_stream_drop_buffers(s);
}

static _Thread_local bool in_complete;
static _Atomic size_t largest;
void *__wrap_ta_xrealloc_size(void *parent, void *p, size_t n) {
    if (in_complete) {
        expect(n < ROOM, COMPLETE, "an allocation of 2^26 bytes or more");
        if (n > largest)
            largest = n;
    }
    return __real_ta_xrealloc_size(parent, p, n);
}
bstr __wrap_stream_read_complete(stream_t *s, void *ctx, int max) {
    enter(COMPLETE, s);
    if (ctx) {
        ta_get_size(ctx); /* asserts the header's canary */
        expect(!in_stream(s, ctx, 1), COMPLETE, "the parent is the stream's own memory");
    }
    if (s->allow_partial_read && !s->is_directory) {
        int64_t left = stream_get_size(s) - stream_tell(s);
        expect(left <= 0 || (uint32_t)(left + 1) >= 2, COMPLETE, "2^32 k bytes left, or one less");
    }
    in_complete = true;
    bstr r = __real_stream_read_complete(s, ctx, max);
    in_complete = false;
    return r;
}

/* Plays `url` to its end, with one seek on the way. */
static void play(mpv_handle *h, const char *url) {
    mpv_command(h, (const char *[]){"loadfile", url, NULL});
    bool sought = false;
    for (;;) {
        mpv_event *e = mpv_wait_event(h, 20);
        if (e->event_id == MPV_EVENT_NONE) {
            printf("no end: %s\n", url);
            exit(2);
        }
        if (e->event_id == MPV_EVENT_PLAYBACK_RESTART && !sought) {
            sought = true;
            mpv_command_async(h, 0, (const char *[]){"seek", "50", "absolute-percent", NULL});
        }
        if (e->event_id == MPV_EVENT_IDLE && mpv_get_property_string(h, "path") == NULL)
            return;
    }
}

int main(int argc, char **argv) {
    static const char *const opts[][2] = {
        {"vo", "null"}, {"ao", "null"}, {"terminal", "no"}, {"config", "no"}, {"idle", "yes"},
        {"untimed", "yes"}, {"ao-null-untimed", "yes"}, {"ytdl", "no"}, {"load-scripts", "no"},
        {"load-unsafe-playlists", "yes"}, {"access-references", "yes"}, {"sub-auto", "all"},
        {"sid", "auto"}, {"cache", "no"}};
    mpv_handle *h = mpv_create();
    for (size_t i = 0; i < MP_ARRAY_SIZE(opts); i++)
        mpv_set_option_string(h, opts[i][0], opts[i][1]);
    if (mpv_initialize(h) < 0)
        return 2;
    for (int i = 1; i < argc; i++)
        play(h, argv[i]);

    struct mpv_global *global = mp_client_get_global(h);
    /* stream_read_file2, as player/javascript.c calls it. */
    bstr part = stream_read_file2(argv[1], NULL, STREAM_READ_FILE_FLAGS_DEFAULT |
                                  STREAM_ALLOW_PARTIAL_READ, global, 1000);
    expect(part.len == 1000, COMPLETE, "a partial read");
    talloc_free(part.start);
#ifdef PLANT
    stream_t *s = stream_create(argv[1], STREAM_READ | STREAM_ORIGIN_DIRECT, NULL, global);
    __wrap_stream_peek(s, 1 << 25);
    __wrap_stream_read_partial(s, s->buffer, 4);
    talloc_free(__wrap_stream_read_complete(s, s->priv, 1 << 25).start);
#endif
    mpv_terminate_destroy(h);
    for (int f = 0; f < FNS; f++)
        printf("%s: %ld calls\n", fn_name[f], calls[f]);
    printf("largest allocation of stream_read_complete: %s\n", largest < ROOM ? "below 2^26" : "2^26 or more");
    printf("streams of a backend the relation does not have: %ld\n", other_backend);
    printf("broken: %ld\n", broken);
    return broken != 0;
}
