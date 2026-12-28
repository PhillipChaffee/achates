/* What the theorems of the `open` functions take of their arguments, at
   mpv's own calls, against mpv's compiled C (libmpv.a of rmpv's
   formal/.mpv-build, the build the emitted C is checked against).

   The hypotheses, of equiv/stream/StreamEquiv:
   - `Newborn` (Opening.lean): the stream that an `open` gets is one that
     stream_create_instance just made: no `priv`, no buffer, no function, its
     URL and path the arguments', the texts it can hold but those two NULL,
     no position, and its own log and global;
   - `ArgsAt`, `SpecialAt`, `SpecialOk` (Backends.lean, CreateArgs.lean):
     `special_arg` is NULL where no stream_info is named, a `bstr` for
     stream_memory.c, and a list of streams, none twice, for
     stream_concat.c; slice:// and aes-ctr:// are opened by their URL
     alone and hand that on to the stream they wrap;
   - `AllStill` (ConcatSize.lean): get_size of a stream writes no byte of the
     stream, nor of its buffer;
   - not looked at: that the texts, the log and the options hang under the
     stream (`HeldBy`), for ta hands out no list of children. stream.c's
     talloc calls name the stream as the parent;
   - the unmodified arguments: no `open` writes to what it is called with.

   The check puts its own `open2` in front of the one of stream_info_file
   and looks at the stream and the arguments there; and it wraps
   stream_create_with_args at link time, which sees the calls of
   stream_memory.c, stream_concat.c, stream_slice.c and stream_aes_ctr.c.

   mpv's one other caller that names a stream_info is stream_curl.c, whose
   `special_arg` is a struct of its own: the port has no such stream, and
   the theorems say nothing of it.

   Build and run (the include and library flags of the mpv build):
     B=/home/user/rmpv/formal/.mpv-build
     cc -std=gnu11 -O1 @$B/harness.rsp -o open_state_check \
        open_state_check.c $B/libmpv.a @$B/harness-link.rsp \
        -Wl,--wrap=stream_create_with_args
     ./open_state_check
   It prints "open state: 73 checks, 0 differ" and exits 0. Built with
   -DPLANT, the spying open sets a position before it looks, and the size of
   one stream is asked through a get_size that counts its calls in `eof`:
   4 of the 73 differ, and it exits 1. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "misc/bstr.h"
#include "mpv/client.h"
#include "player/client.h"
#include "stream/stream.h"
#include "ta/ta_talloc.h"

extern const stream_info_t stream_info_file;
extern const stream_info_t stream_info_memory;

static int checks, differ;

static void expect(bool ok, const char *what) {
    checks++;
    if (!ok) {
        differ++;
        printf("differs: %s\n", what);
    }
}

/* What the calls through stream_create_with_args gave. */
static struct {
    int auto_calls, memory, concat;
    const char *url;
    void **list;
    int num;
} seen;

int __real_stream_create_with_args(struct stream_open_args *args, struct stream **ret);
int __wrap_stream_create_with_args(struct stream_open_args *args, struct stream **ret) {
    struct stream_open_args before = *args;
    if (!args->sinfo) {
        seen.auto_calls++;
        expect(!args->special_arg, "no special_arg where no stream_info is named");
    } else if (args->sinfo == &stream_info_memory) {
        seen.memory++;
        bstr *b = args->special_arg;
        expect(b && b->start && b->len < 1 << 20, "a bstr of less than 1 MiB for stream_memory.c");
    } else if (!strcmp(args->sinfo->name, "concat")) {
        seen.concat++;
        struct {
            struct stream **streams;
            int num;
        } *l = args->special_arg;
        bool once = l != NULL;
        for (int i = 0; l && i < l->num; i++)
            for (int j = 0; j < i; j++)
                once = once && l->streams[i] != l->streams[j];
        expect(once, "a list of streams, none twice, for stream_concat.c");
        for (int i = 0; l && i < l->num; i++)
            expect(l->streams[i]->info && l->streams[i]->buffer, "each an open stream");
    }
    int r = __real_stream_create_with_args(args, ret);
    expect(!memcmp(&before, args, sizeof before), "the arguments are not written");
    expect((r == STREAM_OK) == (*ret != NULL), "a stream exactly where it opened");
    return r;
}

static int opens;

static int spy_open(struct stream *s, const struct stream_open_args *args) {
    opens++;
#ifdef PLANT
    s->pos = 1;
#endif
    expect(!s->priv && !s->buffer, "no priv and no buffer");
    expect(!s->fill_buffer && !s->write_buffer && !s->seek && !s->get_size && !s->control && !s->close,
           "no function of the stream is set");
    expect(!s->pos && !s->eof && !s->buf_start && !s->buf_cur && !s->buf_end && !s->buffer_mask &&
               !s->total_unbuffered_read_bytes && !s->total_stream_seeks,
           "no position");
    expect(!s->effective_url && !s->mime_type && !s->server_filename && !s->demuxer && !s->lavf_type,
           "no text but the URL and the path");
    expect(!strcmp(s->url, args->url) && s->url != args->url, "the URL is a copy");
    const char *p = strstr(args->url, "://");
    expect(!strcmp(s->path, p ? p + 3 : args->url) && s->path != s->url,
           "the path is a copy of what follows the scheme");
    expect(!s->streaming && !s->seekable && !s->fast_skip && !s->is_network && !s->is_local_fs &&
               !s->is_directory && !s->is_regular,
           "no flag but what the options and the arguments give");
    expect(s->log && s->global == args->global && s->cancel == args->cancel, "its log, global and cancel");
    expect(s->mode == (args->flags & (STREAM_READ | STREAM_WRITE)) && s->stream_origin, "its mode and origin");
    expect(s->requested_buffer_size >= 1 << 12 && s->requested_buffer_size <= 1 << 24, "the buffer size asked for");
    expect(!args->special_arg, "a file's open gets no special_arg");
    struct stream_open_args before = *args;
    char *url = strdup(args->url);
    int r = stream_info_file.open2(s, args);
    expect(!memcmp(&before, args, sizeof before) && !strcmp(url, args->url), "open_f does not write its arguments");
    free(url);
    return r;
}

static int64_t (*own_size)(struct stream *);
static int64_t plant_size(struct stream *s) {
    s->eof++;
    return own_size(s);
}

/* stream_get_size on a stream whose buffer has been read into. */
static void still(struct stream *s, const char *what) {
    char buf[8];
    stream_read(s, buf, 4);
    struct stream before = *s;
    size_t n = s->buffer_mask + 1;
    void *data = malloc(n);
    memcpy(data, s->buffer, n);
    int64_t size = stream_get_size(s);
    expect(!memcmp(&before, s, sizeof before) && !memcmp(data, s->buffer, n), what);
    expect(size == stream_get_size(s), "and it answers the same again");
    free(data);
}

int main(void) {
    mpv_handle *h = mpv_create();
    if (!h || mpv_set_option_string(h, "terminal", "no") < 0)
        return 2;
    struct mpv_global *g = mp_client_get_global(h);
    char name[] = "/tmp/open_state_XXXXXX";
    int fd = mkstemp(name);
    if (fd < 0 || write(fd, "0123456789abcdef0123456789abcdef", 32) != 32)
        return 2;
    close(fd);
    int flags = STREAM_READ | STREAM_ORIGIN_DIRECT;

    /* Newborn */
    stream_info_t spy = stream_info_file;
    spy.open2 = spy_open;
    char url[128];
    for (int k = 0; k < 3; k++) {
        struct stream *s = NULL;
        snprintf(url, sizeof url, "%s%s%s", k == 1 ? "file://" : "", name, k == 2 ? ".none" : "");
        struct stream_open_args args = {.global = g, .url = url, .flags = flags, .sinfo = &spy};
        int r = __real_stream_create_with_args(&args, &s);
        expect(k == 2 ? !s && r == STREAM_ERROR : s && r == STREAM_OK, "a file opens where it is there");
        free_stream(s);
    }
    expect(opens == 3, "each open was seen");

    /* The streams that wrap another, and those given their stream_info. */
    snprintf(url, sizeof url, "slice://4-20@%s", name);
    struct stream *slice = stream_create(url, flags, NULL, g);
    expect(slice && seen.auto_calls == 1, "slice:// opens the rest of its URL");
    snprintf(url, sizeof url, "aes-ctr://%032d:%032d@%s", 1, 2, name);
    struct stream *aes = stream_create(url, flags, NULL, g);
    expect(aes && seen.auto_calls == 2, "aes-ctr:// opens the rest of its URL");
    struct stream *file = stream_create(name, flags, NULL, g);
    struct stream *mem = stream_memory_open(g, "twelve bytes", 12);
    expect(file && mem && seen.memory == 1, "stream_memory_open names its stream_info");
    if (!slice || !aes || !file || !mem)
        return 2;
#ifdef PLANT
    own_size = file->get_size;
    file->get_size = plant_size;
#else
    (void)plant_size;
    (void)own_size;
#endif
    still(slice, "stream_get_size writes nothing of a slice");
    still(aes, "nor of a cipher stream");
    still(file, "nor of a file");
    still(mem, "nor of a stream in memory");
#ifdef PLANT
    file->get_size = own_size;
#endif

    /* mpv's one call of stream_concat_open hands it two streams it opened. */
    struct stream *two[] = {mem, file};
    struct stream *concat = stream_concat_open(g, NULL, two, 2);
    expect(concat && seen.concat == 1, "stream_concat_open names its stream_info");
    if (!concat)
        return 2;
    expect(stream_get_size(concat) == 12 + 32, "the sizes added");
    still(concat, "nor of a list of streams");
    expect(!stream_concat_open(g, NULL, NULL, 0) && seen.concat == 2, "an empty list gives no stream");
    free_stream(concat);
    free_stream(slice);
    free_stream(aes);
    unlink(name);
    mpv_terminate_destroy(h);
    printf("open state: %d checks, %d differ\n", checks, differ);
    return differ != 0;
}
