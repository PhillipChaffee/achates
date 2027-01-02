/* The contracts with a world that goes on between calls
   (equiv/Equiv/HostSeen.lean and HostSeenMore.lean) of what the functions of
   the backends call beside their reads: `lseekSet`, `write`, `close`,
   `fstatfs`, `avioReadPartial`, `avioSeek`, `avioSize`, `avioWrite`,
   `avioFlush`, `avioClose`, a client's `readFn`, `seekFn`, `sizeFn` and
   `closeFn`, `strList`, `aesCrypt`, `getenvWorld`, `configMetaCp`,
   `avOptGet`, `avOptSet` and `avioSeekTime`. Against the kernel, FFmpeg and
   mpv's compiled C (libmpv.a of rmpv's formal/.mpv-build).
   world_goes_on_check.c has the reads.

   Each contract says: where the state of the outside before a call is seen
   as the model's, the call answers as the model does in that state, and the
   state after it is seen as the one the model goes on to. The model's state
   is the bytes of the file, the place in it, and whether it is still open;
   `seen` asks the kernel, the AVIOContext or the client for the same. mpv's
   own streams read, seek, write, ask for the size and close, on a descriptor,
   on FFmpeg's `file:` protocol and on a client's callbacks; each call they
   make on the way is caught and compared, with `seen` before it and after it.

   The calls are made at the edges too: a place below 0 and past the end, a
   write of 0 bytes, descriptors that are none, an empty file.

   It also counts the calls whose like (the same function and arguments) was
   made before and answered in another way.

   Build and run (the include and library flags of the mpv build):
     B=/home/user/rmpv/formal/.mpv-build
     cc -std=gnu11 -O1 @$B/harness.rsp -o backends_go_on_check \
        backends_go_on_check.c $B/libmpv.a @$B/harness-link.rsp \
        -Wl,--wrap=lseek64,--wrap=write,--wrap=close,--wrap=fstatfs64 \
        -Wl,--wrap=read,--wrap=avio_read_partial,--wrap=avio_seek \
        -Wl,--wrap=avio_size,--wrap=avio_write,--wrap=avio_flush \
        -Wl,--wrap=avio_close
     ./backends_go_on_check
   It prints "backends go on: 4187 checks, 0 differ; 70 calls repeat an
   earlier one and get another answer" and exits 0. Built with -DPLANT, the
   model gives one call one answer, as the contracts of Equiv/Host.lean do: 70
   of the 4187 differ, and it exits 1. */
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/vfs.h>
#include <unistd.h>

#include <libavformat/avio.h>
#include <libavutil/aes_ctr.h>
#include <libavutil/mem.h>
#include <libavutil/opt.h>
#include <mpv/client.h>
#include <mpv/stream_cb.h>

#include "common/av_common.h"
#include "demux/demux.h"
#include "options/m_config.h"
#include "player/client.h"
#include "stream/stream.h"

enum {
    LSEEK, WRITE, CLOSE, FSTATFS, READ, AVIO_READ, AVIO_SEEK, AVIO_SIZE, AVIO_WRITE, AVIO_FLUSH,
    AVIO_CLOSE, CB_READ, CB_SEEK, CB_SIZE, CB_CLOSE, KINDS
};
static const char *const kinds[] = {
    "lseek", "write", "close", "fstatfs", "read", "avio_read_partial", "avio_seek", "avio_size",
    "avio_write", "avio_flush", "avio_close", "the client's read", "the client's seek",
    "the client's size", "the client's close",
};
static long checks, differ, repeats, calls[KINDS];

static void expect(bool ok, const char *what) {
    checks++;
    if (!ok && differ++ < 10)
        printf("differs: %s\n", what);
}

/* The model's state. */
static struct {
    unsigned char bytes[1 << 20];
    long size, at;
    bool open;
} now;
static pthread_t user;
static bool on;
static ino_t file;
static char name[] = "/tmp/backends_go_on_XXXXXX";
static AVIOContext *context;

ssize_t __real_read(int fd, void *buf, size_t n);
off64_t __real_lseek64(int fd, off64_t pos, int whence);
ssize_t __real_write(int fd, const void *buf, size_t n);
int __real_close(int fd);
int __real_fstatfs64(int fd, struct statfs64 *st);
int __real_avio_read_partial(AVIOContext *c, unsigned char *buf, int n);
int64_t __real_avio_seek(AVIOContext *c, int64_t pos, int whence);
int64_t __real_avio_size(AVIOContext *c);
void __real_avio_write(AVIOContext *c, const unsigned char *buf, int n);
void __real_avio_flush(AVIOContext *c);
int __real_avio_close(AVIOContext *c);

static bool mine(void) {
    return on && pthread_equal(pthread_self(), user);
}

/* Whether `fd` is the file under test, and mpv asks: FFmpeg's own calls on
   the file are inside its library. */
static bool ours(int fd) {
    struct stat st;
    return mine() && fd >= 0 && !fstat(fd, &st) && st.st_ino == file;
}

/* `sees`, for the file through a descriptor, and through a context. */
static void seen(int fd, const char *when) {
    struct stat st;
    expect(now.open && !fstat(fd, &st) && st.st_size == now.size, when);
    expect(__real_lseek64(fd, 0, SEEK_CUR) == now.at, when);
}

static long place(AVIOContext *c) {
    return __real_avio_seek(c, 0, SEEK_CUR);
}

static void seen_by(AVIOContext *c, const char *when) {
    expect(now.open && place(c) == now.at && __real_avio_size(c) == now.size, when);
}

/* The first answer to each call, by its function and arguments. */
static struct { int kind; long a, b, r, at; } first[1 << 16];
static int logged;

/* What the call answers in the model: `r`, at the place `*at`. */
static long answer(int kind, long a, long b, long r, long *at) {
    calls[kind]++;
    for (int i = 0; i < logged; i++) {
        if (first[i].kind != kind || first[i].a != a || first[i].b != b)
            continue;
        repeats += first[i].r != r || (at && r > 0 && first[i].at != *at);
#ifdef PLANT
        if (at)
            *at = first[i].at;
        return first[i].r;
#endif
        return r;
    }
    if (logged < 1 << 16) {
        first[logged].kind = kind;
        first[logged].a = a;
        first[logged].b = b;
        first[logged].r = r;
        first[logged++].at = at ? *at : 0;
    }
    return r;
}

static long left(long n) {
    long rest = now.at < now.size ? now.size - now.at : 0;
    return rest < n ? rest : n;
}

/* What was read and written at the place. */
static void read_there(int kind, const void *buf, long n, long r, long eof) {
    long at = now.at, rest = left(n), want = answer(kind, (long)buf, n, rest ? rest : eof, &at);
    expect(r == want || (kind != READ && r > 0 && r < want), "how many bytes a read gives");
    expect(r <= 0 || !memcmp(buf, now.bytes + at, r), "which bytes a read gives");
    now.at += r > 0 ? r : 0;
}

static void write_there(const void *buf, long n) {
    if (now.at + n > (long)sizeof now.bytes)
        exit(2);
    if (n > 0 && now.at > now.size)
        memset(now.bytes + now.size, 0, now.at - now.size);
    memcpy(now.bytes + now.at, buf, n);
    now.at += n;
    if (n > 0 && now.at > now.size)
        now.size = now.at;
}

ssize_t __wrap_read(int fd, void *buf, size_t n) {
    if (!ours(fd))
        return __real_read(fd, buf, n);
    seen(fd, "the state before a read");
    ssize_t r = __real_read(fd, buf, n);
    read_there(READ, buf, n, r, 0);
    seen(fd, "the state after a read");
    return r;
}

off64_t __wrap_lseek64(int fd, off64_t pos, int whence) {
    if (!ours(fd) || whence != SEEK_SET)
        return __real_lseek64(fd, pos, whence);
    seen(fd, "the state before lseek");
    off64_t r = __real_lseek64(fd, pos, whence);
    expect(r == answer(LSEEK, fd, pos, pos < 0 ? -1 : pos, NULL), "the place lseek gives");
    now.at = pos < 0 ? now.at : pos;
    seen(fd, "the state after lseek");
    return r;
}

ssize_t __wrap_write(int fd, const void *buf, size_t n) {
    if (!ours(fd))
        return __real_write(fd, buf, n);
    seen(fd, "the state before a write");
    ssize_t r = __real_write(fd, buf, n);
    expect(r == answer(WRITE, (long)buf, n, n, NULL), "how many bytes a write takes");
    write_there(buf, n);
    seen(fd, "the state after a write");
    return r;
}

int __wrap_fstatfs64(int fd, struct statfs64 *st) {
    int r = __real_fstatfs64(fd, st);
    if (!ours(fd))
        return r;
    struct statfs64 again;
    expect(!r && answer(FSTATFS, fd, 0, 0, NULL) == 0, "fstatfs of a file");
    expect(!__real_fstatfs64(fd, &again) && again.f_type == st->f_type, "the kind of file system stays");
    seen(fd, "the state after fstatfs");
    return r;
}

int __wrap_close(int fd) {
    bool is = ours(fd);
    if (is) {
        seen(fd, "the state before close");
        calls[CLOSE]++;
    }
    int r = __real_close(fd);
    if (is) {
        now.open = false;
        struct stat st;
        expect(!r && fstat(fd, &st) == -1, "close closes");
    }
    return r;
}

int __wrap_avio_read_partial(AVIOContext *c, unsigned char *buf, int n) {
    if (!mine())
        return __real_avio_read_partial(c, buf, n);
    context = c;
    seen_by(c, "the state before avio_read_partial");
    int r = __real_avio_read_partial(c, buf, n);
    read_there(AVIO_READ, buf, n, r, AVERROR_EOF);
    seen_by(c, "the state after avio_read_partial");
    return r;
}

int64_t __wrap_avio_seek(AVIOContext *c, int64_t pos, int whence) {
    if (!mine())
        return __real_avio_seek(c, pos, whence);
    seen_by(c, "the state before avio_seek");
    int64_t r = __real_avio_seek(c, pos, whence);
    expect(r == answer(AVIO_SEEK, pos, whence, pos < 0 ? AVERROR(EINVAL) : pos, NULL), "the place avio_seek gives");
    now.at = pos < 0 ? now.at : pos;
    seen_by(c, "the state after avio_seek");
    return r;
}

int64_t __wrap_avio_size(AVIOContext *c) {
    int64_t r = __real_avio_size(c);
    if (mine()) {
        expect(r == answer(AVIO_SIZE, 0, 0, now.size, NULL), "the size avio_size gives");
        seen_by(c, "the state after avio_size");
    }
    return r;
}

/* The bytes may wait in the context: the place is the one after them, and
   the size is asked for once they are flushed, as mpv does at once. */
void __wrap_avio_write(AVIOContext *c, const unsigned char *buf, int n) {
    if (mine()) {
        context = c;
        seen_by(c, "the state before avio_write");
        calls[AVIO_WRITE]++;
    }
    __real_avio_write(c, buf, n);
    if (mine()) {
        write_there(buf, n);
        expect(place(c) == now.at, "the place after avio_write");
    }
}

void __wrap_avio_flush(AVIOContext *c) {
    __real_avio_flush(c);
    if (mine()) {
        calls[AVIO_FLUSH]++;
        expect(!c->error, "the flush fails on no file");
        seen_by(c, "the state after avio_flush");
    }
}

int __wrap_avio_close(AVIOContext *c) {
    if (!mine())
        return __real_avio_close(c);
    seen_by(c, "the state before avio_close");
    calls[AVIO_CLOSE]++;
    now.open = false;
    int r = __real_avio_close(c);
    expect(!r, "avio_close closes");
    return r;
}

/* A client that gives the model's bytes, at most 3000 a call. */
static struct { long at; bool open; } client;

static void seen_client(const char *when) {
    expect(client.open == now.open && client.at == now.at, when);
}

static int64_t cb_read(void *cookie, char *buf, uint64_t n) {
    (void)cookie;
    seen_client("the state before the client's read");
    long k = left(n < 3000 ? n : 3000);
    memcpy(buf, now.bytes + client.at, k);
    client.at += k;
    read_there(CB_READ, buf, n < 3000 ? n : 3000, k, 0);
    seen_client("the state after the client's read");
    return k;
}

static int64_t cb_seek(void *cookie, int64_t pos) {
    (void)cookie;
    client.at = pos;
    now.at = pos;
    expect(pos >= 0 && answer(CB_SEEK, pos, 0, pos, NULL) == pos, "the place of a client's seek");
    seen_client("the state after the client's seek");
    return pos;
}

static int64_t cb_size(void *cookie) {
    (void)cookie;
    expect(answer(CB_SIZE, 0, 0, now.size, NULL) == now.size, "the size a client gives");
    seen_client("the state after the client's size");
    return now.size;
}

static void cb_close(void *cookie) {
    (void)cookie;
    seen_client("the state before the client's close");
    calls[CB_CLOSE]++;
    client.open = now.open = false;
}

static int cb_open(void *data, char *uri, mpv_stream_cb_info *info) {
    (void)data;
    (void)uri;
    *info = (mpv_stream_cb_info){.read_fn = cb_read, .seek_fn = cb_seek, .size_fn = cb_size, .close_fn = cb_close};
    client.at = 0;
    client.open = true;
    return 0;
}

static void start(long size) {
    now.size = size;
    now.at = 0;
    now.open = true;
    logged = 0;
    for (long i = 0; i < size; i++)
        now.bytes[i] = (i * 2654435761u) >> 23;
    int fd = open(name, O_WRONLY | O_TRUNC);
    if (fd < 0 || write(fd, now.bytes, size) != size)
        exit(2);
    close(fd);
}

/* Reads, seeks and sizes of the stream at `url`, then writes where it takes
   them, and its end. */
static void run(struct mpv_global *g, const char *url, bool writes) {
    static unsigned char buf[8192], text[700];
    on = false;
    struct stream *s = stream_create(url, STREAM_ORIGIN_DIRECT | (writes ? STREAM_WRITE : STREAM_READ), NULL, g);
    if (!s)
        exit(2);
    on = true;
    now.at = 0;
    for (int round = 0; round < 3; round++) {
        const long places[] = {0, 1, now.size / 2, now.size, now.size + 5, now.size / 3, 0};
        for (size_t i = 0; i < sizeof places / sizeof *places; i++) {
            if (!writes) {
                stream_seek(s, places[i]);
                stream_get_size(s);
                long from = stream_tell(s);
                int r = stream_read(s, buf, i % 2 ? 777 : 8192);
                expect(r >= 0 && from + r <= (now.size > from ? now.size : from) &&
                       !memcmp(buf, now.bytes + from, r), "the bytes the stream gives");
            } else {
                stream_get_size(s);
                memset(text, 'a' + round, sizeof text);
                expect(stream_write_buffer(s, text, i * 100 + 1) >= 0, "a write to the stream");
            }
        }
    }
    free_stream(s);
    expect(!now.open, "the end of a stream closes what it read");
    on = false;
    int fd = open(name, O_RDONLY);
    static unsigned char all[sizeof now.bytes];
    expect(read(fd, all, sizeof all) == now.size && !memcmp(all, now.bytes, now.size), "the file at the end");
    close(fd);
}

/* Calls at the edges, on the file itself and on no file. */
static void edges(struct mpv_global *g) {
    start(10);
    char url[64];
    AVIOContext *c = NULL;
    int fd = open(name, O_RDWR);
    on = true;
    unsigned char b[4] = {1, 2, 3, 4};
    for (int i = 0; i < 3; i++) {
        lseek(fd, -1, SEEK_SET);
        lseek(fd, 12 + i, SEEK_SET);
        expect(read(fd, b, 4) == 0, "a read past the end");
        expect(write(fd, b, 0) == 0, "a write of no byte");
        lseek(fd, 8, SEEK_SET);
        expect(read(fd, b, 1) == 1, "a read before the end");
        expect(write(fd, b, 4) == 4, "a write over the end");
        struct statfs64 st;
        fstatfs64(fd, &st);
    }
    /* The calls that ask nothing of the file leave it as it was. */
    struct AVAESCTR *aes = av_aes_ctr_alloc();
    static const unsigned char key[16] = {7}, zero[32];
    unsigned char one[32], two[32];
    av_aes_ctr_init(aes, key);
    av_aes_ctr_crypt(aes, one, zero, 32);
    av_aes_ctr_crypt(aes, two, zero, 32);
    expect(memcmp(one, two, 32), "a cipher goes on, in the memory of the C side");
    av_aes_ctr_free(aes);
    seen(fd, "the state after av_aes_ctr_crypt");
    for (int i = 0; i < 2; i++) {
        char **p = mp_get_lavf_protocols(), **d = mp_get_lavf_demuxers();
        char **p1 = mp_get_lavf_protocols(), **d1 = mp_get_lavf_demuxers();
        int k = 0;
        for (; p[k] && p1[k]; k++)
            expect(!strcmp(p[k], p1[k]) && p[k] != p1[k], "the protocols' names, each time new");
        expect(k > 0 && !p[k] && !p1[k], "as many protocols each time");
        for (k = 0; d[k] && d1[k]; k++)
            expect(!strcmp(d[k], d1[k]) && d[k] != d1[k], "the demuxers' names, each time new");
        expect(k > 0 && !d[k] && !d1[k], "as many demuxers each time");
        talloc_free(p);
        talloc_free(d);
        talloc_free(p1);
        talloc_free(d1);
        seen(fd, "the state after the lists of names");
        setenv("BACKENDS_GO_ON", i ? "b" : "a", 1);
        expect(!strcmp(getenv("BACKENDS_GO_ON"), i ? "b" : "a") && !getenv("BACKENDS_GO_ON_NOT"), "getenv");
        seen(fd, "the state after getenv");
        struct demux_opts *o = mp_get_config_group(NULL, g, &demux_conf);
        expect(o && o->meta_cp, "the option of the code page");
        talloc_free(o);
        seen(fd, "the state after mp_get_config_group");
    }
    close(fd);
    static const int none[] = {-1, INT_MIN, INT_MAX};
    for (int i = 0; i < 3; i++) {
        struct statfs64 st;
        for (int k = 0; k < 2; k++)
            expect(lseek(none[i], 0, SEEK_SET) == -1 && write(none[i], b, 1) == -1 && close(none[i]) == -1 &&
                   fstatfs64(none[i], &st) == -1, "a call on no descriptor");
    }
    on = false;
    /* FFmpeg's context, asked for what it has not. */
    start(10);
    snprintf(url, sizeof url, "file:%s", name);
    if (avio_open2(&c, url, AVIO_FLAG_READ, NULL, NULL) < 0)
        exit(2);
    on = true;
    for (int i = 0; i < 3; i++) {
        avio_seek(c, -1 - i, SEEK_SET);
        avio_seek(c, i * 4, SEEK_SET);
        uint8_t *text = NULL;
        expect(av_opt_get(c, "mime_type", AV_OPT_SEARCH_CHILDREN, &text) < 0 && !text, "an option it has not");
        seen_by(c, "the state after av_opt_get");
        expect(av_opt_set(c, "icy_metadata_packet", "-", AV_OPT_SEARCH_CHILDREN) < 0, "setting it");
        seen_by(c, "the state after av_opt_set");
        expect(avio_seek_time(c, -1, 1000, 0) < 0, "a seek by time");
        seen_by(c, "the state after avio_seek_time");
        avio_read_partial(c, b, 4);
        avio_size(c);
    }
    avio_close(c);
    on = false;
}

int main(void) {
    mpv_handle *h = mpv_create();
    if (!h || mpv_set_option_string(h, "terminal", "no") < 0 || mpv_stream_cb_add_ro(h, "goeson", NULL, cb_open) < 0)
        return 2;
    struct stat st;
    int fd = mkstemp(name);
    if (fd < 0 || fstat(fd, &st))
        return 2;
    close(fd);
    file = st.st_ino;
    user = pthread_self();
    struct mpv_global *g = mp_client_get_global(h);
    char url[64];
    snprintf(url, sizeof url, "lavf://file:%s", name);
    static const long sizes[] = {0, 1, 1501, 8192, 100000, 500001};
    for (size_t i = 0; i < sizeof sizes / sizeof *sizes; i++) {
        start(sizes[i]);
        run(g, name, false);
        start(sizes[i]);
        run(g, url, false);
        start(sizes[i]);
        run(g, "goeson://x", false);
    }
    edges(g);
    start(0);
    run(g, name, true);
    start(0);
    run(g, url, true);
    unlink(name);
    for (int i = 0; i < KINDS; i++) {
        expect(calls[i] > 0, kinds[i]);
        printf("%s: %ld calls\n", kinds[i], calls[i]);
    }
    printf("backends go on: %ld checks, %ld differ; %ld calls repeat an earlier one and get another answer\n",
           checks, differ, repeats);
    return differ != 0;
}
