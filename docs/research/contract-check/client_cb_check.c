/* The client's callbacks of equiv/Equiv/Host.lean (`CbInfoAt`, `readFn`,
   `seekFn`, `sizeFn`, `closeFn`) against mpv's compiled C (libmpv.a of
   rmpv's formal/.mpv-build, the build the emitted C is checked against).

   A libmpv client adds a protocol with an open function, which fills an
   `mpv_stream_cb_info`: a cookie and five functions. The contracts say:
   - `CbInfoAt`: the stream's `priv` (byte 80 of `struct stream`) points to
     stream_cb.c's record, whose first member is that info: the cookie at
     byte 0, then read_fn, seek_fn, size_fn, close_fn and cancel_fn at bytes
     8, 16, 24, 32 and 40, as the client's open function set them;
   - `readFn`: the call through the pointer at byte 8 calls the client's
     read_fn with the cookie, the buffer and the number of bytes, and its
     result is the client's; the call itself writes no byte but the ones
     the client writes (stream_cb.h lets read_fn write the `nbytes` bytes
     at `buf` only);
   - `seekFn`, `sizeFn`, `closeFn`: the calls through the pointers at
     bytes 16, 24 and 32 call the client's function with the cookie (and
     the offset), with the client's result, and write no byte.
   The port's world calls the closure the client registered for the same
   open (rmpv's real/client.rs); rmpv's stream difftests run both on one
   scripted client.

   The check registers a scripted client whose functions log each call,
   opens a stream of its protocol with stream_info_cb, compares the
   record's bytes with what the client set, and calls the stream's
   fill_buffer, seek, get_size and close as stream.c does, comparing each
   call the client logs with what the contract names. A canary allocation
   under the stream and the bytes around the buffer stay unchanged.

   Build and run (the include and library flags of the mpv build):
     B=/home/user/rmpv/formal/.mpv-build
     cc -std=gnu11 -O1 @$B/harness.rsp -o client_cb_check client_cb_check.c \
        $B/libmpv.a @$B/harness-link.rsp
     ./client_cb_check
   It prints, with mpv's build of formal/.mpv on x86-64:
     layout: mpv_stream_cb_info 48 (cookie 0, read_fn 8, seek_fn 16, size_fn 24, close_fn 32, cancel_fn 40), struct priv info 0, struct stream priv 80
     client: 25 checks, 0 differ
   and exits 0. Built with -DPLANT, the contracts' claims change in two
   places, read_fn at byte 16 and the cookie of close_fn the pointer at
   byte 8: two planted bugs, 2 of the 25 differ, and it exits 1. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "common/global.h"
#include "mpv/client.h"
#include "mpv/stream_cb.h"
#include "player/client.h"
#include "stream/stream.h"
#include "ta/ta_talloc.h"

extern const stream_info_t stream_info_cb;

/* stream/stream_cb.c defines it in the .c file; copied from there. */
struct priv {
    mpv_stream_cb_info info;
    struct mp_cancel *cancel;
};

/* What the contracts claim: where each member is, and which member a call
   passes as the cookie. */
#define OFF_PRIV 80
#define OFF_COOKIE 0
#ifdef PLANT
#define OFF_READ 16
#define OFF_CLOSE_COOKIE 8
#else
#define OFF_READ 8
#define OFF_CLOSE_COOKIE 0
#endif
#define OFF_SEEK 16
#define OFF_SIZE 24
#define OFF_CLOSE 32
#define OFF_CANCEL 40

static int checks, differ;

static void expect(bool ok, const char *what) {
    checks++;
    if (!ok) {
        differ++;
        printf("differs: %s\n", what);
    }
}

/* The last call of each function of the client, and what it returns. */
struct client {
    int reads, seeks, sizes, closes;
    void *read_cookie, *seek_cookie, *size_cookie, *close_cookie;
    char *read_buf;
    uint64_t read_n;
    int64_t seek_off;
    int64_t read_ret, seek_ret, size_ret;
};

static int64_t c_read(void *cookie, char *buf, uint64_t nbytes) {
    struct client *c = cookie;
    c->reads++;
    c->read_cookie = cookie;
    c->read_buf = buf;
    c->read_n = nbytes;
    for (uint64_t i = 0; i < nbytes; i++)
        buf[i] = (char)('a' + i % 26);
    return c->read_ret;
}

static int64_t c_seek(void *cookie, int64_t offset) {
    struct client *c = cookie;
    c->seeks++;
    c->seek_cookie = cookie;
    c->seek_off = offset;
    return c->seek_ret;
}

static int64_t c_size(void *cookie) {
    struct client *c = cookie;
    c->sizes++;
    c->size_cookie = cookie;
    return c->size_ret;
}

static void c_close(void *cookie) {
    struct client *c = cookie;
    c->closes++;
    c->close_cookie = cookie;
}

static void c_cancel(void *cookie) { (void)cookie; }

static int c_open(void *user_data, char *uri, mpv_stream_cb_info *info) {
    (void)uri;
    info->cookie = user_data;
    info->read_fn = c_read;
    info->seek_fn = c_seek;
    info->size_fn = c_size;
    info->close_fn = c_close;
    info->cancel_fn = c_cancel;
    return 0;
}

/* The pointer at byte `off` of the record. */
static void *at(const void *record, size_t off) {
    void *p;
    memcpy(&p, (const char *)record + off, sizeof p);
    return p;
}

int main(void) {
    printf("layout: mpv_stream_cb_info %zu (cookie %zu, read_fn %zu, seek_fn %zu, size_fn %zu, "
           "close_fn %zu, cancel_fn %zu), struct priv info %zu, struct stream priv %zu\n",
           sizeof(mpv_stream_cb_info), offsetof(mpv_stream_cb_info, cookie),
           offsetof(mpv_stream_cb_info, read_fn), offsetof(mpv_stream_cb_info, seek_fn),
           offsetof(mpv_stream_cb_info, size_fn), offsetof(mpv_stream_cb_info, close_fn),
           offsetof(mpv_stream_cb_info, cancel_fn), offsetof(struct priv, info),
           offsetof(struct stream, priv));

    struct client cl = {.read_ret = 5, .seek_ret = 0, .size_ret = 1234};
    mpv_handle *h = mpv_create();
    if (!h || mpv_set_option_string(h, "terminal", "no") < 0 ||
        mpv_stream_cb_add_ro(h, "ckcb", &cl, c_open) < 0)
        return 1;
    struct stream_open_args args = {
        .global = mp_client_get_global(h),
        .url = "ckcb://x",
        .flags = STREAM_READ | STREAM_ORIGIN_DIRECT,
        .sinfo = &stream_info_cb,
    };
    struct stream *s = NULL;
    expect(stream_create_with_args(&args, &s) == STREAM_OK && s, "the stream opens");
    if (!s)
        return 1;
    /* The open probes the seek with offset 0. */
    expect(cl.seeks == 1 && cl.seek_off == 0, "the open's seek probe");

    /* CbInfoAt: the record's bytes are what the client's open set. */
    void *q = at(s, OFF_PRIV);
    expect(q == s->priv, "priv at byte 80");
    expect(at(q, OFF_COOKIE) == (void *)&cl, "the cookie at byte 0");
    expect(at(q, OFF_READ) == (void *)c_read, "read_fn at its byte");
    expect(at(q, OFF_SEEK) == (void *)c_seek, "seek_fn at byte 16");
    expect(at(q, OFF_SIZE) == (void *)c_size, "size_fn at byte 24");
    expect(at(q, OFF_CLOSE) == (void *)c_close, "close_fn at byte 32");
    expect(at(q, OFF_CANCEL) == (void *)c_cancel, "cancel_fn at byte 40");

    unsigned char *canary = talloc_size(s, 64);
    memset(canary, 0xAA, 64);

    /* readFn: the client's read_fn, with the cookie, the buffer and the
       count; the client's result; only the count's bytes written. */
    char buf[48];
    memset(buf, 0x55, sizeof buf);
    int r = s->fill_buffer(s, buf + 8, 16);
    expect(cl.reads == 1, "fill_buffer calls read_fn once");
    expect(cl.read_cookie == at(q, OFF_COOKIE), "read_fn gets the cookie");
    expect(cl.read_buf == buf + 8 && cl.read_n == 16, "read_fn gets the buffer and the count");
    expect(r == 5, "fill_buffer returns read_fn's result");
    bool around = true;
    for (int i = 0; i < 48; i++)
        if ((i < 8 || i >= 24) && buf[i] != 0x55)
            around = false;
    expect(around, "no byte around the buffer written");

    cl.read_ret = -1;
    expect(s->fill_buffer(s, buf + 8, 16) == -1, "an error of read_fn is fill_buffer's");

    /* seekFn: the client's seek_fn with the cookie and the offset. */
    cl.seek_ret = 77;
    int ok = s->seek(s, 77);
    expect(cl.seeks == 2 && cl.seek_cookie == at(q, OFF_COOKIE), "seek calls seek_fn with the cookie");
    expect(cl.seek_off == 77 && ok == 1, "seek_fn gets the offset; a result >= 0 is a success");
    cl.seek_ret = -1;
    expect(s->seek(s, 3) == 0 && cl.seek_off == 3, "a negative result is a failure");

    /* sizeFn: the client's size_fn with the cookie. */
    int64_t size = s->get_size(s);
    expect(cl.sizes == 1 && cl.size_cookie == at(q, OFF_COOKIE), "get_size calls size_fn with the cookie");
    expect(size == 1234, "get_size returns size_fn's result");
    cl.size_ret = -5;
    expect(s->get_size(s) == -1 && cl.sizes == 2, "a negative size is -1");

    bool intact = true;
    for (int i = 0; i < 64; i++)
        if (canary[i] != 0xAA)
            intact = false;
    expect(intact, "the canary under the stream after the calls");

    /* closeFn: the client's close_fn with the cookie, once. */
    void *close_cookie = at(q, OFF_CLOSE_COOKIE);
    free_stream(s);
    expect(cl.closes == 1, "free_stream calls close_fn once");
    expect(cl.close_cookie == close_cookie, "close_fn gets the cookie");
    expect(cl.reads == 2 && cl.seeks == 3 && cl.sizes == 2, "no other call of the client");

    mpv_terminate_destroy(h);
    printf("client: %d checks, %d differ\n", checks, differ);
    return differ != 0;
}
