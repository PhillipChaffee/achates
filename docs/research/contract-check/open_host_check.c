/* What stream_cb.c's open_cb asks of the world, by the contracts of
   equiv/Equiv/OpenHost.lean, against mpv's compiled C (libmpv.a of rmpv's
   formal/.mpv-build, the build the emitted C is checked against).

   The contracts say:
   - `streamCbLookup`: mp_streamcb_lookup finds a protocol exactly where a
     client registered it, and then leaves the client's `user_data` and open
     function in the two pointers; it writes neither the name nor the
     pointers' neighbours;
   - `OpensRo`: open_cb calls that function with the `user_data`, the URL and
     an `info` of zeros;
   - `cancelNewChild`: mp_cancel_new returns a new object, never NULL, for a
     parent talloc accepts, and writes no byte of the parent or of what
     hangs under it;
   - `cancelChildParent`, `cancelChildCb`: mp_cancel_set_parent and
     mp_cancel_set_cb return, write neither, and give the object the parent
     of the stream and the client's cancel_fn with its cookie. They return
     for a new object, whose parent may be NULL, triggered or the object
     itself, and whose cancel_fn may be NULL. What the premise `young`
     leaves out does not return: a NULL object, and a triggered one under
     itself.
   open_cb's theorem also takes that no object of the world's is named by
   NULL (`h_null`): the stream's `global` is never NULL, and its `cancel` is
   NULL exactly where the caller gave none.

   Of a stream without a cancel object open_cb leaves `priv->cancel` as
   talloc_ptrtype gave it, which is not zeroed, and nothing in mpv reads it:
   the theorem claims nothing of those 8 bytes (`anyC 48 8`), and neither
   does this check.

   The check registers scripted clients and opens their streams: one that
   opens, with a cancel object and without; one that fails with
   MPV_ERROR_LOADING_FAILED and one with another error; one that sets no
   read_fn. Then it calls the three cancel functions beside canaries.

   Build and run (the include and library flags of the mpv build):
     B=/home/user/rmpv/formal/.mpv-build
     cc -std=gnu11 -O1 @$B/harness.rsp -o open_host_check open_host_check.c \
        $B/libmpv.a @$B/harness-link.rsp
     ./open_host_check
   It prints "open host: 28 checks, 0 differ" and exits 0. Built with
   -DPLANT, two claims are wrong (the lookup's two pointers the other way round, and the cookie of
   cancel_fn the open function), 2 of the 28
   differ, and it exits 1. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#include "common/global.h"
#include "misc/thread_tools.h"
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

static int checks, differ;

static void expect(bool ok, const char *what) {
    checks++;
    if (!ok) {
        differ++;
        printf("differs: %s\n", what);
    }
}

struct client {
    int ret;
    bool no_read;
    int opens, closes, cancels;
    bool zeros;
    char uri[64];
    void *user_data, *cancel_cookie;
};

static int64_t c_read(void *cookie, char *buf, uint64_t n) { return 0; }
static int64_t c_seek(void *cookie, int64_t offset) { return 0; }
static void c_close(void *cookie) { ((struct client *)cookie)->closes++; }
static void c_cancel(void *cookie) {
    struct client *c = cookie;
    c->cancels++;
    c->cancel_cookie = cookie;
}

static int c_open(void *user_data, char *uri, mpv_stream_cb_info *info) {
    static const char zeros[sizeof *info];
    struct client *c = user_data;
    c->opens++;
    c->user_data = user_data;
    c->zeros = sizeof *info == 48 && !memcmp(info, zeros, sizeof zeros);
    snprintf(c->uri, sizeof c->uri, "%s", uri);
    info->cookie = user_data;
    info->read_fn = c->no_read ? NULL : c_read;
    info->seek_fn = c_seek;
    info->close_fn = c_close;
    info->cancel_fn = c_cancel;
    return c->ret;
}

static struct stream *open_url(struct mpv_global *g, const char *url, struct mp_cancel *cancel, int *r) {
    struct stream_open_args args = {
        .global = g,
        .cancel = cancel,
        .url = url,
        .flags = STREAM_READ | STREAM_ORIGIN_DIRECT,
        .sinfo = &stream_info_cb,
    };
    struct stream *s = NULL;
    *r = stream_create_with_args(&args, &s);
    return s;
}

static bool all(const unsigned char *p, size_t n, unsigned char c) {
    for (size_t i = 0; i < n; i++)
        if (p[i] != c)
            return false;
    return true;
}

/* `f` in a process of its own: whether it returns. */
static bool returns(void (*f)(void)) {
    fflush(stdout);
    pid_t p = fork();
    if (!p) {
        (void)!freopen("/dev/null", "w", stderr);
        alarm(5);
        f();
        _exit(0);
    }
    int s;
    return waitpid(p, &s, 0) == p && WIFEXITED(s);
}

static void null_slave(void) { mp_cancel_set_parent(NULL, mp_cancel_new(NULL)); }
static void own_parent(void) {
    struct mp_cancel *c = mp_cancel_new(NULL);
    mp_cancel_trigger(c);
    mp_cancel_set_parent(c, c);
}
static void own_parent_new(void) {
    struct mp_cancel *c = mp_cancel_new(NULL);
    mp_cancel_set_parent(c, c);
}
static void null_parent(void) { mp_cancel_set_parent(mp_cancel_new(NULL), NULL); }
static void triggered_parent(void) {
    struct mp_cancel *c = mp_cancel_new(NULL);
    mp_cancel_trigger(c);
    mp_cancel_set_parent(mp_cancel_new(NULL), c);
}
static void null_cb(void) { mp_cancel_set_cb(mp_cancel_new(NULL), NULL, NULL); }
static void null_object(void) { mp_cancel_set_cb(NULL, NULL, NULL); }

int main(void) {
    struct client good = {0}, failed = {.ret = MPV_ERROR_LOADING_FAILED}, other = {.ret = MPV_ERROR_GENERIC},
                  empty = {.no_read = true};
    mpv_handle *h = mpv_create();
    if (!h || mpv_set_option_string(h, "terminal", "no") < 0 ||
        mpv_stream_cb_add_ro(h, "ckgood", &good, c_open) < 0 ||
        mpv_stream_cb_add_ro(h, "ckfailed", &failed, c_open) < 0 ||
        mpv_stream_cb_add_ro(h, "ckother", &other, c_open) < 0 ||
        mpv_stream_cb_add_ro(h, "ckempty", &empty, c_open) < 0)
        return 2;
    struct mpv_global *g = mp_client_get_global(h);
    expect(g != NULL, "the global is not NULL");

    /* streamCbLookup */
    struct {
        uint64_t before;
        void *user_data;
        uint64_t between;
        mpv_stream_cb_open_ro_fn fn;
        uint64_t after;
    } out = {.before = 1, .between = 2, .after = 3};
    char name[] = "ckother";
    expect(mp_streamcb_lookup(g, name, &out.user_data, &out.fn), "a registered protocol is found");
#ifdef PLANT
    expect(out.user_data == (void *)c_open && (void *)out.fn == &other, "its user_data and open function");
#else
    expect(out.user_data == &other && out.fn == c_open, "its user_data and open function");
#endif
    expect(!strcmp(name, "ckother") && out.before == 1 && out.between == 2 && out.after == 3,
           "the lookup writes only the two pointers");
    expect(!mp_streamcb_lookup(g, "cknone", &out.user_data, &out.fn), "another is not");
    expect(out.before == 1 && out.between == 2 && out.after == 3, "nor writes past them");
    expect(!mp_streamcb_lookup(g, "", &out.user_data, &out.fn), "nor is the empty name");

    /* OpensRo, and what open_cb makes of each answer */
    int r;
    struct stream *s = open_url(g, "ckgood://a/b?c", NULL, &r);
    expect(s && r == STREAM_OK, "the client's stream opens");
    if (!s)
        return 2;
    expect(good.opens == 1 && good.user_data == &good, "the open function gets the user_data");
    expect(!strcmp(good.uri, "ckgood://a/b?c"), "it gets the URL");
    expect(good.zeros, "it gets an info of 48 zero bytes");
    expect(s->global == g && !s->cancel, "the stream's global, and no cancel");
    free_stream(s);
    expect(good.closes == 1, "the close");
    s = open_url(g, "ckfailed://x", NULL, &r);
    expect(!s && r == STREAM_ERROR && failed.zeros, "MPV_ERROR_LOADING_FAILED");
    s = open_url(g, "ckother://x", NULL, &r);
    expect(!s && r == STREAM_ERROR && other.zeros, "another error");
    s = open_url(g, "ckempty://x", NULL, &r);
    expect(!s && r == STREAM_ERROR && empty.zeros, "no read_fn");

    /* the cancel object of a stream that has one */
    struct mp_cancel *up = mp_cancel_new(NULL);
    s = open_url(g, "ckgood://y", up, &r);
    expect(s && s->cancel == up && ((struct priv *)s->priv)->cancel, "a cancel object of the stream's own");
    expect(good.cancels == 0, "the client's cancel_fn is not called yet");
    mp_cancel_trigger(up);
    expect(good.cancels == 1, "it is called when the stream's is triggered");
#ifdef PLANT
    expect(good.cancel_cookie == (void *)c_open, "with the client's cookie");
#else
    expect(good.cancel_cookie == &good, "with the client's cookie");
#endif
    free_stream(s);
    talloc_free(up);

    /* cancelNewChild, cancelChildParent, cancelChildCb beside canaries */
    unsigned char *tp = talloc_size(NULL, 56), *kid = talloc_size(tp, 64);
    memset(tp, 0xAA, 56);
    memset(kid, 0xBB, 64);
    struct mp_cancel *slave = mp_cancel_new(tp);
    expect(slave != NULL, "mp_cancel_new returns an object");
    expect(all(tp, 56, 0xAA) && all(kid, 64, 0xBB), "it writes no byte of the parent's");
    struct mp_cancel *master = mp_cancel_new(NULL);
    mp_cancel_set_parent(slave, master);
    expect(all(tp, 56, 0xAA) && all(kid, 64, 0xBB), "nor does mp_cancel_set_parent");
    struct client late = {0};
    mp_cancel_set_cb(slave, c_cancel, &late);
    expect(all(tp, 56, 0xAA) && all(kid, 64, 0xBB) && !late.cancels, "nor does mp_cancel_set_cb");
    talloc_free(tp);
    mp_cancel_trigger(master);
    expect(!late.cancels, "the object goes with its parent");
    talloc_free(master);

    expect(returns(null_parent) && returns(triggered_parent) && returns(own_parent_new) && returns(null_cb), "a parent or a cancel_fn may be NULL");
    expect(!returns(null_slave) && !returns(null_object), "the object may not");
    expect(!returns(own_parent), "nor may one that is triggered be its own parent");

    printf("open host: %d checks, %d differ\n", checks, differ);
    mpv_terminate_destroy(h);
    return differ != 0;
}
