/* The contracts `Equiv.Host.configStream`, `Equiv.Host.configAccessReferences`,
   `Equiv.Host.configMetaCp`, `Equiv.Host.logNew` and
   `Equiv.Host.msgSetMaxLevel` (equiv/Equiv/Host.lean), and
   `Equiv.Host.configMade`, `Equiv.Host.referencesMade`,
   `Equiv.Host.logMade` and `Equiv.Host.RingOption`
   (equiv/Equiv/MadeHost.lean) against mpv's compiled C (libmpv.a of rmpv's formal/.mpv-build, the build the emitted
   C is checked against).

   mp_get_config_group (ta_parent, global, group) returns a copy of the
   option group. The contracts say: the copy is a new talloc allocation
   whose parent is ta_parent, with no child the caller sees; it holds, at
   the offsets the emitted C reads, the values of the options the world
   holds (the ones the user set, or the defaults); a string member points
   to the option's bytes and a NUL, in an allocation that talloc_free of
   the copy ends (mpv frees it in the destructor of the option cache, by
   m_option_free; its own talloc parent is NULL, and the contract, which
   does not hold the cache, says that the copy is); no byte of the caller's objects is
   written. mp_log_new and mp_msg_set_max_level write no byte of the
   caller's objects. The contracts of MadeHost.lean also say that each of
   the three objects is one allocation under ta_parent, as large as the C
   code reads it, and that it ends with its parent. mp_log_new takes a parent
   log that is not NULL, any name, the empty one too, and a parent that logs
   nothing (mp_null_log); for a NULL parent it stops the program (mp_assert),
   which is why the contract asks for one. RingOption is no fact of
   mpv's: its table takes 4 KiB to 512 MiB for `stream-buffer-size`, and the
   theorems take 4 KiB to 16 MiB. The check shows what the table takes, and
   that the default, 128 KiB, is in the smaller range.

   The check makes two mpv handles, one with the options set and one with
   the defaults, and on each: prints the offsets the contracts name,
   compares each member with the value set, checks the talloc parent and
   that a canary allocation under the same parent is unchanged, and that
   talloc_free of the copy frees the block of `meta_cp` once and none but
   it frees that block (`free` is wrapped at link time).

   Build and run (the include and library flags of the mpv build):
     B=/home/user/rmpv/formal/.mpv-build
     cc -std=gnu11 -O1 @$B/harness.rsp -o config_check config_check.c \
        $B/libmpv.a @$B/harness-link.rsp \
        -Wl,--wrap=free
     ./config_check
   It prints, with mpv's build of formal/.mpv (libavutil 58.29.100,
   glibc 2.39) on x86-64:
     layout: stream_opts 16 (buffer_size 0, load_unsafe_playlists 8), demux_opts access_references 72, meta_cp 152
     config: 62 checks, 0 differ
   Built with -DPLANT, the check reads `load_unsafe_playlists` at byte 9
   and `access_references` at byte 73, two planted bugs, frees a copy
   other than the one it reads `meta_cp` of, a third, and makes the log under
   another parent, a fourth: 6 of the 62 differ, and the exit status
   is 1. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#include "common/global.h"
#include "common/msg.h"
#include "demux/demux.h"
#include "mpv/client.h"
#include "options/m_config.h"
#include "player/client.h"
#include "ta/ta_talloc.h"

/* stream/stream.c defines it in the .c file; copied from there. */
struct stream_opts {
    int64_t buffer_size;
    bool load_unsafe_playlists;
};
extern const struct m_sub_options stream_conf;

/* The offsets the emitted C reads (pilot/stream: `Ptr.add opts 1 72`,
   `Ptr.add opts 1 152`) and the contracts name. */
#ifdef PLANT
#define OFF_UNSAFE 9
#define OFF_ACCESS_REFERENCES 73
#else
#define OFF_UNSAFE 8
#define OFF_ACCESS_REFERENCES 72
#endif
#define OFF_BUFFER_SIZE 0
#define OFF_META_CP 152

static int checks, differ;

/* How often the block that holds the byte at `watched` was freed: ta puts
   its header, less than 128 bytes, before the bytes it hands out. */
static char *watched;
static int freed;
void __real_free(void *p);
void __wrap_free(void *p) {
    if (watched && (char *)p <= watched && watched - (char *)p < 128)
        freed++;
    __real_free(p);
}

static void expect(bool ok, const char *what) {
    checks++;
    if (!ok) {
        differ++;
        printf("differs: %s\n", what);
    }
}

static unsigned char *canary(void *parent) {
    unsigned char *c = talloc_size(parent, 256);
    memset(c, 0xAA, 256);
    return c;
}

static bool intact(const unsigned char *c) {
    for (int i = 0; i < 256; i++)
        if (c[i] != 0xAA)
            return false;
    return true;
}

static void check_one(mpv_handle *h, int64_t buffer_size, bool unsafe, bool refs,
                      const char *meta_cp) {
    struct mpv_global *global = mp_client_get_global(h);
    void *tp = talloc_new(NULL);
    unsigned char *c = canary(tp);

    /* ta keeps the parent's header in the first child of a parent only,
       and ta_get_parent returns that header: the copy, the newest child,
       is compared with a child made right after it. */
    char *o = mp_get_config_group(tp, global, &stream_conf);
    void *parent = ta_get_parent(o);
    void *probe = talloc_new(tp);
    expect(parent && parent == ta_get_parent(probe), "stream_conf: parent");
    expect(*(int64_t *)(o + OFF_BUFFER_SIZE) == buffer_size, "stream_conf: buffer_size");
    expect(*(bool *)(o + OFF_UNSAFE) == unsafe, "stream_conf: load_unsafe_playlists");

    char *d = mp_get_config_group(NULL, global, &demux_conf);
    expect(ta_get_parent(d) == NULL, "demux_conf: parent NULL");
    expect(*(bool *)(d + OFF_ACCESS_REFERENCES) == refs, "demux_conf: access_references");
    char *cp = *(char **)(d + OFF_META_CP);
    expect(cp && strcmp(cp, meta_cp) == 0, "demux_conf: meta_cp");

    /* The objects a stream keeps, made as stream_create_instance does. */
    void *st = talloc_new(NULL);
    unsigned char *c2 = canary(st);
    parent = ta_get_parent(c2);
    char *so = mp_get_config_group(st, global, &stream_conf);
    expect(so && ta_get_parent(so) == parent && ta_get_size(so) >= 16, "stream_conf: one allocation under the stream");
    char *sd = mp_get_config_group(st, global, &demux_conf);
    expect(sd && ta_get_parent(sd) == parent && ta_get_size(sd) >= 73, "demux_conf: one allocation under the stream");
#ifdef PLANT
    void *lp = tp;
#else
    void *lp = st;
#endif
    struct mp_log *log = mp_log_new(lp, global->log, "check");
    mp_msg_set_max_level(log, MSGL_WARN);
    expect(intact(c), "canary after the calls");
    expect(intact(c2), "the parent's other child after the calls");
    expect(log && ta_get_parent(log) == parent, "the log: one allocation under the stream");
    /* The copy of the options may end before the stream does. */
    watched = sd;
    talloc_free(sd);
    expect(freed == 1, "demux_conf: freed by itself");
    char *left[2] = {so, (char *)log};
    void *old = st;
    for (int i = 0; i < 2; i++) {
        /* one parent for each: `free` is watched for one block at a time */
        st = talloc_new(NULL);
        void *x = i ? (void *)mp_log_new(st, global->log, "check") : mp_get_config_group(st, global, &stream_conf);
        watched = x;
        freed = 0;
        talloc_free(st);
        expect(freed == 1, i ? "the log ends with the stream" : "stream_conf ends with the stream");
    }
    watched = NULL;
    freed = 0;
    expect(left[0] && left[1], "both are still there");
    talloc_free(old);

#ifdef PLANT
    char *other = mp_get_config_group(NULL, global, &demux_conf);
#else
    char *other = d;
#endif
    watched = cp;
    expect(freed == 0, "demux_conf: meta_cp not freed yet");
    talloc_free(other);
    expect(freed == 1, "demux_conf: meta_cp freed with the copy");
    watched = NULL;
    freed = 0;
    if (other != d)
        talloc_free(d);
    talloc_free(tp);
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

static struct mpv_global *g;
static void null_log(void) { mp_log_new(NULL, NULL, "x"); }

int main(void) {
    printf("layout: stream_opts %zu (buffer_size %zu, load_unsafe_playlists %zu), "
           "demux_opts access_references %zu, meta_cp %zu\n",
           sizeof(struct stream_opts), offsetof(struct stream_opts, buffer_size),
           offsetof(struct stream_opts, load_unsafe_playlists),
           offsetof(struct demux_opts, access_references),
           offsetof(struct demux_opts, meta_cp));

    mpv_handle *set = mpv_create();
    mpv_set_option_string(set, "stream-buffer-size", "777KiB");
    mpv_set_option_string(set, "load-unsafe-playlists", "yes");
    mpv_set_option_string(set, "access-references", "no");
    mpv_set_option_string(set, "metadata-codepage", "latin1");
    check_one(set, 777 * 1024, true, false, "latin1");
    mpv_destroy(set);

    mpv_handle *dflt = mpv_create();
    check_one(dflt, 128 * 1024, false, true, "auto");

    /* mp_log_new at the edges of its arguments */
    g = mp_client_get_global(dflt);
    static const char *const names[] = {"", "/", "!", "!stream", "a/b"};
    for (size_t i = 0; i < 2 * sizeof names / sizeof *names; i++) {
        void *st = talloc_new(NULL);
        unsigned char *c = canary(st);
        void *parent = ta_get_parent(c);
        struct mp_log *log = mp_log_new(st, i % 2 ? g->log : mp_null_log, names[i / 2]);
        expect(log && ta_get_parent(log) == parent && intact(c), "a log of any name, under any log");
        talloc_free(st);
        log = mp_log_new(NULL, i % 2 ? g->log : mp_null_log, names[i / 2]);
        expect(log && !ta_get_parent(log), "and with no parent");
        talloc_free(log);
    }
    expect(!returns(null_log), "none under a NULL log");
    char *o = mp_get_config_group(NULL, g, &stream_conf);
    expect(o && !ta_get_parent(o) && *(int64_t *)o == 128 * 1024, "stream_conf with no parent");
    talloc_free(o);
    mpv_destroy(dflt);

    /* RingOption: what the option's table takes. */
    static const struct {
        const char *size;
        bool ok;
    } sizes[] = {{"0", false}, {"4095", false}, {"4096", true}, {"16MiB", true}, {"512MiB", true}, {"513MiB", false}};
    for (size_t i = 0; i < sizeof sizes / sizeof *sizes; i++) {
        mpv_handle *h = mpv_create();
        expect((mpv_set_option_string(h, "stream-buffer-size", sizes[i].size) >= 0) == sizes[i].ok, sizes[i].size);
        mpv_destroy(h);
    }

    printf("config: %d checks, %d differ\n", checks, differ);
    return differ ? 1 : 0;
}
