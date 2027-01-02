/* The contracts of equiv/Equiv/OpenSeen.lean: what the functions that open a
   stream ask of the world, in a world that goes on between calls. They are
   `openPath`, `strerrorBuf`, `fcntlGetfd`, `fcntlGetfl`, `fcntlSetfl`,
   `lseekEnd`, `streamCbLookup`, `OpensRo`, `cancelNewChild`, `cancelNew`,
   `cancelSetParent`, `configMade`, `referencesMade`, `configNetwork`,
   `configAvopts`, `logMade`, `msgSetMaxLevel`, `userPath`,
   `optionParseByteSize` and `avioOpen2`. Against the kernel, FFmpeg and
   mpv's compiled C (libmpv.a of rmpv's formal/.mpv-build).
   quiet_calls_check.c has the calls that ask the world nothing.

   Each contract says: where the state of the outside before a call is seen
   as the model's, the call answers as the model does in that state, and the
   state after it is seen as the one the model goes on to. The model's state
   (`now`) is: whether a file is there and how long it is, the place of its
   one descriptor and its flags, whether a client has registered a protocol
   and what it answers next, the options of mpv, and $HOME. `seen` asks the
   kernel, mpv and the client for the same.

   mpv's own stream_create opens a file, a URL of FFmpeg's `file:`, a
   client's URL and a part of a file (`slice://`). Each of the calls above
   that they make on the way is caught at link time and compared, with
   `seen` before it and after it. Between the opens the world goes on: the
   file comes, grows and goes, the client registers, the options and $HOME
   change. So the same call gets another answer, which the check counts.

   The model answers from its own state, by rules of its own: it opens a file
   exactly where `now` has one, and gives ENOENT else; the end of the file is
   its length; a path under `~/` is under $HOME; a byte size is digits with
   an optional `KiB`.

   The last part also checks the port's questions that the C side does not
   ask as a call (`answers_*` in StreamEquiv/OpAllSeen.lean): a read of the
   members `av_class`, `seekable` and `read_seek` of an AVIOContext leaves
   the file's place as it was. And `talloc_free` of a closed stream
   (`tallocFree` of ClosingSeen.lean) leaves the state as the close left it.

   Edges: an empty path, a path longer than the system takes, flags 0,
   descriptors that are none, errors 0 and negative, an empty and an
   unterminated number, NULL for a parent and a cancel object.

   Build and run (the include and library flags of the mpv build):
     B=/home/user/rmpv/formal/.mpv-build
     cc -std=gnu11 -O1 @$B/harness.rsp -o open_goes_on_check \
        open_goes_on_check.c $B/libmpv.a @$B/harness-link.rsp \
        -Wl,--wrap=open64,--wrap=fcntl64,--wrap=lseek64,--wrap=close \
        -Wl,--wrap=mp_strerror_buf,--wrap=mp_cancel_new \
        -Wl,--wrap=mp_cancel_set_parent,--wrap=mp_get_config_group \
        -Wl,--wrap=mp_log_new,--wrap=mp_msg_set_max_level \
        -Wl,--wrap=mp_get_user_path,--wrap=m_option_parse \
        -Wl,--wrap=mp_streamcb_lookup,--wrap=avio_open2
     ./open_goes_on_check
   It prints "open goes on: 6126 checks, 0 differ; 258 calls repeat an
   earlier one and get another answer" and exits 0. Built with -DPLANT, the
   model gives one call one answer, as the contracts of Equiv/Host.lean do:
   258 of the 6126 differ, and it exits 1. */
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#include <libavformat/avio.h>
#include <libavutil/dict.h>
#include <libavutil/error.h>
#include <mpv/client.h>
#include <mpv/stream_cb.h>

#include "common/common.h"
#include "common/msg.h"
#include "demux/demux.h"
#include "misc/thread_tools.h"
#include "options/m_config_core.h"
#include "options/m_option.h"
#include "options/path.h"
#include "player/client.h"
#include "stream/network.h"
#include "stream/stream.h"
#include "ta/ta_talloc.h"

enum {
    OPEN, GETFD, GETFL, SETFL, LSEEK_END, STRERROR, CANCEL_NEW, SET_PARENT, STREAM_OPTS, REFERENCES,
    NETWORK, AVOPTS, LOG_NEW, MAX_LEVEL, USER_PATH, PARSE, LOOKUP, CB_OPEN, AVIO_OPEN, KINDS
};
static const char *const kinds[] = {
    "open", "fcntl F_GETFD", "fcntl F_GETFL", "fcntl F_SETFL", "lseek to the end", "mp_strerror_buf",
    "mp_cancel_new", "mp_cancel_set_parent", "the options of a stream", "the option access-references",
    "the options of the network", "the options for FFmpeg", "mp_log_new", "mp_msg_set_max_level",
    "mp_get_user_path", "m_option_parse", "mp_streamcb_lookup", "the client's open", "avio_open2",
};
static long checks, differ, calls[KINDS], repeats[KINDS];

static void expect(bool ok, const char *what) {
    checks++;
    if (!ok && differ++ < 12)
        printf("differs: %s\n", what);
}

/* The model's state. */
static struct {
    bool file;
    long size;
    int fd;
    long at;
    int flags;
    bool registered;
    int answer;
    long long buffer_size;
    bool unsafe, references;
    const char *agent, *ca_file, *avopt, *home;
} now = {.fd = -1};

static char name[] = "/tmp/open_goes_on_XXXXXX";
static pthread_t user;
static bool on;
static struct mpv_global *global;
static int client_answer;

extern const struct m_sub_options stream_conf, stream_lavf_conf, mp_network_conf, demux_conf;

int __real_open64(const char *path, int flags, ...);
int __real_fcntl64(int fd, int cmd, ...);
off64_t __real_lseek64(int fd, off64_t pos, int whence);
int __real_close(int fd);
char *__real_mp_strerror_buf(char *buf, size_t size, int e);
struct mp_cancel *__real_mp_cancel_new(void *up);
void __real_mp_cancel_set_parent(struct mp_cancel *c, struct mp_cancel *up);
void *__real_mp_get_config_group(void *up, struct mpv_global *g, const struct m_sub_options *conf);
struct mp_log *__real_mp_log_new(void *up, struct mp_log *parent, const char *s);
void __real_mp_msg_set_max_level(struct mp_log *log, int level);
char *__real_mp_get_user_path(void *up, struct mpv_global *g, const char *path);
int __real_m_option_parse(struct mp_log *log, const m_option_t *opt, struct bstr n, struct bstr param, void *dst);
bool __real_mp_streamcb_lookup(struct mpv_global *g, const char *proto, void **data, mpv_stream_cb_open_ro_fn *f);
int __real_avio_open2(AVIOContext **c, const char *url, int flags, const AVIOInterruptCB *cb, AVDictionary **d);

/* The members of mpv's `struct stream_opts`, which stream.c defines; copied from there. */
struct stream_opts {
    int64_t buffer_size;
    bool load_unsafe_playlists;
};

static bool same(const char *a, const char *b) { return a && b ? !strcmp(a, b) : a == b; }

/* `sees`. The questions are asked below the caught calls, and errno is put
   back. */
static void seen(const char *who, const char *when) {
    char what[128];
    int err = errno;
    snprintf(what, sizeof what, "%s: the state %s", who, when);
    struct stat st;
    bool file = !stat(name, &st);
    expect(file == now.file && (!file || st.st_size == now.size), what);
    if (now.fd >= 0)
        expect(__real_lseek64(now.fd, 0, SEEK_CUR) == now.at && __real_fcntl64(now.fd, F_GETFL) == now.flags, what);
    void *data;
    mpv_stream_cb_open_ro_fn f;
    expect(__real_mp_streamcb_lookup(global, "goeson", &data, &f) == now.registered && client_answer == now.answer, what);
    void *up = talloc_new(NULL);
    struct stream_opts *s = __real_mp_get_config_group(up, global, &stream_conf);
    struct mp_network_opts *n = __real_mp_get_config_group(up, global, &mp_network_conf);
    struct demux_opts *x = __real_mp_get_config_group(up, global, &demux_conf);
    expect(s->buffer_size == now.buffer_size && s->load_unsafe_playlists == now.unsafe &&
           x->access_references == now.references && same(n->useragent, now.agent) &&
           same(n->tls_ca_file, now.ca_file) && same(getenv("HOME"), now.home), what);
    talloc_free(up);
    errno = err;
}

static bool mine(void) { return on && pthread_equal(pthread_self(), user); }

/* The first answer to each call, by its kind and its arguments. */
static struct { int kind; char key[200], answer[200]; } first[4096];
static int logged;

/* What the model answers to the call, where it would answer `want`. */
static const char *answer(int kind, const char *key, const char *want) {
    calls[kind]++;
    for (int i = 0; i < logged; i++) {
        if (first[i].kind != kind || strncmp(first[i].key, key, sizeof first[i].key - 1))
            continue;
        repeats[kind] += strcmp(first[i].answer, want) != 0;
#ifdef PLANT
        return first[i].answer;
#endif
        return want;
    }
    if (logged == sizeof first / sizeof *first)
        exit(2);
    first[logged].kind = kind;
    snprintf(first[logged].key, sizeof first[logged].key, "%s", key);
    snprintf(first[logged++].answer, sizeof first[0].answer, "%s", want);
    return want;
}

/* One call: its key, the model's answer and the one it got, as texts. */
static void compare(int kind, const char *key, const char *want, const char *got) {
    const char *model = answer(kind, key, want);
    if (strcmp(model, got) && differ < 12)
        printf("%s (%s): the model says %s, it is %s\n", kinds[kind], key, model, got);
    expect(!strcmp(model, got), kinds[kind]);
}

#define TEXT(var, ...) char var[200]; snprintf(var, sizeof var, __VA_ARGS__)

int __wrap_open64(const char *path, int flags, ...) {
    va_list va;
    va_start(va, flags);
    int mode = flags & O_CREAT ? va_arg(va, int) : 0;
    va_end(va);
    if (!mine())
        return __real_open64(path, flags, mode);
    seen("open", "before");
    int r = __real_open64(path, flags, mode), e = errno;
    bool file = !strcmp(path, name) && now.file;
    bool known = !strcmp(path, name) || !*path || strlen(path) >= PATH_MAX;
    TEXT(key, "%.100s %d", path, flags);
    TEXT(want, "%s", file ? "a descriptor" : strlen(path) >= PATH_MAX ? "ENAMETOOLONG" : "ENOENT");
    if (known)
        compare(OPEN, key, want, r >= 0 ? "a descriptor" : e == ENOENT ? "ENOENT" : e == ENAMETOOLONG ? "ENAMETOOLONG" : "?");
    if (r >= 0 && file) {
        now.fd = r;
        now.at = 0;
        /* Linux adds O_LARGEFILE and keeps O_CLOEXEC elsewhere. */
        now.flags = (flags & ~(O_CLOEXEC | O_CREAT | O_TRUNC)) | 0100000;
    }
    seen("open", "after");
    errno = e;
    return r;
}

int __wrap_fcntl64(int fd, int cmd, ...) {
    va_list va;
    va_start(va, cmd);
    long arg = cmd == F_SETFL ? va_arg(va, int) : 0;
    va_end(va);
    if (!mine() || (cmd != F_GETFD && cmd != F_GETFL && cmd != F_SETFL))
        return __real_fcntl64(fd, cmd, arg);
    seen("fcntl", "before");
    int r = __real_fcntl64(fd, cmd, arg);
    bool is = fd == now.fd && fd >= 0;
    TEXT(key, "%d %ld", fd, arg);
    TEXT(got, "%d", cmd == F_GETFD && r >= 0 ? 0 : r);
    TEXT(want, "%d", !is ? -1 : cmd == F_GETFL ? now.flags : 0);
    compare(cmd == F_GETFD ? GETFD : cmd == F_GETFL ? GETFL : SETFL, key, want, got);
    if (is && cmd == F_SETFL)
        now.flags = (now.flags & O_ACCMODE) | 0100000 | (arg & (O_NONBLOCK | O_APPEND));
    seen("fcntl", "after");
    return r;
}

off64_t __wrap_lseek64(int fd, off64_t pos, int whence) {
    if (!mine())
        return __real_lseek64(fd, pos, whence);
    seen("lseek", "before");
    off64_t r = __real_lseek64(fd, pos, whence);
    bool is = fd == now.fd && fd >= 0;
    if (whence == SEEK_END && pos == 0) {
        TEXT(key, "%d", fd);
        TEXT(want, "%ld", is ? now.size : -1);
        TEXT(got, "%lld", (long long)r);
        compare(LSEEK_END, key, want, got);
        now.at = is ? now.size : now.at;
    } else if (is && whence == SEEK_SET && pos >= 0) {
        now.at = pos;
    }
    seen("lseek", "after");
    return r;
}

int __wrap_close(int fd) {
    if (mine() && fd >= 0 && fd == now.fd)
        now.fd = -1;
    return __real_close(fd);
}

char *__wrap_mp_strerror_buf(char *buf, size_t size, int e) {
    if (!mine())
        return __real_mp_strerror_buf(buf, size, e);
    seen("mp_strerror_buf", "before");
    char *r = __real_mp_strerror_buf(buf, size, e);
    TEXT(key, "%d", e);
    compare(STRERROR, key, e > 0 && e < 134 ? strerror(e) : "a text that ends",
            e > 0 && e < 134 ? r : r == buf && memchr(r, 0, size) ? "a text that ends" : "none");
    seen("mp_strerror_buf", "after");
    return r;
}

struct mp_cancel *__wrap_mp_cancel_new(void *up) {
    if (!mine())
        return __real_mp_cancel_new(up);
    seen("mp_cancel_new", "before");
    struct mp_cancel *c = __real_mp_cancel_new(up);
    compare(CANCEL_NEW, "", "an object", c && !mp_cancel_test(c) ? "an object" : "none");
    seen("mp_cancel_new", "after");
    return c;
}

void __wrap_mp_cancel_set_parent(struct mp_cancel *c, struct mp_cancel *up) {
    if (mine())
        seen("mp_cancel_set_parent", "before");
    __real_mp_cancel_set_parent(c, up);
    if (mine()) {
        compare(SET_PARENT, "", "triggered as its parent is",
                mp_cancel_test(c) == (up && mp_cancel_test(up)) ? "triggered as its parent is" : "not");
        seen("mp_cancel_set_parent", "after");
    }
}

void *__wrap_mp_get_config_group(void *up, struct mpv_global *g, const struct m_sub_options *conf) {
    void *r = __real_mp_get_config_group(up, g, conf);
    if (!mine())
        return r;
    if (conf == &stream_conf) {
        struct stream_opts *o = r;
        TEXT(want, "%lld %d", now.buffer_size, now.unsafe);
        TEXT(got, "%lld %d", (long long)o->buffer_size, o->load_unsafe_playlists);
        compare(STREAM_OPTS, "", want, got);
    } else if (conf == &demux_conf) {
        TEXT(want, "%d", now.references);
        TEXT(got, "%d", ((bool *)r)[72]);
        compare(REFERENCES, "", want, got);
    } else if (conf == &mp_network_conf) {
        struct mp_network_opts *o = r;
        TEXT(want, "%s %s", now.agent ? now.agent : "-", now.ca_file ? now.ca_file : "-");
        TEXT(got, "%s %s", o->useragent ? o->useragent : "-", o->tls_ca_file ? o->tls_ca_file : "-");
        compare(NETWORK, "", want, got);
    } else if (conf == &stream_lavf_conf) {
        char **kv = *(char ***)r;
        TEXT(got, "%s", kv && kv[0] ? kv[1] : "-");
        compare(AVOPTS, "", now.avopt ? now.avopt : "-", got);
    }
    seen("mp_get_config_group", "after");
    return r;
}

struct mp_log *__wrap_mp_log_new(void *up, struct mp_log *parent, const char *s) {
    struct mp_log *r = __real_mp_log_new(up, parent, s);
    if (mine()) {
        compare(LOG_NEW, s, "a log", r ? "a log" : "none");
        seen("mp_log_new", "after");
    }
    return r;
}

void __wrap_mp_msg_set_max_level(struct mp_log *log, int level) {
    __real_mp_msg_set_max_level(log, level);
    if (mine()) {
        calls[MAX_LEVEL]++;
        seen("mp_msg_set_max_level", "after");
    }
}

char *__wrap_mp_get_user_path(void *up, struct mpv_global *g, const char *path) {
    char *r = __real_mp_get_user_path(up, g, path);
    if (mine()) {
        bool home = !strncmp(path, "~/", 2);
        TEXT(want, "%s%s%s", home ? now.home : "", home && path[2] ? "/" : "", home ? path + 2 : path);
        compare(USER_PATH, path, want, r);
        seen("mp_get_user_path", "after");
    }
    return r;
}

/* The model of a byte size: digits, and then nothing or `KiB`. Not both may
   be missing; no digits are 0. */
static long long size_of(struct bstr s) {
    long long v = 0;
    size_t i = 0;
    for (; i < s.len && s.start[i] >= '0' && s.start[i] <= '9'; i++)
        v = v * 10 + s.start[i] - '0';
    if (!s.len)
        return -1;
    return i == s.len ? v : s.len - i == 3 && !memcmp(s.start + i, "KiB", 3) ? v * 1024 : -1;
}

int __wrap_m_option_parse(struct mp_log *log, const m_option_t *opt, struct bstr n, struct bstr param, void *dst) {
    bool is = mine() && opt->type == &m_option_type_byte_size;
    if (is)
        *(int64_t *)dst = -7;
    int r = __real_m_option_parse(log, opt, n, param, dst);
    if (is) {
        TEXT(key, "%.*s", (int)param.len, (char *)param.start);
        long long v = size_of(param);
        TEXT(want, "%lld", v);
        TEXT(got, "%lld", r < 0 ? -1 : (long long)*(int64_t *)dst);
        compare(PARSE, key, want, got);
        seen("m_option_parse", "after");
    }
    return r;
}

static int64_t cb_read(void *cookie, char *buf, uint64_t n) { return 0; }
static void cb_close(void *cookie) {}

/* The client: every second of its answers is a failure. */
static int cb_open(void *data, char *uri, mpv_stream_cb_info *info) {
    seen("the client's open", "before");
    static const mpv_stream_cb_info zero;
    expect(!memcmp(info, &zero, sizeof zero), "the client gets an info of zeros");
    *info = (mpv_stream_cb_info){.read_fn = cb_read, .close_fn = cb_close, .cookie = data};
    int r = client_answer;
    TEXT(want, "%d", now.answer);
    TEXT(got, "%d", r);
    compare(CB_OPEN, uri, want, got);
    client_answer = r ? 0 : MPV_ERROR_LOADING_FAILED;
    now.answer = now.answer ? 0 : MPV_ERROR_LOADING_FAILED;
    seen("the client's open", "after");
    return r;
}

bool __wrap_mp_streamcb_lookup(struct mpv_global *g, const char *proto, void **data, mpv_stream_cb_open_ro_fn *f) {
    bool r = __real_mp_streamcb_lookup(g, proto, data, f);
    if (mine()) {
        bool want = now.registered && !strcmp(proto, "goeson");
        compare(LOOKUP, proto, want ? "the client" : "none", !r ? "none" : *f == cb_open && *data == &now ? "the client" : "another");
        seen("mp_streamcb_lookup", "after");
    }
    return r;
}

int __wrap_avio_open2(AVIOContext **c, const char *url, int flags, const AVIOInterruptCB *cb, AVDictionary **d) {
    if (!mine())
        return __real_avio_open2(c, url, flags, cb, d);
    seen("avio_open2", "before");
    /* What the options of mpv put into the dictionary. */
    AVDictionaryEntry *a = av_dict_get(*d, "user_agent", NULL, 0), *f = av_dict_get(*d, "ca_file", NULL, 0);
    char ca[200] = "";
    if (now.ca_file)
        snprintf(ca, sizeof ca, "%s/%s", now.home, now.ca_file + 2);
    expect(same(a ? a->value : NULL, now.agent) && same(f ? f->value : NULL, now.ca_file ? ca : NULL),
           "the options that FFmpeg gets");
    int r = __real_avio_open2(c, url, flags, cb, d);
    TEXT(key, "%.100s %d", url, flags);
    compare(AVIO_OPEN, key, now.file ? "a context" : "ENOENT", r >= 0 ? "a context" : r == AVERROR(ENOENT) ? "ENOENT" : "?");
    seen("avio_open2", "after");
    if (r >= 0) {
        int64_t at = avio_tell(*c);
        bool class = (*c)->av_class, seeks = (*c)->read_seek, seekable = (*c)->seekable;
        expect(class && !seeks && seekable && avio_tell(*c) == at && at == 0, "the members of the context");
        seen("the members of the context", "after");
    }
    return r;
}

/* Steps of the world that are not the calls under test. */
static void file(long size) {
    now.file = size >= 0;
    now.size = size >= 0 ? size : 0;
    unlink(name);
    if (size < 0)
        return;
    int fd = open(name, O_RDWR | O_CREAT | O_TRUNC, 0600);
    if (fd < 0 || ftruncate(fd, size))
        exit(2);
    close(fd);
}

static mpv_handle *core;

static void option(const char *key, const char *value) {
    if (mpv_set_option_string(core, key, value) < 0)
        exit(2);
}

static void home(const char *dir) {
    now.home = dir;
    setenv("HOME", dir, 1);
}

static void open_all(void) {
    char lavf[64], slice[80], bad[80];
    snprintf(lavf, sizeof lavf, "lavf://file:%s", name);
    snprintf(slice, sizeof slice, "slice://1-2KiB@%s", name);
    snprintf(bad, sizeof bad, "slice://x-2@%s", name);
    const struct { const char *url; bool works; } urls[] = {
        {name, now.file}, {lavf, now.file}, {slice, now.file}, {bad, false},
        {"goeson://x", now.registered && !now.answer}, {"goeson://x", now.registered && now.answer},
        {"nothing://x", false}, {"", false},
    };
    struct mp_cancel *c = mp_cancel_new(NULL);
    for (size_t i = 0; i < sizeof urls / sizeof *urls; i++) {
        for (int k = 0; k < 3; k++) {
            /* A client answers in turns. */
            bool client = !strncmp(urls[i].url, "goeson", 6);
            if (client && k)
                break;
            on = true;
            int flags = STREAM_ORIGIN_DIRECT | STREAM_READ | (k == 2 ? STREAM_SILENT | STREAM_LESS_NOISE : 0);
            struct stream *s = stream_create(urls[i].url, flags, k == 1 ? c : NULL, global);
            expect(!!s == urls[i].works, urls[i].url);
            free_stream(s);
            seen("free_stream", "after");
            on = false;
        }
    }
    talloc_free(c);
}

static void edges(void) {
    static char longest[PATH_MAX + 2];
    memset(longest, 'a', PATH_MAX + 1);
    on = true;
    for (int i = 0; i < 2; i++) {
        expect(open64("", O_RDONLY) < 0 && open64(longest, O_RDONLY) < 0, "paths that are none");
        int fd = open64(name, 0);
        expect(fd >= 0 == now.file, "flags 0");
        if (fd >= 0) {
            lseek64(fd, 0, SEEK_END);
            lseek64(fd, 0, SEEK_END);
            fcntl64(fd, F_SETFL, O_NONBLOCK);
            fcntl64(fd, F_GETFL);
            fcntl64(fd, F_SETFL, 0);
            fcntl64(fd, F_GETFL);
            close(fd);
        }
        static const int none[] = {-1, INT_MIN, INT_MAX};
        for (int k = 0; k < 3; k++) {
            fcntl64(none[k], F_GETFD);
            fcntl64(none[k], F_GETFL);
            fcntl64(none[k], F_SETFL, 0);
            lseek64(none[k], 0, SEEK_END);
        }
        static const int errors[] = {0, -1, 1, 2, 133, INT_MAX};
        for (int k = 0; k < 6; k++) {
            char buf[80];
            mp_strerror_buf(buf, sizeof buf, errors[k]);
        }
        static const char *const sizes[] = {"", "0", "9KiB", "KiB", "5x", "-1"};
        static const m_option_t opt = {.type = &m_option_type_byte_size};
        for (int k = 0; k < 6; k++) {
            int64_t v;
            m_option_parse(mp_null_log, &opt, bstr0("size"), bstr0(sizes[k]), &v);
        }
        static const char *const paths[] = {"", "/a", "~/", "~/b"};
        for (int k = 0; k < 4; k++)
            talloc_free(mp_get_user_path(NULL, global, paths[k]));
        struct mp_cancel *up = mp_cancel_new(NULL), *c = mp_cancel_new(NULL);
        mp_cancel_set_parent(c, NULL);
        mp_cancel_trigger(up);
        mp_cancel_set_parent(c, up);
        talloc_free(c);
        talloc_free(up);
        on = false;
        file(now.file ? -1 : 20);
        on = true;
    }
    on = false;
}

int main(void) {
    setenv("HOME", "/h1", 1);
    now.home = "/h1";
    core = mpv_create();
    if (!core || mpv_set_option_string(core, "terminal", "no") < 0 || mkstemp(name) < 0)
        return 2;
    global = mp_client_get_global(core);
    user = pthread_self();
    void *up = talloc_new(NULL);
    struct stream_opts *s = mp_get_config_group(up, global, &stream_conf);
    struct mp_network_opts *n = mp_get_config_group(up, global, &mp_network_conf);
    struct demux_opts *x = mp_get_config_group(up, global, &demux_conf);
    expect(offsetof(struct demux_opts, access_references) == 72, "the place of access_references");
    now.buffer_size = s->buffer_size;
    now.unsafe = s->load_unsafe_playlists;
    now.references = x->access_references;
    now.agent = n->useragent;
    now.ca_file = n->tls_ca_file;
    file(-1);
    open_all();
    file(0);
    open_all();
    if (mpv_stream_cb_add_ro(core, "goeson", &now, cb_open) < 0)
        return 2;
    now.registered = true;
    file(5000);
    open_all();
    option("stream-buffer-size", "4KiB");
    now.buffer_size = 4096;
    option("load-unsafe-playlists", "yes");
    now.unsafe = true;
    option("access-references", "no");
    now.references = false;
    option("user-agent", "another");
    now.agent = "another";
    option("tls-ca-file", "~/ca");
    now.ca_file = "~/ca";
    option("stream-lavf-o", "no_such=1");
    now.avopt = "1";
    open_all();
    home("/h2");
    file(7);
    open_all();
    option("stream-lavf-o", "no_such=2");
    now.avopt = "2";
    file(-1);
    open_all();
    edges();
    home("/h1");
    edges();
    unlink(name);
    long again = 0;
    for (int i = 0; i < KINDS; i++) {
        expect(calls[i] > 0, kinds[i]);
        printf("%s: %ld calls, %ld repeat an earlier one and get another answer\n", kinds[i], calls[i], repeats[i]);
        again += repeats[i];
    }
    talloc_free(up);
    printf("open goes on: %ld checks, %ld differ; %ld calls repeat an earlier one and get another answer\n",
           checks, differ, again);
    return differ != 0;
}
