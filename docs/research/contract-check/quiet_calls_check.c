/* The contracts of equiv/Equiv/QuietSeen.lean: functions of libc, FFmpeg
   and mpv's ta that work on their arguments alone, in a world that goes on
   between calls. Each contract is the one of the same name without `Seen`,
   which has a check of its own, and one thing more, which this file checks:
   what the world was seen as before the call, it is seen as after.

   The functions are `strncasecmp`, `strcasecmp`, `strstr`, `strtoll`,
   `av_log2`, `memrchr`, `snprintf` of a `long long`,
   `ta_talloc_asprintf_append`, `ta_talloc_asprintf_append_buffer`,
   `ta_asprintf`, `av_dict_get`, `av_dict_set`, `av_dict_free`, `av_free`,
   `av_aes_ctr_alloc` and `av_aes_ctr_init`; and, from OpenSeen.lean,
   `__errno_location`, `mp_cancel_set_parent` and `mp_cancel_set_cb`.

   `seen` is what the theorems' worlds are made of: the place in a file, its
   bytes and its flags, the place in a file that FFmpeg reads, whether a
   cancel object is triggered, errno, and the environment. The functions run
   in 6 such worlds, one after another: at the start of the file, in its
   middle, at its end, after the file grew, after the cancel came, and with
   another environment. In each world the answer is also compared with the
   one of the first world: a quiet function answers by its arguments alone,
   so the pairs of calls here are the same call in another world.

   The arguments are at the edges too: empty texts, lengths of 0, NULL for
   the functions that take it, numbers at both ends of their type.

   Build and run (the include and library flags of the mpv build):
     B=/home/user/rmpv/formal/.mpv-build
     cc -std=gnu11 -O1 -fno-builtin @$B/harness.rsp -o quiet_calls_check \
        quiet_calls_check.c $B/libmpv.a @$B/harness-link.rsp
     ./quiet_calls_check
   It prints "quiet calls: 186 checks, 0 differ; 90 calls in 6 worlds" and
   exits 0.
   Built with -DPLANT, `strstr` also reads a byte of the file, as a function
   that is not quiet would: in the 2 worlds whose file has a byte left that
   moves the place, 2 of the 186 differ, and it exits 1. */
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/stat.h>
#include <unistd.h>

#include <libavformat/avio.h>
#include <libavutil/aes_ctr.h>
#include <libavutil/common.h>
#include <libavutil/dict.h>
#include <libavutil/mem.h>

#include "misc/thread_tools.h"
#include "ta/ta_talloc.h"

static long checks, differ, calls;

static void expect(bool ok, const char *who, const char *what) {
    checks++;
    if (!ok && differ++ < 10)
        printf("differs: %s: %s\n", who, what);
}

/* The world. */
static int fd;
static AVIOContext *context;
static struct mp_cancel *cancel;

struct seen {
    off_t at, size;
    int flags, err;
    int64_t place;
    bool cancelled;
    char env[16];
    unsigned char bytes[64];
};

/* `sees`: the kernel, FFmpeg and mpv are asked, and errno is put back. */
static struct seen look(void) {
    struct seen s;
    memset(&s, 0, sizeof s);
    s.err = errno;
    struct stat st;
    if (fstat(fd, &st))
        exit(2);
    s.size = st.st_size;
    s.at = lseek(fd, 0, SEEK_CUR);
    s.flags = fcntl(fd, F_GETFL);
    s.place = avio_tell(context);
    s.cancelled = mp_cancel_test(cancel);
    const char *e = getenv("QUIET_CALLS");
    snprintf(s.env, sizeof s.env, "%s", e ? e : "(none)");
    if (pread(fd, s.bytes, sizeof s.bytes, 0) < 0)
        exit(2);
    errno = s.err;
    return s;
}

/* What a call answered, as bytes. */
struct answer {
    size_t n;
    unsigned char bytes[256];
};

static void put(struct answer *a, const void *p, size_t n) {
    if (a->n + n > sizeof a->bytes)
        exit(2);
    memcpy(a->bytes + a->n, p, n);
    a->n += n;
}

static void put_num(struct answer *a, long long v) { put(a, &v, sizeof v); }
static void put_text(struct answer *a, const char *s) { put(a, s ? s : "(null)", strlen(s ? s : "(null)") + 1); }

static const char *const texts[] = {"", "a", "A://b", "a://B", "http://x/\xC3\xA9", "://", "17q", "-9223372036854775809"};
enum { TEXTS = sizeof texts / sizeof *texts };

static int sign(int v) { return (v > 0) - (v < 0); }

static void q_strncasecmp(struct answer *a) {
    for (int i = 0; i < TEXTS; i++)
        for (size_t n = 0; n < 4; n++)
            put_num(a, sign(strncasecmp(texts[i], texts[2], n)));
}

static void q_strcasecmp(struct answer *a) {
    for (int i = 0; i < TEXTS; i++)
        put_num(a, sign(strcasecmp(texts[i], texts[3])));
}

static void q_strstr(struct answer *a) {
    for (int i = 0; i < TEXTS; i++) {
        const char *r = strstr(texts[i], "://");
        put_num(a, r ? r - texts[i] : -1);
    }
#ifdef PLANT
    char b;
    if (read(fd, &b, 1) < 0)
        exit(2);
#endif
}

static void q_strtoll(struct answer *a) {
    for (int i = 0; i < TEXTS; i++) {
        char *end;
        put_num(a, strtoll(texts[i], &end, 10));
        put_num(a, end - texts[i]);
    }
}

static void q_av_log2(struct answer *a) {
    static const unsigned v[] = {0, 1, 2, 255, 256, INT_MAX, UINT_MAX};
    for (size_t i = 0; i < sizeof v / sizeof *v; i++)
        put_num(a, av_log2(v[i]));
}

static void q_memrchr(struct answer *a) {
    for (int i = 0; i < TEXTS; i++)
        for (size_t n = 0; n <= strlen(texts[i]) && n < 4; n++) {
            const char *r = memrchr(texts[i], 'a', n);
            put_num(a, r ? r - texts[i] : -1);
        }
}

static void q_snprintf(struct answer *a) {
    static const long long v[] = {0, -1, LLONG_MIN, LLONG_MAX};
    for (int i = 0; i < 4; i++)
        for (size_t n = 0; n < 31; n += 10) {
            char b[32];
            memset(b, 0x55, sizeof b);
            put_num(a, snprintf(b, n, "%lld", v[i]));
            a->n -= sizeof(long long) - 1;
            put(a, b, 4);
        }
}

static void q_append(struct answer *a) {
    char *s = talloc_strdup(NULL, "x");
    s = ta_talloc_asprintf_append(s, "%s", "");
    s = ta_talloc_asprintf_append(s, "%.*s:%s", 2, "abc", "d");
    put_text(a, s);
    talloc_free(s);
    s = ta_talloc_asprintf_append(NULL, "%s", "e");
    put_text(a, s);
    talloc_free(s);
}

static void q_append_buffer(struct answer *a) {
    char *s = talloc_strdup(NULL, "x");
    s = ta_talloc_asprintf_append_buffer(s, "%s", "");
    s = ta_talloc_asprintf_append_buffer(s, "%.*s:%s", 0, "abc", "d");
    put_text(a, s);
    talloc_free(s);
}

static void q_asprintf(struct answer *a) {
    void *up = talloc_new(NULL);
    put_text(a, ta_asprintf(up, "%s", ""));
    put_text(a, ta_asprintf(up, "%.*s%s", 1, "abc", "d"));
    talloc_free(up);
}

static void q_dict(struct answer *a) {
    AVDictionary *d = NULL;
    put_num(a, av_dict_set(&d, "user_agent", "", 0));
    put_num(a, av_dict_set(&d, "Headers", "X: 1\r\n", 0));
    put_num(a, av_dict_set(&d, "headers", "Y: 2\r\n", 0));
    put_num(a, av_dict_set(&d, "no", NULL, 0));
    AVDictionaryEntry *t = NULL;
    while ((t = av_dict_get(d, "", t, AV_DICT_IGNORE_SUFFIX))) {
        put_text(a, t->key);
        put_text(a, t->value);
    }
    put_num(a, av_dict_get(NULL, "x", NULL, 0) != NULL);
    av_dict_free(&d);
    put_num(a, d != NULL);
    av_dict_free(&d);
}

static void q_av_free(struct answer *a) {
    av_free(NULL);
    av_free(av_strdup(""));
    av_free(av_malloc(64));
    put_num(a, 0);
}

static void q_aes(struct answer *a) {
    static const unsigned char key[16] = {1, 2, 3}, zero[32];
    unsigned char out[32];
    struct AVAESCTR *c = av_aes_ctr_alloc();
    put_num(a, c != NULL);
    put_num(a, av_aes_ctr_init(c, key));
    av_aes_ctr_set_full_iv(c, zero);
    av_aes_ctr_crypt(c, out, zero, sizeof out);
    put(a, out, sizeof out);
    av_aes_ctr_free(c);
}

static void q_errno(struct answer *a) { put_num(a, *__errno_location()); }

static void on_cancel(void *p) { ++*(int *)p; }

static void q_cancel(struct answer *a) {
    int asked = 0;
    struct mp_cancel *c = mp_cancel_new(NULL), *up = mp_cancel_new(NULL);
    mp_cancel_set_parent(c, NULL);
    mp_cancel_set_parent(c, up);
    mp_cancel_set_cb(c, NULL, NULL);
    mp_cancel_set_cb(c, on_cancel, &asked);
    put_num(a, mp_cancel_test(c));
    mp_cancel_trigger(up);
    put_num(a, mp_cancel_test(c));
    put_num(a, asked);
    talloc_free(c);
    talloc_free(up);
}

static const struct { const char *name; void (*f)(struct answer *); } quiet[] = {
    {"strncasecmp", q_strncasecmp}, {"strcasecmp", q_strcasecmp}, {"strstr", q_strstr},
    {"strtoll", q_strtoll}, {"av_log2", q_av_log2}, {"memrchr", q_memrchr}, {"snprintf", q_snprintf},
    {"ta_talloc_asprintf_append", q_append}, {"ta_talloc_asprintf_append_buffer", q_append_buffer},
    {"ta_asprintf", q_asprintf}, {"av_dict_*", q_dict}, {"av_free", q_av_free}, {"av_aes_ctr_*", q_aes},
    {"__errno_location", q_errno}, {"mp_cancel_set_parent, mp_cancel_set_cb", q_cancel},
};
enum { QUIET = sizeof quiet / sizeof *quiet, WORLDS = 6 };

/* The world goes on, in steps that are not the calls under test. */
static void go_on(int w) {
    bool ok = true;
    switch (w) {
    case 1: ok = lseek(fd, 50, SEEK_SET) == 50 && avio_seek(context, 7, SEEK_SET) == 7; break;
    case 2: ok = lseek(fd, 0, SEEK_END) == 100 && avio_seek(context, 100, SEEK_SET) == 100; break;
    case 3: ok = write(fd, "more", 4) == 4; break;
    case 4: mp_cancel_trigger(cancel); break;
    case 5: ok = !setenv("QUIET_CALLS", "b", 1) && !fcntl(fd, F_SETFL, O_NONBLOCK); break;
    }
    if (!ok)
        exit(2);
}

int main(void) {
    char name[] = "/tmp/quiet_calls_XXXXXX", url[64];
    fd = mkstemp(name);
    for (int i = 0; i < 100; i++) {
        unsigned char b = i;
        if (fd < 0 || write(fd, &b, 1) != 1)
            return 2;
    }
    lseek(fd, 0, SEEK_SET);
    snprintf(url, sizeof url, "file:%s", name);
    if (avio_open2(&context, url, AVIO_FLAG_READ, NULL, NULL) < 0)
        return 2;
    cancel = mp_cancel_new(NULL);
    static struct answer first[QUIET];
    for (int w = 0; w < WORLDS; w++) {
        struct seen old = look();
        go_on(w);
        struct seen now = look();
        expect(!w || memcmp(&old, &now, sizeof now), "the world", "it goes on");
        for (int i = 0; i < QUIET; i++) {
            struct answer a = {0};
            errno = 0;
            struct seen before = look();
            quiet[i].f(&a);
            calls++;
            struct seen after = look();
            /* errno is libc's own memory: strtoll writes it. */
            after.err = before.err;
            expect(!memcmp(&before, &after, sizeof after), quiet[i].name, "what the world is seen as");
            if (!w)
                first[i] = a;
            expect(a.n == first[i].n && !memcmp(a.bytes, first[i].bytes, a.n), quiet[i].name, "its answer in another world");
        }
    }
    avio_close(context);
    talloc_free(cancel);
    unlink(name);
    printf("quiet calls: %ld checks, %ld differ; %ld calls in %d worlds\n", checks, differ, calls, WORLDS);
    return differ != 0;
}
