/* The contract `Equiv.Host.avioOpen2` and what `Equiv.Host.AvioAnswers`
   says of an open context (equiv/Equiv/AvioOpen.lean; src/equiv/links_net.rs,
   `avio_open2`), checked against the system's libavformat.

   The contract, in plain words: `avio_open2 (&s, url, flags, &cb, &dict)`
   returns what the world returns. Where that is 0 or more, `s` is a pointer
   to a context of libavformat's own, whose `av_class` is the 8 bytes at 0
   and whose `seekable` is the `int` at 144; where not, there is none. `dict`
   is a dictionary again, of the options no part of libavformat took. The
   callback is called with its `opaque` and nothing else. Of the program's
   memory the call writes the pointers `s` and `dict` only.

   What stays, in plain words: `av_class` and `seekable` of an open context
   are what they were when it was opened, whatever `av_opt_get`, `av_log`
   and the calls on the dictionary do in between.

   Their one caller in stream/ is `open_f` of stream_lavf.c.

   The check opens 12 kinds of URL 20 times each: a file, a path, a file to
   write, a pipe, inline data, a part of a file, and from a small HTTP server
   of this program a page with and without ranges; and four that cannot be
   opened: a page and a file that are not there, a protocol that does not
   exist, and a page with a callback that stops it. Each has the options
   `open_f` gives (`user_agent`, `headers`, ..) and one that no part of
   libavformat has.

   Build and run, from the achates repository:
     cc -std=c11 -O2 -D_GNU_SOURCE -o avio_open_check \
       docs/research/contract-check/avio_open_check.c -lavformat -lavutil -lpthread
     ./avio_open_check
   It exits with 0 when nothing differs. Built with -DPLANT=1, a planted
   bug, it reads `seekable` 4 bytes later; with -DPLANT=2 the callback
   writes the program's memory; with -DPLANT=3 a context forgets `seekable`
   after `av_opt_get`; with -DPLANT=4 it takes every option for used. Each
   exits with 1.

   Run on 2026-12-27 with libavformat 60.16.100: 240 opens, 160 opened, 60
   requests with the options, 0 differ; 120 differ with PLANT=1, 120 with
   PLANT=2, 160 with PLANT=3, 160 with PLANT=4. */
#include <libavformat/avformat.h>
#include <libavutil/mem.h>
#include <libavutil/opt.h>

#include <arpa/inet.h>
#include <pthread.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

_Static_assert(offsetof(AVIOContext, av_class) == 0, "av_class");
_Static_assert(offsetof(AVIOContext, seekable) == 144, "seekable");
_Static_assert(offsetof(AVIOInterruptCB, callback) == 0, "callback");
_Static_assert(offsetof(AVIOInterruptCB, opaque) == 8, "opaque");

enum { BLOCKS = 16, ROUNDS = 20 };

static uint8_t *block[BLOCKS], *copy[BLOCKS];
static size_t size_of[BLOCKS];

static void snapshot(void)
{
    for (int i = 0; i < BLOCKS; i++)
        memcpy(copy[i], block[i], size_of[i]);
}

static int stray(void)
{
    for (int i = 0; i < BLOCKS; i++)
        if (memcmp(copy[i], block[i], size_of[i]))
            return 1;
    return 0;
}

static int differ;
static void bad(const char *kind, const char *what)
{
    if (differ++ < 5)
        printf("  %s: %s\n", kind, what);
}

/* The server: /ranges and /none answer with and without ranges, any other
   page is not there. `seen` counts the requests that had the options. */
static int listener, seen;

static void *serve(void *arg)
{
    (void)arg;
    for (;;) {
        int fd = accept(listener, NULL, NULL);
        if (fd < 0)
            return NULL;
        char rq[4096];
        size_t n = 0;
        rq[0] = 0;
        while (n < sizeof(rq) - 1 && !strstr(rq, "\r\n\r\n")) {
            ssize_t r = read(fd, rq + n, sizeof(rq) - 1 - n);
            if (r <= 0)
                break;
            n += r;
            rq[n] = 0;
        }
        if (strstr(rq, "User-Agent: the agent\r\n") && strstr(rq, "X-One: 1\r\n"))
            __atomic_add_fetch(&seen, 1, __ATOMIC_SEQ_CST);
        const char *a = strstr(rq, " /ranges ")
            ? "HTTP/1.1 206 Partial Content\r\nAccept-Ranges: bytes\r\n"
              "Content-Range: bytes 0-9/10\r\nContent-Length: 10\r\nConnection: close\r\n\r\n0123456789"
            : strstr(rq, " /none ")
            ? "HTTP/1.1 200 OK\r\nConnection: close\r\n\r\n0123456789"
            : "HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n";
        if (send(fd, a, strlen(a), MSG_NOSIGNAL) < 0)
            bad("server", "no answer");
        close(fd);
    }
}

/* The callback: its `opaque`, how often it was asked, and its answer. */
static struct { void *opaque; int asked, stop; } world;

static int interrupt(void *opaque)
{
    if (opaque != world.opaque)
        bad("callback", "another opaque");
    __atomic_add_fetch(&world.asked, 1, __ATOMIC_SEQ_CST);
#if defined(PLANT) && PLANT == 2
    block[2][0] ^= 1;
#endif
    return world.stop;
}

static const char *const options[][2] = {
    {"user_agent", "the agent"},
    {"headers", "X-One: 1\r\n"},
    {"reconnect_delay_max", "7"},
    {"no_such_option", "x"},
};
enum { OPTIONS = sizeof(options) / sizeof(options[0]) };

/* The options left: entries that were given, the unknown one among them. */
static void left(const char *kind, AVDictionary *d, int http)
{
    AVDictionaryEntry *t = NULL;
    int n = 0, unknown = 0;
    while ((t = av_dict_get(d, "", t, AV_DICT_IGNORE_SUFFIX))) {
        int found = 0;
        for (int i = 0; i < OPTIONS; i++)
            found |= !strcmp(t->key, options[i][0]) && !strcmp(t->value, options[i][1]);
        if (!found)
            bad(kind, "an option that was not given is left");
        unknown |= !strcmp(t->key, "no_such_option");
        n++;
    }
#if defined(PLANT) && PLANT == 4
    n = 0;
#endif
    if (!unknown || n != (http ? 1 : OPTIONS))
        bad(kind, "other options are left");
}

struct url { const char *kind, *url; int flags, opens, http, seekable, stop; };

static int one(const struct url *u, void *opaque)
{
    AVIOContext **pp = malloc(sizeof(*pp));
    AVDictionary **dp = malloc(sizeof(*dp));
    AVIOInterruptCB *cb = malloc(sizeof(*cb)), cb0 = {interrupt, opaque};
    *pp = NULL;
    *dp = NULL;
    *cb = cb0;
    world.opaque = opaque;
    world.stop = u->stop;
    for (int i = 0; i < OPTIONS; i++)
        av_dict_set(dp, options[i][0], options[i][1], 0);
    snapshot();
    int r = avio_open2(pp, u->url, u->flags, cb, dp);
    if (stray() || memcmp(cb, &cb0, sizeof(cb0)))
        bad(u->kind, "avio_open2 wrote the program's memory");
    if ((r >= 0) != u->opens)
        bad(u->kind, "opened, or not, against the plan");
    AVIOContext *s = *pp;
    if ((r >= 0) != (s != NULL))
        bad(u->kind, "the context does not go with the result");
    if (s) {
        const void *cls, *cls2;
        int seekable, seekable2;
#if defined(PLANT) && PLANT == 1
        enum { AT = 148 };
#else
        enum { AT = 144 };
#endif
        memcpy(&cls, s, sizeof(cls));
        memcpy(&seekable, (uint8_t *)s + AT, sizeof(seekable));
        if (!cls || cls != s->av_class || seekable != u->seekable)
            bad(u->kind, "another av_class or seekable");
        left(u->kind, *dp, u->http);
        uint8_t *text = NULL;
        av_opt_get(s, "mime_type", AV_OPT_SEARCH_CHILDREN, &text);
        av_free(text);
        text = NULL;
        av_opt_get(s, "location", AV_OPT_SEARCH_CHILDREN, &text);
        av_free(text);
        av_log(NULL, AV_LOG_DEBUG, "%s", u->url);
#if defined(PLANT) && PLANT == 3
        s->seekable = -1;
#endif
        av_dict_free(dp);
        memcpy(&cls2, s, sizeof(cls2));
        memcpy(&seekable2, (uint8_t *)s + AT, sizeof(seekable2));
        if (cls2 != cls || seekable2 != seekable)
            bad(u->kind, "av_class or seekable changed while the context is open");
        if (stray())
            bad(u->kind, "the calls after avio_open2 wrote the program's memory");
        avio_close(s);
    }
    av_dict_free(dp);
    free(pp);
    free(dp);
    free(cb);
    return r >= 0;
}

int main(void)
{
    srand(1);
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 0; i < BLOCKS; i++) {
        size_of[i] = 1 + rand() % 5000;
        block[i] = malloc(size_of[i]);
        copy[i] = malloc(size_of[i]);
        for (size_t j = 0; j < size_of[i]; j++)
            block[i][j] = rand();
    }
    struct sockaddr_in at = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    socklen_t len = sizeof(at);
    listener = socket(AF_INET, SOCK_STREAM, 0);
    pthread_t t;
    if (listener < 0 || bind(listener, (void *)&at, sizeof(at)) || listen(listener, 8) ||
        getsockname(listener, (void *)&at, &len) || pthread_create(&t, NULL, serve, NULL)) {
        printf("no server\n");
        return 2;
    }
    unsetenv("http_proxy");
    char path[] = "/tmp/avio-open-check-XXXXXX", file[128], sub[160], url[4][64];
    int fd = mkstemp(path);
    if (fd < 0 || write(fd, "0123456789", 10) != 10)
        return 2;
    close(fd);
    snprintf(file, sizeof(file), "file:%s", path);
    snprintf(sub, sizeof(sub), "subfile,,start,2,end,8,,:%s", path);
    const char *page[] = {"ranges", "none", "gone", "ranges"};
    for (int i = 0; i < 4; i++)
        snprintf(url[i], sizeof(url[i]), "http://127.0.0.1:%d/%s", ntohs(at.sin_port), page[i]);
    const struct url urls[] = {
        {"file", file, AVIO_FLAG_READ, 1, 0, 1, 0},
        {"path", path, AVIO_FLAG_READ, 1, 0, 1, 0},
        {"file to write", file, AVIO_FLAG_WRITE, 1, 0, 1, 0},
        {"pipe", "pipe:0", AVIO_FLAG_READ, 1, 0, 0, 0},
        {"data", "data:text/plain,abc", AVIO_FLAG_READ, 1, 0, 1, 0},
        {"subfile", sub, AVIO_FLAG_READ, 1, 0, 1, 0},
        {"ranges", url[0], AVIO_FLAG_READ, 1, 1, 1, 0},
        {"no ranges", url[1], AVIO_FLAG_READ, 1, 1, 0, 0},
        {"no page", url[2], AVIO_FLAG_READ, 0, 1, 0, 0},
        {"no file", "file:/no/such/file", AVIO_FLAG_READ, 0, 0, 0, 0},
        {"no protocol", "nosuch://x", AVIO_FLAG_READ, 0, 0, 0, 0},
        {"stopped", url[3], AVIO_FLAG_READ, 0, 1, 0, 1},
    };
    int opens = 0, opened = 0, fetched = 0;
    for (int k = 0; k < ROUNDS; k++)
        for (size_t i = 0; i < sizeof(urls) / sizeof(urls[0]); i++) {
            opens++;
            opened += one(&urls[i], block[1]);
            fetched += urls[i].http && !urls[i].stop;
        }
    if (seen != fetched)
        bad("server", "a request without the options");
    if (!world.asked)
        bad("callback", "never asked");
    unlink(path);
    printf("avio_open2: %d opens, %d opened, %d requests with the options, %d differ\n", opens, opened,
           seen, differ);
    return differ != 0;
}
