/* The contract `Equiv.Host.avioSeekTime` and the relation `Equiv.ProtocolAt`
   (equiv/Equiv/AvioSeek.lean; src/equiv/links_net.rs, `avio_seek_time`, and
   src/equiv/sides/whole/lavf.rs), checked against the system's libavformat.

   The contract, in plain words: `avio_seek_time (s, stream, timestamp,
   flags)` returns what the world returns, and of the program's memory it
   writes the 208 bytes of the `AVIOContext` only. The program's memory is
   what mpv's own code allocates, and the contexts.

   The relation, in plain words: from a context mpv opened, the name of its
   protocol is reached by the pointers that `control` of stream_lavf.c
   follows, and the two calls on the way write nothing. `av_class` is the
   context's first 8 bytes, `child_next` the 8 bytes at 56 of the class,
   the child's class its first 8 bytes, `item_name` the 8 bytes at 8 of
   that; `read_seek` is the 8 bytes at 136 of the context. Any of the
   pointers may be NULL, and then there is no name.

   Their one caller in stream/ is `control`, for STREAM_CTRL_AVSEEK and
   STREAM_CTRL_HAS_AVSEEK.

   The check: 2000 seeks on contexts whose `read_seek` is a function of
   this program, that returns a random 64-bit number or an error, and on
   contexts without one, for which the answer is AVERROR(ENOSYS); and the
   name, by those offsets, of 5 protocols the library can open without a
   network, each opened as `open_f` opens it (avio_open2).

   Build and run, from the achates repository:
     cc -std=c11 -O2 -D_GNU_SOURCE -o avio_seek_check \
       docs/research/contract-check/avio_seek_check.c -lavformat -lavutil
     ./avio_seek_check
   It exits with 0 when nothing differs. Built with -DPLANT=1, a planted
   bug, it takes the class's name for the item's; with -DPLANT=2 the seek
   stores its result in the program's memory; with -DPLANT=3 the result
   goes through an int. Each exits with 1.

   Run on 2026-12-26: 2000 seeks and 5 protocols, 0 differ; 5 differ with
   PLANT=1, 1995 with PLANT=2, 1000 with PLANT=3. */
#include <libavformat/avformat.h>
#include <libavutil/mem.h>
#include <libavutil/opt.h>

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

_Static_assert(sizeof(AVIOContext) == 208, "the context's bytes");
_Static_assert(offsetof(AVIOContext, av_class) == 0, "av_class");
_Static_assert(offsetof(AVIOContext, read_seek) == 136, "read_seek");
_Static_assert(offsetof(AVClass, item_name) == 8, "item_name");
_Static_assert(offsetof(AVClass, child_next) == 56, "child_next");

enum { BLOCKS = 16, SEEKS = 2000 };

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
static void bad(const char *what)
{
    if (differ++ < 5)
        printf("  %s\n", what);
}

/* The world of the seeks: what the next one is asked and what it answers. */
static struct { int stream, flags, asked; int64_t at, answer; } world;

static int64_t world_seek(void *opaque, int stream, int64_t at, int flags)
{
    world.asked++;
    if (stream != world.stream || at != world.at || flags != world.flags)
        bad("the world was asked for another seek");
    return world.answer;
}

static int64_t nowhere(void *opaque, int64_t offset, int whence)
{
    return 0;
}

static int64_t random64(void)
{
    return (int64_t)((uint64_t)rand() << 42 ^ (uint64_t)rand() << 21 ^ rand());
}

static void seeks(void)
{
    for (int k = 0; k < SEEKS; k++) {
        AVIOContext *s = avio_alloc_context(av_malloc(512), 512, 0, NULL, NULL, NULL, nowhere);
        int has = k % 4 != 0;
        if (has)
            s->read_seek = world_seek;
        world.stream = rand() % 5 - 1;
        world.flags = rand() % 16;
        world.at = random64();
        world.answer = k % 3 ? random64() & INT64_MAX : AVERROR(rand() % 100 + 1);
        world.asked = 0;
        int64_t want = has ? world.answer : AVERROR(ENOSYS);
        snapshot();
        int64_t r = avio_seek_time(s, world.stream, world.at, world.flags);
#if defined(PLANT) && PLANT == 2
        memcpy(block[0], &r, size_of[0] < 8 ? size_of[0] : 8);
#endif
#if defined(PLANT) && PLANT == 3
        r = (int)r;
#endif
        if (r != want)
            bad("another result");
        if (world.asked != has)
            bad("the world was not asked once");
        if (stray())
            bad("avio_seek_time wrote the program's memory");
        av_free(s->buffer);
        avio_context_free(&s);
    }
}

static void *at(const void *p, size_t n)
{
    void *q;
    memcpy(&q, (const uint8_t *)p + n, sizeof(q));
    return q;
}

static const char *protocol(const AVIOContext *s)
{
    void *cls = at(s, 0);
    void *(*next)(void *, void *) = cls ? at(cls, 56) : NULL;
    if (!next)
        return NULL;
    void *child = next((void *)s, NULL);
    void *cl = child ? at(child, 0) : NULL;
    const char *(*item)(void *) = cl ? at(cl, 8) : NULL;
#if defined(PLANT) && PLANT == 1
    if (cl)
        return at(cl, 0);
#endif
    return item ? item(child) : NULL;
}

static int names(void)
{
    char path[] = "/tmp/avio-seek-check-XXXXXX", url[128], sub[160];
    int fd = mkstemp(path), n = 0;
    if (fd < 0 || write(fd, "0123456789", 10) != 10)
        return 0;
    close(fd);
    snprintf(url, sizeof(url), "file:%s", path);
    snprintf(sub, sizeof(sub), "subfile,,start,2,end,8,,:%s", path);
    struct { const char *url, *name; int flags; } each[] = {
        {url, "file", AVIO_FLAG_READ},
        {path, "file", AVIO_FLAG_READ},
        {"pipe:0", "pipe", AVIO_FLAG_READ},
        {"data:text/plain,abc", "data", AVIO_FLAG_READ},
        {sub, "subfile", AVIO_FLAG_READ},
    };
    for (size_t i = 0; i < sizeof(each) / sizeof(each[0]); i++) {
        AVIOContext *s = NULL, before;
        if (avio_open2(&s, each[i].url, each[i].flags, NULL, NULL) < 0)
            continue;
        n++;
        snapshot();
        before = *s;
        const char *name = protocol(s);
        if (!name || strcmp(name, each[i].name))
            bad("another name of the protocol");
        if (stray() || memcmp(&before, s, sizeof(before)))
            bad("the calls for the name wrote memory");
        if (at(s, 136) != (void *)s->read_seek)
            bad("read_seek is elsewhere");
        avio_close(s);
    }
    unlink(path);
    AVIOContext *s = avio_alloc_context(NULL, 0, 0, NULL, NULL, NULL, NULL);
    if (protocol(s))
        bad("a name where there is no class");
    avio_context_free(&s);
    return n;
}

int main(void)
{
    srand(1);
    for (int i = 0; i < BLOCKS; i++) {
        size_of[i] = 1 + rand() % 5000;
        block[i] = malloc(size_of[i]);
        copy[i] = malloc(size_of[i]);
        for (size_t j = 0; j < size_of[i]; j++)
            block[i][j] = rand();
    }
    seeks();
    int n = names();
    if (n < 5)
        bad("a protocol did not open");
    printf("avio_seek_time: %d seeks, %d protocols, %d differ\n", SEEKS, n, differ);
    return differ != 0;
}
