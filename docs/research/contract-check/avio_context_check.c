/* What a read, a seek and the size of a context write (equiv/Equiv/Host.lean,
   `Equiv.Host.avioReadPartial`, `avioSeek` and `avioSize`, the C side's
   part): no byte but the context's own `sizeof(AVIOContext)` and, for a
   read, the bytes at the buffer that it counts. `avio_open2` leaves the
   context in the model's memory (`Equiv.Host.avioOpen2`), so a contract
   that says it stays as it was is false.

   And what `avio_close` does to the context (equiv/Equiv/AvioClose.lean,
   `Equiv.Host.avioClose`): it frees the block, once, and writes no byte of
   the program's own. The program's own `free` stands in for the C
   library's and counts the calls with the context's address, which is what
   `av_malloc` returned for it. Contexts are closed right after they are
   opened, in the middle, at the end after a read that failed, and with
   written bytes that are not flushed.

   Each file is opened as `stream_lavf.c` opens it. Before each call the
   program holds guard bytes around the buffer, an allocation of its own
   and a static object, all filled with a mark, and a copy of the context.
   Afterwards each must hold the mark, but for the bytes read. The bytes of
   the context that changed are counted; the calls together must change
   some, or the check has seen nothing.

   The struct libavformat allocates is longer than an `AVIOContext`
   (`FFIOContext`). What lies past it is private to libavformat, and no
   part of the model's block.

   A run with `-DPLANT` asks for the contracts as they were, that no byte
   of the context changes. That run must fail. One with `-DPLANT_CLOSE`
   asks for the contract of `avio_close` as it was, that the context's block
   stays; it must fail too.

   Build and run:
     cc -std=c11 -O2 -o avio_context_check avio_context_check.c \
       $(pkg-config --cflags --libs libavformat libavutil) && ./avio_context_check
     cc -std=c11 -O2 -DPLANT -o avio_context_plant avio_context_check.c \
       $(pkg-config --cflags --libs libavformat libavutil) && ! ./avio_context_plant
     cc -std=c11 -O2 -DPLANT_CLOSE -o avio_context_plant2 avio_context_check.c \
       $(pkg-config --cflags --libs libavformat libavutil) && ! ./avio_context_plant2
   It prints, with libavformat 60.16 on x86-64:
     AVIOContext of 208 bytes
     read: 57 calls changed the context, by at most 9 bytes
     seek: 14 calls changed the context, by at most 12 bytes
     size: 0 calls changed the context, by at most 0 bytes
     close: 10 contexts closed
     247 calls, 0 against the contract
   and with -DPLANT "247 calls, 71 against the contract", with -DPLANT_CLOSE
   "247 calls, 10 against the contract", and exit status 1. */
#define _GNU_SOURCE
#include <libavformat/avio.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

enum { MARK = 0xAA, PAD = 64, ASK_MAX = 70000, OWN = 4096 };

static unsigned char room[PAD + ASK_MAX + PAD];
static unsigned char fixed[OWN];
static unsigned char *heap;
static unsigned char was[sizeof(AVIOContext)];
static long calls, faults, changed[3], most[3], closes;

/* The C library's own, under the name glibc gives it. */
extern void __libc_free(void *);
static void *volatile watched;
static volatile long gone;

void free(void *p) {
    if (p && p == watched)
        gone++;
    __libc_free(p);
}

static void before(const AVIOContext *c) {
    memset(room, MARK, sizeof room);
    memset(fixed, MARK, sizeof fixed);
    memset(heap, MARK, OWN);
    memcpy(was, c, sizeof was);
}

static int marked(const unsigned char *b, size_t from, size_t to) {
    for (size_t i = from; i < to; i++)
        if (b[i] != MARK)
            return 0;
    return 1;
}

/* After a call of the kind `k` that read `n` bytes into the buffer. */
static void after(const AVIOContext *c, int k, long n) {
    long diff = 0;
    for (size_t i = 0; i < sizeof was; i++)
        diff += ((const unsigned char *)c)[i] != was[i];
    changed[k] += diff > 0;
    if (diff > most[k])
        most[k] = diff;
    int ok = marked(room, 0, PAD) && marked(room, PAD + (n > 0 ? n : 0), sizeof room) &&
             marked(fixed, 0, OWN) && marked(heap, 0, OWN);
#ifdef PLANT
    ok = ok && diff == 0;
#endif
    calls++;
    faults += !ok;
}

/* Closes the context, whose block must be freed once and nothing written. */
static void end(AVIOContext *c) {
    before(c);
    watched = c;
    gone = 0;
    avio_close(c);
    int ok = gone == 1;
#ifdef PLANT_CLOSE
    ok = gone == 0;
#endif
    watched = NULL;
    ok = ok && marked(room, 0, sizeof room) && marked(fixed, 0, OWN) && marked(heap, 0, OWN);
    closes++;
    calls++;
    faults += !ok;
}

static AVIOContext *open_or_stop(const char *url, int flags) {
    AVIOContext *c = NULL;
    if (avio_open2(&c, url, flags, NULL, NULL) < 0) {
        printf("cannot open %s\n", url);
        exit(2);
    }
    return c;
}

/* A context closed as it is opened, and one closed after one read. */
static void ends(const char *url) {
    end(open_or_stop(url, AVIO_FLAG_READ));
    AVIOContext *c = open_or_stop(url, AVIO_FLAG_READ);
    avio_read_partial(c, room + PAD, 16);
    end(c);
}

static void run(const char *url) {
    static const int asks[] = {1, 16, 4096, 32768, ASK_MAX};
    static const int64_t to[] = {0, 3, 40000, 99999, 100000, 200000, -5};
    AVIOContext *c = open_or_stop(url, AVIO_FLAG_READ);
    for (int round = 0; round < 7; round++) {
        for (int i = 0; i < 5; i++) {
            before(c);
            after(c, 0, avio_read_partial(c, room + PAD, asks[i]));
            before(c);
            avio_size(c);
            after(c, 2, 0);
        }
        before(c);
        avio_seek(c, to[round], SEEK_SET);
        after(c, 1, 0);
    }
    /* to the end, where a read is an error */
    long r;
    do {
        before(c);
        r = avio_read_partial(c, room + PAD, ASK_MAX);
        after(c, 0, r);
    } while (r > 0);
    before(c);
    after(c, 0, avio_read_partial(c, room + PAD, 16));
    end(c);
    ends(url);
}

int main(void) {
    heap = malloc(OWN);
    char path[] = "/tmp/avio_context_check_XXXXXX";
    int fd = mkstemp(path);
    if (!heap || fd < 0)
        return 2;
    for (int i = 0; i < 100000; i++) {
        unsigned char b = i * 7;
        if (write(fd, &b, 1) != 1)
            return 2;
    }
    close(fd);
    char url[2][64];
    snprintf(url[0], sizeof url[0], "file:%s", path);
    snprintf(url[1], sizeof url[1], "cache:%s", path);
    run(url[0]);
    run(url[1]);
    run("data:text/plain,0123456789");
    /* written to and not flushed */
    AVIOContext *w = open_or_stop(url[0], AVIO_FLAG_WRITE);
    avio_write(w, heap, 100);
    end(w);
    unlink(path);

    static const char *const names[] = {"read", "seek", "size"};
    printf("AVIOContext of %zu bytes\n", sizeof(AVIOContext));
    for (int k = 0; k < 3; k++)
        printf("%s: %ld calls changed the context, by at most %ld bytes\n", names[k], changed[k], most[k]);
    printf("close: %ld contexts closed\n", closes);
    printf("%ld calls, %ld against the contract\n", calls, faults);
    if (sizeof(AVIOContext) != 208 || !changed[0] || !changed[1])
        return 2;
    return faults ? 1 : 0;
}
