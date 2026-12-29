/* What the reads of the port's outside world write (equiv/Equiv/Host.lean,
   `Equiv.Host.read` and `Equiv.Host.avioReadPartial`, the C side's part of
   `Equiv.Host.ReadInto`): a call asked for
   `len` bytes at `buf` returns a count `r` of at most `len`, writes the
   first `r` bytes at `buf` (none where `r` is 0 or negative) and no other
   byte. (`avio_read_partial` writes its context too: `avio_context_check.c`.) A `read` returns -1 at least (POSIX), which `Equiv.Host.read` says
   too; an error of `avio_read_partial` may be any negative number. Each check fills a buffer with a mark, runs the call into the
   middle of it, and reports whether every byte outside the first `r`
   still holds the mark. `read` runs on a file, on a pipe, at the end of a
   file and on a closed descriptor; `avio_read_partial` on a context over
   bytes in memory, with a buffer smaller and one larger than the
   context's own. A run with `-DPLANTED_BUG` reads through a wrapper that
   writes one byte more than it reports, as a world that broke the
   contract would; that run must fail.
   Build and run:
     cc -std=c11 -O2 -o read_prefix_check read_prefix_check.c \
       $(pkg-config --cflags --libs libavformat libavutil) && ./read_prefix_check
     cc -std=c11 -O2 -DPLANTED_BUG -o read_prefix_bug read_prefix_check.c \
       $(pkg-config --cflags --libs libavformat libavutil) && ! ./read_prefix_bug
   It prints, with glibc 2.39 and libavformat 60.16 on x86-64:
     read file of 5 bytes, asked 64: 5, at most asked: yes, only the first 5: yes
     read file at its end, asked 64: 0, at most asked: yes, only the first 0: yes
     read pipe holding 3 bytes, asked 64: 3, at most asked: yes, only the first 3: yes
     read pipe holding 3 bytes, asked 2: 2, at most asked: yes, only the first 2: yes
     read closed descriptor, asked 64: -1, at most asked: yes, only the first 0: yes
     avio_read_partial of 10 bytes, asked 64: 10, at most asked: yes, only the first 10: yes
     avio_read_partial of 10 bytes, asked 4: 4, at most asked: yes, only the first 4: yes
     avio_read_partial at its end, asked 64: -541478725, at most asked: yes, only the first 0: yes
     all hold
   and the planted bug's run ends with "a byte past the count changed" and
   exit status 1. */
#define _GNU_SOURCE
#include <libavformat/avio.h>
#include <libavutil/error.h>
#include <libavutil/mem.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

enum { MARK = 0xAA, PAD = 32, ASK_MAX = 64, SIZE = PAD + ASK_MAX + PAD };

static int failed;

/* Fills `b` with the mark. */
static void mark(unsigned char *b) { memset(b, MARK, SIZE); }

/* Whether every byte of `b` but the first `r` at `PAD` holds the mark. */
static int only_prefix(const unsigned char *b, long r) {
    long n = r > 0 ? r : 0;
    for (long i = 0; i < SIZE; i++)
        if ((i < PAD || i >= PAD + n) && b[i] != MARK)
            return 0;
    return 1;
}

static void report(const char *what, long asked, long r, const unsigned char *b) {
    int at_most = r <= asked;
    int prefix = only_prefix(b, r);
    printf("%s, asked %ld: %ld, at most asked: %s, only the first %ld: %s\n", what, asked, r,
           at_most ? "yes" : "no", r > 0 ? r : 0, prefix ? "yes" : "no");
    if (!at_most || !prefix || (what[0] == 'r' && r < -1))
        failed = 1;
}

#ifdef PLANTED_BUG
/* A read that writes one byte past what it reports. */
static ssize_t world_read(int fd, void *buf, size_t len) {
    ssize_t r = read(fd, buf, len);
    if (r >= 0 && (size_t)r < len)
        ((unsigned char *)buf)[r] = 0;
    return r;
}
static int world_avio_read_partial(AVIOContext *c, unsigned char *buf, int len) {
    int r = avio_read_partial(c, buf, len);
    if (r >= 0 && r < len)
        buf[r] = 0;
    return r;
}
#else
#define world_read read
#define world_avio_read_partial avio_read_partial
#endif

/* Bytes in memory that a context reads from. */
struct source {
    const unsigned char *data;
    int size, at;
};

static int source_read(void *opaque, uint8_t *buf, int len) {
    struct source *s = opaque;
    int n = s->size - s->at < len ? s->size - s->at : len;
    if (n <= 0)
        return AVERROR_EOF;
    memcpy(buf, s->data + s->at, n);
    s->at += n;
    return n;
}

int main(void) {
    unsigned char b[SIZE];

    char path[] = "/tmp/read_prefix_check_XXXXXX";
    int fd = mkstemp(path);
    if (fd < 0 || write(fd, "hello", 5) != 5)
        return 2;
    lseek(fd, 0, SEEK_SET);
    mark(b);
    report("read file of 5 bytes", ASK_MAX, world_read(fd, b + PAD, ASK_MAX), b);
    mark(b);
    report("read file at its end", ASK_MAX, world_read(fd, b + PAD, ASK_MAX), b);
    close(fd);
    unlink(path);

    int p[2];
    if (pipe(p) != 0 || write(p[1], "abc", 3) != 3)
        return 2;
    mark(b);
    report("read pipe holding 3 bytes", ASK_MAX, world_read(p[0], b + PAD, ASK_MAX), b);
    if (write(p[1], "abc", 3) != 3)
        return 2;
    mark(b);
    report("read pipe holding 3 bytes", 2, world_read(p[0], b + PAD, 2), b);
    close(p[0]);
    close(p[1]);

    mark(b);
    report("read closed descriptor", ASK_MAX, world_read(p[0], b + PAD, ASK_MAX), b);

    static const unsigned char data[10] = "0123456789";
    struct source src = {data, sizeof data, 0};
    int ctx_size = 16;
    unsigned char *ctx_buf = av_malloc(ctx_size);
    AVIOContext *c = avio_alloc_context(ctx_buf, ctx_size, 0, &src, source_read, NULL, NULL);
    if (!c)
        return 2;
    mark(b);
    report("avio_read_partial of 10 bytes", ASK_MAX, world_avio_read_partial(c, b + PAD, ASK_MAX), b);
    src.at = 0;
    avio_seek(c, 0, SEEK_SET);
    mark(b);
    report("avio_read_partial of 10 bytes", 4, world_avio_read_partial(c, b + PAD, 4), b);
    src.at = src.size;
    avio_seek(c, 10, SEEK_SET);
    mark(b);
    report("avio_read_partial at its end", ASK_MAX, world_avio_read_partial(c, b + PAD, ASK_MAX), b);
    av_freep(&c->buffer);
    avio_context_free(&c);

    if (failed) {
        printf("a byte past the count changed\n");
        return 1;
    }
    printf("all hold\n");
    return 0;
}
