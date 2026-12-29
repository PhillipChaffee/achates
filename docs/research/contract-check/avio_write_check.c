/* What `avio_write` and `avio_flush` do to the context they are given
   (equiv/Equiv/Avio.lean, `Equiv.Host.avioWrite` and
   `Equiv.Host.avioFlush`): an `AVIOContext` is 208 bytes with its member
   `error` (an `int`) at byte 84; neither call writes the caller's buffer or
   a byte beside it; and after a flush the word at byte 84 is 0 where the
   protocol took every byte, and the protocol's error where it failed, which
   is what the port's world answers (`avio_error`). `avio_write` reads the
   first `size` bytes of the buffer and no more: the byte after them is in a
   page that nobody may read. Each run writes through
   a context whose protocol is a function here, and compares what the
   function was given with what was written.
   A run with `-DPLANTED_BUG` reads the word 4 bytes early (`eof_reached`),
   as a contract with a wrong layout would; that run must fail. A run with
   `-DPLANTED_LENGTH` gives avio_write a size one larger than the bytes there
   are, and must end with a signal.
   Build and run:
     cc -std=gnu11 -O2 -o avio_write_check avio_write_check.c \
       $(pkg-config --cflags --libs libavformat libavutil) && ./avio_write_check
     cc -std=gnu11 -O2 -DPLANTED_BUG -o avio_write_bug avio_write_check.c \
       $(pkg-config --cflags --libs libavformat libavutil) && ! ./avio_write_bug
   It prints, with libavformat 60.16 on x86-64:
     layout: 208 bytes, error at 84: yes
     wrote 10 bytes, protocol takes them: error 0 (want 0), given 10, caller's buffer kept: yes
     wrote 0 bytes, protocol takes them: error 0 (want 0), given 0, caller's buffer kept: yes
     wrote 100 bytes, protocol takes them: error 0 (want 0), given 100, caller's buffer kept: yes
     wrote 10 bytes, protocol fails: error -5 (want -5), given 0, caller's buffer kept: yes
     wrote 100 bytes, protocol fails: error -5 (want -5), given 0, caller's buffer kept: yes
     all hold
   and the planted bug's run ends with "a clause does not hold" and exit
   status 1. */
#include <libavformat/avio.h>
#include <libavutil/error.h>
#include <libavutil/mem.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

enum { MARK = 0xAA, PAD = 32, MAX = 100, SIZE = PAD + MAX, PAGE = 65536, SIZEOF = 208, ERROR_AT = 84 };

static int failed;

/* Where the protocol puts what it is given, or the error it answers. */
struct sink {
    unsigned char got[2 * MAX];
    int n, error;
};

#if LIBAVFORMAT_VERSION_MAJOR >= 61
static int take(void *opaque, const uint8_t *buf, int len)
#else
static int take(void *opaque, uint8_t *buf, int len)
#endif
{
    struct sink *s = opaque;
    if (s->error)
        return s->error;
    memcpy(s->got + s->n, buf, len);
    s->n += len;
    return len;
}

/* The word the C side reads. */
static int error_word(const AVIOContext *c) {
    int v;
#ifdef PLANTED_BUG
    memcpy(&v, (const char *)c + ERROR_AT - 4, sizeof v);
#else
    memcpy(&v, (const char *)c + ERROR_AT, sizeof v);
#endif
    return v;
}

static void run(int len, int error) {
    unsigned char *pages = mmap(NULL, 2 * PAGE, PROT_READ | PROT_WRITE,
                                MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (pages == MAP_FAILED || mprotect(pages + PAGE, PAGE, PROT_NONE)) {
        failed = 1;
        return;
    }
    unsigned char *b = pages + PAGE - SIZE, *buf = pages + PAGE - len, before[SIZE];
    memset(b, MARK, SIZE);
    for (int i = 0; i < len; i++)
        buf[i] = (unsigned char)(i * 7 + 1);
    memcpy(before, b, SIZE);
    struct sink s = {.error = error};
    int size = 16;
    AVIOContext *c = avio_alloc_context(av_malloc(size), size, 1, &s, NULL, take, NULL);
    if (!c)
        return;
#ifdef PLANTED_LENGTH
    avio_write(c, buf, len + 1);
#else
    avio_write(c, buf, len);
#endif
    avio_flush(c);
    int kept = memcmp(b, before, SIZE) == 0;
    int e = error_word(c);
    int given = s.n == (error ? 0 : len) && memcmp(s.got, buf, s.n) == 0;
    printf("wrote %d bytes, protocol %s: error %d (want %d), given %d, caller's buffer kept: %s\n",
           len, error ? "fails" : "takes them", e, error, s.n, kept ? "yes" : "no");
    if (e != error || !kept || !given)
        failed = 1;
    av_freep(&c->buffer);
    avio_context_free(&c);
    munmap(pages, 2 * PAGE);
}

int main(void) {
    int layout = sizeof(AVIOContext) == SIZEOF && offsetof(AVIOContext, error) == ERROR_AT;
    printf("layout: %d bytes, error at %d: %s\n", SIZEOF, ERROR_AT, layout ? "yes" : "no");
    if (!layout)
        failed = 1;
    run(10, 0);
    run(0, 0);
    run(MAX, 0);
    run(10, AVERROR(5));
    run(MAX, AVERROR(5));
    if (failed) {
        printf("a clause does not hold\n");
        return 1;
    }
    printf("all hold\n");
    return 0;
}
