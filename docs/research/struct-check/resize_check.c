/* What mpv's stream_resize_buffer does to the memory, against what the
   struct theorems of equiv/stream claim (`UnchangedIn`: every block of the
   memory before the call keeps its liveness, and every block the call
   makes is dead again). The functions are taken from stream.c as they are
   (stream_parts.inc, cut out by the build lines below) and run with mpv's
   talloc (ta/ta.c), so this runs mpv's code.
   From an empty directory, with M=rmpv/formal/.mpv and B=rmpv/formal/.mpv-build:
     for f in 'static int ring_copy' 'static bool stream_resize_buffer' \
              'static int stream_read_unbuffered' 'static bool stream_read_more' \
              'int stream_read_partial' 'int stream_peek' 'void stream_drop_buffers' \
              'void free_stream'; do
       sed -n "/^$f/,/^}/p" $M/stream/stream.c; done > stream_parts.inc
     sed -n '/^unsigned int mp_log2/,/^}/p; /^uint32_t mp_round_next_power_of_2/,/^}/p' \
       $M/common/common.c > common_parts.inc
     cc -I. -I$B -I$M -I$M/include -I$B/common -std=c11 -O2 -D_FILE_OFFSET_BITS=64 \
        -D_GNU_SOURCE -o resize_check <this file> $M/ta/ta.c
   It prints:
     drop_buffers: buffer 16 -> 4096 bytes, moved yes, old freed yes, new freed with the stream yes
     drop_buffers: buffer 4096 -> 4096 bytes, moved no, old freed no
     read_partial: buffer 16 -> 4096 bytes, moved yes, old freed yes, new freed with the stream yes
     read_partial: buffer 4096 -> 4096 bytes, moved no, old freed no
     peek 10000: buffer 4096 -> 16384 bytes, moved yes, old freed yes
     then drop_buffers: buffer 16384 -> 4096 bytes, moved yes, old freed yes, new freed with the stream yes
     free_stream: inner freed yes
   A stream whose buffer is smaller than requested_buffer_size, which the
   relation allows, gets a new buffer under the stream and loses the old
   one: a block the call made is live after it, and one that was live is
   freed. mpv makes the other case itself: a large peek grows the buffer
   past requested_buffer_size, and stream_drop_buffers shrinks it again,
   into a new block. free_stream frees the stream it is given. */
#include <stdbool.h>
#include <stdio.h>
#include <string.h>
#include "common/common.h"
#include "common/msg.h"
#include "stream/stream.h"
#include "ta/ta.h"

/* The logger and the cancel test the cut-out code calls: no message, never
   cancelled. */
void mp_msg(struct mp_log *log, int lev, const char *format, ...) {
    (void)log; (void)lev; (void)format;
}
int mp_msg_level(struct mp_log *log) { (void)log; return -1; }
bool mp_cancel_test(struct mp_cancel *c) { (void)c; return false; }

/* As stream.c defines it. */
#define STREAM_MAX_BUFFER_SIZE (512 * 1024 * 1024)

#include "common_parts.inc"
#include "stream_parts.inc"

static bool old_freed, new_freed;
static void on_free_old(void *p) { (void)p; old_freed = true; }
static void on_free_new(void *p) { (void)p; new_freed = true; }

/* A backend that reads nothing. */
static int no_data(struct stream *s, void *buf, int len) {
    (void)s; (void)buf; (void)len;
    return 0;
}

/* A stream as mpv makes one, a talloc allocation, with a talloc buffer of
   `size` bytes under it. */
static struct stream *make(int size) {
    struct stream *s = talloc_zero(NULL, struct stream);
    s->requested_buffer_size = 4096;
    s->buffer = ta_alloc_size(s, size);
    memset(s->buffer, 'x', size);
    s->buffer_mask = size - 1;
    s->fill_buffer = no_data;
    old_freed = new_freed = false;
    ta_set_destructor(s->buffer, on_free_old);
    return s;
}

/* What the call did to the buffer of `s`, which was `old` of `size` bytes;
   then frees the stream. */
static void report(const char *what, int size, struct stream *s, unsigned char *old) {
    bool moved = s->buffer != old;
    printf("%s: buffer %d -> %d bytes, moved %s, old freed %s", what, size,
           s->buffer_mask + 1, moved ? "yes" : "no", old_freed ? "yes" : "no");
    if (moved)
        ta_set_destructor(s->buffer, on_free_new);
    talloc_free(s);
    if (moved)
        printf(", new freed with the stream %s", new_freed ? "yes" : "no");
    printf("\n");
}

static void drop(int size) {
    struct stream *s = make(size);
    unsigned char *old = s->buffer;
    stream_drop_buffers(s);
    report("drop_buffers", size, s, old);
}

static void read_partial(int size) {
    struct stream *s = make(size);
    unsigned char *old = s->buffer;
    unsigned char c;
    stream_read_partial(s, &c, 1);
    report("read_partial", size, s, old);
}

/* A peek of more than the buffer holds, then a drop. */
static void peek_then_drop(void) {
    struct stream *s = make(4096);
    unsigned char *old = s->buffer;
    stream_peek(s, 10000);
    printf("peek 10000: buffer 4096 -> %d bytes, moved %s, old freed %s\n",
           s->buffer_mask + 1, s->buffer != old ? "yes" : "no", old_freed ? "yes" : "no");
    int size = s->buffer_mask + 1;
    old = s->buffer;
    old_freed = false;
    ta_set_destructor(old, on_free_old);
    stream_drop_buffers(s);
    report("then drop_buffers", size, s, old);
}

int main(void) {
    drop(16);
    drop(4096);
    read_partial(16);
    read_partial(4096);
    peek_then_drop();
    struct stream *inner = talloc_zero(NULL, struct stream);
    old_freed = false;
    ta_set_destructor(inner, on_free_old);
    free_stream(inner);
    printf("free_stream: inner freed %s\n", old_freed ? "yes" : "no");
    return 0;
}
