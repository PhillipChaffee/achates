/* The text `StreamChecks.lean` expects, from mpv's own compiled C.
 *
 * It opens an in-memory stream the way `stream_create_instance` does (which
 * needs mpv's option tables and is not emitted): a zeroed `struct stream`,
 * `stream_bstr_open2`, then `stream_resize_buffer`. The buffer is 16 bytes,
 * so reading 36 bytes wraps the ring several times.
 *
 * Build and run, from the directory of mpv's build (see `make
 * stream-scenario`):
 *   cc @harness.rsp -w pilot/stream-checks/scenario.c @harness-link.rsp
 */
#include "stream/stream.c"

#include <stdio.h>

static const char text[] = "0123456789abcdefghijklmnopqrstuvwxyz";

static unsigned long sum(const unsigned char *b, int n)
{
    unsigned long h = 7;
    for (int i = 0; i < n; i++)
        h = (h * 31 + b[i]) % 1000000007;
    return h;
}

int main(void)
{
    printf("layout %zu %zu %zu %zu %zu %zu %zu %zu\n", sizeof(stream_t),
           offsetof(stream_t, lavf_type) + sizeof(char *), offsetof(stream_t, eof),
           offsetof(stream_t, total_unbuffered_read_bytes),
           offsetof(stream_t, requested_buffer_size), offsetof(stream_t, buf_start),
           offsetof(stream_t, buffer_mask), offsetof(stream_t, log));
    stream_t *s = talloc_zero(NULL, stream_t);
    s->requested_buffer_size = 16;
    s->log = mp_null_log; /* mpv's log that prints nothing */
    bstr data = bstrdup(NULL, bstr0(text));
    printf("open %d\n", stream_bstr_open2(s, NULL, data));
    printf("resize %d\n", stream_resize_buffer(s, 0, 0));
    printf("seekable %d\n", s->seekable);
    /* The two bytes after `lavf_type` hold the ten one-bit members. */
    size_t flags = offsetof(stream_t, lavf_type) + sizeof s->lavf_type;
    printf("flags %d\n", ((unsigned char *)s)[flags] + 256 * ((unsigned char *)s)[flags + 1]);
    printf("mask %u\n", s->buffer_mask);
    printf("size %lld\n", (long long)stream_get_size(s));

    unsigned char buf[64] = {0};
    int n = stream_read(s, buf, 5);
    printf("read5 %d %lu\n", n, sum(buf, 5));
    printf("tell %lld\n", (long long)stream_tell(s));
    printf("peek %d\n", stream_peek(s, 8));
    n = stream_read_peek(s, buf, 8);
    printf("read_peek %d %lu\n", n, sum(buf, 8));
    printf("tell_after_peek %lld\n", (long long)stream_tell(s));
    printf("seek_back %d\n", stream_seek(s, 2));
    printf("char %d\n", stream_read_char_fallback(s));
    n = stream_read_partial(s, buf, 4);
    printf("partial %d %lu\n", n, sum(buf, 4));
    n = stream_read(s, buf, 20);
    printf("read20 %d %lu\n", n, sum(buf, 20));
    printf("cursors %u %u %u\n", s->buf_start, s->buf_cur, s->buf_end);
    n = stream_read(s, buf, 40);
    printf("rest %d %lu\n", n, sum(buf, n > 0 ? n : 0));
    printf("eof %d\n", s->eof);
    printf("tell_end %lld\n", (long long)stream_tell(s));
    printf("unbuffered %llu\n", (unsigned long long)s->total_unbuffered_read_bytes);
    stream_drop_buffers(s);
    printf("dropped %u %u %u %d\n", s->buf_start, s->buf_cur, s->buf_end, s->eof);
    printf("origin %d %d %d %d\n", check_origin(STREAM_ORIGIN_DIRECT, STREAM_ORIGIN_NET),
           check_origin(STREAM_ORIGIN_FS, STREAM_ORIGIN_UNSAFE),
           check_origin(STREAM_ORIGIN_NET, STREAM_ORIGIN_NET), check_origin(0, STREAM_ORIGIN_FS));
    return 0;
}
