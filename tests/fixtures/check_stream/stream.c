/* Test data for `achates check` on a live stream: a record with the members
   the check takes mpv's `struct stream` by, a function that opens one on
   bytes in memory, and a file-private record kept in `priv`. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "common/msg.h"
#include "misc/bstr.h"
#include "ta/ta.h"

struct stream {
    int (*fill_buffer)(struct stream *s, void *buffer, int max_len);
    int64_t (*get_size)(struct stream *s);
    int64_t pos;
    int eof;
    void *priv;
    char *url;
    bool seekable : 1;
    bool fast_skip : 1;
    unsigned kind : 3;
    struct mp_log *log;
    struct mp_cancel *cancel;
    int requested_buffer_size;
    unsigned int buf_start;
    unsigned int buf_cur;
    unsigned int buf_end;
    unsigned int buffer_mask;
    uint8_t *buffer;
};

struct bstr_priv {
    struct bstr data;
};

static int bs_fill_buffer(struct stream *s, void *buffer, int len)
{
    struct bstr_priv *p = s->priv;
    if (s->pos < 0 || (uint64_t)s->pos > p->data.len)
        return 0;
    if ((uint64_t)len > p->data.len - s->pos)
        len = p->data.len - s->pos;
    memcpy(buffer, p->data.start + s->pos, len);
    return len;
}

static int64_t bs_get_size(struct stream *s)
{
    struct bstr_priv *p = s->priv;
    return p->data.len;
}

int stream_bstr_open2(struct stream *s, void *args, struct bstr data)
{
    (void)args;
    s->fill_buffer = bs_fill_buffer;
    s->get_size = bs_get_size;
    s->seekable = true;
    struct bstr_priv *p = ta_zalloc_size(s, sizeof *p);
    s->priv = p;
    ta_set_parent(data.start, p);
    p->data = data;
    return 0;
}

/* Reads through the callback, without the ring buffer. */
int stream_read_some(struct stream *s, void *buf, int len)
{
    if (len <= 0 || !s->fill_buffer)
        return 0;
    int r = s->fill_buffer(s, buf, len);
    if (r <= 0) {
        s->eof = 1;
        return 0;
    }
    s->eof = 0;
    s->pos += r;
    return r;
}

/* What this file keeps in `priv`: a window on another stream, the streams it
   was joined from, and pointers the check has no value for. */
struct priv {
    int64_t skip;
    struct stream *inner;
    struct stream **parts;
    int num_parts;
    const char *name;
    struct mp_cancel *cancel;
};

/* The byte the window starts at, read from the stream below. */
int window_first(struct stream *s)
{
    struct priv *p = s->priv;
    uint8_t c = 0;
    p->inner->pos = p->skip;
    mp_msg(s->log, 1, "reading %s\n", p->name);
    return stream_read_some(p->inner, &c, 1) ? c : -1;
}

/* The sizes of the joined streams, added up; -1 when one is unknown. */
int64_t joined_size(struct stream *s)
{
    struct priv *p = s->priv;
    int64_t total = 0;
    for (int n = 0; n < p->num_parts; n++) {
        struct stream *part = p->parts[n];
        if (!part->get_size)
            return -1;
        total += part->get_size(part);
    }
    return total;
}

/* The members the input gives directly, folded into one number. */
int state_of(struct stream *s)
{
    if (!s)
        return -1;
    int fwd = s->buf_end - s->buf_cur;
    if (s->buffer && s->buf_cur < s->buf_end)
        fwd += s->buffer[s->buf_cur & s->buffer_mask];
    if (s->url && s->url[0])
        fwd += 1000;
    return fwd + s->seekable * 2 + s->fast_skip * 4 + s->kind * 8 + s->requested_buffer_size;
}

/* Drops the ring buffer, and the stream itself once it is at its end. */
void drop_or_close(struct stream *s)
{
    ta_free(s->buffer);
    s->buffer = NULL;
    s->buf_start = s->buf_cur = s->buf_end = 0;
    s->buffer_mask = 0;
    if (s->eof)
        ta_free(s);
}

/* A `void *` with the length after it. */
int fill_bytes(void *dst, int n, int c)
{
    if (!dst || n <= 0)
        return 0;
    memset(dst, c, n);
    return n;
}

/* A record this file only declares: the check passes no object. */
int has_cancel(struct mp_cancel *c) { return c ? 1 : 0; }

/* A function no file defines: an input that reaches it is not compared. */
int outside(int x);

int through_outside(int x)
{
    if (x > 40)
        return outside(x);
    return x * 3;
}

static int two(int *p) { return *p = 2; }

/* The emitter refuses this: C does not say which call runs first. */
int unsequenced(int *p) { return two(p) * 10 + two(p); }

/* Reaches a function of the selection that is not emitted. */
int calls_refused(int x)
{
    int v = x;
    return x < 0 ? unsequenced(&v) : x;
}
