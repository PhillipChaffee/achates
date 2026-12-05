/* A stream on a window of another stream. Its callbacks call the other
   stream's through `reader.c`, so through a pointer they may reach
   themselves. */
#include "stream.h"

struct priv {
    int64_t skip;
    struct stream *inner;
};

static int window_fill(struct stream *s, void *buffer, int len)
{
    struct priv *p = s->priv;
    if (s->pos < 0 || p->skip < 0 || s->pos > INT64_MAX - p->skip)
        return -1;
    p->inner->pos = s->pos + p->skip;
    return stream_read_some(p->inner, buffer, len);
}

static int64_t window_size(struct stream *s)
{
    struct priv *p = s->priv;
    int64_t n = stream_size(p->inner);
    return n < p->skip ? 0 : n - p->skip;
}

void window_open(struct stream *s, struct stream *inner, int64_t skip)
{
    struct priv *p = ta_zalloc_size(s, sizeof *p);
    p->skip = skip;
    p->inner = inner;
    s->priv = p;
    s->fill_buffer = window_fill;
    s->get_size = window_size;
}
