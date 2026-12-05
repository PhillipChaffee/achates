/* What calls a stream's callbacks, and a stream on bytes in memory. The
   definitions are weak: the harness of `window.c` links this file, and the
   harness of this file includes it as well. */
#include <string.h>

#include "stream.h"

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

__attribute__((weak)) int stream_bstr_open2(struct stream *s, void *args, struct bstr data)
{
    (void)args;
    s->fill_buffer = bs_fill_buffer;
    struct bstr_priv *p = ta_zalloc_size(s, sizeof *p);
    s->priv = p;
    ta_set_parent(data.start, p);
    p->data = data;
    return 0;
}

__attribute__((weak)) int stream_read_some(struct stream *s, void *buf, int len)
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

__attribute__((weak)) int64_t stream_size(struct stream *s)
{
    return s->get_size ? s->get_size(s) : -1;
}
