/* Test data for `achates check` on callbacks reached through another file:
   the members the check takes mpv's `struct stream` by, and what
   `reader.c` defines. */
#ifndef FIX_STREAM_H
#define FIX_STREAM_H
#include <stdbool.h>
#include <stdint.h>

#include "common/msg.h"
#include "misc/bstr.h"
#include "ta/ta.h"

struct stream {
    int (*fill_buffer)(struct stream *s, void *buffer, int max_len);
    int64_t (*get_size)(struct stream *s);
    int64_t pos;
    int eof;
    void *priv;
    struct mp_log *log;
    unsigned int buf_start;
    unsigned int buf_cur;
    unsigned int buf_end;
    unsigned int buffer_mask;
    uint8_t *buffer;
};

int stream_bstr_open2(struct stream *s, void *args, struct bstr data);
int stream_read_some(struct stream *s, void *buf, int len);
int64_t stream_size(struct stream *s);
#endif
