/* Rel_stream (equiv/stream/StreamEquiv/Structs.lean) and the stream_tell
   theorem against the compiled C: where each related member is, which bit
   each bit-field takes, and stream_tell on two concrete structs.
   Built with mpv's include flags, from rmpv/formal/.mpv-build:
     cc -I. -I../.mpv -I../.mpv/include -Icommon -std=c11 -O2 \
        -D_FILE_OFFSET_BITS=64 -D_GNU_SOURCE -o stream_layout stream_layout.c */
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include "stream/stream.h"

#define OFF(m) printf("%s %zu\n", #m, offsetof(struct stream, m))
#define BIT(m) do { struct stream z; memset(&z, 0, sizeof z); z.m = 1; \
    unsigned char *b = (unsigned char *)&z; \
    for (size_t i = 0; i < sizeof z; i++) if (b[i]) printf("%s byte %zu mask %u\n", #m, i, b[i]); } while (0)

int main(void) {
    printf("size %zu align %zu\n", sizeof(struct stream), _Alignof(struct stream));
    OFF(fill_buffer); OFF(write_buffer); OFF(seek); OFF(get_size); OFF(control); OFF(close);
    OFF(pos); OFF(eof); OFF(mode); OFF(stream_origin); OFF(priv); OFF(url); OFF(path);
    OFF(effective_url); OFF(mime_type); OFF(server_filename); OFF(demuxer); OFF(lavf_type);
    OFF(total_unbuffered_read_bytes); OFF(total_stream_seeks); OFF(requested_buffer_size);
    OFF(buf_start); OFF(buf_cur); OFF(buf_end); OFF(buffer_mask); OFF(buffer);
    BIT(streaming); BIT(seekable); BIT(fast_skip); BIT(is_network); BIT(is_local_fs);
    BIT(is_directory); BIT(is_regular); BIT(access_references); BIT(allow_partial_read);
    BIT(autoprobed);
    struct stream s;
    memset(&s, 0, sizeof s);
    s.pos = 1000; s.buf_cur = 3; s.buf_end = 10;
    printf("stream_tell %lld\n", (long long)stream_tell(&s));
    s.pos = 5; s.buf_cur = 0; s.buf_end = 4000000000u;
    printf("stream_tell %lld\n", (long long)stream_tell(&s));
    return 0;
}
