/* bs_fill_buffer (stream/stream_bstr.c) with a negative `len`: what the C
   copies there decides whether its theorem can hold. The function is taken
   from stream_bstr.c as it is (bs_fill_buffer.inc, cut out by the build line
   below), so this runs mpv's code.
   From rmpv/formal/.mpv-build:
     sed -n '/^struct priv {/,/^};/p;/^static int bs_fill_buffer/,/^}/p' \
       ../.mpv/stream/stream_bstr.c > bs_fill_buffer.inc
     cc -I. -I../.mpv -I../.mpv/include -Icommon -std=c11 -O2 \
        -D_FILE_OFFSET_BITS=64 -D_GNU_SOURCE -o bs_fill_buffer_check bs_fill_buffer_check.c
   It prints:
     len 4 pos 2 -> 4 buf CDEFzzzzzz
     len 20 pos 2 -> 8 buf CDEFGHIJzz
     len -1 pos 2 -> 8 buf CDEFGHIJzz
     len -1 pos 0 -> 10 buf ABCDEFGHIJ
   With len -1, MPMIN(len, data.len - pos) compares `(size_t)len` and gives
   `data.len - pos`: the C writes 8 bytes, whatever room the caller gave.
   rmpv's bs_fill_buffer computes the same count and panics when the slice
   is shorter (`buffer[..8]`). So no theorem can claim agreement for a
   negative `len` and a buffer the C side may write past the slice:
   `h_buffer_room` asks for `0 <= len` as well as `len <= s_buffer.length`. */
#include <stdio.h>
#include <string.h>
#include "common/common.h"
#include "stream/stream.h"
#include "bs_fill_buffer.inc"

static void run(int len, int64_t pos) {
    unsigned char data[10];
    memcpy(data, "ABCDEFGHIJ", 10);
    struct priv p = {.data = {data, 10}};
    struct stream s;
    memset(&s, 0, sizeof s);
    s.priv = &p;
    s.pos = pos;
    unsigned char buf[10];
    memset(buf, 'z', sizeof buf);
    int r = bs_fill_buffer(&s, buf, len);
    printf("len %d pos %lld -> %d buf %.10s\n", len, (long long)pos, r, (char *)buf);
}

int main(void) {
    run(4, 2);
    run(20, 2);
    run(-1, 2);
    run(-1, 0);
    return 0;
}
