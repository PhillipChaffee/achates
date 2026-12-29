/* ring_copy (stream/stream.c) on concrete rings, against what its theorem
   in equiv/stream says: the C side writes at `dst` only, and only bytes the
   port's slice holds afterwards; the struct and the ring are left as they
   were. The function is taken from stream.c as it is (ring_copy.inc, cut
   out by the build line below), so this runs mpv's code.
   From rmpv/formal/.mpv-build:
     sed -n '/^static int ring_copy/,/^}/p' ../.mpv/stream/stream.c > ring_copy.inc
     cc -I. -I../.mpv -I../.mpv/include -Icommon -std=c11 -O2 \
        -D_FILE_OFFSET_BITS=64 -D_GNU_SOURCE -o ring_copy_check ring_copy_check.c
   It prints, and rmpv's ring_copy gives the same results and bytes on the
   same rings (a 10-byte array for dst):
     start 2 end 9 len 6 pos 5 -> 4 dst FGHAzzzzzz canaries kept struct kept ring kept
     start 2 end 9 len 10 pos 2 -> 7 dst CDEFGHAzzz canaries kept struct kept ring kept
     start 2 end 9 len 3 pos 1 -> 0 dst zzzzzzzzzz canaries kept struct kept ring kept
     start 2 end 9 len 0 pos 4 -> 0 dst zzzzzzzzzz canaries kept struct kept ring kept
     start 0 end 8 len 10 pos 8 -> 0 dst zzzzzzzzzz canaries kept struct kept ring kept */
#include <stdio.h>
#include <string.h>
#include "common/common.h"
#include "stream/stream.h"
#include "ring_copy.inc"

static void run(unsigned start, unsigned end, int len, int pos) {
    unsigned char ring[8];
    memcpy(ring, "ABCDEFGH", 8);
    struct stream s;
    memset(&s, 0, sizeof s);
    s.buffer = ring; s.buffer_mask = 7; s.buf_start = start; s.buf_end = end;
    struct stream before = s;
    /* dst is 10 bytes, between two canaries. */
    unsigned char mem[14];
    memset(mem, '#', sizeof mem);
    unsigned char *dst = mem + 2;
    memset(dst, 'z', 10);
    int r = ring_copy(&s, dst, len, pos);
    printf("start %u end %u len %d pos %d -> %d dst %.10s canaries %s struct %s ring %s\n",
           start, end, len, pos, r, (char *)dst,
           memcmp(mem, "##", 2) || memcmp(mem + 12, "##", 2) ? "CHANGED" : "kept",
           memcmp(&s, &before, sizeof s) ? "CHANGED" : "kept",
           memcmp(ring, "ABCDEFGH", 8) ? "CHANGED" : "kept");
}

int main(void) {
    run(2, 9, 6, 5);   /* wraps: FGH then A */
    run(2, 9, 10, 2);  /* clipped to the 7 buffered bytes */
    run(2, 9, 3, 1);   /* before buf_start: nothing */
    run(2, 9, 0, 4);   /* nothing asked */
    run(0, 8, 10, 8);  /* at buf_end: nothing left */
    return 0;
}
