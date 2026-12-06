/* The contract `Equiv.Contract.avLog2` (equiv/Equiv/Contracts.lean)
   against libavutil: FFmpeg's av_log2 (v) returns what the port's
   `mp_log2` (rmpv crates/misc/src/common.rs, copied below as `port`)
   returns, the floor of the base-2 logarithm, 0 for 0. libavutil's
   `PUT_UTF8`, which mpv's `mp_append_utf8_bstr` uses, calls it. The check
   runs every 32-bit value. Build and run:
     cc -std=c11 -O2 -o av_log2_check av_log2_check.c -lavutil
     ./av_log2_check
   It prints, with libavutil 58.29.100 (FFmpeg 6.1, the one mpv's build
   links) on x86-64:
     av_log2: 4294967296 cases, 0 differ
   Built with -DPLANT, the model rounds up instead of down (a planted
   bug), and every value but 0 and the powers of two differs. */
#include <stdint.h>
#include <stdio.h>

int av_log2(unsigned v);

static uint32_t port(uint32_t v) {
    uint32_t r = v == 0 ? 0 : 31 - (uint32_t)__builtin_clz(v);
#ifdef PLANT
    if (v & (v - 1))
        r += 1;
#endif
    return r;
}

int main(void) {
    uint64_t cases = 0, differ = 0;
    uint32_t v = 0;
    do {
        int c = av_log2(v);
        uint32_t r = port(v);
        cases++;
        if ((uint32_t)c != r) {
            if (differ < 5)
                printf("  differ: %u: av_log2 %d port %u\n", v, c, r);
            differ++;
        }
        v++;
    } while (v != 0);
    printf("av_log2: %llu cases, %llu differ\n", (unsigned long long)cases,
           (unsigned long long)differ);
    return 0;
}
