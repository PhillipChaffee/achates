/* The contract `Equiv.Contract.avGcd` (equiv/Equiv/Gcd.lean) against
   libavutil: FFmpeg's av_gcd (a, b) returns what the port's
   `avutil::av_gcd` (rmpv crates/common/src/avutil.rs, copied below as
   `port`) returns. Each step of the port's that Rust checks for overflow
   is checked here too, so a number on which the port would stop counts as
   different. The check runs every pair of the edges (0, 1, -1, the ends of
   32 and 64 bits and their neighbours, every power of two and its
   neighbours, each with both signs) and then random pairs of every
   width. Build and run:
     cc -std=c11 -O2 -o av_gcd_check av_gcd_check.c -lavutil
     ./av_gcd_check
   It prints, with libavutil 58.29.100 (FFmpeg 6.1, the one mpv's build
   links) on x86-64:
     av_gcd: 20147456 cases, 0 differ
   Built with -DPLANT, the port forgets the common power of two (a planted
   bug), and it prints:
     differ: 2, 2: av_gcd 2 port 1 (and two more such lines)
     av_gcd: 20147456 cases, 4721034 differ */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

int64_t av_gcd(int64_t a, int64_t b);

/* Whether a step of the port's left its type. */
static bool stopped;

static int64_t port_llabs(int64_t v) {
    int64_t r = v;
    if (v < 0)
        stopped |= __builtin_sub_overflow((int64_t)0, v, &r);
    return r;
}

static int64_t port(int64_t a, int64_t b) {
    if (a == 0)
        return b;
    if (b == 0)
        return a;
    int za = __builtin_ctzll((uint64_t)a);
    int zb = __builtin_ctzll((uint64_t)b);
    int k = za > zb ? zb : za;
#ifdef PLANT
    k = 0;
#endif
    int64_t u = port_llabs(a >> za);
    int64_t v = port_llabs(b >> zb);
    while (u != v) {
        if (u > v) {
            int64_t t = u;
            u = v;
            v = t;
        }
        stopped |= __builtin_sub_overflow(v, u, &v);
        v >>= __builtin_ctzll((uint64_t)v);
    }
    return (int64_t)((uint64_t)u << k);
}

static uint64_t cases, differ;

static void check(int64_t a, int64_t b) {
    stopped = false;
    int64_t c = av_gcd(a, b);
    int64_t r = port(a, b);
    cases++;
    if (c != r || stopped) {
        if (differ < 3)
            printf("  differ: %lld, %lld: av_gcd %lld port %lld%s\n", (long long)a,
                   (long long)b, (long long)c, (long long)r, stopped ? " stops" : "");
        differ++;
    }
}

static uint64_t next(uint64_t *s) {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    return *s;
}

int main(void) {
    static int64_t edge[64 * 6];
    int n = 0;
    for (int i = 0; i < 64; i++) {
        uint64_t p = (uint64_t)1 << i;
        for (uint64_t d = 0; d < 3; d++) {
            edge[n++] = (int64_t)(p + d - 1);
            edge[n++] = (int64_t)(0 - (p + d - 1));
        }
    }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            check(edge[i], edge[j]);
    uint64_t s = 88172645463325252u;
    for (int i = 0; i < 20000000; i++) {
        uint64_t w = next(&s);
        int64_t a = (int64_t)next(&s) >> (w & 63);
        int64_t b = (int64_t)next(&s) >> (w >> 6 & 63);
        check(a, b);
    }
    printf("av_gcd: %llu cases, %llu differ\n", (unsigned long long)cases,
           (unsigned long long)differ);
    return differ != 0;
}
