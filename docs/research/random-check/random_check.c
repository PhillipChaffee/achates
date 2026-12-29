/* What the theorems about misc/random.c assume, against mpv's own code and
   libavutil's:

   1. `Equiv.Host.randomBytes` (equiv/Equiv/Entropy.lean), the contract of
      av_random_bytes: asked for 32 bytes it returns 0, writes each of the
      32 and no byte next to them. That the C reads there the words the
      world gave is the byte order of the machine, which is little-endian
      on both sides.
   2. `h_random` of `mp_rand_seed`: the system has random bytes to give
      where the seed is 0. Where it has none (av_random_bytes made to fail
      here), the C mixes the addresses of the function and of a local into
      the clock's value: with the clock held still, two processes of this
      program get two different states, so no function of the seed and the
      clock is what the C computes there.
   3. `h_ends` of `mp_rand_in_range32`: the loop that draws until a number
      is in range ends. The state after the call is the one some number of
      draws reach (counted on a copy, with mp_rand_next itself), the last
      draw is the first in range, and the result is `min` plus it. Nothing
      bounds the number; for a range just above half the mask, a draw is
      out of range with probability below 1/2, and the check gives up at
      400 draws.

   Build and run, with $MPV the source tree of mpv 0.41 and $BUILD its
   build directory (for config.h):
     cc -std=c11 -D_GNU_SOURCE -O2 -fPIE -pie -ffunction-sections \
        -Wl,--gc-sections -I$MPV -I$BUILD -o random_check random_check.c \
        $MPV/common/common.c -lavutil -lm
     ./random_check
   With gcc 13.3 and libavutil 58.29.100 on x86-64 Linux it prints
     av_random_bytes: 20000 calls, 0 differ
     mp_rand_seed without random bytes: 8 processes, 8 states
     mp_rand_in_range32: 2000000 calls, 0 differ, at most 19 draws
   Built with -DPLANT=1 to 4, a planted bug: av_random_bytes writes one
   byte too many, or leaves the last word as it was; the processes run with
   their addresses fixed, so that they agree; the loop draws from a copy of
   the state, so that it never ends. Each makes its check fail. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/personality.h>
#include <sys/wait.h>
#include <unistd.h>

#include <libavutil/random_seed.h>

#ifndef PLANT
#define PLANT 0
#endif

static bool no_bytes;

static int random_bytes(uint8_t *buf, size_t len)
{
    if (no_bytes)
        return -1;
    int r = av_random_bytes(buf, len);
    if (PLANT == 1)
        buf[len] ^= 1;
    if (PLANT == 2)
        memset(buf + len - 8, 0xa5, 8);
    return r;
}

/* mpv's own file, with the calls it makes of the outside world. */
#define av_random_bytes random_bytes
#include "misc/random.c"
#undef av_random_bytes

uint64_t mp_raw_time_ns(void)
{
    return 1234567890123456789;
}

static bool check_bytes(void)
{
    uint64_t calls = 20000, differ = 0;
    uint8_t written[32] = {0};
    for (uint64_t n = 0; n < calls; n++) {
        uint64_t words[12];
        memset(words, 0xa5, sizeof(words));
        uint8_t *buf = (uint8_t *)(words + 4);
        bool ok = random_bytes(buf, 32) == 0;
        for (int i = 0; i < 32; i++) {
            ok = ok && ((uint8_t *)words)[i] == 0xa5 && buf[32 + i] == 0xa5;
            written[i] |= buf[i] != 0xa5;
        }
        differ += !ok;
    }
    for (int i = 0; i < 32; i++)
        differ += !written[i];
    printf("av_random_bytes: %llu calls, %llu differ\n", (unsigned long long)calls,
           (unsigned long long)differ);
    return differ == 0;
}

static bool check_addresses(const char *self)
{
    enum { N = 8 };
    uint64_t v[N][4];
    int states = 0;
    for (int k = 0; k < N; k++) {
        int fd[2];
        if (pipe(fd) != 0)
            return false;
        pid_t pid = fork();
        if (pid == 0) {
            dup2(fd[1], 1);
            if (PLANT == 3)
                personality(ADDR_NO_RANDOMIZE);
            execl(self, self, "state", (char *)NULL);
            _exit(1);
        }
        close(fd[1]);
        if (read(fd[0], v[k], 32) != 32)
            return false;
        close(fd[0]);
        waitpid(pid, NULL, 0);
        bool seen = false;
        for (int j = 0; j < k; j++)
            seen = seen || memcmp(v[j], v[k], 32) == 0;
        states += !seen;
    }
    printf("mp_rand_seed without random bytes: %d processes, %d states\n", N, states);
    return states > 1;
}

static bool check_range(void)
{
    enum { MOST = 400 };
    uint64_t calls = 2000000, differ = 0, most = 0;
    mp_rand_state gen = mp_rand_seed(42);
    for (uint64_t n = 0; n < calls; n++) {
        mp_rand_state s = mp_rand_seed(mp_rand_next(&gen) | 1);
        if (n % 1000 == 0)
            memset(&s, 0, sizeof(s));
        uint32_t a = mp_rand_next(&gen), b = mp_rand_next(&gen);
        /* Ranges of every size, among them those just above a power of 2. */
        uint32_t range = b >> (b % 32);
        if (n % 3 == 0)
            range = (UINT32_C(1) << (a % 32)) + (n % 5);
        if (range == 0)
            range = 1;
        uint32_t min = a, max = a + range;
        if (min >= max)
            continue;
        mp_rand_state copy = s, before = s;
        uint32_t mask = mp_round_next_power_of_2(range) - 1, x;
        uint64_t draws = 0;
        do {
            if (PLANT == 4)
                copy = before;
            x = (uint32_t)mp_rand_next(&copy) & mask;
            draws++;
        } while (x >= range && draws < MOST);
        uint32_t got = mp_rand_in_range32(&s, min, max);
        if (x >= range || got != min + x || memcmp(&s, &copy, sizeof(s)) != 0)
            differ++;
        else if (draws > most)
            most = draws;
    }
    printf("mp_rand_in_range32: %llu calls, %llu differ, at most %llu draws\n",
           (unsigned long long)calls, (unsigned long long)differ, (unsigned long long)most);
    return differ == 0;
}

int main(int argc, char **argv)
{
    if (argc == 2 && strcmp(argv[1], "state") == 0) {
        no_bytes = true;
        mp_rand_state s = mp_rand_seed(0);
        return write(1, s.v, 32) == 32 ? 0 : 1;
    }
    bool ok = check_bytes();
    ok = check_addresses(argv[0]) && ok;
    ok = check_range() && ok;
    return ok ? 0 : 1;
}
