/* The hypothesis `LeftOver` of stream_read_complete's theorem
   (equiv/stream/StreamEquiv/TreeWhole.lean), against mpv's compiled C
   (libmpv.a of rmpv's formal/.mpv-build).

   In plain words: a stream opened for partial reads has not a multiple of
   2^32 bytes left, nor one byte less. stream_read_complete takes the bytes
   left and one more as an `int`, the size of its first buffer. Of 2^32 - 1
   bytes that is 0, and of 2^32 bytes it is 1; half of either is 0, so the
   buffer never grows and the function never returns. The C model runs out of
   fuel there, which is no result, and so does the port, whose loop is the
   same; the theorem leaves such a stream out. Only player/javascript.c opens
   one for partial reads (mp.utils.read_file), and it reads files.

   The check reads files with that many bytes (sparse ones, that take no
   room on the disk) for partial reads, each in a process of its own that an
   alarm ends after 5 seconds, and compares whether it ended with what
   `LeftOver` says. The sizes around 2^31, 2^32 and 2^33 are there. A size
   whose low 32 bits are a negative `int` is one more case: mpv asks for an
   allocation of nearly 2^64 bytes, gets none and aborts. That ends the
   program, so `LeftOver` does not speak of it; `AsksRoom` leaves it out.

   Build and run, from an empty directory:
     B=/home/user/rmpv/formal/.mpv-build
     cc @$B/harness.rsp -o left_over_check left_over_check.c \
        $B/libmpv.a @$B/harness-link.rsp
     ./left_over_check
   It prints:
     2^31 - 2: returns
     2^31 - 1: aborts
     2^31 + 0: aborts
     2^31 + 1: aborts
     2^32 - 2: aborts
     2^32 - 1: never ends
     2^32 + 0: never ends
     2^32 + 1: returns
     2^33 - 2: aborts
     2^33 - 1: never ends
     2^33 + 0: never ends
     2^33 + 1: returns
     12 sizes, 0 differ
   and exits 0. Built with -DPLANT, `LeftOver` leaves out only the multiples
   of 2^32: 2 sizes differ, and it exits 1. */
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>

#include "common/global.h"
#include "mpv/client.h"
#include "player/client.h"
#include "stream/stream.h"

static bool left_over(int64_t left) {
#ifdef PLANT
    return left <= 0 || (uint32_t)(left + 1) != 1;
#else
    return left <= 0 || (uint32_t)(left + 1) >= 2;
#endif
}

/* The signal that ended a partial read of `max` bytes of a file of `size`
   bytes, or 0 if it returned them. */
static int ended_by(int64_t size, int max) {
    pid_t p = fork();
    if (!p) {
        alarm(5);
        FILE *f = fopen("left.bin", "wb");
        if (!f || ftruncate(fileno(f), size))
            _exit(2);
        fclose(f);
        mpv_handle *h = mpv_create();
        mpv_set_option_string(h, "terminal", "no");
        bstr b = stream_read_file2("left.bin", NULL,
                                   STREAM_READ_FILE_FLAGS_DEFAULT | STREAM_ALLOW_PARTIAL_READ,
                                   mp_client_get_global(h), max);
        _exit(b.len == (size_t)max ? 0 : 2);
    }
    int st = 0;
    waitpid(p, &st, 0);
    unlink("left.bin");
    if (WIFEXITED(st) && WEXITSTATUS(st)) {
        printf("the test itself failed\n");
        _exit(2);
    }
    return WIFSIGNALED(st) ? WTERMSIG(st) : 0;
}

int main(void) {
    int n = 0, differ = 0;
    for (int e = 31; e <= 33; e++) {
        for (int k = -2; k <= 1; k++) {
            int64_t size = ((int64_t)1 << e) + k;
            int by = ended_by(size, 100000);
            printf("2^%d %c %d: %s\n", e, k < 0 ? '-' : '+', k < 0 ? -k : k,
                   by == SIGALRM ? "never ends" : by == SIGABRT ? "aborts" : by ? "crashes" : "returns");
            fflush(stdout);
            n++;
            differ += (by != SIGALRM) != left_over(size);
        }
    }
    printf("%d sizes, %d differ\n", n, differ);
    return differ != 0;
}
