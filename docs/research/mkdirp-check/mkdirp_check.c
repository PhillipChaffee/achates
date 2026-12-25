/* The bound on the path that the theorem of `mp_mkdirp` assumes
   (`h_dir_small : s_dir.length < Equiv.allocBound`, src/equiv/shape/short.rs
   `copied`), checked against mpv's own misc/path_utils.c (rmpv formal/.mpv),
   compiled as it is: this file includes it.

   The hypothesis, in plain words: the path is shorter than 2^20 bytes
   (1 MiB). It is a limit of the C model and not of mpv: `mp_mkdirp`
   copies the path with `talloc_strdup`, and the model's allocator refuses
   64 MiB or more, a result that agrees with nothing. The port copies
   nothing. So the claim to check is that the bound hides no difference:
   on a path of any length that is not empty, mpv's `mp_mkdirp` makes the
   calls of `mkdir` that the port makes, in the same order, each with the
   same bytes and the mode 0777, and none where `stat` finds the path.

   The port (rmpv crates/misc/src/path_utils.rs, `mp_mkdirp`), written out
   here as `port`: nothing where the path exists; else, from byte 1 on, for
   each `/` the bytes before it, and at the end the whole path.

   The empty path is left out: C reads the byte after its NUL
   (`cdir = path + 1`), which is undefined, and the theorem asks nothing of
   the port there.

   `mkdir` and `stat` are replaced by recorders (the outside world is not
   touched). A call is kept as its length, the FNV-1a hash of its bytes and
   its mode. The cases: 4000 seeded random paths of 1 to 40 bytes over
   `a`, `b`, `.` and `/`, each with and without the path existing; and
   paths of 2^20 - 1, 2^20, 2^20 + 1, 2^21 + 3, 2^26 - 1, 2^26 and
   2^26 + 5 bytes, each with no `/`, with a `/` at five places, and with
   one at both ends.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     cc -std=c11 -O2 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$B/common \
       -o mkdirp_check docs/research/mkdirp-check/mkdirp_check.c \
       $M/misc/bstr.c $M/common/common.c $M/ta/ta.c $M/ta/ta_talloc.c \
       $M/ta/ta_utils.c -lavutil -lm
     ./mkdirp_check
   With gcc 13.3 and glibc 2.39 on x86-64 it prints
     cases: 8021, mkdir calls compared: 23290, differ: 0
   and exits with 0. Built with -DPLANT, a planted bug: the copy holds at
   most 2^20 - 1 bytes of the path, as if the model's limit were the
   code's. Then the 18 cases of 2^20 bytes or more that do not exist
   differ, no shorter one does, and it exits with 1. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>

struct call {
    size_t len;
    uint64_t hash;
    unsigned mode;
};

#define MAX_CALLS 64
static struct call c_calls[MAX_CALLS], r_calls[MAX_CALLS];
static int c_n, r_n;
static bool path_exists;

static uint64_t fnv(const char *s, size_t n)
{
    uint64_t h = 1469598103934665603u;
    for (size_t i = 0; i < n; i++)
        h = (h ^ (unsigned char)s[i]) * 1099511628211u;
    return h;
}

static void record(struct call *calls, int *n, const char *s, size_t len, unsigned mode)
{
    if (*n < MAX_CALLS)
        calls[*n] = (struct call){len, fnv(s, len), mode};
    (*n)++;
}

static int check_mkdir(const char *path, unsigned mode)
{
    record(c_calls, &c_n, path, strlen(path), mode);
    return 0;
}

static int check_stat(const char *path, struct stat *st)
{
    (void)path;
    memset(st, 0, sizeof(*st));
    return path_exists ? 0 : -1;
}

/* After the system headers, so that only path_utils.c's own calls change.
   `stat (` is the call; `struct stat` stays the type. */
#define mkdir(path, mode) check_mkdir(path, mode)
#define stat(path, st) check_stat(path, st)
#ifdef PLANT
#include "mpv_talloc.h"
#undef talloc_strdup
#define talloc_strdup(ctx, s) talloc_strndup(ctx, s, ((size_t)1 << 20) - 1)
#endif
#include "misc/path_utils.c"
#undef mkdir
#undef stat

/* The port's `mp_mkdirp`, on the `len` bytes at `dir`. */
static void port(const char *dir, size_t len)
{
    if (path_exists || len == 0)
        return;
    size_t cdir = 1;
    for (;;) {
        const char *slash = cdir <= len ? memchr(dir + cdir, '/', len - cdir) : NULL;
        if (!slash) {
            record(r_calls, &r_n, dir, len, 0777);
            return;
        }
        record(r_calls, &r_n, dir, (size_t)(slash - dir), 0777);
        cdir = (size_t)(slash - dir) + 1;
    }
}

static long cases, compared, differ;

static void one(char *dir, size_t len, bool exists)
{
    path_exists = exists;
    c_n = r_n = 0;
    mp_mkdirp(dir);
    port(dir, len);
    cases++;
    bool same = c_n == r_n && c_n <= MAX_CALLS;
    for (int i = 0; same && i < c_n; i++) {
        compared++;
        same = c_calls[i].len == r_calls[i].len && c_calls[i].hash == r_calls[i].hash &&
               c_calls[i].mode == r_calls[i].mode;
    }
    if (!same) {
        differ++;
        if (differ <= 20)
            printf("differ: %zu bytes, exists %d: C made %d calls, the port %d\n", len,
                   (int)exists, c_n, r_n);
    }
}

static uint64_t seed = 0x9e3779b97f4a7c15u;

static uint64_t next(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
}

int main(void)
{
    static const char letters[] = "ab./";
    char small[41];
    for (int i = 0; i < 4000; i++) {
        size_t len = 1 + next() % 40;
        for (size_t k = 0; k < len; k++)
            small[k] = letters[next() % 4];
        small[len] = 0;
        one(small, len, false);
        one(small, len, true);
    }

    static const size_t sizes[] = {
        ((size_t)1 << 20) - 1, (size_t)1 << 20, ((size_t)1 << 20) + 1, ((size_t)1 << 21) + 3,
        ((size_t)1 << 26) - 1, (size_t)1 << 26, ((size_t)1 << 26) + 5,
    };
    for (size_t s = 0; s < sizeof(sizes) / sizeof(sizes[0]); s++) {
        size_t len = sizes[s];
        char *big = malloc(len + 1);
        if (!big)
            return 2;
        for (int shape = 0; shape < 3; shape++) {
            memset(big, 'a', len);
            big[len] = 0;
            if (shape == 1) {
                big[1] = big[7] = big[len / 2] = big[len - 2] = '/';
                big[len / 2 + 1] = '/';
            } else if (shape == 2) {
                big[0] = big[len - 1] = '/';
            }
            one(big, len, false);
        }
        free(big);
    }

    printf("cases: %ld, mkdir calls compared: %ld, differ: %ld\n", cases, compared, differ);
    return differ ? 1 : 0;
}
