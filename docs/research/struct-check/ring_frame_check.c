/* What mpv's stream functions do to a stream's ring buffer and to the rest
   of the memory, against what the theorems of equiv/stream claim of the C
   side since the ring round (equiv/Equiv/Ring.lean):

   R1  the ring is as long as `buffer_mask + 1`, a power of 2, and at most
       512 MiB (`STREAM_MAX_BUFFER_SIZE`) whatever the call is asked for
       (`RingAt`);
   R2  every byte of the ring before `buf_end` (in the ring's own order:
       bytes 0 .. min(buf_end, length) - 1) was written, so the C model
       holds it defined (`RingAt`'s `Region` of `s.take buf_end`);
   R3  the ring is a talloc allocation with no destructor and nothing
       under it (`TaLeaf`), so `ta_free` of it frees it alone;
   R4  the memory after is the memory before but for the stream's own
       bytes and the rings (`Rebuffered`): every other allocation keeps its
       bytes, and every allocation the call made that is still live is a
       talloc allocation with no destructor;
   R5  no other member's allocation is the ring's (`RingApart`).

   It also checks the ring against a model of the stream's bytes (M1:
   ring byte `i & buffer_mask`, for `buf_start <= i < buf_end`, is the
   source byte `buf_end - i` before where the backend stands), and
   reports whether a new ring's bytes past `buf_end` were left unwritten
   (why the relation cannot say every byte, as `BytesField` did).

   The functions are taken from stream.c as they are and run with mpv's
   talloc (ta/ta.c), included here so that every block it allocates comes
   from `poisoned_malloc`, which fills it with 0xA5 and records it. No
   backend byte is 0xA5, so a ring byte that still holds 0xA5 was never
   written.

   From an empty directory, with M=rmpv/formal/.mpv and B=rmpv/formal/.mpv-build:
     for f in 'static int ring_copy' 'static bool stream_resize_buffer' \
              'static int stream_read_unbuffered' 'static bool stream_read_more' \
              'int stream_read_partial' 'int stream_read(' 'int stream_peek' \
              'static bool stream_skip_read' 'void stream_drop_buffers' \
              'void stream_rebase_position' 'static bool stream_seek_unbuffered' \
              'bool stream_seek(' 'int64_t stream_get_size'; do
       sed -n "/^$f/,/^}/p" $M/stream/stream.c; done > stream_parts.inc
     sed -n '/^unsigned int mp_log2/,/^}/p; /^uint32_t mp_round_next_power_of_2/,/^}/p' \
       $M/common/common.c > common_parts.inc
     cc -I. -I$B -I$M -I$M/include -I$B/common -std=c11 -O2 -D_FILE_OFFSET_BITS=64 \
        -D_GNU_SOURCE -o ring_frame_check <this file>
   It prints
     resize: 2300 calls
     drop_buffers: 2409 calls
     rebase_position: 2466 calls
     read_partial: 2464 calls
     read: 2696 calls
     peek: 2636 calls
     seek: 2384 calls
     read_more: 2645 calls
     a ring asked for 600 MiB: 536870912 bytes
     new rings whose bytes past buf_end were left unwritten: 8973
     all claims hold over 20042 calls
   and exits 0. Each planted bug below, built with -DPARTS='"<file>"',
   makes it stop at the first call that breaks a claim, print what broke,
   and exit 1:
     sed 's/s->buffer_mask = new - 1;/s->buffer_mask = new;/' \
       stream_parts.inc > planted_mask.inc
         FAIL create: ring of 16 bytes, mask 16                        (R1)
     sed 's/new = mp_round_next_power_of_2(new);/;/' \
       stream_parts.inc > planted_round.inc
         FAIL resize: ring of 33526 bytes, not a power of 2            (R1)
     sed 's/memcpy(dst, &s->buffer\[pos\], copy);/memcpy(dst, \&s->buffer[pos], copy - !!copy);/' \
       stream_parts.inc > planted_copy.inc
         FAIL resize: ring byte 16211 of 131072 before buf_end 16212 unwritten   (R2)
         FAIL resize: ring byte for source byte 11859758               (M1)
     sed 's/ta_free(s->buffer);/ta_free(s->buffer); ta_free(s->path); s->path = NULL;/' \
       stream_parts.inc > planted_free.inc
         FAIL create: a block of 5 bytes was freed                     (R4)
     sed 's/new = MPMIN(new, STREAM_MAX_BUFFER_SIZE);/;/' \
       stream_parts.inc > planted_max.inc
         FAIL bound: ring of 1073741824 bytes, longer than 512 MiB     (R1)
   A block of 64 MiB or more is not poisoned: only the ring of the last
   call is one, and no byte of it is read, so it costs no memory. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Every block talloc allocates, poisoned and recorded. */
#define POISON 0xA5
#define MAX_BLOCKS 65536
static void *blocks[MAX_BLOCKS];
static int nblocks;

#define BIG ((size_t)64 << 20)
static void *poisoned_malloc(size_t n) {
    unsigned char *p = malloc(n);
    if (!p || nblocks == MAX_BLOCKS) abort();
    if (n < BIG) memset(p, POISON, n);
    blocks[nblocks++] = p;
    return p;
}

static void unrecord(void *p) {
    for (int i = 0; i < nblocks; i++)
        if (blocks[i] == p) { blocks[i] = blocks[--nblocks]; return; }
}

static void *poisoned_realloc(void *p, size_t n) {
    unrecord(p);
    void *q = realloc(p, n);
    if (!q || nblocks == MAX_BLOCKS) abort();
    blocks[nblocks++] = q;
    return q;
}

static void *poisoned_calloc(size_t k, size_t n) {
    void *p = poisoned_malloc(k * n);
    memset(p, 0, k * n);
    return p;
}

static void recorded_free(void *p) {
    if (p) unrecord(p);
    free(p);
}

#define malloc(n) poisoned_malloc(n)
#define calloc(k, n) poisoned_calloc(k, n)
#define realloc(p, n) poisoned_realloc(p, n)
#define free(p) recorded_free(p)
#include "ta/ta.c"
#undef malloc
#undef calloc
#undef realloc
#undef free

#include "common/common.h"
#include "common/msg.h"
#include "stream/stream.h"

/* The logger and the cancel test the cut-out code calls: no message, never
   cancelled. */
void mp_msg(struct mp_log *log, int lev, const char *format, ...) {
    (void)log; (void)lev; (void)format;
}
int mp_msg_level(struct mp_log *log) { (void)log; return -1; }
bool mp_cancel_test(struct mp_cancel *c) { (void)c; return false; }

/* As stream.c defines it. */
#define STREAM_MAX_BUFFER_SIZE (512 * 1024 * 1024)

#ifndef PARTS
#define PARTS "stream_parts.inc"
#endif
#include "common_parts.inc"
#include PARTS

/* The backend: a source of `SOURCE_SIZE` bytes, byte `i` of which is
   `source(i)`, never 0xA5. `src` is where it stands. One read in 50
   finds no data, as at the end of a growing file. */
#define SOURCE_SIZE ((int64_t)1 << 40)
static int64_t src;
static unsigned char source(int64_t i) { return (unsigned char)(1 + i % 100); }

static unsigned rnd_state = 12345;
static unsigned rnd(void) { rnd_state = rnd_state * 1103515245u + 12345u; return rnd_state >> 8; }

static int fill(struct stream *s, void *buf, int len) {
    (void)s;
    if (rnd() % 50 == 0) return 0;
    int n = 1 + (int)(rnd() % 5000);
    if (n > len) n = len;
    for (int i = 0; i < n; i++) ((unsigned char *)buf)[i] = source(src + i);
    src += n;
    return n;
}

static int64_t rebased; /* the source position the stream calls 0 */
static int seek_to(struct stream *s, int64_t pos) { (void)s; src = rebased + pos; return 1; }
static int64_t size_of(struct stream *s) { (void)s; return SOURCE_SIZE - rebased; }

static int fails, calls;
#define CHECK(cond, ...) do { if (!(cond)) { fails++; if (fails < 20) { \
    printf("FAIL %s: ", what); printf(__VA_ARGS__); printf("\n"); } } } while (0)

/* The user bytes of each block before a call, but the stream's and the
   ring's, which the call may write. */
struct snap { void *user; size_t n; unsigned char *bytes; };
static struct snap snaps[MAX_BLOCKS];
static int nsnaps;
static void *before[MAX_BLOCKS];
static int nbefore;

static void *user_of(void *raw) { return PTR_FROM_HEADER((struct ta_header *)raw); }

/* The parent of an allocation: talloc keeps it on the first of its
   siblings only. */
static void *parent_of(void *u) {
    for (struct ta_header *h = get_header(u); h; h = h->prev)
        if (h->parent) return PTR_FROM_HEADER(h->parent);
    return NULL;
}

static void take_snapshot(struct stream *s) {
    nsnaps = 0;
    nbefore = nblocks;
    memcpy(before, blocks, sizeof(void *) * nblocks);
    for (int i = 0; i < nblocks; i++) {
        void *u = user_of(blocks[i]);
        if (u == (void *)s || u == (void *)s->buffer) continue;
        size_t n = ((struct ta_header *)blocks[i])->size;
        snaps[nsnaps].user = u;
        snaps[nsnaps].n = n;
        snaps[nsnaps].bytes = malloc(n ? n : 1);
        memcpy(snaps[nsnaps].bytes, u, n);
        nsnaps++;
    }
}

static bool was_live(void *raw) {
    for (int i = 0; i < nbefore; i++) if (before[i] == raw) return true;
    return false;
}

static bool is_live_user(void *u) {
    for (int i = 0; i < nblocks; i++) if (user_of(blocks[i]) == u) return true;
    return false;
}

/* The claims, after a call that left the stream `s`; `fresh_ring` when
   the call made the ring it holds. */
static int tails_unwritten;
static void check(const char *what, struct stream *s) {
    calls++;
    unsigned char *ring = s->buffer;
    size_t len = ta_get_size(ring);
    struct ta_header *h = get_header(ring);
    CHECK(len == (size_t)s->buffer_mask + 1, "ring of %zu bytes, mask %u", len, s->buffer_mask); /* R1 */
    CHECK(len && (len & (len - 1)) == 0, "ring of %zu bytes, not a power of 2", len);
    CHECK(len <= STREAM_MAX_BUFFER_SIZE, "ring of %zu bytes, longer than 512 MiB", len);
    size_t upto = s->buf_end < len ? s->buf_end : len;
    for (size_t i = 0; i < upto; i++)                                     /* R2 */
        CHECK(ring[i] != POISON, "ring byte %zu of %zu before buf_end %u unwritten", i, len,
              s->buf_end);
    CHECK(h->destructor == NULL && h->child == NULL, "ring has a destructor or children"); /* R3 */
    CHECK(parent_of(ring) == (void *)s, "ring is not under the stream");
    for (int i = 0; i < nsnaps; i++) {                                     /* R4 */
        CHECK(is_live_user(snaps[i].user), "a block of %zu bytes was freed", snaps[i].n);
        if (is_live_user(snaps[i].user))
            CHECK(memcmp(snaps[i].user, snaps[i].bytes, snaps[i].n) == 0,
                  "a block of %zu bytes changed", snaps[i].n);
        free(snaps[i].bytes);
    }
    bool fresh = false;
    for (int i = 0; i < nblocks; i++) {
        if (was_live(blocks[i])) continue;
        struct ta_header *nh = blocks[i];
        CHECK(nh->destructor == NULL, "a new block has a destructor");
        if (user_of(blocks[i]) == (void *)ring) fresh = true;
    }
    if (fresh && upto < len && ring[len - 1] == POISON) tails_unwritten++;
    CHECK((unsigned char *)s->url < ring || (unsigned char *)s->url >= ring + len,
          "url in the ring");                                              /* R5 */
    CHECK((unsigned char *)s->path < ring || (unsigned char *)s->path >= ring + len,
          "path in the ring");
    for (unsigned i = s->buf_start; i < s->buf_end; i++) {                 /* M1 */
        int64_t at = src - (s->buf_end - i);
        CHECK(ring[i & s->buffer_mask] == source(at), "ring byte for source byte %lld",
              (long long)at);
        if (fails > 20) break;
    }
}

static char *dup_under(void *parent, const char *str) {
    char *p = ta_alloc_size(parent, strlen(str) + 1);
    strcpy(p, str);
    return p;
}

static struct stream *make(int requested) {
    struct stream *s = ta_zalloc_size(NULL, sizeof(struct stream));
    s->url = dup_under(s, "url");
    s->path = dup_under(s, "path");
    s->priv = ta_zalloc_size(s, 64);
    memset(s->priv, 7, 64);
    s->requested_buffer_size = requested;
    s->fill_buffer = fill;
    s->seek = seek_to;
    s->get_size = size_of;
    s->seekable = true;
    src = rebased = 0;
    const char *what = "create";
    take_snapshot(s);
    CHECK(stream_resize_buffer(s, 0, 0), "no first ring");
    check(what, s);
    return s;
}

int main(void) {
    static unsigned char out[1 << 20];
    int counts[8] = {0};
    static const char *names[8] = {"resize", "drop_buffers", "rebase_position", "read_partial",
                                   "read", "peek", "seek", "read_more"};
    /* Stops at the first call that breaks a claim: what comes after it
       may not end. */
    for (int round = 0; round < 40 && !fails; round++) {
        int requested = 1 << (4 + round % 12);
        struct stream *s = make(requested);
        for (int k = 0; k < 500 && !fails; k++) {
            int op = rnd() % 8;
            const char *what = names[op];
            take_snapshot(s);
            switch (op) {
            case 0: {
                int keep = s->buf_end - s->buf_cur + (int)(rnd() % 64);
                int new = keep + (int)(rnd() % 70000);
                stream_resize_buffer(s, keep, new);
                break;
            }
            case 1: stream_drop_buffers(s); break;
            case 2: stream_rebase_position(s); rebased = src; break;
            case 3: stream_read_partial(s, out, 1 + (int)(rnd() % 70000)); break;
            case 4: stream_read(s, out, (int)(rnd() % 70000)); break;
            case 5: stream_peek(s, (int)(rnd() % 70000)); break;
            case 6: stream_seek(s, (int64_t)(rnd() % 10000000)); break;
            case 7: stream_read_more(s, (int)(rnd() % 70000)); break;
            }
            check(what, s);
            counts[op]++;
        }
        ta_free(s);
    }
    for (int i = 0; i < 8; i++) printf("%s: %d calls\n", names[i], counts[i]);
    /* The bound: asked for more than 512 MiB, the ring is 512 MiB. */
    if (!fails) {
        struct stream *s = make(16);
        const char *what = "bound";
        take_snapshot(s);
        stream_resize_buffer(s, 0, 600 << 20);
        check(what, s);
        printf("a ring asked for 600 MiB: %zu bytes\n", ta_get_size(s->buffer));
        ta_free(s);
    }
    printf("new rings whose bytes past buf_end were left unwritten: %d\n", tails_unwritten);
    if (fails) {
        printf("%d claims failed\n", fails);
        return 1;
    }
    printf("all claims hold over %d calls\n", calls);
    return 0;
}
