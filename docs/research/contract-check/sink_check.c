/* The hypothesis `Equiv.Sink` of `mp_icy_process`'s theorem
   (equiv/Equiv/Sink.lean; src/equiv/sides/whole/icy.rs), checked on the
   one callback that mpv passes: `ring_write` of stream/stream_curl.c, whose
   text is taken from mpv's source.

   The hypothesis, in plain words: the callback `write_cb (ctx, data, len)`
   returns for every `len` up to a bound; it writes nothing but bytes of its
   own (`rs`), which are in no block that mpv's side reads the data from;
   and its bytes hold afterwards what the port's callback makes of the ones
   before. For `ring_write` the bound is the size of its buffer, its own
   bytes are the buffer and the members `tail` and `count` of its
   `struct priv`, and they are a ring: the byte `i` of the data goes to place
   `(tail + i) % size`, `tail` moves on by `len` round the ring, and `count`
   by `len`.

   The check makes 200000 calls on rings of 1 to 64 bytes at random places,
   with random lengths from 0 to the size of the ring, and compares the
   buffer, the two members, the other members, the bytes beside the buffer
   and the data. mpv's caller (`write_callback`) asks for no more than there
   is room for; the check also calls on a ring that is full, which the
   hypothesis allows.

   Build and run, from the achates repository, with mpv's source at $M:
     sed -n '/^static void ring_write(/,/^}/p' $M/stream/stream_curl.c \
       > ring_write.inc
     cc -std=c11 -O2 -I. -o sink_check \
       docs/research/contract-check/sink_check.c
     ./sink_check
   It exits with 0 when nothing differs. Built with -DPLANT=1, a planted
   bug, the data that goes round the ring is dropped; with -DPLANT=2 the
   callback writes a member beside its own; with -DPLANT=3 the lengths go to
   twice the size of the ring. Each exits with 1.

   Run on 2026-12-27: 200000 calls, 88359 round the ring, 0 differ; 88318
   differ with PLANT=1, 200000 with PLANT=2, 90495 with PLANT=3. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The members ring_write names, with others beside them. */
struct priv {
    bool paused;
    uint8_t *buffer;
    size_t buffer_size;
    size_t tail;
    size_t count;
    uint64_t request_received;
};
#define MPMIN(a, b) ((a) > (b) ? (b) : (a))

#include "ring_write.inc"

enum { MAX = 64, PAD = 128, CALLS = 200000 };

static int differ;
static void bad(const char *what)
{
    if (differ++ < 5)
        printf("  %s\n", what);
}

int main(void)
{
    srand(1);
    int round_calls = 0, full = 0;
    for (int k = 0; k < CALLS; k++) {
        uint8_t mem[PAD + MAX + PAD], want[sizeof(mem)];
        char data[2 * MAX], before[sizeof(data)];
        for (size_t i = 0; i < sizeof(mem); i++)
            want[i] = mem[i] = rand();
        for (size_t i = 0; i < sizeof(data); i++)
            before[i] = data[i] = rand();
        size_t size = 1 + rand() % MAX;
        struct priv p = {
            .paused = rand() % 2, .buffer = mem + PAD, .buffer_size = size, .tail = rand() % size,
            .count = rand() % (size + 1), .request_received = rand(),
        };
#if defined(PLANT) && PLANT == 3
        size_t len = rand() % (2 * size + 1);
#else
        size_t len = rand() % (size + 1);
#endif
        struct priv after = p;
        for (size_t i = 0; i < len; i++) {
#if defined(PLANT) && PLANT == 1
            if (p.tail + i >= size)
                break;
#endif
            want[PAD + (p.tail + i) % size] = data[i];
        }
        round_calls += p.tail + len > size;
        full += p.count + len > size;
        after.tail = (p.tail + len) % size;
        after.count = p.count + len;
        ring_write(&p, data, len);
#if defined(PLANT) && PLANT == 2
        p.request_received++;
#endif
        if (memcmp(mem + PAD, want + PAD, size))
            bad("the ring holds other bytes");
        if (memcmp(mem, want, PAD) || memcmp(mem + PAD + size, want + PAD + size, sizeof(mem) - PAD - size))
            bad("a byte beside the buffer changed");
        if (p.tail != after.tail || p.count != after.count)
            bad("another tail or count");
        if (p.paused != after.paused || p.buffer != after.buffer || p.buffer_size != after.buffer_size ||
            p.request_received != after.request_received)
            bad("another member changed");
        if (memcmp(data, before, sizeof(data)))
            bad("the data changed");
    }
    printf("ring_write: %d calls, %d of them round the ring, %d past a full ring, %d differ\n", CALLS,
           round_calls, full, differ);
    return differ != 0;
}
