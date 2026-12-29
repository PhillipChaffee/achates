/* The contract `Equiv.Host.avFree` (equiv/Equiv/Dtor.lean;
   src/equiv/calleefn.rs, `av_free`), checked against the system's
   libavutil.

   The contract, in plain words: `av_free (p)`, on NULL or a pointer to no
   block of the model's memory, returns and writes no byte of the model's
   memory; or the C is undefined, on a pointer that libavutil did not
   allocate. The model's memory is what mpv's own code allocates, its
   static objects and its locals. What `av_free` gives back is a block
   libavutil made, which the model does not hold.

   Its one caller in stream/ is `priv_destructor` of stream_aes_ctr.c,
   which talloc runs when it frees the stream's record:
     static void priv_destructor (void *ptr)
     { struct priv *p = ptr; av_free (p->aes); }
   `aes` is NULL or what `av_aes_alloc` returned
   (docs/research/destructor-check/destructor_check.py checks that on the
   emitted C).

   The check: 2000 rounds. Each fills blocks of many sizes from malloc, a
   static block and a local one with random bytes, and copies them. Then it
   frees, as `priv_destructor` does, what the record's `aes` holds: NULL,
   an AES state that `av_aes_alloc` made and `av_aes_init` filled, or a
   block of `av_malloc`. After the call, every byte of the program's own
   blocks, the record's among them, must be as it was. The program defines
   `free` itself (libavutil's calls reach it), so the check also counts
   what the call gives back: nothing for NULL, else that one block.

   Build and run, from the achates repository:
     cc -std=c11 -O2 -D_GNU_SOURCE -rdynamic -o av_free_check \
       docs/research/contract-check/av_free_check.c -lavutil
     ./av_free_check
   It prints, with gcc 13.3, glibc 2.39 and libavutil 58.29.100 on x86-64:
     av_free: 2000 calls (667 on NULL), 0 stray writes, 0 other frees
   and exits with 0. Built with -DPLANT=1, a planted bug: the destructor
   calls `av_freep (&p->aes)`, which also stores NULL in the record. Then
   it prints
     av_free: 2000 calls (667 on NULL), 1333 stray writes, 0 other frees
   and exits with 1. Built with -DPLANT=2, a planted bug: it frees the
   record in place of its `aes`. Then it prints
     av_free: 2000 calls (667 on NULL), 0 stray writes, 2000 other frees
   and exits with 1. */
#include <libavutil/aes.h>
#include <libavutil/mem.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void __libc_free(void *ptr);

/* What the call under test gives back: how many blocks, and the last.
   While `held` is set, nothing is freed for real, so that the check can
   still read what was given back by mistake. */
static int counting, n_freed;
static void *last_freed;

void free(void *ptr)
{
    if (counting && ptr) {
        n_freed++;
        last_freed = ptr;
        return;
    }
    __libc_free(ptr);
}

struct priv {
    void *inner;
    struct AVAES *aes;
    uint8_t iv[16];
};

/* stream_aes_ctr.c's destructor. */
static void priv_destructor(void *ptr)
{
    struct priv *p = ptr;
#if defined(PLANT) && PLANT == 1
    av_freep(&p->aes);
#elif defined(PLANT) && PLANT == 2
    av_free(p);
#else
    av_free(p->aes);
#endif
}

enum { ROUNDS = 2000, BLOCKS = 24 };

static uint8_t in_static[512];

static void fill(void *at, size_t n)
{
    for (size_t i = 0; i < n; i++)
        ((uint8_t *)at)[i] = (uint8_t)(rand() >> 7);
}

int main(void)
{
    static uint8_t copies[BLOCKS + 3][1 << 13];
    int nulls = 0, strays = 0, others = 0;
    srand(1);
    for (int round = 0; round < ROUNDS; round++) {
        uint8_t in_local[256];
        struct priv *p = malloc(sizeof(*p));
        void *at[BLOCKS + 3] = {in_static, in_local, p};
        size_t size[BLOCKS + 3] = {sizeof(in_static), sizeof(in_local), sizeof(*p)};
        for (int i = 3; i < BLOCKS + 3; i++) {
            size[i] = 1 + (size_t)rand() % ((size_t)1 << (i % 13));
            at[i] = malloc(size[i]);
            if (!at[i])
                abort();
        }
        for (int i = 0; i < BLOCKS + 3; i++)
            fill(at[i], size[i]);
        uint8_t key[32];
        fill(key, sizeof(key));
        switch (round % 3) {
        case 0:
            p->aes = NULL;
            nulls++;
            break;
        case 1:
            p->aes = av_aes_alloc();
            if (!p->aes || av_aes_init(p->aes, key, 128 + 64 * (round % 9 / 3), 0) < 0)
                abort();
            break;
        default:
            p->aes = av_malloc(1 + (size_t)rand() % 4096);
            if (!p->aes)
                abort();
            break;
        }
        void *aes = p->aes;
        for (int i = 0; i < BLOCKS + 3; i++)
            memcpy(copies[i], at[i], size[i]);

        counting = 1;
        n_freed = 0;
        last_freed = NULL;
        priv_destructor(p);
        counting = 0;

        int stray = 0;
        for (int i = 0; i < BLOCKS + 3; i++)
            stray |= memcmp(copies[i], at[i], size[i]) != 0;
        strays += stray;
        others += n_freed != (aes != NULL) || last_freed != aes;
        av_free(aes);
        for (int i = 2; i < BLOCKS + 3; i++)
            free(at[i]);
    }
    printf("av_free: %d calls (%d on NULL), %d stray writes, %d other frees\n", ROUNDS, nulls,
           strays, others);
    return strays || others;
}
