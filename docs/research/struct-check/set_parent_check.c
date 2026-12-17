/* The C model's ta_set_parent (lean/Achates/Talloc.lean), which the open2
   theorems use (stream_bstr_open2 moves the data's allocation under its
   new `priv`), against mpv's talloc (ta/ta.c), which this file runs.
   The model keeps one parent per allocation and frees an allocation with
   every live allocation whose chain of parents reaches it
   (`descendants`); ta.c keeps a list of children per allocation, with the
   parent stored only in the first child of each list. The claim, in
   plain words: for any run of allocations under a parent or none,
   ta_set_parent calls and frees, where no ta_set_parent makes an
   allocation its own ancestor (a cycle, which ta.c cannot free and its
   own comment says is not allowed),
   - ta_set_parent (NULL, p) changes nothing;
   - ta_set_parent (x, p) makes p the parent of x, or none for p NULL,
     and changes no byte of any allocation and no other parent;
   - each ta_free releases exactly the allocations the model's
     `descendants` gives for the parents the model kept.
   The check runs 2000 random runs of 200 steps each on both, seen through
   destructors on the ta.c side (which the model does not take: they only
   observe here), and compares each free's set and every allocation's
   bytes. From an empty directory, with M=rmpv/formal/.mpv and
   B=rmpv/formal/.mpv-build:
     cc -std=c11 -O2 -I$B -I$M -D_FILE_OFFSET_BITS=64 -D_GNU_SOURCE \
        -o set_parent_check <this file> $M/ta/ta.c -lpthread
     ./set_parent_check
   It prints, and exits with 0:
     set_parent: 2000 runs, 400000 steps, 0 differ
   Built with -DPLANT, the model keeps the old parent where the new one is
   NULL, a planted bug: it prints 4861 differ and exits with 1. */
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ta/ta.h"

enum { NODES = 64, STEPS = 200, RUNS = 2000, SIZE = 8 };

/* The ta.c side: each node's allocation, or NULL once freed. */
static unsigned char *real[NODES];
/* Set by a node's destructor when ta.c frees it. */
static bool freed[NODES];

/* The model: each node's parent (-1 for none), and whether it is live. */
static int parent[NODES];
static bool live[NODES];
static int count;

static unsigned rng = 12345;
static unsigned next(void) {
    rng = rng * 1103515245u + 12345u;
    return rng >> 8;
}

/* The live node whose allocation `p` is: malloc may give a freed node's
   address to a new one. */
static int node_of(void *p) {
    for (int i = 0; i < count; i++)
        if (live[i] && real[i] == p)
            return i;
    return -1;
}

static void on_free(void *p) {
    int i = node_of(p);
    if (i >= 0)
        freed[i] = true;
}

/* A live node at random, or -1. */
static int pick(void) {
    int live_n = 0;
    for (int i = 0; i < count; i++)
        live_n += live[i];
    if (live_n == 0)
        return -1;
    int k = (int)(next() % (unsigned)live_n);
    for (int i = 0; i < count; i++)
        if (live[i] && k-- == 0)
            return i;
    return -1;
}

/* Whether `a` is `b` or an ancestor of `b` in the model. */
static bool ancestor(int a, int b) {
    for (int i = b, hops = 0; i >= 0 && hops <= NODES; i = parent[i], hops++)
        if (i == a)
            return true;
    return false;
}

/* The model's `descendants` of `root`: every live node whose chain of
   parents reaches it, `root` included, one generation a pass. */
static void descendants(int root, bool *out) {
    memset(out, 0, sizeof(bool) * NODES);
    out[root] = true;
    for (int pass = 0; pass < count; pass++)
        for (int i = 0; i < count; i++)
            if (live[i] && parent[i] >= 0 && out[parent[i]])
                out[i] = true;
}

/* The model's ta_set_parent of node `x` to `p` (-1 for NULL). */
static void model_set_parent(int x, int p) {
#ifdef PLANT
    if (p < 0)
        return;
#endif
    parent[x] = p;
}

static long differ;

/* Every live node's bytes are still its own. */
static void check_bytes(void) {
    for (int i = 0; i < count; i++) {
        if (!live[i])
            continue;
        for (int j = 0; j < SIZE; j++)
            if (real[i][j] != (unsigned char)(i * 7 + j)) {
                differ++;
                return;
            }
    }
}

static void step(void) {
    unsigned what = next() % 4;
    if (what == 0 && count < NODES) {
        /* An allocation under a live node, or under none. */
        int p = next() % 3 ? pick() : -1;
        int i = count++;
        real[i] = ta_alloc_size(p >= 0 ? real[p] : NULL, SIZE);
        for (int j = 0; j < SIZE; j++)
            real[i][j] = (unsigned char)(i * 7 + j);
        ta_set_destructor(real[i], on_free);
        freed[i] = false;
        live[i] = true;
        parent[i] = p;
    } else if (what <= 2) {
        /* ta_set_parent (x, p), with x or p NULL at times; no cycle. */
        int x = next() % 8 ? pick() : -1;
        int p = next() % 4 ? pick() : -1;
        if (x >= 0 && p >= 0 && ancestor(x, p))
            return;
        ta_set_parent(x >= 0 ? real[x] : NULL, p >= 0 ? real[p] : NULL);
        if (x >= 0)
            model_set_parent(x, p);
    } else {
        /* ta_free of a live node: the sets must agree. */
        int x = pick();
        if (x < 0)
            return;
        bool want[NODES];
        descendants(x, want);
        for (int i = 0; i < count; i++)
            freed[i] = false;
        ta_free(real[x]);
        for (int i = 0; i < count; i++) {
            if (live[i] && freed[i] != want[i])
                differ++;
            if (freed[i])
                live[i] = false;
        }
    }
    check_bytes();
}

/* Frees what is left of a run in ta.c, one allocation at a time. */
static void free_rest(void) {
    for (int i = 0; i < count; i++) {
        if (!live[i])
            continue;
        for (int k = 0; k < count; k++)
            freed[k] = false;
        ta_free(real[i]);
        for (int k = 0; k < count; k++)
            if (freed[k])
                live[k] = false;
    }
}

int main(void) {
    long steps = 0;
    for (int run = 0; run < RUNS; run++) {
        count = 0;
        for (int s = 0; s < STEPS; s++, steps++)
            step();
        free_rest();
    }
    printf("set_parent: %d runs, %ld steps, %ld differ\n", RUNS, steps, differ);
    return differ != 0;
}
