/* What the template for a function that adds an element to the list of a
   tagged tree's node (src/equiv/tree_add.rs, equiv/Equiv/TreeGrow.lean)
   assumes and claims of `node_array_add`, checked against mpv's own
   misc/node.c and ta/ta.c (rmpv formal/.mpv), compiled as they are.

   The hypotheses (`Own_mpv_node`, `h_dst_keys`, `h_dst_room`), checked
   before every call on an array node that mpv's own makers built
   (`node_init`, `node_array_add`, and a string set the way
   `node_map_add_string` sets one), arrays in arrays included:
   H1 the node's union holds the start of a talloc allocation, the list,
      which does not overlap the node;
   H2 the list holds no array of keys (NULL);
   H3 it holds fewer than 2^21 - 1 elements;
   H4 its array of elements is NULL with no element, or the start of a
      talloc allocation of its own with room for the elements, which
      overlaps neither the node nor the list;
   H5 nothing an element points to, at any depth (a string, a list, its
      arrays, a byte array, its bytes), lies in the list or in the array
      of elements: the element depends on its own 16 bytes and on other
      allocations.
   For a node that is no list the template assumes that the eight bytes
   of the union are written (`node_array_add` loads `dst->u.list` before
   it tests the tag); `node_init` writes the whole node, which the check
   of `node_init` (node_init_check.c) covers.

   The claims, checked after every call:
   C1 the result is the address of the element at the old count, and the
      count is one more; the port (rmpv crates/misc/src/node.rs,
      `node_array_add`) pushes one node and returns the old length;
   C2 the elements that were there hold the bytes they held, at the new
      address where the array moved;
   C3 the new element holds the tag asked for and what `node_init` makes
      for it;
   C4 the node itself and the list's keys are as they were, and nothing
      is freed;
   C5 where the array was full it now has room for twice the old count
      and two more elements (16 bytes each: with fewer than 2^21 - 1
      elements that is under the 2^26 bytes at which the C model refuses
      an allocation), and else it is where it was;
   C6 the node is owned again (H1 to H5), and each allocation an element
      held keeps its talloc parent;
   C7 a node that is no array (each other tag), and an array node whose
      list is NULL, stops at `mp_assert`, where the port fails.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     D=docs/research/tree-check
     F="-std=c11 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$M/ta -I$B/common"
     cc $F -O2 -Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free \
       -o node_add_check $D/node_add_check.c $D/node_lib.c $M/ta/ta.c \
       $M/ta/ta_talloc.c $M/ta/ta_utils.c $M/misc/bstr.c \
       $M/common/common.c -lavutil -lm
     ./node_add_check
   It prints, with gcc 13.3 and glibc 2.39 on x86-64, "yes" for each
   part and then the count of calls checked, and exits 0.

   The planted bugs, each of which must make it exit 1:
   * -DPLANT_GROW on node_lib.c: mpv's adders do not grow the array (C5,
     or the adds crash);
   * -DPLANT_KEYS on this file: the list is given an array of keys before
     the adds (H2);
   * -DPLANT_INSIDE on this file: an element is given a string that lies
     in the array of elements (H5). */
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#include <mpv/client.h>

#include "misc/node.h"
#include "mpv_talloc.h"
#include "ta/ta.h"

void *__real_malloc(size_t n);
void *__real_calloc(size_t n, size_t m);
void *__real_realloc(void *p, size_t n);
void __real_free(void *p);

/* The live allocations of malloc, by their first byte. */
#define BLOCKS 4096
static void *blocks[BLOCKS];
static long frees;
static void *last;

static void track(void *p)
{
    last = p;
    for (int i = 0; p && i < BLOCKS; i++) {
        if (!blocks[i]) {
            blocks[i] = p;
            return;
        }
    }
}

static void untrack(void *p)
{
    for (int i = 0; p && i < BLOCKS; i++) {
        if (blocks[i] == p) {
            blocks[i] = NULL;
            return;
        }
    }
}

void *__wrap_malloc(size_t n) { void *p = __real_malloc(n); track(p); return p; }
void *__wrap_calloc(size_t n, size_t m) { void *p = __real_calloc(n, m); track(p); return p; }
void *__wrap_realloc(void *p, size_t n)
{
    void *q = __real_realloc(p, n);
    if (q) {
        untrack(p);
        track(q);
    }
    return q;
}
void __wrap_free(void *p)
{
    if (p)
        frees++;
    untrack(p);
    __real_free(p);
}

/* The bytes talloc keeps before each allocation. */
static size_t header;

/* `p` is the start of a live talloc allocation. */
static bool is_talloc(const void *p)
{
    for (int i = 0; p && i < BLOCKS; i++) {
        if (blocks[i] && (const char *)blocks[i] + header == (const char *)p)
            return true;
    }
    return false;
}

/* The start of talloc's header (ta/ta.c, `struct ta_header`): `main`
   checks on a parent and two children that it is read rightly. */
struct head {
    size_t size;
    struct head *prev, *next, *child, *parent;
};

/* The talloc parent of the allocation `p`: ta keeps it in the first of
   the children (`ta_get_parent` answers for that one only). */
static void *parent_of(const void *p)
{
    if (!p)
        return NULL;
    const struct head *h = (const struct head *)((const char *)p - header);
    while (h->prev)
        h = h->prev;
    return h->parent ? (char *)h->parent + header : NULL;
}

static bool overlap(const void *a, size_t na, const void *b, size_t nb)
{
    const char *x = a, *y = b;
    return a && b && na && nb && x < y + nb && y < x + na;
}

/* Whether what the node `n` points to, at any depth, overlaps the `size`
   bytes at `lo`; each allocation it holds is counted into `held`, up to
   `max`. */
static bool reaches(const struct mpv_node *n, const void *lo, size_t size,
                    void **held, int *n_held, int max)
{
#define HOLD(p) do { if (held && *n_held < max) held[(*n_held)++] = (void *)(p); } while (0)
    switch (n->format) {
    case MPV_FORMAT_STRING:
    case MPV_FORMAT_OSD_STRING:
        HOLD(n->u.string);
        return n->u.string && overlap(n->u.string, strlen(n->u.string) + 1, lo, size);
    case MPV_FORMAT_BYTE_ARRAY:
        HOLD(n->u.ba);
        return overlap(n->u.ba, sizeof(*n->u.ba), lo, size) ||
               (n->u.ba && overlap(n->u.ba->data, n->u.ba->size, lo, size));
    case MPV_FORMAT_NODE_ARRAY:
    case MPV_FORMAT_NODE_MAP: {
        const struct mpv_node_list *l = n->u.list;
        HOLD(l);
        if (!l)
            return false;
        if (overlap(l, sizeof(*l), lo, size) ||
            overlap(l->values, sizeof(*l->values) * (size_t)l->num, lo, size) ||
            overlap(l->keys, sizeof(*l->keys) * (size_t)l->num, lo, size))
            return true;
        for (int i = 0; i < l->num; i++) {
            if (l->keys && l->keys[i] && overlap(l->keys[i], strlen(l->keys[i]) + 1, lo, size))
                return true;
            if (reaches(&l->values[i], lo, size, NULL, n_held, 0))
                return true;
        }
        return false;
    }
    default:
        return false;
    }
#undef HOLD
}

/* The first hypothesis the array node `dst` does not meet, or 0. */
static int owned(const struct mpv_node *dst)
{
    const struct mpv_node_list *l = dst->u.list;
    if (!is_talloc(l) || overlap(dst, sizeof(*dst), l, sizeof(*l)))
        return 1;
    if (l->keys)
        return 2;
    if (l->num < 0 || l->num >= (1 << 21) - 1)
        return 3;
    size_t used = sizeof(*l->values) * (size_t)l->num;
    if (!l->values) {
        if (l->num)
            return 4;
        return 0;
    }
    size_t room = is_talloc(l->values) ? ta_get_size(l->values) : 0;
    if (room < used || !room || overlap(l->values, room, dst, sizeof(*dst)) ||
        overlap(l->values, room, l, sizeof(*l)))
        return 4;
    for (int i = 0; i < l->num; i++) {
        if (reaches(&l->values[i], l, sizeof(*l), NULL, &(int){0}, 0) ||
            reaches(&l->values[i], l->values, room, NULL, &(int){0}, 0))
            return 5;
    }
    return 0;
}

static int failed;
static long calls;

static void no(const char *what, int n)
{
    printf("no: %s (%d)\n", what, n);
    failed = 1;
}

/* What `node_init` makes for `format` under the array node `parent`. */
static bool made(const struct mpv_node *e, int format, const struct mpv_node *parent)
{
    if (e->format != format)
        return false;
    switch (format) {
    case MPV_FORMAT_NONE:
    case MPV_FORMAT_FLAG:
    case MPV_FORMAT_INT64:
    case MPV_FORMAT_DOUBLE:
        return e->u.int64 == 0;
    case MPV_FORMAT_NODE_ARRAY:
    case MPV_FORMAT_NODE_MAP:
        return is_talloc(e->u.list) && parent_of(e->u.list) == parent->u.list &&
               !e->u.list->num && !e->u.list->values && !e->u.list->keys;
    case MPV_FORMAT_BYTE_ARRAY:
        return is_talloc(e->u.ba) && parent_of(e->u.ba) == parent->u.list &&
               !e->u.ba->data && !e->u.ba->size;
    default:
        return false;
    }
}

/* One call of `node_array_add` on the array node `dst`, with the
   hypotheses checked before it and the claims after it. */
static struct mpv_node *add(struct mpv_node *dst, int format)
{
    int h = owned(dst);
    if (h) {
        no("a hypothesis does not hold before the call: H", h);
        return NULL;
    }
    struct mpv_node_list *l = dst->u.list;
    int num = l->num;
    struct mpv_node *values = l->values;
    size_t room = values ? ta_get_size(values) : 0;
    bool full = (size_t)num >= room / sizeof(*values);
    struct mpv_node node = *dst;
    struct mpv_node *old = __real_malloc(sizeof(*old) * (size_t)(num + 1));
    void *held[64];
    void *parents[64];
    int n_held = 0;
    for (int i = 0; i < num; i++) {
        old[i] = values[i];
        reaches(&values[i], NULL, 0, held, &n_held, 64);
    }
    for (int i = 0; i < n_held; i++)
        parents[i] = parent_of(held[i]);
    long frees0 = frees;

    struct mpv_node *r = node_array_add(dst, format);
    calls++;

    if (r != &l->values[num] || l->num != num + 1)
        no("C1: the result is not the element at the old count", num);
    else if (memcmp(l->values, old, sizeof(*old) * (size_t)num))
        no("C2: an element that was there changed", num);
    else if (!made(r, format, dst))
        no("C3: the new element is not what node_init makes", format);
    else if (memcmp(dst, &node, sizeof(node)) || dst->u.list != l || l->keys || frees != frees0)
        no("C4: the node or the keys changed, or something was freed", num);
    else if (full ? ta_get_size(l->values) != sizeof(*values) * 2 * ((size_t)num + 1)
                  : l->values != values)
        no("C5: the array is not grown to twice the count and two more", num);
    else if ((h = owned(dst)))
        no("C6: the node is not owned after the call: H", h);
    else {
        for (int i = 0; i < n_held; i++) {
            if (parent_of(held[i]) != parents[i])
                no("C6: an allocation an element held changed its talloc parent", i);
        }
    }
    __real_free(old);
    return failed ? NULL : r;
}

static const int formats[] = {
    MPV_FORMAT_NONE, MPV_FORMAT_FLAG, MPV_FORMAT_INT64, MPV_FORMAT_DOUBLE,
    MPV_FORMAT_NODE_ARRAY, MPV_FORMAT_NODE_MAP, MPV_FORMAT_BYTE_ARRAY,
};
#define N_FORMATS ((int)(sizeof(formats) / sizeof(formats[0])))

/* An array of `count` elements of every tag `node_init` takes, with
   strings, and arrays in the arrays it holds down to `depth`. */
static void fill(struct mpv_node *dst, int count, int depth)
{
    for (int i = 0; i < count && !failed; i++) {
        int format = formats[i % N_FORMATS];
        struct mpv_node *e = add(dst, i % 9 == 8 ? MPV_FORMAT_NONE : format);
        if (!e)
            return;
        if (i % 9 == 8) {
            /* As `node_map_add_string` sets a string. */
            e->format = MPV_FORMAT_STRING;
            e->u.string = talloc_strdup(dst->u.list, "a string");
        }
#ifdef PLANT_INSIDE
        if (i == 3) {
            dst->u.list->values[1].format = MPV_FORMAT_STRING;
            dst->u.list->values[1].u.string = (char *)&dst->u.list->values[2];
        }
#endif
        if (format == MPV_FORMAT_NODE_ARRAY && depth > 0 && i % 9 != 8)
            fill(&dst->u.list->values[i], 3 + 4 * depth, depth - 1);
    }
}

/* Whether `node_array_add` on a node of the tag `format` (with a NULL
   list where `no_list`) stops at an assertion. */
static bool aborts(int format, bool no_list)
{
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
        struct mpv_node n;
        bool string = format == MPV_FORMAT_STRING;
        node_init(&n, string ? MPV_FORMAT_NONE : format, NULL);
        if (string) {
            n.format = MPV_FORMAT_STRING;
            n.u.string = "s";
        }
        if (no_list)
            n.u.list = NULL;
        /* Past this line only `node_array_add` can stop the child. */
        if (!freopen("/dev/null", "w", stderr))
            _exit(3);
        node_array_add(&n, MPV_FORMAT_NONE);
        _exit(0);
    }
    int status = 0;
    waitpid(pid, &status, 0);
    return WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT;
}

int main(void)
{
    void *probe = ta_alloc_size(NULL, 1);
    header = (size_t)((char *)probe - (char *)last);
    void *first = ta_alloc_size(probe, 1), *second = ta_alloc_size(probe, 1);
    if (parent_of(probe) || parent_of(first) != probe || parent_of(second) != probe ||
        !is_talloc(first) || is_talloc((char *)first + 1)) {
        printf("no: talloc's header is not as this check reads it\n");
        return 1;
    }
    ta_free(probe);

    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
        struct mpv_node root;
        node_init(&root, MPV_FORMAT_NODE_ARRAY, NULL);
#ifdef PLANT_KEYS
        root.u.list->keys = talloc_zero_array(root.u.list, char *, 4);
#endif
        fill(&root, 140, 2);
        if (!failed)
            printf("yes: %ld calls on arrays that mpv's makers built meet the hypotheses and "
                   "the claims\n", calls);
        fflush(stdout);
        _exit(failed);
    }
    int status = 0;
    waitpid(pid, &status, 0);
    if (!WIFEXITED(status)) {
        printf("no: the adds crashed\n");
        return 1;
    }
    if (WEXITSTATUS(status))
        return 1;

    static const int others[] = {
        MPV_FORMAT_NONE, MPV_FORMAT_STRING, MPV_FORMAT_FLAG, MPV_FORMAT_INT64,
        MPV_FORMAT_DOUBLE, MPV_FORMAT_NODE_MAP, MPV_FORMAT_BYTE_ARRAY,
    };
    for (size_t i = 0; i < sizeof(others) / sizeof(others[0]); i++) {
        if (!aborts(others[i], false))
            no("C7: a node that is no array is taken", others[i]);
    }
    if (!aborts(MPV_FORMAT_NODE_ARRAY, true))
        no("C7: an array node with no list is taken", 0);
    if (aborts(MPV_FORMAT_NODE_ARRAY, false))
        no("C7: an array node is refused", 0);
    if (failed)
        return 1;
    printf("yes: every node that is no array, and an array with no list, stops at mp_assert\n");
    return 0;
}
