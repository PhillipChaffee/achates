/* What the templates for the functions that add a key and an element to
   the map of a tagged tree's node (src/equiv/tree_map_add.rs,
   src/equiv/tree_key_add.rs, src/equiv/tree_set.rs,
   src/equiv/tree_set_str.rs, src/equiv/tree_set_bstr.rs,
   equiv/Equiv/TreeMap.lean, equiv/Equiv/TreeCall.lean,
   equiv/Equiv/TreeSet.lean, equiv/Equiv/TreeSetStr.lean,
   equiv/Equiv/TreeSetBstr.lean) assume and claim of `node_map_badd`,
   `node_map_add`, `node_map_add_int64`, `node_map_add_double`,
   `node_map_add_flag`, `node_map_add_string` and `node_map_add_bstr`,
   and what the one for the maker of a node (src/equiv/tree_make.rs,
   equiv/Equiv/TreeMade.lean) claims of the ownership of the node
   `node_init` makes, checked against mpv's own misc/node.c and ta/ta.c
   (rmpv formal/.mpv), compiled as they are.

   The hypotheses (`Own_mpv_node`, `h_dst_keys`, `h_dst_room`, `h_key`,
   `h_key_small`, `h_key_out`), checked before every call on a map node
   that mpv's own makers built (`node_init`, `node_map_badd`,
   `node_map_add`, and a string set the way `node_map_add_string` sets
   one), maps in maps included:
   H1 the node's union holds the start of a talloc allocation, the list,
      which does not overlap the node;
   H2 the list has as many keys as elements: with elements, its array of
      keys is there and each key is a C string;
   H3 it holds fewer than 2^21 - 1 elements;
   H4 its array of elements and its array of keys are each NULL with no
      element, or the start of a talloc allocation of its own with room
      for the elements, which overlaps neither the node, nor the list,
      nor the other array;
   H5 nothing an element or a key points to, at any depth (a string, a
      list, its arrays, a byte array, its bytes), lies in the list, in
      the array of elements or in the array of keys;
   H6 the key has bytes (its start is not NULL), is shorter than 2^20,
      and its bytes lie in none of the list, the array of elements and
      the array of keys;
   H7 the string `node_map_add_string` is given (`h_val`, `h_val_small`,
      `h_val_out`) is not NULL, is shorter than 2^20, and its bytes and
      its NUL lie in none of the list, the array of elements and the
      array of keys;
   H8 the `struct bstr` `node_map_add_bstr` is given (`h_val`,
      `h_val_small`, `h_val_out`) has bytes (its start is not NULL), is
      shorter than 2^20, and its bytes lie in none of the list, the array
      of elements and the array of keys;
   H9 no element and no key of the map depends on a block of the set `Z`
      the theorems carry (`h_Z`, `Own_mpv_node .. Z`): here `Z` is the
      caller's local that holds the bytes of the key and of the value,
      and nothing an element or a key points to, at any depth, lies in
      it.

   The claims, checked after every call:
   C1 the result is the address of the element at the old count, and the
      count is one more; the port (rmpv crates/misc/src/node.rs,
      `node_map_badd`) pushes one key and one node and returns the old
      length;
   C2 the elements and the keys that were there hold the bytes they
      held, at the new address where an array moved;
   C3 the new element holds the tag asked for and what `node_init` makes
      for it, and the new key is a C string that holds the bytes of the
      key, in an allocation of its own made by the call (it was not
      there before), whose talloc parent is the list;
   C4 the node itself is as it was, and nothing is freed;
   C5 where the arrays were full each now has room for twice the old
      count and two more elements, and else each is where it was;
   C6 the node is owned again (H1 to H5), and each allocation an element
      or a key held keeps its talloc parent;
   C7 a node that is no map (each other tag), a map node whose list is
      NULL, and a key with no bytes (NULL), stop at an assertion, where
      the port fails or the theorem assumes otherwise;
   C8 each array after the call is the allocation it was before or one
      the call made (`Equiv.Tree.MapGrown`);
   C9 `node_map_add` with a C string does what `node_map_badd` does with
      the bytes before the string's NUL, and stops at an assertion on
      NULL;
   C10 after `node_map_add_int64`, `node_map_add_double` and
      `node_map_add_flag` all of the above holds but that the new
      element holds the tag of the value's type and the value: the
      integer, the 64 bits of the `double` (a NaN's too: the theorem
      leaves a NaN out only because the C model does not store one), 1
      or 0 for the flag; the port sets the element at the index its
      adder returned to the same;
   C11 after `node_map_add_string` the new element holds the tag of a
      string and a C string of the bytes before the NUL of the string
      given, in an allocation of its own made by the call, whose talloc
      parent is the list; and a NULL string stops at an assertion;
   C12 after `node_map_add_bstr` the new element holds the tag of a
      string and the bytes of the `struct bstr` given, a NUL among them
      or not, with a NUL after them, in an allocation of its own made by
      the call, whose talloc parent is the list; and a `struct bstr` with
      no bytes stops at an assertion;
   C13 no element and no key depends on a block of `Z` after the call:
      nothing an element or a key points to lies in the caller's local
      that held the bytes of the key and of the value;
   C14 a map node or an array node `node_init` made, with no parent or
      under a map, owns its list as an adder's theorem asks (H1 to H5):
      the list is a talloc allocation the call made, with no element, no
      key and neither array (`tree_made_own`).

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     D=docs/research/tree-check
     F="-std=c11 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$M/ta -I$B/common"
     cc $F -O2 -Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free \
       -o node_map_check $D/node_map_check.c $D/node_lib.c $M/ta/ta.c \
       $M/ta/ta_talloc.c $M/ta/ta_utils.c $M/misc/bstr.c \
       $M/common/common.c -lavutil -lm
     ./node_map_check
   It prints, with gcc 13.3 and glibc 2.39 on x86-64, "yes" for each
   part and then the count of calls checked, and exits 0.

   The planted bugs, each of which must make it exit 1:
   * -DPLANT_GROW on node_lib.c: mpv's adders do not grow the arrays (C5,
     or the adds crash);
   * -DPLANT_KEYS on this file: the list loses its array of keys before
     the adds (H2);
   * -DPLANT_INSIDE on this file: an element is given a string that lies
     in the array of keys (H5);
   * -DPLANT_KEY_INSIDE on this file: a call is given a key whose bytes
     lie in the array of elements (H6);
   * -DPLANT_LONG on this file: a call is given a key of 2^20 bytes
     (H6);
   * -DPLANT_VAL_INSIDE on this file: `node_map_add_string` is given a
     string that lies in the array of elements (H7);
   * -DPLANT_NOCOPY on node_lib.c: `node_map_add_string` stores the
     string it is given, not a copy (C11);
   * -DPLANT_BSTR_INSIDE on this file: `node_map_add_bstr` is given
     bytes that lie in the array of keys (H8);
   * -DPLANT_NOCOPY_BSTR on node_lib.c: `node_map_add_bstr` stores the
     start of the `struct bstr`, not a copy (C13, which C12 would catch
     too);
   * -DPLANT_LOCAL on this file: an element is given a string that lies
     in the caller's local (H9);
   * -DPLANT_ONELIST on node_lib.c: `node_init` gives every node the
     list it made first (C14);
   * -DPLANT_SET on this file: the value read back after a typed add is
     compared with another (C10). */
#include <math.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#include <mpv/client.h>

#include "misc/bstr.h"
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

/* When each was made: the count of allocations up to it. */
static long made_at[BLOCKS];
static long clock_now;

static void track(void *p)
{
    last = p;
    for (int i = 0; p && i < BLOCKS; i++) {
        if (!blocks[i]) {
            blocks[i] = p;
            made_at[i] = ++clock_now;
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


/* `p` is the start of a live talloc allocation made after the count of
   allocations was `then`. */
static bool made_since(const void *p, long then)
{
    for (int i = 0; p && i < BLOCKS; i++) {
        if (blocks[i] && (const char *)blocks[i] + header == (const char *)p)
            return made_at[i] > then;
    }
    return false;
}

/* The room of the array `p`, in bytes, or 0. */
static size_t room_of(const void *p)
{
    return is_talloc(p) ? ta_get_size((void *)p) : 0;
}

/* The first hypothesis the map node `dst` does not meet, or 0. */
static int owned(const struct mpv_node *dst)
{
    const struct mpv_node_list *l = dst->u.list;
    if (!is_talloc(l) || overlap(dst, sizeof(*dst), l, sizeof(*l)))
        return 1;
    if (l->num < 0 || l->num >= (1 << 21) - 1)
        return 3;
    if (l->num && !l->keys)
        return 2;
    for (int i = 0; i < l->num; i++) {
        if (!l->keys[i])
            return 2;
    }
    if (!l->values != !l->keys)
        return 4;
    if (!l->values)
        return l->num ? 4 : 0;
    size_t vroom = room_of(l->values), kroom = room_of(l->keys);
    if (vroom < sizeof(*l->values) * (size_t)l->num || !vroom ||
        kroom < sizeof(*l->keys) * (size_t)l->num || !kroom ||
        overlap(l->values, vroom, dst, sizeof(*dst)) || overlap(l->values, vroom, l, sizeof(*l)) ||
        overlap(l->keys, kroom, dst, sizeof(*dst)) || overlap(l->keys, kroom, l, sizeof(*l)) ||
        overlap(l->keys, kroom, l->values, vroom))
        return 4;
    for (int i = 0; i < l->num; i++) {
        const char *k = l->keys[i];
        size_t n = strlen(k) + 1;
        if (reaches(&l->values[i], l, sizeof(*l), NULL, &(int){0}, 0) ||
            reaches(&l->values[i], l->values, vroom, NULL, &(int){0}, 0) ||
            reaches(&l->values[i], l->keys, kroom, NULL, &(int){0}, 0) ||
            overlap(k, n, l, sizeof(*l)) || overlap(k, n, l->values, vroom) ||
            overlap(k, n, l->keys, kroom))
            return 5;
    }
    return 0;
}

/* The caller's local that holds the bytes of a key and of a value: the
   block of `Z`. */
static const void *local;
static size_t local_size;

/* Whether no element and no key of the map node `dst` reaches the
   caller's local (H9, C13). */
static bool local_out(const struct mpv_node *dst)
{
    const struct mpv_node_list *l = dst->u.list;
    for (int i = 0; i < l->num; i++) {
        /* A key or a string in the local is found by its first byte. */
        if (overlap(l->keys[i], 1, local, local_size) ||
            reaches(&l->values[i], local, local_size, NULL, &(int){0}, 0))
            return false;
    }
    return true;
}

/* Whether the bytes meet H6, and H8, for the map node `dst`. */
static bool key_out(const struct mpv_node *dst, struct bstr key)
{
    const struct mpv_node_list *l = dst->u.list;
    if (!key.start || key.len >= (1u << 20))
        return false;
    return !overlap(key.start, key.len, l, sizeof(*l)) &&
           !overlap(key.start, key.len, l->values, room_of(l->values)) &&
           !overlap(key.start, key.len, l->keys, room_of(l->keys));
}

static int failed;
static long calls;

static void no(const char *what, int n)
{
    printf("no: %s (%d)\n", what, n);
    failed = 1;
}

/* What `node_init` makes for `format` under the map node `parent`. */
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

/* A value for a typed add: `kind` 1 an integer, 2 a `double`, 3 a
   flag, 4 a string, 5 a `struct bstr`. */
struct typed {
    int kind;
    int64_t i;
    double d;
    bool flag;
    const char *s;
    struct bstr b;
};

/* Whether the element `e` of the list `l` holds the value `t`, a string
   in an allocation made since `then`. */
static bool set(const struct mpv_node *e, const struct typed *t,
                const struct mpv_node_list *l, long then)
{
    int64_t want = t->i;
#ifdef PLANT_SET
    want++;
#endif
    switch (t->kind) {
    case 1:
        return e->format == MPV_FORMAT_INT64 && e->u.int64 == want;
    case 2:
        return e->format == MPV_FORMAT_DOUBLE && !memcmp(&e->u.double_, &t->d, sizeof(t->d));
    case 3:
        return e->format == MPV_FORMAT_FLAG && e->u.flag == (t->flag ? 1 : 0);
    case 5:
        return e->format == MPV_FORMAT_STRING && made_since(e->u.string, then) &&
               parent_of(e->u.string) == l && ta_get_size(e->u.string) > t->b.len &&
               !memcmp(e->u.string, t->b.start, t->b.len) && !e->u.string[t->b.len];
    default:
        return e->format == MPV_FORMAT_STRING && e->u.string != t->s &&
               made_since(e->u.string, then) && parent_of(e->u.string) == l &&
               !strcmp(e->u.string, t->s);
    }
}

/* Whether the string meets H7 for the map node `dst`. */
static bool val_out(const struct mpv_node *dst, const char *s)
{
    const struct mpv_node_list *l = dst->u.list;
    if (!s)
        return false;
    /* Within the blocks the tracker knows, so that a string in one of
       them is not read past its end. */
    if (overlap(s, 1, l, sizeof(*l)) || overlap(s, 1, l->values, room_of(l->values)) ||
        overlap(s, 1, l->keys, room_of(l->keys)))
        return false;
    size_t n = strlen(s);
    return n < (1u << 20) && !overlap(s, n + 1, l, sizeof(*l)) &&
           !overlap(s, n + 1, l->values, room_of(l->values)) &&
           !overlap(s, n + 1, l->keys, room_of(l->keys));
}

/* One call of `node_map_badd` on the map node `dst`, or of
   `node_map_add` where `cstr` is the key as a C string, or of the typed
   add of `t` where it is given, with the hypotheses checked before it
   and the claims after it. */
static struct mpv_node *add(struct mpv_node *dst, struct bstr key, const char *cstr, int format,
                            const struct typed *t)
{
    int h = owned(dst);
    if (h) {
        no("a hypothesis does not hold before the call: H", h);
        return NULL;
    }
    if (!key_out(dst, key)) {
        no("a hypothesis does not hold before the call: H", 6);
        return NULL;
    }
    if (t && t->kind == 4 && !val_out(dst, t->s)) {
        no("a hypothesis does not hold before the call: H", 7);
        return NULL;
    }
    if (t && t->kind == 5 && !key_out(dst, t->b)) {
        no("a hypothesis does not hold before the call: H", 8);
        return NULL;
    }
    if (!local_out(dst)) {
        no("a hypothesis does not hold before the call: H", 9);
        return NULL;
    }
    struct mpv_node_list *l = dst->u.list;
    int num = l->num;
    struct mpv_node *values = l->values;
    char **keys = l->keys;
    size_t vroom = room_of(values), kroom = room_of(keys);
    bool vfull = (size_t)num >= vroom / sizeof(*values);
    bool kfull = (size_t)num >= kroom / sizeof(*keys);
    struct mpv_node node = *dst;
    struct mpv_node *old = __real_malloc(sizeof(*old) * (size_t)(num + 1));
    char **oldk = __real_malloc(sizeof(*oldk) * (size_t)(num + 1));
    void *held[128];
    void *parents[128];
    int n_held = 0;
    for (int i = 0; i < num; i++) {
        old[i] = values[i];
        oldk[i] = keys[i];
        reaches(&values[i], NULL, 0, held, &n_held, 128);
        if (n_held < 128)
            held[n_held++] = keys[i];
    }
    for (int i = 0; i < n_held; i++)
        parents[i] = parent_of(held[i]);
    long frees0 = frees;
    long then = clock_now;

    struct mpv_node *r;
    if (!t) {
        r = cstr ? node_map_add(dst, cstr, format) : node_map_badd(dst, key, format);
    } else {
        if (t->kind == 1)
            node_map_add_int64(dst, cstr, t->i);
        else if (t->kind == 2)
            node_map_add_double(dst, cstr, t->d);
        else if (t->kind == 3)
            node_map_add_flag(dst, cstr, t->flag);
        else if (t->kind == 4)
            node_map_add_string(dst, cstr, t->s);
        else
            node_map_add_bstr(dst, cstr, t->b);
        r = &l->values[num];
    }
    calls++;

    const char *k = l->keys ? l->keys[num] : NULL;
    if (r != &l->values[num] || l->num != num + 1)
        no("C1: the result is not the element at the old count", num);
    else if (memcmp(l->values, old, sizeof(*old) * (size_t)num) ||
             memcmp(l->keys, oldk, sizeof(*oldk) * (size_t)num))
        no("C2: an element or a key that was there changed", num);
    else if (!local_out(dst))
        no("C13: an element or a key lies in the caller's local", num);
    else if (t && !set(r, t, l, then))
        no("C10 to C12: the new element does not hold the value given, of kind", t->kind);
    else if (!t && !made(r, format, dst))
        no("C3: the new element is not what node_init makes", format);
    else if (!made_since(k, then) || parent_of(k) != l || strlen(k) != key.len ||
             memcmp(k, key.start, key.len))
        no("C3: the new key is not a copy of the key in an allocation of its own", num);
    else if (memcmp(dst, &node, sizeof(node)) || dst->u.list != l || frees != frees0)
        no("C4: the node changed, or something was freed", num);
    else if ((vfull ? ta_get_size(l->values) != sizeof(*values) * 2 * ((size_t)num + 1)
                    : l->values != values) ||
             (kfull ? ta_get_size(l->keys) != sizeof(*keys) * 2 * ((size_t)num + 1)
                    : l->keys != keys))
        no("C5: an array is not grown to twice the count and two more", num);
    else if ((h = owned(dst)))
        no("C6: the node is not owned after the call: H", h);
    else {
        for (int i = 0; i < n_held; i++) {
            if (parent_of(held[i]) != parents[i])
                no("C6: an allocation an element or a key held changed its talloc parent", i);
        }
        if ((l->values != values && !made_since(l->values, then)) ||
            (l->keys != keys && !made_since(l->keys, then)))
            no("C8: an array moved to an allocation that was there before", num);
    }
    __real_free(old);
    __real_free(oldk);
    return failed ? NULL : r;
}

static const int formats[] = {
    MPV_FORMAT_NONE, MPV_FORMAT_FLAG, MPV_FORMAT_INT64, MPV_FORMAT_DOUBLE,
    MPV_FORMAT_NODE_ARRAY, MPV_FORMAT_NODE_MAP, MPV_FORMAT_BYTE_ARRAY,
};
#define N_FORMATS ((int)(sizeof(formats) / sizeof(formats[0])))

static char long_key[(1 << 20) + 1];

/* A map of `count` elements of every tag `node_init` takes, with
   strings, and maps in the maps it holds down to `depth`; every third
   key is given as a C string (`node_map_add`), and every seventh is a
   part of a longer string, with no NUL after it. */
static void fill(struct mpv_node *dst, int count, int depth)
{
    for (int i = 0; i < count && !failed; i++) {
        int format = formats[i % N_FORMATS];
        char name[48];
        local = name;
        local_size = sizeof(name);
        snprintf(name, sizeof(name), "key %d of depth %d and more", i, depth);
        struct bstr key = bstr0(name);
        const char *cstr = i % 3 == 0 ? name : NULL;
        if (i % 7 == 1 && !cstr)
            key.len = 5;
#ifdef PLANT_KEY_INSIDE
        if (i == 5)
            key = (struct bstr){(unsigned char *)&dst->u.list->values[1], 8};
#endif
#ifdef PLANT_LONG
        if (i == 5) {
            memset(long_key, 'k', sizeof(long_key) - 1);
            key = (struct bstr){(unsigned char *)long_key, sizeof(long_key) - 1};
        }
#endif
        /* Two in five of the adds with a C string key are typed adds. */
        struct typed ty = {0};
        if (cstr && i % 5 != 0) {
            ty.kind = 1 + (i / 3 + i / 15) % 5;
            ty.i = INT64_MIN + i;
            ty.d = i == 3 ? NAN : (i % 2 ? -0.0 : 1e300 * i);
            ty.flag = i & 1;
            ty.s = i % 2 ? "" : name;
            /* A part of the local with no NUL after it, bytes with a NUL
               among them, or no byte. */
            ty.b = i % 4 == 0 ? (struct bstr){(unsigned char *)name + 4, 5}
                 : i % 4 == 1 ? (struct bstr){(unsigned char *)"a\0b", 3}
                              : (struct bstr){(unsigned char *)name, i % 4 == 2 ? 0 : 7};
#ifdef PLANT_VAL_INSIDE
            if (ty.kind == 4)
                ty.s = (const char *)&dst->u.list->values[0];
#endif
#ifdef PLANT_BSTR_INSIDE
            if (ty.kind == 5)
                ty.b = (struct bstr){(unsigned char *)dst->u.list->keys, 8};
#endif
        }
        struct mpv_node *e = add(dst, key, cstr, i % 9 == 8 ? MPV_FORMAT_NONE : format,
                                 ty.kind ? &ty : NULL);
        if (!e)
            return;
        if (i % 9 == 8 && !ty.kind) {
            /* As `node_map_add_string` sets a string. */
            e->format = MPV_FORMAT_STRING;
            e->u.string = talloc_strdup(dst->u.list, "a string");
        }
#ifdef PLANT_INSIDE
        if (i == 3) {
            dst->u.list->values[1].format = MPV_FORMAT_STRING;
            dst->u.list->values[1].u.string = (char *)&dst->u.list->keys[2];
        }
#endif
#ifdef PLANT_LOCAL
        if (i == 3) {
            dst->u.list->values[1].format = MPV_FORMAT_STRING;
            dst->u.list->values[1].u.string = name;
        }
#endif
#ifdef PLANT_KEYS
        if (i == 3)
            dst->u.list->keys = NULL;
#endif
        if (format == MPV_FORMAT_NODE_MAP && depth > 0 && i % 9 != 8 && !ty.kind)
            fill(&dst->u.list->values[i], 3 + 4 * depth, depth - 1);
    }
}

/* Whether a node of the tag `format` that `node_init` made, under
   `parent` where it is given, owns its list (C14). */
static bool made_owned(int format, struct mpv_node *parent)
{
    long then = clock_now;
    struct mpv_node n;
    node_init(&n, format, parent);
    return !owned(&n) && made_since(n.u.list, then) && !n.u.list->num && !n.u.list->values &&
           !n.u.list->keys;
}

/* What an adder is given that it must refuse, if anything. */
enum given { FINE, NO_LIST, NO_KEY, NULL_KEY, NULL_VAL, NO_VAL };

/* Whether `node_map_badd` on a node of the tag `format` (with a NULL
   list for NO_LIST, a key with no bytes for NO_KEY), or `node_map_add`
   with NULL for NULL_KEY, or `node_map_add_string` with a NULL string
   for NULL_VAL, or `node_map_add_bstr` with no bytes for NO_VAL, stops
   at an assertion. */
static bool aborts(int format, enum given given)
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
        if (given == NO_LIST)
            n.u.list = NULL;
        /* Past this line only the adder can stop the child. */
        if (!freopen("/dev/null", "w", stderr))
            _exit(3);
        if (given == NULL_VAL)
            node_map_add_string(&n, "k", NULL);
        else if (given == NO_VAL)
            node_map_add_bstr(&n, "k", (struct bstr){0});
        else if (given == NULL_KEY)
            node_map_add(&n, NULL, MPV_FORMAT_NONE);
        else
            node_map_badd(&n, given == NO_KEY ? (struct bstr){0} : bstr0("k"), MPV_FORMAT_NONE);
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
        node_init(&root, MPV_FORMAT_NODE_MAP, NULL);
        if (!made_owned(MPV_FORMAT_NODE_MAP, NULL) || !made_owned(MPV_FORMAT_NODE_ARRAY, NULL) ||
            !made_owned(MPV_FORMAT_NODE_MAP, &root) || !made_owned(MPV_FORMAT_NODE_ARRAY, &root)) {
            no("C14: a node that node_init made does not own its list", 0);
            fflush(stdout);
            _exit(1);
        }
        fill(&root, 140, 2);
        if (!failed)
            printf("yes: %ld calls on maps that mpv's makers built meet the hypotheses and "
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
        MPV_FORMAT_DOUBLE, MPV_FORMAT_NODE_ARRAY, MPV_FORMAT_BYTE_ARRAY,
    };
    for (size_t i = 0; i < sizeof(others) / sizeof(others[0]); i++) {
        if (!aborts(others[i], FINE))
            no("C7: a node that is no map is taken", others[i]);
    }
    if (!aborts(MPV_FORMAT_NODE_MAP, NO_LIST))
        no("C7: a map node with no list is taken", 0);
    if (!aborts(MPV_FORMAT_NODE_MAP, NO_KEY))
        no("C7: a key with no bytes is taken", 0);
    if (!aborts(MPV_FORMAT_NODE_MAP, NULL_KEY))
        no("C9: a NULL C string is taken as a key", 0);
    if (!aborts(MPV_FORMAT_NODE_MAP, NULL_VAL))
        no("C11: a NULL string is taken as a value", 0);
    if (!aborts(MPV_FORMAT_NODE_MAP, NO_VAL))
        no("C12: a value with no bytes is taken", 0);
    if (aborts(MPV_FORMAT_NODE_MAP, FINE))
        no("C7: a map node is refused", 0);
    if (failed)
        return 1;
    printf("yes: every node that is no map, a map with no list, a key with no bytes, a NULL "
           "C string key, a NULL string value and a value with no bytes stop at an assertion\n");
    return 0;
}
