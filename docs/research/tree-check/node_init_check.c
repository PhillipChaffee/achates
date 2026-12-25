/* What the template for the maker of a tagged tree's node
   (src/equiv/tree_make.rs, equiv/Equiv/TreeBuild.lean) claims and assumes
   of `node_init`, checked against mpv's own misc/node.c and ta/ta.c
   (rmpv formal/.mpv), compiled as they are.

   The claims, each checked for every tag of the enum and a few values
   outside it, with no parent, an array parent and a map parent; the
   port's result is written in each case from the port's code (rmpv
   crates/misc/src/node.rs, `node_init` and `zero_node`):
   * where the port fails (a tag `node_init` does not take, or a parent
     that is no array and no map), the C side stops at `mp_assert`;
   * else the node at `dst` holds the tag and what the port's node holds:
     nothing, a 0, or a pointer to a zeroed `struct mpv_node_list` or
     `struct mpv_byte_array` (no element, no byte);
   * the call writes the 16 bytes at `dst` and nothing else that was
     there (the bytes around `dst` and the parent node are as they were),
     frees nothing, and allocates only that one struct, a talloc
     allocation whose parent is the pointer the parent node's union holds
     (none without a parent).

   The hypothesis (`Equiv.Host.Writable m dst 16 8`): `dst` points to
   room for a node, 16 bytes aligned to 8 of an object alive at the call.
   mpv's callers in misc/node.c give it: `node_array_add` and
   `node_map_badd` pass `&list->values[list->num]` after they grew the
   array past `num`. The check builds misc/node.c as a shared object
   (node_lib.c), so that its calls to `node_init` come to the `node_init`
   of this file first, which checks the room and then calls mpv's.

   Build and run, from the achates repository, next to rmpv:
     M=../rmpv/formal/.mpv B=../rmpv/formal/.mpv-build
     D=docs/research/tree-check
     F="-std=c11 -D_GNU_SOURCE -I$B -I$M -I$M/include -I$M/ta -I$B/common"
     cc $F -O0 -fPIC -shared -o libnode.so $D/node_lib.c
     cc $F -O2 -rdynamic \
       -Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free \
       -o node_init_check $D/node_init_check.c $M/ta/ta.c \
       $M/ta/ta_talloc.c $M/ta/ta_utils.c $M/misc/bstr.c \
       $M/common/common.c ./libnode.so -Wl,-rpath,. -ldl -lavutil -lm
     ./node_init_check
   It prints, with gcc 13.3 and glibc 2.39 on x86-64, "yes" for each
   case and then the count, and exits 0.

   The planted bugs, each of which must make it exit 1:
   * -DPLANT on node_init_check.c: the check claims the allocation has no
     talloc parent, also where the node is made under a parent node;
   * -DPLANT_GROW on node_lib.c: mpv's adders do not grow the array, so
     `node_init` is called with no room at `dst`. */
#include <dlfcn.h>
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
#include "ta/ta.h"

void *__real_malloc(size_t n);
void *__real_calloc(size_t n, size_t m);
void *__real_realloc(void *p, size_t n);
void __real_free(void *p);

static long mallocs, frees;

void *__wrap_malloc(size_t n) { mallocs++; return __real_malloc(n); }
void *__wrap_calloc(size_t n, size_t m) { mallocs++; return __real_calloc(n, m); }
void *__wrap_realloc(void *p, size_t n)
{
    if (!p)
        mallocs++;
    return __real_realloc(p, n);
}
void __wrap_free(void *p)
{
    if (p)
        frees++;
    __real_free(p);
}

/* The objects this file made for `dst`: each a whole node. */
static const struct mpv_node *roots[8];
static int n_roots;
static int no_room;

static bool has_room(const struct mpv_node *dst, const struct mpv_node *parent)
{
    if ((uintptr_t)dst % _Alignof(struct mpv_node))
        return false;
    for (int i = 0; i < n_roots; i++) {
        if (roots[i] == dst)
            return true;
    }
    if (!parent || !parent->u.list || !parent->u.list->values)
        return false;
    const char *lo = (const char *)parent->u.list->values;
    const char *at = (const char *)dst;
    size_t size = ta_get_size(parent->u.list->values);
    return at >= lo && (size_t)(at - lo) + sizeof(*dst) <= size;
}

/* Every call of `node_init`, this file's and misc/node.c's, comes here. */
void node_init(struct mpv_node *dst, int format, struct mpv_node *parent)
{
    static void (*real)(struct mpv_node *, int, struct mpv_node *);
    if (!real)
        real = (void (*)(struct mpv_node *, int, struct mpv_node *))dlsym(RTLD_NEXT, "node_init");
    if (!has_room(dst, parent)) {
        no_room++;
        return;
    }
    real(dst, format, parent);
}

/* What the port's node holds. */
enum held { FAILS, NOTHING, ZERO, LIST, BYTES };

/* `zero_node` and the asserts of the port's `node_init`. */
static enum held port(int format, int parent_format)
{
    if (parent_format >= 0 && parent_format != MPV_FORMAT_NODE_ARRAY &&
        parent_format != MPV_FORMAT_NODE_MAP)
        return FAILS;
    switch (format) {
    case MPV_FORMAT_NONE: return NOTHING;
    case MPV_FORMAT_FLAG:
    case MPV_FORMAT_INT64:
    case MPV_FORMAT_DOUBLE: return ZERO;
    case MPV_FORMAT_NODE_ARRAY:
    case MPV_FORMAT_NODE_MAP: return LIST;
    case MPV_FORMAT_BYTE_ARRAY: return BYTES;
    default: return FAILS;
    }
}

static bool aborts(int format, struct mpv_node *parent)
{
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
        if (!freopen("/dev/null", "w", stderr))
            _exit(2);
        struct mpv_node dst;
        roots[n_roots++] = &dst;
        node_init(&dst, format, parent);
        _exit(0);
    }
    int status = 0;
    waitpid(pid, &status, 0);
    return WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT;
}

static bool zeroed(const void *p, size_t n)
{
    const unsigned char *b = p;
    for (size_t i = 0; i < n; i++) {
        if (b[i])
            return false;
    }
    return true;
}

/* Whether the talloc parent of `child`, the allocation made last, is
   `owner`: ta keeps the parent in the child made last, so read it before
   the probe, a new allocation under `owner`, takes that place. */
static bool owned_by(void *child, void *owner)
{
    void *parent = ta_get_parent(child);
    void *probe = ta_alloc_size(owner, 0);
    bool same = probe && ta_get_parent(probe) == parent;
    ta_free(probe);
    return same;
}

/* Whether the pointer in the node's union, whichever member holds it,
   points to a zeroed talloc allocation of `size` bytes under `owner`. */
static bool pointee_is(const struct mpv_node *node, void *owner, size_t size)
{
    void *made;
    memcpy(&made, &node->u, sizeof(made));
    return made && owned_by(made, owner) && ta_get_size(made) == size && zeroed(made, size);
}

/* One case: `parent_format` is -1 for no parent. */
static bool agrees(int format, int parent_format)
{
    struct mpv_node parent = {.format = MPV_FORMAT_NONE};
    struct mpv_node *pp = NULL;
    void *owner = NULL;
    if (parent_format >= 0) {
        roots[0] = &parent;
        n_roots = 1;
        if (parent_format == MPV_FORMAT_NODE_ARRAY || parent_format == MPV_FORMAT_NODE_MAP)
            node_init(&parent, parent_format, NULL);
        else
            parent.format = parent_format;
        pp = &parent;
        owner = parent.u.list;
#ifdef PLANT
        owner = NULL;
#endif
    }
    struct mpv_node before = parent;
    enum held want = port(format, parent_format);
    if (want == FAILS) {
        n_roots = 0;
        return aborts(format, pp);
    }
    struct {
        unsigned char lo[16];
        struct mpv_node dst;
        unsigned char hi[16];
    } s;
    memset(&s, 0xA5, sizeof(s));
    unsigned char guard[16];
    memset(guard, 0xA5, sizeof(guard));
    roots[0] = &s.dst;
    n_roots = 1;
    long m0 = mallocs, f0 = frees;
    node_init(&s.dst, format, pp);
    long made = mallocs - m0, freed = frees - f0;
    bool ok = (int)s.dst.format == format && freed == 0 &&
              !memcmp(s.lo, guard, 16) && !memcmp(s.hi, guard, 16) &&
              (!pp || !memcmp(&before, &parent, sizeof(parent)));
    switch (want) {
    case NOTHING:
    case ZERO:
        ok = ok && made == 0 && zeroed(&s.dst.u, sizeof(s.dst.u));
        break;
    case LIST:
        ok = ok && made == 1 && pointee_is(&s.dst, owner, sizeof(struct mpv_node_list));
        break;
    case BYTES:
        ok = ok && made == 1 && pointee_is(&s.dst, owner, sizeof(struct mpv_byte_array));
        break;
    case FAILS:
        break;
    }
    return ok;
}

/* The adders of misc/node.c give `node_init` room at `dst`. */
static bool adders_give_room(void)
{
    struct mpv_node arr, map;
    roots[0] = &arr;
    roots[1] = &map;
    n_roots = 2;
    node_init(&arr, MPV_FORMAT_NODE_ARRAY, NULL);
    node_init(&map, MPV_FORMAT_NODE_MAP, NULL);
    no_room = 0;
    for (int i = 0; i < 70 && !no_room; i++)
        node_array_add(&arr, i % 2 ? MPV_FORMAT_INT64 : MPV_FORMAT_NODE_ARRAY);
    for (int i = 0; i < 70 && !no_room; i++)
        node_map_add(&map, "k", i % 2 ? MPV_FORMAT_FLAG : MPV_FORMAT_NODE_MAP);
    return no_room == 0;
}

int main(void)
{
    static const int formats[] = {
        MPV_FORMAT_NONE, MPV_FORMAT_STRING, MPV_FORMAT_OSD_STRING, MPV_FORMAT_FLAG,
        MPV_FORMAT_INT64, MPV_FORMAT_DOUBLE, MPV_FORMAT_NODE, MPV_FORMAT_NODE_ARRAY,
        MPV_FORMAT_NODE_MAP, MPV_FORMAT_BYTE_ARRAY, 10, -1,
    };
    static const int parents[] = {
        -1, MPV_FORMAT_NODE_ARRAY, MPV_FORMAT_NODE_MAP, MPV_FORMAT_FLAG, MPV_FORMAT_NONE,
    };
    int cases = 0, differ = 0;
    if (sizeof(struct mpv_node) != 16 || _Alignof(struct mpv_node) != 8) {
        printf("struct mpv_node is not 16 bytes aligned to 8\n");
        differ++;
    }
    for (size_t p = 0; p < sizeof(parents) / sizeof(parents[0]); p++) {
        for (size_t f = 0; f < sizeof(formats) / sizeof(formats[0]); f++) {
            bool ok = agrees(formats[f], parents[p]);
            printf("node_init format %d parent %d: %s\n", formats[f], parents[p],
                   ok ? "yes" : "NO");
            cases++;
            differ += !ok;
        }
    }
    bool room = adders_give_room();
    printf("node_array_add, node_map_add give node_init room: %s\n", room ? "yes" : "NO");
    cases++;
    differ += !room;
    printf("%d cases, %d differ\n", cases, differ);
    return differ ? 1 : 0;
}
