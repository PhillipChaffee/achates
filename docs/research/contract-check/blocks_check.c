/* What the clauses on the objects a callee leaves claim of libc's getcwd,
   stat and getenv and of mpv's ta_asprintf (equiv/Equiv/KinVa.lean:
   `getcwdBlocks`, `statBlocks`, `getenvBlocks`, `taAsprintfBlocks`; in words
   in src/equiv/links_clause.rs). A theorem about a function that frees a
   talloc context takes them. The clauses claim that a call
     1. leaves every talloc allocation of the program allocated, at the same
        parent, with the same destructor, size and bytes,
     2. for getcwd and stat, has given back all memory it took,
     3. for getenv, returns NULL or a string of the environment, no
        allocation of the program,
     4. for ta_asprintf, makes one allocation, under the parent it is handed,
        with no destructor and no child, and returns that one.
   The check makes a tree of 40 allocations, some with a destructor, makes
   each call many times (in a short and in a long directory, with room and
   without, on paths and names that are there and that are not, and for
   texts of 0 to 20000 bytes), and looks at the headers of ta.c after each,
   and at how many allocations there are.
   Build and run, with $MPV the source tree of mpv 0.41 and $BUILD its
   build directory (for config.h):
     cc -std=c11 -D_GNU_SOURCE -O2 -I$MPV -I$BUILD -o blocks_check \
        blocks_check.c $MPV/ta/ta_utils.c
     ./blocks_check
   With gcc 13.3 and glibc 2.39 on x86-64 it prints
     80000 calls, 0 differ
   Built with -DPLANT=1 to 5, a planted bug in the call checked: a getcwd
   that keeps a copy of the path, a getenv that returns a copy of the
   string, and a ta_asprintf that sets a destructor, that puts the text
   beside its parent, or that writes it into an allocation that was there.
   Each makes the check fail. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

/* The headers, which ta.c keeps to itself. */
#include "ta/ta.c"

#ifndef PLANT
#define PLANT 0
#endif

/* How many allocations there are: glibc's own calls come here too. */
static long live;
extern void *__libc_malloc(size_t), *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void __libc_free(void *);
void *malloc(size_t n) { live++; return __libc_malloc(n); }
void *calloc(size_t n, size_t s) { live++; return __libc_calloc(n, s); }
void *realloc(void *p, size_t n) { live += !p; return __libc_realloc(p, n); }
void free(void *p) { live -= p != NULL; __libc_free(p); }

enum { NODES = 40, MAXTEXT = 20000 };

static char *node[NODES], kept[NODES][400];
static size_t size[NODES];
static int up[NODES];
static void on_free(void *p) { (void)p; }

static uint64_t seed = 88172645463325252ull;
static unsigned rnd(unsigned n)
{
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return (unsigned)(seed % n);
}

/* The parent of an allocation: only a first child has a pointer to it. */
static struct ta_header *parent_of(struct ta_header *h)
{
    while (h->prev)
        h = h->prev;
    return h->parent;
}

static bool has_destructor(int i) { return i % 3 == 0; }

/* Claim 1. */
static bool same_tree(void)
{
    for (int i = 0; i < NODES; i++) {
        struct ta_header *h = get_header(node[i]);
        struct ta_header *want = up[i] < 0 ? NULL : get_header(node[up[i]]);
        if (parent_of(h) != want || h->size != size[i] ||
            h->destructor != (has_destructor(i) ? on_free : NULL) ||
            memcmp(node[i], kept[i], size[i]))
            return false;
    }
    return true;
}

static int children(struct ta_header *h)
{
    int n = 0;
    for (h = h->child; h; h = h->next)
        n++;
    return n;
}

static char *c_getcwd(char *buf, size_t n)
{
    char *r = getcwd(buf, n);
#if PLANT == 1
    if (r)
        r = strdup(r) ? r : r;
#endif
    return r;
}

static char *c_getenv(const char *name)
{
    char *r = getenv(name);
#if PLANT == 2
    r = r ? strdup(r) : r;
#endif
    return r;
}

static char *c_asprintf(int parent, const char *a, const char *b)
{
    char *p = node[parent];
#if PLANT == 4
    p = up[parent] < 0 ? NULL : node[up[parent]];
#endif
    char *r = ta_asprintf(p, "%s/%s", a, b);
#if PLANT == 3
    ta_set_destructor(r, on_free);
#elif PLANT == 5
    if (ta_get_size(r) <= size[1]) {
        strcpy(node[1], r);
        ta_free(r);
        r = node[1];
    }
#endif
    return r;
}

extern char **environ;

static bool in_environment(const char *p)
{
    for (char **e = environ; *e; e++) {
        if (p >= *e && p <= *e + strlen(*e))
            return true;
    }
    return false;
}

int main(void)
{
    static char text[MAXTEXT + 1], longer[2 * MAXTEXT + 2], buf[8192];
    long bad = 0, calls = 0;
    char dir[] = "/tmp/blocks_checkXXXXXX";
    if (!mkdtemp(dir) || setenv("BLOCKS_CHECK", "some value", 1))
        return 2;
    for (int i = 0; i < NODES; i++) {
        up[i] = i && rnd(8) ? (int)rnd(i) : -1;
        size[i] = 1 + rnd(400);
        node[i] = ta_alloc_size(up[i] < 0 ? NULL : node[up[i]], size[i]);
        for (size_t j = 0; j < size[i]; j++)
            node[i][j] = kept[i][j] = (char)rnd(256);
        if (has_destructor(i))
            ta_set_destructor(node[i], on_free);
    }
    memset(text, 'x', MAXTEXT);
    /* A path of 200-byte names, up to glibc's own way to find it. */
    char name[201];
    memset(name, 'd', 200);
    name[200] = 0;
    int depth = 0;
    for (long i = 0; i < 20000; i++) {
        if (i % 400 == 0) {
            if (chdir(i ? "." : dir) || (i && (mkdir(name, 0700) || chdir(name))))
                return 2;
            depth += i != 0;
        }
        long used = live;
        char *r = c_getcwd(buf, rnd(4) ? sizeof(buf) : 1 + rnd(300));
        bool ok = (!r || r == buf) && live == used && same_tree();

        struct stat st;
        used = live;
        const char *paths[] = {"/", ".", "", "/no/such", "/etc/passwd/x", name, dir};
        stat(paths[rnd(7)], &st);
        ok = ok && live == used && same_tree();

        const char *names[] = {"PATH", "BLOCKS_CHECK", "", "NO_SUCH_NAME", "PATH=", "PWD"};
        r = c_getenv(names[rnd(6)]);
        ok = ok && (!r || in_environment(r)) && same_tree();

        int parent = rnd(NODES);
        size_t len = rnd(8) ? rnd(300) : rnd(MAXTEXT);
        const char *a = text + MAXTEXT - len, *b = names[rnd(6)];
        int before = children(get_header(node[parent]));
        used = live;
        r = c_asprintf(parent, a, b);
        struct ta_header *h = get_header(r);
        ok = ok && same_tree();
        for (int k = 0; k < NODES; k++)
            ok = ok && r != node[k];
        ok = ok && parent_of(h) == get_header(node[parent]) && !h->destructor && !h->child &&
             children(get_header(node[parent])) == before + 1 &&
             live == used + 1;
        sprintf(longer, "%s/%s", a, b);
        ok = ok && !strcmp(r, longer);
        if (r != node[1])
            ta_free(r);
        calls += 4;
        if (!ok && bad++ < 3)
            printf("round %ld differs\n", i);
    }
    /* The directories, from the innermost. */
    while (depth--) {
        if (chdir("..") || rmdir(name))
            return 2;
    }
    if (chdir("/") || rmdir(dir))
        return 2;
    printf("%ld calls, %ld differ\n", calls, bad);
    return bad != 0;
}
