/* What `achates equiv` reads of the C side besides the bodies: prototypes,
   the layout of the structs they take, tagged trees, file-scope objects. */
#include "sides.h"

static const char mark[4] = "ab";
const unsigned char bytes[] = {1, 2, 3};
static const uint16_t table[3] = {1, 2, 3};
const long long wide[2] = {-1, 1};
static const char *const names[] = {"a", "b", NULL};
static const int *const spots[1] = {NULL};
static const struct blob blobs[2];
int count = 1;
extern int elsewhere;

/* What `handle->priv` points to while this file's functions run. */
struct priv {
    int64_t start, end;
    struct blob *inner;
};

int64_t handle_at(struct handle *h)
{
    struct priv *p = h->priv;
    return h->at + p->start + count + elsewhere;
}

int kind_of(const struct node *n, struct unknown *u)
{
    return u ? 0 : (int)n->kind;
}

int others(struct two_kinds *a, struct two_values *b, struct untagged *c)
{
    return a->first + b->kind + c->kind;
}

/* `const void *`, read as a struct, as `bsearch` calls it. */
int compare(const void *key, const void *entry)
{
    const struct text *a = key;
    const struct blob *b = entry;
    return a->len < b->size ? -1 : a->len > b->size;
}

/* Read as two types, used without a conversion, or read as no struct. */
size_t read_twice(const void *p)
{
    return ((const struct text *)p)->len + ((const struct blob *)p)->size;
}

bool read_or_null(const void *p) { return p && ((const struct text *)p)->len; }

int read_int(const void *p) { return *(const int *)p; }

size_t read_same(const void *p, void *q)
{
    return ((const struct text *)p)->len + ((const struct text *)p)->len +
           ((struct text *)q)->len;
}

int read_objects(int i)
{
    return mark[i & 3] + table[i & 1] + (names[i & 1] != NULL) +
           (spots[0] != NULL) + (blobs[i & 1].size != 0);
}
