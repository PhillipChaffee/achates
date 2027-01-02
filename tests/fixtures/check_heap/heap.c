/* A list and its items, which point to each other, and a ring buffer: the
   shapes of mpv's playlist and of its log. Each function is for one thing the
   check must make or look at. */
#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#include "misc/bstr.h"
#include "ta/ta.h"

struct point {
    int x, y;
};

struct item {
    struct list *list;
    int list_index;
    char *title;
    char **words;
    struct bstr text;
    char tag[8];
    unsigned kind : 3;
    bool seen;
    double weight;
    struct point at;
    int ignored;
};

struct list {
    pthread_mutex_t lock;
    struct item **items;
    int num_items;
    struct item *current;
    float scale;
    FILE *log;
};

struct ring {
    struct item **entries;
    int capacity;
    int entry0;
    int num_entries;
};

/* Takes an item out of its list; the items after it move down. */
void list_remove(struct list *l, struct item *e)
{
    assert(e->list == l);
    if (l->current == e)
        l->current = NULL;
    for (int n = e->list_index; n < l->num_items - 1; n++) {
        l->items[n] = l->items[n + 1];
        l->items[n]->list_index = n;
    }
    l->num_items -= 1;
    e->list = NULL;
    e->list_index = -1;
    ta_set_parent(e, NULL);
}

/* Frees the current item, whose members' memory goes with it. */
int list_drop(struct list *l)
{
    if (!l->current || l->current->list != l)
        return 0;
    struct item *e = l->current;
    list_remove(l, e);
    ta_free(e);
    return 1;
}

/* A new item of the record the input has too. */
struct item *item_copy(struct item *e)
{
    struct item *n = ta_zalloc_size(e->list, sizeof(*n));
    n->list = e->list;
    n->list_index = e->list_index;
    n->text = e->text;
    n->kind = e->kind + 1;
    n->seen = !e->seen;
    n->weight = e->weight * 2;
    n->at = (struct point){e->at.y, e->at.x};
    memcpy(n->tag, e->tag, sizeof(n->tag));
    return n;
}

int item_words(const struct item *e)
{
    int n = 0;
    while (e->words && e->words[n])
        n += 1;
    return n;
}

/* The item `step` places on, or null. */
struct item *item_near(struct item *e, int step)
{
    assert(step == -1 || step == 1);
    int n = e->list_index + step;
    return n >= 0 && n < e->list->num_items ? e->list->items[n] : NULL;
}

struct item *ring_read(struct ring *r)
{
    if (!r->num_entries)
        return NULL;
    struct item *e = r->entries[r->entry0];
    r->entry0 = (r->entry0 + 1) % r->capacity;
    r->num_entries -= 1;
    return e;
}

/* Writes to both streams, under the lock. */
void list_say(struct list *l, bool loud)
{
    pthread_mutex_lock(&l->lock);
    FILE *f = loud ? stderr : stdout;
    fprintf(f, "%d items\n", l->num_items);
    if (l->scale > 1)
        fwrite("big", 3, 1, stdout);
    fflush(f);
    pthread_mutex_unlock(&l->lock);
}

static int by_index(const void *a, const void *b)
{
    struct item **x = (void *)a, **y = (void *)b;
    return (*x)->list_index - (*y)->list_index;
}

void list_sort(struct list *l)
{
    qsort(l->items, l->num_items, sizeof(l->items[0]), by_index);
}

int points_sum(const struct point *p, int num_p)
{
    unsigned s = 0;
    for (int n = 0; n < num_p; n++)
        s += (unsigned)p[n].x * 3u + (unsigned)p[n].y;
    return (int)(s % 1000);
}

/* Nothing says how long `p` is. */
int point_first(const struct point *p, int want)
{
    for (int n = 0; n < 3; n++) {
        if (p[n].x == want)
            return n;
    }
    return -1;
}

/* A callback by its type takes `void *`. */
void item_forget(void *ptr)
{
    struct item *e = ptr;
    ta_free(e->title);
    e->title = NULL;
}

/* Built with `-fno-signed-zeros`: the sign of a zero may go either way. */
char *show_size(double x)
{
    x = x < 0 ? -x : x;
    return ta_asprintf(NULL, "%f", x);
}

/* The mutex by itself. */
int try_once(pthread_mutex_t *lock, void (*done)(void *))
{
    pthread_mutex_lock(lock);
    if (done)
        return 1;
    pthread_mutex_unlock(lock);
    return 0;
}

/* The clocks: the thread's own, or the one of the machine. */
long long time_spent(bool own)
{
    clockid_t id = CLOCK_MONOTONIC;
    struct timespec ts;
    if (own && pthread_getcpuclockid(pthread_self(), &id) != 0)
        return -1;
    if (clock_gettime(id, &ts) != 0)
        return -1;
    return ts.tv_sec * 1000000000LL + ts.tv_nsec;
}

int name_thread(const char *name)
{
    return pthread_setname_np(pthread_self(), name) == ERANGE;
}

/* No variable is set, and the working directory is the root. */
char *home_dir(const char *variable)
{
    char *dir = getenv(variable);
    char *buf = ta_alloc_size(NULL, 8);
    if (dir || !getcwd(buf, 8))
        buf[0] = '?';
    return buf;
}

struct tally {
    _Atomic int count;
    _Atomic bool done;
};

/* One more, unless the count is over. */
int tally_up(struct tally *t)
{
    if (atomic_load(&t->done))
        return -1;
    return atomic_fetch_add(&t->count, 1);
}

/* Leaves bytes that are no value of the members' types. */
int tally_spoil(struct tally *t)
{
    int count = atomic_load(&t->count);
    memset(t, 0xCA, sizeof(*t));
    return count;
}

/* What one call leaves in static storage is not there for the next input. */
static struct list *in_use;

bool list_use(struct list *l)
{
    if (in_use)
        return false;
    in_use = l;
    return true;
}

/* Members of other types, and a list whose length is named after it. */
enum shade { DARK, GREY = 5, LIGHT };

struct box {
    enum shade shade;
    int sides[3];
    struct point *spots;
    int spots_len;
    int other_len;
};

int box_sum(const struct box *b)
{
    unsigned s = b->shade == GREY ? 1000u : 0u;
    for (int n = 0; n < 3; n++)
        s += (unsigned)b->sides[n] * (n + 1u);
    for (int n = 0; n < b->spots_len; n++)
        s += (unsigned)b->spots[n].x + 3u * (unsigned)b->spots[n].y;
    return (int)(s % 100000);
}

enum shade box_paint(struct box *b, int other)
{
    enum shade old = b->shade;
    b->shade = old == DARK ? LIGHT : DARK;
    b->sides[1] = other;
    b->other_len = 7;
    return old;
}

/* Two locks, of one type. */
int take_both(pthread_mutex_t *a, pthread_mutex_t *b)
{
    pthread_mutex_lock(a);
    if (a == b)
        return 0;
    pthread_mutex_lock(b);
    pthread_mutex_unlock(a);
    return 1;
}
