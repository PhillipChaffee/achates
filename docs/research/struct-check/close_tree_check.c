/* What `Chain_free_stream` (equiv/stream/StreamEquiv/Closings.lean, written
   by src/equiv/closing.rs; `Equiv.Wraps`, `Equiv.TaTree`) says of a stream
   that `free_stream` frees, against mpv's compiled C (libmpv.a of rmpv's
   formal/.mpv-build) run with mpv's own talloc.

   The theorems of `free_stream` and of the `s_close` of stream_slice.c,
   stream_aes_ctr.c and stream_concat.c take that relation as a hypothesis.
   In plain words, of the stream and of each stream its backend keeps (the
   `inner` of a slice or an aes-ctr stream, the list of a concatenation),
   and of those they keep:
   1. each is the start of a talloc allocation with no talloc parent, the
      root of a tree of its own;
   2. no two of those trees share an allocation;
   3. a stream's tree holds no pointer into the tree of a stream it keeps
      but the pointers of its backend's record to the kept streams
      themselves (so what the stream reads is none of their blocks);
   4. the record `priv` points to, and the stream's `url`, `path` and
      `buffer`, are allocations of the stream's own tree;
   5. of the allocations of a tree that mpv's stream code makes itself, at
      most one has a destructor; it is the one `priv` points to, of at
      least 16 bytes, and never the stream. The allocations that
      `mp_log_new`, `mp_get_config_group` and `mp_cancel_new` make have
      destructors too; they are the outside world's, which the model's
      memory does not hold (equiv/Equiv/Dtor.lean), so the check learns
      their destructors from a call of each and leaves them out.
   6. the strings of a stream (`url`, `path`, `mime_type`, `lavf_type`,
      `demuxer`) and the list of a concatenation are allocations of the
      stream's own tree (`HeldBy`);
   7. the `AVIOContext` that `priv` of a stream of stream_lavf.c points to
      lies in no talloc allocation of a stream's tree, and no word of a
      tree points to it but that `priv` (`Equiv.CtxAt`).
   It also checks what the frame `Equiv.Freed` says: `free_stream` frees
   the stream's tree and the tree of each stream kept, and no other stream.

   mpv's ta/ta.c is included as it is, so the program reads talloc's own
   headers; its definitions stand in for ta.o of libmpv.a.

   Build and run (the include and library flags of the mpv build):
     B=/home/user/rmpv/formal/.mpv-build
     cc -std=gnu11 -O1 @$B/harness.rsp -o close_tree_check \
        docs/research/struct-check/close_tree_check.c $B/libmpv.a @$B/harness-link.rsp
     ./close_tree_check
   It prints, with mpv's build of formal/.mpv on x86-64:
     close tree: 9 streams freed with the 11 they keep, 2 with a destructor of its own, 2 contexts, 0 claims failed
   and exits 0. Five planted bugs, each caught:
   -DPLANT=1 puts a kept stream under the record of the stream that keeps
     it, as a backend that allocated its inner stream under itself would;
   -DPLANT=2 stores a pointer to a kept stream's `url` in the outer stream;
   -DPLANT=3 gives the outer stream's `url` a destructor;
   -DPLANT=4 gives a stream a `mime_type` of a tree of its own;
   -DPLANT=5 stores a second pointer to the context of a lavf stream.
   Each prints a count of failed claims other than 0 and exits 1. */
#include "ta/ta.c"

#include <stdbool.h>
#include <stdint.h>
#include <unistd.h>

#include "common/global.h"
#include "common/msg.h"
#include "misc/thread_tools.h"
#include "mpv/client.h"
#include "options/m_config_core.h"
#include "options/options.h"
#include "player/client.h"
#include "stream/stream.h"

#ifndef PLANT
#define PLANT 0
#endif

/* The records of the three backends that keep streams, copied from
   stream_slice.c, stream_aes_ctr.c and stream_concat.c. */
struct slice_priv {
    int64_t slice_start;
    int64_t slice_max_end;
    struct stream *inner;
};
struct aes_priv {
    struct stream *inner;
    struct AVAES *aes;
    uint8_t iv[16];
};
struct concat_priv {
    struct stream **streams;
    int num_streams;
    int64_t size;
    int cur;
};

#define MAX_ALLOCS 4096
#define MAX_STREAMS 16

struct tree {
    struct ta_header *h[MAX_ALLOCS];
    int n;
};

static int failed;
static void expect(bool ok, const char *what, const char *url) {
    if (!ok) {
        failed++;
        printf("failed: %s (%s)\n", what, url);
    }
}

static void walk(struct ta_header *h, struct tree *t) {
    if (t->n < MAX_ALLOCS)
        t->h[t->n++] = h;
    for (struct ta_header *c = h->child; c; c = c->next)
        walk(c, t);
}

/* The header of the parent of `h`: talloc keeps it in the first sibling. */
static struct ta_header *parent_of(struct ta_header *h) {
    while (h->prev)
        h = h->prev;
    return h->parent;
}

/* The allocation of `t` that the address `a` lies in, if any. */
static struct ta_header *holder(const struct tree *t, uintptr_t a) {
    for (int i = 0; i < t->n; i++) {
        uintptr_t lo = (uintptr_t)PTR_FROM_HEADER(t->h[i]);
        if (a >= lo && a < lo + (t->h[i]->size ? t->h[i]->size : 1))
            return t->h[i];
    }
    return NULL;
}

/* The destructors of the outside world's allocations. */
static void (*world[64])(void *);
static int num_world;
static bool of_world(void (*d)(void *)) {
    for (int i = 0; i < num_world; i++)
        if (world[i] == d)
            return true;
    return false;
}
static void learn(void *p) {
    static struct tree t;
    t.n = 0;
    walk(get_header(p), &t);
    for (int i = 0; i < t.n; i++)
        if (t.h[i]->destructor && !of_world(t.h[i]->destructor) && num_world < 64)
            world[num_world++] = t.h[i]->destructor;
    ta_free(p);
}

/* The streams the backend of `s` keeps, as its record names them, with
   the places of the record's pointers to them. */
static int kept(struct stream *s, struct stream **out, void ***at) {
    const char *name = s->info->name;
    if (!s->priv)
        return 0;
    if (!strcmp(name, "slice")) {
        struct slice_priv *p = s->priv;
        out[0] = p->inner;
        at[0] = (void **)&p->inner;
        return p->inner ? 1 : 0;
    }
    if (!strcmp(name, "aes-ctr")) {
        struct aes_priv *p = s->priv;
        out[0] = p->inner;
        at[0] = (void **)&p->inner;
        return p->inner ? 1 : 0;
    }
    if (!strcmp(name, "concat")) {
        struct concat_priv *p = s->priv;
        for (int i = 0; i < p->num_streams; i++) {
            out[i] = p->streams[i];
            at[i] = (void **)&p->streams[i];
        }
        return p->num_streams;
    }
    return 0;
}

/* `s` and every stream kept under it, the outermost first. */
static int closure(struct stream *s, struct stream **all, int n) {
    struct stream *ks[MAX_STREAMS];
    void **at[MAX_STREAMS];
    all[n++] = s;
    int k = kept(s, ks, at);
    for (int i = 0; i < k; i++)
        n = closure(ks[i], all, n);
    return n;
}

static bool freed[MAX_STREAMS + 1];
static void on_free(void *p) { freed[*(int *)p] = true; }

static int streams_freed, streams_kept, own_destructors, contexts;

/* Checks the claims on `s`, opened from `url`, then frees it, and checks
   that the trees of `s` and of the streams kept under it are freed, and
   the tree of `other` is not. */
static void check(struct stream *s, const char *url, struct stream *other) {
    static struct tree trees[MAX_STREAMS];
    struct stream *all[MAX_STREAMS];
    int n = closure(s, all, 0);
#if PLANT == 1
    if (n > 1)
        ta_set_parent(all[1], s->priv);
#elif PLANT == 2
    if (n > 1)
        s->mime_type = all[1]->url;
#elif PLANT == 3
    ta_set_destructor(s->url, on_free);
#elif PLANT == 4
    s->mime_type = ta_strdup(NULL, "text/plain");
#elif PLANT == 5
    for (int i = 0; i < n; i++)
        if (!strcmp(all[i]->info->name, "ffmpeg"))
            *(void **)ta_zalloc_size(s, sizeof(void *)) = all[i]->priv;
#endif
    for (int i = 0; i < n; i++) {
        trees[i].n = 0;
        walk(get_header(all[i]), &trees[i]);
        expect(!parent_of(get_header(all[i])), "a stream has no talloc parent", url);
    }
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            for (int a = 0; a < trees[i].n; a++)
                for (int b = 0; b < trees[j].n; b++)
                    expect(trees[i].h[a] != trees[j].h[b], "two trees share no allocation", url);
    for (int i = 0; i < n; i++) {
        struct stream *x = all[i];
        struct stream *under[MAX_STREAMS], *ks[MAX_STREAMS];
        void **at[MAX_STREAMS];
        int nu = closure(x, under, 0), nk = kept(x, ks, at);
        /* Each word of the tree of `x`, against the trees of what it keeps. */
        for (int a = 0; a < trees[i].n; a++) {
            struct ta_header *h = trees[i].h[a];
            uintptr_t *w = PTR_FROM_HEADER(h);
            for (size_t o = 0; o + sizeof(*w) <= h->size; o += sizeof(*w)) {
                bool into = false;
                for (int j = 1; j < nu && !into; j++)
                    for (int t = 0; t < n; t++)
                        if (all[t] == under[j] && holder(&trees[t], w[o / sizeof(*w)]))
                            into = true;
                if (!into)
                    continue;
                bool record = false;
                for (int k = 0; k < nk; k++)
                    record |= (void **)&w[o / sizeof(*w)] == at[k] && (void *)w[o / sizeof(*w)] == ks[k];
                expect(record, "a tree holds no pointer into a kept stream's tree but the record's", url);
            }
        }
        bool lavf = !strcmp(x->info->name, "ffmpeg");
        if (x->priv && !lavf)
            expect(holder(&trees[i], (uintptr_t)x->priv), "priv is in the stream's tree", url);
        if (x->priv && lavf) {
            contexts++;
            for (int t = 0; t < n; t++) {
                expect(!holder(&trees[t], (uintptr_t)x->priv), "a context lies in no tree", url);
                for (int a = 0; a < trees[t].n; a++) {
                    void **w = PTR_FROM_HEADER(trees[t].h[a]);
                    for (size_t o = 0; o < trees[t].h[a]->size / sizeof(*w); o++)
                        expect(w[o] != x->priv || &w[o] == &x->priv, "only priv points to the context", url);
                }
            }
        }
        const char *texts[] = {x->mime_type, x->lavf_type, x->demuxer};
        for (int k = 0; k < 3; k++)
            if (texts[k])
                expect(holder(&trees[i], (uintptr_t)texts[k]), "a stream's string is in its tree", url);
        if (!strcmp(x->info->name, "concat"))
            expect(holder(&trees[i], (uintptr_t)((struct concat_priv *)x->priv)->streams), "the list is in the stream's tree", url);
        if (x->url)
            expect(holder(&trees[i], (uintptr_t)x->url), "url is in the stream's tree", url);
        if (x->path)
            expect(holder(&trees[i], (uintptr_t)x->path), "path is in the stream's tree", url);
        if (x->buffer)
            expect(holder(&trees[i], (uintptr_t)x->buffer), "buffer is in the stream's tree", url);
        int own = 0;
        for (int a = 0; a < trees[i].n; a++) {
            struct ta_header *h = trees[i].h[a];
            /* An allocation of the outside world, with what is under it. */
            bool outside = false;
            for (struct ta_header *p = h; p && !outside; p = parent_of(p))
                outside = p->destructor && of_world(p->destructor);
            if (outside || !h->destructor)
                continue;
            own++;
            expect(PTR_FROM_HEADER(h) == x->priv && h->size >= 16 && h != get_header(x),
                   "the one destructor is on the record, not on the stream", url);
        }
        expect(own <= 1, "at most one destructor of the stream code's own in a tree", url);
        own_destructors += own;
    }
    if (PLANT)
        return;
    /* A marker under each stream, and under one that is not kept. */
    for (int i = 0; i <= n; i++) {
        freed[i] = false;
        int *m = ta_alloc_size(i < n ? all[i] : other, sizeof(int));
        *m = i;
        ta_set_destructor(m, on_free);
    }
    free_stream(s);
    for (int i = 0; i < n; i++)
        expect(freed[i], "free_stream frees the stream and each stream kept", url);
    expect(!freed[n], "free_stream frees no other stream", url);
    streams_freed++;
    streams_kept += n - 1;
}

static struct mpv_global *global;

static struct stream *open_url(const char *url) {
    struct stream *s = stream_create(url, STREAM_READ | STREAM_ORIGIN_DIRECT, NULL, global);
    if (!s) {
        printf("failed: no stream for %s\n", url);
        failed++;
    }
    return s;
}

int main(void) {
    mpv_handle *h = mpv_create();
    if (!h)
        return 2;
    global = mp_client_get_global(h);
    learn(mp_log_new(NULL, global->log, "check"));
    learn(mp_get_config_group(NULL, global, &stream_conf));
    learn(mp_cancel_new(NULL));

    /* An aes-ctr URL: a key and an IV of 32 hex digits each. */
    char aes[128] = "aes-ctr://";
    for (int i = 0; i < 16; i++)
        strcat(aes, "5a");
    strcat(aes, ":");
    for (int i = 0; i < 16; i++)
        strcat(aes, "3c");
    strcat(aes, "@memory://hello world");
    char aes_slice[160];
    snprintf(aes_slice, sizeof(aes_slice), "slice://2-9@%s", aes);

    /* A local file through libavformat: a context of its own. */
    char path[] = "/tmp/close_tree_XXXXXX";
    int fd = mkstemp(path);
    if (fd < 0 || write(fd, "0123456789", 10) != 10)
        return 2;
    close(fd);
    char lavf[64], lavf_slice[80];
    snprintf(lavf, sizeof(lavf), "lavf://file:%s", path);
    snprintf(lavf_slice, sizeof(lavf_slice), "slice://2-6@%s", lavf);

    const char *urls[] = {"memory://hello world", "file:///dev/null", "slice://1-4@memory://hello world",
                          "slice://1-3@slice://2-8@memory://hello world", aes, aes_slice, lavf, lavf_slice};
    struct stream *other = open_url("memory://not kept");
    for (size_t i = 0; i < sizeof(urls) / sizeof(urls[0]); i++) {
        struct stream *s = open_url(urls[i]);
        if (s)
            check(s, urls[i], other);
    }
    /* A concatenation of three streams, one of which keeps another. */
    struct stream *subs[3] = {open_url("memory://one"), open_url("slice://1-2@memory://two"),
                              open_url("memory://three")};
    struct stream *cat = stream_concat_open(global, NULL, subs, 3);
    expect(cat, "the concatenation opens", "concat");
    if (cat)
        check(cat, "concat of memory, slice and memory", other);

    unlink(path);
    printf("close tree: %d streams freed with the %d they keep, %d with a destructor of its own, "
           "%d contexts, %d claims failed\n",
           streams_freed, streams_kept, own_destructors, contexts, failed);
    return failed ? 1 : 0;
}
