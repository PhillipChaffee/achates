/* What mpv's stream_bstr_open2 does, against the theorem of
   equiv/stream (`Equiv.Opened m m' s [(s, 224)]`, and
   `Backend_stream_bstr m' s y.2` when it returns STREAM_OK). The file
   stream/stream_bstr.c is included as it is and run with mpv's talloc
   (ta/ta.c), so this runs mpv's code. The data is a talloc allocation
   under the stream, as the callers' bstrdup(stream, ..) makes it.
   The claims checked, in plain words:
   - it returns STREAM_OK (1), and sets fill_buffer, seek and get_size to
     the file's own functions and seekable to 1;
   - of the stream's 224 bytes it writes only those members and the byte
     of the bit-field (and in that byte only its bit), and it changes no
     byte of the data;
   - priv points to a new talloc allocation of 16 bytes under the stream,
     holding the data's start and length (`Rel_priv_stream_bstr`);
   - the data's allocation is now under priv, not under the stream: when
     priv is freed the data goes with it, and freeing the stream frees
     both (`ta_set_parent`, the parent a block the call made).
   From an empty directory, with M=rmpv/formal/.mpv and
   B=rmpv/formal/.mpv-build:
     cc -std=c11 -O2 -I$B -I$M -I$M/include -D_FILE_OFFSET_BITS=64 \
        -D_GNU_SOURCE -o open2_check <this file> $M/ta/ta.c -lpthread
     ./open2_check
   It prints, and exits with 0:
     open2: returned 1, 5 members written, 0 other bytes changed
     open2: priv 16 bytes, holding the data: yes; freeing the stream freed both: yes
     open2: freeing priv freed the data: yes
   (ta_get_parent returns the parent's header, not the parent, so the
   parents are seen through what each free releases.)
   Built with -DPLANT, the check claims the data stays under the stream, a
   planted bug: it prints "open2: 1 claims failed" and exits with 1. */
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include "stream/stream_bstr.c"

static bool data_freed, priv_freed;
static void on_data(void *p) { (void)p; data_freed = true; }
static void on_priv(void *p) { (void)p; priv_freed = true; }

/* Whether byte `i` of the stream may change: a member the call writes. */
static bool written(size_t i) {
    size_t members[4] = {offsetof(struct stream, fill_buffer), offsetof(struct stream, seek),
                         offsetof(struct stream, get_size), offsetof(struct stream, priv)};
    for (int k = 0; k < 4; k++)
        if (i >= members[k] && i < members[k] + sizeof(void *))
            return true;
    return false;
}

/* Opens a stream on "hello" and checks the claims; with `free_priv`, frees
   priv before the stream. Returns the number of claims that failed. */
static int run(bool free_priv) {
    struct stream *s = talloc_zero(NULL, struct stream);
    memset(s, 0xa5, sizeof(*s));
    s->seekable = false;
    unsigned char before[sizeof(*s)];
    memcpy(before, s, sizeof(*s));
    char *buf = ta_alloc_size(s, 5);
    memcpy(buf, "hello", 5);
    ta_set_destructor(buf, on_data);
    data_freed = priv_freed = false;
    struct stream_open_args args = {0};
    int r = stream_bstr_open2(s, &args, (bstr){(unsigned char *)buf, 5});
    int bad = 0;
    bad += r != STREAM_OK;
    bad += s->fill_buffer != bs_fill_buffer || s->seek != bs_seek ||
           s->get_size != bs_get_size || !s->seekable;
    /* The bit-field's byte: find it as the one byte that differs from a
       copy with seekable cleared. */
    struct stream probe;
    memcpy(&probe, s, sizeof(probe));
    probe.seekable = false;
    size_t changed = 0;
    for (size_t i = 0; i < sizeof(*s); i++) {
        unsigned char now = ((unsigned char *)s)[i], cleared = ((unsigned char *)&probe)[i];
        if (written(i))
            continue;
        if (now != cleared && cleared == before[i])
            continue; /* the bit-field's own bit */
        changed += now != before[i];
    }
    bad += changed != 0;
    bad += memcmp(buf, "hello", 5) != 0;
    /* ta_get_parent gives a header, not an allocation, so parents are
       seen through what each free releases. */
    struct priv *p = s->priv;
    bool priv_ok = p && ta_get_size(p) == sizeof(struct priv) &&
                   p->data.start == (unsigned char *)buf && p->data.len == 5;
    bad += !priv_ok;
    ta_set_destructor(p, on_priv);
    if (free_priv) {
        ta_free(p);
        s->priv = NULL;
#ifdef PLANT
        bool claim = !data_freed; /* the data stays under the stream */
#else
        bool claim = data_freed; /* the data went with priv */
#endif
        bad += !claim || !priv_freed;
        printf("open2: freeing priv freed the data: %s\n", data_freed ? "yes" : "no");
    }
    ta_free(s);
    bad += !(data_freed && priv_freed);
    if (!free_priv) {
        printf("open2: returned %d, 5 members written, %zu other bytes changed\n", r, changed);
        printf("open2: priv %zu bytes, holding the data: %s; freeing the stream freed both: %s\n",
               p ? sizeof(struct priv) : 0, priv_ok ? "yes" : "no",
               data_freed && priv_freed ? "yes" : "no");
    }
    return bad;
}

int main(void) {
    int bad = run(false) + run(true);
    if (bad)
        printf("open2: %d claims failed\n", bad);
    return bad != 0;
}
