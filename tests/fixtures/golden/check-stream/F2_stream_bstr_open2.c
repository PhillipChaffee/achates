#if !defined(_POSIX_C_SOURCE) && !defined(_GNU_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif
#include "REPO/tests/fixtures/check_stream/stream.c"
#include "misc/bstr.h"
#define CK_BSTR 1
#define CK_TALLOC 1
#define CK_SECONDS 10

#include <inttypes.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

enum { CK_BUF, CK_TALLOC_BUF, CK_OBJ, CK_CTX, CK_STREAM };
struct ck_in { const unsigned char *base; size_t size; int kind; };
static struct ck_in ck_ins[256];
static int ck_ninputs;
static char *ck_pos;
static long long ck_max_ms;
/* The format the input chose, for a function that takes printf arguments. */
static int ck_fmt;

static void ck_die(const char *msg)
{
    fprintf(stderr, "check harness: %s\n", msg);
    exit(3);
}

static const char *ck_tok(void)
{
    while (*ck_pos == ' ')
        ck_pos++;
    if (!*ck_pos)
        ck_die("input line is too short");
    char *t = ck_pos;
    while (*ck_pos && *ck_pos != ' ')
        ck_pos++;
    if (*ck_pos)
        *ck_pos++ = 0;
    return t;
}

static long long ck_sint(void) { return strtoll(ck_tok(), NULL, 10); }
static unsigned long long ck_uint(void) { return strtoull(ck_tok(), NULL, 10); }

static double ck_f64(void)
{
    uint64_t bits = strtoull(ck_tok(), NULL, 16);
    double d;
    memcpy(&d, &bits, sizeof d);
    return d;
}

static float ck_f32(void)
{
    uint32_t bits = (uint32_t)strtoul(ck_tok(), NULL, 16);
    float f;
    memcpy(&f, &bits, sizeof f);
    return f;
}

static void ck_reg(const void *p, size_t size, int kind)
{
    if (ck_ninputs == 256)
        ck_die("too many input objects");
    ck_ins[ck_ninputs++] = (struct ck_in){p, size, kind};
}

static int ck_hex(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }

/* The arrays of pointers the input made, and how many pointers each holds. */
static struct { const void *base; long n; } ck_lists[64];
static int ck_nlists;

static void ck_list(const void *p, size_t n)
{
    if (ck_nlists == 64)
        ck_die("too many lists");
    ck_lists[ck_nlists].base = p;
    ck_lists[ck_nlists++].n = (long)n;
}

static long ck_list_len(const void *p)
{
    for (int i = 0; p && i < ck_nlists; i++) {
        if (ck_lists[i].base == p)
            return ck_lists[i].n;
    }
    return -1;
}

#ifdef CK_TALLOC
#include "ta/ta.h"
#endif

/* `N` is the null pointer; `H<hex>` is a buffer of exactly those bytes,
   plus a terminator when `nul`, and `H<hex>:<k>` the same with k bytes of
   uninitialised room after them when it is a talloc buffer. */
static void *ck_buf(int talloc, int nul, size_t *len)
{
    const char *t = ck_tok();
    *len = 0;
    if (t[0] == 'N')
        return NULL;
    const char *colon = strchr(t, ':');
    size_t n = (colon ? (size_t)(colon - t - 1) : strlen(t + 1)) / 2;
    size_t size = n + (nul ? 1 : 0);
    unsigned char *p;
#ifdef CK_TALLOC
    /* `:<k>` gives a talloc buffer k bytes of room past its contents. */
    if (talloc && colon)
        size += strtoull(colon + 1, NULL, 10);
    if (talloc)
        p = ta_alloc_size(NULL, size);
    else
#endif
        p = malloc(size ? size : 1);
    if (!p)
        ck_die("out of memory");
    for (size_t i = 0; i < n; i++)
        p[i] = (unsigned char)(ck_hex(t[1 + 2 * i]) * 16 + ck_hex(t[2 + 2 * i]));
    if (nul)
        p[n] = 0;
    ck_reg(p, size, talloc ? CK_TALLOC_BUF : CK_BUF);
    *len = n;
    return p;
}

static char *ck_cstr(void)
{
    size_t n;
    return ck_buf(0, 1, &n);
}

#ifdef CK_TALLOC
static void *ck_ctx(void)
{
    const char *t = ck_tok();
    if (t[0] == 'N')
        return NULL;
    void *p = ta_alloc_size(NULL, 0);
    ck_reg(p, 0, CK_CTX);
    return p;
}
#endif

/* Prints where `p` points relative to the inputs and returns 1, or returns
   0 for a pointer to anything else. The start of a talloc buffer counts as
   anything else: realloc may or may not have moved it. */
static int ck_loc(const void *p)
{
    const unsigned char *q = p;
    if (!q) {
        fputs("null", stdout);
        return 1;
    }
    for (int i = 0; i < ck_ninputs; i++) {
        const struct ck_in *in = &ck_ins[i];
        if (q >= in->base && q <= in->base + in->size) {
            if (in->kind == CK_TALLOC_BUF && q == in->base)
                return 0;
            printf("in%d+%td", i, q - in->base);
            return 1;
        }
    }
    /* A number a write beside its member left where a pointer was. */
    if (msync((void *)((uintptr_t)q & ~(uintptr_t)4095), 4096, MS_ASYNC)) {
        printf("addr:%" PRIuPTR, (uintptr_t)q);
        return 1;
    }
    return 0;
}

static int ck_kind(const void *p)
{
    const unsigned char *q = p;
    for (int i = 0; q && i < ck_ninputs; i++) {
        if (q >= ck_ins[i].base && q <= ck_ins[i].base + ck_ins[i].size)
            return ck_ins[i].kind;
    }
    return -1;
}

static void ck_bytes(const unsigned char *p, size_t n)
{
    for (size_t i = 0; i < n; i++)
        printf("%02x", p[i]);
}

static void ck_obs_ptr(const void *p)
{
    if (!ck_loc(p))
        fputs("other", stdout);
}

static void ck_obs_cstr(const char *p)
{
    if (ck_loc(p))
        return;
    fputs("str:", stdout);
    ck_bytes((const unsigned char *)p, strlen(p));
}

static void ck_obs_f64(double d)
{
    uint64_t bits;
    memcpy(&bits, &d, sizeof bits);
    printf("D%" PRIu64, bits);
}

static void ck_obs_f32(float f)
{
    uint32_t bits;
    memcpy(&bits, &f, sizeof bits);
    printf("S%" PRIu32, bits);
}

#ifdef CK_BSTR
static struct bstr ck_bstr(int talloc)
{
    size_t n;
    unsigned char *p = ck_buf(talloc, 0, &n);
    return (struct bstr){p, n};
}

static void ck_obs_bstr(struct bstr b)
{
    fputs("bstr(", stdout);
    if (ck_loc(b.start)) {
        printf(",%zu", b.len);
        if (ck_kind(b.start) == CK_TALLOC_BUF) {
            putchar(',');
            ck_bytes(b.start, b.len);
        }
    } else {
        printf("new,%zu,", b.len);
        ck_bytes(b.start, b.len);
    }
    putchar(')');
}
#endif

/* The objects a scanf-like call stores into, reported after the call. */
static unsigned char *ck_slots[64];
static size_t ck_slot_sizes[64];
static int ck_nslots;

static unsigned char *ck_slot(size_t size)
{
    size_t n;
    unsigned char *b = ck_buf(0, 0, &n);
    if (!b || n != size || ck_nslots == 64)
        ck_die("bad target");
    /* An object, not a buffer whose bytes the inputs report. */
    ck_ins[ck_ninputs - 1].kind = CK_OBJ;
    ck_slots[ck_nslots] = b;
    ck_slot_sizes[ck_nslots++] = size;
    return b;
}

static void ck_obs_slots(void)
{
    for (int i = 0; i < ck_nslots; i++) {
        fputs(" s=", stdout);
        ck_bytes(ck_slots[i], ck_slot_sizes[i]);
    }
}

static void ck_obs_inputs(void)
{
    for (int i = 0; i < ck_ninputs; i++) {
        if (ck_ins[i].kind != CK_BUF)
            continue;
        printf(" in%d=", i);
        ck_bytes(ck_ins[i].base, ck_ins[i].size);
    }
}

#define CK_STREAM_RUNTIME 1

#include "common/msg.h"

struct ck_stream { void *s; void *priv; int kind; int gone; };
static struct ck_stream ck_streams[32];
static int ck_nstreams;

static void ck_mark_gone(void *p)
{
    (*(struct ck_stream **)p)->gone = 1;
}

/* A zeroed talloc object, as talloc_zero makes one, and an input. A child
   with a destructor tells the harness when the call frees the object. */
static void *ck_object(size_t size)
{
    void *s = ta_zalloc_size(NULL, size);
    struct ck_stream **mark = ta_alloc_size(s, sizeof *mark);
    if (!s || !mark || ck_nstreams == 32)
        ck_die("out of memory");
    struct ck_stream *e = &ck_streams[ck_nstreams++];
    *e = (struct ck_stream){s, NULL, 'Z', 0};
    *mark = e;
    ta_set_destructor(mark, ck_mark_gone);
    ck_reg(s, size, CK_STREAM);
    return s;
}

static struct ck_stream *ck_entry(const void *s)
{
    for (int i = 0; i < ck_nstreams; i++) {
        if (ck_streams[i].s == s)
            return &ck_streams[i];
    }
    ck_die("not a stream of the input");
    return NULL;
}

static void ck_opened(void *s, void *priv, int kind)
{
    ck_entry(s)->priv = priv;
    ck_entry(s)->kind = kind;
}

static int ck_gone(const void *s)
{
    return ck_entry(s)->gone;
}

static unsigned char *ck_owned(void *parent)
{
    size_t n;
    unsigned char *p = ck_buf(1, 0, &n);
    if (p)
        ta_set_parent(p, parent);
    return p;
}

static void ck_obs_owned(const void *p)
{
    if (!p) {
        fputs("null", stdout);
        return;
    }
    fputs("buf:", stdout);
    ck_bytes(p, ta_get_size((void *)p));
}

static void ck_obs_fixed(const void *p, const void *was)
{
    if (p == was)
        fputs("same", stdout);
    else
        ck_obs_ptr(p);
}

static void ck_obs_priv(const void *s, void *priv)
{
    struct ck_stream *e = ck_entry(s);
    if (e->kind == 'B' && priv == e->priv)
        ck_obs_bstr(*(struct bstr *)priv);
    else
        ck_obs_ptr(priv);
}

static void ck_streams_free(void)
{
    for (int i = 0; i < ck_nstreams; i++) {
        if (!ck_streams[i].gone)
            ta_free(ck_streams[i].s);
    }
    ck_nstreams = 0;
}

static void ck_case(int expect_abort);

/* Each input line is `INDEX MODE TOKENS`. Mode `R` runs the call and prints
   what it left; mode `A` runs it in a child process and prints whether the
   child died from abort(), for inputs on which the model stops at a failed
   assertion or an abort. The child leaves no core dump: a machine that pipes
   dumps to a crash reporter may handle one at a time, and the wait for it
   counts against the limit of the call. */
int main(int argc, char **argv)
{
    if (argc != 2)
        ck_die("usage: harness INPUTS");
    FILE *f = fopen(argv[1], "r");
    if (!f)
        ck_die("cannot open the input file");
    char *line = NULL;
    size_t cap = 0;
    while (getline(&line, &cap, f) >= 0) {
        size_t n = strlen(line);
        if (n && line[n - 1] == '\n')
            line[n - 1] = 0;
        ck_pos = line;
        ck_ninputs = 0;
        ck_nlists = 0;
        const char *idx = ck_tok();
        const char *mode = ck_tok();
        printf("%s ", idx);
        /* A call that runs this long is taken to loop for ever: SIGALRM
           ends the harness, and the input is reported as a crash. */
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
#ifdef CK_HEAP
        ck_apart(mode[0] == 'A');
#else
        alarm(CK_SECONDS);
        ck_case(mode[0] == 'A');
        alarm(0);
#endif
        clock_gettime(CLOCK_MONOTONIC, &t1);
        long long ms = (t1.tv_sec - t0.tv_sec) * 1000LL + (t1.tv_nsec - t0.tv_nsec) / 1000000;
        if (ms > ck_max_ms)
            ck_max_ms = ms;
        putchar('\n');
        /* One line per input reaches the pipe before the next call, so a
           crash is pinned to its input. */
        fflush(stdout);
#ifdef CK_STREAM_RUNTIME
        ck_streams_free();
#endif
        for (int i = 0; i < ck_ninputs; i++) {
            if (ck_ins[i].kind == CK_BUF || ck_ins[i].kind == CK_OBJ)
                free((void *)ck_ins[i].base);
#ifdef CK_TALLOC
            if (ck_ins[i].kind == CK_CTX)
                ta_free((void *)ck_ins[i].base);
#endif
        }
    }
    fprintf(stderr, "ck_max_ms=%lld\n", ck_max_ms);
    return 0;
}

static long rd0(void)
{
    return (long)ck_sint();
}

static struct stream * rd1(void)
{
    const char *k = ck_tok();
    if (k[0] == 'N')
        return NULL;
    struct stream *s = ck_object(sizeof *s);
    if (k[0] == 'B')
        (void)stream_bstr_open2(s, NULL, ck_bstr(1));
    else if (k[0] != 'Z')
        ck_die("not a stream");
    ck_opened(s, s->priv, k[0]);
    s->pos = (long)ck_sint();
    s->eof = (int)ck_sint();
    s->url = ck_cstr();
    s->seekable = ck_uint();
    s->fast_skip = ck_uint();
    s->kind = ck_uint();
    s->log = mp_null_log;
    s->requested_buffer_size = (int)ck_sint();
    s->buf_start = (unsigned int)ck_uint();
    s->buf_cur = (unsigned int)ck_uint();
    s->buf_end = (unsigned int)ck_uint();
    s->buffer_mask = (unsigned int)ck_uint();
    s->buffer = ck_owned(s);
    return s;
}

static struct stream * rd2(void)
{
    const char *k = ck_tok();
    if (k[0] == 'N')
        return NULL;
    struct stream *s = ck_object(sizeof *s);
    if (k[0] == 'B')
        (void)stream_bstr_open2(s, NULL, ck_bstr(1));
    else if (k[0] != 'Z')
        ck_die("not a stream");
    ck_opened(s, s->priv, k[0]);
    s->pos = (long)ck_sint();
    s->eof = (int)ck_sint();
    s->url = ck_cstr();
    s->seekable = ck_uint();
    s->fast_skip = ck_uint();
    s->kind = ck_uint();
    s->log = mp_null_log;
    s->requested_buffer_size = (int)ck_sint();
    s->buf_start = (unsigned int)ck_uint();
    s->buf_cur = (unsigned int)ck_uint();
    s->buf_end = (unsigned int)ck_uint();
    s->buffer_mask = (unsigned int)ck_uint();
    s->buffer = ck_owned(s);
    return s;
}

static struct stream * * rd3(void)
{
    const char *t = ck_tok();
    if (t[0] == 'N')
        return NULL;
    size_t n = strtoull(t + 1, NULL, 10);
    struct stream * * v = malloc((n + 1) * sizeof *v);
    if (!v)
        ck_die("out of memory");
    for (size_t i = 0; i < n; i++)
        v[i] = rd2();
    ck_reg(v, n * sizeof *v, CK_OBJ);
    ck_list(v, n);
    return v;
}

static int rd4(void)
{
    return (int)ck_sint();
}

static char * rd5(void)
{
    return ck_cstr();
}

static struct priv rd6(void)
{
    struct priv v;
    memset(&v, 0, sizeof v);
    v.skip = rd0();
    v.inner = rd1();
    v.parts = rd3();
    v.num_parts = rd4();
    v.name = rd5();
    return v;
}

static struct stream * rd7(void)
{
    const char *k = ck_tok();
    if (k[0] == 'N')
        return NULL;
    struct stream *s = ck_object(sizeof *s);
    if (k[0] == 'P') {
        struct priv *p = ta_zalloc_size(s, sizeof *p);
        if (!p)
            ck_die("out of memory");
        *p = rd6();
        s->priv = p;
        s->fill_buffer = bs_fill_buffer;
        s->get_size = bs_get_size;
    } else if (k[0] != 'Z') {
        ck_die("not a stream");
    }
    ck_opened(s, s->priv, k[0]);
    s->pos = (long)ck_sint();
    s->eof = (int)ck_sint();
    s->url = ck_cstr();
    s->seekable = ck_uint();
    s->fast_skip = ck_uint();
    s->kind = ck_uint();
    s->log = mp_null_log;
    s->requested_buffer_size = (int)ck_sint();
    s->buf_start = (unsigned int)ck_uint();
    s->buf_cur = (unsigned int)ck_uint();
    s->buf_end = (unsigned int)ck_uint();
    s->buffer_mask = (unsigned int)ck_uint();
    s->buffer = ck_owned(s);
    return s;
}

static void ob8(long v)
{
    printf("%lld", (long long)v);
}

static void ob9(struct stream * v)
{
    if (!v) {
        fputs("null", stdout);
        return;
    }
    if (ck_gone(v)) {
        fputs("stream(freed)", stdout);
        return;
    }
    fputs("stream(", stdout);
    fputs(" fill_buffer=", stdout);
    fputs(v->fill_buffer ? "fn" : "null", stdout);
    fputs(" get_size=", stdout);
    fputs(v->get_size ? "fn" : "null", stdout);
    fputs(" pos=", stdout);
    printf("%lld", (long long)v->pos);
    fputs(" eof=", stdout);
    printf("%lld", (long long)v->eof);
    fputs(" priv=", stdout);
    ck_obs_priv(v, v->priv);
    fputs(" url=", stdout);
    ck_obs_cstr(v->url);
    fputs(" seekable=", stdout);
    printf("%llu", (unsigned long long)v->seekable);
    fputs(" fast_skip=", stdout);
    printf("%llu", (unsigned long long)v->fast_skip);
    fputs(" kind=", stdout);
    printf("%llu", (unsigned long long)v->kind);
    fputs(" log=", stdout);
    ck_obs_fixed(v->log, mp_null_log);
    fputs(" cancel=", stdout);
    ck_obs_fixed(v->cancel, NULL);
    fputs(" requested_buffer_size=", stdout);
    printf("%lld", (long long)v->requested_buffer_size);
    fputs(" buf_start=", stdout);
    printf("%llu", (unsigned long long)v->buf_start);
    fputs(" buf_cur=", stdout);
    printf("%llu", (unsigned long long)v->buf_cur);
    fputs(" buf_end=", stdout);
    printf("%llu", (unsigned long long)v->buf_end);
    fputs(" buffer_mask=", stdout);
    printf("%llu", (unsigned long long)v->buffer_mask);
    fputs(" buffer=", stdout);
    ck_obs_owned(v->buffer);
    putchar(')');
}

static void ob10(struct stream * v)
{
    if (!v) {
        fputs("null", stdout);
        return;
    }
    if (ck_gone(v)) {
        fputs("stream(freed)", stdout);
        return;
    }
    fputs("stream(", stdout);
    fputs(" fill_buffer=", stdout);
    fputs(v->fill_buffer ? "fn" : "null", stdout);
    fputs(" get_size=", stdout);
    fputs(v->get_size ? "fn" : "null", stdout);
    fputs(" pos=", stdout);
    printf("%lld", (long long)v->pos);
    fputs(" eof=", stdout);
    printf("%lld", (long long)v->eof);
    fputs(" priv=", stdout);
    ck_obs_priv(v, v->priv);
    fputs(" url=", stdout);
    ck_obs_cstr(v->url);
    fputs(" seekable=", stdout);
    printf("%llu", (unsigned long long)v->seekable);
    fputs(" fast_skip=", stdout);
    printf("%llu", (unsigned long long)v->fast_skip);
    fputs(" kind=", stdout);
    printf("%llu", (unsigned long long)v->kind);
    fputs(" log=", stdout);
    ck_obs_fixed(v->log, mp_null_log);
    fputs(" cancel=", stdout);
    ck_obs_fixed(v->cancel, NULL);
    fputs(" requested_buffer_size=", stdout);
    printf("%lld", (long long)v->requested_buffer_size);
    fputs(" buf_start=", stdout);
    printf("%llu", (unsigned long long)v->buf_start);
    fputs(" buf_cur=", stdout);
    printf("%llu", (unsigned long long)v->buf_cur);
    fputs(" buf_end=", stdout);
    printf("%llu", (unsigned long long)v->buf_end);
    fputs(" buffer_mask=", stdout);
    printf("%llu", (unsigned long long)v->buffer_mask);
    fputs(" buffer=", stdout);
    ck_obs_owned(v->buffer);
    putchar(')');
}

static void ob11(struct stream * * v)
{
    long n = ck_list_len(v);
    if (n < 0) {
        ck_obs_ptr(v);
        return;
    }
    putchar('[');
    for (long i = 0; i < n; i++) {
        ob10(v[i]);
        putchar(',');
    }
    putchar(']');
}

static void ob12(int v)
{
    printf("%lld", (long long)v);
}

static void ob13(char * v)
{
    ck_obs_cstr(v);
}

static void ob14(void * v)
{
    ck_obs_ptr(v);
}

static void ob15(struct priv v)
{
    putchar('{');
    ob8(v.skip);
    putchar(',');
    ob9(v.inner);
    putchar(',');
    ob11(v.parts);
    putchar(',');
    ob12(v.num_parts);
    putchar(',');
    ob13(v.name);
    putchar(',');
    ob14((void *)v.cancel);
    putchar('}');
}

static void ob16(struct stream * v)
{
    if (!v) {
        fputs("null", stdout);
        return;
    }
    if (ck_gone(v)) {
        fputs("stream(freed)", stdout);
        return;
    }
    fputs("stream(", stdout);
    fputs(" fill_buffer=", stdout);
    fputs(v->fill_buffer == bs_fill_buffer ? "wired" : v->fill_buffer ? "fn" : "null", stdout);
    fputs(" get_size=", stdout);
    fputs(v->get_size == bs_get_size ? "wired" : v->get_size ? "fn" : "null", stdout);
    fputs(" pos=", stdout);
    printf("%lld", (long long)v->pos);
    fputs(" eof=", stdout);
    printf("%lld", (long long)v->eof);
    fputs(" priv=", stdout);
    if (ck_entry(v)->kind == 'P' && v->priv == ck_entry(v)->priv) {
        ob15(*(struct priv *)v->priv);
    } else if (v->priv && ta_get_size(v->priv) == sizeof(struct priv)) {
        fputs("new", stdout);
        ob15(*(struct priv *)v->priv);
    } else {
        ck_obs_ptr(v->priv);
    }
    fputs(" url=", stdout);
    ck_obs_cstr(v->url);
    fputs(" seekable=", stdout);
    printf("%llu", (unsigned long long)v->seekable);
    fputs(" fast_skip=", stdout);
    printf("%llu", (unsigned long long)v->fast_skip);
    fputs(" kind=", stdout);
    printf("%llu", (unsigned long long)v->kind);
    fputs(" log=", stdout);
    ck_obs_fixed(v->log, mp_null_log);
    fputs(" cancel=", stdout);
    ck_obs_fixed(v->cancel, NULL);
    fputs(" requested_buffer_size=", stdout);
    printf("%lld", (long long)v->requested_buffer_size);
    fputs(" buf_start=", stdout);
    printf("%llu", (unsigned long long)v->buf_start);
    fputs(" buf_cur=", stdout);
    printf("%llu", (unsigned long long)v->buf_cur);
    fputs(" buf_end=", stdout);
    printf("%llu", (unsigned long long)v->buf_end);
    fputs(" buffer_mask=", stdout);
    printf("%llu", (unsigned long long)v->buffer_mask);
    fputs(" buffer=", stdout);
    ck_obs_owned(v->buffer);
    putchar(')');
}

static void * rd17(void)
{
    size_t n;
    return ck_buf(0, 0, &n);
}

static struct bstr rd18(void)
{
    return ck_bstr(1);
}

static void ob19(int v)
{
    printf("%lld", (long long)v);
}

static void ck_case(int expect_abort)
{
    ck_nslots = 0;
    struct stream * a0 = rd7();
    void * a1 = rd17();
    struct bstr a2 = rd18();
    if (expect_abort) {
        fflush(stdout);
        pid_t pid = fork();
        if (pid < 0)
            ck_die("fork failed");
        if (pid == 0) {
            alarm(CK_SECONDS - 1);
            prctl(PR_SET_DUMPABLE, 0);
            if (!freopen("/dev/null", "w", stderr))
                _exit(4);
            (void)stream_bstr_open2(a0, a1, a2);
            _exit(0);
        }
        int st = 0;
        waitpid(pid, &st, 0);
        if (WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT)
            fputs("aborted", stdout);
        else if (WIFSIGNALED(st) && WTERMSIG(st) == SIGALRM)
            fputs("timeout", stdout);
        else if (WIFSIGNALED(st))
            printf("signal %d", WTERMSIG(st));
        else
            fputs("returned", stdout);
        return;
    }
    int r = stream_bstr_open2(a0, a1, a2);
    fputs("ok ret=", stdout);
    ob19(r);
    fputs(" a0=", stdout);
    ob16(a0);
    ck_obs_inputs();
    ck_obs_slots();
}
