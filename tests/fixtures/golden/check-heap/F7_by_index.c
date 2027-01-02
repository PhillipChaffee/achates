#if !defined(_POSIX_C_SOURCE) && !defined(_GNU_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif
#include "REPO/tests/fixtures/check_heap/heap.c"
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

#define CK_HEAP 1

enum {
    CKR_END, CKR_BOOL, CKR_INT, CKR_COUNT, CKR_F32, CKR_F64, CKR_BITS,
    CKR_BYTES, CKR_BSTR, CKR_STR, CKR_WORDS, CKR_OBJ, CKR_LIST, CKR_VALUE,
    CKR_LOCK, CKR_NULL,
};
/* x and y say more about the role; for a list they are the kind of its
   elements and their record, z and w the offset and the width of its
   length, first and used the offsets a ring buffer has, or -1. */
struct ck_member { size_t off; int role; int x, y, z, w, first, used; };
struct ck_rec { size_t size; const struct ck_member *members; };
/* item */
static const struct ck_member ck_members0[] = {
    {0, CKR_OBJ, 1, 0, 0, 0, -1, -1}, /* list */
    {8, CKR_INT, 1, 32, 0, 0, -1, -1}, /* list_index */
    {16, CKR_STR, 0, 0, 0, 0, -1, -1}, /* title */
    {24, CKR_WORDS, 0, 0, 0, 0, -1, -1}, /* words */
    {32, CKR_BSTR, 0, 0, 0, 0, -1, -1}, /* text */
    {48, CKR_BYTES, 8, 0, 0, 0, -1, -1}, /* tag */
    {56, CKR_BITS, 0, 3, 0, 0, -1, -1}, /* kind */
    {57, CKR_BOOL, 0, 0, 0, 0, -1, -1}, /* seen */
    {64, CKR_F64, 0, 0, 0, 0, -1, -1}, /* weight */
    {72, CKR_INT, 1, 32, 0, 0, -1, -1}, /* at.x */
    {76, CKR_INT, 1, 32, 0, 0, -1, -1}, /* at.y */
    {0, CKR_END, 0, 0, 0, 0, 0, 0}
};
/* list */
static const struct ck_member ck_members1[] = {
    {0, CKR_LOCK, 0, 0, 0, 0, -1, -1}, /* lock */
    {40, CKR_LIST, CKR_OBJ, 0, 48, 32, -1, -1}, /* items */
    {48, CKR_COUNT, 1, 32, 0, 0, -1, -1}, /* num_items */
    {56, CKR_OBJ, 0, 0, 0, 0, -1, -1}, /* current */
    {64, CKR_F32, 0, 0, 0, 0, -1, -1}, /* scale */
    {0, CKR_END, 0, 0, 0, 0, 0, 0}
};
static const struct ck_rec ck_recs[] = {
    {88, ck_members0},
    {80, ck_members1},
};

enum { CK_MAX_OBJS = 64, CK_MAX_SEEN = 1024 };
static struct { unsigned char *p; int rec; int gone; } ck_objs[CK_MAX_OBJS];
static int ck_nobjs;
static const void *ck_seen[CK_MAX_SEEN];
static int ck_nseen;

static volatile int ck_hold;
static void **ck_held;
static size_t ck_nheld, ck_cap_held;

extern void __libc_free(void *p);
extern void *__libc_realloc(void *p, size_t size);
extern size_t malloc_usable_size(void *p);

void free(void *p)
{
    if (!p || !ck_hold) {
        __libc_free(p);
        return;
    }
    unsigned char *q = p;
    size_t size = malloc_usable_size(p);
    for (int i = 0; i < ck_nobjs; i++) {
        if (ck_objs[i].p >= q && ck_objs[i].p <= q + size)
            ck_objs[i].gone = 1;
    }
    if (ck_nheld == ck_cap_held) {
        ck_cap_held = ck_cap_held * 2 + 64;
        ck_held = __libc_realloc(ck_held, ck_cap_held * sizeof *ck_held);
        if (!ck_held)
            ck_die("out of memory");
    }
    ck_held[ck_nheld++] = p;
}

/* Always moves, as the model's does, so that what still points to the old
   place is known to point to freed memory. */
void *realloc(void *p, size_t size)
{
    if (!p || !ck_hold)
        return __libc_realloc(p, size);
    void *q = malloc(size);
    if (!q)
        ck_die("out of memory");
    size_t old = malloc_usable_size(p);
    memcpy(q, p, old < size ? old : size);
    free(p);
    return q;
}

/* Whether `p` points into memory the call freed, which it then prints. */
static int ck_freed(const void *p)
{
    for (size_t i = 0; i < ck_nheld; i++) {
        unsigned char *q = ck_held[i];
        if ((unsigned char *)p >= q && (unsigned char *)p < q + malloc_usable_size(q)) {
            fputs("freed", stdout);
            return 1;
        }
    }
    return 0;
}

static int ck_obj_number(const void *p)
{
    for (int i = 0; i < ck_nobjs; i++) {
        if (ck_objs[i].p == p)
            return i;
    }
    return -1;
}

/* A talloc child of `owner` with the bytes of the next token. */
static void *ck_heap_bytes(void *owner, int nul, size_t *len)
{
    const char *t = ck_tok();
    *len = 0;
    if (t[0] == 'N')
        return NULL;
    size_t n = strlen(t + 1) / 2;
    unsigned char *p = ta_alloc_size(owner, n + (nul ? 1 : 0));
    if (!p)
        ck_die("out of memory");
    for (size_t i = 0; i < n; i++)
        p[i] = (unsigned char)(ck_hex(t[1 + 2 * i]) * 16 + ck_hex(t[2 + 2 * i]));
    if (nul)
        p[n] = 0;
    *len = n;
    return p;
}

/* The number after the letter `c` in the next token, or -1 for `N`. */
static long ck_count_tok(char c)
{
    const char *t = ck_tok();
    if (t[0] == 'N')
        return -1;
    if (t[0] != c)
        ck_die("not a count");
    return strtol(t + 1, NULL, 10);
}

static void ck_put(unsigned char *p, unsigned long long v, int bits)
{
    memcpy(p, &v, bits / 8);
}

static unsigned long long ck_get(const unsigned char *p, int bits)
{
    unsigned long long v = 0;
    memcpy(&v, p, bits / 8);
    return v;
}

static void *ck_read_obj(int r, void *parent);
static void ck_read_rec(int r, unsigned char *p, void *owner);

static size_t ck_elem_size(int kind, int r)
{
    return kind == CKR_VALUE ? ck_recs[r].size : kind == CKR_BYTES ? 1 : sizeof(void *);
}

static void ck_read_elem(int kind, int r, unsigned char *p, void *owner)
{
    size_t n;
    if (kind == CKR_VALUE) {
        ck_read_rec(r, p, owner);
    } else if (kind == CKR_BYTES) {
        *p = (unsigned char)ck_uint();
    } else {
        void *v = kind == CKR_OBJ ? ck_read_obj(r, owner) : ck_heap_bytes(owner, 1, &n);
        memcpy(p, &v, sizeof v);
    }
}

/* An array an argument points to, which is an object of its own. */
static void *ck_read_items(int kind, int r)
{
    long k = ck_count_tok('L');
    if (k < 0)
        return NULL;
    size_t size = ck_elem_size(kind, r);
    unsigned char *a = ta_zalloc_size(NULL, k * size);
    if (!a)
        ck_die("out of memory");
    ck_reg(a, k * size, CK_STREAM);
    for (long i = 0; i < k; i++)
        ck_read_elem(kind, r, a + i * size, a);
    return a;
}

static void ck_read_rec(int r, unsigned char *p, void *owner)
{
    for (const struct ck_member *m = ck_recs[r].members; m->role != CKR_END; m++) {
        unsigned char *q = p + m->off;
        size_t n;
        void *v;
        switch (m->role) {
        case CKR_BOOL: ck_put(q, ck_uint() != 0, 8); break;
        case CKR_INT: ck_put(q, m->x ? (unsigned long long)ck_sint() : ck_uint(), m->y); break;
        case CKR_F32: { float f = ck_f32(); memcpy(q, &f, sizeof f); break; }
        case CKR_F64: { double f = ck_f64(); memcpy(q, &f, sizeof f); break; }
        case CKR_BITS: {
            int size = (m->x + m->y + 7) / 8 * 8;
            unsigned long long mask = ((1ULL << m->y) - 1) << m->x;
            ck_put(q, (ck_get(q, size) & ~mask) | ((ck_uint() << m->x) & mask), size);
            break;
        }
        case CKR_BYTES:
            v = ck_heap_bytes(NULL, 0, &n);
            if (!v || n != (size_t)m->x)
                ck_die("bad byte array");
            memcpy(q, v, n);
            ta_free(v);
            break;
        case CKR_BSTR:
            v = ck_heap_bytes(owner, 0, &n);
            memcpy(q, &v, sizeof v);
            memcpy(q + sizeof v, &n, sizeof n);
            break;
        case CKR_STR:
            v = ck_heap_bytes(owner, 1, &n);
            memcpy(q, &v, sizeof v);
            break;
        case CKR_WORDS: {
            long k = ck_count_tok('L');
            if (k < 0)
                break;
            void **a = ta_zalloc_size(owner, (k + 1) * sizeof *a);
            memcpy(q, &a, sizeof a);
            for (long i = 0; i < k; i++)
                a[i] = ck_heap_bytes(owner, 1, &n);
            break;
        }
        case CKR_OBJ:
            v = ck_read_obj(m->x, owner);
            memcpy(q, &v, sizeof v);
            break;
        case CKR_LIST: {
            long k = ck_count_tok('L');
            if (k < 0)
                break;
            size_t size = ck_elem_size(m->x, m->y);
            unsigned char *a = ta_zalloc_size(owner, k * size);
            memcpy(q, &a, sizeof a);
            ck_put(p + m->z, k, m->w);
            for (long i = 0; i < k; i++)
                ck_read_elem(m->x, m->y, a + i * size, owner);
            break;
        }
        }
    }
}

static void *ck_read_obj(int r, void *parent)
{
    const char *t = ck_tok();
    if (t[0] == 'N')
        return NULL;
    if (t[0] == 'V') {
        ck_read_obj((int)strtol(t + 1, NULL, 10), NULL);
        return ck_read_obj(r, parent);
    }
    if (t[0] == '@') {
        long k = strtol(t + 1, NULL, 10);
        if (k < 0 || k >= ck_nobjs)
            ck_die("no such object");
        return ck_objs[k].p;
    }
    if (t[0] != 'P' || ck_nobjs == CK_MAX_OBJS)
        ck_die("not a pointer to a record");
    unsigned char *p = ta_zalloc_size(parent, ck_recs[r].size);
    if (!p)
        ck_die("out of memory");
    ck_objs[ck_nobjs].p = p;
    ck_objs[ck_nobjs].gone = 0;
    ck_objs[ck_nobjs++].rec = r;
    ck_reg(p, ck_recs[r].size, CK_STREAM);
    ck_read_rec(r, p, p);
    return p;
}

static void ck_obs_rec(int r, const unsigned char *p);

static void ck_obs_obj(int r, const void *p)
{
    if (!p) {
        fputs("null", stdout);
        return;
    }
    if (ck_freed(p))
        return;
    int k = ck_obj_number(p);
    if (k >= 0) {
        printf("o%d", k);
        return;
    }
    for (k = 0; k < ck_nseen; k++) {
        if (ck_seen[k] == p) {
            printf("n%d", k);
            return;
        }
    }
    if (ck_nseen == CK_MAX_SEEN)
        ck_die("too many new records");
    ck_seen[ck_nseen++] = p;
    printf("n%d", k);
    ck_obs_rec(r, p);
}

static void ck_obs_elem(const struct ck_member *m, const unsigned char *a, size_t i)
{
    void *v;
    if (m->x == CKR_VALUE) {
        ck_obs_rec(m->y, a + i * ck_recs[m->y].size);
    } else if (m->x == CKR_BYTES) {
        printf("%d", a[i]);
    } else {
        memcpy(&v, a + i * sizeof v, sizeof v);
        if (m->x == CKR_OBJ)
            ck_obs_obj(m->y, v);
        else if (!ck_freed(v))
            ck_obs_cstr(v);
    }
}

static void ck_obs_rec(int r, const unsigned char *p)
{
    putchar('{');
    for (const struct ck_member *m = ck_recs[r].members; m->role != CKR_END; m++) {
        const unsigned char *q = p + m->off;
        void *v;
        switch (m->role) {
        case CKR_BOOL:
            /* A byte that is no truth value is shown as it is. */
            printf(*q > 1 ? "bool:%d" : "%d", *q);
            break;
        case CKR_INT:
        case CKR_COUNT: {
            unsigned long long u = ck_get(q, m->y);
            if (m->x)
                printf("%lld", (long long)(u << (64 - m->y)) >> (64 - m->y));
            else
                printf("%llu", u);
            break;
        }
        case CKR_F32: { float f; memcpy(&f, q, sizeof f); ck_obs_f32(f); break; }
        case CKR_F64: { double f; memcpy(&f, q, sizeof f); ck_obs_f64(f); break; }
        case CKR_BITS:
            printf("%llu", (ck_get(q, (m->x + m->y + 7) / 8 * 8) >> m->x) & ((1ULL << m->y) - 1));
            break;
        case CKR_BYTES: ck_bytes(q, m->x); break;
        case CKR_BSTR: { struct bstr b; memcpy(&b, q, sizeof b); if (!ck_freed(b.start)) ck_obs_bstr(b); break; }
        case CKR_STR: memcpy(&v, q, sizeof v); if (!ck_freed(v)) ck_obs_cstr(v); break;
        case CKR_WORDS: {
            char **a;
            memcpy(&a, q, sizeof a);
            if (!a) {
                fputs("null", stdout);
                break;
            }
            if (ck_freed(a))
                break;
            putchar('[');
            for (; *a; a++) {
                if (!ck_freed(*a))
                    ck_obs_cstr(*a);
                putchar(',');
            }
            putchar(']');
            break;
        }
        case CKR_OBJ: memcpy(&v, q, sizeof v); ck_obs_obj(m->x, v); break;
        case CKR_LIST: {
            unsigned char *a;
            memcpy(&a, q, sizeof a);
            if (!a) {
                fputs("null", stdout);
                break;
            }
            if (ck_freed(a))
                break;
            size_t n = ck_get(p + m->z, m->w), first = 0, used = n, bits = m->w;
            if (m->first >= 0) {
                first = ck_get(p + m->first, 32);
                used = ck_get(p + m->used, 32);
                bits = 32;
            }
            /* A length below zero shows no elements. */
            if (used >> (bits - 1))
                used = 0;
            putchar('[');
            for (size_t i = 0; i < used; i++) {
                ck_obs_elem(m, a, m->first >= 0 ? (first + i) % n : i);
                putchar(',');
            }
            putchar(']');
            break;
        }
        case CKR_LOCK: fputs(ck_get(q, 32) ? "locked" : "unlocked", stdout); break;
        case CKR_NULL: memcpy(&v, q, sizeof v); if (!ck_freed(v)) ck_obs_ptr(v); break;
        }
        putchar(',');
    }
    putchar('}');
}

/* talloc keeps the parent in the header of an allocation's first child only,
   and ta_get_parent returns just that, so the parent of any other child is
   found as ta.c finds it, back over its siblings. The header lies before the
   allocation; how far is read off two allocations. */
struct ck_ta_header { size_t size; struct ck_ta_header *prev, *next, *child, *parent; };

static ptrdiff_t ck_ta_offset(void)
{
    static ptrdiff_t found;
    if (found)
        return found;
    char *a = ta_alloc_size(NULL, 1), *b = ta_alloc_size(a, 2);
    for (ptrdiff_t k = sizeof(struct ck_ta_header); !found && k <= 256; k += 8) {
        struct ck_ta_header *h = (void *)(b - k);
        if (h->size == 2 && h->parent == (void *)(a - k) && !h->prev)
            found = k;
    }
    if (!found)
        ck_die("no talloc header before an allocation");
    ta_free(a);
    return found;
}

static void *ck_ta_parent(void *p)
{
    struct ck_ta_header *h = (void *)((char *)p - ck_ta_offset());
    while (h->prev)
        h = h->prev;
    return h->parent ? (char *)h->parent + ck_ta_offset() : NULL;
}

static void ck_obs_heap(void)
{
    for (int i = 0; i < ck_nobjs; i++) {
        printf(" o%d=", i);
        if (ck_objs[i].gone) {
            fputs("freed", stdout);
            continue;
        }
        void *parent = ck_ta_parent(ck_objs[i].p);
        int k = parent ? ck_obj_number(parent) : -1;
        if (k >= 0)
            printf("o%d", k);
        else
            putchar(parent ? '+' : '-');
        ck_obs_rec(ck_objs[i].rec, ck_objs[i].p);
    }
}

static void ck_case(int expect_abort);

/* Runs the case in a process of its own, so that what the function leaves in
   static storage, which may point into the records, is gone with the next
   input, as it is in the model. Ends the harness as the child ended. */
static void ck_apart(int expect_abort)
{
    fflush(stdout);
    pid_t pid = fork();
    if (pid < 0)
        ck_die("fork failed");
    if (pid == 0) {
        alarm(CK_SECONDS);
        ck_hold = 1;
        ck_case(expect_abort);
        fflush(stdout);
        _exit(0);
    }
    int st = 0;
    while (waitpid(pid, &st, 0) < 0)
        ;
    if (WIFSIGNALED(st))
        kill(getpid(), WTERMSIG(st));
    if (!WIFEXITED(st) || WEXITSTATUS(st))
        _exit(1);
}

#include <stdarg.h>

static volatile int ck_catch;
static unsigned char *ck_term;
static size_t ck_nterm, ck_cap_term;

/* In parentheses, since <stdio.h> may have macros of these names. */
extern size_t (fwrite_unlocked)(const void *p, size_t size, size_t n, FILE *f);
extern int (fflush_unlocked)(FILE *f);
extern int (vasprintf)(char **s, const char *fmt, va_list ap);

static int ck_caught(FILE *f)
{
    return ck_catch && (f == stderr || f == stdout);
}

static void ck_keep(const void *p, size_t n)
{
    if (ck_nterm + n > ck_cap_term) {
        ck_cap_term = (ck_nterm + n) * 2 + 256;
        ck_term = __libc_realloc(ck_term, ck_cap_term);
        if (!ck_term)
            ck_die("out of memory");
    }
    memcpy(ck_term + ck_nterm, p, n);
    ck_nterm += n;
}

static void ck_write(FILE *f, const void *p, size_t n)
{
    unsigned char number = f == stderr ? 2 : 1;
    if (!ck_caught(f)) {
        (fwrite_unlocked)(p, 1, n, f);
        return;
    }
    ck_keep(&number, 1);
    ck_keep(p, n);
}

static int ck_vprint(FILE *f, const char *fmt, va_list ap)
{
    char *s = NULL;
    int n = (vasprintf)(&s, fmt, ap);
    if (n < 0)
        ck_die("vasprintf failed");
    ck_write(f, s, n);
    free(s);
    return n;
}

/* Declared under names of their own, since <stdio.h> may hold inline
   versions of the real ones. */
size_t ck_fwrite(const void *p, size_t size, size_t n, FILE *f) __asm__("fwrite");
size_t ck_fwrite(const void *p, size_t size, size_t n, FILE *f)
{
    ck_write(f, p, size * n);
    return size ? n : 0;
}

int ck_fputs(const char *s, FILE *f) __asm__("fputs");
int ck_fputs(const char *s, FILE *f)
{
    ck_write(f, s, strlen(s));
    return 1;
}

int ck_fputc(int c, FILE *f) __asm__("fputc");
int ck_fputc(int c, FILE *f)
{
    unsigned char b = c;
    ck_write(f, &b, 1);
    return b;
}

int ck_fflush(FILE *f) __asm__("fflush");
int ck_fflush(FILE *f)
{
    unsigned char number = f == stderr ? 0x12 : 0x11;
    if (!f || !ck_caught(f))
        return (fflush_unlocked)(f);
    ck_keep(&number, 1);
    return 0;
}

int ck_vfprintf(FILE *f, const char *fmt, va_list ap) __asm__("vfprintf");
int ck_vfprintf(FILE *f, const char *fmt, va_list ap)
{
    return ck_vprint(f, fmt, ap);
}

int ck_vfprintf_chk(FILE *f, int flag, const char *fmt, va_list ap) __asm__("__vfprintf_chk");
int ck_vfprintf_chk(FILE *f, int flag, const char *fmt, va_list ap)
{
    (void)flag;
    return ck_vprint(f, fmt, ap);
}

int ck_fprintf(FILE *f, const char *fmt, ...) __asm__("fprintf");
int ck_fprintf(FILE *f, const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    int n = ck_vprint(f, fmt, ap);
    va_end(ap);
    return n;
}

int ck_fprintf_chk(FILE *f, int flag, const char *fmt, ...) __asm__("__fprintf_chk");
int ck_fprintf_chk(FILE *f, int flag, const char *fmt, ...)
{
    (void)flag;
    va_list ap;
    va_start(ap, fmt);
    int n = ck_vprint(f, fmt, ap);
    va_end(ap);
    return n;
}

static void ck_obs_term(void)
{
    if (ck_nterm) {
        fputs(" term=", stdout);
        ck_bytes(ck_term, ck_nterm);
    }
    ck_nterm = 0;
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

static struct item * rd0(void)
{
    return ck_read_obj(0, NULL);
}

static struct item * * rd1(void)
{
    const char *t = ck_tok();
    if (t[0] == 'N')
        return NULL;
    struct item * *p = malloc(sizeof(struct item *));
    if (!p)
        ck_die("out of memory");
    *p = rd0();
    ck_reg(p, sizeof(struct item *), CK_OBJ);
    return p;
}

static void ob2(struct item * v)
{
    ck_obs_obj(0, v);
}

static void ob3(struct item * * v)
{
    if (!v) {
        fputs("null", stdout);
        return;
    }
    putchar('*');
    ob2(*v);
}

static struct item * rd4(void)
{
    return ck_read_obj(0, NULL);
}

static struct item * * rd5(void)
{
    const char *t = ck_tok();
    if (t[0] == 'N')
        return NULL;
    struct item * *p = malloc(sizeof(struct item *));
    if (!p)
        ck_die("out of memory");
    *p = rd4();
    ck_reg(p, sizeof(struct item *), CK_OBJ);
    return p;
}

static void ob6(struct item * v)
{
    ck_obs_obj(0, v);
}

static void ob7(struct item * * v)
{
    if (!v) {
        fputs("null", stdout);
        return;
    }
    putchar('*');
    ob6(*v);
}

static void ob8(int v)
{
    printf("%lld", (long long)v);
}

static void ck_case(int expect_abort)
{
    ck_nslots = 0;
    struct item * * a0 = rd1();
    struct item * * a1 = rd5();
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
            ck_catch = 1;
    (void)by_index(a0, a1);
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
    ck_catch = 1;
    int r = by_index(a0, a1);
    ck_catch = 0;
    fputs("ok ret=", stdout);
    ob8(r);
    fputs(" a0=", stdout);
    ob3(a0);
    fputs(" a1=", stdout);
    ob7(a1);
    ck_obs_heap();
    ck_obs_term();
    ck_obs_inputs();
    ck_obs_slots();
}
