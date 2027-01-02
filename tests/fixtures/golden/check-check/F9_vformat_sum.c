#if !defined(_POSIX_C_SOURCE) && !defined(_GNU_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif
#include "REPO/tests/fixtures/check.c"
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

static const char * rd0(void)
{
    const char *t = ck_tok();
    ck_fmt = (int)strtol(t + 1, NULL, 10);
    switch (ck_fmt) {
    case 0: return "%d";
    case 1: return "%i";
    case 2: return "%5d";
    case 3: return "%-5d|";
    case 4: return "%05d";
    case 5: return "%+d";
    case 6: return "% d";
    case 7: return "%.3d";
    case 8: return "%.0d";
    case 9: return "%hhd";
    case 10: return "%hd";
    case 11: return "%ld";
    case 12: return "%lld";
    case 13: return "%u";
    case 14: return "%lu";
    case 15: return "%llu";
    case 16: return "%zu";
    case 17: return "%x";
    case 18: return "%X";
    case 19: return "%#x";
    case 20: return "%08x";
    case 21: return "%o";
    case 22: return "%#o";
    case 23: return "%02X";
    case 24: return "\\u%04x";
    case 25: return "%hhx";
    case 26: return "%hx";
    case 27: return "%c";
    case 28: return "\\%c";
    case 29: return "%3c|";
    case 30: return "%s";
    case 31: return "%.3s";
    case 32: return "%8s|";
    case 33: return "%-8s|";
    case 34: return "%s%s";
    case 35: return "%f";
    case 36: return "%.2f";
    case 37: return "%.0f";
    case 38: return "%#.0f";
    case 39: return "%10.3f";
    case 40: return "%-+12.4f|";
    case 41: return "%010.2f";
    case 42: return "%F";
    case 43: return "%.17f";
    case 44: return "%s%f%s";
    case 45: return "%*d";
    case 46: return "%-*d|";
    case 47: return "%.*d";
    case 48: return "%*.*s|";
    case 49: return "%%";
    case 50: return "";
    case 51: return "plain text";
    case 52: return "a%db%sc%fd";
    case 53: return "%d %u %x %c %s %f";
    }
    ck_die("bad format index");
    return NULL;
}

static void ob1(unsigned int v)
{
    printf("%llu", (unsigned long long)v);
}

static unsigned int ck_vcall(const char * a0, ...)
{
    va_list ap;
    va_start(ap, a0);
    unsigned int r = vformat_sum(a0, ap);
    va_end(ap);
    return r;
}

static unsigned int ck_call(const char * a0)
{
    switch (ck_fmt) {
    case 0: {
        int x0 = (int)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 1: {
        int x0 = (int)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 2: {
        int x0 = (int)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 3: {
        int x0 = (int)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 4: {
        int x0 = (int)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 5: {
        int x0 = (int)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 6: {
        int x0 = (int)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 7: {
        int x0 = (int)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 8: {
        int x0 = (int)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 9: {
        int x0 = (int)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 10: {
        int x0 = (int)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 11: {
        long x0 = (long)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 12: {
        long long x0 = (long long)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 13: {
        unsigned int x0 = (unsigned int)ck_uint();
        return ck_vcall(a0, x0);
    }
    case 14: {
        unsigned long x0 = (unsigned long)ck_uint();
        return ck_vcall(a0, x0);
    }
    case 15: {
        unsigned long long x0 = (unsigned long long)ck_uint();
        return ck_vcall(a0, x0);
    }
    case 16: {
        unsigned long x0 = (unsigned long)ck_uint();
        return ck_vcall(a0, x0);
    }
    case 17: {
        unsigned int x0 = (unsigned int)ck_uint();
        return ck_vcall(a0, x0);
    }
    case 18: {
        unsigned int x0 = (unsigned int)ck_uint();
        return ck_vcall(a0, x0);
    }
    case 19: {
        unsigned int x0 = (unsigned int)ck_uint();
        return ck_vcall(a0, x0);
    }
    case 20: {
        unsigned int x0 = (unsigned int)ck_uint();
        return ck_vcall(a0, x0);
    }
    case 21: {
        unsigned int x0 = (unsigned int)ck_uint();
        return ck_vcall(a0, x0);
    }
    case 22: {
        unsigned int x0 = (unsigned int)ck_uint();
        return ck_vcall(a0, x0);
    }
    case 23: {
        unsigned int x0 = (unsigned int)ck_uint();
        return ck_vcall(a0, x0);
    }
    case 24: {
        unsigned int x0 = (unsigned int)ck_uint();
        return ck_vcall(a0, x0);
    }
    case 25: {
        unsigned int x0 = (unsigned int)ck_uint();
        return ck_vcall(a0, x0);
    }
    case 26: {
        unsigned int x0 = (unsigned int)ck_uint();
        return ck_vcall(a0, x0);
    }
    case 27: {
        int x0 = (int)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 28: {
        int x0 = (int)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 29: {
        int x0 = (int)ck_sint();
        return ck_vcall(a0, x0);
    }
    case 30: {
        char * x0 = ck_cstr();
        return ck_vcall(a0, x0);
    }
    case 31: {
        char * x0 = ck_cstr();
        return ck_vcall(a0, x0);
    }
    case 32: {
        char * x0 = ck_cstr();
        return ck_vcall(a0, x0);
    }
    case 33: {
        char * x0 = ck_cstr();
        return ck_vcall(a0, x0);
    }
    case 34: {
        char * x0 = ck_cstr();
        char * x1 = ck_cstr();
        return ck_vcall(a0, x0, x1);
    }
    case 35: {
        double x0 = ck_f64();
        return ck_vcall(a0, x0);
    }
    case 36: {
        double x0 = ck_f64();
        return ck_vcall(a0, x0);
    }
    case 37: {
        double x0 = ck_f64();
        return ck_vcall(a0, x0);
    }
    case 38: {
        double x0 = ck_f64();
        return ck_vcall(a0, x0);
    }
    case 39: {
        double x0 = ck_f64();
        return ck_vcall(a0, x0);
    }
    case 40: {
        double x0 = ck_f64();
        return ck_vcall(a0, x0);
    }
    case 41: {
        double x0 = ck_f64();
        return ck_vcall(a0, x0);
    }
    case 42: {
        double x0 = ck_f64();
        return ck_vcall(a0, x0);
    }
    case 43: {
        double x0 = ck_f64();
        return ck_vcall(a0, x0);
    }
    case 44: {
        char * x0 = ck_cstr();
        double x1 = ck_f64();
        char * x2 = ck_cstr();
        return ck_vcall(a0, x0, x1, x2);
    }
    case 45: {
        int x0 = (int)ck_sint();
        int x1 = (int)ck_sint();
        return ck_vcall(a0, x0, x1);
    }
    case 46: {
        int x0 = (int)ck_sint();
        int x1 = (int)ck_sint();
        return ck_vcall(a0, x0, x1);
    }
    case 47: {
        int x0 = (int)ck_sint();
        int x1 = (int)ck_sint();
        return ck_vcall(a0, x0, x1);
    }
    case 48: {
        int x0 = (int)ck_sint();
        int x1 = (int)ck_sint();
        char * x2 = ck_cstr();
        return ck_vcall(a0, x0, x1, x2);
    }
    case 49: {
        return ck_vcall(a0);
    }
    case 50: {
        return ck_vcall(a0);
    }
    case 51: {
        return ck_vcall(a0);
    }
    case 52: {
        int x0 = (int)ck_sint();
        char * x1 = ck_cstr();
        double x2 = ck_f64();
        return ck_vcall(a0, x0, x1, x2);
    }
    case 53: {
        int x0 = (int)ck_sint();
        unsigned int x1 = (unsigned int)ck_uint();
        unsigned int x2 = (unsigned int)ck_uint();
        int x3 = (int)ck_sint();
        char * x4 = ck_cstr();
        double x5 = ck_f64();
        return ck_vcall(a0, x0, x1, x2, x3, x4, x5);
    }
    }
    ck_die("bad format index");
    return (unsigned int){0};
}

static void ck_case(int expect_abort)
{
    ck_nslots = 0;
    const char * a0 = rd0();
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
            (void)ck_call(a0);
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
    unsigned int r = ck_call(a0);
    fputs("ok ret=", stdout);
    ob1(r);
    ck_obs_inputs();
    ck_obs_slots();
}
