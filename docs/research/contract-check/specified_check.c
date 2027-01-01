/* What the order analysis takes from the specifications of functions
   outside a selection (the table SPECIFIED of src/emit/world.rs), against
   the compiled functions:
     external-reads     strncasecmp, strcasecmp and memrchr write nothing;
     external-makes     ta_asprintf and av_packet_alloc write only the
                        object they make, a new one on each call;
     external-constant  the six *_version functions of FFmpeg return one
                        number for a whole run.
   Where C leaves the order of two operands open, the emitted definition
   takes one order; these facts are why the other gives the same result.
   The check does what the rule is used for: it evaluates two calls in both
   orders and compares. What the caller owns lies in pages the program may
   not write while the calls run, so a write to it is a fault, and the
   fault is counted. Lengths run from 0, and the empty string is first.
   Build and run, in the directory of mpv's build (MPV is its source):
     cc -std=c11 -O2 -fno-builtin -I$MPV -I. -o /tmp/specified_check \
       specified_check.c @harness-link.rsp
     /tmp/specified_check
   It prints, with FFmpeg 6.1 and glibc 2.39 on x86-64:
     external-reads: 4464 cases, 0 differ, 0 faults
     external-makes: 432 cases, 0 differ, 0 faults
     external-constant: 36 cases, 0 differ, 0 faults
   Built with -DPLANT, each group calls one function that breaks its fact:
   a strcasecmp that lowers the case in place, an av_packet_alloc that
   returns the packet before, an avutil_version that counts:
     external-reads: 2340 cases, 0 differ, 60 faults
     external-makes: 432 cases, 144 differ, 0 faults
     external-constant: 36 cases, 11 differ, 0 faults */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <strings.h>
#include <sys/mman.h>

#include <libavcodec/avcodec.h>
#include <libavcodec/packet.h>
#include <libavfilter/avfilter.h>
#include <libavformat/avformat.h>
#include <libavutil/avutil.h>
#include <libswresample/swresample.h>
#include <libswscale/swscale.h>

#include "ta/ta.h"

static sigjmp_buf back;
static void fault(int sig) { siglongjmp(back, sig); }

/* One page for what the caller owns. */
static char *page;
static void seal(void) { mprotect(page, 4096, PROT_READ); }
static void unseal(void) { mprotect(page, 4096, PROT_READ | PROT_WRITE); }

#ifdef PLANT
static int ck_strcasecmp(const char *a, const char *b)
{
    for (char *p = (char *)a; *p; p++) {
        if (*p >= 'A' && *p <= 'Z')
            *p += 32;
    }
    return strcasecmp(a, b);
}
static AVPacket *ck_packet(void)
{
    static AVPacket *last;
    if (!last)
        last = av_packet_alloc();
    return last;
}
static unsigned ck_version(void)
{
    static unsigned n;
    return n++;
}
#else
#define ck_strcasecmp strcasecmp
#define ck_packet av_packet_alloc
#define ck_version avutil_version
#endif

static const char *const words[] = {
    "", "a", "A", "aB", "Ab", "abc", "ABD", "\xc3\x89", "\xc3\xa9", "0 %s",
    "a long string that passes the sixteen bytes one vector step compares",
    "A LONG STRING THAT PASSES THE SIXTEEN BYTES ONE VECTOR STEP COMPARES",
};
enum { WORDS = sizeof words / sizeof words[0] };

static long cases, differ, faults;

static void same(int ok)
{
    cases++;
    differ += !ok;
}

/* The results of two calls, f first or g first. */
#define BOTH(T, f, g, eq) do { \
        T f1 = (f); T g1 = (g); T g2 = (g); T f2 = (f); \
        same(eq(f1, f2) && eq(g1, g2)); \
    } while (0)
#define EQ(a, b) ((a) == (b))

static void reads(const char *a, const char *b)
{
    size_t n = strlen(a) + 1;
    char *x = page, *y = page + 2048;
    unseal();
    strcpy(x, a);
    strcpy(y, b);
    seal();
    if (sigsetjmp(back, 1)) {
        faults++;
        return;
    }
    BOTH(int, ck_strcasecmp(x, y), (int)x[0], EQ);
    for (size_t k = 0; k <= n; k++) {
        BOTH(int, strncasecmp(x, y, k), strcasecmp(y, x), EQ);
        BOTH(void *, memrchr(x, b[0], k < n ? k : n), memrchr(y, 0, 1), EQ);
    }
}

/* Two new strings of one text. */
static int same_text(char *a, char *b) { return a != b && !strcmp(a, b); }

static int same_packet(AVPacket *a, AVPacket *b)
{
    return a && b && a != b && a->pts == b->pts && a->dts == b->dts &&
           a->pos == b->pos && a->data == b->data && a->size == b->size &&
           a->stream_index == b->stream_index && a->flags == b->flags &&
           a->side_data == b->side_data && a->opaque == b->opaque;
}

static void makes(const char *a, const char *b)
{
    char *x = page, *y = page + 2048;
    unseal();
    strcpy(x, a);
    strcpy(y, b);
    seal();
    if (sigsetjmp(back, 1)) {
        faults++;
        return;
    }
    void *ctx = ta_new_context(NULL);
    BOTH(char *, ta_asprintf(ctx, "%s/%d", x, 1), ta_asprintf(NULL, "%s", y), same_text);
    BOTH(AVPacket *, ck_packet(), ck_packet(), same_packet);
    same(!strcmp(x, a) && !strcmp(y, b));
    ta_free(ctx);
}

static void constants(void)
{
    unsigned (*const f[])(void) = {
        avcodec_version, avfilter_version, avformat_version,
        ck_version, swresample_version, swscale_version,
    };
    enum { N = sizeof f / sizeof f[0] };
    for (int i = 0; i < N; i++) {
        for (int j = 0; j < N; j++)
            BOTH(unsigned, f[i](), f[j](), EQ);
    }
}

static void report(const char *fact)
{
    printf("%s: %ld cases, %ld differ, %ld faults\n", fact, cases, differ, faults);
    cases = differ = faults = 0;
}

int main(void)
{
    page = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    signal(SIGSEGV, fault);
    for (int i = 0; i < WORDS; i++) {
        for (int j = 0; j < WORDS; j++)
            reads(words[i], words[j]);
    }
    report("external-reads");
    for (int i = 0; i < WORDS; i++) {
        for (int j = 0; j < WORDS; j++)
            makes(words[i], words[j]);
    }
    report("external-makes");
    constants();
    report("external-constant");
    return 0;
}
