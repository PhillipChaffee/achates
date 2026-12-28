/* The contracts `Equiv.Host.configNetwork`, `Equiv.Host.configAvopts`,
   `Equiv.Host.userPath` and `Equiv.Contract.snprintfLld`, and what
   `Equiv.Doubles` says of a `double` (equiv/Equiv/NetHost.lean;
   src/equiv/links_net.rs and src/equiv/links_libc.rs), against mpv's
   compiled C (libmpv.a of rmpv's formal/.mpv-build, the build the emitted
   C is checked against).

   The contracts, in plain words. `mp_get_config_group (parent, global,
   &mp_network_conf)` returns a new talloc allocation under `parent` that
   holds, at the offsets the emitted C reads, the network options the world
   holds: a `bool` is 0 or 1, a text is a C string of its own or NULL, the
   header lines are an array of such strings that ends in NULL, or NULL, and
   the timeout is a `double`. With `&stream_lavf_conf` it holds, at byte 0,
   an array of keys and values in turn that ends in NULL, or NULL.
   `mp_get_user_path (parent, global, path)` returns a new allocation under
   `parent` that holds the path. No byte of the caller's objects is written.
   `snprintf (buf, 80, "%lld", v)` leaves in `buf` the digits of `v` and a
   NUL, 21 bytes at most, and writes nothing else. A timeout above 0 times
   1e6 is the number C has.

   Their one caller in stream/ is `mp_setup_av_network_options` of
   stream_lavf.c.

   The check makes one mpv handle with all the options set and one with the
   defaults, and compares each member, the parents, a canary allocation under
   the same parent, and that a string of the copy is in no block that the
   caller had. It writes 200000 numbers of 64 bits with snprintf and with the
   port's digits (`conv_lld` of the port's crates/stream/src/printf.rs,
   written out here), and compares the two operations on 200000 doubles with
   the port's (`real/cdouble.rs`), for those whose million times a
   `long long` has.

   Build and run (the include and library flags of the mpv build):
     B=/home/user/rmpv/formal/.mpv-build
     cc -std=gnu11 -O1 @$B/harness.rsp -o net_options_check \
       docs/research/contract-check/net_options_check.c \
       $B/libmpv.a @$B/harness-link.rsp
     ./net_options_check
   It exits with 0 when nothing differs. Built with -DPLANT=1, a planted
   bug, it reads `tls_verify` one byte later; with -DPLANT=2 it takes the
   caller's path for the new one; with -DPLANT=3 the digits of a number
   below 0 are those of the number without its sign bit; with -DPLANT=4 the
   timeout goes through a `float`. Each exits with 1.

   Run on 2026-12-27 with mpv's build of formal/.mpv: 186 checks of the
   options and 596747 in all, 0 differ; 2 differ with PLANT=1, 32 with
   PLANT=2, 98473 with PLANT=3, 132935 with PLANT=4. */
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "common/global.h"
#include "mpv/client.h"
#include "options/m_config.h"
#include "options/path.h"
#include "player/client.h"
#include "stream/network.h"
#include "ta/ta_talloc.h"

extern const struct m_sub_options stream_lavf_conf;

/* The offsets the emitted C reads and the contract names. */
#if defined(PLANT) && PLANT == 1
#define OFF_TLS_VERIFY 41
#else
#define OFF_TLS_VERIFY 40
#endif
_Static_assert(offsetof(struct mp_network_opts, cookies_enabled) == 0, "cookies");
_Static_assert(offsetof(struct mp_network_opts, cookies_file) == 8, "cookies_file");
_Static_assert(offsetof(struct mp_network_opts, useragent) == 16, "useragent");
_Static_assert(offsetof(struct mp_network_opts, referrer) == 24, "referrer");
_Static_assert(offsetof(struct mp_network_opts, http_header_fields) == 32, "headers");
_Static_assert(offsetof(struct mp_network_opts, tls_ca_file) == 48, "ca_file");
_Static_assert(offsetof(struct mp_network_opts, tls_cert_file) == 56, "cert_file");
_Static_assert(offsetof(struct mp_network_opts, tls_key_file) == 64, "key_file");
_Static_assert(offsetof(struct mp_network_opts, timeout) == 72, "timeout");
_Static_assert(offsetof(struct mp_network_opts, http_proxy) == 80, "proxy");

static int checks, differ;

static void expect(bool ok, const char *what)
{
    checks++;
    if (!ok && differ++ < 5)
        printf("  differs: %s\n", what);
}

/* The newest child of `tp`. ta keeps the parent's header in the first child
   only, so the header is read before a new child, which must have it then. */
static bool under(void *tp, void *child)
{
    void *parent = ta_get_parent(child);
    return parent && parent == ta_get_parent(talloc_new(tp));
}

static char *text(const char *o, size_t at)
{
    char *p;
    memcpy(&p, o + at, sizeof(p));
    return p;
}

/* The strings the caller had before a call: none of the copy's is one. */
static const char *had[64];
static int hads;

static void expect_text(const char *p, const char *want, const char *what)
{
    expect(want ? p && !strcmp(p, want) : !p, what);
    for (int i = 0; p && i < hads; i++)
        if (had[i] == p)
            expect(false, "a string the caller had");
    if (p && hads < 64)
        had[hads++] = p;
}

static void expect_list(const char *o, size_t at, const char *const *want, const char *what)
{
    char **l = (char **)text(o, at);
    int n = 0;
    if (l)
        for (; l[n] && want && want[n]; n++)
            expect_text(l[n], want[n], what);
    expect(l ? !l[n] && (!want || !want[n]) : !want, what);
}

struct options {
    bool cookies, verify;
    const char *cookies_file, *useragent, *referrer, *const *headers, *ca, *cert, *key, *proxy,
        *const *avopts;
    double timeout;
};

static void check_one(mpv_handle *h, const struct options *want)
{
    struct mpv_global *global = mp_client_get_global(h);
    void *tp = talloc_new(NULL);
    unsigned char *canary = talloc_size(tp, 256);
    memset(canary, 0xAA, 256);
    hads = 0;
    for (int round = 0; round < 2; round++) {
        char *o = mp_get_config_group(tp, global, &mp_network_conf);
        expect(under(tp, o), "options: parent");
        expect(*(unsigned char *)o == want->cookies, "cookies");
        expect_text(text(o, 8), want->cookies_file, "cookies-file");
        expect_text(text(o, 16), want->useragent, "user-agent");
        expect_text(text(o, 24), want->referrer, "referrer");
        expect_list(o, 32, want->headers, "http-header-fields");
        expect(*(unsigned char *)(o + OFF_TLS_VERIFY) == want->verify, "tls-verify");
        expect_text(text(o, 48), want->ca, "tls-ca-file");
        expect_text(text(o, 56), want->cert, "tls-cert-file");
        expect_text(text(o, 64), want->key, "tls-key-file");
        double t;
        memcpy(&t, o + 72, sizeof(t));
        expect(t == want->timeout, "network-timeout");
        expect_text(text(o, 80), want->proxy, "http-proxy");

        char *a = mp_get_config_group(tp, global, &stream_lavf_conf);
        expect(under(tp, a), "avopts: parent");
        expect_list(a, 0, want->avopts, "stream-lavf-o");

        const char *home = getenv("HOME");
        char joined[4096];
        snprintf(joined, sizeof(joined), "%s/c.txt", home ? home : "");
        const char *paths[][2] = {
            {"", ""}, {"c.txt", "c.txt"}, {"/etc/c.txt", "/etc/c.txt"}, {"~x", "~x"},
            {"~/c.txt", joined}, {"~~/no such file", NULL}, {"~~cache/c", NULL},
        };
        for (size_t i = 0; i < sizeof(paths) / sizeof(paths[0]); i++) {
            char *path = strdup(paths[i][0]);
            char *r = mp_get_user_path(tp, global, path);
            expect(r && under(tp, r), "path: parent");
#if defined(PLANT) && PLANT == 2
            r = path;
#endif
            expect(r != path, "path: a new allocation");
            expect(!strcmp(path, paths[i][0]), "path: the caller's is as it was");
            if (paths[i][1])
                expect(!strcmp(r, paths[i][1]), "path");
            free(path);
        }
    }
    bool same = true;
    for (int i = 0; i < 256; i++)
        same &= canary[i] == 0xAA;
    expect(same, "canary after the calls");
    talloc_free(tp);
}

static uint64_t random64(void)
{
    uint64_t v = (uint64_t)rand() << 42 ^ (uint64_t)rand() << 21 ^ (uint64_t)rand();
    return v >> rand() % 64;
}

/* The port's `conv_lld`. */
static size_t conv_lld(int64_t v, char *out)
{
#if defined(PLANT) && PLANT == 3
    uint64_t u = (uint64_t)v & INT64_MAX;
#else
    uint64_t u = v < 0 ? 0 - (uint64_t)v : (uint64_t)v;
#endif
    char digits[24];
    size_t n = 0, len = 0;
    do {
        digits[n++] = '0' + u % 10;
        u /= 10;
    } while (u);
    if (v < 0)
        out[len++] = '-';
    while (n)
        out[len++] = digits[--n];
    return len;
}

static void numbers(void)
{
    for (int k = 0; k < 200000; k++) {
        int64_t v = (int64_t)random64();
        if (k % 2)
            v = (int64_t)(0 - (uint64_t)v);
        if (k == 0)
            v = INT64_MIN;
        if (k == 2)
            v = INT64_MAX;
        char buf[80 + 32], want[32];
        memset(buf, 0x55, sizeof(buf));
        snprintf(buf + 16, 80, "%lld", (long long)v);
        size_t n = conv_lld(v, want);
        bool ok = n <= 20 && !memcmp(buf + 16, want, n) && !buf[16 + n];
        for (size_t i = 0; i < sizeof(buf); i++)
            if ((i < 16 || i > 16 + n) && buf[i] != 0x55)
                ok = false;
        expect(ok, "snprintf");
    }
    int above = 0;
    for (int k = 0; k < 200000; k++) {
        uint64_t bits = k % 2 ? random64() : ((uint64_t)(1023 + rand() % 60 - 20) << 52 | random64() >> 12);
        double t;
        memcpy(&t, &bits, sizeof(t));
        double port;
        memcpy(&port, &bits, sizeof(port));
#if defined(PLANT) && PLANT == 4
        port = (float)port;
#endif
        /* What the port asks (`double_gt_zero`, `double_micros`). */
        bool gt = port > 0.0;
        expect(gt == (t > 0), "a double above 0");
        if (t > 0 && t * 1e6 < 9223372036854775808.0) {
            above++;
            expect((int64_t)(port * 1000000.0) == (long long)(t * 1e6), "a double's microseconds");
        }
    }
    printf("net_options: %d doubles above 0 that fit\n", above);
}

int main(void)
{
    srand(1);
    static const char *const headers[] = {"X-One: 1", "X-Two: a b", NULL};
    static const char *const avopts[] = {"key", "value", "other", "", NULL};
    static const struct options set = {
        .cookies = true, .verify = true, .cookies_file = "~/cookies.txt", .useragent = "an agent",
        .referrer = "http://a/", .headers = headers, .ca = "/ca", .cert = "/cert", .key = "/key",
        .proxy = "http://p:1", .avopts = avopts, .timeout = 12.75,
    }, defaults = {.useragent = "libmpv", .timeout = 60};
    mpv_handle *h = mpv_create();
    const char *const args[][2] = {
        {"cookies", "yes"}, {"cookies-file", "~/cookies.txt"}, {"user-agent", "an agent"},
        {"referrer", "http://a/"}, {"http-header-fields", "X-One: 1,X-Two: a b"},
        {"tls-verify", "yes"}, {"tls-ca-file", "/ca"}, {"tls-cert-file", "/cert"},
        {"tls-key-file", "/key"}, {"network-timeout", "12.75"}, {"http-proxy", "http://p:1"},
        {"stream-lavf-o", "key=value,other="},
    };
    for (size_t i = 0; i < sizeof(args) / sizeof(args[0]); i++)
        expect(mpv_set_option_string(h, args[i][0], args[i][1]) >= 0, args[i][0]);
    check_one(h, &set);
    mpv_destroy(h);
    h = mpv_create();
    check_one(h, &defaults);
    mpv_destroy(h);
    int options = checks;
    numbers();
    printf("net_options: %d checks of the options, %d in all, %d differ\n", options, checks, differ);
    return differ != 0;
}
