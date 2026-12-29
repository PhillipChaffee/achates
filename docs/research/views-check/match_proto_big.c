/* match_proto on a url of 2^31 bytes or more, against the Rust port's.
 * C's match_proto is copied from mpv's stream/stream.c, with mp_is_url
 * and its helpers from misc/path_utils.c, misc/bstr.c, misc/bstr.h and
 * misc/ctype.h. The port's is written out from rmpv's
 * crates/stream/src/stream.rs (`match_proto`, `cstr_from`) and
 * crates/misc/src/clib.rs (`strlen`, `cstr_at`, `tolower`,
 * `strncasecmp`, `strncmp`), line by line, with Rust's `i32` addition
 * `l + 3`, which panics on overflow (Aeneas's translation fails there).
 *
 * The url is `a` bytes up to the length asked minus 3, then `://`; proto
 * is the same `a` bytes. C returns `url + l + 3`, the end of the url. The
 * port's `l + 3` overflows from `l = 2^31 - 3` on, so for a url of 2^31
 * bytes C returns a pointer and the port panics. A match needs `l + 3`
 * bytes of url, so no url shorter than 2^31 bytes gets there: the
 * theorem of match_proto assumes `s_url.length < 2 ^ 31`.
 *
 * The strings' bytes are one 1 MiB block of `a` bytes mapped again and
 * again, so a string of 2 GiB takes about 1 MiB of memory.
 *
 * With `plant` after the length, the port adds 2 in place of 3 (a planted
 * bug): the two then differ at every length.
 *
 * Build and run:
 *   cc -std=c11 -O2 -o match_proto_big match_proto_big.c
 *   ./match_proto_big              (2^31 bytes: the port panics, exit 1)
 *   ./match_proto_big 2147483647   (2^31 - 1 bytes: the same, exit 0)
 *   ./match_proto_big 100          (the same, exit 0)
 *   ./match_proto_big 100 plant    (they differ, exit 1) */
#define _GNU_SOURCE
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/mman.h>
#include <unistd.h>

/* mpv */

typedef struct bstr { unsigned char *start; size_t len; } bstr;
#define MPMIN(a, b) ((a) > (b) ? (b) : (a))
#define MPMAX(a, b) ((a) > (b) ? (a) : (b))

static inline int mp_isupper(char c) { return c >= 'A' && c <= 'Z'; }
static inline int mp_islower(char c) { return c >= 'a' && c <= 'z'; }
static inline int mp_isdigit(char c) { return c >= '0' && c <= '9'; }
static inline int mp_isalpha(char c) { return mp_isupper(c) || mp_islower(c); }
static inline int mp_isalnum(char c) { return mp_isalpha(c) || mp_isdigit(c); }

static inline struct bstr bstr0(const char *s)
{
    return (struct bstr){(unsigned char *)s, s ? strlen(s) : 0};
}

static struct bstr bstr_splice(struct bstr str, int start, int end)
{
    if (!str.len)
        return str;

    if (start < 0)
        start += str.len;
    if (end < 0)
        end += str.len;
    end = MPMIN(end, str.len);
    start = MPMAX(start, 0);
    end = MPMAX(end, start);
    str.start += start;
    str.len = end - start;
    return str;
}

static inline bool bstr_startswith(struct bstr str, struct bstr prefix)
{
    if (str.len < prefix.len)
        return false;
    return !memcmp(str.start, prefix.start, prefix.len);
}

static int bstr_find(struct bstr haystack, struct bstr needle)
{
    for (int i = 0; i < haystack.len; i++)
        if (bstr_startswith(bstr_splice(haystack, i, haystack.len), needle))
            return i;
    return -1;
}

static inline int bstr_find0(struct bstr haystack, const char *needle)
{
    return bstr_find(haystack, bstr0(needle));
}

static bool mp_is_url(bstr path)
{
    int proto = bstr_find0(path, "://");
    if (proto < 1)
        return false;
    // Per RFC3986, the first character of the protocol must be alphabetic.
    // The rest must be alphanumeric plus -, + and .
    for (int i = 0; i < proto; i++) {
        unsigned char c = path.start[i];
        if ((i == 0 && !mp_isalpha(c)) ||
            (!mp_isalnum(c) && c != '.' && c != '-' && c != '+'))
        {
            return false;
        }
    }
    return true;
}

static const char *match_proto(const char *url, const char *proto)
{
    int l = strlen(proto);
    if (l > 0) {
        if (strncasecmp(url, proto, l) == 0 && strncmp("://", url + l, 3) == 0)
            return url + l + 3;
    } else if (!mp_is_url(bstr0(url))) {
        return url; // pure filenames
    }
    return NULL;
}

/* The port, on slices: a pointer and a length. */

typedef struct { const unsigned char *p; size_t len; } slice;

static unsigned char cstr_at(slice s, size_t i) { return i < s.len ? s.p[i] : 0; }

static size_t port_strlen(slice s)
{
    size_t i = 0;
    while (i < s.len && s.p[i] != 0)
        i += 1;
    return i;
}

static unsigned char port_tolower(unsigned char c)
{
    return c >= 'A' && c <= 'Z' ? c + 32 : c;
}

static int32_t port_strncasecmp(slice a, slice b, size_t n)
{
    for (size_t i = 0; i < n; i++) {
        unsigned char c1 = port_tolower(cstr_at(a, i));
        unsigned char c2 = port_tolower(cstr_at(b, i));
        if (c1 != c2)
            return (int32_t)c1 - (int32_t)c2;
        if (c1 == 0)
            return 0;
    }
    return 0;
}

static int32_t port_strncmp(slice a, slice b, size_t n)
{
    for (size_t i = 0; i < n; i++) {
        unsigned char c1 = cstr_at(a, i);
        unsigned char c2 = cstr_at(b, i);
        if (c1 != c2)
            return (int32_t)c1 - (int32_t)c2;
        if (c1 == 0)
            return 0;
    }
    return 0;
}

static slice cstr_from(slice s, size_t at)
{
    return at < s.len ? (slice){s.p + at, s.len - at} : (slice){s.p + s.len, 0};
}

enum { PORT_NONE, PORT_SOME, PORT_PANIC };

/* `Some(*off)`, `None`, or a panic, as the port's `match_proto` gives. */
static int port_match_proto(slice url, slice proto, size_t *off, int32_t add)
{
    int32_t l = (int32_t)port_strlen(proto); /* `as i32` */
    if (l > 0) {
        static const unsigned char colon_slashes[3] = {':', '/', '/'};
        if (port_strncasecmp(url, proto, (size_t)l) == 0 &&
            port_strncmp((slice){colon_slashes, 3}, cstr_from(url, (size_t)l), 3) == 0) {
            if (l > INT32_MAX - add)
                return PORT_PANIC; /* `l + 3` overflows */
            *off = (size_t)(int64_t)(l + add);
            return PORT_SOME;
        }
    } else if (!mp_is_url(bstr0((const char *)url.p))) {
        *off = 0;
        return PORT_SOME;
    }
    return PORT_NONE;
}

/* `len` bytes of `a` and a NUL: each 1 MiB of it maps the same block of
   `a` bytes, and the pages written are copies. */
static char *make(size_t len)
{
    const size_t chunk = (size_t)1 << 20;
    size_t total = (len + 1 + chunk - 1) / chunk * chunk;
    int fd = memfd_create("a", 0);
    if (fd < 0 || ftruncate(fd, (off_t)chunk) != 0)
        return NULL;
    char *a = mmap(NULL, chunk, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (a == MAP_FAILED)
        return NULL;
    memset(a, 'a', chunk);
    munmap(a, chunk);
    char *p = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED)
        return NULL;
    for (size_t off = 0; off < total; off += chunk)
        if (mmap(p + off, chunk, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_FIXED, fd, 0) ==
            MAP_FAILED)
            return NULL;
    close(fd);
    p[len] = 0;
    return p;
}

int main(int argc, char **argv)
{
    size_t len = (size_t)1 << 31;
    if (argc > 1)
        len = strtoull(argv[1], NULL, 0);
    int32_t add = argc > 2 && strcmp(argv[2], "plant") == 0 ? 2 : 3;
    if (len < 4) {
        fprintf(stderr, "the url needs 4 bytes or more\n");
        return 2;
    }
    char *url = make(len);
    char *proto = make(len - 3);
    if (!url || !proto) {
        perror("mmap");
        return 2;
    }
    memcpy(url + len - 3, "://", 3);
    const char *c = match_proto(url, proto);
    size_t off = 0;
    int port = port_match_proto((slice){(unsigned char *)url, len},
                                (slice){(unsigned char *)proto, len - 3}, &off, add);
    printf("url: %zu bytes, proto: %zu bytes\n", len, len - 3);
    if (c)
        printf("C: url + %td\n", c - url);
    else
        printf("C: NULL\n");
    if (port == PORT_SOME)
        printf("port: Some(%zu)\n", off);
    else
        printf("port: %s\n", port == PORT_NONE ? "None" : "panics: `l + 3` overflows i32");
    int same = c ? port == PORT_SOME && (size_t)(c - url) == off : port == PORT_NONE;
    printf("%s\n", same ? "same" : "different");
    return same ? 0 : 1;
}
