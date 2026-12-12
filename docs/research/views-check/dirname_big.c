/* mp_basename and mp_dirname on a C string of 2^31 bytes or more.
 * The functions are copied from mpv's misc/bstr.c, misc/bstr.h and
 * misc/path_utils.c (HAVE_MEMRCHR, no HAVE_DOS_PATHS). The string is `a/`
 * and then `a` bytes up to the length asked, then a NUL: C's `int`
 * positions (`bstrrchr`'s result, `bstr_splice`'s `(int)str.len`) wrap
 * when the string is 2^31 bytes or more.
 *
 * C's `mp_basename` returns a pointer into the string, which its callers
 * read as a C string: the rest of the string. The Rust port's
 * `mp_basename` returns the slice `mp_basename_bstr(bstr0(path))`, and its
 * `mp_dirname` the first `path.len() - mp_basename(path).len()` bytes,
 * where C's `mp_dirname` takes `mp_basename(path) - path`. The program
 * prints both and exits 1 when they differ.
 *
 * The string's bytes are one 1 MiB block of `a` bytes mapped again and
 * again, so a string of 2 GiB takes about 1 MiB of memory.
 *
 * Build and run:
 *   cc -std=c11 -O2 -o dirname_big dirname_big.c
 *   ./dirname_big            (2^31 + 5 bytes: they differ, exit 1)
 *   ./dirname_big 100        (they agree, exit 0)
 *   ./dirname_big 2147483647 (2^31 - 1 bytes: they agree, exit 0) */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef struct bstr { unsigned char *start; size_t len; } bstr;
#define MPMIN(a, b) ((a) > (b) ? (b) : (a))
#define MPMAX(a, b) ((a) > (b) ? (a) : (b))

static struct bstr bstr0(const char *s)
{
    return (struct bstr){(unsigned char *)s, s ? strlen(s) : 0};
}

static int bstrrchr(struct bstr str, int c)
{
    if (!str.len)
        return -1;
    unsigned char *pos = memrchr(str.start, c, str.len);
    return pos ? pos - str.start : -1;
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

static bstr mp_basename_bstr(bstr path)
{
    int separator_pos;
    separator_pos = bstrrchr(path, '/');
    if (separator_pos < 0)
        return path;
    return bstr_splice(path, separator_pos + 1, path.len);
}

static const char *mp_basename(const char *path)
{
    return (const char *)mp_basename_bstr(bstr0(path)).start;
}

static struct bstr mp_dirname(const char *path)
{
    struct bstr ret = {
        (uint8_t *)path, mp_basename(path) - path
    };
    if (ret.len == 0)
        return bstr0(".");
    return ret;
}

/* `len` bytes of `a`, `/` at byte 1, then a NUL: each 1 MiB of it maps
   the same block of `a` bytes, and the two pages written are copies. */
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
    p[1] = '/';
    p[len] = 0;
    return p;
}

int main(int argc, char **argv)
{
    size_t len = ((size_t)1 << 31) + 5;
    if (argc > 1)
        len = strtoull(argv[1], NULL, 0);
    char *path = make(len);
    if (!path) {
        perror("mmap");
        return 2;
    }
    const char *base = mp_basename(path);
    bstr dir = mp_dirname(path);
    /* The port: mp_basename's slice, and mp_dirname's length. */
    bstr port_base = mp_basename_bstr(bstr0(path));
    size_t port_dir = len - port_base.len;
    size_t c_rest = len - (size_t)(base - path);
    printf("path: %zu bytes, '/' at byte 1\n", len);
    printf("mp_basename: C points %td bytes in, the rest of the string is %zu bytes; "
           "the port's slice starts %td bytes in and is %zu bytes\n",
           base - path, c_rest, (const char *)port_base.start - path, port_base.len);
    printf("mp_dirname: C %zu bytes, the port %zu bytes\n", dir.len, port_dir);
    int same = (const char *)port_base.start == base && port_base.len == c_rest &&
               dir.len == port_dir;
    printf("%s\n", same ? "same" : "different");
    return same ? 0 : 1;
}
