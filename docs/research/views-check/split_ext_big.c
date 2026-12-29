/* split_ext on a path of 2^31 + 5 bytes: "x.y" and then NUL bytes.
 * The functions are copied from mpv's misc/bstr.c and misc/path_utils.c
 * (HAVE_MEMRCHR, no HAVE_DOS_PATHS). The program prints the length C
 * gives `*root`, and the length the Rust port's `&path[..path.len() -
 * ext.len() - 1]` gives it for the same `ext`. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct bstr { unsigned char *start; size_t len; } bstr;
#define MPMIN(a, b) ((a) > (b) ? (b) : (a))
#define MPMAX(a, b) ((a) > (b) ? (a) : (b))

static int bstrrchr(struct bstr str, int c)
{
    if (!str.len)
        return -1;
    unsigned char *pos = memrchr(str.start, c, str.len);
    return pos ? pos - str.start : -1;
}

static int bstrspn(struct bstr str, const char *accept)
{
    int i;
    for (i = 0; i < str.len; i++)
        if (!strchr(accept, str.start[i]))
            break;
    return i;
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

static bstr split_ext(bstr path, bstr *root)
{
    bstr basename = mp_basename_bstr(path);
    basename = bstr_splice(basename, bstrspn(basename, "."), basename.len);
    int dot_pos = bstrrchr(basename, '.');
    if (dot_pos < 0 || dot_pos == basename.len - 1)
        return (bstr){0};
    bstr ext = bstr_splice(basename, dot_pos + 1, basename.len);
    if (root)
        *root = (bstr){path.start, ext.start - 1 - path.start};
    return ext;
}

int main(int argc, char **argv)
{
    size_t len = ((size_t)1 << 31) + 5;
    if (argc > 1)
        len = strtoull(argv[1], NULL, 0);
    unsigned char *p = calloc(len, 1);
    if (!p) {
        perror("calloc");
        return 2;
    }
    memcpy(p, "x.y", 3);
    bstr path = {p, len};
    bstr root = {0};
    bstr ext = split_ext(path, &root);
    printf("path.len %zu\n", len);
    printf("C: ext at %td, ext.len %zu, root.len %zu\n", ext.start - p, ext.len, root.len);
    printf("Rust: root.len %zu\n", len - ext.len - 1);
    return root.len == len - ext.len - 1 ? 0 : 1;
}
