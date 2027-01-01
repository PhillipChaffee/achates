/* Fixtures for `achates check`: see src/check/tests.rs. */
#include <assert.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

struct pair {
    int lo;
    int hi;
};

union u {
    int i;
    float f;
};

int clamp_add(int a, int b)
{
    long long s = (long long)a + b;
    if (s > 1000)
        return 1000;
    if (s < -1000)
        return -1000;
    return (int)s;
}

int twice(int x)
{
    return x / 2 * 4;
}

size_t count_a(const char *s)
{
    size_t n = 0;
    for (; *s; s++) {
        if (*s == 'a')
            n++;
    }
    return n;
}

void order(struct pair *p)
{
    if (p->lo > p->hi) {
        int t = p->lo;
        p->lo = p->hi;
        p->hi = t;
    }
}

int same(int x)
{
    int y = x;
    y = x;
    return y;
}

int via_union(union u v)
{
    return v.i;
}

int half(int x)
{
    assert(x >= 0);
    return x / 2;
}

static int bump(int x)
{
    int y = x;
    int *p = &y;
    *p += 1;
    return *p;
}

/* Each call of `bump` makes a block for `y`: the model must not copy all
   earlier blocks to make a new one. */
int many_calls(void)
{
    int k = 0;
    for (int i = 0; i < 90000; i++)
        k = bump(bump(bump(k)));
    return k;
}

/* printf arguments, through a va_list and through `...`. */
unsigned vformat_sum(const char *fmt, va_list ap)
{
    char buf[48];
    int n = vsnprintf(buf, sizeof buf, fmt, ap);
    unsigned s = 0;
    for (int i = 0; i < n && i < 47; i++)
        s = s * 31 + (unsigned char)buf[i];
    return s ^ (unsigned)n;
}

unsigned format_sum(const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    unsigned r = vformat_sum(fmt, ap);
    va_end(ap);
    return r;
}

/* A null-terminated array of strings, only read. */
size_t list_chars(char **v)
{
    size_t n = 0;
    for (int i = 0; v && v[i]; i++)
        n += count_a(v[i]) + 1;
    return n;
}

/* scanf arguments through `...`. */
int scan_into(const char *text, const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    int r = vsscanf(text, fmt, ap);
    va_end(ap);
    return r;
}

/* Twice the length of `a`, plus whether `b` starts where `a`, terminator
 * included, ends: C11 6.5.9p6 leaves that answer to the layout. */
int follows(const char *a, const char *b)
{
    size_t n = strlen(a);
    return 2 * (int)n + (a + n + 1 == b);
}
