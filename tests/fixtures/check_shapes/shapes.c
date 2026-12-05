/* Test data for `achates check`: one function per kind of parameter and
   result the check makes inputs for, and one per kind it refuses. */
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "misc/bstr.h"
#include "ta/ta.h"

struct pair {
    int a;
    short b;
    unsigned char tag[3];
    double w;
};

enum color { RED, GREEN, BLUE };

union num {
    int i;
    float f;
};

struct flags {
    unsigned on : 1;
};

struct moded {
    enum { MODE_OFF, MODE_ON, MODE_AUTO } mode;
    int level;
};

struct holder {
    int *p;
};

struct opaque;

struct nest {
    struct pair ps[2];
};

struct anon {
    int a;
    struct {
        int b;
    };
};

struct atom {
    _Atomic int a;
};

size_t bstr_size(struct bstr s) { return s.len; }

struct bstr bstr_rest(struct bstr s) {
    if (s.len == 0)
        return s;
    return (struct bstr){s.start + 1, s.len - 1};
}

int c_length(const char *s) { return (int)strlen(s); }

const char *after_first(const char *s) { return s[0] ? s + 1 : s; }

int pair_sum(struct pair p) { return p.a + p.b + p.tag[0] + p.tag[2] + (p.w > 0); }

void pair_set(struct pair *out, int x) {
    out->a = x;
    out->b = 2;
    out->tag[0] = 1;
    out->tag[1] = 2;
    out->tag[2] = 3;
    out->w = 0.5;
}

int read_through(const int *p) { return *p + 1; }

enum color next_color(enum color c) { return c == BLUE ? RED : (enum color)(c + 1); }

int mode_level(struct moded m) { return m.mode == MODE_AUTO ? -1 : m.mode * m.level; }

double half(double x) { return x / 2; }

float scaled(float x) { return x * 3.0f; }

bool both(bool a, bool b) { return a && b; }

int64_t widen(int8_t a, uint16_t b, uint64_t c) { return a + b + (int64_t)(c & 7); }

int count_strings(char **list) {
    int n = 0;
    while (list[n])
        n++;
    return n;
}

int skip_spaces(char **s) {
    int n = 0;
    while (**s == ' ') {
        (*s)++;
        n++;
    }
    return n;
}

void clear_slot(int **out) { *out = NULL; }

int *no_object(int x) { return x ? NULL : NULL; }

int union_value(union num n) { return n.i; }

int call_it(int (*f)(int)) { return f(1); }

int bytes_first(unsigned char *b) { return b[0]; }

int raw_pointer(void *p) { return p != NULL; }

/* A callback's context: the buffer is what malloc gives, aligned for any
   record. */
struct ctx_rec { int a; long long b; };
long long void_record(void *p) { struct ctx_rec *r = p; return r->b + r->a; }

int indexed(int *a) { return a[1]; }

int flag_on(struct flags f) { return f.on; }

size_t offset_of_b(void) { return offsetof(struct pair, b); }

int held(struct holder h) { return h.p != NULL; }

int opaque_null(struct opaque *o) { return o == NULL; }

int pass_on(int **pp) { return read_through(*pp); }

int sum_args(int n, ...) { return n; }

char *copy_name(void *ctx, const char *name) { return ta_strdup(ctx, name); }

void *new_block(void *ctx) { return ta_alloc_size(ctx, 16); }

void *block_via(void *ctx) { return new_block(ctx); }

int never_defined(int x)
{
    int zero = 0;
    return x / zero;
}

int with_dead_branch(int x)
{
#if 0
    return x * 3 + 4;
#endif
    return x + 1;
}

int (*pick_fn(int x))(int) { return x ? NULL : NULL; }

union num make_num(int x) {
    union num n;
    n.i = x;
    return n;
}

int nest_first(struct nest n) { return n.ps[0].a; }

int anon_a(struct anon a) { return a.a; }

int atom_read(struct atom *a) { return a->a; }

int list_first(va_list ap, int n) {
    (void)ap;
    return n;
}
