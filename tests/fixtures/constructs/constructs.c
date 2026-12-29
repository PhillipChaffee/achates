/* Test data for `achates emit`: constructs it represents and constructs it
   refuses, one function each, read through the real clang path. */
#include <math.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct point {
    int x, y;
};

struct bits {
    unsigned a : 3;
    unsigned b : 5;
};

union word {
    uint32_t u;
    float f;
    unsigned char bytes[4];
};

struct with_array {
    int n;
    int v[8];
};

_Atomic int counter;
static int table[100] = {1, 2, 3};
static int filled[10] = {[0 ... 9] = 7};
static struct point origin = {.y = 2};
static union word one = {.f = 1.0f};
static const char *names[] = {"a", "bc", NULL};

int atomic_bump(void) {
    int v = atomic_load(&counter);
    atomic_store(&counter, v + 1);
    return v;
}

float float_step(float x) {
    x++;
    x -= 0.5f;
    return x--;
}

double float_ops(double a, double b) { return -a * +b / (a - b); }

int nan_tests(double x) { return __builtin_isnan(x) + __builtin_isinf(x) + __builtin_isfinite(x); }

int expected(int x) {
    if (__builtin_expect(x > 3, 0))
        return 1;
    return 0;
}

int unreachable(int x) {
    if (x)
        return 1;
    __builtin_unreachable();
}

int popcount(unsigned x) { return __builtin_popcount(x); }

int not_of(int x) { return !x + !!(x & 2); }

int complement(unsigned char c) { return ~c; }

intptr_t to_integer(int *p) { return (intptr_t)p; }

int *from_integer(intptr_t i) { return (int *)i; }

double from_bool(bool b) { return b; }

float narrow(double d) { return (float)d; }

int compound_shift(int x) {
    x <<= 2;
    x >>= 1;
    x |= 3;
    x &= 0x7f;
    x ^= 5;
    x %= 7;
    return x;
}

int *advance(int *p, int n) {
    p += n;
    p -= 1;
    return p;
}

long ptr_diff(int *a, int *b) { return a - b; }

int scalar_braces(void) {
    int x = {3};
    return x;
}

int array_fill(void) {
    int a[20] = {1, 2, [10] = 5};
    int b[3] = {0};
    return a[10] + b[2] + table[2] + filled[9];
}

int union_init(void) {
    union word w = {.u = 3};
    return (int)w.u + (int)one.u;
}

int bits_init(void) {
    struct bits b = {1, 2};
    return b.a;
}

struct outer_bits {
    int n;
    struct {
        unsigned inner : 3;
    } in;
};

int anonymous_bits(struct outer_bits *o) {
    return o->in.inner;
}

static struct bits make_bits(void) {
    struct bits b = {0};
    return b;
}

int bits_of_value(void) {
    return make_bits().b;
}

int struct_ops(void) {
    struct point p = origin;
    struct point *q = &p;
    q->x = 4;
    struct with_array w = {.n = 2, .v = {1, 2}};
    return p.x + q->y + w.v[1] + w.n;
}

int comma_effects(int x) {
    int y = 0;
    for (int i = 0, j = 1; i < x; i++, j++)
        y += j;
    return (x++, y);
}

int conditional_kinds(int x, double d) { return x ? (int)d : (d > 1.0 ? 1 : 2); }

unsigned long long big_constant(void) { return 18446744073709551615ULL; }

int char_constant(void) { return 'a' + L'b' + u'c'; }

int string_index(int i) { return "hello"[i & 3]; }

int name_count(void) {
    int n = 0;
    while (names[n])
        n++;
    return n;
}

int with_static(void) {
    static int calls;
    return ++calls;
}

int sum_va(int n, ...) {
    va_list ap;
    va_start(ap, n);
    int s = 0;
    for (int i = 0; i < n; i++)
        s += va_arg(ap, int);
    va_end(ap);
    return s;
}

double va_double(int n, ...) {
    va_list ap;
    va_start(ap, n);
    double d = va_arg(ap, double);
    va_end(ap);
    return d + n;
}

int call_va(void) { return sum_va(3, 1, 2, 3) + (int)va_double(1, 2.5); }

int pass_struct_va(void) {
    struct point p = {1, 2};
    return sum_va(1, p);
}

typedef int (*op)(int);

int apply_op(op f, int x) { return f ? f(x) : x; }

int twice_of(int x) { return 2 * x; }

int apply_known(int x) { return apply_op(twice_of, x); }

int fn_compare(void) { return apply_op == apply_op; }

int sizeofs(int n) {
    int vla[n > 0 && n < 5 ? n : 1];
    vla[0] = 1;
    return (int)sizeof(struct with_array) + (int)sizeof vla + vla[0];
}

int goto_loop(int n) {
    int s = 0;
again:
    s += n;
    if (--n > 0)
        goto again;
    return s;
}

int nested_switch(int a, int b) {
    switch (a) {
    case 0:
        switch (b) {
        case 1:
            return 10;
        default:
            break;
        }
        /* fall through */
    case 1 ... 3:
        return 20;
    default:
        return 30;
    }
}

int do_loop(int n) {
    int i = 0;
    do {
        if (i == 3)
            continue;
        i += 2;
    } while (i < n);
    return i;
}

double math_call(double x) { return sqrt(x) + fabs(x); }

int float_compare(float a, double b) { return a < b && a != b; }

int bool_ops(bool a, bool b) {
    bool c = a ^ b;
    c |= a;
    return c + (a == b);
}

int assign_in_condition(int *p) {
    int x;
    if ((x = *p) > 0)
        return x;
    return -x;
}

uint8_t wrap_char(uint8_t c) {
    c += 200;
    c *= 3;
    return c;
}

int stmt_expr(int x) {
    return ({
        int y = x + 1;
        y * 2;
    });
}

int address_of_param(int x) {
    int *p = &x;
    *p += 1;
    return x;
}

int matrix(void) {
    int m[2][3] = {{1, 2, 3}, {4, 5, 6}};
    int (*row)[3] = m + 1;
    return (*row)[2] + m[0][1];
}

const char *pick_name(int i) { return i ? "yes" : "no"; }

int local_union(float f) {
    union word w;
    w.f = f;
    return w.bytes[0];
}

int escapes(int i) { return "\t\r\a\b\f\v\e\\\'\"\?\x41\101"[i & 15]; }

int wide_string(int i) { return L"ab"[i & 1]; }

int alignments(void) { return __alignof__(double) + _Alignof(int); }

int choose(void) { return __builtin_choose_expr(1, 2, 3.0); }

int falls(int x) {
    switch (x) {
    case 1:
        x++;
        __attribute__((fallthrough));
    case 2:
        return x;
    default:
        return 0;
    }
}

int registers(int x) {
    register int r = x;
    return r + 1;
}

int thread_counter(void) {
    static _Thread_local int n;
    return ++n;
}

int block_extern(void) {
    extern int counter_elsewhere;
    return counter_elsewhere;
}

double real_part(_Complex double z) { return __real__ z; }

int label_address(void) {
    void *p = &&done;
    goto *p;
done:
    return 1;
}

size_t member_offset(void) { return __builtin_offsetof(struct with_array, v); }

int generic(int x) { return _Generic(x, int: 1, default: 2); }

int inline_asm(int x) {
    __asm__("" : "+r"(x));
    return x;
}

int unsigned_wrap(unsigned a, unsigned b) { return (int)(a - b) + (int)(a * b) + (int)(a / (b | 1)) + (int)(a % (b | 1)); }

long long mixed_widths(char c, short s, long l) { return c * s + l - (c >> 1) + (s << 2); }

int pointer_compare(int *a, int *b) { return (a < b) + (a >= b) + (a == 0) + (b != 0); }

int nested_ternary(int a) { return a > 2 ? a > 5 ? 3 : 2 : a < 0 ? -1 : 0; }

void out_params(int *a, double *d, char *c) {
    *a = 1;
    *d = 2.5;
    *c = 'x';
}

int use_out(void) {
    int a;
    double d;
    char c;
    out_params(&a, &d, &c);
    return a + (int)d + c;
}

struct point make_point(int x) {
    struct point p = {x, -x};
    return p;
}

int point_sum(void) {
    struct point p = make_point(3);
    struct point q;
    q = p;
    return q.x + make_point(1).y;
}

int loop_kinds(int n) {
    int s = 0;
    while (1) {
        if (s > n)
            break;
        s++;
    }
    for (;;) {
        s--;
        if (s < 0)
            break;
    }
    return s;
}

extern const int shared_limits[3];
static const int *const limits_view = shared_limits;

int other_file_object(int i) {
    return limits_view[i & 1] + shared_limits[2];
}
