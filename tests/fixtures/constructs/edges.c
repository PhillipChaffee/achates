/* Statement and expression shapes at the edges of what `achates emit`
   represents: forms it emits that the other units do not reach, and forms
   it refuses, each for its own reason. */
#include <stdlib.h>

struct pt {
    int x, y;
};

enum colour { RED = 1, GREEN };

static struct pt make_pt(int x, int y) {
    struct pt p = {x, y};
    return p;
}

int if_else(int x) {
    if (x > 0)
        x = 1;
    else
        x = 2;
    return x;
}

int int_plus_pointer(int *p) { return *(1 + p); }

int bool_condition(_Bool b) {
    if (b)
        return 1;
    return 0;
}

static int inc1(int x) { return x + 1; }

int call_address(int x) {
    int (*f)(int) = &inc1;
    return f(x);
}

int rvalue_member(int x) { return make_pt(x, 2).y; }

int enum_param(enum colour c) { return c + GREEN; }

int ternary_pointer(int *a, int *b, int x) { return *(x ? a : b); }

int switch_no_block(int x) {
    switch (x)
        return 1;
    return 0;
}

int switch_stmt_first(int x) {
    switch (x) {
        x++;
    case 1:
        return 1;
    }
    return x;
}

int nested_case(int x) {
    switch (x) {
    case 1: {
    case 2:
        return 2;
    }
    }
    return 0;
}

int label_in_if(int x) {
    if (x)
    again:
        x--;
    if (x > 3)
        goto again;
    return x;
}

int aligned_local(void) {
    int __attribute__((aligned(16))) a = 1;
    return a;
}

int two_externals(void) { return rand() + rand(); }

/* A write of its own beside a read of the same object: C leaves the two
   unsequenced, which is undefined, so reading it again would not do. */
int write_beside_read(int *p) { return *p + (*p = 3); }

/* A record inside a packed record may sit at any address, and its own
   members would be initialised as if it did not. */
struct packed_in { int v; };
struct packed_out { char c; struct packed_in in; } __attribute__((packed));
int packed_nested_initialiser(void) {
    struct packed_out o = {1, {2}};
    return o.in.v;
}

int pointer_to_bool(int *p) { return p && *p; }

int negate_chain(int x) { return -(-x) + ~(~x); }

int shift_assign(int x) {
    x <<= 2;
    x >>= 1;
    x |= 1;
    x &= 7;
    x ^= 2;
    x %= 5;
    return x;
}

unsigned char char_inc(unsigned char c) {
    c++;
    ++c;
    c--;
    return c;
}

double float_inc(double d) {
    d++;
    --d;
    return d;
}

int *pointer_inc(int *p) {
    p++;
    p -= 1;
    return ++p;
}

int while_break(int n) {
    int i = 0;
    while (1) {
        if (i >= n)
            break;
        i++;
        if (i == 2)
            continue;
    }
    return i;
}

int atomic_swap(_Atomic int *p) { return __c11_atomic_exchange(p, 1, 5); }

int atomic_add(int *p) { return __atomic_fetch_add(p, 1, 5); }

int complex_add(double x) {
    _Complex double z = x;
    z = z + z;
    return (int)__real__ z;
}

int long_double_inc(long double x) {
    x++;
    return (int)x;
}

int no_prototype(void) {
    int (*f)() = (int (*)())rand;
    return f();
}

int local_assert(int x) {
    _Static_assert(sizeof(int) == 4, "int");
    return x;
}

int local_extern(void) {
    extern int edge_global;
    return edge_global;
}

extern int only_extern;

int read_extern(void) { return only_extern; }

int tail_call(int x) {
    if (x <= 0)
        return 0;
    __attribute__((musttail)) return tail_call(x - 1);
}

int scalar_member_braces(void) {
    struct pt p = {{1}, 2};
    return p.x + p.y;
}

/* Defined here and named only in constructs.c. */
const int shared_limits[3] = {3, 5, 8};

/* An object whose initialiser names, before its definition, an object that
 * cannot be emitted cannot be emitted either, whichever of the two is
 * reached first, and neither can an object that names it in turn. */
extern int *const late_bad;
int *const *const early_names_bad = &late_bad;
int *const *const *const early_names_early = &early_names_bad;
int *const *const names_bad = &late_bad;
int *const late_bad = &only_extern;

int use_early_names(void) { return ***early_names_early; }

int use_names_bad(void) { return **names_bad; }

struct never_defined;
extern struct never_defined only_incomplete;
void *incomplete_extern(void) { return &only_incomplete; }

unsigned long local_offset(void) {
    struct loc { int a; char b; };
    return __builtin_offsetof(struct loc, b);
}
