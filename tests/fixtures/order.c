/* Operands C does not sequence, a function per rule. Each is emitted, with
   what that rests on, or refused because the compiler's order may show. */
#include <stdarg.h>
#include <stdlib.h>
#include <strings.h>

struct in {
    int x, y;
};
struct s {
    int a, b;
    struct in in;
};
struct number {
    double d;
    volatile int v;
    enum { OFF, ON } e;
    _Bool on;
    int *q;
};

int ext(int n);
int *ext_pointer(void);
int global;

/* Functions that write what their caller can see, each in its own way, */
static int w_assign(int *p) { return *p = 1; }
static int w_compound(int *p) { return *p += 1; }
static int w_increment(int *p) { return ++*p; }
static int w_global(int *p) { return global = 1; }
static int w_static(int *p) {
    static int calls;
    return 1;
}
static int w_called(int *p) { return 1 + w_assign(p); }
static int w_atomic(int *p) { return __atomic_fetch_add(p, 1, __ATOMIC_SEQ_CST); }
static int w_list(va_list *l) { return va_arg(*l, int); }
static int w_statement(int *p) {
    if (p)
        __asm__("nop");
    return 1;
}
/* and functions that do not: these write only their own variables. */
static int r_scalar(int *p) {
    int n = *p;
    n = n + 1;
    n += 2;
    n++;
    return n;
}
static int r_parts(int *p) {
    struct s s[2];
    s[1].in.x = *p;
    1 [s].in.y = 4;
    __extension__ s[0].a = 5;
    return s[1].in.x + s[1].in.y;
}
static int r_list(int n, ...) {
    va_list l, k;
    va_start(l, n);
    va_copy(k, l);
    n = va_arg(l, int);
    va_end(k);
    va_end(l);
    return n;
}

int beside_assign(int *p) { return *p + w_assign(p); }
int beside_compound(int *p) { return *p + w_compound(p); }
int beside_increment(int *p) { return *p + w_increment(p); }
int beside_global(int *p) { return *p + w_global(p); }
int beside_static(int *p) { return *p + w_static(p); }
int beside_called(int *p) { return *p + w_called(p); }
int beside_atomic(int *p) { return *p + w_atomic(p); }
int beside_list(int *p, va_list *l) { return *p + w_list(l); }
int beside_statement(int *p) { return *p + w_statement(p); }
int beside_scalar(int *p) { return *p + r_scalar(p); }
int beside_parts(int *p) { return *p + r_parts(p); }
int beside_variadic(int *p) { return *p + r_list(1, 2); }

/* An operand that only reads is read again after the call that writes, when
   its value can be compared. */
static int sum(int a, int b, int c) { return a + b + c; }
int again_right(int *p) { return w_assign(p) - *p; }
int again_twice(int *p, int *q) { return sum(*p, w_assign(p), *q); }
int again_enum(struct number *n, int *p) { return n->e + w_assign(p); }
int again_bool(struct number *n, int *p) { return n->on + w_assign(p); }
int again_pointer(struct number *n, int *p) { return n->q - &global + w_assign(p); }
int again_not_float(struct number *n, int *p) { return n->d + w_assign(p); }
int again_volatile(struct number *n, int *p) { return n->v + w_assign(p); }
int again_not_two_writers(int *p) { return sum(*p, w_assign(p), w_assign(p)); }
int again_not_own_write(int *p, int *q) { return *p + (w_assign(p) + (*q = 2)); }
int again_not_own_variable(int *p, int n) { return *p + (w_assign(p) + n++); }

/* Members of one object, through one pointer and through two. */
int apart(struct s *p) { return p->a + (p->b = 1); }
int apart_turned(struct s *p) { return (p->b = 1) + p->a; }
int apart_above(struct s *p) { return p->b + (p->a = 1); }
int apart_nested(struct s *p) { return p->in.x + (p->in.y = 1); }
int apart_cast(void *p) { return ((struct s *)p)->a + (((struct s *)p)->b = 1); }
int met(struct s *p) { return p->b + (p->b = 1); }
int met_nested(struct s *p) { return p->in.y + (p->in.y = 1); }
int met_other(struct s *p, struct s *q) { return p->a + (q->b = 1); }
int met_unnamed(struct s *p) { return *(int *)p + (p->b = 1); }
int met_writes(struct s *p) { return (p->b = 2) + (p->b = 1); }

/* Variables. */
int variable_read(int n) { return n + n++; }
int variable_written(int n) { return n++ + n++; }
int variables_apart(int n, int m) { return n++ + m++; }
int assigned_in_operand(int n) { return n = n++; }
int assigned_by_operand(int n) { return n += n++; }
int assigned_apart(int n, int m) { return n = m++; }
int stored_at(int *p, int n) { return p[n] = n++; }
int stored_from(int *p, int n) { return *p = n++; }
int indexed(int **p, int n) { return p[n][n++]; }
int indexed_apart(int **p, int n, int m) { return p[n][m++]; }
int listed(int n) {
    int a[2] = {n++, n};
    return a[1];
}
int sequenced(int n) { return n++, n; }
int sequenced_by_and(int n) { return n++ && n; }
int chosen(int n) { return n++ ? n : n + 1; }
int measured(int n) { return n++ + sizeof(n); }

/* Functions nothing is known about, and allocations. */
int outside_read(int *p) { return *p + ext(1); }
int outside_read_turned(int *p) { return ext(1) + *p; }
int outside_alone(int n) { return ext(1) + n; }
int outside_twice(void) { return ext(1) + ext(2); }
int outside_write(int *p) { return ext(1) + (*p = 1); }
static int same(void *a, void *b) { return a == b; }
int blocks(void) { return same(malloc(1), malloc(2)); }
int block_outside(void) { return same(malloc(1), ext_pointer()); }
int block_outside_turned(void) { return same(ext_pointer(), malloc(1)); }
int block_alone(int *p) { return same(malloc(1), p); }

/* A function specified to write nothing, which an operand relies on when it
   touches memory. */
int specified(const char *a, int *p) { return strcasecmp(a, a) + *p; }
int specified_turned(const char *a, int *p) { return *p + strcasecmp(a, a); }
int specified_alone(const char *a, int n) { return strcasecmp(a, a) + n; }
int specified_write(const char *a, int *p) { return strcasecmp(a, a) + (*p = 1); }
int specified_block(const char *a) { return sum(strcasecmp(a, a), same(malloc(1), 0), 0); }

/* Atomic operations and the argument list, which change memory. */
int atomic_read(int *p) { return __atomic_load_n(p, __ATOMIC_SEQ_CST) + *p; }
int arguments(int n, ...) {
    va_list l;
    va_start(l, n);
    n = va_arg(l, int) - va_arg(l, int);
    va_end(l);
    return n;
}
int argument_beside_read(int *p, ...) {
    va_list l;
    va_start(l, p);
    int n = *p + va_arg(l, int);
    va_end(l);
    return n;
}
