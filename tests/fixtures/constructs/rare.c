/* Forms that are rare in C code and that `achates emit` represents or
   refuses on purpose, each in a branch of its own. */
#define UNIT 1
#include "rare.h"

struct pair {
    int a, b;
};

enum size { SMALL = 3, LARGE = 300 };

union word {
    int i;
    unsigned char bytes[4];
};

struct flags {
    unsigned on : 1;
    int level : 4;
    _Bool ready : 1;
    enum size size : 9;
};

int unit_of(int x) { return depends_on_unit(x) + same_everywhere(x); }

/* Initialisers. */

int empty_union(void) {
    union word w = {};
    return w.i;
}

int braced_bits(void) {
    struct flags f = {{1}, {-3}};
    return f.level;
}

int bits_of_each_kind(int n) {
    struct flags f = {1, n, 1, LARGE};
    f.ready = n;
    f.size = SMALL;
    return f.on + f.level + f.ready + f.size;
}

int one_dimension_filled(void) {
    int a[2][3] = {{1}, {2, 3}};
    struct pair p[4] = {[1] = {5, 6}};
    return a[1][1] + p[1].b + p[3].a;
}

int calls_among_elements(int n) {
    int a[4] = {n, same_everywhere(n), 3, same_everywhere(4)};
    return a[1] + a[3];
}

/* More elements than one stored list holds. */
int long_list(void) {
    unsigned char a[70] = {1,  2,  3,  4,  5,  6,  7,  8,  9,  10, 11, 12, 13, 14, 15, 16, 17, 18,
                           19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36,
                           37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
                           55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70};
    return a[64] + a[69];
}

/* Branches of static initialisers, which are taken when emitting. */
int by_char = 'a' ? 5 : 6;
int by_zero_char = '\0' ? 5 : 6;
int by_enum = SMALL ? 7 : 8;
int by_cast = (_Bool)0 || (char)SMALL;
int by_and = 0 && SMALL;

int statics(void) { return by_char + by_zero_char + by_enum + by_cast + by_and; }

/* An object whose value needs one of a type this file only declares. */
struct opaque;
extern struct opaque elsewhere;
struct opaque *to_elsewhere = &elsewhere;
struct opaque **to_that = &to_elsewhere;

struct opaque *through_elsewhere(void) { return *to_that; }

/* Values. */

_Bool not_of_bool(_Bool b) {
    _Bool c = !b;
    return c;
}

int negated_pointer(int *p) { return !p; }

int truth_of_float(double d) { return d && !d; }

long pointer_as_long(int *p) { return (long)p; }

unsigned long pointer_as_unsigned(int *p) { return (unsigned long)p; }

int *long_as_pointer(long n) { return (int *)n; }

unsigned folded(void) {
    unsigned a[sizeof(int) * 2 + SMALL - 'a' % 5];
    a[0] = ~0u >> 4 | 1u << 3;
    a[1] = sizeof a / sizeof a[0];
    return a[0] + a[1];
}

/* A member of a packed record sits at any address. */
struct packed {
    char c;
    int i;
    struct pair p;
    double d;
    int *q;
} __attribute__((packed));

int packed_record_member(struct packed *s, struct pair v) {
    s->p = v;
    struct pair back = s->p;
    s->i += back.a;
    s->q = &back.b;
    return s->i + *s->q;
}

double packed_float_read(struct packed *s) { return s->d; }

void packed_float_write(struct packed *s, double d) { s->d = d; }

_Atomic(int) shared;
struct with_atomic {
    _Atomic(int) n;
    int m;
};

int atomic_members(struct with_atomic *s) {
    s->n = 3;
    shared = s->n;
    return s->m + shared;
}

/* No function of the fixtures with four parameters has its address taken, so
   the pointer can only reach one defined elsewhere, which may write `*p`. */
int volatile_beside_call(volatile int *p, int (*f)(int, int, int, int)) {
    return *p + f(1, 2, 3, 4);
}

/* The same function of another file, declared here with one type and in
   rare_too.c with another. */
int undecided(int);
int use_undecided(int x) { return undecided(x); }
