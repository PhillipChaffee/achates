/* Test data for `achates equiv`: functions of each kind the pairing meets. */
#include <stdbool.h>
#include <stddef.h>

struct bstr {
    unsigned char *start;
    size_t len;
};

static const int table[4] = {1, 2, 4, 8};

int add_one(int x) { return x + 1; }

int twice_plus(int x) { return add_one(x) + add_one(x); }

bool is_small(int x) { return x < 10; }

int pick(int x) { return x > 0 ? x : -x; }

int from_table(int i) { return table[i & 3]; }

int sum_to(int n) {
    int s = 0;
    for (int i = 0; i < n; i++)
        s += i;
    return s;
}

int no_counterpart(int x) { return x; }

int declared_only(int x) { return x * 2; }

int wrong_name(int x) { return x - 1; }

int apply(int (*f)(int), int x) { return f(x); }

unsigned char low_byte(unsigned v) { return (unsigned char)v; }

size_t blen(struct bstr s) { return s.len; }

/* A struct the port takes by value where C takes a pointer to it. */
struct counter {
    long total;
    unsigned int step;
    bool on : 1;
    bool loud : 1;
    char *name;
    int (*hook)(int);
    void *extra;
};

long counter_total(struct counter *c) { return c->total + c->step; }

/* The hook a counter starts with: the C side takes `add_one`'s address, so
   the relation can say which C function the port's `AddOne` stands for. */
int (*counter_default_hook)(int) = add_one;
