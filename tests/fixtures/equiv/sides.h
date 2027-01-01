/* The structs `sides.c` and `sides_too.c` share. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct text {
    unsigned char *start;
    size_t len;
};

struct list;

struct blob {
    void *data;
    size_t size;
};

enum kind { KIND_NONE = 0, KIND_TEXT = 1, KIND_WHOLE = 4, KIND_LIST = 7 };

/* A tagged tree: one enum member, one union member. */
struct node {
    enum kind kind;
    union value {
        char *text;
        int64_t whole;
        struct list *list;
        struct blob *blob;
        const struct blob *kept;
    } value;
};

struct list {
    int count;
    struct node *nodes;
};

/* Not trees: two enum members, two unions, and a union without a tag. */
struct two_kinds {
    enum kind first, second;
    union value value;
};

struct two_values {
    enum kind kind;
    union value first, second;
};

struct untagged {
    int kind;
    union value value;
};

struct unknown;

struct handle {
    int64_t at;
    unsigned int flags : 3;
    unsigned int mode : 7;
    bool on : 1;
    struct unknown *next;
    void *priv;
};
