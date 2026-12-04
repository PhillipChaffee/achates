/* The `struct bstr` of mpv, which the check gives inputs of its own. */
#ifndef FIX_BSTR_H
#define FIX_BSTR_H
#include <stddef.h>

struct bstr {
    unsigned char *start;
    size_t len;
};
#endif
