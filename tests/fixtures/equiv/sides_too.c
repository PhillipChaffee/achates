/* A second file with a `struct priv` of its own. */
#include "sides.h"

struct priv {
    char *path;
    bool open;
};

bool handle_open(struct handle *h) { return ((struct priv *)h->priv)->open; }

int text_length(struct text t, struct text *u) { return (int)(t.len + u->len); }
