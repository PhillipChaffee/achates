/* mpv's misc/node.c as it is, for a shared object whose calls to
   `node_init` the checker's own `node_init` takes first (see
   node_init_check.c). With -DPLANT_GROW the array is not grown before a
   node is added: the planted bug the check of the room must catch. */
#include "mpv_talloc.h"
#ifdef PLANT_GROW
#undef MP_TARRAY_GROW
#define MP_TARRAY_GROW(ctx, p, nextidx) ((void)(ctx))
#endif
#include "misc/node.c"
