/* mpv's misc/node.c as it is, for a shared object whose calls to
   `node_init` the checker's own `node_init` takes first (see
   node_init_check.c). With -DPLANT_GROW the array is not grown before a
   node is added: the planted bug the check of the room must catch. With
   -DPLANT_NOCOPY a string is stored as it is given, not copied: the
   planted bug the check of `node_map_add_string` must catch; with
   -DPLANT_NOCOPY_BSTR so is a `struct bstr` (`node_map_add_bstr`). With
   -DPLANT_ONELIST every list `node_init` makes is the first one again:
   the planted bug the check of the ownership of a node made must
   catch. */
#include "mpv_talloc.h"
#include "misc/bstr.h"
#ifdef PLANT_GROW
#undef MP_TARRAY_GROW
#define MP_TARRAY_GROW(ctx, p, nextidx) ((void)(ctx))
#endif
#ifdef PLANT_NOCOPY
#undef talloc_strdup
#define talloc_strdup(ctx, s) ((void)(ctx), (char *)(s))
#endif
#ifdef PLANT_NOCOPY_BSTR
#define bstrto0(ctx, s) ((void)(ctx), (char *)(s).start)
#endif
#ifdef PLANT_ONELIST
static void *one_list(void *made)
{
    static void *first;
    return first ? first : (first = made);
}
#undef talloc_zero
#define talloc_zero(ctx, type) ((type *)one_list(ta_xzalloc_size(ctx, sizeof(type))))
#endif
#include "misc/node.c"
