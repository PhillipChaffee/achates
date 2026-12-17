/* The C side of option_parse_check.rs: mpv's `m_option_parse` with an
   option of type `m_option_type_byte_size` and no other member set, as
   stream_slice.c's `parse_slice_range` calls it, on the log of an mpv core
   that is created but not initialized. Built into a static library that
   option_parse_check.rs links with mpv's libmpv.a. */
#include <stddef.h>
#include <stdint.h>

#include "misc/bstr.h"
#include "mpv/client.h"
#include "options/m_option.h"
#include "player/client.h"

static mpv_handle *core;

/* Makes the core, with its messages off; 0 on success. */
int oc_init(void) {
    core = mpv_create();
    if (!core || mpv_set_option_string(core, "terminal", "no") < 0)
        return -1;
    return 0;
}

/* `m_option_parse (log, &opt, bstr0 ("size"), param, dst)`. */
int oc_parse(const char *param, size_t len, int64_t *dst) {
    const struct m_option opt = {
        .type = &m_option_type_byte_size,
    };
    struct bstr p = {(unsigned char *)param, len};
    return m_option_parse(mp_client_get_log(core), &opt, bstr0("size"), p, dst);
}

/* The layout the contract names: `type` at byte 8, `flags` at 16,
   `validate` at 72, `help` at 80, and the size. */
void oc_layout(size_t out[5]) {
    out[0] = offsetof(struct m_option, type);
    out[1] = offsetof(struct m_option, flags);
    out[2] = offsetof(struct m_option, validate);
    out[3] = offsetof(struct m_option, help);
    out[4] = sizeof(struct m_option);
}

void oc_done(void) { mpv_terminate_destroy(core); }
