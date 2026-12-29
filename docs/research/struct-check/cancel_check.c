/* The hypothesis `Handle_stream_cancel` (equiv/stream/StreamEquiv/Structs.lean,
   src/equiv/handles.rs): the member `cancel` of a `struct stream` points to
   the object of the outside world that the port's handle `cancel` names,
   which the contracts of `mp_cancel_test`, `mp_cancel_get_fd` and
   `mp_cancel_wait` need (`Equiv.Host.Named`). Both sides copy into a stream
   the handle it is opened with: stream.c's `stream_create_instance` sets
   `s->cancel = args->cancel`, and the port's (`instance_new`, which its
   `stream_create_instance` calls) passes `cancel_share(&args.cancel)`, a
   copy of the same handle. So the
   hypothesis holds of every stream mpv makes, given the handle it was
   opened with.

   This runs mpv's `stream_create_instance` (cut out of stream.c with the
   functions it calls there) on arguments whose `cancel` is a known
   pointer, then `stream_read_unbuffered` and `stream_seek_unbuffered` on
   the stream it made, with an `mp_cancel_test` that records what it is
   handed. It checks:
     C1  the predicate's byte is the member's: `cancel` is at byte 168;
     C2  the stream made keeps the arguments' `cancel`;
     C3  the two calls hand `mp_cancel_test` the stream's member (a seek
         asks it only when the backend's seek fails).

   From an empty directory, with M=rmpv/formal/.mpv and B=rmpv/formal/.mpv-build:
     { sed -n '/^struct demux_opts {/,/^};/p' $M/demux/demux.h
       sed -n '/^struct stream_opts {/,/^};/p' $M/stream/stream.c; } > cancel_parts.inc
     for f in 'static const char \*match_proto' 'static int check_origin' \
              'static int ring_copy' 'static bool stream_resize_buffer' \
              'static int stream_create_instance' 'static int stream_read_unbuffered' \
              'void stream_drop_buffers' 'static bool stream_seek_unbuffered' \
              'int64_t stream_get_size'; do
       sed -n "/^$f/,/^}/p" $M/stream/stream.c; done >> cancel_parts.inc
     sed -n '/^unsigned int mp_log2/,/^}/p; /^uint32_t mp_round_next_power_of_2/,/^}/p' \
       $M/common/common.c > common_parts.inc
     cc -I. -I$B -I$M -I$M/include -I$B/common -std=c11 -O2 -D_FILE_OFFSET_BITS=64 \
        -D_GNU_SOURCE -o cancel_check <this file>
   It prints
     cancel at byte 168
     create: 1, cancel kept: yes
     read: mp_cancel_test handed the stream's cancel: yes
     seek: mp_cancel_test handed the stream's cancel: yes
     all claims hold
   and exits 0. Each planted bug below, built with -DPARTS='"<file>"', makes
   it print what broke and exit 1:
     sed 's/s->cancel = args->cancel;/s->cancel = NULL;/' \
       cancel_parts.inc > planted_cancel.inc
         FAIL create: the stream's cancel is not the arguments'      (C2)
     sed 's/mp_cancel_test(s->cancel)/mp_cancel_test(NULL)/' \
       cancel_parts.inc > planted_read.inc
         FAIL read: mp_cancel_test was not handed the member         (C3)
         FAIL seek: mp_cancel_test was not handed the member         (C3) */
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "ta/ta.c"

#include "common/common.h"
#include "common/global.h"
#include "common/msg.h"
#include "misc/bstr.h"
#include "options/path.h"
#include "options/m_config.h"
#include "options/m_option.h"
#include "stream/stream.h"

/* The world: no message, the logger that drops them, the option groups
   (zero but a buffer size), never cancelled; `mp_cancel_test` records what
   it is handed. */
void mp_msg(struct mp_log *log, int lev, const char *format, ...) {
    (void)log; (void)lev; (void)format;
}
int mp_msg_level(struct mp_log *log) { (void)log; return -1; }
void mp_msg_set_max_level(struct mp_log *log, int lev) { (void)log; (void)lev; }
struct mp_log *const mp_null_log = NULL;
bool mp_is_url(bstr url) { (void)url; return true; }

static struct mp_cancel *handed;
static int asked;
bool mp_cancel_test(struct mp_cancel *c) { handed = c; asked++; return false; }

const struct m_sub_options stream_conf;
const struct m_sub_options demux_conf;
struct demux_opts;

/* As stream.c defines it. */
#define STREAM_MAX_BUFFER_SIZE (512 * 1024 * 1024)

#ifndef PARTS
#define PARTS "cancel_parts.inc"
#endif

struct stream_opts;
static void *options_of(void *parent, const struct m_sub_options *group);
void *mp_get_config_group(void *ta_parent, struct mpv_global *global,
                          const struct m_sub_options *group) {
    (void)global;
    return options_of(ta_parent, group);
}

void free_stream(stream_t *s) { talloc_free(s); }

/* As ta/ta_utils.c defines it, but abort()ing as the model's allocator
   does not: the strings are short. */
char *ta_xstrdup(void *ta_parent, const char *str) {
    size_t n = strlen(str) + 1;
    char *p = ta_alloc_size(ta_parent, n);
    if (!p) abort();
    memcpy(p, str, n);
    return p;
}

#include "common_parts.inc"
#include PARTS

static void *options_of(void *parent, const struct m_sub_options *group) {
    if (group == &stream_conf) {
        struct stream_opts *o = talloc_zero(parent, struct stream_opts);
        o->buffer_size = 1024;
        return o;
    }
    return talloc_zero(parent, struct demux_opts);
}

/* The backend: a source of zeros whose seek always fails. */
static int fill(struct stream *s, void *buf, int len) {
    (void)s;
    memset(buf, 0, len);
    return len;
}
static int seek_fails(struct stream *s, int64_t pos) { (void)s; (void)pos; return 0; }
static int64_t no_size(struct stream *s) { (void)s; return -1; }
static int open_test(struct stream *s) {
    s->fill_buffer = fill;
    s->seek = seek_fails;
    s->get_size = no_size;
    s->seekable = true;
    return STREAM_OK;
}

static int fails;
#define CHECK(what, cond, ...) do { if (!(cond)) { fails++; \
    printf("FAIL %s: ", what); printf(__VA_ARGS__); printf("\n"); } } while (0)

int main(void) {
    printf("cancel at byte %zu\n", offsetof(struct stream, cancel));
    CHECK("layout", offsetof(struct stream, cancel) == 168, "cancel is not at byte 168"); /* C1 */

    static char token;
    struct mp_cancel *cancel = (struct mp_cancel *)&token;
    const stream_info_t info = {
        .name = "test",
        .open = open_test,
        .protocols = (const char *const[]){"test", NULL},
    };
    struct stream_open_args args = {
        .cancel = cancel,
        .url = "test://x",
        .flags = STREAM_READ | STREAM_SILENT | STREAM_ORIGIN_DIRECT,
    };
    struct stream *s = NULL;
    int r = stream_create_instance(&info, &args, &s);
    printf("create: %d, cancel kept: %s\n", r, s && s->cancel == cancel ? "yes" : "no");
    if (!s) return 1;
    CHECK("create", s->cancel == cancel, "the stream's cancel is not the arguments'"); /* C2 */

    struct mp_cancel *own = s->cancel;
    unsigned char buf[16];
    handed = NULL, asked = 0;
    stream_read_unbuffered(s, buf, sizeof buf);
    printf("read: mp_cancel_test handed the stream's cancel: %s\n",
           asked && handed == own ? "yes" : "no");
    CHECK("read", asked && handed == own, "mp_cancel_test was not handed the member"); /* C3 */
    handed = NULL, asked = 0;
    stream_seek_unbuffered(s, s->pos + 1);
    printf("seek: mp_cancel_test handed the stream's cancel: %s\n",
           asked && handed == own ? "yes" : "no");
    CHECK("seek", asked && handed == own, "mp_cancel_test was not handed the member");
    talloc_free(s);
    if (fails) {
        printf("%d claims failed\n", fails);
        return 1;
    }
    printf("all claims hold\n");
    return 0;
}
