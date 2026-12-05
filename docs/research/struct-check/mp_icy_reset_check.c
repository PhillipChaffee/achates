/* mp_icy_reset (stream/network.c) on a concrete struct, against what its
   theorem in equiv/stream says: the C side writes inside the struct only,
   and afterwards the members Rel_mp_icy relates (metaint at 0, data_read at
   8, the bstrs headers at 4128 and packet at 4144, dirty at 4160) hold what
   the port's mp_icy_reset gives back (0, 0, two empty vectors, false). An
   empty bstr keeps its start: the old pointer, or NULL as talloc_zero
   (mp_icy_new) leaves it. The struct and the function are taken from
   network.c as they are (mp_icy.inc, cut out by the build line below), so
   this runs mpv's code.
   From rmpv/formal/.mpv-build:
     { sed -n '/^struct mp_icy {/,/^};/p' ../.mpv/stream/network.c;
       sed -n '/^void mp_icy_reset/,/^}/p' ../.mpv/stream/network.c; } > mp_icy.inc
     cc -I. -I../.mpv -I../.mpv/include -Icommon -std=c11 -O2 \
        -D_FILE_OFFSET_BITS=64 -D_GNU_SOURCE -o mp_icy_reset_check mp_icy_reset_check.c
   It prints:
     size 4168 metaint 0 data_read 8 headers 4128 packet 4144 dirty 4160
     metaint 0 data_read 0 dirty 0 canaries kept
     headers start kept len 0 packet start kept len 0
     zeroed: headers start NULL len 0 packet start NULL len 0 */
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include "misc/bstr.h"
#include "mp_icy.inc"

int main(void) {
    printf("size %zu metaint %zu data_read %zu headers %zu packet %zu dirty %zu\n",
           sizeof(struct mp_icy), offsetof(struct mp_icy, metaint),
           offsetof(struct mp_icy, data_read), offsetof(struct mp_icy, headers),
           offsetof(struct mp_icy, packet), offsetof(struct mp_icy, dirty));
    /* The struct between two canaries, every byte of it set first. */
    static unsigned char mem[16 + sizeof(struct mp_icy) + 16]
        __attribute__((aligned(16)));
    memset(mem, 0x5a, sizeof mem);
    struct mp_icy *i = (struct mp_icy *)(mem + 16);
    memset(i, 0xa5, sizeof *i);
    unsigned char *headers = i->headers.start, *packet = i->packet.start;
    i->dirty = true;
    mp_icy_reset(i);
    int kept = 1;
    for (size_t k = 0; k < 16; k++)
        kept &= mem[k] == 0x5a && mem[16 + sizeof *i + k] == 0x5a;
    printf("metaint %llu data_read %llu dirty %d canaries %s\n",
           (unsigned long long)i->metaint, (unsigned long long)i->data_read, (int)i->dirty,
           kept ? "kept" : "overwritten");
    printf("headers start %s len %zu packet start %s len %zu\n",
           i->headers.start == headers ? "kept" : "changed", i->headers.len,
           i->packet.start == packet ? "kept" : "changed", i->packet.len);
    static struct mp_icy z;
    mp_icy_reset(&z);
    printf("zeroed: headers start %s len %zu packet start %s len %zu\n",
           z.headers.start ? "set" : "NULL", z.headers.len,
           z.packet.start ? "set" : "NULL", z.packet.len);
    return 0;
}
