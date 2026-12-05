/* The Backend_<file> hypotheses (equiv/stream/StreamEquiv/Structs.lean)
   and the get_size theorems of stream_bstr.c and stream_concat.c against
   the compiled C: where `struct stream`'s `priv` is, where each backend's
   own `struct priv` keeps the members its relation reads, and get_size on
   concrete streams. The functions and records are taken from the two files
   as they are (backend.inc, cut out by the build line below, each `struct
   priv` renamed apart), so this runs mpv's code.
   From rmpv/formal/.mpv-build:
     { sed -n '/^struct priv {/,/^};/p;/^static int64_t bs_get_size/,/^}/p' \
         ../.mpv/stream/stream_bstr.c | sed 's/struct priv/struct priv_bstr/';
       sed -n '/^struct priv {/,/^};/p;/^static int64_t get_size/,/^}/p' \
         ../.mpv/stream/stream_concat.c | sed 's/struct priv/struct priv_concat/;
         s/get_size/concat_get_size/'; } > backend.inc
     cc -I. -I../.mpv -I../.mpv/include -Icommon -std=c11 -O2 \
        -D_FILE_OFFSET_BITS=64 -D_GNU_SOURCE -o backend_check backend_check.c
   It prints:
     stream priv 80
     bstr priv: data.start 0 data.len 8 size 16
     concat priv: size 16 cur 24 size 32
     bs_get_size 5 concat get_size 4000000000 */
#include <stddef.h>
#include <stdio.h>
#include "common/common.h"
#include "stream/stream.h"
#include "backend.inc"

int main(void) {
    printf("stream priv %zu\n", offsetof(struct stream, priv));
    printf("bstr priv: data.start %zu data.len %zu size %zu\n",
           offsetof(struct priv_bstr, data.start), offsetof(struct priv_bstr, data.len),
           sizeof(struct priv_bstr));
    printf("concat priv: size %zu cur %zu size %zu\n", offsetof(struct priv_concat, size),
           offsetof(struct priv_concat, cur), sizeof(struct priv_concat));
    struct stream s = {0};
    struct priv_bstr b = {.data = bstr0("hello")};
    s.priv = &b;
    long long n = bs_get_size(&s);
    struct priv_concat c = {.size = 4000000000LL, .cur = 1};
    s.priv = &c;
    printf("bs_get_size %lld concat get_size %lld\n", n, (long long)concat_get_size(&s));
    return 0;
}
