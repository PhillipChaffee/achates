/* That C's `size_t` has 64 bits on the target, for the theorems that pair a
   `size_t` with the port's `usize` (src/equiv/taroom.rs; resize_append).
   Such a theorem holds for every `size_t` and `usize` that are the same
   number. Its words say that every `size_t` is such a number: that takes
   both types to have the same width, which this file and usize_check.rs
   check, each with its own compiler.

   Build and run:
     cc -std=c11 -o usize_check usize_check.c && ./usize_check
     rustc --edition 2024 -o usize_check_rs usize_check.rs && ./usize_check_rs
   With gcc 13.3 and rustc 1.98 on x86-64 Linux they print
     size_t: 64 bits, largest 18446744073709551615
     usize: 64 bits, largest 18446744073709551615
   Built with -DPLANT (C) or --cfg plant (Rust), a planted bug: the check
   expects 32 bits. Then neither file compiles. */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#ifdef PLANT
#define WIDTH 32
#else
#define WIDTH 64
#endif

_Static_assert(sizeof(size_t) * 8 == WIDTH, "size_t has another width than the check expects");

int main(void)
{
    printf("size_t: %zu bits, largest %zu\n", sizeof(size_t) * 8, SIZE_MAX);
    return 0;
}
