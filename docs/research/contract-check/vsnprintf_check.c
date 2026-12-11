/* The C half of vsnprintf_check.rs: glibc's vsnprintf, reached through a
   va_list that a real variadic call made.

   A Rust caller cannot build a va_list. It can rely on the x86-64 System V
   calling convention instead (as rmpv's crates/misc-difftest does): every
   integer-class argument (int, long, pointer) takes its own 64-bit slot,
   and the first 8 doubles travel in xmm0 to xmm7. va_arg takes
   integer-class values from one sequence and doubles from the other, in
   the order the format asks for them. So passing VS_INTS integer slots and
   then VS_DOUBLES doubles lets the format read them in any interleaving, as
   long as it reads at most VS_DOUBLES doubles; C allows unread arguments.
   An int read from a slot is its low 32 bits, where a caller's int is. */
#include <stdarg.h>
#include <stddef.h>
#include <stdio.h>

#define VS_INTS 16
#define VS_DOUBLES 8

static int vs_call(char *buf, size_t size, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = vsnprintf(buf, size, fmt, ap);
    va_end(ap);
    return r;
}

int vs_slots(char *buf, size_t size, const char *fmt, const long *i, const double *d) {
    return vs_call(buf, size, fmt, i[0], i[1], i[2], i[3], i[4], i[5], i[6], i[7], i[8], i[9],
                   i[10], i[11], i[12], i[13], i[14], i[15], d[0], d[1], d[2], d[3], d[4],
                   d[5], d[6], d[7]);
}
