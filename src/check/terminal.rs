//! What a checked function writes to `stderr` and `stdout`.
//!
//! The harness prints its own results to `stdout`, so the bytes the function
//! writes must go elsewhere: the C harness defines the functions of `stdio`
//! that mpv writes with, which the linker then takes instead of the C
//! library's, and keeps what they are given during the call. The Lean side
//! keeps the same bytes in an object of its own (`AchatesCheck.Terminal`).
//! Both print them after the call, as ` term=` and the bytes, each write
//! after the number of its stream.

use crate::emit::{Analysis, names};

/// The objects of `stdio` that name a stream the check knows, with the
/// number it gives them.
const STREAMS: [(&str, u8); 2] = [("stderr", 2), ("stdout", 1)];

/// The object of a stream in the emitted project, and the stream's number.
pub(crate) type Stream = (String, u8);

/// The streams the emitted project has an object for.
pub(crate) fn streams(a: &Analysis) -> Vec<Stream> {
    STREAMS
        .iter()
        .filter(|(name, _)| matches!(a.world.statics.globals.get(*name), Some(Ok(_))))
        .map(|(name, n)| (names::ident(&format!("x_{name}")), *n))
        .collect()
}

/// The streams as a Lean list of addresses with their numbers.
pub(crate) fn lean(root: &str, streams: &[Stream]) -> String {
    let pairs: Vec<String> = streams
        .iter()
        .map(|(object, n)| format!("({root}.Statics.{object}, {n})"))
        .collect();
    format!("[{}]", pairs.join(", "))
}

/// The part of the C harness that stands for `stdio`. What it does not keep
/// it hands to the C library, by the names that take no lock.
pub(crate) const C_RUNTIME: &str = r#"
#include <stdarg.h>

static volatile int ck_catch;
static unsigned char *ck_term;
static size_t ck_nterm, ck_cap_term;

/* In parentheses, since <stdio.h> may have macros of these names. */
extern size_t (fwrite_unlocked)(const void *p, size_t size, size_t n, FILE *f);
extern int (fflush_unlocked)(FILE *f);
extern int (vasprintf)(char **s, const char *fmt, va_list ap);

static int ck_caught(FILE *f)
{
    return ck_catch && (f == stderr || f == stdout);
}

static void ck_keep(const void *p, size_t n)
{
    if (ck_nterm + n > ck_cap_term) {
        ck_cap_term = (ck_nterm + n) * 2 + 256;
        ck_term = __libc_realloc(ck_term, ck_cap_term);
        if (!ck_term)
            ck_die("out of memory");
    }
    memcpy(ck_term + ck_nterm, p, n);
    ck_nterm += n;
}

static void ck_write(FILE *f, const void *p, size_t n)
{
    unsigned char number = f == stderr ? 2 : 1;
    if (!ck_caught(f)) {
        (fwrite_unlocked)(p, 1, n, f);
        return;
    }
    ck_keep(&number, 1);
    ck_keep(p, n);
}

static int ck_vprint(FILE *f, const char *fmt, va_list ap)
{
    char *s = NULL;
    int n = (vasprintf)(&s, fmt, ap);
    if (n < 0)
        ck_die("vasprintf failed");
    ck_write(f, s, n);
    free(s);
    return n;
}

/* Declared under names of their own, since <stdio.h> may hold inline
   versions of the real ones. */
size_t ck_fwrite(const void *p, size_t size, size_t n, FILE *f) __asm__("fwrite");
size_t ck_fwrite(const void *p, size_t size, size_t n, FILE *f)
{
    ck_write(f, p, size * n);
    return size ? n : 0;
}

int ck_fputs(const char *s, FILE *f) __asm__("fputs");
int ck_fputs(const char *s, FILE *f)
{
    ck_write(f, s, strlen(s));
    return 1;
}

int ck_fputc(int c, FILE *f) __asm__("fputc");
int ck_fputc(int c, FILE *f)
{
    unsigned char b = c;
    ck_write(f, &b, 1);
    return b;
}

int ck_fflush(FILE *f) __asm__("fflush");
int ck_fflush(FILE *f)
{
    unsigned char number = f == stderr ? 0x12 : 0x11;
    if (!f || !ck_caught(f))
        return (fflush_unlocked)(f);
    ck_keep(&number, 1);
    return 0;
}

int ck_vfprintf(FILE *f, const char *fmt, va_list ap) __asm__("vfprintf");
int ck_vfprintf(FILE *f, const char *fmt, va_list ap)
{
    return ck_vprint(f, fmt, ap);
}

int ck_vfprintf_chk(FILE *f, int flag, const char *fmt, va_list ap) __asm__("__vfprintf_chk");
int ck_vfprintf_chk(FILE *f, int flag, const char *fmt, va_list ap)
{
    (void)flag;
    return ck_vprint(f, fmt, ap);
}

int ck_fprintf(FILE *f, const char *fmt, ...) __asm__("fprintf");
int ck_fprintf(FILE *f, const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    int n = ck_vprint(f, fmt, ap);
    va_end(ap);
    return n;
}

int ck_fprintf_chk(FILE *f, int flag, const char *fmt, ...) __asm__("__fprintf_chk");
int ck_fprintf_chk(FILE *f, int flag, const char *fmt, ...)
{
    (void)flag;
    va_list ap;
    va_start(ap, fmt);
    int n = ck_vprint(f, fmt, ap);
    va_end(ap);
    return n;
}

static void ck_obs_term(void)
{
    if (ck_nterm) {
        fputs(" term=", stdout);
        ck_bytes(ck_term, ck_nterm);
    }
    ck_nterm = 0;
}
"#;
