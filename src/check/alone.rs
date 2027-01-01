//! The surroundings of a checked function: one thread, for which time
//! stands still, a source of random bytes that gives 3, 10, 17 and so on, no
//! environment variables, and `/` as the working directory.
//!
//! The models that depend on them (`AchatesCheck.Outside`, from
//! `surroundings`) give these fixed answers, and the C harness makes them
//! true: it defines the functions that ask the system, which the linker then
//! takes instead of the C library's, and answers during the call.

use crate::check::models::ExtModel;

/// The models whose answer the harness has to make true.
const MODELS: &[&str] = &[
    "av_random_bytes",
    "clock_gettime",
    "getcwd",
    "getenv",
    "mp_time_ns",
    "mp_time_sec",
    "pthread_getcpuclockid",
    "pthread_self",
    "pthread_setname_np",
];

/// Whether a function that is given `models` needs them made true.
pub(crate) fn needed(models: &[&ExtModel]) -> bool {
    models.iter().any(|m| MODELS.contains(&m.name))
}

pub(crate) const C_RUNTIME: &str = r#"
#include <errno.h>
#include <pthread.h>
#include <sys/syscall.h>

extern long syscall(long number, ...);
extern char **environ;
static volatile int ck_alone;

__attribute__((constructor)) static void ck_surroundings(void)
{
    environ = NULL;
    if (chdir("/"))
        ck_die("cannot enter /");
}

int ck_clock_gettime(clockid_t clock, struct timespec *ts) __asm__("clock_gettime");
int ck_clock_gettime(clockid_t clock, struct timespec *ts)
{
    if (!ck_alone)
        return (int)syscall(SYS_clock_gettime, clock, ts);
    *ts = clock == 6 ? (struct timespec){2, 45} : (struct timespec){5, 123};
    return 0;
}

pthread_t ck_pthread_self(void) __asm__("pthread_self");
pthread_t ck_pthread_self(void)
{
    return (pthread_t)7;
}

int ck_getcpuclockid(pthread_t t, clockid_t *clock) __asm__("pthread_getcpuclockid");
int ck_getcpuclockid(pthread_t t, clockid_t *clock)
{
    (void)t;
    *clock = 6;
    return 0;
}

int ck_random_bytes(unsigned char *buf, size_t n) __asm__("av_random_bytes");
int ck_random_bytes(unsigned char *buf, size_t n)
{
    for (size_t i = 0; i < n; i++)
        buf[i] = (unsigned char)(7 * i + 3);
    return 0;
}

int ck_setname(pthread_t t, const char *name) __asm__("pthread_setname_np");
int ck_setname(pthread_t t, const char *name)
{
    (void)t;
    return strlen(name) > 15 ? ERANGE : 0;
}
"#;
