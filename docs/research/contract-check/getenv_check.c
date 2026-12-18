/* The contract `Equiv.Host.getenvWorld` (equiv/Equiv/Env.lean) against
   glibc: for a name with no NUL byte, libc's getenv (name) returns NULL
   exactly where the port's world finds no variable, and otherwise a
   pointer to the world's bytes followed by a NUL; the string is in the
   world's memory, which the call did not allocate. The port's world (rmpv
   crates/stream/src/real/os.rs, copied below as `port`) walks
   `std::env::vars_os()`, which splits each entry of `environ` at its
   first `=` after the first byte and leaves out an entry with none, then
   takes the first entry that starts with `name` and a `=`.
   The check sets `environ` to entries that test each rule (a `=` in the
   value, an entry that starts with `=`, an entry without `=`, two entries
   of one name, a name that is a prefix of another) and asks for 40 names
   against it. It also checks that the bytes getenv returns are the ones
   in `environ`, followed by a NUL, and that it writes nothing there; that
   the pointer is into an entry of `environ` (the world's memory: no
   allocation of the program); and that the call allocates nothing (the
   bytes malloc holds, `mallinfo2`, are the same before and after it).
   Build and run:
     cc -std=c11 -O2 -fno-builtin -o getenv_check getenv_check.c
     ./getenv_check
   It prints, with glibc 2.39 (Ubuntu 2.39-0ubuntu8.12) on x86-64:
     getenv: 40 cases, 0 differ, 0 wrote, 0 outside, 0 allocated
   and exits with 0. Built with -DPLANT, the model takes an entry that only
   starts with `name` (no `=` after it), a planted bug: 13 of the 40 cases
   differ. Built with -DPLANT_COPY, the C side returns a copy of the value
   in a block of its own (`strdup`), a planted bug the contract rules out:
     getenv: 40 cases, 0 differ, 0 wrote, 9 outside, 9 allocated
   Each planted bug makes it exit with 1. */
#define _GNU_SOURCE
#include <malloc.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern char **environ;

/* The C side: libc's getenv, or with -DPLANT_COPY a copy of its answer
   in a block of its own. */
static const char *c_getenv(const char *name) {
#ifdef PLANT_COPY
    const char *v = getenv(name);
    return v ? strdup(v) : NULL;
#else
    return getenv(name);
#endif
}

/* Whether `p` points into one of the entries of `env`, or at the NUL
   that ends one. */
static int in_env(char **env, const char *p) {
    for (char **e = env; *e; e++)
        if (p >= *e && p <= *e + strlen(*e))
            return 1;
    return 0;
}

/* The world's getenv: the value, or NULL. */
static const char *port(char **env, const char *name) {
    size_t n = strlen(name);
    if (n == 0)
        return NULL;
    for (char **e = env; *e; e++) {
        const char *entry = *e;
        /* vars_os: the first '=' after the first byte splits the entry. */
        if (entry[0] == 0 || !strchr(entry + 1, '='))
            continue;
        size_t len = strlen(entry);
#ifdef PLANT
        if (len >= n && strncmp(entry, name, n) == 0)
            return entry[n] == '=' ? entry + n + 1 : entry + n;
#else
        if (len > n && strncmp(entry, name, n) == 0 && entry[n] == '=')
            return entry + n + 1;
#endif
    }
    return NULL;
}

int main(void) {
    static char e0[] = "PATH=/usr/bin", e1[] = "A=1", e2[] = "AB=2=3", e3[] = "=X=4",
                e4[] = "BARE", e5[] = "A=5", e6[] = "EMPTY=", e7[] = "LONG=0123456789",
                e8[] = "C D=space", e9[] = "\xc4=latin";
    static char *env[] = {e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, NULL};
    static const char *names[] = {"PATH", "A", "AB", "AB=2", "AB=", "=X", "=", "X", "BARE",
                                  "BAR", "EMPTY", "EMPTY=", "LONG", "LON", "LONGER", "C D",
                                  "C", "\xc4", "\xc4=", "B", "a", "ab", "path", "PATH=",
                                  "PATH=/usr", "A=", "A=1", "A=5", "1", "2=3", "=X=", "=X=4",
                                  "X=4", "Z", "ZZZZZZZZ", "\x01", " ", "A ", " A", "4"};
    char *saved[11];
    for (int i = 0; i < 11; i++)
        saved[i] = env[i] ? strdup(env[i]) : NULL;
    environ = env;
    long cases = 0, differ = 0, wrote = 0, outside = 0, allocated = 0;
    for (size_t i = 0; i < sizeof names / sizeof names[0]; i++) {
        size_t before = mallinfo2().uordblks;
        const char *c = c_getenv(names[i]);
        allocated += mallinfo2().uordblks != before;
        outside += c != NULL && !in_env(env, c);
        const char *r = port(env, names[i]);
        cases++;
        int same = (c == NULL) == (r == NULL) && (c == NULL || strcmp(c, r) == 0);
        if (!same) {
            if (differ < 5)
                printf("  differ: \"%s\": glibc %s port %s\n", names[i], c ? c : "NULL",
                       r ? r : "NULL");
            differ++;
        }
    }
    for (int i = 0; i < 10; i++)
        if (strcmp(saved[i], env[i]) != 0)
            wrote++;
    printf("getenv: %ld cases, %ld differ, %ld wrote, %ld outside, %ld allocated\n", cases,
           differ, wrote, outside, allocated);
    return differ || wrote || outside || allocated;
}
