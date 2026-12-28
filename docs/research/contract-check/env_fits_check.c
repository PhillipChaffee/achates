/* The hypothesis `Equiv.Host.EnvFits` (equiv/Equiv/Errno.lean) against
   Linux: a string that getenv returns is shorter than `Equiv.allocBound`,
   1 MiB. mpv asks for variables that its parent process set (`HOME`,
   `http_proxy`, the names of env:// URLs), and they reach it by execve,
   which refuses a string of the environment of more than 128 KiB
   (MAX_ARG_STRLEN) with E2BIG.
   The check runs itself with one variable whose entry `V=..` and its NUL
   take a number of bytes on both sides of that limit, and at 1 MiB, with
   the stack limit as it is and unlimited (the limit of all strings
   together follows the stack's; the limit of one does not). The program
   that is run reports the length getenv gives.
   What it does not cover: a program that embeds libmpv may call setenv
   itself with a longer string. There the hypothesis is one on that program.
   Build and run:
     cc -std=c11 -O2 -o env_fits_check env_fits_check.c && ./env_fits_check
   It prints, on x86-64 Linux:
     env: 14 runs, 4 refused, longest value 131069 bytes, 0 differ
   and exits with 0. Built with -DPLANT, it takes a bound below the
   kernel's (64 KiB), a planted bug: 6 of the runs differ, and it exits
   with 1. */
#define _GNU_SOURCE
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

#ifdef PLANT
#define BOUND (64 * 1024)
#else
#define BOUND (1024 * 1024)
#endif
#define KERNEL (32 * 4096) /* MAX_ARG_STRLEN: 32 pages, the NUL included */

/* Runs this program with an entry of `n` bytes, the NUL included. The
   length getenv gives there, or -1 where execve refused it. */
static long run(size_t n) {
    char *entry = malloc(n);
    memset(entry, 'x', n);
    memcpy(entry, "V=", 2);
    entry[n - 1] = 0;
    int fds[2];
    if (pipe(fds))
        exit(2);
    pid_t pid = fork();
    if (pid == 0) {
        char out[16];
        snprintf(out, sizeof(out), "%d", fds[1]);
        char *argv[] = {"env_fits_check", out, NULL}, *envp[] = {entry, NULL};
        execve("/proc/self/exe", argv, envp);
        long r = errno == E2BIG ? -1 : -2;
        (void)!write(fds[1], &r, sizeof(r));
        _exit(0);
    }
    long r = -3;
    close(fds[1]);
    (void)!read(fds[0], &r, sizeof(r));
    close(fds[0]);
    waitpid(pid, NULL, 0);
    free(entry);
    return r;
}

int main(int argc, char **argv) {
    if (argc == 2) {
        const char *v = getenv("V");
        long r = v ? (long)strlen(v) : -4;
        (void)!write(atoi(argv[1]), &r, sizeof(r));
        return 0;
    }
    const size_t sizes[] = {3, 4096, 65537 + 2, KERNEL - 1, KERNEL, KERNEL + 1, 1024 * 1024 + 3};
    int runs = 0, refused = 0, differ = 0;
    long longest = 0;
    for (int stack = 0; stack < 2; stack++) {
        if (stack) {
            struct rlimit l;
            getrlimit(RLIMIT_STACK, &l);
            l.rlim_cur = l.rlim_max;
            setrlimit(RLIMIT_STACK, &l);
        }
        for (size_t i = 0; i < sizeof(sizes) / sizeof(sizes[0]); i++) {
            long r = run(sizes[i]);
            runs++;
            refused += r == -1;
            if (r > longest)
                longest = r;
            int ok = r >= 0 ? r == (long)sizes[i] - 3 && r < BOUND : r == -1 && sizes[i] > KERNEL;
            if (!ok) {
                differ++;
                printf("an entry of %zu bytes: %ld\n", sizes[i], r);
            }
        }
    }
    printf("env: %d runs, %d refused, longest value %ld bytes, %d differ\n", runs, refused, longest, differ);
    return differ != 0;
}
