/* What stream_file.c's open_f asks of the system, by the contracts of
   equiv/Equiv/FileHost.lean, against glibc and mpv's compiled C (libmpv.a
   of rmpv's formal/.mpv-build, the build the emitted C is checked against).

   The contracts say:
   - `strstr`: NULL where the text lies nowhere in the string, and else the
     string moved to the first place; it writes neither. The model it is
     compared with is a search at each place (`place`, below);
   - `openPath`, `errnoReturns`: open returns a descriptor, or a negative
     number and leaves in errno why, which __errno_location () then points
     at; it writes no byte of the path. The port's world hands errno over
     with the descriptor;
   - `strerrorBuf`: mp_strerror_buf (buf, 80, e) returns buf, writes only
     those 80 bytes, and leaves there the text of the error and a NUL:
     checked for every errno of Linux (1 to 133, of which 41 and 58 name no
     error, and get a text of FFmpeg's own) against strerror, whose texts
     are all shorter than 80 bytes;
   - `fcntlGetfd`, `fcntlGetfl`, `fcntlSetfl`: they return, and F_GETFL
     after F_SETFL gives the flags that open_f set;
   - `cancelNew`, `cancelSetParent`: mp_cancel_new returns an object, never
     NULL, for a parent that talloc accepts; neither call writes a byte of
     the parent or of what hangs under it, and what triggers the parent
     object triggers the new one. mp_cancel_set_parent returns for a new
     object under NULL, under an older one, under one triggered before, and
     even under itself. What the premise `young` leaves out does not return:
     a NULL object, and a triggered one under itself.
   Each is also run at the edges of its arguments: open with no flags, with
   flags it does not know, and with a path longer than the system takes;
   fcntl on descriptors that are none (-1, INT_MIN, INT_MAX);
   mp_strerror_buf on 0, on negative numbers and on ones no error has.

   Build and run (the include and library flags of the mpv build):
     B=/home/user/rmpv/formal/.mpv-build
     cc -std=gnu11 -O1 -fno-builtin @$B/harness.rsp -o file_host_check \
        file_host_check.c $B/libmpv.a @$B/harness-link.rsp
     ./file_host_check
   It prints "file host: 55344 checks, 0 differ" and exits 0. Built with
   -DPLANT, the model of strstr takes the last place, not the first, and the
   errno of a failed open is read as ENOENT whatever it is: 8115 of the
   55344 differ, and it exits 1. */
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#include "common/common.h"
#include "misc/thread_tools.h"
#include "ta/ta_talloc.h"

static long checks, differ;

static void expect(bool ok, const char *what) {
    checks++;
    if (!ok && differ++ < 10)
        printf("differs: %s\n", what);
}

/* The first place of `t` in `s`, or -1. */
static ptrdiff_t place(const char *s, const char *t) {
    size_t n = strlen(s), k = strlen(t);
    ptrdiff_t at = -1;
    for (size_t i = 0; i + k <= n; i++) {
        if (!memcmp(s + i, t, k)) {
            at = i;
#ifndef PLANT
            break;
#endif
        }
    }
    return at;
}

static void search(const char *s, const char *t) {
    char a[64], b[16];
    memset(a, 0x55, sizeof a);
    memset(b, 0x55, sizeof b);
    strcpy(a + 8, s);
    strcpy(b + 4, t);
    char a0[64], b0[16];
    memcpy(a0, a, sizeof a);
    memcpy(b0, b, sizeof b);
    const char *r = strstr(a + 8, b + 4);
    ptrdiff_t at = place(s, t);
    expect(at < 0 ? !r : r == a + 8 + at, "the place strstr finds");
    expect(!memcmp(a, a0, sizeof a) && !memcmp(b, b0, sizeof b), "strstr writes nothing");
}

static void opens(const char *path, int flags, int want) {
    char p[256];
    memset(p, 0x55, sizeof p);
    strcpy(p + 8, path);
    char p0[256];
    memcpy(p0, p, sizeof p);
    errno = 0;
    int fd = open(p + 8, flags, 0666);
#ifdef PLANT
    int e = ENOENT;
#else
    int e = *__errno_location();
#endif
    expect(want ? fd < 0 && e == want : fd >= 0, path);
    expect(!memcmp(p, p0, sizeof p), "open writes no byte of the path");
    if (fd < 0)
        return;
    int fdflags = fcntl(fd, F_GETFD), fl = fcntl(fd, F_GETFL);
    expect(fdflags >= 0 && fl >= 0, "the descriptor's flags");
    expect(!(fcntl(fd, F_SETFL, fl & ~O_NONBLOCK) < 0) && !(fcntl(fd, F_GETFL) & O_NONBLOCK), "F_SETFL");
    close(fd);
    expect(fcntl(fd, F_GETFD) == -1, "a closed descriptor has none");
}

static bool all(const unsigned char *p, size_t n, unsigned char c) {
    for (size_t i = 0; i < n; i++)
        if (p[i] != c)
            return false;
    return true;
}

/* `f` in a process of its own: whether it returns. */
static bool returns(void (*f)(void)) {
    fflush(stdout);
    pid_t p = fork();
    if (!p) {
        (void)!freopen("/dev/null", "w", stderr);
        alarm(5);
        f();
        _exit(0);
    }
    int s;
    return waitpid(p, &s, 0) == p && WIFEXITED(s);
}

static void null_slave(void) { mp_cancel_set_parent(NULL, mp_cancel_new(NULL)); }
static void own_parent(void) {
    struct mp_cancel *c = mp_cancel_new(NULL);
    mp_cancel_trigger(c);
    mp_cancel_set_parent(c, c);
}
static void own_parent_new(void) {
    struct mp_cancel *c = mp_cancel_new(NULL);
    mp_cancel_set_parent(c, c);
}
static void null_parent(void) { mp_cancel_set_parent(mp_cancel_new(NULL), NULL); }
static void triggered_parent(void) {
    struct mp_cancel *c = mp_cancel_new(NULL);
    mp_cancel_trigger(c);
    mp_cancel_set_parent(mp_cancel_new(NULL), c);
}

int main(void) {
    /* strstr: every string of up to 6 of these bytes, and five texts */
    static const char set[] = {'a', ':', '/', (char)0xC3};
    static const char *const texts[] = {"://", ":", "", "//", "a:/"};
    for (int n = 0; n <= 6; n++) {
        int all_n = 1;
        for (int i = 0; i < n; i++)
            all_n *= 4;
        for (int x = 0; x < all_n; x++) {
            char s[8] = {0};
            for (int i = 0, y = x; i < n; i++, y /= 4)
                s[i] = set[y % 4];
            for (size_t t = 0; t < sizeof texts / sizeof *texts; t++)
                search(s, texts[t]);
        }
    }
    search("file:///a/b://c", "://");

    /* open, and the errno it leaves */
    char dir[] = "/tmp/file_host_XXXXXX";
    if (!mkdtemp(dir))
        return 2;
    char file[64], none[64], in[64], loop[64];
    snprintf(file, sizeof file, "%s/a", dir);
    snprintf(none, sizeof none, "%s/none", dir);
    snprintf(in, sizeof in, "%s/a/b", dir);
    snprintf(loop, sizeof loop, "%s/loop", dir);
    opens(file, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0);
    opens(file, O_RDONLY | O_CLOEXEC, 0);
    opens(file, O_RDONLY | O_NONBLOCK | O_CLOEXEC, 0);
    opens(dir, O_RDONLY | O_CLOEXEC, 0);
    opens(none, O_RDONLY | O_CLOEXEC, ENOENT);
    opens(in, O_RDONLY | O_CLOEXEC, ENOTDIR);
    opens(dir, O_WRONLY | O_CLOEXEC, EISDIR);
    if (symlink("loop", loop))
        return 2;
    opens(loop, O_RDONLY | O_CLOEXEC, ELOOP);
    opens("", O_RDONLY | O_CLOEXEC, ENOENT);
    opens(file, 0, 0);
    errno = 0;
    expect(open(file, -1, 0666) == -1 && *__errno_location() > 0, "flags it does not know");
    static char longest[PATH_MAX + 2];
    memset(longest, 'a', PATH_MAX + 1);
    errno = 0;
    expect(open(longest, O_RDONLY) < 0 && *__errno_location() == ENAMETOOLONG, "a path too long");
    static const int none_fd[] = {-1, INT_MIN, INT_MAX};
    for (int i = 0; i < 3; i++) {
        expect(fcntl(none_fd[i], F_GETFD) == -1 && fcntl(none_fd[i], F_GETFL) == -1, "no such descriptor");
        expect(fcntl(none_fd[i], F_SETFL, -1) == -1, "nor flags to set");
    }
    unlink(loop);
    unlink(file);
    rmdir(dir);

    /* mp_strerror_buf */
    for (int e = 1; e <= 133; e++) {
        unsigned char buf[96];
        memset(buf, 0xAA, sizeof buf);
        const char *want = strerror(e);
        expect(strlen(want) < 80, "a text shorter than 80 bytes");
        char *r = mp_strerror_buf((char *)buf + 8, 80, e);
        expect(r == (char *)buf + 8, "it returns the buffer");
        expect(e == 41 || e == 58 || !strcmp(r, want), "the text of the error");
        expect(strlen(r) < 80, "it ends in the buffer");
        expect(all(buf, 8, 0xAA) && all(buf + 88, 8, 0xAA), "it writes only the buffer");
    }

    static const int odd[] = {0, -1, -2, 134, 4095, INT_MAX, -INT_MAX};
    for (size_t i = 0; i < sizeof odd / sizeof *odd; i++) {
        unsigned char buf[96];
        memset(buf, 0xAA, sizeof buf);
        char *r = mp_strerror_buf((char *)buf + 8, 80, odd[i]);
        expect(r == (char *)buf + 8 && memchr(r, 0, 80), "a text that ends, for a number that is no error");
        expect(all(buf, 8, 0xAA) && all(buf + 88, 8, 0xAA), "in the buffer alone");
    }

    /* mp_cancel_new and mp_cancel_set_parent beside canaries */
    expect(returns(null_parent), "mp_cancel_set_parent returns for no parent");
    expect(returns(triggered_parent), "and for one triggered before");
    expect(returns(own_parent_new), "and for a new object under itself");
    expect(!returns(null_slave), "not for a NULL object, which is not `young`");
    expect(!returns(own_parent), "nor for a triggered object under itself");
    unsigned char *priv = talloc_size(NULL, 40), *kid = talloc_size(priv, 64);
    memset(priv, 0xAA, 40);
    memset(kid, 0xBB, 64);
    struct mp_cancel *own = mp_cancel_new(priv), *up = mp_cancel_new(NULL);
    expect(own && up, "mp_cancel_new returns an object");
    expect(all(priv, 40, 0xAA) && all(kid, 64, 0xBB), "it writes no byte of the parent's");
    mp_cancel_set_parent(own, up);
    expect(all(priv, 40, 0xAA) && all(kid, 64, 0xBB), "nor does mp_cancel_set_parent");
    expect(!mp_cancel_test(own), "the new object is not triggered");
    mp_cancel_trigger(up);
    expect(mp_cancel_test(own), "its parent triggers it");
    talloc_free(priv);
    talloc_free(up);

    printf("file host: %ld checks, %ld differ\n", checks, differ);
    return differ != 0;
}
