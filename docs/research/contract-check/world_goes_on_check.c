/* The contracts with a world that goes on between calls
   (equiv/Equiv/HostSeen.lean: `read`, `fstat`, `poll`, `cancelTest`,
   `cancelWait`, `cancelGetFd`), against the kernel and mpv's
   compiled C (libmpv.a of rmpv's formal/.mpv-build).

   Each contract says: where the state of the outside before a call is seen
   as the model's, the call answers as the model does in that state, and the
   state after it is seen as the one the model goes on to. Here the model's
   state is the place in the file, its bytes, and whether the cancel object
   is triggered (`now`), and `seen` asks the kernel and the cancel object for
   the same. mpv's own stream_read_partial reads files of several pieces, of
   one piece and of none, a pipe, and a file that grows while it is read; each
   call that stream_file.c and stream.c make on the way is caught at link time
   and compared, with `seen` before it and after it. A cancel that comes in
   the middle, and the bytes another process appends, come while a call runs:
   they are part of the state that the call leaves. What mpv does between two
   caught calls, its messages (`mpMsg`) among it, leaves the state as it was:
   the next caught call finds the one that the last left.

   The calls are made at the edges of their arguments too: a length of 0 at
   each place, a read past the end, descriptors that are none.

   It also counts the calls whose like (the same function, descriptor, buffer
   and length) was made before and answered in another way: what a contract
   of equiv/Equiv/Host.lean, which has one answer for one call, leaves out.

   Build and run (the include and library flags of the mpv build):
     B=/home/user/rmpv/formal/.mpv-build
     cc -std=gnu11 -O1 @$B/harness.rsp -o world_goes_on_check \
        world_goes_on_check.c $B/libmpv.a @$B/harness-link.rsp \
        -Wl,--wrap=read,--wrap=fstat64,--wrap=poll,--wrap=__poll_chk \
        -Wl,--wrap=mp_cancel_test,--wrap=mp_cancel_wait,--wrap=mp_cancel_get_fd
     ./world_goes_on_check
   It prints "world goes on: 27285 checks, 0 differ; 60 reads repeat an
   earlier call and get another answer" and exits 0. Built with -DPLANT, the
   model gives one call one answer, as the contracts of Equiv/Host.lean do: 71
   of the 27285 differ, and it exits 1. */
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <unistd.h>

#include <mpv/client.h>

#include "misc/thread_tools.h"
#include "player/client.h"
#include "stream/stream.h"

static long checks, differ, repeats;
static long calls[6];
enum { READ, FSTAT, POLL, TEST, WAIT, GETFD };

static void expect(bool ok, const char *what) {
    checks++;
    if (!ok && differ++ < 10)
        printf("differs: %s\n", what);
}

/* The model's state, and what it is about. */
static struct {
    unsigned char *bytes;
    long size, at;
    bool triggered;
} now;
static pthread_t reader;
static bool on, pipe_end_open;
static int pipe_in = -1, pipe_out = -1;
static ino_t file;
static char name[] = "/tmp/world_goes_on_XXXXXX";
static struct mp_cancel *cancel;

/* What comes from outside while the `at`-th caught call runs. */
static struct { int at; bool grows, triggers; } event;
static int made;

ssize_t __real_read(int fd, void *buf, size_t n);
int __real_fstat64(int fd, struct stat64 *st);
int __real_poll(struct pollfd *fds, nfds_t n, int timeout);
bool __real_mp_cancel_test(struct mp_cancel *c);
bool __real_mp_cancel_wait(struct mp_cancel *c, double timeout);
int __real_mp_cancel_get_fd(struct mp_cancel *c);

/* Whether `fd` is the file or the pipe under test. */
static bool ours(int fd) {
    struct stat64 st;
    if (!on || !pthread_equal(pthread_self(), reader))
        return false;
    return pipe_in >= 0 ? fd == pipe_in : fd >= 0 && !__real_fstat64(fd, &st) && st.st_ino == file;
}

/* `sees`: what lies outside is as the model's state says. */
static void seen(int fd, const char *when) {
    if (fd >= 0 && pipe_in < 0) {
        struct stat64 st;
        expect(lseek(fd, 0, SEEK_CUR) == now.at, when);
        expect(!__real_fstat64(fd, &st) && st.st_size == now.size, when);
    } else if (fd >= 0) {
        int left;
        expect(!ioctl(fd, FIONREAD, &left) && left == now.size - now.at, when);
    }
    expect(__real_mp_cancel_test(cancel) == now.triggered, when);
}

static void grow(long n) {
    now.bytes = realloc(now.bytes, now.size + n + 1);
    for (long i = now.size; i < now.size + n; i++)
        now.bytes[i] = (i * 2654435761u) >> 23;
    int fd = pipe_in >= 0 ? pipe_out : open(name, O_WRONLY | O_APPEND);
    if (write(fd, now.bytes + now.size, n) != n)
        exit(2);
    if (pipe_in < 0)
        close(fd);
    now.size += n;
}

static void outside(void) {
    if (++made != event.at)
        return;
    if (event.grows)
        grow(5000);
    if (event.triggers) {
        mp_cancel_trigger(cancel);
        now.triggered = true;
    }
}

/* The calls of `read` made so far in a run, and what each gave. */
static struct { void *buf; size_t n; ssize_t r; long at; } log_[4096];
static int logged;

static long first_like(void *buf, size_t n) {
    for (int i = 0; i < logged; i++)
        if (log_[i].buf == buf && log_[i].n == n)
            return i;
    return -1;
}

ssize_t __wrap_read(int fd, void *buf, size_t n) {
    if (!ours(fd))
        return __real_read(fd, buf, n);
    calls[READ]++;
    seen(fd, "the state before a read");
    long at = now.at, like = first_like(buf, n);
    long want = now.size - at < (long)n ? now.size - at : (long)n;
#ifdef PLANT
    /* A world that gives one call one answer. */
    if (like >= 0) {
        want = log_[like].r;
        at = log_[like].at;
    }
#endif
    ssize_t r = __real_read(fd, buf, n);
    expect(r == want, "how many bytes a read gives");
    expect(r <= 0 || !memcmp(buf, now.bytes + at, r), "which bytes a read gives");
    if (like >= 0 && (r != log_[like].r || (r > 0 && log_[like].at != now.at)))
        repeats++;
    if (like < 0 && logged < 4096) {
        log_[logged].buf = buf;
        log_[logged].n = n;
        log_[logged].r = r;
        log_[logged++].at = now.at;
    }
    now.at += r > 0 ? r : 0;
    outside();
    seen(fd, "the state after a read");
    return r;
}

int __wrap_fstat64(int fd, struct stat64 *st) {
    int r = __real_fstat64(fd, st);
    if (!ours(fd) || pipe_in >= 0)
        return r;
    calls[FSTAT]++;
    expect(!r && st->st_size == now.size && S_ISREG(st->st_mode), "the size fstat gives");
    outside();
    seen(fd, "the state after fstat");
    return r;
}

int __wrap_poll(struct pollfd *fds, nfds_t n, int timeout) {
    if (!ours(fds[0].fd))
        return __real_poll(fds, n, timeout);
    calls[POLL]++;
    seen(fds[0].fd, "the state before poll");
    expect(n == 2 && timeout == -1 && fds[1].events == POLLIN, "the cancel's descriptor is asked too");
    int r = __real_poll(fds, n, timeout);
    expect(r > 0 && !!(fds[1].revents & POLLIN) == now.triggered, "what poll says of the cancel");
    expect(!!(fds[0].revents & (POLLIN | POLLHUP)) == (now.at < now.size || !pipe_end_open),
           "what poll says of the pipe");
    outside();
    seen(fds[0].fd, "the state after poll");
    return r;
}

int __wrap___poll_chk(struct pollfd *fds, nfds_t n, int timeout, size_t len) {
    (void)len;
    return __wrap_poll(fds, n, timeout);
}

static bool asked(int kind, bool r) {
    calls[kind]++;
    expect(r == now.triggered, "whether the cancel object is triggered");
    outside();
    seen(-1, "the state after the cancel object was asked");
    return r;
}

bool __wrap_mp_cancel_test(struct mp_cancel *c) {
    bool r = __real_mp_cancel_test(c);
    return on && pthread_equal(pthread_self(), reader) ? asked(TEST, r) : r;
}

bool __wrap_mp_cancel_wait(struct mp_cancel *c, double timeout) {
    bool r = __real_mp_cancel_wait(c, timeout);
    return on && pthread_equal(pthread_self(), reader) ? asked(WAIT, r) : r;
}

int __wrap_mp_cancel_get_fd(struct mp_cancel *c) {
    int r = __real_mp_cancel_get_fd(c);
    if (on && pthread_equal(pthread_self(), reader)) {
        calls[GETFD]++;
        expect(r >= 0 && r == __real_mp_cancel_get_fd(c), "the cancel's descriptor is one");
        outside();
        seen(-1, "the state after the cancel's descriptor was asked for");
    }
    return r;
}

static void start(long size, int at, bool grows, bool triggers) {
    now.size = now.at = 0;
    now.triggered = false;
    made = logged = 0;
    event.at = at;
    event.grows = grows;
    event.triggers = triggers;
    grow(size);
}

/* Reads the stream at `url` to its end in pieces of at most `piece`. The
   bytes are those of the model, each once, in order. */
static void run(struct mpv_global *g, const char *url, int piece, int most) {
    unsigned char *buf = malloc(piece);
    cancel = mp_cancel_new(NULL);
    struct stream *s = stream_create(url, STREAM_READ | STREAM_ORIGIN_DIRECT, cancel, g);
    if (!s)
        exit(2);
    long got = 0;
    int r, tries = 0;
    on = true;
    while (tries++ < most && (r = stream_read_partial(s, buf, piece)) > 0) {
        expect(got + r <= now.size && !memcmp(buf, now.bytes + got, r), "the bytes the stream gives");
        got += r;
    }
    on = false;
    if (!event.at && tries <= most)
        expect(got == now.size, "the stream gives the whole file");
    free_stream(s);
    talloc_free(cancel);
    free(buf);
}

static void files(struct mpv_global *g) {
    static const long sizes[] = {0, 1, 1501, 4096, 65536, 131072, 131073, 1000003};
    static const int pieces[] = {1, 777, 4096, 131072, 1 << 20};
    for (size_t i = 0; i < sizeof sizes / sizeof *sizes; i++) {
        for (size_t k = 0; k < sizeof pieces / sizeof *pieces; k++) {
            if (truncate(name, 0))
                exit(2);
            start(sizes[i], 0, false, false);
            run(g, name, pieces[k], 4000);
        }
    }
    /* Bytes appended, or a cancel, while each of the first calls runs. */
    for (int at = 1; at <= 12; at++) {
        for (int k = 0; k < 2; k++) {
            if (truncate(name, 0))
                exit(2);
            start(k ? 300000 : 1501, at, k == 0, k == 1);
            run(g, name, 4096, 200);
        }
    }
}

static void pipes(struct mpv_global *g) {
    for (int at = 0; at <= 8; at++) {
        int p[2];
        if (pipe(p))
            exit(2);
        pipe_in = p[0];
        pipe_out = p[1];
        pipe_end_open = true;
        /* Six pieces wait in the pipe; what comes while call `at` runs is
           more bytes or a cancel; then the other end closes. */
        start(3000, at, at % 2, at % 2 == 0);
        char url[32];
        snprintf(url, sizeof url, "fd://%d", pipe_in);
        if (at == 0 || at > 6) {
            close(pipe_out);
            pipe_end_open = false;
            event.at = 0;
        }
        run(g, url, 500, at == 0 || at > 6 ? 20 : 5);
        if (pipe_end_open)
            close(pipe_out);
        close(pipe_in);
        pipe_in = -1;
    }
}

static void edges(void) {
    unsigned char buf[16];
    if (truncate(name, 0))
        exit(2);
    start(10, 0, false, false);
    cancel = mp_cancel_new(NULL);
    int fd = open(name, O_RDONLY);
    on = true;
    for (int i = 0; i < 8; i++) {
        expect(read(fd, buf, 0) == 0, "a read of no byte");
        expect(read(fd, buf, 3) == (i < 3 ? 3 : i == 3), "a read of 3 of 10 bytes");
    }
    on = false;
    static const int none[] = {-1, INT_MIN, INT_MAX};
    for (int i = 0; i < 3; i++) {
        struct stat64 st;
        memset(buf, 0xAA, sizeof buf);
        memset(&st, 0xAA, sizeof st);
        struct stat64 st0 = st;
        for (int k = 0; k < 2; k++) {
            expect(__real_read(none[i], buf, 3) == -1 && buf[0] == 0xAA, "a read of no descriptor");
            expect(__real_fstat64(none[i], &st) == -1 && !memcmp(&st, &st0, sizeof st), "fstat of none");
        }
    }
    close(fd);
    /* The cancel object, asked before and after. */
    on = true;
    expect(!mp_cancel_test(cancel) && !mp_cancel_wait(cancel, 0.2), "a new one is not triggered");
    int c = mp_cancel_get_fd(cancel);
    on = false;
    mp_cancel_trigger(cancel);
    now.triggered = true;
    on = true;
    expect(mp_cancel_test(cancel) && mp_cancel_wait(cancel, 0.2), "the same call, answered anew");
    expect(mp_cancel_get_fd(cancel) == c, "the descriptor stays");
    on = false;
    talloc_free(cancel);
}

int main(void) {
    mpv_handle *h = mpv_create();
    if (!h || mpv_set_option_string(h, "terminal", "no") < 0)
        return 2;
    struct stat st;
    int fd = mkstemp(name);
    if (fd < 0 || fstat(fd, &st))
        return 2;
    close(fd);
    file = st.st_ino;
    reader = pthread_self();
    files(mp_client_get_global(h));
    pipes(mp_client_get_global(h));
    edges();
    unlink(name);
    static const char *const kinds[] = {"read", "fstat", "poll", "mp_cancel_test", "mp_cancel_wait", "mp_cancel_get_fd"};
    for (int i = 0; i < 6; i++) {
        expect(calls[i] > 0, kinds[i]);
        printf("%s: %ld calls\n", kinds[i], calls[i]);
    }
    printf("world goes on: %ld checks, %ld differ; %ld reads repeat an earlier call and get another answer\n",
           checks, differ, repeats);
    return differ != 0;
}
