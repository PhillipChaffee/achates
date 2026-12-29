/* The one setting of mpv's under which an `open` does not end, against mpv's
   compiled C (libmpv.a of rmpv's formal/.mpv-build).

   stream_lavf.c's open_f reads the cookies file while it opens a stream
   (mp_setup_av_network_options, cookies_lavf, load_cookies_from,
   stream_read_file2). Where the option `cookies` is on and the URL of
   `cookies-file` leads to stream_lavf.c again, that read opens a stream by
   open_f, which reads the cookies file, and so on: mpv never comes back,
   and its stack overflows after some 9,800 nested reads.

   So a theorem that says of an `open` that its run ends is false of mpv
   there. The theorems of the functions that open a stream
   (equiv/stream/StreamEquiv/OpAll.lean) take that the C run ends (`Ends`).
   This check shows which settings that leaves out: the ones where the file
   leads to stream_lavf.c, by itself or behind slice:// or aes-ctr://, and
   none with a local file or with the option off.

   The check opens an address where nothing listens and wraps
   stream_read_file2 at link time. It counts how many reads of the cookies
   file are inside one another, and lets the read at depth CAP fail in the
   place of the stream open, so that the stack does not overflow.

   Build and run (the include and library flags of the mpv build):
     B=/home/user/rmpv/formal/.mpv-build
     cc -std=gnu11 -O1 @$B/harness.rsp -o cookies_loop_check \
        cookies_loop_check.c $B/libmpv.a @$B/harness-link.rsp \
        -Wl,--wrap=stream_read_file2
     ./cookies_loop_check
   It prints, and exits 0:
     local file: 1 reads inside one another
     network URL: 40 reads inside one another, no end
     slice:// of a network URL: 40 reads inside one another, no end
     aes-ctr:// of a network URL: 40 reads inside one another, no end
     network URL, cookies off: 0 reads inside one another
     cookies loop: 5 settings, 0 differ
   Built with -DPLANT it asks that every setting ends: 3 of 5 differ, and it
   exits 1. */
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "misc/bstr.h"
#include "mpv/client.h"

#define CAP 40

struct mpv_global;
bstr __real_stream_read_file2(const char *file, void *ctx, int flags, struct mpv_global *g, int max);
bstr __wrap_stream_read_file2(const char *file, void *ctx, int flags, struct mpv_global *g, int max);

static const char *cookies_file = "";
static int depth, most;

bstr __wrap_stream_read_file2(const char *file, void *ctx, int flags, struct mpv_global *g, int max) {
    if (strcmp(file, cookies_file))
        return __real_stream_read_file2(file, ctx, flags, g, max);
    depth++;
    if (depth > most)
        most = depth;
    bstr r = {0};
    if (depth < CAP)
        r = __real_stream_read_file2(file, ctx, flags, g, max);
    depth--;
    return r;
}

static int settings, differ;

static void set(mpv_handle *c, const char *name, const char *value) {
    if (mpv_set_option_string(c, name, value) < 0) {
        printf("mpv has no option %s=%s\n", name, value);
        exit(2);
    }
}

static void check(const char *what, const char *cookies, const char *file, int reads) {
    depth = most = 0;
    cookies_file = file;
    mpv_handle *c = mpv_create();
    if (!c)
        exit(2);
    set(c, "config", "no");
    set(c, "vo", "null");
    set(c, "ao", "null");
    set(c, "cookies", cookies);
    set(c, "cookies-file", file);
    if (mpv_initialize(c) < 0)
        exit(2);
    const char *cmd[] = {"loadfile", "http://127.0.0.1:1/a.mkv", NULL};
    if (mpv_command(c, cmd) < 0)
        exit(2);
    for (;;) {
        mpv_event *e = mpv_wait_event(c, 60);
        if (e->event_id == MPV_EVENT_END_FILE)
            break;
        if (e->event_id == MPV_EVENT_NONE) {
            printf("no end of the file in 60 seconds\n");
            exit(2);
        }
    }
    mpv_terminate_destroy(c);
    settings++;
    differ += most != reads;
    printf("%s: %d reads inside one another%s\n", what, most, most == CAP ? ", no end" : "");
}

int main(void) {
    char local[] = "/tmp/cookies_loop_check.XXXXXX";
    int fd = mkstemp(local);
    if (fd < 0 || write(fd, "# none\n", 7) != 7)
        return 2;
    close(fd);
    /* A cipher whose 16 bytes are 0, from 16 bytes that are 0. */
    char aes[120];
    snprintf(aes, sizeof(aes), "aes-ctr://%032d:%032d@http://127.0.0.1:1/c.txt", 0, 0);
#ifdef PLANT
    int endless = 1;
#else
    int endless = CAP;
#endif
    check("local file", "yes", local, 1);
    check("network URL", "yes", "http://127.0.0.1:1/c.txt", endless);
    check("slice:// of a network URL", "yes", "slice://0-100@http://127.0.0.1:1/c.txt", endless);
    check("aes-ctr:// of a network URL", "yes", aes, endless);
    check("network URL, cookies off", "no", "http://127.0.0.1:1/c.txt", 0);
    unlink(local);
    printf("cookies loop: %d settings, %d differ\n", settings, differ);
    return differ != 0;
}
