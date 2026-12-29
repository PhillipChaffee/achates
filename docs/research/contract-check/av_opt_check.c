/* The contracts `Equiv.Host.avOptGet`, `Equiv.Host.avOptSet` and
   `Equiv.Host.avFreeText` (equiv/Equiv/AvOpt.lean; src/equiv/links.rs and
   src/equiv/calleefn.rs, `av_opt_get`, `av_opt_set`, `av_free`), checked
   against the system's libavformat and libavutil.

   The contracts, in plain words, for an `AVIOContext` of a protocol and
   the flag AV_OPT_SEARCH_CHILDREN:
   - `av_opt_get (s, name, flag, &out)` returns 0 or more where the
     protocol has a text of that name, and then `out` is the start of a new
     allocation that holds the text and a NUL; or a negative number. It
     writes no other byte of the program's memory.
   - `av_opt_set (s, name, val, flag)` writes no byte of the program's
     memory.
   - `av_free (out)` gives back that one allocation, and writes no byte of
     the program's.
   The program's memory is what mpv's own code allocates, and here also the
   `AVIOContext`, whose members mpv's code reads. Its first member is
   `av_class`, which `read_icy` of stream_lavf.c looks at first.

   Their one caller in stream/ is `read_icy`, for the texts
   "icy_metadata_headers" and "icy_metadata_packet" of the http protocol.

   The check: 60 connections to a server of its own on the loopback, each
   with some ICY headers (none in every third) and a metadata packet of a
   random length. The client opens the address with avio_open2, reads past
   the packet, and calls the functions as `read_icy` does, and also asks
   for a name no protocol has. It compares each text with what the server
   sent, counts what each call allocates and frees (the program defines
   `free`, which libavutil's calls reach), and compares its own blocks and
   the context before and after.

   Build and run, from the achates repository:
     cc -std=c11 -O2 -D_GNU_SOURCE -rdynamic -o av_opt_check \
       docs/research/contract-check/av_opt_check.c -lavformat -lavutil -lpthread
     ./av_opt_check
   It exits with 0 when nothing differs. Built with -DPLANT=1, a planted
   bug, it asks without AV_OPT_SEARCH_CHILDREN; with -DPLANT=2 the text it
   gets is not a copy of its own (it reads the first one again); with
   -DPLANT=3 it stores the length in the program's memory. Each exits
   with 1.

   Run on 2026-12-27 with libavformat 60.16.100: 240 calls, 180 texts, 0
   differ; 180 differ with PLANT=1, 266 with PLANT=2, 180 with PLANT=3. */
#include <libavformat/avformat.h>
#include <libavutil/dict.h>
#include <libavutil/mem.h>
#include <libavutil/opt.h>

#include <arpa/inet.h>
#include <malloc.h>
#include <pthread.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

_Static_assert(offsetof(AVIOContext, av_class) == 0, "av_class is the first member");
_Static_assert(AV_OPT_SEARCH_CHILDREN == 1, "the flag is 1");

void __libc_free(void *ptr);
static __thread int counting, n_freed;
static __thread void *last_freed;

void free(void *ptr)
{
    if (counting && ptr) {
        n_freed++;
        last_freed = ptr;
    }
    __libc_free(ptr);
}

enum { CONNS = 60, METAINT = 64, BLOCKS = 16 };

static int listener;
static char sent_headers[CONNS][512], sent_packet[CONNS][4096];

/* One answer for each connection: the headers and one packet. */
static void *serve(void *arg)
{
    for (int c = 0; c < CONNS; c++) {
        int fd = accept(listener, NULL, NULL);
        char req[4096];
        ssize_t got = 0;
        while (got < (ssize_t)sizeof(req) - 1) {
            ssize_t r = read(fd, req + got, sizeof(req) - 1 - got);
            if (r <= 0)
                break;
            got += r;
            req[got] = 0;
            if (strstr(req, "\r\n\r\n"))
                break;
        }
        static char out[32768];
        size_t n = sprintf(out, "HTTP/1.0 200 OK\r\nContent-Type: audio/mpeg\r\n"
                                "icy-metaint: %d\r\n", METAINT);
        /* The protocol keeps each other ICY header as "name: value\n". */
        const char *h = sent_headers[c];
        while (*h) {
            const char *e = strchr(h, '\n');
            n += sprintf(out + n, "%.*s\r\n", (int)(e - h), h);
            h = e + 1;
        }
        n += sprintf(out + n, "\r\n");
        memset(out + n, 'x', METAINT);
        n += METAINT;
        size_t len = strlen(sent_packet[c]);
        size_t units = (len + 15) / 16;
        out[n++] = units;
        memset(out + n, 0, units * 16);
        memcpy(out + n, sent_packet[c], len);
        n += units * 16;
        memset(out + n, 'y', METAINT);
        n += METAINT;
        for (size_t at = 0; at < n;) {
            ssize_t w = write(fd, out + at, n - at);
            if (w <= 0)
                break;
            at += w;
        }
        shutdown(fd, SHUT_WR);
        while (read(fd, req, sizeof(req)) > 0)
            ;
        close(fd);
    }
    return arg;
}

/* The program's memory: blocks of its own and the context. */
static uint8_t *block[BLOCKS], *copy[BLOCKS];
static size_t size_of[BLOCKS];
static AVIOContext before;

static void snapshot(const AVIOContext *s)
{
    for (int i = 0; i < BLOCKS; i++)
        memcpy(copy[i], block[i], size_of[i]);
    memcpy(&before, s, sizeof(before));
}

static int stray(const AVIOContext *s)
{
    for (int i = 0; i < BLOCKS; i++)
        if (memcmp(copy[i], block[i], size_of[i]))
            return 1;
    return memcmp(&before, s, sizeof(before)) != 0;
}

static int own(const void *p)
{
    for (int i = 0; i < BLOCKS; i++)
        if ((const uint8_t *)p >= block[i] && (const uint8_t *)p < block[i] + size_of[i])
            return 1;
    return 0;
}

static int calls, texts, differ;
static void bad(const char *what, int c)
{
    if (differ++ < 5)
        printf("  connection %d: %s\n", c, what);
}

/* `av_opt_get` as `read_icy` calls it, and what the contract says of it:
   `want` is the text, or NULL for none. */
static char *get(AVIOContext *s, const char *name, const char *want, int c)
{
    char *out = NULL;
    int flag = AV_OPT_SEARCH_CHILDREN;
#if defined(PLANT) && PLANT == 1
    flag = 0;
#endif
    snapshot(s);
    int r = av_opt_get(s, name, flag, (uint8_t **)&out);
    calls++;
#if defined(PLANT) && PLANT == 2
    static char *first;
    if (first && out)
        out = first;
    else
        first = out;
#endif
#if defined(PLANT) && PLANT == 3
    if (out)
        block[0][0] ^= 1 + (strlen(out) & 1);
#endif
    if (stray(s))
        bad("av_opt_get wrote the program's memory", c);
    if (r < 0) {
        if (want)
            bad("no text where there is one", c);
        return NULL;
    }
    if (!want || !out) {
        bad("a text where there is none", c);
        return out;
    }
    texts++;
    if (strcmp(out, want))
        bad("another text", c);
    if (own(out) || malloc_usable_size(out) < strlen(want) + 1)
        bad("not an allocation of its own", c);
    return out;
}

int main(void)
{
    srand(1);
    for (int i = 0; i < BLOCKS; i++) {
        size_of[i] = 1 + rand() % 5000;
        block[i] = malloc(size_of[i]);
        copy[i] = malloc(size_of[i]);
        for (size_t j = 0; j < size_of[i]; j++)
            block[i][j] = rand();
    }
    for (int c = 0; c < CONNS; c++) {
        size_t n = 0;
        for (int k = c % 3; k > 0; k--)
            n += sprintf(sent_headers[c] + n, "icy-name%d: station %d\n", k, rand());
        int len = c % 5 ? 1 + rand() % 4000 : 0;
        for (int k = 0; k < len; k++)
            sent_packet[c][k] = 1 + rand() % 255;
    }

    listener = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in a = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    socklen_t al = sizeof(a);
    if (bind(listener, (struct sockaddr *)&a, sizeof(a)) || listen(listener, 4) ||
        getsockname(listener, (struct sockaddr *)&a, &al)) {
        perror("the server");
        return 2;
    }
    pthread_t t;
    pthread_create(&t, NULL, serve, NULL);
    unsetenv("http_proxy");
    char url[64];
    snprintf(url, sizeof(url), "http://127.0.0.1:%d/", ntohs(a.sin_port));

    for (int c = 0; c < CONNS; c++) {
        AVIOContext *s = NULL;
        AVDictionary *opts = NULL;
        av_dict_set(&opts, "icy", "1", 0);
        if (avio_open2(&s, url, AVIO_FLAG_READ, NULL, &opts) < 0 || !s || !s->av_class) {
            printf("cannot open the address\n");
            return 2;
        }
        av_dict_free(&opts);
        uint8_t data[METAINT + 8];
        avio_read(s, data, sizeof(data));

        char *h = get(s, "icy_metadata_headers", sent_headers[c], c);
        char *p = get(s, "icy_metadata_packet", sent_packet[c], c);
        get(s, "no_such_option", NULL, c);
        if (h && h == p)
            bad("one allocation for two texts", c);
        snapshot(s);
        av_opt_set(s, "icy_metadata_packet", "-", AV_OPT_SEARCH_CHILDREN);
        if (stray(s))
            bad("av_opt_set wrote the program's memory", c);
        char *q = get(s, "icy_metadata_packet", "-", c);
        if (q != p)
            av_free(q);
        char *each[] = {h, p};
        for (int k = 0; k < 2; k++) {
            snapshot(s);
            n_freed = 0;
            counting = 1;
#if defined(PLANT) && PLANT == 2
            if (0)
#endif
            av_free(each[k]);
            counting = 0;
            if (stray(s))
                bad("av_free wrote the program's memory", c);
#if !defined(PLANT) || PLANT != 2
            if (n_freed != (each[k] != NULL) || (n_freed && last_freed != each[k]))
                bad("av_free gave back something else", c);
#endif
        }
        avio_close(s);
    }
    pthread_join(t, NULL);
    printf("av_opt_get: %d calls, %d texts, %d differ\n", calls, texts, differ);
    return differ != 0;
}
