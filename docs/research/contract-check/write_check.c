/* What `write (fd, buf, len)` returns and touches (equiv/Equiv/Host.lean,
   `Equiv.Host.write`, the C side's part): -1 or a count from 0 to `len`; it
   reads no byte past the first `len` of the buffer, so the contract asks
   for those alone; and it writes none.

   The buffer ends where a page starts that may not be read, so that a read
   past `len` is an error (EFAULT). The calls write 0 bytes, 1, part of a
   pipe's room and all of it, more than there is room for, to a full pipe,
   to a pipe no one reads, to a file, past a limit on the file's size, to a
   descriptor open for reading only and to a closed one.

   A run with `-DPLANT` asks that a call writes all it was given or fails:
   it must fail, as a pipe with less room takes a part.

   Build and run:
     cc -std=c11 -O2 -o write_check write_check.c && ./write_check
     cc -std=c11 -O2 -DPLANT -o write_plant write_check.c && ! ./write_plant
   It prints, with Linux on x86-64, "14 calls, 5 errors, 2 in part, 0 against
   the contract", and with -DPLANT "14 calls, 5 errors, 2 in part, 2 against
   the contract" and exit status 1. */
#define _GNU_SOURCE
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <unistd.h>

static unsigned char *end; /* the first byte that may not be read */
static int calls, errors, parts, faults;

static void one(int fd, int len) {
    unsigned char *buf = end - len;
    memset(end - 200000, 0xAA, 200000);
    ssize_t r = write(fd, buf, (size_t)len);
    int ok = r >= -1 && r <= len;
    for (int i = 0; i < 200000; i++)
        ok = ok && end[i - 200000] == 0xAA;
#ifdef PLANT
    ok = ok && (r == -1 || r == len);
#endif
    calls++;
    errors += r == -1;
    parts += r >= 0 && r < len;
    faults += !ok;
}

int main(void) {
    long page = sysconf(_SC_PAGESIZE);
    long room = (200000 / page + 1) * page;
    unsigned char *all = mmap(NULL, room + page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (all == MAP_FAILED || mprotect(all + room, page, PROT_NONE))
        return 2;
    end = all + room;
    signal(SIGPIPE, SIG_IGN);
    signal(SIGXFSZ, SIG_IGN);

    int p[2];
    if (pipe2(p, O_NONBLOCK) || fcntl(p[1], F_SETPIPE_SZ, 65536) < 0)
        return 2;
    one(p[1], 0);
    one(p[1], 1);
    one(p[1], 5000);
    one(p[1], 100000); /* more than the room */
    one(p[1], 1);
    static char sink[70000];
    while (read(p[0], sink, sizeof sink) > 0)
        ;
    one(p[1], 65536);
    close(p[0]);
    one(p[1], 1); /* no one reads */

    char path[] = "/tmp/write_check_XXXXXX";
    int fd = mkstemp(path);
    if (fd < 0)
        return 2;
    one(fd, 0);
    one(fd, 1);
    one(fd, 32768);
    struct rlimit l = {40000, RLIM_INFINITY};
    if (setrlimit(RLIMIT_FSIZE, &l))
        return 2;
    one(fd, 32768); /* past the limit */
    int ro = open(path, O_RDONLY);
    one(ro, 5);
    one(ro, 0);
    close(ro);
    one(ro, 5);
    unlink(path);
    printf("%d calls, %d errors, %d in part, %d against the contract\n", calls, errors, parts, faults);
    if (!errors || !parts)
        return 2;
    return faults ? 1 : 0;
}
