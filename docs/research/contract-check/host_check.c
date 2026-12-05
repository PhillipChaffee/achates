/* What the contracts with the port's outside world (equiv/Equiv/Host.lean)
   say of the C ABI, against glibc on x86-64: the `struct stat` that
   `fstat` fills (144 bytes, `st_mode` a 32-bit member at byte 24,
   `st_size` a 64-bit one at byte 48: `Equiv.Host.fstat`, and the reads
   the emitted `get_size` of stream_file.c makes), and the `whence`
   values the emitted `seek` and `open_f` pass (`lseekSet`, `lseekEnd`),
   the `struct statfs` that `fstatfs` fills (120 bytes, `f_type` a 64-bit
   member at byte 0: `fstatfs`), the two `struct pollfd` of
   stream_file.c's `fill_buffer` (8 bytes each, `revents` 16 bits at byte
   6, `POLLIN` 1: `poll`) and the bits of its `RETRY_TIMEOUT`, 0.2
   (`cancelWait`). It then runs each call the contracts cover on a file
   and a pipe and prints what it returns and which bytes of a guarded
   buffer it wrote.
   Build and run:
     cc -std=c11 -O2 -o host_check host_check.c && ./host_check
   It prints, with glibc 2.39 on x86-64:
     struct stat: 144 bytes, st_mode at 24 (4 bytes), st_size at 48 (8 bytes)
     SEEK_SET 0, SEEK_END 2
     fstat file: 0, wrote only the struct: yes, st_size 5
     fstat closed fd: -1
     read 3 of 5: 3, wrote only the 3 bytes asked for: yes
     read at end: 0
     write 2: 2, the buffer unchanged: yes
     lseek SEEK_SET 1: 1
     lseek 0 SEEK_END: 5
     lseek on a pipe: -1
     struct statfs: 120 bytes, f_type at 0 (8 bytes)
     fstatfs file: 0, wrote only the struct: yes
     fstatfs closed fd: -1
     struct pollfd: 8 bytes, events at 4, revents at 6 (2 bytes), POLLIN 1
     poll 1 entry: fds[1] unchanged: yes
     poll 2 entries, pipe empty: wrote only the revents: yes, fds[1].revents POLLIN 0
     poll 2 entries, pipe readable: wrote only the revents: yes, fds[1].revents POLLIN 1
     0.2 as a double: 0x3fc999999999999a
     close: 0 */
#define _GNU_SOURCE
#include <fcntl.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <poll.h>
#include <stdint.h>
#include <sys/stat.h>
#include <sys/vfs.h>
#include <unistd.h>

/* `n` bytes in the middle of a buffer of 0xAA: whether only bytes inside
   [from, from + n) changed. */
static int only_inside(const unsigned char *b, size_t size, size_t from, size_t n) {
    for (size_t i = 0; i < size; i++)
        if ((i < from || i >= from + n) && b[i] != 0xAA)
            return 0;
    return 1;
}

int main(void) {
    printf("struct stat: %zu bytes, st_mode at %zu (%zu bytes), st_size at %zu (%zu bytes)\n",
           sizeof(struct stat), offsetof(struct stat, st_mode), sizeof(((struct stat *)0)->st_mode),
           offsetof(struct stat, st_size), sizeof(((struct stat *)0)->st_size));
    printf("SEEK_SET %d, SEEK_END %d\n", SEEK_SET, SEEK_END);

    char path[] = "/tmp/host_check_XXXXXX";
    int fd = mkstemp(path);
    if (fd < 0 || write(fd, "hello", 5) != 5)
        return 1;
    lseek(fd, 0, SEEK_SET);

    unsigned char guard[64 + sizeof(struct stat)];
    memset(guard, 0xAA, sizeof guard);
    struct stat *st = (struct stat *)(guard + 32);
    int r = fstat(fd, st);
    printf("fstat file: %d, wrote only the struct: %s, st_size %lld\n", r,
           only_inside(guard, sizeof guard, 32, sizeof(struct stat)) ? "yes" : "no",
           (long long)st->st_size);
    int closed = dup(fd);
    close(closed);
    printf("fstat closed fd: %d\n", fstat(closed, st));
    struct statfs closed_fs;
    int closed_statfs = fstatfs(closed, &closed_fs); /* printed below, before pipe() reuses it */

    unsigned char buf[16];
    memset(buf, 0xAA, sizeof buf);
    ssize_t n = read(fd, buf + 4, 3);
    printf("read 3 of 5: %zd, wrote only the 3 bytes asked for: %s\n", n,
           only_inside(buf, sizeof buf, 4, 3) ? "yes" : "no");
    lseek(fd, 0, SEEK_END);
    printf("read at end: %zd\n", read(fd, buf + 4, 3));

    unsigned char out[8];
    memset(out, 0xAA, sizeof out);
    ssize_t w = write(fd, out, 2);
    printf("write 2: %zd, the buffer unchanged: %s\n", w,
           only_inside(out, sizeof out, 0, 0) ? "yes" : "no");
    if (ftruncate(fd, 5) != 0)
        return 1;

    printf("lseek SEEK_SET 1: %lld\n", (long long)lseek(fd, 1, SEEK_SET));
    printf("lseek 0 SEEK_END: %lld\n", (long long)lseek(fd, 0, SEEK_END));
    int p[2];
    if (pipe(p) != 0)
        return 1;
    printf("lseek on a pipe: %lld\n", (long long)lseek(p[0], 0, SEEK_SET));

    printf("struct statfs: %zu bytes, f_type at %zu (%zu bytes)\n", sizeof(struct statfs),
           offsetof(struct statfs, f_type), sizeof(((struct statfs *)0)->f_type));
    unsigned char sguard[64 + sizeof(struct statfs)];
    memset(sguard, 0xAA, sizeof sguard);
    struct statfs *fs = (struct statfs *)(sguard + 32);
    r = fstatfs(fd, fs);
    printf("fstatfs file: %d, wrote only the struct: %s\n", r,
           only_inside(sguard, sizeof sguard, 32, sizeof(struct statfs)) ? "yes" : "no");
    printf("fstatfs closed fd: %d\n", closed_statfs);

    printf("struct pollfd: %zu bytes, events at %zu, revents at %zu (%zu bytes), POLLIN %d\n",
           sizeof(struct pollfd), offsetof(struct pollfd, events),
           offsetof(struct pollfd, revents), sizeof(((struct pollfd *)0)->revents), POLLIN);
    /* As fill_buffer fills them: the file, then the cancel pipe. */
    unsigned char pguard[64];
    struct pollfd *fds = (struct pollfd *)(pguard + 16);
    struct pollfd want[2] = {{.fd = fd, .events = POLLIN}, {.fd = p[0], .events = POLLIN}};
    memset(pguard, 0xAA, sizeof pguard);
    memcpy(fds, want, sizeof want);
    poll(fds, 1, -1);
    printf("poll 1 entry: fds[1] unchanged: %s\n",
           memcmp(&fds[1], &want[1], sizeof want[1]) == 0 ? "yes" : "no");
    for (int full = 0; full < 2; full++) {
        if (full && write(p[1], "x", 1) != 1)
            return 1;
        memset(pguard, 0xAA, sizeof pguard);
        memcpy(fds, want, sizeof want);
        poll(fds, 2, -1);
        struct pollfd seen[2];
        memcpy(seen, fds, sizeof seen);
        seen[0].revents = 0;
        seen[1].revents = 0;
        int only = memcmp(seen, want, sizeof want) == 0 && only_inside(pguard, 16, 0, 0) &&
                   only_inside(pguard + 32, 32, 0, 0);
        printf("poll 2 entries, pipe %s: wrote only the revents: %s, fds[1].revents POLLIN %d\n",
               full ? "readable" : "empty", only ? "yes" : "no", (fds[1].revents & POLLIN) != 0);
    }

    double timeout = 0.2;
    uint64_t bits;
    memcpy(&bits, &timeout, sizeof bits);
    printf("0.2 as a double: 0x%016llx\n", (unsigned long long)bits);
    close(p[0]);
    close(p[1]);
    printf("close: %d\n", close(fd));
    unlink(path);
    return 0;
}
