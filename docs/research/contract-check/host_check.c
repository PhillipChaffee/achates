/* What the contracts with the port's outside world (equiv/Equiv/Host.lean)
   say of the C ABI, against glibc on x86-64: the `struct stat` that
   `fstat` fills (144 bytes, `st_mode` a 32-bit member at byte 24,
   `st_size` a 64-bit one at byte 48: `Equiv.Host.fstat`, and the reads
   the emitted `get_size` of stream_file.c makes), and the `whence`
   values the emitted `seek` and `open_f` pass (`lseekSet`, `lseekEnd`).
   It then runs each call the contracts cover on a file and a pipe and
   prints what it returns and which bytes of a guarded buffer it wrote.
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
     close: 0 */
#define _POSIX_C_SOURCE 200809L
#include <fcntl.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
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
    close(p[0]);
    close(p[1]);
    printf("close: %d\n", close(fd));
    unlink(path);
    return 0;
}
