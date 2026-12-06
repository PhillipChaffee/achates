/* The contracts `Equiv.Host.stat` and `Equiv.Host.mkdir`
   (equiv/Equiv/Host.lean) against glibc on x86-64. The port of misc/
   reaches both through its outside world (rmpv crates/misc/src/real/os.rs,
   which calls them through the nix crate: `stat` gives back `st_mode`,
   `st_dev` and `st_ino`, and `mkdir` passes the mode with only its low 12
   bits, `Mode::from_bits_truncate`).
   `stat (path, st)`: on 11 paths (a file, a directory, `/`, `.`, a
   missing path, the empty string, a symbolic link to the directory, a
   dangling one, a path through a file, a file with a trailing `/`, and a
   name of 5000 bytes), the check calls stat into a `struct stat` in the
   middle of a buffer of 0xAA. It counts a case as differing where the
   result is neither 0 nor -1, where stat wrote a byte outside the 144
   bytes, or where, on success, the bytes the contract reads (`st_dev`,
   64 bits at byte 0; `st_ino`, 64 bits at byte 8; `st_mode`, 32 bits at
   byte 24) differ from the members the port reads from its own call.
   `mkdir (path, mode)`: on 7 cases (a new directory, one that exists, a
   missing parent, the empty string, a path through a file, the mode 01777
   and the mode 0xffff0755) the check runs glibc's mkdir in one fresh
   directory and the port's in another, under `umask (0)`. It counts a
   case as differing where the results differ, where the modes the two
   made differ, or where mkdir changed a byte of the path it was handed.
   Build and run:
     cc -std=c11 -O2 -fno-builtin -o path_check path_check.c
     ./path_check
   It prints, with glibc 2.39 (Ubuntu 2.39-0ubuntu8.12) on x86-64:
     struct stat: 144 bytes, st_dev at 0 (8 bytes), st_ino at 8 (8 bytes), st_mode at 24 (4 bytes)
     stat: 11 cases, 5 succeed, 0 differ
     mkdir: 7 cases, 3 succeed, 0 differ
   Built with -DPLANT, the contract reads `st_mode` at byte 16 (that is
   `st_nlink`) and the port keeps only the low 9 bits of the mode, two
   planted bugs: the 5 stat cases that succeed and the 2 mkdir cases with
   bits above 0777 differ. */
#define _GNU_SOURCE
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#ifdef PLANT
#define MODE_AT 16
#define PORT_MODE_BITS 0777u
#else
#define MODE_AT 24
#define PORT_MODE_BITS 07777u
#endif

/* Whether only bytes inside [from, from + n) of a 0xAA buffer changed. */
static int only_inside(const unsigned char *b, size_t size, size_t from, size_t n) {
    for (size_t i = 0; i < size; i++)
        if ((i < from || i >= from + n) && b[i] != 0xAA)
            return 0;
    return 1;
}

static long stat_differ, stat_ok;

static void check_stat(const char *path) {
    unsigned char guard[64 + sizeof(struct stat)];
    memset(guard, 0xAA, sizeof guard);
    int r = stat(path, (struct stat *)(guard + 32));
    int bad = (r != 0 && r != -1) || !only_inside(guard, sizeof guard, 32, 144);
    /* The port's world: its own call, reading the members by name. */
    struct stat port;
    int pr = stat(path, &port);
    bad |= (r == 0) != (pr == 0);
    if (r == 0 && pr == 0) {
        uint64_t dev, ino;
        uint32_t mode;
        memcpy(&dev, guard + 32 + 0, 8);
        memcpy(&ino, guard + 32 + 8, 8);
        memcpy(&mode, guard + 32 + MODE_AT, 4);
        bad |= dev != (uint64_t)port.st_dev || ino != (uint64_t)port.st_ino ||
               mode != (uint32_t)port.st_mode;
        stat_ok++;
    }
    if (bad) {
        printf("  stat differs: \"%.40s\"\n", path);
        stat_differ++;
    }
}

static long mkdir_differ, mkdir_ok;

/* `path` under each of two fresh directories: glibc's mkdir in one, the
   port's in the other, after `setup` made the same files in both. */
static void check_mkdir(const char *path, unsigned mode, int setup) {
    static int n;
    char base[2][64], full[2][128], before[128];
    int r[2];
    mode_t made[2] = {0, 0};
    for (int k = 0; k < 2; k++) {
        snprintf(base[k], sizeof base[k], "/tmp/path_check_%d_%d_%d", (int)getpid(), n, k);
        if (mkdir(base[k], 0700) != 0)
            exit(1);
        if (setup == 1) { /* the directory exists already */
            snprintf(full[k], sizeof full[k], "%s/d", base[k]);
            mkdir(full[k], 0700);
        } else if (setup == 2) { /* a file where a directory is expected */
            snprintf(full[k], sizeof full[k], "%s/f", base[k]);
            fclose(fopen(full[k], "w"));
        }
        if (path[0])
            snprintf(full[k], sizeof full[k], "%s/%s", base[k], path);
        else
            full[k][0] = 0;
        strcpy(before, full[k]);
        r[k] = k == 0 ? mkdir(full[k], mode) : (mkdir(full[k], mode & PORT_MODE_BITS) == 0 ? 0 : -1);
        if (strcmp(before, full[k]) != 0)
            r[k] = 99;
        struct stat st;
        if (r[k] == 0 && stat(full[k], &st) == 0)
            made[k] = st.st_mode;
    }
    n++;
    if (r[0] == 0)
        mkdir_ok++;
    if (r[0] != r[1] || made[0] != made[1] || (r[0] != 0 && r[0] != -1)) {
        printf("  mkdir differs: \"%s\" %o: glibc %d (%o), port %d (%o)\n", path, mode, r[0],
               (unsigned)made[0], r[1], (unsigned)made[1]);
        mkdir_differ++;
    }
}

int main(void) {
    printf("struct stat: %zu bytes, st_dev at %zu (%zu bytes), st_ino at %zu (%zu bytes), "
           "st_mode at %zu (%zu bytes)\n",
           sizeof(struct stat), offsetof(struct stat, st_dev),
           sizeof(((struct stat *)0)->st_dev), offsetof(struct stat, st_ino),
           sizeof(((struct stat *)0)->st_ino), offsetof(struct stat, st_mode),
           sizeof(((struct stat *)0)->st_mode));

    char dir[] = "/tmp/path_check_XXXXXX";
    if (!mkdtemp(dir))
        return 1;
    char file[64], link[64], dangling[64], through[80], slash[80];
    snprintf(file, sizeof file, "%s/file", dir);
    snprintf(link, sizeof link, "%s/link", dir);
    snprintf(dangling, sizeof dangling, "%s/dangling", dir);
    snprintf(through, sizeof through, "%s/x", file);
    snprintf(slash, sizeof slash, "%s/", file);
    fclose(fopen(file, "w"));
    if (symlink(dir, link) != 0 || symlink("/nonexistent/path_check", dangling) != 0)
        return 1;
    static char longname[5001];
    memset(longname, 'a', 5000);
    const char *paths[] = {file, dir, "/", ".", "/nonexistent/path_check", "", link,
                           dangling, through, slash, longname};
    for (size_t i = 0; i < sizeof paths / sizeof paths[0]; i++)
        check_stat(paths[i]);
    printf("stat: %zu cases, %ld succeed, %ld differ\n", sizeof paths / sizeof paths[0], stat_ok,
           stat_differ);

    umask(0);
    check_mkdir("new", 0777, 0);
    check_mkdir("d", 0777, 1);
    check_mkdir("missing/new", 0777, 0);
    check_mkdir("", 0777, 0);
    check_mkdir("f/new", 0777, 2);
    check_mkdir("sticky", 01777, 0);
    check_mkdir("high", 0xffff0755u, 0);
    printf("mkdir: 7 cases, %ld succeed, %ld differ\n", mkdir_ok, mkdir_differ);
    return 0;
}
