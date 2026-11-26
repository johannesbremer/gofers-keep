// A file that is mapped into memory, in a directory that may be one of the
// host: what is written through the mapping is read from the file, what is
// written to the file is in the mapping, and another process that maps
// the file sees the same memory. The program stops at each step and waits
// for a line of input, so that whoever started it can look at the file
// from outside.
//
// The file is its first argument. It is made new, three pages long.
//
// With a second argument the program only writes "held" through a mapping
// and then waits for ever, without a sync: the change is in memory alone
// until someone else sees to it.
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

static void fail(const char *what) {
    printf("failed: %s\n", what);
    fflush(stdout);
    exit(1);
}

// Say where the program is, and wait for a line.
static void step(const char *name) {
    puts(name);
    fflush(stdout);
    char c;
    while (read(0, &c, 1) == 1 && c != '\n') {
    }
}

int main(int argc, char **argv) {
    if (argc < 2) fail("no file named");
    long page = sysconf(_SC_PAGESIZE);
    size_t size = 3 * (size_t)page;
    int fd = open(argv[1], O_RDWR | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) fail("open");
    char *filled = malloc(size);
    memset(filled, 'a', size);
    if (write(fd, filled, size) != (ssize_t)size) fail("write");

    char *map = mmap(0, size, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (map == MAP_FAILED) fail("mmap");
    if (memcmp(map, filled, size) != 0) fail("the mapping is not the file");

    if (argc > 2) {
        memcpy(map, "held", 4);
        puts("holding");
        fflush(stdout);
        for (;;) pause();
    }

    // Written through the mapping, read from the file.
    memcpy(map, "mapped", 6);
    map[page] = 'm';
    char got[8] = {0};
    if (pread(fd, got, 6, 0) != 6 || memcmp(got, "mapped", 6) != 0)
        fail("read does not see what was written through the mapping");
    // Written to the file, there in the mapping.
    if (pwrite(fd, "written", 7, 100) != 7) fail("pwrite");
    if (memcmp(map + 100, "written", 7) != 0)
        fail("the mapping does not see what was written to the file");

    // Another process, with a mapping of its own.
    pid_t child = fork();
    if (child < 0) fail("fork");
    if (child == 0) {
        int other = open(argv[1], O_RDWR);
        if (other < 0) fail("child: open");
        char *theirs = mmap(0, size, PROT_READ | PROT_WRITE, MAP_SHARED, other, 0);
        if (theirs == MAP_FAILED) fail("child: mmap");
        if (memcmp(theirs, "mapped", 6) != 0) fail("child: does not see the parent's change");
        memcpy(theirs + 200, "child!", 6);
        _exit(0);
    }
    int status;
    if (waitpid(child, &status, 0) != child || status != 0) fail("the child failed");
    if (memcmp(map + 200, "child!", 6) != 0) fail("the child's change is not in the mapping");

    if (msync(map, size, MS_SYNC) != 0) fail("msync");
    step("synced");

    // By now someone outside has written "HOST" at the start of the third
    // page, which nobody here has written to. A read gets it.
    if (pread(fd, got, 4, 2 * page) != 4) fail("pread");
    if (memcmp(got, "HOST", 4) != 0) fail("read does not see what was written outside");

    // More through the mapping, and no sync: it is written when the
    // mapping goes.
    memcpy(map + 300, "unmapped", 8);
    if (munmap(map, size) != 0) fail("munmap");
    close(fd);
    step("unmapped");

    // A new mapping, of what the file is now.
    fd = open(argv[1], O_RDONLY);
    if (fd < 0) fail("open again");
    map = mmap(0, size, PROT_READ, MAP_PRIVATE, fd, 0);
    if (map == MAP_FAILED) fail("mmap again");
    if (memcmp(map + 2 * page, "HOST", 4) != 0) fail("a new mapping is not what the file is now");
    if (memcmp(map + 300, "unmapped", 8) != 0) fail("a new mapping lost a change");

    // The file gets shorter: its pages behind the new end are gone.
    int again = open(argv[1], O_RDWR);
    if (again < 0 || ftruncate(again, page) != 0) fail("ftruncate");
    if (lseek(again, 0, SEEK_END) != page) fail("the file is not as long as it was made");
    puts("done");
    return 0;
}
