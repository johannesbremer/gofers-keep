// Takes as many MiB of memory as its first argument says, in pieces of
// 1 MiB, writes to every page of them, and says so. With a second argument
// it then waits for a line of input before it ends.
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

int main(int argc, char **argv) {
    long want = argc > 1 ? atol(argv[1]) : 1;
    for (long i = 0; i < want; i++) {
        char *p = mmap(0, 1 << 20, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (p == MAP_FAILED) {
            printf("no more memory after %ld MiB\n", i);
            return 1;
        }
        for (long at = 0; at < 1 << 20; at += 4096) p[at] = 1;
    }
    printf("ate %ld MiB\n", want);
    fflush(stdout);
    if (argc > 2) {
        char c;
        while (read(0, &c, 1) == 1 && c != '\n') {
        }
    }
    return 0;
}
