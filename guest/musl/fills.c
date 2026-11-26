// Writes as many MiB as its first argument says into a pipe that nobody
// reads. Where the supervisor is the program's kernel, the pipe is memory
// that the supervisor keeps for the program, outside the program's own.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

int main(int argc, char **argv) {
    long want = argc > 1 ? atol(argv[1]) : 1;
    int ends[2];
    if (pipe(ends) != 0) {
        puts("no pipe");
        return 1;
    }
    static char piece[65536];
    memset(piece, 'p', sizeof piece);
    for (long i = 0; i < want * 16; i++) {
        if (write(ends[1], piece, sizeof piece) != (ssize_t)sizeof piece) {
            printf("the pipe took no more after %ld pieces\n", i);
            return 1;
        }
    }
    printf("wrote %ld MiB\n", want);
    return 0;
}
