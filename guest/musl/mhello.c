// A C program with a C library: musl, linked statically.
#include <stdio.h>

int main(int argc, char **argv) {
    printf("Hello from musl! %d argument(s), the first is \"%s\".\n", argc, argv[0]);
    return 0;
}
