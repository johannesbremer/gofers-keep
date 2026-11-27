/* Work for the processor alone: N million rounds of a little arithmetic
 * (N is the first argument, 100 if there is none), and the result. */
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    long n = argc > 1 ? atol(argv[1]) : 100;
    unsigned long x = 1;
    for (long i = 0; i < n * 1000000; i++) x = x * 6364136223846793005UL + 1442695040888963407UL;
    printf("%lx\n", x);
    return 0;
}
