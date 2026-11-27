/* Exclusive loads and stores of pairs (ldxp, stxp): a counter of 128 bits
 * that threads add to, and a store that has no open pair and so does not
 * go through. */
#include <pthread.h>
#include <stdio.h>

static unsigned long pair[2] __attribute__((aligned(16)));

/* pair += 1 as one number of 128 bits, with ldaxp and stlxp. */
static void add_one(void) {
    unsigned long lo, hi;
    unsigned int failed;
    do {
        __asm__ volatile("ldaxp %0, %1, [%3]\n"
                         "adds %0, %0, #1\n"
                         "adc %1, %1, xzr\n"
                         "stlxp %w2, %0, %1, [%3]\n"
                         : "=&r"(lo), "=&r"(hi), "=&r"(failed)
                         : "r"(pair)
                         : "memory", "cc");
    } while (failed);
}

static void *work(void *arg) {
    (void)arg;
    for (int i = 0; i < 20000; i++) add_one();
    return 0;
}

int main(void) {
    pair[0] = ~0UL - 1000;
    pair[1] = 7;
    pthread_t t[4];
    for (int i = 0; i < 4; i++) pthread_create(&t[i], 0, work, 0);
    for (int i = 0; i < 4; i++) pthread_join(t[i], 0);
    /* No pair is open after clrex: the store does not go through. */
    unsigned int failed;
    unsigned long a = 1, b = 2;
    __asm__ volatile("clrex\n"
                     "stxp %w0, %1, %2, [%3]\n"
                     : "=&r"(failed)
                     : "r"(a), "r"(b), "r"(pair)
                     : "memory");
    printf("pairs: %lx %lx, a store without a pair %s\n", pair[1], pair[0],
           failed ? "failed" : "went through");
    return 0;
}
