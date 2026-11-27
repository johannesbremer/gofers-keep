/* The atomic instructions of ARMv8.1: compare-and-swap, the read-modify-
 * write operations and swap, in four sizes, from several threads. The
 * program builds for ARMv8.1 and uses them directly. */
#include <pthread.h>
#include <stdio.h>

/* Each piece of inline assembly is assembled by itself. */
#define LSE ".arch_extension lse\n"

static unsigned long counter, bits;
static unsigned int word;
static unsigned short half;
static unsigned char byte;

static void *work(void *arg) {
    (void)arg;
    for (int i = 0; i < 10000; i++) {
        unsigned long one = 1, old;
        __asm__ volatile(LSE "ldaddal %1, %0, [%2]" : "=r"(old) : "r"(one), "r"(&counter) : "memory");
        unsigned int w1 = 3, wold;
        __asm__ volatile(LSE "ldadd %w1, %w0, [%2]" : "=r"(wold) : "r"(w1), "r"(&word) : "memory");
        unsigned short h1 = 1, hold;
        __asm__ volatile(LSE "ldaddh %w1, %w0, [%2]" : "=r"(hold) : "r"(h1), "r"(&half) : "memory");
        /* A byte that counts up by compare-and-swap, as a lock-free loop. */
        unsigned int expect, seen;
        do {
            expect = byte;
            seen = expect;
            unsigned int next = (expect + 1) & 0xff;
            __asm__ volatile(LSE "casalb %w0, %w2, [%1]" : "+r"(seen) : "r"(&byte), "r"(next) : "memory");
        } while (seen != expect);
    }
    return 0;
}

int main(void) {
    pthread_t t[4];
    for (int i = 0; i < 4; i++) pthread_create(&t[i], 0, work, 0);
    for (int i = 0; i < 4; i++) pthread_join(t[i], 0);
    /* set, clr, eor and swp give what was there. */
    unsigned long m = 0xF0, r1, r2, r3, r4, x = 0x0F, y = 0xFF, z = 0xAB;
    bits = 0x100;
    __asm__ volatile(LSE "ldset %4, %0, [%8]\n"
                     "ldclr %5, %1, [%8]\n"
                     "ldeor %6, %2, [%8]\n"
                     "swpal %7, %3, [%8]\n"
                     : "=&r"(r1), "=&r"(r2), "=&r"(r3), "=&r"(r4)
                     : "r"(m), "r"(x), "r"(y), "r"(z), "r"(&bits)
                     : "memory");
    /* A cas that does not match leaves memory alone and says what is there. */
    unsigned long seen = 5, other = 9;
    __asm__ volatile(LSE "casa %0, %2, [%1]" : "+r"(seen) : "r"(&counter), "r"(other) : "memory");
    printf("atomics: %lu %u %u %u; %lx %lx %lx %lx %lx; %lu\n", counter, word, half, byte, r1, r2, r3,
           r4, bits, seen);
    return 0;
}
