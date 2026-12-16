/* After a fork the parent and the child share their pages until one of
 * them writes. Here the first write to such a page is by an atomic
 * instruction of ARMv8.1 that also says an order (acquire and release),
 * as the C libraries' and compilers' helpers use them where the CPU has
 * them: it loads and stores in one, and the page has to become the
 * process's own. Each instruction has a page for itself. */
#include <stdio.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

/* Each piece of inline assembly is assembled by itself. */
#define LSE ".arch_extension lse\n"

static unsigned long *pages[6];

static void all(const char *who) {
    unsigned long one = 1, added;
    __asm__ volatile(LSE "ldaddal %1, %0, [%2]" : "=&r"(added) : "r"(one), "r"(pages[0]) : "memory");
    unsigned long seen = 11, next = 110;
    __asm__ volatile(LSE "casal %0, %2, [%1]" : "+r"(seen) : "r"(pages[1]), "r"(next) : "memory");
    unsigned long in = 120, out;
    __asm__ volatile(LSE "swpal %1, %0, [%2]" : "=&r"(out) : "r"(in), "r"(pages[2]) : "memory");
    unsigned int bits = 0xF0, had;
    __asm__ volatile(LSE "ldsetalb %w1, %w0, [%2]" : "=&r"(had) : "r"(bits), "r"(pages[3]) : "memory");
    /* The greater of two, which is emulated. */
    unsigned long much = 1000, was;
    __asm__ volatile(LSE "ldumaxal %1, %0, [%2]" : "=&r"(was) : "r"(much), "r"(pages[4]) : "memory");
    /* A pair, in the registers the instruction wants. */
    register unsigned long x0 __asm__("x0") = 15, x1 __asm__("x1") = 16;
    register unsigned long x2 __asm__("x2") = 150, x3 __asm__("x3") = 160;
    __asm__ volatile(LSE "caspal x0, x1, x2, x3, [%4]"
                     : "+r"(x0), "+r"(x1)
                     : "r"(x2), "r"(x3), "r"(pages[5])
                     : "memory");
    unsigned long low = x0, high = x1;
    printf("%s: %lu %lu, %lu %lu, %lu %lu, %x %lx, %lu %lu, %lu %lu %lu %lu\n", who, added, pages[0][0],
           seen, pages[1][0], out, pages[2][0], had, pages[3][0], was, pages[4][0], low, high,
           pages[5][0], pages[5][1]);
    fflush(stdout);
}

int main(void) {
    long size = sysconf(_SC_PAGESIZE);
    for (int i = 0; i < 6; i++) {
        pages[i] = mmap(0, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (pages[i] == MAP_FAILED) return 1;
        /* Its own for now. */
        pages[i][0] = 10 + i;
        pages[i][1] = 11 + i;
    }
    pid_t child = fork();
    if (child < 0) return 2;
    if (child == 0) {
        all("the child");
        return 0;
    }
    int status;
    if (waitpid(child, &status, 0) != child || status != 0) return 3;
    /* The child's writes were to its own pages. */
    all("the parent");
    return 0;
}
