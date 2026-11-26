// Memory that a program says it does not need any more (madvise with
// MADV_DONTNEED) reads as zeros afterwards, as Linux promises: memory from
// mmap and memory from brk. What is beside it stays as it is.
#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

static int all(const unsigned char *p, size_t n, unsigned char v) {
    for (size_t i = 0; i < n; i++)
        if (p[i] != v) return 0;
    return 1;
}

int main(void) {
    size_t page = 65536;
    unsigned char *m = mmap(0, 4 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) return 1;
    memset(m, 0xAA, 4 * page);
    if (madvise(m + page, 2 * page, MADV_DONTNEED) != 0) return 2;
    printf("mmap: %d %d %d\n", all(m, page, 0xAA), all(m + page, 2 * page, 0), all(m + 3 * page, page, 0xAA));
    // It is memory again: written and read.
    memset(m + page, 0x55, 2 * page);
    printf("again: %d\n", all(m + page, 2 * page, 0x55));

    // The C library does not move the break for a program: ask the system.
    unsigned char *b = (unsigned char *)syscall(SYS_brk, 0);
    b += (page - (size_t)b % page) % page;
    if ((unsigned char *)syscall(SYS_brk, b + 3 * page) != b + 3 * page) return 3;
    memset(b, 0xBB, 3 * page);
    if (madvise(b + page, page, MADV_DONTNEED) != 0) return 4;
    printf("brk: %d %d %d\n", all(b, page, 0xBB), all(b + page, page, 0), all(b + 2 * page, page, 0xBB));
    return 0;
}
