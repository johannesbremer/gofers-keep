// Memory without an address (`memfd_create`), mapped more than once: the
// same bytes are at every place it is mapped, and a mapping that is
// read-only faults on a store.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

static long page;
static volatile int faults;

// Makes the page of the fault writable. The store then runs again.
static void on_fault(int sig, siginfo_t *info, void *context) {
    (void)sig;
    (void)context;
    faults++;
    char *at = (char *)((uintptr_t)info->si_addr & ~(page - 1));
    if (faults > 1 || mprotect(at, page, PROT_READ | PROT_WRITE) != 0)
        _exit(3);
}

int main(void) {
    page = sysconf(_SC_PAGESIZE);
    int fd = memfd_create("memory", 0);
    if (fd < 0 || ftruncate(fd, 4 * page) != 0) {
        printf("no memory object: %s\n", strerror(errno));
        return 1;
    }
    // Pages 1 and 2 of it, twice: to write, and to read only.
    char *a = mmap(0, 2 * page, PROT_READ | PROT_WRITE, MAP_SHARED, fd, page);
    char *b = mmap(0, 2 * page, PROT_READ, MAP_SHARED, fd, page);
    // Page 2 a third time.
    char *c = mmap(0, page, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 2 * page);
    if (a == MAP_FAILED || b == MAP_FAILED || c == MAP_FAILED || a == b) {
        printf("not mapped: %s\n", strerror(errno));
        return 1;
    }
    strcpy(a + 5, "written at the first place");
    printf("at the second place: %s\n", b + 5);
    strcpy(c + 9, "written at the third place");
    printf("at the first and the second place: %s, %s\n", a + page + 9, b + page + 9);

    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_flags = SA_SIGINFO;
    sa.sa_sigaction = on_fault;
    sigaction(SIGSEGV, &sa, 0);
    *(volatile char *)(b + 100) = 'x';
    printf("a store to the read-only place: %d fault, then at the first place: %c\n", faults,
           a[100]);

    // Memory of the program's own over a part of it is not the object's.
    char *d = mmap(a, page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
    d[5] = 'p';
    printf("after plain memory was put at the first place: %s\n", b + 5);
    // Without the first place the bytes are still there.
    munmap(a, 2 * page);
    printf("after the first place is gone: %s\n", b + page + 9);

    // Memory cannot be given back, and the kernel says so.
    int r = fallocate(fd, FALLOC_FL_PUNCH_HOLE | FALLOC_FL_KEEP_SIZE, 0, page);
    printf("giving a page back: %s\n", r == 0 ? "done" : strerror(errno));
    printf("asking for a page ahead: %s\n", fallocate(fd, 0, 0, page) == 0 ? "done" : "refused");
    return 0;
}
