// A small kernel in the sandbox, and an application it runs.
//
// This program plays the part gVisor's Sentry is to play. It does not run
// the application's code itself. It asks for a second sandbox, maps pages
// of a memory object into it, and lets a thread of its own go on there
// with registers it chooses. The thread comes back for each system call
// and each fault of the application, and the kernel answers them: it
// prints what the application writes, and maps a page when the application
// reaches for one.
#define _GNU_SOURCE
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

// The calls for a kernel in the sandbox (supervisor/src/platform.rs).
enum { SPACE_NEW = 0x4B00, SPACE_FREE, SPACE_MAP, SPACE_UNMAP, SWITCH, INTERRUPT };
enum { SYSCALL, FAULT, INTERRUPTED, ILLEGAL };
enum { R = 1, W = 2, X = 4 };

// The application's registers.
struct state {
    uint64_t x[31], sp, pc, flags, tp;
    // For a fault: where, and what kind of access.
    uint64_t addr, access;
    uint64_t unused[3];
    __uint128_t v[32];
};

#define PAGE 65536ul
// Where the application has its code, its data, and two pages it gets
// only when it reaches for them.
#define CODE 0x10000ul
#define DATA 0x20000ul
#define LATER 0x30000ul
#define READONLY 0x40000ul
#define FAR 0x50000ul

// The application. It is copied into a memory object and never runs here.
extern const char app_start[], app_loop[], app_bad[], app_poke[], app_far[], app_end[];
__asm__(
    ".text\n"
    ".balign 4\n"
    "app_start:\n"
    // write(1, message, length)
    "    mov x8, #64\n"
    "    mov x0, #1\n"
    "    adr x1, app_message\n"
    "    mov x2, #(app_message_end - app_message)\n"
    "    svc #0\n"
    "    mov x19, x0\n"
    // A store to its own data.
    "    mov x1, #0x20000\n"
    "    str x19, [x1]\n"
    // A load from a page it does not have yet.
    "    mov x1, #0x30000\n"
    "    ldr x20, [x1]\n"
    // A store to a page it may only read.
    "    mov x1, #0x40000\n"
    "    str x20, [x1, #8]\n"
    // Floating point: 1.5 * 2.0, as an integer.
    "    fmov d0, #1.5\n"
    "    fmov d1, #2.0\n"
    "    fmul d0, d0, d1\n"
    "    fcvtzs x21, d0\n"
    // A load from an address that is memory of the kernel, in the
    // kernel's sandbox.
    "    ldr x23, [x22]\n"
    // A call to where it has no code yet.
    "    mov x1, #0x50000\n"
    "    add x1, x1, #(app_far - app_start)\n"
    "    blr x1\n"
    // exit(x19 + x21 + x24)
    "    add x0, x19, x21\n"
    "    add x0, x0, x24\n"
    "    mov x8, #93\n"
    "    svc #0\n"
    "app_loop:\n"
    "    b app_loop\n"
    "app_bad:\n"
    "    .word 0\n"
    "app_poke:\n"
    "    str x0, [x1]\n"
    "    svc #0\n"
    "app_far:\n"
    "    mov x24, #7\n"
    "    ret\n"
    "app_message:\n"
    "    .ascii \"hello from the application\\n\"\n"
    "app_message_end:\n"
    "    .balign 4\n"
    "app_end:\n");

static long secret = 0x5ec2e7;
static int fd;
// The memory object as the kernel sees it: four pages, which the
// application has at CODE, DATA, LATER and READONLY.
static unsigned char *mine;

static const char *kind(uint64_t access) {
    return access == X ? "to run" : access == W ? "to write" : "to read";
}

static long map(long space, uint64_t addr, int page, int access) {
    return syscall(SPACE_MAP, space, addr, PAGE, fd, page * PAGE, access);
}

// Run the application in `space` from the registers in `st` until it
// exits or does something this kernel has no answer for.
static void run(long space, struct state *st) {
    for (;;) {
        long why = syscall(SWITCH, space, 1, st);
        if (why == SYSCALL && st->x[8] == 64) {
            // The application's memory is the kernel's too, at another place.
            const unsigned char *text = mine + (st->x[1] - CODE);
            printf("the application writes: %.*s", (int)st->x[2], text);
            st->x[0] = st->x[2];
        } else if (why == SYSCALL && st->x[8] == 93) {
            printf("the application exits with %lu\n", st->x[0]);
            return;
        } else if (why == FAULT && st->addr == (uint64_t)&secret) {
            printf("the application reaches for the kernel's memory, and has none there\n");
            st->x[23] = 0;
            st->pc += 4;
        } else if (why == FAULT) {
            uint64_t page = st->addr & ~(PAGE - 1);
            printf("the application faults at %#lx, %s\n", st->addr, kind(st->access));
            if (page == LATER && st->access == R) {
                *(uint64_t *)(mine + 2 * PAGE) = 1234;
                map(space, LATER, 2, R);
            } else if (page == READONLY && st->access == W) {
                map(space, READONLY, 3, R | W);
            } else if (page == FAR && st->access == X) {
                map(space, FAR, 0, R | X);
            } else {
                return;
            }
        } else {
            printf("the application came back for reason %ld\n", why);
            return;
        }
    }
}

static void *interrupter(void *arg) {
    (void)arg;
    syscall(INTERRUPT, 1);
    return 0;
}

int main(void) {
    setvbuf(stdout, 0, _IONBF, 0);
    fd = memfd_create("memory", 0);
    ftruncate(fd, 4 * PAGE);
    mine = mmap(0, 4 * PAGE, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    memcpy(mine, app_start, app_end - app_start);

    long space = syscall(SPACE_NEW);
    printf("a sandbox for the application: %ld\n", space);
    map(space, CODE, 0, R | X);
    map(space, DATA, 1, R | W);
    map(space, READONLY, 3, R);

    static struct state st;
    st.pc = CODE;
    st.x[22] = (uint64_t)&secret;
    run(space, &st);
    printf("its data, as the kernel sees it: %lu and %lu\n", *(uint64_t *)(mine + PAGE),
           *(uint64_t *)(mine + 3 * PAGE + 8));
    printf("its registers: x20 = %lu, x21 = %lu, x24 = %lu\n", st.x[20], st.x[21], st.x[24]);
    printf("the kernel's memory: %s\n", secret == 0x5ec2e7 ? "as it was" : "changed");

    // The kernel asks for the thread before it goes, and while it is
    // there: the application loops without a system call.
    st.pc = CODE + (app_loop - app_start);
    syscall(INTERRUPT, 1);
    long why = syscall(SWITCH, space, 1, &st);
    printf("asked for before: %s\n", why == INTERRUPTED ? "back at once" : "not back");
    pthread_t other;
    pthread_create(&other, 0, interrupter, 0);
    why = syscall(SWITCH, space, 1, &st);
    pthread_join(other, 0);
    printf("asked for by another thread: %s, still in its loop: %s\n",
           why == INTERRUPTED ? "back" : "not back",
           st.pc == CODE + (app_loop - app_start) ? "yes" : "no");

    // A word that is no instruction.
    st.pc = CODE + (app_bad - app_start);
    why = syscall(SWITCH, space, 1, &st);
    printf("at a word that is no instruction: %s\n", why == ILLEGAL ? "back" : "not back");

    // A second application with the first one's data, to read only.
    long second = syscall(SPACE_NEW);
    map(second, CODE, 0, R | X);
    map(second, DATA, 1, R);
    static struct state st2;
    st2.pc = CODE + (app_poke - app_start);
    st2.x[0] = 99;
    st2.x[1] = DATA;
    why = syscall(SWITCH, second, 2, &st2);
    printf("the second application stores to the first one's data: %s at %#lx, %s\n",
           why == FAULT ? "a fault" : "no fault", st2.addr, kind(st2.access));
    printf("the first one's data: %lu\n", *(uint64_t *)(mine + PAGE));

    // A sandbox that is given back is empty when it is handed out again.
    syscall(SPACE_FREE, second);
    long again = syscall(SPACE_NEW);
    st2.pc = CODE;
    why = syscall(SWITCH, again, 2, &st2);
    printf("a sandbox handed out again: %s, and in it %s at %#lx, %s\n",
           again == second ? "the same" : "another", why == FAULT ? "a fault" : "no fault",
           st2.addr, kind(st2.access));
    return 0;
}
