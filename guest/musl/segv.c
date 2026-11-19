// Faults as signals: a handler is told where a load faulted and jumps
// back out of it; a second handler changes the interrupted registers and
// returns; and a fault without a handler ends the program.
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <ucontext.h>

static sigjmp_buf back;
static void *volatile touched;

static void jump_out(int sig, siginfo_t *info, void *context) {
    (void)sig;
    (void)context;
    touched = info->si_addr;
    siglongjmp(back, 1);
}

// Skips the instruction that faulted and puts 77 into x0, the register
// the load was to fill.
static void skip(int sig, siginfo_t *info, void *context) {
    (void)sig;
    ucontext_t *uc = context;
    touched = info->si_addr;
    uc->uc_mcontext.pc += 4;
    uc->uc_mcontext.regs[0] = 77;
}

// One instruction that loads through its argument into x0.
__attribute__((noinline)) static long load(long *p) {
    register long v __asm__("x0");
    __asm__ volatile("ldr x0, [%1]" : "=r"(v) : "r"(p));
    return v;
}

int main(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_flags = SA_SIGINFO;

    sa.sa_sigaction = jump_out;
    sigaction(SIGSEGV, &sa, 0);
    if (sigsetjmp(back, 1) == 0) {
        long v = load((long *)0x18);
        printf("not reached: %ld\n", v);
    } else {
        printf("a load at %p faulted, and the handler jumped out\n", touched);
    }

    sa.sa_sigaction = skip;
    sigaction(SIGSEGV, &sa, 0);
    long v = load((long *)0x2000);
    printf("a load at %p faulted, and the handler made it give %ld\n", touched, v);

    // The same handler again: a store this time, into the guard zone
    // behind the region is not possible from C, so into page 0.
    signal(SIGSEGV, SIG_DFL);
    fflush(stdout);
    *(volatile int *)8 = 1;
    puts("not reached");
    return 0;
}
