// Signals: a handler, a blocked signal that arrives when it is unblocked,
// a handler on its own stack, an ignored signal, and a signal without a
// handler, which ends the program.
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

static volatile sig_atomic_t got;
static volatile int on_alternate, number_in_info;
static char alternate[65536];

static void handler(int sig, siginfo_t *info, void *context) {
    char here;
    (void)context;
    got = sig;
    number_in_info = info->si_signo;
    on_alternate = &here >= alternate && &here < alternate + sizeof alternate;
}

int main(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = handler;
    sa.sa_flags = SA_SIGINFO;
    sigaction(SIGUSR1, &sa, 0);

    // The registers around the handler stay what they were.
    volatile double x = 1.5;
    volatile long n = 41;
    raise(SIGUSR1);
    printf("handler ran for signal %d (%d in its info), on the ordinary stack: %d\n", (int)got,
           number_in_info, !on_alternate);
    printf("after it: %g %ld\n", x * 2, n + 1);

    // A blocked signal waits until it is unblocked, and its handler runs
    // on the alternate stack.
    sigset_t set, old;
    sigemptyset(&set);
    sigaddset(&set, SIGUSR2);
    sigprocmask(SIG_BLOCK, &set, &old);
    stack_t stack = {.ss_sp = alternate, .ss_size = sizeof alternate};
    sigaltstack(&stack, 0);
    sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigaction(SIGUSR2, &sa, 0);
    got = 0;
    kill(getpid(), SIGUSR2);
    printf("while blocked: %d\n", (int)got);
    sigprocmask(SIG_SETMASK, &old, 0);
    printf("after unblocking: %d, on the alternate stack: %d\n", (int)got, on_alternate);

    signal(SIGTERM, SIG_IGN);
    kill(getpid(), SIGTERM);
    puts("an ignored signal does nothing");

    // Without a handler the signal ends the program.
    signal(SIGUSR1, SIG_DFL);
    fflush(stdout);
    raise(SIGUSR1);
    puts("not reached");
    return 0;
}
