// Waits for its standard input to end, and says how many interrupts came
// meanwhile. An interrupt has a handler here; a signal to terminate has
// none.
#include <signal.h>
#include <stdio.h>
#include <unistd.h>

static volatile sig_atomic_t interrupts;

static void handler(int sig) {
    (void)sig;
    interrupts++;
}

int main(void) {
    signal(SIGINT, handler);
    puts("ready");
    fflush(stdout);
    char c;
    while (read(0, &c, 1) > 0) {
    }
    printf("interrupts: %d\n", (int)interrupts);
    return 0;
}
