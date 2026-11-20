// An instruction that faults runs again when its memory is there.
//
// Each instruction below reaches into a page that is missing. The handler
// for the fault looks at the registers it is given: they have to be as they
// were before the instruction, also when the instruction is half done (a
// pair of loads whose second one faults). Then it maps the page and
// returns, and the instruction runs again. Registers and memory afterwards
// have to be the same as in a run without the fault.
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>

#define PAGE 65536ul
#define NEAR 128

// The registers an instruction is run with, and what it leaves in them.
struct regs {
    uint64_t x[8];
    uint64_t x16, x17, x29, pad;
    __uint128_t v[4];
};

// Loads the registers from `r`, calls `code`, and stores them back.
void run_case(void (*code)(void), struct regs *r);

__asm__(
    ".text\n"
    ".global run_case\n"
    "run_case:\n"
    "    stp x29, x30, [sp, #-32]!\n"
    "    stp x19, x20, [sp, #16]\n"
    "    mov x20, x0\n"
    "    mov x19, x1\n"
    "    ldp q0, q1, [x19, #96]\n"
    "    ldp q2, q3, [x19, #128]\n"
    "    ldp x2, x3, [x19, #16]\n"
    "    ldp x4, x5, [x19, #32]\n"
    "    ldp x6, x7, [x19, #48]\n"
    "    ldp x16, x17, [x19, #64]\n"
    "    ldr x29, [x19, #80]\n"
    "    ldp x0, x1, [x19]\n"
    "    blr x20\n"
    "    stp x0, x1, [x19]\n"
    "    stp x2, x3, [x19, #16]\n"
    "    stp x4, x5, [x19, #32]\n"
    "    stp x6, x7, [x19, #48]\n"
    "    stp x16, x17, [x19, #64]\n"
    "    str x29, [x19, #80]\n"
    "    stp q0, q1, [x19, #96]\n"
    "    stp q2, q3, [x19, #128]\n"
    "    ldp x19, x20, [sp, #16]\n"
    "    ldp x29, x30, [sp], #32\n"
    "    ret\n");

// One instruction, as a function. x0 is an address near the missing page.
#define CASE(name, text) \
    void name(void);     \
    __asm__(".text\n.global " #name "\n" #name ":\n    " text "\n    ret\n")

CASE(ldr, "ldr x2, [x0]");
CASE(ldrsw, "ldrsw x2, [x0]");
CASE(ldrsh, "ldrsh w2, [x0]");
CASE(ldr_pre, "ldr x2, [x0, #8]!");
CASE(ldr_post, "ldr x2, [x0], #8");
CASE(ldr_reg, "ldr x2, [x0, x1, lsl #3]");
CASE(ldr_x16, "ldr x16, [x0]");
CASE(ldp, "ldp x2, x3, [x0]");
CASE(ldp_base, "ldp x0, x2, [x0]");
CASE(ldp_base2, "ldp x2, x0, [x0]");
CASE(ldp_pre, "ldp x2, x3, [x0, #16]!");
CASE(ldp_post, "ldp x2, x3, [x0], #16");
CASE(ldp_w, "ldp w2, w3, [x0]");
CASE(ldpsw, "ldpsw x2, x3, [x0]");
CASE(ldp_x16, "ldp x16, x17, [x0]");
CASE(ldp_x30, "mov x9, x30\n ldp x29, x30, [x0], #16\n mov x6, x30\n mov x30, x9");
CASE(ldp_sp, "mov x9, sp\n mov sp, x0\n ldp x2, x3, [sp, #8]\n mov x0, sp\n mov sp, x9");
CASE(ldr_q, "ldr q0, [x0]");
CASE(ldr_q_pre, "ldr q0, [x0, #16]!");
CASE(ldr_q_post, "ldr q0, [x0], #16");
CASE(ldr_q_reg, "ldr q0, [x0, x1]");
CASE(ldr_d, "ldr d0, [x0]");
CASE(ldp_q, "ldp q0, q1, [x0]");
CASE(ldp_q_post, "ldp q0, q1, [x0], #32");
CASE(ldp_d, "ldp d0, d1, [x0]");
CASE(ld1, "ld1 {v0.16b, v1.16b}, [x0]");
CASE(ld1_post, "ld1 {v0.16b, v1.16b}, [x0], #32");
CASE(ld1r, "ld1r {v0.4s}, [x0]");
CASE(ld1_lane, "ld1 {v0.d}[1], [x0]");
CASE(str, "str x2, [x0]");
CASE(str_pre, "str x2, [x0, #-8]!");
CASE(str_post, "str x2, [x0], #8");
CASE(stp, "stp x2, x3, [x0]");
CASE(stp_pre, "stp x2, x3, [x0, #-16]!");
CASE(stp_post, "stp x2, x3, [x0], #16");
CASE(stp_x16, "stp x16, x17, [x0]");
CASE(stp_sp, "mov x9, sp\n mov sp, x0\n stp x2, x3, [sp, #-16]!\n mov x0, sp\n mov sp, x9");
CASE(str_q, "str q0, [x0]");
CASE(stp_q, "stp q0, q1, [x0]");
CASE(stp_q_pre, "stp q0, q1, [x0, #-32]!");
CASE(st1, "st1 {v0.16b, v1.16b}, [x0]");
CASE(ldxr, "ldxr x2, [x0]\n clrex");
CASE(stxr, "stxr w3, x2, [x0]");
// A call into the missing page. The handler puts a function there.
CASE(call, "mov x9, x30\n blr x0\n mov x30, x9");

static const struct test {
    const char *name;
    void (*code)(void);
    // x0, as a distance from the start of the missing page, and x1.
    long off, x1;
    // The instruction runs with the stack pointer set to x0.
    int sp;
} tests[] = {
    {"ldr", ldr, 0},
    {"ldr over the edge", ldr, -4},
    {"ldrsw", ldrsw, 0},
    {"ldrsh", ldrsh, -1},
    {"ldr, address written back before", ldr_pre, -8},
    {"ldr, address written back after", ldr_post, 0},
    {"ldr with a register offset", ldr_reg, -8, 1},
    {"ldr into x16", ldr_x16, 0},
    {"ldp", ldp, -8},
    {"ldp over its base", ldp_base, -8},
    {"ldp over its base, second", ldp_base2, -8},
    {"ldp, address written back before", ldp_pre, -24},
    {"ldp, address written back after", ldp_post, -8},
    {"ldp of words", ldp_w, -4},
    {"ldpsw", ldpsw, -4},
    {"ldp into x16 and x17", ldp_x16, -8},
    {"ldp into x29 and x30", ldp_x30, -8},
    {"ldp from the stack", ldp_sp, -16, 0, 1},
    {"ldr of a vector", ldr_q, -8},
    {"ldr of a vector, address written back before", ldr_q_pre, -24},
    {"ldr of a vector, address written back after", ldr_q_post, -8},
    {"ldr of a vector with a register offset", ldr_q_reg, -16, 8},
    {"ldr of a double", ldr_d, -4},
    {"ldp of vectors", ldp_q, -16},
    {"ldp of vectors, the second over the edge", ldp_q, -24},
    {"ldp of vectors, address written back after", ldp_q_post, -16},
    {"ldp of doubles", ldp_d, -8},
    {"ld1 of two vectors", ld1, -16},
    {"ld1 of two vectors, address written back", ld1_post, -24},
    {"ld1r", ld1r, 0},
    {"ld1 of one lane", ld1_lane, -4},
    {"str", str, 0},
    {"str over the edge", str, -4},
    {"str, address written back before", str_pre, 8},
    {"str, address written back after", str_post, 0},
    {"stp", stp, -8},
    {"stp, address written back before", stp_pre, 8},
    {"stp, address written back after", stp_post, -8},
    {"stp of x16 and x17", stp_x16, -8},
    {"stp to the stack", stp_sp, 16, 0, 1},
    {"str of a vector", str_q, -8},
    {"stp of vectors", stp_q, -16},
    {"stp of vectors, address written back before", stp_q_pre, 16},
    {"st1 of two vectors", st1, -16},
    {"ldxr", ldxr, 0},
    {"stxr", stxr, 0},
    {"a call", call, 0},
};

// Two pages. The second one is the one that goes missing.
static unsigned char *pages;
static struct regs start;
static uint64_t start_sp;
static volatile int faults, changed, no_vectors;
static const char *volatile current;

// What the memory near the edge between the pages holds before an
// instruction runs. The second page begins with a function that returns 42.
static void fill(unsigned char *from, unsigned char *to) {
    for (unsigned char *p = from; p < to; p++)
        *p = (uintptr_t)p * 37 + 11;
    if (to > pages + PAGE) {
        const uint32_t code[] = {0xd2800540, 0xd65f03c0};
        memcpy(pages + PAGE, code, sizeof code);
    }
}

static void on_fault(int sig, siginfo_t *info, void *context) {
    (void)sig;
    ucontext_t *uc = context;
    mcontext_t *m = &uc->uc_mcontext;
    faults++;
    // The registers, as they were before the instruction.
    for (int i = 0; i < 8; i++)
        changed += m->regs[i] != start.x[i];
    changed += m->regs[16] != start.x16;
    changed += m->regs[17] != start.x17;
    changed += m->regs[29] != start.x29;
    if (start_sp)
        changed += m->sp != start_sp;
    // The vector registers, if the kernel put them into the frame. Linux
    // does; gVisor does not.
    struct fpsimd_context *fp = (void *)m->__reserved;
    if (fp->head.magic != FPSIMD_MAGIC)
        no_vectors = 1;
    else
        for (int i = 0; i < 4; i++)
            changed += fp->vregs[i] != start.v[i];
    // The page, if it is the missing one. Anything else is a bug here.
    unsigned char *page = (unsigned char *)((uintptr_t)info->si_addr & ~(PAGE - 1));
    if (page != pages + PAGE || faults > 3) {
        dprintf(2, "%s: fault %d at %p, pc %#lx: not what was to happen\n", current,
                (int)faults, info->si_addr, (unsigned long)m->pc);
        _exit(3);
    }
    // To run as well: one of the instructions is a call into the page.
    mmap(page, PAGE, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED,
         -1, 0);
    fill(page, page + NEAR);
}

// Run test `t`, with the second page there or missing. Leaves the registers
// in `r` and the memory near the edge in `near`.
static void run(const struct test *t, int missing, struct regs *r, unsigned char *near) {
    mmap(pages, 2 * PAGE, PROT_READ | PROT_WRITE | PROT_EXEC,
         MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
    fill(pages + PAGE - NEAR, pages + PAGE + NEAR);
    if (missing)
        munmap(pages + PAGE, PAGE);
    memset(r, 0, sizeof *r);
    r->x[0] = (uintptr_t)pages + PAGE + t->off;
    r->x[1] = t->x1;
    for (int i = 2; i < 8; i++)
        r->x[i] = 0x1111111111111111ul * i;
    r->x16 = 0x1616161616161616ul;
    r->x17 = 0x1717171717171717ul;
    r->x29 = 0x2929292929292929ul;
    for (int i = 0; i < 4; i++)
        r->v[i] = ((__uint128_t)(0xa0a0a0a0a0a0a0a0ul + i) << 64) | (0x0b0b0b0b0b0b0b0bul * (i + 1));
    start = *r;
    start_sp = t->sp ? r->x[0] : 0;
    faults = changed = 0;
    current = t->name;
    run_case(t->code, r);
    memcpy(near, pages + PAGE - NEAR, 2 * NEAR);
}

int main(void) {
    static unsigned char stack[65536];
    stack_t ss = {.ss_sp = stack, .ss_size = sizeof stack};
    sigaltstack(&ss, 0);
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sa.sa_sigaction = on_fault;
    sigaction(SIGSEGV, &sa, 0);

    pages = mmap(0, 2 * PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int good = 0, count = sizeof tests / sizeof *tests;
    for (int i = 0; i < count; i++) {
        const struct test *t = &tests[i];
        struct regs plain, again;
        unsigned char plain_near[2 * NEAR], again_near[2 * NEAR];
        run(t, 0, &plain, plain_near);
        if (faults)
            printf("%s: a fault with the page there\n", t->name);
        run(t, 1, &again, again_near);
        int ok = 1;
        if (faults != 1)
            ok = 0, printf("%s: %d faults\n", t->name, faults);
        if (changed)
            ok = 0, printf("%s: registers had changed at the fault\n", t->name);
        if (memcmp(&plain, &again, sizeof plain))
            ok = 0, printf("%s: other registers afterwards\n", t->name);
        if (memcmp(plain_near, again_near, sizeof plain_near))
            ok = 0, printf("%s: other memory afterwards\n", t->name);
        good += ok;
    }
    printf("%d of %d instructions ran again after a fault, as if there had been none\n", good,
           count);
    if (no_vectors)
        printf("the handler was not given the vector registers\n");
    return 0;
}
