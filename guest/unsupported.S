// Uses an instruction the translator does not know: reading the thread
// pointer, a system register.

    .text
    .globl _start
_start:
    mrs     x0, tpidr_el0
    mov     x8, #93
    svc     #0
