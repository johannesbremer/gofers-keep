// Uses an instruction the translator does not know: a read of a system
// register that only an operating system may read.

    .text
    .globl _start
_start:
    mrs     x0, tcr_el1
    mov     x8, #93
    svc     #0
