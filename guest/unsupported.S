// Uses an instruction the translator does not know: a read of a system
// register that says which CPU this is.

    .text
    .globl _start
_start:
    mrs     x0, midr_el1
    mov     x8, #93
    svc     #0
