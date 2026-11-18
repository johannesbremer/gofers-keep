// Uses an instruction the translator does not know: floating-point
// arithmetic.

    .text
    .globl _start
_start:
    fadd    d0, d1, d2
    mov     x8, #93
    svc     #0
