// Jumps to an address where the program has no memory.

    .text
    .globl _start
_start:
    mov     x1, #0x5678
    movk    x1, #0x1234, lsl #16
    br      x1
