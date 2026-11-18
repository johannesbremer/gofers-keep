// Jumps into the middle of an instruction.

    .text
    .globl _start
_start:
    adr     x1, _start
    add     x1, x1, #2
    br      x1
