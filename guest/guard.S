// Loads from the last bytes of the region with the largest offset an
// instruction can carry. The address is past the region's end, in the guard
// zone, and faults.

    .text
    .globl _start
_start:
    mov     x1, #0xfff8
    movk    x1, #0xffff, lsl #16
    ldr     x0, [x1, #32760]
    mov     x0, #0
    mov     x8, #93
    svc     #0
