// Stores through a pointer far outside 4 GiB. The sandbox only uses the low
// 32 bits of an address, so the store lands inside the program's own
// region, on memory it does not have, and faults.

    .text
    .globl _start
_start:
    mov     x1, #-4096
    str     x0, [x1]
    mov     x0, #0
    mov     x8, #93
    svc     #0
