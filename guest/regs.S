// Checks what the translator has to keep right behind the program's back:
// the registers it keeps in memory, the stack pointer, and the condition
// flags, each across a trip through the nucleus. Exits with 0 if all is as
// a real CPU would have it, otherwise with the number of the failed check.

    .text
    .globl _start
_start:
    // 1: the registers that live in memory, across a system call.
    mov     x16, #1
    mov     x17, #2
    mov     x18, #4
    mov     x24, #8
    mov     x25, #16
    mov     x26, #32
    mov     x27, #64
    mov     x28, #128
    mov     x30, #256
    mov     x0, #1
    adr     x1, dot
    mov     x2, #1
    mov     x8, #64
    svc     #0
    add     x9, x16, x17
    add     x9, x9, x18
    add     x9, x9, x24
    add     x9, x9, x25
    add     x9, x9, x26
    add     x9, x9, x27
    add     x9, x9, x28
    add     x9, x9, x30
    mov     x0, #1
    cmp     x9, #511
    b.ne    fail

    // 2: movk on a register in memory keeps its other bits.
    movk    x24, #0xabcd, lsl #16
    mov     x10, #8
    movk    x10, #0xabcd, lsl #16
    mov     x0, #2
    cmp     x24, x10
    b.ne    fail

    // 3: the stack pointer is a guest address and moves as told.
    mov     x9, sp
    sub     sp, sp, #32
    mov     x10, sp
    sub     x9, x9, x10
    mov     x0, #3
    cmp     x9, #32
    b.ne    fail
    // 4: a value stored through sp is read back through a register.
    mov     x11, #0x1234
    str     x11, [sp, #8]
    mov     x12, sp
    ldr     x13, [x12, #8]
    mov     x0, #4
    cmp     x13, x11
    b.ne    fail
    add     sp, sp, #32

    // 5: the flags survive a jump, which goes through the nucleus.
    mov     x9, #5
    cmp     x9, #6
    b       1f
1:
    mov     x0, #5
    b.ge    fail
    b.eq    fail

    // 6: a call and a return, with the return address in memory.
    mov     x19, #0
    bl      bump
    bl      bump
    mov     x0, #6
    cmp     x19, #2
    b.ne    fail

    // 7: an indirect call.
    adr     x17, bump
    blr     x17
    mov     x0, #7
    cmp     x19, #3
    b.ne    fail

    // 8: a multiplication with three sources that live in memory, and a
    // destination that does: the long forms, and the plain ones.
    mov     x25, #1
    movk    x25, #1, lsl #16           // 0x10001
    movk    x25, #0xffff, lsl #32      // the upper half does not count
    mov     x28, #0x30000
    mov     x27, #7
    umaddl  x26, w25, w28, x27         // 0x10001 * 0x30000 + 7
    mov     x10, #0x0007
    movk    x10, #0x0003, lsl #16
    movk    x10, #0x0003, lsl #32
    mov     x0, #8
    cmp     x26, x10
    b.ne    fail
    umsubl  x26, w25, w28, x27         // 7 - 0x10001 * 0x30000
    add     x26, x26, x10
    mov     x0, #9
    cmp     x26, #14
    b.ne    fail
    mov     x25, #-3
    mov     x28, #5
    mov     x27, #100
    smaddl  x24, w25, w28, x27         // -3 * 5 + 100
    mov     x0, #10
    cmp     x24, #85
    b.ne    fail
    madd    w26, w25, w28, w27         // the same in 32 bits
    mov     x0, #11
    cmp     x26, #85
    b.ne    fail
    msub    x26, x25, x28, x27         // 100 - (-3 * 5)
    mov     x0, #12
    cmp     x26, #115
    b.ne    fail

    mov     x0, #0
fail:
    mov     x8, #93
    svc     #0

bump:
    add     x19, x19, #1
    ret

dot:
    .ascii  "."
