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

    mov     x0, #0
fail:
    mov     x8, #93
    svc     #0

bump:
    add     x19, x19, #1
    ret

dot:
    .ascii  "."
