// A static arm64 Linux program for the first run. It prints a greeting one
// character at a time, so that it uses a loop, a function call, the stack,
// loads and stores of bytes, and two system calls.
//
// Only instructions the translator knows so far: 64-bit register forms.

    .text
    .globl _start
_start:
    adr     x19, msg
    mov     x20, #0
loop:
    add     x1, x19, x20
    ldrb    w2, [x1]
    cbz     x2, done
    bl      putc
    add     x20, x20, #1
    b       loop
done:
    mov     x0, #0
    mov     x8, #93             // exit
    svc     #0

// Writes the byte in x2 to standard output.
putc:
    sub     sp, sp, #16
    strb    w2, [sp]
    mov     x0, #1
    mov     x1, sp
    mov     x2, #1
    mov     x8, #64             // write
    svc     #0
    add     sp, sp, #16
    ret

msg:
    .asciz  "Hello, world!\n"
