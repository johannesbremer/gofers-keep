// A program that writes machine code and runs it, as a compiler does that
// works while the program runs: the code it has run is written anew in
// the same place, and what runs then has to be the new code.
//
// On arm64 a program has to say that it has written code (the compiler's
// `__builtin___clear_cache`, which reads how the caches are laid out and
// then names each line that was written), or map the memory anew.
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

typedef int (*function)(void);

// A function that adds `k` a thousand times, in a loop of its own:
//   mov w0, #0; mov w1, #1000
//   loop: add w0, w0, #k; subs w1, w1, #1; b.ne loop
//   ret
static size_t adder(uint32_t *at, uint32_t k) {
    uint32_t words[] = {0x52800000, 0x52807D01, 0x11000000 | k << 10, 0x71000421, 0x54FFFFC1, 0xD65F03C0};
    memcpy(at, words, sizeof words);
    return sizeof words;
}

// A function that calls the one `far` bytes behind it and adds one:
//   stp x29, x30, [sp, #-16]!; bl far; add w0, w0, #1
//   ldp x29, x30, [sp], #16; ret
static size_t caller(uint32_t *at, uint32_t far) {
    uint32_t words[] = {0xA9BF7BFD, 0x94000000 | (far - 4) / 4, 0x11000400, 0xA8C17BFD, 0xD65F03C0};
    memcpy(at, words, sizeof words);
    return sizeof words;
}

int main(void) {
    size_t page = 65536;
    int rwx = PROT_READ | PROT_WRITE | PROT_EXEC;
    uint32_t *code = mmap(0, 4 * page, rwx, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED) return 1;
    function f = (function)code;
    int sum = 0;

    size_t n = adder(code, 1);
    __builtin___clear_cache((char *)code, (char *)code + n);
    for (int i = 0; i < 50; i++) sum += f();
    printf("first: %d\n", sum);

    // The same place, other code.
    n = adder(code, 3);
    __builtin___clear_cache((char *)code, (char *)code + n);
    sum = 0;
    for (int i = 0; i < 50; i++) sum += f();
    printf("written anew: %d\n", sum);

    // The memory mapped anew in the same place: nothing of the old code
    // is left, whatever the program says or does not say.
    if (mmap(code, 4 * page, rwx, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0) != code) return 2;
    adder(code, 5);
    printf("mapped anew: %d\n", f());

    // One function that calls another, two pages on. Only the second is
    // written anew: the first, which is as it was, has to call the new
    // one.
    uint32_t *callee = code + 2 * page / 4;
    n = caller(code, 2 * page);
    __builtin___clear_cache((char *)code, (char *)code + n);
    n = adder(callee, 1);
    __builtin___clear_cache((char *)callee, (char *)callee + n);
    sum = 0;
    for (int i = 0; i < 50; i++) sum += f();
    printf("one calls another: %d\n", sum);
    n = adder(callee, 7);
    __builtin___clear_cache((char *)callee, (char *)callee + n);
    sum = 0;
    for (int i = 0; i < 50; i++) sum += f();
    printf("the other written anew: %d\n", sum);
    return 0;
}
