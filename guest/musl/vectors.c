/* SIMD and floating-point instructions in the sandbox: structure loads and
 * stores, lanes, the registers across system calls and across an
 * instruction the supervisor emulates, and some floating point. Each check
 * compares what the instructions did with what plain C computes on bytes;
 * the program prints the checks that did not hold, and a count.
 *
 * The instructions run as the translator rewrites them: structure loads and
 * stores through general-purpose registers, the rest as they are. */
#include <stdio.h>
#include <string.h>
#include <unistd.h>

static unsigned char src[256] __attribute__((aligned(16)));
static unsigned char dst[256] __attribute__((aligned(16)));
static unsigned char want[256];
static int failed, checks;

static void check(const char *what, const void *got, const void *expect, size_t n) {
    checks++;
    if (memcmp(got, expect, n) != 0) {
        failed++;
        printf("%s: wrong\n", what);
    }
}

static void fill(void) {
    for (int i = 0; i < 256; i++) src[i] = (unsigned char)(i * 7 + 3);
    memset(dst, 0xEE, sizeof dst);
}

int main(void) {
    /* ld1 with two registers, then the registers stored the plain way. */
    fill();
    __asm__ volatile("ld1 {v0.16b, v1.16b}, [%0]\n"
                     "str q0, [%1]\n"
                     "str q1, [%1, #16]\n"
                     : : "r"(src), "r"(dst) : "v0", "v1", "memory");
    check("ld1 two registers", dst, src, 32);

    /* st1 with four registers and a post-index by the size. */
    fill();
    const unsigned char *p = src + 16;
    unsigned char *q = dst;
    __asm__ volatile("ldr q4, [%2]\n"
                     "ldr q5, [%2, #16]\n"
                     "ldr q6, [%2, #32]\n"
                     "ldr q7, [%2, #48]\n"
                     "st1 {v4.4s, v5.4s, v6.4s, v7.4s}, [%0], #64\n"
                     : "+r"(q) : "r"(dst), "r"(p) : "v4", "v5", "v6", "v7", "memory");
    check("st1 four registers", dst, src + 16, 64);
    checks++;
    if (q != dst + 64) {
        failed++;
        printf("st1 post-index: wrong\n");
    }

    /* ld1 with three registers of 8 bytes and a post-index by a register:
     * the upper halves become 0. */
    fill();
    p = src + 5;
    long step = 40;
    __asm__ volatile("movi v16.16b, #0xff\n"
                     "movi v17.16b, #0xff\n"
                     "movi v18.16b, #0xff\n"
                     "ld1 {v16.8b, v17.8b, v18.8b}, [%0], %2\n"
                     "str q16, [%1]\n"
                     "str q17, [%1, #16]\n"
                     "str q18, [%1, #32]\n"
                     : "+r"(p) : "r"(dst), "r"(step) : "v16", "v17", "v18", "memory");
    memset(want, 0, 48);
    memcpy(want, src + 5, 8);
    memcpy(want + 16, src + 13, 8);
    memcpy(want + 32, src + 21, 8);
    check("ld1 three halves", dst, want, 48);
    checks++;
    if (p != src + 45) {
        failed++;
        printf("ld1 post-index by a register: wrong\n");
    }

    /* One lane in, one lane out; the other lanes stay. */
    fill();
    __asm__ volatile("ldr q2, [%0, #64]\n"
                     "ld1 {v2.s}[1], [%0]\n"
                     "ld1 {v2.b}[15], [%0]\n"
                     "str q2, [%1]\n"
                     "st1 {v2.h}[5], [%2]\n"
                     : : "r"(src), "r"(dst), "r"(dst + 16) : "v2", "memory");
    memcpy(want, src + 64, 16);
    memcpy(want + 4, src, 4);
    want[15] = src[0];
    memcpy(want + 16, want + 10, 2);
    check("lanes", dst, want, 18);

    /* ld1r: one element into every lane. */
    fill();
    __asm__ volatile("ld1r {v3.8h}, [%0]\n"
                     "str q3, [%1]\n"
                     : : "r"(src + 9), "r"(dst) : "v3", "memory");
    for (int i = 0; i < 16; i += 2) memcpy(want + i, src + 9, 2);
    check("ld1r", dst, want, 16);

    /* All 32 registers keep their values across a system call and across
     * an instruction the supervisor emulates (fadd of vectors, which the
     * checker does not accept). */
    fill();
    __asm__ volatile(
        "ldp q0, q1, [%0]\n" "ldp q2, q3, [%0, #32]\n" "ldp q4, q5, [%0, #64]\n"
        "ldp q6, q7, [%0, #96]\n" "ldp q8, q9, [%0, #128]\n" "ldp q10, q11, [%0, #160]\n"
        "ldp q12, q13, [%0, #192]\n" "ldp q14, q15, [%0, #224]\n"
        "ldp q16, q17, [%0]\n" "ldp q18, q19, [%0, #32]\n" "ldp q20, q21, [%0, #64]\n"
        "ldp q22, q23, [%0, #96]\n" "ldp q24, q25, [%0, #128]\n" "ldp q26, q27, [%0, #160]\n"
        "ldp q28, q29, [%0, #192]\n" "ldp q30, q31, [%0, #224]\n"
        "mov x8, #172\n"        /* getpid */
        "svc #0\n"
        "fadd v31.4s, v31.4s, v31.4s\n"
        "stp q0, q1, [%1]\n" "stp q2, q3, [%1, #32]\n" "stp q4, q5, [%1, #64]\n"
        "stp q6, q7, [%1, #96]\n" "stp q8, q9, [%1, #128]\n" "stp q10, q11, [%1, #160]\n"
        "stp q12, q13, [%1, #192]\n" "stp q14, q15, [%1, #224]\n"
        : : "r"(src), "r"(dst)
        : "x0", "x8", "memory", "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9",
          "v10", "v11", "v12", "v13", "v14", "v15", "v16", "v17", "v18", "v19", "v20", "v21",
          "v22", "v23", "v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31");
    check("v0 to v15 across a call and an emulated instruction", dst, src, 256);
    fill();
    __asm__ volatile(
        "ldp q16, q17, [%0]\n" "ldp q18, q19, [%0, #32]\n" "ldp q20, q21, [%0, #64]\n"
        "ldp q22, q23, [%0, #96]\n" "ldp q24, q25, [%0, #128]\n" "ldp q26, q27, [%0, #160]\n"
        "ldp q28, q29, [%0, #192]\n" "ldp q30, q31, [%0, #224]\n"
        "mov x8, #172\n"
        "svc #0\n"
        "fadd v0.4s, v0.4s, v0.4s\n"
        "stp q16, q17, [%1]\n" "stp q18, q19, [%1, #32]\n" "stp q20, q21, [%1, #64]\n"
        "stp q22, q23, [%1, #96]\n" "stp q24, q25, [%1, #128]\n" "stp q26, q27, [%1, #160]\n"
        "stp q28, q29, [%1, #192]\n" "stp q30, q31, [%1, #224]\n"
        : : "r"(src), "r"(dst)
        : "x0", "x8", "memory", "v0", "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23",
          "v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31");
    check("v16 to v31 across a call and an emulated instruction", dst, src, 256);

    /* The emulated instruction computes on the registers it finds. */
    float a[4] = {1.5f, -2.0f, 0.25f, 100.0f}, sum[4], twice[4];
    __asm__ volatile("ldr q1, [%1]\n"
                     "fadd v1.4s, v1.4s, v1.4s\n"
                     "str q1, [%0]\n"
                     : : "r"(sum), "r"(a) : "v1", "memory");
    for (int i = 0; i < 4; i++) twice[i] = a[i] * 2;
    check("fadd of vectors", sum, twice, sizeof sum);

    /* Scalar floating point and conversions, natively. */
    double x = 2.25, r;
    long n;
    __asm__ volatile("fsqrt %d0, %d2\n"
                     "fmadd %d0, %d0, %d0, %d2\n"
                     "fcvtzs %1, %d0\n"
                     : "=&w"(r), "=r"(n) : "w"(x));
    double rwant = 4.5;
    long nwant = 4;
    check("fsqrt, fmadd", &r, &rwant, sizeof r);
    check("fcvtzs", &n, &nwant, sizeof n);

    printf("vectors: %d of %d checks held\n", checks - failed, checks);
    return failed != 0;
}
