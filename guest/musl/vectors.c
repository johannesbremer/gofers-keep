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

    /* ld4r, ld3r: elements one after the other, each into all lanes of a
     * register; and the post-index. */
    fill();
    p = src + 8;
    __asm__ volatile("ld4r {v20.4s, v21.4s, v22.4s, v23.4s}, [%0], #16\n"
                     "ld3r {v24.1d, v25.1d, v26.1d}, [%2]\n"
                     "stp q20, q21, [%1]\n"
                     "stp q22, q23, [%1, #32]\n"
                     "stp q24, q25, [%1, #64]\n"
                     "str q26, [%1, #96]\n"
                     : "+r"(p) : "r"(dst), "r"(src + 40)
                     : "v20", "v21", "v22", "v23", "v24", "v25", "v26", "memory");
    for (int r = 0; r < 4; r++)
        for (int i = 0; i < 16; i += 4) memcpy(want + 16 * r + i, src + 8 + 4 * r, 4);
    for (int r = 0; r < 3; r++) {
        memcpy(want + 64 + 16 * r, src + 40 + 8 * r, 8);
        memset(want + 64 + 16 * r + 8, 0, 8);
    }
    check("ld4r, ld3r", dst, want, 112);
    checks++;
    if (p != src + 24) {
        failed++;
        printf("ld4r post-index: wrong\n");
    }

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

    /* Scalar forms of vector instructions, which the translator rewrites:
     * conversions in SIMD registers, add and sub of 64 bits, shifts. */
    long ints[2] = {-123456789012345, 987654321};
    double conv[2], convwant[2] = {-123456789012345.0, 987654321.0};
    __asm__ volatile("ldr d0, [%1]\n"
                     "scvtf d0, d0\n"
                     "str d0, [%0]\n"
                     "ldr s1, [%1, #8]\n"
                     "ucvtf s1, s1\n"
                     "fcvt d1, s1\n"
                     "str d1, [%0, #8]\n"
                     : : "r"(conv), "r"(ints) : "v0", "v1", "memory");
    convwant[1] = (double)(float)987654321u;
    check("scvtf, ucvtf in SIMD registers", conv, convwant, sizeof conv);
    double fl[2] = {-7.75, 3e9};
    long back[2], backwant[2] = {-7, 3000000000L};
    __asm__ volatile("ldr d2, [%1]\n"
                     "fcvtzs d2, d2\n"
                     "str d2, [%0]\n"
                     "ldr d3, [%1, #8]\n"
                     "fcvtzu d3, d3\n"
                     "str d3, [%0, #8]\n"
                     : : "r"(back), "r"(fl) : "v2", "v3", "memory");
    check("fcvtzs, fcvtzu in SIMD registers", back, backwant, sizeof back);
    unsigned long xs[2] = {0x8000000000000001UL, 0x0123456789abcdefUL}, ys[5], yswant[5];
    __asm__ volatile("ldp d4, d5, [%1]\n"
                     "add d6, d4, d5\n"
                     "sub d7, d4, d5\n"
                     "shl d16, d5, #5\n"
                     "ushr d17, d4, #3\n"
                     "sshr d18, d4, #64\n"
                     "stp d6, d7, [%0]\n"
                     "stp d16, d17, [%0, #16]\n"
                     "str d18, [%0, #32]\n"
                     : : "r"(ys), "r"(xs) : "v4", "v5", "v6", "v7", "v16", "v17", "v18", "memory");
    yswant[0] = xs[0] + xs[1];
    yswant[1] = xs[0] - xs[1];
    yswant[2] = xs[1] << 5;
    yswant[3] = xs[0] >> 3;
    yswant[4] = ~0UL;
    check("add, sub, shl, ushr, sshr of 64 bits", ys, yswant, sizeof ys);

    /* Multiplications by a lane, which the translator does with a register
     * it borrows (here v31): the results, and every other register as it
     * was. */
    unsigned int ma[4] = {3, 70000, 0xFFFFFFFFu, 12345}, mb[4] = {9, 2, 77777, 5}, mr[4], mrwant[4];
    unsigned short ha[8] = {1, 2, 3, 40000, 5, 6, 7, 65535}, hb[8] = {0, 0, 0, 0, 0, 0, 3, 0};
    unsigned int hr[4], hrwant[4];
    static unsigned char low[256] __attribute__((aligned(16)));
    fill();
    __asm__ volatile("ldp q0, q1, [%2]\n" "ldp q2, q3, [%2, #32]\n" "ldp q4, q5, [%2, #64]\n"
                     "ldp q6, q7, [%2, #96]\n" "ldp q8, q9, [%2, #128]\n" "ldp q10, q11, [%2, #160]\n"
                     "ldp q12, q13, [%2, #192]\n" "ldp q14, q15, [%2, #224]\n"
                     "ldp q16, q17, [%2]\n" "ldp q18, q19, [%2, #32]\n" "ldp q20, q21, [%2, #64]\n"
                     "ldp q22, q23, [%2, #96]\n" "ldp q24, q25, [%2, #128]\n" "ldp q26, q27, [%2, #160]\n"
                     "ldp q28, q29, [%2, #192]\n" "ldp q30, q31, [%2, #224]\n"
                     "ldr q2, [%3]\n"
                     "ldr q3, [%4]\n"
                     "mul v1.4s, v2.4s, v3.s[2]\n"
                     "str q1, [%0]\n"
                     "ldr q5, [%5]\n"
                     "ldr q6, [%6]\n"
                     "umull2 v4.4s, v5.8h, v6.h[6]\n"
                     "str q4, [%1]\n"
                     "stp q16, q17, [%7]\n" "stp q18, q19, [%7, #32]\n" "stp q20, q21, [%7, #64]\n"
                     "stp q22, q23, [%7, #96]\n" "stp q24, q25, [%7, #128]\n" "stp q26, q27, [%7, #160]\n"
                     "stp q28, q29, [%7, #192]\n" "stp q30, q31, [%7, #224]\n"
                     "str q0, [%8]\n" "stp q7, q8, [%8, #112]\n" "stp q9, q10, [%8, #144]\n"
                     "stp q11, q12, [%8, #176]\n" "stp q13, q14, [%8, #208]\n" "str q15, [%8, #240]\n"
                     : : "r"(mr), "r"(hr), "r"(src), "r"(ma), "r"(mb), "r"(ha), "r"(hb), "r"(dst), "r"(low)
                     : "memory", "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10",
                       "v11", "v12", "v13", "v14", "v15", "v16", "v17", "v18", "v19", "v20", "v21",
                       "v22", "v23", "v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31");
    for (int i = 0; i < 4; i++) mrwant[i] = ma[i] * mb[2];
    for (int i = 0; i < 4; i++) hrwant[i] = (unsigned int)ha[4 + i] * hb[6];
    check("mul by a lane", mr, mrwant, sizeof mr);
    check("umull2 by a lane", hr, hrwant, sizeof hr);
    check("v16 to v31 around a multiplication by a lane", dst, src, 256);
    memcpy(low + 16, src + 16, 96);
    check("v0 and v7 to v15 around a multiplication by a lane", low, src, 256);

    printf("vectors: %d of %d checks held\n", checks - failed, checks);
    return failed != 0;
}
