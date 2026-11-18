// Exercises more of the C library and of what a compiler emits: string and
// memory functions, formatting, sorting, parsing numbers, 64-bit and 32-bit
// arithmetic with division. Prints one line per check, so that a wrong
// translation shows up as a wrong line.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int by_value(const void *a, const void *b) {
    int x = *(const int *)a, y = *(const int *)b;
    return (x > y) - (x < y);
}

static uint64_t mix(uint64_t x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    return x ^ (x >> 33);
}

int main(void) {
    char buf[128];
    int n = snprintf(buf, sizeof buf, "%s-%05d-%x-%lu-%c", "abc", 42, 0xbeef, 1234567890123UL, 'z');
    printf("format: %s (%d)\n", buf, n);

    int v[] = {9, -3, 27, 0, 14, -8, 5, 5, 100, 1};
    qsort(v, sizeof v / sizeof v[0], sizeof v[0], by_value);
    printf("sorted:");
    for (unsigned i = 0; i < sizeof v / sizeof v[0]; i++) printf(" %d", v[i]);
    printf("\n");

    char text[64];
    memset(text, 'x', sizeof text);
    memcpy(text, "The quick brown fox", 20);
    printf("string: %zu %s %d %s\n", strlen(text), strchr(text, 'q'), strcmp(text, "The"),
           strstr(text, "brown"));

    printf("parse: %ld %ld %lu\n", strtol("-12345", NULL, 10), strtol("ff", NULL, 16),
           strtoul("777", NULL, 8));

    uint64_t h = 1;
    for (int i = 0; i < 1000; i++) h = mix(h + i);
    printf("hash: %016llx\n", (unsigned long long)h);

    int32_t a = -1000003, b = 37;
    uint32_t ua = 4000000007u;
    printf("divide: %d %d %u %u %lld\n", a / b, a % b, ua / 97u, ua % 97u, (long long)h / 1000003);

    int64_t s = 0;
    for (int i = 1; i <= 100; i++) s += (int64_t)i * i * (i & 1 ? -1 : 1);
    printf("sum: %lld shift: %llx %llx\n", (long long)s, (unsigned long long)h << (s & 31),
           (unsigned long long)((int64_t)h >> 7));
    return 0;
}
