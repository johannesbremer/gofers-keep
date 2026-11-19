// Memory from the system: small blocks, a block that grows, a large block,
// and more than there is.
#include <stdio.h>
#include <stdlib.h>

static void *volatile sink;

struct node {
    struct node *next;
    unsigned value;
};

int main(void) {
    // Many small blocks.
    struct node *head = 0;
    for (unsigned i = 1; i <= 10000; i++) {
        struct node *n = malloc(sizeof *n);
        if (!n) {
            puts("malloc failed");
            return 1;
        }
        n->value = i;
        n->next = head;
        head = n;
    }
    unsigned long sum = 0;
    while (head) {
        struct node *n = head;
        sum += n->value;
        head = n->next;
        free(n);
    }
    printf("list: %lu\n", sum);

    // A block that grows from 16 bytes to 1 MiB and keeps what is in it.
    size_t size = 16;
    unsigned char *p = malloc(size);
    if (!p) {
        puts("malloc failed");
        return 1;
    }
    for (size_t i = 0; i < size; i++)
        p[i] = (unsigned char)(i * 7);
    while (size < (1u << 20)) {
        p = realloc(p, size * 2);
        if (!p) {
            puts("realloc failed");
            return 1;
        }
        for (size_t i = size; i < size * 2; i++)
            p[i] = (unsigned char)(i * 7);
        size *= 2;
    }
    unsigned long h = 0;
    for (size_t i = 0; i < size; i++)
        h = h * 31 + p[i];
    printf("grown to %zu bytes: %016lx\n", size, h);
    free(p);

    // A large block: 64 MiB, all zero.
    size_t big = (size_t)64 << 20;
    unsigned char *z = calloc(big, 1);
    if (!z) {
        puts("calloc failed");
        return 1;
    }
    unsigned long nonzero = 0;
    for (size_t i = 0; i < big; i += 4096)
        nonzero += z[i];
    z[big - 1] = 42;
    printf("large: %lu bytes not zero, the last one now %d\n", nonzero, z[big - 1]);
    free(z);

    // The same again: the memory comes back fresh.
    z = calloc(big, 1);
    printf("again: the last one is %d\n", z ? z[big - 1] : -1);
    free(z);

    // More than the tenant's region holds. Through `sink`, so that the
    // compiler cannot answer for the system.
    sink = malloc((size_t)5 << 30);
    printf("5 GiB: %s\n", sink ? "granted" : "refused");
    return 0;
}
