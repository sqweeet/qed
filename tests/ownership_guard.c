// Watches the allocations of a compiled QED program on macOS. It is loaded with
// DYLD_INSERT_LIBRARIES by tests/ownership.py.
//
// Freed blocks are never handed out again. They are filled with 0x55, unless
// GUARD_KEEP is set: comparing both runs shows reads of freed memory. The last
// line of stderr counts leaks, double frees and frees of foreign pointers.
#include <mach-o/dyld.h>
#include <mach-o/getsect.h>
#include <crt_externs.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define CAPACITY (1u << 21)
typedef struct {
    void *block;
    size_t size;
    char live;
} Entry;

static Entry *table;
static long allocated, freed, doubled, foreign;
static int keep = -1;

// Only the program itself is watched, not the C library it calls.
static int from_program(void *caller) {
    static unsigned long low, high;
    if (!high) {
        unsigned long size = 0;
        const struct mach_header_64 *header = (const void *)_NSGetMachExecuteHeader();
        low = (unsigned long)getsectiondata(header, "__TEXT", "__text", &size);
        high = low + size;
    }
    return (unsigned long)caller >= low && (unsigned long)caller < high;
}

static Entry *find(void *block, int add) {
    if (!table) {
        table = mmap(0, sizeof(Entry) * CAPACITY, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
        keep = getenv("GUARD_KEEP") != 0;
    }
    unsigned long at = ((unsigned long)block >> 4) * 0x9E3779B97F4A7C15ul >> 43;
    for (;; at++) {
        Entry *entry = &table[at & (CAPACITY - 1)];
        if (entry->block == block) return entry;
        if (!entry->block) {
            if (!add) return 0;
            entry->block = block;
            return entry;
        }
    }
}

static void *watch(void *block, size_t size, void *caller) {
    if (block && from_program(caller)) {
        Entry *entry = find(block, 1);
        entry->size = size;
        entry->live = 1;
        allocated++;
    }
    return block;
}

static void *guard_malloc(size_t size) { return watch(malloc(size), size, __builtin_return_address(0)); }
static void *guard_calloc(size_t n, size_t size) {
    return watch(calloc(n, size), n * size, __builtin_return_address(0));
}

static void guard_free(void *block) {
    if (!block) return;
    Entry *entry = find(block, 0);
    if (!entry) {
        if (from_program(__builtin_return_address(0))) foreign++;
        else free(block);
        return;
    }
    if (!entry->live) {
        doubled++;
        return;
    }
    entry->live = 0;
    freed++;
    if (!keep) memset(block, 0x55, entry->size);
}

#define INTERPOSE(new, old) \
    __attribute__((used, section("__DATA,__interpose"))) static const void *pair_##old[2] = {(void *)new, (void *)old}
INTERPOSE(guard_malloc, malloc);
INTERPOSE(guard_calloc, calloc);
INTERPOSE(guard_free, free);

__attribute__((destructor)) static void report(void) {
    char line[160];
    int size = snprintf(line, sizeof line, "\nguard leaked=%ld double=%ld foreign=%ld\n",
                        allocated - freed, doubled, foreign);
    write(2, line, size);
}
