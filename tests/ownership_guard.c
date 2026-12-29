// Watches the allocations of a compiled QED program on macOS and Linux. It is
// loaded by tests/ownership.py with DYLD_INSERT_LIBRARIES or LD_PRELOAD.
//
// Freed blocks are never handed out again. They are filled with 0x55, unless
// GUARD_KEEP is set: comparing both runs shows reads of freed memory. The last
// line of stderr counts leaks, double frees and frees of foreign pointers, or
// tells the address of a crash.
#ifdef __APPLE__
#include <mach-o/dyld.h>
#include <mach-o/getsect.h>
#include <crt_externs.h>
#else
#define _GNU_SOURCE
#include <link.h>
#endif
#include <signal.h>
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

static unsigned long low, high;

#ifdef __APPLE__
static void find_program(void) {
    unsigned long size = 0;
    const struct mach_header_64 *header = (const void *)_NSGetMachExecuteHeader();
    low = (unsigned long)getsectiondata(header, "__TEXT", "__text", &size);
    high = low + size;
}
#else
// The functions of glibc behind the ones that this file replaces.
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void __libc_free(void *);
#define malloc __libc_malloc
#define calloc __libc_calloc
#define free __libc_free

// The first object of the list is the program.
static int find_code(struct dl_phdr_info *info, size_t size, void *data) {
    (void)size, (void)data;
    for (int i = 0; i < info->dlpi_phnum; i++) {
        const ElfW(Phdr) *part = &info->dlpi_phdr[i];
        if (part->p_type == PT_LOAD && part->p_flags & PF_X) {
            low = info->dlpi_addr + part->p_vaddr;
            high = low + part->p_memsz;
        }
    }
    return 1;
}

static void find_program(void) { dl_iterate_phdr(find_code, 0); }
#endif

// Only the program itself is watched, not the C library it calls.
static int from_program(void *caller) {
    if (!high) find_program();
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

static void release(void *block, void *caller) {
    if (!block) return;
    Entry *entry = find(block, 0);
    if (!entry) {
        if (from_program(caller)) foreign++;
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

static void guard_free(void *block) { release(block, __builtin_return_address(0)); }

#ifdef __APPLE__
#define INTERPOSE(new, old) \
    __attribute__((used, section("__DATA,__interpose"))) static const void *pair_##old[2] = {(void *)new, (void *)old}
INTERPOSE(guard_malloc, malloc);
INTERPOSE(guard_calloc, calloc);
INTERPOSE(guard_free, free);
#else
#undef malloc
#undef calloc
#undef free
void *malloc(size_t size) __attribute__((alias("guard_malloc")));
void *calloc(size_t n, size_t size) __attribute__((alias("guard_calloc")));
void free(void *block) __attribute__((alias("guard_free")));

// A watched block never gets its old address back.
void *realloc(void *block, size_t size) {
    Entry *entry = block ? find(block, 0) : 0;
    void *caller = __builtin_return_address(0);
    if (!entry) return watch(__libc_realloc(block, size), size, block ? 0 : caller);
    void *moved = watch(__libc_malloc(size), size, caller);
    if (moved) {
        memcpy(moved, block, entry->size < size ? entry->size : size);
        release(block, caller);
    }
    return moved;
}
#endif

static void crashed(int signal, siginfo_t *info, void *context) {
    (void)signal, (void)context;
    unsigned long at = (unsigned long)info->si_addr;
#ifdef SI_KERNEL
    // Linux does not know the address if it is not a valid one, like 0x5555...
    if (info->si_code == SI_KERNEL) at = ~0ul;
#endif
    char line[80];
    write(2, line, snprintf(line, sizeof line, "\nguard fault=%lu\n", at));
    _exit(99);
}

// The handler has its own stack: a stack overflow is reported as well.
__attribute__((constructor)) static void watch_crashes(void) {
    static char space[1 << 16];
    stack_t stack = {.ss_sp = space, .ss_size = sizeof space};
    struct sigaction action = {.sa_sigaction = crashed, .sa_flags = SA_SIGINFO | SA_ONSTACK};
    sigaltstack(&stack, 0);
    int signals[] = {SIGSEGV, SIGBUS, SIGILL, SIGTRAP, SIGFPE};
    for (int i = 0; i < 5; i++) sigaction(signals[i], &action, 0);
}

__attribute__((destructor)) static void report(void) {
    char line[160];
    int size = snprintf(line, sizeof line, "\nguard leaked=%ld double=%ld foreign=%ld\n",
                        allocated - freed, doubled, foreign);
    write(2, line, size);
}
