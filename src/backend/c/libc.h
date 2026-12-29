/* What generated C uses of libc. No system headers: nothing can clash with
 * the extern functions of a program. */
typedef unsigned char u8;
typedef _Bool qbool;
typedef __SIZE_TYPE__ qsize;
/* Memory behind a raw pointer or in a struct: any type may view it. Slice
 * elements have types of their own, see `alias.rs`. */
#define QANY __attribute__((may_alias))
typedef long long QANY many;
typedef double QANY mdouble;
typedef void *QANY mptr;
#define QSTR2(x) #x
#define QSTR(x) QSTR2(x)
#define QSYM(name) __asm__(QSTR(__USER_LABEL_PREFIX__) name)

int printf(const char *, ...);
void *calloc(qsize, qsize);
void *malloc(qsize);
void free(void *);
void *memcpy(void *, const void *, qsize);
qsize strlen(const char *);
int strcmp(const char *, const char *);
__attribute__((noreturn)) void exit(int);
