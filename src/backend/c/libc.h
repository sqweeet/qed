/* What generated C uses of libc. No system headers: nothing can clash with
 * the extern functions of a program. */
typedef unsigned char u8;
typedef _Bool qbool;
typedef __SIZE_TYPE__ qsize;
#define QSTR2(x) #x
#define QSTR(x) QSTR2(x)
#define QSYM(name) __asm__(QSTR(__USER_LABEL_PREFIX__) name)

int printf(const char *, ...);
void *calloc(qsize, qsize);
void free(void *);
void *memcpy(void *, const void *, qsize);
qsize strlen(const char *);
int strcmp(const char *, const char *);
__attribute__((noreturn)) void exit(int);
