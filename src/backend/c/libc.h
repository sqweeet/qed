/* What generated C uses of libc. No system headers: nothing can clash with
 * the extern functions of a program. */
typedef unsigned char u8;
typedef _Bool qbool;
typedef __SIZE_TYPE__ qsize;
/* Memory behind a raw pointer or in a struct: any type may view it. Slice
 * elements have types of their own, see `alias.rs`. A cast can also lead to an
 * odd address: std/map reads eight bytes of a text at once. */
#define QANY __attribute__((may_alias))
#define QRAW __attribute__((may_alias, aligned(1)))
typedef long long QRAW many;
typedef double QRAW mdouble;
typedef void *QRAW mptr;
typedef signed char QRAW mi8;
typedef short QRAW mi16;
typedef unsigned short QRAW mu16;
typedef int QRAW mi32;
typedef unsigned QRAW mu32;
typedef float QRAW mf32;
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

/* The same as `runtime/say.h`, with names that no program has. */
int qed_fflush(void *) QSYM("fflush");
int qed_fputs(const char *, void *) QSYM("fputs");
#if defined(_WIN32)
void *qed_stream(unsigned) QSYM("__acrt_iob_func");
#define QED_STDOUT qed_stream(1)
#elif defined(__APPLE__)
extern void *qed_stdout QSYM("__stdoutp");
extern void *qed_stderr QSYM("__stderrp");
#define QED_STDOUT qed_stdout
#define QED_STDERR qed_stderr
#else
extern void *qed_stdout QSYM("stdout");
extern void *qed_stderr QSYM("stderr");
#define QED_STDOUT qed_stdout
#define QED_STDERR qed_stderr
#endif
static inline void qed_say(const char *m) {
    qed_fflush(QED_STDOUT);
#if defined(_WIN32)
    qed_whole(m, strlen(m));
#else
    qed_fputs(m, QED_STDERR);
#endif
}
