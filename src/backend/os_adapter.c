/* Process adapter for QED std/os: arguments, environment, running commands. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE /* environ, F_DUPFD_CLOEXEC and setenv under -std=c99 */
#endif
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#include <direct.h>
#else
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>
#endif
#ifdef __APPLE__
#include <crt_externs.h>
#elif !defined(_WIN32)
extern char **environ;
#endif
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void *qed_os_grow(void *old, size_t size) {
    void *memory = realloc(old, size);
    if (!memory) abort();
    return memory;
}

/* One thread at a time changes or reads what the whole process has once: the
 * environment, inherited handles and the action of a signal. */
#ifdef _WIN32
static SRWLOCK qed_os_gate = SRWLOCK_INIT;
static void qed_os_enter(void) { AcquireSRWLockExclusive(&qed_os_gate); }
static void qed_os_leave(void) { ReleaseSRWLockExclusive(&qed_os_gate); }
#else
static pthread_mutex_t qed_os_gate = PTHREAD_MUTEX_INITIALIZER;
static void qed_os_enter(void) { pthread_mutex_lock(&qed_os_gate); }
static void qed_os_leave(void) { pthread_mutex_unlock(&qed_os_gate); }
#endif

/* The arguments of this process with the program name first. */
char **qed_os_args(int64_t *count) {
#if defined(_WIN32)
    *count = __argc;
    return __argv;
#elif defined(__APPLE__)
    *count = *_NSGetArgc();
    return *_NSGetArgv();
#else
    static char **args;
    static int64_t total;
    qed_os_enter();
    if (!args) {
        FILE *file = fopen("/proc/self/cmdline", "rb");
        char *text = NULL;
        size_t length = 0, room = 0, got = 0;
        do {
            length += got;
            if (room - length < 2) text = qed_os_grow(text, room = room * 2 + 4096);
            got = file ? fread(text + length, 1, room - length - 1, file) : 0;
        } while (got > 0);
        if (file) fclose(file);
        text[length] = 0;
        size_t slots = 1;
        for (size_t i = 0; i < length; i++) slots += text[i] == 0;
        args = qed_os_grow(NULL, slots * sizeof(char *));
        for (size_t at = 0; at < length; at += strlen(text + at) + 1) args[total++] = text + at;
    }
    *count = total;
    qed_os_leave();
    return args;
#endif
}

/* A copy of the variable for the caller to free, or NULL. */
char *qed_os_get_env(const char *name) {
    qed_os_enter();
    const char *value = getenv(name);
    char *copy = NULL;
    if (value) {
        size_t size = strlen(value) + 1;
        copy = memcpy(qed_os_grow(NULL, size), value, size);
    }
    qed_os_leave();
    return copy;
}

/* Returns 1 when the variable is set to `value`, or removed for NULL. */
int qed_os_set_env(const char *name, const char *value) {
    if (!name[0] || strchr(name, '=')) return 0;
    qed_os_enter();
#ifdef _WIN32
    int failed = _putenv_s(name, value ? value : "") != 0;
#else
    int failed = (value ? setenv(name, value, 1) : unsetenv(name)) != 0;
#endif
    qed_os_leave();
    return !failed;
}

/* The working directory for the caller to free, or NULL. */
char *qed_os_cwd(void) {
    size_t room = 256;
    char *path = NULL;
    for (;;) {
        path = qed_os_grow(path, room);
#ifdef _WIN32
        if (_getcwd(path, (int)room)) return path;
#else
        if (getcwd(path, room)) return path;
#endif
        if (errno != ERANGE) break;
        room *= 2;
    }
    free(path);
    return NULL;
}

int qed_os_set_cwd(const char *path) {
#ifdef _WIN32
    return _chdir(path) == 0;
#else
    return chdir(path) == 0;
#endif
}

/* --- Running a command --- */

typedef struct QedOsText {
    char *data;
    size_t length, room;
} QedOsText;

typedef struct QedOsRun {
    int64_t error; /* 0 finished, 1 no such program, 2 not allowed, 3 failed */
    int64_t status;
    QedOsText out, err;
} QedOsRun;

static char *qed_os_space(QedOsText *text, size_t extra) {
    if (text->room - text->length <= extra) {
        text->room = text->room * 2 + extra + 1;
        text->data = qed_os_grow(text->data, text->room);
    }
    return text->data + text->length;
}

int64_t qed_os_run_error(QedOsRun *run) { return run->error; }
int64_t qed_os_run_status(QedOsRun *run) { return run->status; }

/* Hands the collected bytes over, ended by a zero that *length leaves out. */
char *qed_os_run_text(QedOsRun *run, int64_t stream, int64_t *length) {
    QedOsText *text = stream == 2 ? &run->err : &run->out;
    *qed_os_space(text, 0) = 0;
    char *data = text->data;
    *length = (int64_t)text->length;
    memset(text, 0, sizeof *text);
    return data;
}

void qed_os_run_free(QedOsRun *run) {
    free(run->out.data);
    free(run->err.data);
    free(run);
}

#ifdef _WIN32

/* One argument the way CommandLineToArgvW and the C runtime read it back. */
static void qed_os_quote(QedOsText *line, const char *arg) {
    if (line->length) *qed_os_space(line, 1) = ' ', line->length++;
    if (arg[0] && !strpbrk(arg, " \t\n\v\"")) {
        size_t length = strlen(arg);
        memcpy(qed_os_space(line, length), arg, length);
        line->length += length;
        return;
    }
    char *at = qed_os_space(line, 2 * strlen(arg) + 2), *start = at;
    *at++ = '"';
    for (size_t slashes = 0;; arg++) {
        if (*arg == '\\') {
            slashes++;
        } else {
            /* Backslashes count double before a quote, also the closing one. */
            if (!*arg || *arg == '"') memset(at, '\\', slashes), at += slashes;
            slashes = 0;
            if (!*arg) break;
            if (*arg == '"') *at++ = '\\';
        }
        *at++ = *arg;
    }
    *at++ = '"';
    line->length += (size_t)(at - start);
}

typedef struct QedOsReader {
    HANDLE pipe;
    QedOsText *text;
} QedOsReader;

static DWORD WINAPI qed_os_reader(LPVOID data) {
    QedOsReader *reader = data;
    DWORD got;
    /* Zero bytes only mean that the child wrote nothing once. At the end of the
     * pipe ReadFile fails. */
    while (ReadFile(reader->pipe, qed_os_space(reader->text, 65536), 65536, &got, NULL))
        reader->text->length += got;
    return 0;
}

QedOsRun *qed_os_run(char **args, int64_t count, const char *input) {
    QedOsRun *run = qed_os_grow(NULL, sizeof *run);
    memset(run, 0, sizeof *run);
    run->error = 3;
    /* cmd.exe reads the arguments of a batch file by other rules, which would
     * let an argument run commands. */
    size_t name = strlen(args[0]);
    if (!name) return run->error = 1, run;
    if (name > 4 && (!_stricmp(args[0] + name - 4, ".bat") || !_stricmp(args[0] + name - 4, ".cmd")))
        return run->error = 2, run;
    QedOsText line = {0};
    for (int64_t i = 0; i < count; i++) qed_os_quote(&line, args[i]);
    *qed_os_space(&line, 0) = 0;

    SECURITY_ATTRIBUTES inherit = {sizeof inherit, NULL, TRUE};
    HANDLE ours[3] = {0}, theirs[3] = {0};
    int ready = 1;
    fflush(NULL);
    /* Another program started now would keep our pipes open. */
    qed_os_enter();
    for (int i = 0; i < 3 && ready; i++) {
        ready = CreatePipe(i ? &ours[i] : &theirs[i], i ? &theirs[i] : &ours[i], &inherit, 0) &&
                SetHandleInformation(ours[i], HANDLE_FLAG_INHERIT, 0);
    }
    STARTUPINFOA startup;
    PROCESS_INFORMATION process;
    memset(&startup, 0, sizeof startup);
    startup.cb = sizeof startup;
    startup.dwFlags = STARTF_USESTDHANDLES;
    startup.hStdInput = theirs[0];
    startup.hStdOutput = theirs[1];
    startup.hStdError = theirs[2];
    if (ready && !CreateProcessA(NULL, line.data, NULL, NULL, TRUE, 0, NULL, NULL, &startup, &process)) {
        DWORD code = GetLastError();
        ready = 0;
        if (code == ERROR_FILE_NOT_FOUND || code == ERROR_PATH_NOT_FOUND) run->error = 1;
        if (code == ERROR_ACCESS_DENIED || code == ERROR_BAD_EXE_FORMAT) run->error = 2;
    }
    for (int i = 0; i < 3; i++) if (theirs[i]) CloseHandle(theirs[i]);
    qed_os_leave();
    if (ready) {
        QedOsReader out = {ours[1], &run->out}, err = {ours[2], &run->err};
        HANDLE readers[2] = {CreateThread(NULL, 0, qed_os_reader, &out, 0, NULL),
                             CreateThread(NULL, 0, qed_os_reader, &err, 0, NULL)};
        if (!readers[0] || !readers[1]) abort();
        size_t left = strlen(input);
        DWORD sent;
        while (left && WriteFile(ours[0], input, left > 65536 ? 65536 : (DWORD)left, &sent, NULL))
            input += sent, left -= sent;
        CloseHandle(ours[0]);
        ours[0] = NULL;
        for (int i = 0; i < 2; i++) WaitForSingleObject(readers[i], INFINITE), CloseHandle(readers[i]);
        WaitForSingleObject(process.hProcess, INFINITE);
        DWORD status = 0;
        GetExitCodeProcess(process.hProcess, &status);
        run->status = (int64_t)status;
        run->error = 0;
        CloseHandle(process.hThread);
        CloseHandle(process.hProcess);
    }
    for (int i = 0; i < 3; i++) if (ours[i]) CloseHandle(ours[i]);
    free(line.data);
    return run;
}

#else

/* A pipe that new processes do not inherit and that stays clear of the
 * standard descriptors even when the program has closed those. */
static int qed_os_pipe(int ends[2]) {
    int raw[2];
    if (pipe(raw) != 0) return 0;
    ends[0] = fcntl(raw[0], F_DUPFD_CLOEXEC, 3);
    ends[1] = fcntl(raw[1], F_DUPFD_CLOEXEC, 3);
    close(raw[0]);
    close(raw[1]);
    return ends[0] >= 0 && ends[1] >= 0;
}

static void qed_os_close(int *fd) {
    if (*fd >= 0) close(*fd);
    *fd = -1;
}

/* Feeds the child and collects both outputs at the same time, so no pipe can
 * fill up while the other side waits. */
static void qed_os_talk(QedOsRun *run, int feed, int out, int err, const char *input) {
    size_t left = strlen(input);
    fcntl(feed, F_SETFL, O_NONBLOCK);
    struct pollfd fds[3] = {{feed, POLLOUT, 0}, {out, POLLIN, 0}, {err, POLLIN, 0}};
    QedOsText *texts[3] = {NULL, &run->out, &run->err};
    if (!left) qed_os_close(&fds[0].fd);
    while (fds[0].fd >= 0 || fds[1].fd >= 0 || fds[2].fd >= 0) {
        if (poll(fds, 3, -1) < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (fds[0].fd >= 0 && fds[0].revents) {
            ssize_t sent = write(fds[0].fd, input, left);
            if (sent > 0) input += sent, left -= (size_t)sent;
            if (!left || (sent < 0 && errno != EAGAIN && errno != EINTR)) qed_os_close(&fds[0].fd);
        }
        for (int i = 1; i < 3; i++) {
            if (fds[i].fd < 0 || !fds[i].revents) continue;
            ssize_t got = read(fds[i].fd, qed_os_space(texts[i], 65536), 65536);
            if (got > 0) texts[i]->length += (size_t)got;
            else if (got == 0 || errno != EINTR) qed_os_close(&fds[i].fd);
        }
    }
    for (int i = 0; i < 3; i++) qed_os_close(&fds[i].fd);
}

/* A child that stops reading must not kill this process. The first of several
 * threads that talk to one saves the action, the last one restores it. */
static void qed_os_ignore_pipe(int start) {
    static struct sigaction before;
    static int talking;
    qed_os_enter();
    if (start && talking++ == 0) {
        struct sigaction ignore;
        memset(&ignore, 0, sizeof ignore);
        ignore.sa_handler = SIG_IGN;
        sigaction(SIGPIPE, &ignore, &before);
    }
    if (!start && --talking == 0) sigaction(SIGPIPE, &before, NULL);
    qed_os_leave();
}

/* Runs args[0] from PATH and waits for it. `input` becomes its stdin. */
QedOsRun *qed_os_run(char **args, int64_t count, const char *input) {
    QedOsRun *run = qed_os_grow(NULL, sizeof *run);
    memset(run, 0, sizeof *run);
    run->error = 3;
    char **argv = qed_os_grow(NULL, ((size_t)count + 1) * sizeof(char *));
    memcpy(argv, args, (size_t)count * sizeof(char *));
    argv[count] = NULL;

    int feed[2] = {-1, -1}, out[2] = {-1, -1}, err[2] = {-1, -1};
    if (qed_os_pipe(feed) && qed_os_pipe(out) && qed_os_pipe(err)) {
        posix_spawn_file_actions_t actions;
        posix_spawnattr_t attributes;
        sigset_t signals;
        posix_spawn_file_actions_init(&actions);
        posix_spawn_file_actions_adddup2(&actions, feed[0], 0);
        posix_spawn_file_actions_adddup2(&actions, out[1], 1);
        posix_spawn_file_actions_adddup2(&actions, err[1], 2);
        /* The child must not inherit an ignored SIGPIPE. */
        posix_spawnattr_init(&attributes);
        sigemptyset(&signals);
        sigaddset(&signals, SIGPIPE);
        posix_spawnattr_setsigdefault(&attributes, &signals);
        posix_spawnattr_setflags(&attributes, POSIX_SPAWN_SETSIGDEF);
        fflush(NULL);
        pid_t child;
        qed_os_enter();
#ifdef __APPLE__
        char **environment = *_NSGetEnviron();
#else
        char **environment = environ;
#endif
        int code = posix_spawnp(&child, argv[0], &actions, &attributes, argv, environment);
        qed_os_leave();
        posix_spawn_file_actions_destroy(&actions);
        posix_spawnattr_destroy(&attributes);
        qed_os_close(&feed[0]);
        qed_os_close(&out[1]);
        qed_os_close(&err[1]);
        if (code == 0) {
            qed_os_ignore_pipe(1);
            qed_os_talk(run, feed[1], out[0], err[0], input);
            qed_os_ignore_pipe(0);
            feed[1] = out[0] = err[0] = -1;
            int status = 0;
            pid_t done;
            while ((done = waitpid(child, &status, 0)) < 0 && errno == EINTR) {}
            if (done == child) {
                run->error = 0;
                run->status = WIFSIGNALED(status) ? 128 + WTERMSIG(status) : WEXITSTATUS(status);
            }
        } else if (code == ENOENT || code == ENOTDIR) {
            run->error = 1;
        } else if (code == EACCES || code == EPERM || code == ENOEXEC) {
            run->error = 2;
        }
    }
    for (int i = 0; i < 2; i++) qed_os_close(&feed[i]), qed_os_close(&out[i]), qed_os_close(&err[i]);
    free(argv);
    return run;
}

#endif

/* ---- Being asked to stop ---- */

static int qed_os_stops;

/* The first request is only noted. The second one ends the program: it may
 * hang in what it does to stop. */
#ifdef _WIN32
static BOOL WINAPI qed_os_on_stop(DWORD event) {
    (void)event;
    return __atomic_fetch_add(&qed_os_stops, 1, __ATOMIC_RELAXED) == 0;
}
#else
static void qed_os_on_stop(int number) {
    if (__atomic_fetch_add(&qed_os_stops, 1, __ATOMIC_RELAXED) > 0) _exit(128 + number);
}
#endif

_Bool qed_os_catch_stop(void) {
#ifdef _WIN32
    return SetConsoleCtrlHandler(qed_os_on_stop, TRUE) != 0;
#else
    struct sigaction action;
    memset(&action, 0, sizeof action);
    action.sa_handler = qed_os_on_stop;
    action.sa_flags = SA_RESTART;
    sigemptyset(&action.sa_mask);
    return sigaction(SIGINT, &action, NULL) == 0 && sigaction(SIGTERM, &action, NULL) == 0;
#endif
}

_Bool qed_os_stop_requested(void) { return __atomic_load_n(&qed_os_stops, __ATOMIC_RELAXED) > 0; }
