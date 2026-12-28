// A shell on a pseudo-terminal. Reads never block and wake the event loop once
// per batch. Writes go through a queue so a large paste cannot freeze the UI.
#import <Foundation/Foundation.h>
#include <libproc.h>
#include <poll.h>
#include <pwd.h>
#include <sys/ioctl.h>
#include <sys/wait.h>
#include <termios.h>
#include <util.h>

extern char **environ;
void term_wake(void);

typedef struct {
    int fd;
    pid_t pid;
    dispatch_source_t source;
    dispatch_queue_t writes;
    BOOL armed;
    _Atomic BOOL closing;
} Pty;

static char **environment(const char *shell) {
    NSMutableDictionary *env = [[NSProcessInfo.processInfo.environment mutableCopy] autorelease];
    env[@"TERM"] = @"xterm-256color";
    env[@"COLORTERM"] = @"truecolor";
    env[@"TERM_PROGRAM"] = @"Lemma";
    env[@"TERM_PROGRAM_VERSION"] = @"0.1.0";
    NSString *executable = NSBundle.mainBundle.executablePath;
    if (executable) env[@"LEMMA"] = executable;
    env[@"SHELL"] = [NSString stringWithUTF8String:shell];
    for (NSString *key in @[@"TERM_SESSION_ID", @"TERMINFO", @"COLUMNS", @"LINES"]) [env removeObjectForKey:key];
    if (!env[@"LANG"] && !env[@"LC_ALL"]) env[@"LANG"] = @"en_US.UTF-8";
    char **list = calloc(env.count + 1, sizeof(char *));
    int i = 0;
    for (NSString *key in env)
        list[i++] = strdup([NSString stringWithFormat:@"%@=%@", key, env[key]].UTF8String);
    return list;
}

static struct winsize dimensions(int64_t cols, int64_t rows, int64_t w, int64_t h) {
    return (struct winsize){.ws_row = rows, .ws_col = cols,
        .ws_xpixel = MIN(UINT16_MAX, cols * w), .ws_ypixel = MIN(UINT16_MAX, rows * h)};
}

Pty *pty_open(int64_t cols, int64_t rows, int64_t w, int64_t h, const char *command, const char *cwd) {
    @autoreleasepool {
        struct passwd *user = getpwuid(getuid());
        const char *shell = getenv("SHELL");
        if (!shell || !*shell) shell = user && user->pw_shell ? user->pw_shell : "/bin/zsh";
        const char *home = getenv("HOME") ?: (user ? user->pw_dir : "/");
        const char *dir = cwd && *cwd && access(cwd, X_OK) == 0 ? cwd : home;
        // Everything that allocates happens before the fork.
        char *path = strdup(shell);
        char *base = strrchr(path, '/');
        char login[256];
        snprintf(login, sizeof(login), "-%s", base ? base + 1 : path);
        BOOL custom = command && *command;
        char *plain[] = {login, NULL};
        char *run[] = {login, "-c", (char *)command, NULL};
        char **argv = custom ? run : plain;
        char **env = environment(path);
        struct winsize size = dimensions(cols, rows, w, h);
        int fd = -1;
        pid_t pid = forkpty(&fd, NULL, NULL, &size);
        if (pid == 0) {
            // Whoever launched the terminal may have blocked or ignored signals.
            sigset_t none;
            sigemptyset(&none);
            sigprocmask(SIG_SETMASK, &none, NULL);
            for (int s = 1; s < NSIG; s++) signal(s, SIG_DFL);
            if (chdir(dir)) (void)chdir("/");
            execve(path, argv, env);
            _exit(127);
        }
        for (int i = 0; env[i]; i++) free(env[i]);
        free(env);
        free(path);
        if (pid < 0) return NULL;
        struct termios tio;
        if (!tcgetattr(fd, &tio)) {
            tio.c_iflag |= IUTF8;
            tcsetattr(fd, TCSANOW, &tio);
        }
        fcntl(fd, F_SETFD, FD_CLOEXEC);
        fcntl(fd, F_SETFL, O_NONBLOCK);
        Pty *p = calloc(1, sizeof(*p));
        p->fd = fd;
        p->pid = pid;
        p->armed = YES;
        p->writes = dispatch_queue_create("lemma.pty", DISPATCH_QUEUE_SERIAL);
        p->source = dispatch_source_create(DISPATCH_SOURCE_TYPE_READ, fd, 0, dispatch_get_main_queue());
        dispatch_source_set_event_handler(p->source, ^{
            // Readable stays true until QED drains it, so pause until then.
            if (p->armed) {
                p->armed = NO;
                dispatch_suspend(p->source);
                term_wake();
            }
        });
        dispatch_resume(p->source);
        return p;
    }
}

// Bytes read, 0 when there is nothing within `wait` ms, or -1 after the shell exits.
int64_t pty_read(Pty *p, uint8_t *dst, int64_t n, int64_t wait) {
    if (!p) return -1;
    ssize_t got;
    do got = read(p->fd, dst, n); while (got < 0 && errno == EINTR);
    if (got < 0 && errno == EAGAIN && wait > 0) {
        struct pollfd ready = {.fd = p->fd, .events = POLLIN};
        poll(&ready, 1, (int)wait);
        got = read(p->fd, dst, n);
    }
    if (got > 0) return got;
    if (got < 0 && errno == EAGAIN) {
        if (!p->armed) {
            p->armed = YES;
            dispatch_resume(p->source);
        }
        return 0;
    }
    return -1;
}

void pty_write(Pty *p, const uint8_t *src, int64_t n) {
    if (!p || n <= 0) return;
    uint8_t *copy = malloc(n);
    memcpy(copy, src, n);
    dispatch_async(p->writes, ^{
        int64_t done = 0;
        while (done < n && !p->closing) {
            ssize_t put = write(p->fd, copy + done, n - done);
            if (put > 0) done += put;
            else if (put < 0 && errno == EAGAIN) {
                struct pollfd wait = {.fd = p->fd, .events = POLLOUT};
                poll(&wait, 1, 100);
            } else if (put < 0 && errno != EINTR) break;
        }
        free(copy);
    });
}

void pty_resize(Pty *p, int64_t cols, int64_t rows, int64_t w, int64_t h) {
    if (!p) return;
    struct winsize size = dimensions(cols, rows, w, h);
    ioctl(p->fd, TIOCSWINSZ, &size);
}

// Whether something other than the shell is in the foreground.
int64_t pty_busy(Pty *p) {
    if (!p) return 0;
    pid_t group = tcgetpgrp(p->fd);
    return group > 0 && group != p->pid;
}

// The shell's directory, for opening a new tab beside it.
const char *pty_cwd(Pty *p) {
    static char path[MAXPATHLEN];
    struct proc_vnodepathinfo info;
    path[0] = 0;
    if (p && proc_pidinfo(p->pid, PROC_PIDVNODEPATHINFO, 0, &info, sizeof(info)) == sizeof(info))
        strlcpy(path, info.pvi_cdir.vip_path, sizeof(path));
    return path;
}

void pty_close(Pty *p) {
    if (!p) return;
    p->closing = YES;
    kill(-p->pid, SIGHUP);
    if (!p->armed) dispatch_resume(p->source);
    // The source must let go of the descriptor before it is closed, and the
    // write queue must finish with both.
    dispatch_source_set_cancel_handler(p->source, ^{
        dispatch_async(p->writes, ^{
            close(p->fd);
            dispatch_async(dispatch_get_global_queue(QOS_CLASS_UTILITY, 0), ^{
                waitpid(p->pid, NULL, 0);
                dispatch_release(p->source);
                dispatch_release(p->writes);
                free(p);
            });
        });
    });
    p->armed = NO;
    dispatch_source_cancel(p->source);
}
