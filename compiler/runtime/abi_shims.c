/*
 * Portable OS & struct-ABI shims for the Glorious standard library and driver
 * (`compiler/runtime/abi_shims.c`).
 *
 * Eliminates hardcoded x86-64 glibc byte offsets for `struct stat`, `struct dirent`,
 * `struct epoll_event`, `struct itimerspec`, `struct passwd`, `pthread_mutex_t`,
 * `pthread_cond_t`, and Linux-only syscalls (`memfd_create`, `fork`, `getrandom`,
 * `/proc/self/cmdline`, `/proc/self/exe`), enabling clean native builds across
 * x86-64/aarch64 Linux (glibc/musl/Android), macOS, and Windows (MinGW/UCRT).
 */

#if !defined(_WIN32)
#  if defined(__linux__) && !defined(_GNU_SOURCE)
#    define _GNU_SOURCE
#  endif
#  if !defined(_POSIX_C_SOURCE)
#    define _POSIX_C_SOURCE 200809L
#  endif
#  if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#    define _DARWIN_C_SOURCE
#  endif
#endif

#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <errno.h>

#if defined(_WIN32)
#  define WIN32_LEAN_AND_MEAN
#  define SECURITY_WIN32
#  include <winsock2.h>
#  include <ws2tcpip.h>
#  include <windows.h>
#  include <bcrypt.h>
#  include <sspi.h>
#  include <schannel.h>
#  include <wincrypt.h>
#  include <io.h>
#  include <fcntl.h>
#  include <direct.h>
#  include <sys/stat.h>
#else
#  include <unistd.h>
#  include <fcntl.h>
#  include <dirent.h>
#  include <signal.h>
#  include <time.h>
#  include <pwd.h>
#  include <poll.h>
#  include <pthread.h>
#  include <dlfcn.h>
#  include <sys/types.h>
#  include <sys/stat.h>
#  include <sys/time.h>
#  include <sys/wait.h>
#  include <sys/socket.h>
#  include <netinet/in.h>
#  include <netinet/tcp.h>
#  include <netdb.h>
#  if defined(__linux__)
#    include <sys/epoll.h>
#    include <sys/eventfd.h>
#    include <sys/timerfd.h>
#    include <sys/random.h>
#    include <sys/mman.h>
#  endif
#  if defined(__APPLE__)
#    include <mach-o/dyld.h>
#    include <crt_externs.h>
#  endif
extern char **environ;
#endif

/* ============================================================================
 * Platform detection & self executable path
 * ============================================================================ */

int32_t glo_abi_is_windows(void) {
#if defined(_WIN32)
    return 1;
#else
    return 0;
#endif
}

int32_t glo_abi_self_exe(char *buf, size_t cap) {
    if (!buf || cap < 2) return -1;
#if defined(_WIN32)
    DWORD n = GetModuleFileNameA(NULL, buf, (DWORD)(cap - 1));
    if (n == 0 || n >= (DWORD)(cap - 1)) return -1;
    buf[n] = '\0';
    return (int32_t)n;
#elif defined(__linux__)
    ssize_t n = readlink("/proc/self/exe", buf, cap - 1);
    if (n < 0) return -1;
    buf[n] = '\0';
    return (int32_t)n;
#elif defined(__APPLE__)
    uint32_t sz = (uint32_t)cap;
    if (_NSGetExecutablePath(buf, &sz) != 0) return -1;
    return (int32_t)strlen(buf);
#else
    (void)buf; (void)cap;
    return -1;
#endif
}

/* ============================================================================
 * Windows error helper
 * ============================================================================ */

#if defined(_WIN32)
static void glo_win_set_errno(DWORD err) {
    switch (err) {
        case ERROR_FILE_NOT_FOUND:
        case ERROR_PATH_NOT_FOUND:
            errno = ENOENT; break;
        case ERROR_ACCESS_DENIED:
        case ERROR_SHARING_VIOLATION:
            errno = EACCES; break;
        case ERROR_ALREADY_EXISTS:
        case ERROR_FILE_EXISTS:
            errno = EEXIST; break;
        case ERROR_DIRECTORY:
            errno = ENOTDIR; break;
        case ERROR_DIR_NOT_EMPTY:
            errno = ENOTEMPTY; break;
        case ERROR_INVALID_PARAMETER:
        case ERROR_INVALID_NAME:
            errno = EINVAL; break;
        case ERROR_NOT_ENOUGH_MEMORY:
        case ERROR_OUTOFMEMORY:
            errno = ENOMEM; break;
        default:
            errno = EIO; break;
    }
}

static int64_t glo_filetime_to_unix_ns(FILETIME ft) {
    uint64_t ticks = ((uint64_t)ft.dwHighDateTime << 32) | (uint64_t)ft.dwLowDateTime;
    const uint64_t EPOCH_DIFF = 116444736000000000ULL;
    if (ticks < EPOCH_DIFF) return 0;
    return (int64_t)((ticks - EPOCH_DIFF) * 100ULL);
}
#endif

/* ============================================================================
 * File, directory, metadata & copy shims
 * ============================================================================ */

int32_t glo_abi_open(const char *path, int32_t mode) {
#if defined(_WIN32)
    int flags = _O_BINARY;
    int pmode = _S_IREAD | _S_IWRITE;
    switch (mode) {
        case 0: flags |= _O_RDONLY; break;
        case 1: flags |= _O_WRONLY | _O_CREAT | _O_TRUNC; break;
        case 2: flags |= _O_RDWR; break;
        case 3: flags |= _O_WRONLY | _O_CREAT | _O_APPEND; break;
        default: flags |= _O_WRONLY | _O_CREAT | _O_EXCL; break;
    }
    return (int32_t)_open(path, flags, pmode);
#else
    int flags = 0;
    switch (mode) {
        case 0: flags = O_RDONLY; break;
        case 1: flags = O_WRONLY | O_CREAT | O_TRUNC; break;
        case 2: flags = O_RDWR; break;
        case 3: flags = O_WRONLY | O_CREAT | O_APPEND; break;
        default: flags = O_WRONLY | O_CREAT | O_EXCL; break;
    }
    return (int32_t)open(path, flags, 0644);
#endif
}

int32_t glo_abi_close(int32_t fd) {
#if defined(_WIN32)
    return (int32_t)_close(fd);
#else
    return (int32_t)close(fd);
#endif
}

int64_t glo_abi_lseek(int32_t fd, int64_t offset, int32_t whence) {
#if defined(_WIN32)
    return (int64_t)_lseeki64(fd, offset, whence);
#else
    return (int64_t)lseek(fd, (off_t)offset, whence);
#endif
}

int32_t glo_abi_fsync(int32_t fd) {
#if defined(_WIN32)
    return (int32_t)_commit(fd);
#else
    return (int32_t)fsync(fd);
#endif
}

int32_t glo_abi_mkdir(const char *path) {
#if defined(_WIN32)
    return (int32_t)_mkdir(path);
#else
    return (int32_t)mkdir(path, 0755);
#endif
}

int32_t glo_abi_unlink(const char *path) {
#if defined(_WIN32)
    return (int32_t)_unlink(path);
#else
    return (int32_t)unlink(path);
#endif
}

int32_t glo_abi_rmdir(const char *path) {
#if defined(_WIN32)
    return (int32_t)_rmdir(path);
#else
    return (int32_t)rmdir(path);
#endif
}

int32_t glo_abi_rename(const char *from, const char *to) {
#if defined(_WIN32)
    if (MoveFileExA(from, to, MOVEFILE_REPLACE_EXISTING | MOVEFILE_COPY_ALLOWED)) {
        return 0;
    }
    glo_win_set_errno(GetLastError());
    return -1;
#else
    return (int32_t)rename(from, to);
#endif
}

int32_t glo_abi_copy_file(const char *src, const char *dst) {
#if defined(_WIN32)
    if (CopyFileA(src, dst, FALSE)) return 0;
    glo_win_set_errno(GetLastError());
    return -1;
#else
    int in_fd = open(src, O_RDONLY);
    if (in_fd < 0) return -1;
    struct stat st;
    mode_t mode = 0644;
    if (fstat(in_fd, &st) == 0) {
        mode = st.st_mode & 0777;
    }
    int out_fd = open(dst, O_WRONLY | O_CREAT | O_TRUNC, mode);
    if (out_fd < 0) {
        int saved = errno;
        close(in_fd);
        errno = saved;
        return -1;
    }
    uint8_t buf[65536];
    int ok = 1;
    for (;;) {
        ssize_t n = read(in_fd, buf, sizeof(buf));
        if (n < 0) {
            if (errno == EINTR) continue;
            ok = 0;
            break;
        }
        if (n == 0) break;
        size_t off = 0;
        while (off < (size_t)n) {
            ssize_t w = write(out_fd, buf + off, (size_t)n - off);
            if (w < 0) {
                if (errno == EINTR) continue;
                ok = 0;
                break;
            }
            off += (size_t)w;
        }
        if (!ok) break;
    }
    int saved = errno;
    if (ok) (void)fchmod(out_fd, mode);
    close(in_fd);
    if (close(out_fd) < 0) {
        if (ok) { ok = 0; saved = errno; }
    }
    if (!ok) {
        errno = saved;
        return -1;
    }
    return 0;
#endif
}

/*
 * out6 layout (6 x int64_t = 48 bytes):
 *   out6[0]: kind (0=File, 1=Dir, 2=Symlink, 3=Other)
 *   out6[1]: size (bytes)
 *   out6[2]: mode (low 12 permission bits + file type bits)
 *   out6[3]: modified (ns since Unix epoch)
 *   out6[4]: accessed (ns since Unix epoch)
 *   out6[5]: changed  (ns since Unix epoch)
 */
int32_t glo_abi_stat(const char *path, int32_t follow, int64_t *out6) {
    if (!path || !out6) { errno = EINVAL; return -1; }
#if defined(_WIN32)
    WIN32_FILE_ATTRIBUTE_DATA data;
    if (!GetFileAttributesExA(path, GetFileExInfoStandard, &data)) {
        glo_win_set_errno(GetLastError());
        return -1;
    }
    int64_t kind = 3;
    int64_t mode = 0644;
    if (!follow && (data.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT)) {
        kind = 2;
    } else if (data.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) {
        kind = 1;
        mode = 0755;
    } else {
        kind = 0;
        mode = (data.dwFileAttributes & FILE_ATTRIBUTE_READONLY) ? 0444 : 0644;
    }
    uint64_t sz = ((uint64_t)data.nFileSizeHigh << 32) | (uint64_t)data.nFileSizeLow;
    out6[0] = kind;
    out6[1] = (int64_t)sz;
    out6[2] = mode;
    out6[3] = glo_filetime_to_unix_ns(data.ftLastWriteTime);
    out6[4] = glo_filetime_to_unix_ns(data.ftLastAccessTime);
    out6[5] = glo_filetime_to_unix_ns(data.ftCreationTime);
    return 0;
#else
    struct stat st;
    int r = follow ? stat(path, &st) : lstat(path, &st);
    if (r < 0) return -1;
    int64_t kind = 3;
    if (S_ISREG(st.st_mode)) kind = 0;
    else if (S_ISDIR(st.st_mode)) kind = 1;
    else if (S_ISLNK(st.st_mode)) kind = 2;
    out6[0] = kind;
    out6[1] = (int64_t)st.st_size;
    out6[2] = (int64_t)(st.st_mode & 07777);
#  if defined(__APPLE__)
    out6[3] = (int64_t)st.st_mtimespec.tv_sec * 1000000000LL + (int64_t)st.st_mtimespec.tv_nsec;
    out6[4] = (int64_t)st.st_atimespec.tv_sec * 1000000000LL + (int64_t)st.st_atimespec.tv_nsec;
    out6[5] = (int64_t)st.st_ctimespec.tv_sec * 1000000000LL + (int64_t)st.st_ctimespec.tv_nsec;
#  else
    out6[3] = (int64_t)st.st_mtim.tv_sec * 1000000000LL + (int64_t)st.st_mtim.tv_nsec;
    out6[4] = (int64_t)st.st_atim.tv_sec * 1000000000LL + (int64_t)st.st_atim.tv_nsec;
    out6[5] = (int64_t)st.st_ctim.tv_sec * 1000000000LL + (int64_t)st.st_ctim.tv_nsec;
#  endif
    return 0;
#endif
}

int32_t glo_abi_file_kind(const char *path) {
    if (!path) { errno = EINVAL; return -1; }
#if defined(_WIN32)
    DWORD attr = GetFileAttributesA(path);
    if (attr == INVALID_FILE_ATTRIBUTES) {
        glo_win_set_errno(GetLastError());
        return -1;
    }
    return (attr & FILE_ATTRIBUTE_DIRECTORY) ? 1 : 0;
#else
    struct stat st;
    if (stat(path, &st) < 0) return -1;
    return S_ISDIR(st.st_mode) ? 1 : 0;
#endif
}

#if defined(_WIN32)
typedef struct {
    HANDLE handle;
    WIN32_FIND_DATAA data;
    int first;
    int done;
} GloWinDir;

void *glo_abi_opendir(const char *path) {
    if (!path) { errno = EINVAL; return NULL; }
    size_t len = strlen(path);
    char *pat = (char *)malloc(len + 4);
    if (!pat) { errno = ENOMEM; return NULL; }
    memcpy(pat, path, len);
    if (len > 0 && pat[len - 1] != '/' && pat[len - 1] != '\\') {
        pat[len++] = '\\';
    }
    pat[len++] = '*';
    pat[len] = '\0';
    GloWinDir *d = (GloWinDir *)malloc(sizeof(GloWinDir));
    if (!d) { free(pat); errno = ENOMEM; return NULL; }
    d->handle = FindFirstFileA(pat, &d->data);
    free(pat);
    if (d->handle == INVALID_HANDLE_VALUE) {
        DWORD err = GetLastError();
        free(d);
        glo_win_set_errno(err);
        return NULL;
    }
    d->first = 1;
    d->done = 0;
    return (void *)d;
}

const char *glo_abi_readdir_name(void *dir) {
    GloWinDir *d = (GloWinDir *)dir;
    if (!d || d->done) return NULL;
    if (d->first) {
        d->first = 0;
        return d->data.cFileName;
    }
    if (!FindNextFileA(d->handle, &d->data)) {
        d->done = 1;
        return NULL;
    }
    return d->data.cFileName;
}

int32_t glo_abi_closedir(void *dir) {
    GloWinDir *d = (GloWinDir *)dir;
    if (!d) return 0;
    if (d->handle != INVALID_HANDLE_VALUE) FindClose(d->handle);
    free(d);
    return 0;
}
#else
void *glo_abi_opendir(const char *path) {
    return (void *)opendir(path);
}

const char *glo_abi_readdir_name(void *dir) {
    if (!dir) return NULL;
    struct dirent *ent = readdir((DIR *)dir);
    return ent ? ent->d_name : NULL;
}

int32_t glo_abi_closedir(void *dir) {
    if (!dir) return 0;
    return (int32_t)closedir((DIR *)dir);
}
#endif

/* ============================================================================
 * Clocks, sleep, and OS entropy
 * ============================================================================ */

int64_t glo_abi_clock_ns(int32_t which) {
#if defined(_WIN32)
    if (which == 0) {
        FILETIME ft;
        GetSystemTimeAsFileTime(&ft);
        return glo_filetime_to_unix_ns(ft);
    } else {
        static LARGE_INTEGER freq = {0};
        if (freq.QuadPart == 0) QueryPerformanceFrequency(&freq);
        LARGE_INTEGER ctr;
        QueryPerformanceCounter(&ctr);
        if (freq.QuadPart <= 0) return 0;
        int64_t secs = ctr.QuadPart / freq.QuadPart;
        int64_t rem = ctr.QuadPart % freq.QuadPart;
        return secs * 1000000000LL + (rem * 1000000000LL) / freq.QuadPart;
    }
#else
    struct timespec ts;
    ts.tv_sec = 0;
    ts.tv_nsec = 0;
    clockid_t clk = (which == 0) ? CLOCK_REALTIME : CLOCK_MONOTONIC;
    (void)clock_gettime(clk, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
#endif
}

void glo_abi_sleep_ns(int64_t secs, int64_t nanos) {
    if (secs < 0) secs = 0;
    if (nanos < 0) nanos = 0;
#if defined(_WIN32)
    uint64_t ms = (uint64_t)secs * 1000ULL + ((uint64_t)nanos + 999999ULL) / 1000000ULL;
    while (ms > 0) {
        DWORD chunk = (ms > 0x7FFFFFFFULL) ? 0x7FFFFFFFUL : (DWORD)ms;
        Sleep(chunk);
        ms -= chunk;
    }
#else
    struct timespec req, rem;
    req.tv_sec = (time_t)secs;
    req.tv_nsec = (long)nanos;
    while (nanosleep(&req, &rem) < 0 && errno == EINTR) {
        req = rem;
    }
#endif
}

int64_t glo_abi_getrandom_once(void *buf, size_t n) {
    if (n == 0) return 0;
#if defined(_WIN32)
    size_t chunk = (n > 0x7FFFFFFFUL) ? 0x7FFFFFFFUL : n;
    NTSTATUS st = BCryptGenRandom(NULL, (PUCHAR)buf, (ULONG)chunk, BCRYPT_USE_SYSTEM_PREFERRED_RNG);
    if (st < 0) {
        errno = EIO;
        return -1;
    }
    return (int64_t)chunk;
#elif defined(__linux__)
    ssize_t r = getrandom(buf, n, 0);
    return (int64_t)r;
#elif defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__)
    arc4random_buf(buf, n);
    return (int64_t)n;
#else
    int fd = open("/dev/urandom", O_RDONLY);
    if (fd < 0) return -1;
    ssize_t r = read(fd, buf, n);
    int saved = errno;
    close(fd);
    errno = saved;
    return (int64_t)r;
#endif
}

/* ============================================================================
 * Byte buffer helper for args, env_vars, and subprocess capture
 * ============================================================================ */

typedef struct {
    uint8_t *ptr;
    size_t len;
    size_t cap;
} GloBuf;

static int glo_buf_push(GloBuf *b, const void *data, size_t n) {
    if (n == 0) return 1;
    if (b->len + n > b->cap) {
        size_t ncap = b->cap ? b->cap * 2 : 256;
        while (ncap < b->len + n) ncap *= 2;
        uint8_t *np = (uint8_t *)realloc(b->ptr, ncap);
        if (!np) return 0;
        b->ptr = np;
        b->cap = ncap;
    }
    memcpy(b->ptr + b->len, data, n);
    b->len += n;
    return 1;
}

#if defined(_WIN32)
static int glo_buf_push_byte(GloBuf *b, uint8_t c) {
    return glo_buf_push(b, &c, 1);
}
#endif

/* ============================================================================
 * Process args, env, home_dir, cwd
 * ============================================================================ */

int32_t glo_abi_getcwd(char *buf, size_t cap) {
    if (!buf || cap == 0) { errno = EINVAL; return -1; }
#if defined(_WIN32)
    return _getcwd(buf, (int)cap) ? 0 : -1;
#else
    return getcwd(buf, cap) ? 0 : -1;
#endif
}

int32_t glo_abi_chdir(const char *path) {
#if defined(_WIN32)
    return (int32_t)_chdir(path);
#else
    return (int32_t)chdir(path);
#endif
}

int32_t glo_abi_set_env(const char *name, const char *value) {
    if (!name || name[0] == '\0' || strchr(name, '=') != NULL) {
        errno = EINVAL;
        return -1;
    }
#if defined(_WIN32)
    if (value == NULL) {
        return (_putenv_s(name, "") == 0) ? 0 : -1;
    }
    return (_putenv_s(name, value) == 0) ? 0 : -1;
#else
    if (value == NULL) return (int32_t)unsetenv(name);
    return (int32_t)setenv(name, value, 1);
#endif
}

int32_t glo_abi_get_args(uint8_t **out_buf, size_t *out_len) {
    if (!out_buf || !out_len) { errno = EINVAL; return -1; }
    *out_buf = NULL;
    *out_len = 0;
    GloBuf b = {NULL, 0, 0};
#if defined(_WIN32)
    const wchar_t *cmd = GetCommandLineW();
    if (!cmd) { errno = EIO; return -1; }
    int wlen = (int)wcslen(cmd);
    int ulen = WideCharToMultiByte(CP_UTF8, 0, cmd, wlen, NULL, 0, NULL, NULL);
    char *u8 = (char *)malloc((size_t)ulen + 1);
    if (!u8) { errno = ENOMEM; return -1; }
    WideCharToMultiByte(CP_UTF8, 0, cmd, wlen, u8, ulen, NULL, NULL);
    u8[ulen] = '\0';

    /* Standard Windows CRT argv parsing rules (supports argv[0] + quoted args). */
    size_t i = 0;
    size_t n = (size_t)ulen;
    int first = 1;
    while (i < n) {
        while (i < n && (u8[i] == ' ' || u8[i] == '\t')) i++;
        if (i >= n) break;
        if (first) {
            first = 0;
            int in_q = 0;
            while (i < n) {
                char c = u8[i++];
                if (c == '"') { in_q = !in_q; continue; }
                if (!in_q && (c == ' ' || c == '\t')) break;
                if (!glo_buf_push_byte(&b, (uint8_t)c)) { free(u8); free(b.ptr); errno = ENOMEM; return -1; }
            }
            if (!glo_buf_push_byte(&b, 0)) { free(u8); free(b.ptr); errno = ENOMEM; return -1; }
        } else {
            int in_q = 0;
            while (i < n) {
                char c = u8[i];
                if (!in_q && (c == ' ' || c == '\t')) break;
                if (c == '\\') {
                    size_t bs = 0;
                    while (i < n && u8[i] == '\\') { bs++; i++; }
                    if (i < n && u8[i] == '"') {
                        for (size_t k = 0; k < bs / 2; k++) {
                            if (!glo_buf_push_byte(&b, '\\')) { free(u8); free(b.ptr); errno = ENOMEM; return -1; }
                        }
                        if (bs % 2 == 1) {
                            if (!glo_buf_push_byte(&b, '"')) { free(u8); free(b.ptr); errno = ENOMEM; return -1; }
                            i++;
                        } else {
                            in_q = !in_q;
                            i++;
                        }
                    } else {
                        for (size_t k = 0; k < bs; k++) {
                            if (!glo_buf_push_byte(&b, '\\')) { free(u8); free(b.ptr); errno = ENOMEM; return -1; }
                        }
                    }
                } else if (c == '"') {
                    if (in_q && i + 1 < n && u8[i + 1] == '"') {
                        if (!glo_buf_push_byte(&b, '"')) { free(u8); free(b.ptr); errno = ENOMEM; return -1; }
                        i += 2;
                    } else {
                        in_q = !in_q;
                        i++;
                    }
                } else {
                    if (!glo_buf_push_byte(&b, (uint8_t)c)) { free(u8); free(b.ptr); errno = ENOMEM; return -1; }
                    i++;
                }
            }
            if (!glo_buf_push_byte(&b, 0)) { free(u8); free(b.ptr); errno = ENOMEM; return -1; }
        }
    }
    free(u8);
#elif defined(__linux__)
    int fd = open("/proc/self/cmdline", O_RDONLY);
    if (fd < 0) return -1;
    uint8_t chunk[4096];
    for (;;) {
        ssize_t r = read(fd, chunk, sizeof(chunk));
        if (r < 0) {
            if (errno == EINTR) continue;
            int saved = errno;
            close(fd);
            free(b.ptr);
            errno = saved;
            return -1;
        }
        if (r == 0) break;
        if (!glo_buf_push(&b, chunk, (size_t)r)) {
            close(fd);
            free(b.ptr);
            errno = ENOMEM;
            return -1;
        }
    }
    close(fd);
#elif defined(__APPLE__)
    int *argcp = _NSGetArgc();
    char ***argvp = _NSGetArgv();
    if (argcp && argvp && *argvp) {
        int argc = *argcp;
        char **argv = *argvp;
        for (int i = 0; i < argc; i++) {
            const char *s = argv[i] ? argv[i] : "";
            if (!glo_buf_push(&b, s, strlen(s) + 1)) {
                free(b.ptr);
                errno = ENOMEM;
                return -1;
            }
        }
    }
#endif
    *out_buf = b.ptr;
    *out_len = b.len;
    return 0;
}

int32_t glo_abi_env_vars(uint8_t **out_buf, size_t *out_len) {
    if (!out_buf || !out_len) { errno = EINVAL; return -1; }
    *out_buf = NULL;
    *out_len = 0;
    GloBuf b = {NULL, 0, 0};
#if defined(_WIN32)
    LPCH env = GetEnvironmentStringsA();
    if (!env) return 0;
    const char *p = env;
    while (*p) {
        size_t len = strlen(p);
        if (!glo_buf_push(&b, p, len + 1)) {
            FreeEnvironmentStringsA(env);
            free(b.ptr);
            errno = ENOMEM;
            return -1;
        }
        p += len + 1;
    }
    FreeEnvironmentStringsA(env);
#else
    if (environ) {
        for (char **ep = environ; *ep != NULL; ep++) {
            size_t len = strlen(*ep);
            if (!glo_buf_push(&b, *ep, len + 1)) {
                free(b.ptr);
                errno = ENOMEM;
                return -1;
            }
        }
    }
#endif
    *out_buf = b.ptr;
    *out_len = b.len;
    return 0;
}

int32_t glo_abi_home_dir(char **out_buf, size_t *out_len) {
    if (!out_buf || !out_len) return 1;
    *out_buf = NULL;
    *out_len = 0;
    const char *h = getenv("HOME");
#if defined(_WIN32)
    if (!h || h[0] == '\0') h = getenv("USERPROFILE");
#else
    if (!h || h[0] == '\0') {
        struct passwd *pw = getpwuid(getuid());
        if (pw && pw->pw_dir && pw->pw_dir[0] != '\0') h = pw->pw_dir;
    }
#endif
    if (!h || h[0] == '\0') return 1;
    size_t len = strlen(h);
    char *copy = (char *)malloc(len + 1);
    if (!copy) return 1;
    memcpy(copy, h, len + 1);
    *out_buf = copy;
    *out_len = len;
    return 0;
}

/* ============================================================================
 * Subprocess execution (`run_process` and `ChildProcess`)
 * ============================================================================ */

#if defined(_WIN32)
typedef struct {
    HANDLE h;
    GloBuf buf;
    int ok;
} GloWinPipeReader;

static DWORD WINAPI glo_win_read_pipe_thread(LPVOID param) {
    GloWinPipeReader *r = (GloWinPipeReader *)param;
    uint8_t tmp[65536];
    DWORD got = 0;
    r->ok = 1;
    while (ReadFile(r->h, tmp, sizeof(tmp), &got, NULL) && got > 0) {
        if (!glo_buf_push(&r->buf, tmp, (size_t)got)) {
            r->ok = 0;
            break;
        }
    }
    return 0;
}

static int glo_win_append_arg(GloBuf *cmd, const char *arg, int is_prog) {
    if (cmd->len > 0) {
        if (!glo_buf_push_byte(cmd, ' ')) return 0;
    }
    int need_quote = (arg[0] == '\0');
    for (const char *p = arg; *p; p++) {
        if (*p == ' ' || *p == '\t' || *p == '"' || *p == '\n' || *p == '\r') {
            need_quote = 1;
            break;
        }
    }
    if (!need_quote) {
        for (const char *p = arg; *p; p++) {
            char c = (is_prog && *p == '/') ? '\\' : *p;
            if (!glo_buf_push_byte(cmd, (uint8_t)c)) return 0;
        }
        return 1;
    }
    if (!glo_buf_push_byte(cmd, '"')) return 0;
    size_t bs = 0;
    for (const char *p = arg; *p; p++) {
        char c = (is_prog && *p == '/') ? '\\' : *p;
        if (c == '\\') {
            bs++;
        } else if (c == '"') {
            for (size_t k = 0; k < bs * 2 + 1; k++) {
                if (!glo_buf_push_byte(cmd, '\\')) return 0;
            }
            if (!glo_buf_push_byte(cmd, '"')) return 0;
            bs = 0;
        } else {
            for (size_t k = 0; k < bs; k++) {
                if (!glo_buf_push_byte(cmd, '\\')) return 0;
            }
            bs = 0;
            if (!glo_buf_push_byte(cmd, (uint8_t)c)) return 0;
        }
    }
    for (size_t k = 0; k < bs * 2; k++) {
        if (!glo_buf_push_byte(cmd, '\\')) return 0;
    }
    return glo_buf_push_byte(cmd, '"');
}

int32_t glo_abi_run_process(
    const char *program,
    const char *const *argv,
    size_t argc,
    const uint8_t *in_buf,
    size_t in_len,
    int32_t *out_code,
    uint8_t **out_stdout,
    size_t *out_stdout_len,
    uint8_t **out_stderr,
    size_t *out_stderr_len
) {
    if (!program || !out_code || !out_stdout || !out_stdout_len || !out_stderr || !out_stderr_len) {
        errno = EINVAL;
        return -1;
    }
    *out_code = -1;
    *out_stdout = NULL; *out_stdout_len = 0;
    *out_stderr = NULL; *out_stderr_len = 0;

    GloBuf cmd = {NULL, 0, 0};
    if (!glo_win_append_arg(&cmd, program, 1)) { free(cmd.ptr); errno = ENOMEM; return -1; }
    for (size_t i = 0; i < argc; i++) {
        if (!glo_win_append_arg(&cmd, argv[i] ? argv[i] : "", 0)) {
            free(cmd.ptr);
            errno = ENOMEM;
            return -1;
        }
    }
    if (!glo_buf_push_byte(&cmd, 0)) { free(cmd.ptr); errno = ENOMEM; return -1; }

    SECURITY_ATTRIBUTES sa;
    sa.nLength = sizeof(sa);
    sa.lpSecurityDescriptor = NULL;
    sa.bInheritHandle = TRUE;

    HANDLE in_r = NULL, in_w = NULL;
    HANDLE out_r = NULL, out_w = NULL;
    HANDLE err_r = NULL, err_w = NULL;
    if (!CreatePipe(&in_r, &in_w, &sa, 0) ||
        !CreatePipe(&out_r, &out_w, &sa, 0) ||
        !CreatePipe(&err_r, &err_w, &sa, 0)) {
        DWORD e = GetLastError();
        if (in_r) CloseHandle(in_r); if (in_w) CloseHandle(in_w);
        if (out_r) CloseHandle(out_r); if (out_w) CloseHandle(out_w);
        if (err_r) CloseHandle(err_r); if (err_w) CloseHandle(err_w);
        free(cmd.ptr);
        glo_win_set_errno(e);
        return -1;
    }
    SetHandleInformation(in_w, HANDLE_FLAG_INHERIT, 0);
    SetHandleInformation(out_r, HANDLE_FLAG_INHERIT, 0);
    SetHandleInformation(err_r, HANDLE_FLAG_INHERIT, 0);

    STARTUPINFOA si;
    PROCESS_INFORMATION pi;
    memset(&si, 0, sizeof(si));
    memset(&pi, 0, sizeof(pi));
    si.cb = sizeof(si);
    si.dwFlags = STARTF_USESTDHANDLES;
    si.hStdInput = in_r;
    si.hStdOutput = out_w;
    si.hStdError = err_w;

    BOOL started = CreateProcessA(
        NULL,
        (LPSTR)cmd.ptr,
        NULL,
        NULL,
        TRUE,
        0,
        NULL,
        NULL,
        &si,
        &pi
    );
    DWORD start_err = started ? 0 : GetLastError();
    free(cmd.ptr);
    CloseHandle(in_r);
    CloseHandle(out_w);
    CloseHandle(err_w);

    if (!started) {
        CloseHandle(in_w);
        CloseHandle(out_r);
        CloseHandle(err_r);
        glo_win_set_errno(start_err);
        return -1;
    }

    GloWinPipeReader r_out = { out_r, {NULL, 0, 0}, 1 };
    GloWinPipeReader r_err = { err_r, {NULL, 0, 0}, 1 };
    HANDLE t_out = CreateThread(NULL, 0, glo_win_read_pipe_thread, &r_out, 0, NULL);
    HANDLE t_err = CreateThread(NULL, 0, glo_win_read_pipe_thread, &r_err, 0, NULL);

    size_t off = 0;
    while (off < in_len) {
        DWORD chunk = ((in_len - off) > 65536) ? 65536 : (DWORD)(in_len - off);
        DWORD written = 0;
        if (!WriteFile(in_w, in_buf + off, chunk, &written, NULL) || written == 0) break;
        off += (size_t)written;
    }
    CloseHandle(in_w);

    if (t_out) { WaitForSingleObject(t_out, INFINITE); CloseHandle(t_out); }
    else { glo_win_read_pipe_thread(&r_out); }
    if (t_err) { WaitForSingleObject(t_err, INFINITE); CloseHandle(t_err); }
    else { glo_win_read_pipe_thread(&r_err); }

    CloseHandle(out_r);
    CloseHandle(err_r);

    WaitForSingleObject(pi.hProcess, INFINITE);
    DWORD exit_code = 0;
    GetExitCodeProcess(pi.hProcess, &exit_code);
    CloseHandle(pi.hThread);
    CloseHandle(pi.hProcess);

    *out_code = (int32_t)exit_code;
    *out_stdout = r_out.buf.ptr;
    *out_stdout_len = r_out.buf.len;
    *out_stderr = r_err.buf.ptr;
    *out_stderr_len = r_err.buf.len;
    return 0;
}

typedef struct {
    int32_t pid;
    HANDLE h;
} GloWinChildEntry;

static SRWLOCK glo_win_child_lock = SRWLOCK_INIT;
static GloWinChildEntry *glo_win_children = NULL;
static size_t glo_win_children_len = 0;
static size_t glo_win_children_cap = 0;

static int glo_win_child_register(int32_t pid, HANDLE h) {
    AcquireSRWLockExclusive(&glo_win_child_lock);
    if (glo_win_children_len == glo_win_children_cap) {
        size_t ncap = glo_win_children_cap ? glo_win_children_cap * 2 : 16;
        GloWinChildEntry *np = (GloWinChildEntry *)realloc(glo_win_children, ncap * sizeof(GloWinChildEntry));
        if (!np) {
            ReleaseSRWLockExclusive(&glo_win_child_lock);
            return 0;
        }
        glo_win_children = np;
        glo_win_children_cap = ncap;
    }
    glo_win_children[glo_win_children_len].pid = pid;
    glo_win_children[glo_win_children_len].h = h;
    glo_win_children_len++;
    ReleaseSRWLockExclusive(&glo_win_child_lock);
    return 1;
}

static HANDLE glo_win_child_find(int32_t pid, int remove_entry) {
    AcquireSRWLockExclusive(&glo_win_child_lock);
    HANDLE found = NULL;
    for (size_t i = 0; i < glo_win_children_len; i++) {
        if (glo_win_children[i].pid == pid) {
            found = glo_win_children[i].h;
            if (remove_entry) {
                glo_win_children[i] = glo_win_children[glo_win_children_len - 1];
                glo_win_children_len--;
            }
            break;
        }
    }
    ReleaseSRWLockExclusive(&glo_win_child_lock);
    return found;
}

static int glo_win_child_make_stream(
    int mode,
    int is_input,
    DWORD std_id,
    HANDLE *child_h,
    int *child_owned,
    int *parent_fd
) {
    *child_h = NULL;
    *child_owned = 0;
    *parent_fd = -1;

    SECURITY_ATTRIBUTES sa;
    sa.nLength = sizeof(sa);
    sa.lpSecurityDescriptor = NULL;
    sa.bInheritHandle = TRUE;

    if (mode == 1) {
        HANDLE r = NULL, w = NULL;
        if (!CreatePipe(&r, &w, &sa, 0)) {
            glo_win_set_errno(GetLastError());
            return -1;
        }
        HANDLE ch = is_input ? r : w;
        HANDLE ph = is_input ? w : r;
        SetHandleInformation(ph, HANDLE_FLAG_INHERIT, 0);
        int fd = _open_osfhandle((intptr_t)ph, is_input ? (_O_WRONLY | _O_BINARY) : (_O_RDONLY | _O_BINARY));
        if (fd < 0) {
            CloseHandle(ch);
            CloseHandle(ph);
            errno = EMFILE;
            return -1;
        }
        *child_h = ch;
        *child_owned = 1;
        *parent_fd = fd;
        return 0;
    }
    if (mode == 2) {
        HANDLE nul = CreateFileA(
            "NUL",
            is_input ? GENERIC_READ : GENERIC_WRITE,
            FILE_SHARE_READ | FILE_SHARE_WRITE,
            &sa,
            OPEN_EXISTING,
            FILE_ATTRIBUTE_NORMAL,
            NULL
        );
        if (nul == INVALID_HANDLE_VALUE) {
            glo_win_set_errno(GetLastError());
            return -1;
        }
        *child_h = nul;
        *child_owned = 1;
        return 0;
    }
    HANDLE h = GetStdHandle(std_id);
    if (h != NULL && h != INVALID_HANDLE_VALUE) {
        *child_h = h;
    }
    return 0;
}

int32_t glo_abi_child_spawn(const char *program, const char *const *argv, size_t argc, int32_t modes, int32_t *out4) {
    if (!program || !out4) { errno = EINVAL; return -1; }

    HANDLE ci = NULL, co = NULL, ce = NULL;
    int ci_own = 0, co_own = 0, ce_own = 0;
    int pi_fd = -1, po_fd = -1, pe_fd = -1;

    if (glo_win_child_make_stream(modes & 3, 1, STD_INPUT_HANDLE, &ci, &ci_own, &pi_fd) < 0 ||
        glo_win_child_make_stream((modes >> 2) & 3, 0, STD_OUTPUT_HANDLE, &co, &co_own, &po_fd) < 0 ||
        glo_win_child_make_stream((modes >> 4) & 3, 0, STD_ERROR_HANDLE, &ce, &ce_own, &pe_fd) < 0) {
        int saved = errno;
        if (ci_own && ci) CloseHandle(ci);
        if (co_own && co) CloseHandle(co);
        if (ce_own && ce) CloseHandle(ce);
        if (pi_fd >= 0) _close(pi_fd);
        if (po_fd >= 0) _close(po_fd);
        if (pe_fd >= 0) _close(pe_fd);
        errno = saved;
        return -1;
    }

    GloBuf cmd = {NULL, 0, 0};
    if (!glo_win_append_arg(&cmd, program, 1)) {
        free(cmd.ptr);
        if (ci_own && ci) CloseHandle(ci);
        if (co_own && co) CloseHandle(co);
        if (ce_own && ce) CloseHandle(ce);
        if (pi_fd >= 0) _close(pi_fd);
        if (po_fd >= 0) _close(po_fd);
        if (pe_fd >= 0) _close(pe_fd);
        errno = ENOMEM;
        return -1;
    }
    for (size_t i = 0; i < argc; i++) {
        if (!glo_win_append_arg(&cmd, argv[i] ? argv[i] : "", 0)) {
            free(cmd.ptr);
            if (ci_own && ci) CloseHandle(ci);
            if (co_own && co) CloseHandle(co);
            if (ce_own && ce) CloseHandle(ce);
            if (pi_fd >= 0) _close(pi_fd);
            if (po_fd >= 0) _close(po_fd);
            if (pe_fd >= 0) _close(pe_fd);
            errno = ENOMEM;
            return -1;
        }
    }
    if (!glo_buf_push_byte(&cmd, 0)) {
        free(cmd.ptr);
        if (ci_own && ci) CloseHandle(ci);
        if (co_own && co) CloseHandle(co);
        if (ce_own && ce) CloseHandle(ce);
        if (pi_fd >= 0) _close(pi_fd);
        if (po_fd >= 0) _close(po_fd);
        if (pe_fd >= 0) _close(pe_fd);
        errno = ENOMEM;
        return -1;
    }

    STARTUPINFOA si;
    PROCESS_INFORMATION pi;
    memset(&si, 0, sizeof(si));
    memset(&pi, 0, sizeof(pi));
    si.cb = sizeof(si);
    si.dwFlags = STARTF_USESTDHANDLES;
    si.hStdInput = ci;
    si.hStdOutput = co;
    si.hStdError = ce;

    BOOL started = CreateProcessA(
        NULL,
        (LPSTR)cmd.ptr,
        NULL,
        NULL,
        TRUE,
        0,
        NULL,
        NULL,
        &si,
        &pi
    );
    DWORD start_err = started ? 0 : GetLastError();
    free(cmd.ptr);
    if (ci_own && ci) CloseHandle(ci);
    if (co_own && co) CloseHandle(co);
    if (ce_own && ce) CloseHandle(ce);

    if (!started) {
        if (pi_fd >= 0) _close(pi_fd);
        if (po_fd >= 0) _close(po_fd);
        if (pe_fd >= 0) _close(pe_fd);
        glo_win_set_errno(start_err);
        return -1;
    }

    CloseHandle(pi.hThread);
    int32_t pid = (int32_t)pi.dwProcessId;
    if (!glo_win_child_register(pid, pi.hProcess)) {
        TerminateProcess(pi.hProcess, 1);
        CloseHandle(pi.hProcess);
        if (pi_fd >= 0) _close(pi_fd);
        if (po_fd >= 0) _close(po_fd);
        if (pe_fd >= 0) _close(pe_fd);
        errno = ENOMEM;
        return -1;
    }

    out4[0] = pid;
    out4[1] = (int32_t)pi_fd;
    out4[2] = (int32_t)po_fd;
    out4[3] = (int32_t)pe_fd;
    return 0;
}

int32_t glo_abi_child_wait(int32_t pid, int32_t block, int32_t *out_has, int32_t *out_code) {
    if (!out_has || !out_code) { errno = EINVAL; return -1; }
    HANDLE h = glo_win_child_find(pid, 0);
    if (!h) {
        errno = ECHILD;
        return -1;
    }
    DWORD w = WaitForSingleObject(h, block ? INFINITE : 0);
    if (w == WAIT_TIMEOUT) {
        *out_has = 0;
        *out_code = 0;
        return 0;
    }
    if (w != WAIT_OBJECT_0) {
        glo_win_set_errno(GetLastError());
        return -1;
    }
    DWORD code = 0;
    GetExitCodeProcess(h, &code);
    HANDLE removed = glo_win_child_find(pid, 1);
    if (removed) CloseHandle(removed);
    *out_has = 1;
    *out_code = (int32_t)code;
    return 0;
}

int32_t glo_abi_child_kill(int32_t pid, int32_t sig) {
    HANDLE h = glo_win_child_find(pid, 0);
    if (!h) {
        errno = ESRCH;
        return -1;
    }
    UINT code = (sig == 9) ? 137U : 143U;
    if (!TerminateProcess(h, code)) {
        DWORD e = GetLastError();
        DWORD exit_code = 0;
        if (GetExitCodeProcess(h, &exit_code) && exit_code != STILL_ACTIVE) {
            return 0;
        }
        glo_win_set_errno(e);
        return -1;
    }
    return 0;
}

typedef struct {
    int fd;
    GloBuf buf;
    int ok;
    int saved_errno;
} GloWinFdReader;

static DWORD WINAPI glo_win_read_fd_thread(LPVOID param) {
    GloWinFdReader *r = (GloWinFdReader *)param;
    uint8_t tmp[65536];
    r->ok = 1;
    r->saved_errno = 0;
    if (r->fd < 0) return 0;
    for (;;) {
        int n = _read(r->fd, tmp, (unsigned int)sizeof(tmp));
        if (n > 0) {
            if (!glo_buf_push(&r->buf, tmp, (size_t)n)) {
                r->ok = 0;
                r->saved_errno = ENOMEM;
                break;
            }
        } else if (n == 0) {
            break;
        } else {
            if (errno == EINTR) continue;
            r->ok = 0;
            r->saved_errno = errno;
            break;
        }
    }
    _close(r->fd);
    r->fd = -1;
    return 0;
}

int32_t glo_abi_child_collect(int32_t out_fd, int32_t err_fd, uint8_t **out_a, size_t *out_a_len, uint8_t **out_b, size_t *out_b_len) {
    if (!out_a || !out_a_len || !out_b || !out_b_len) { errno = EINVAL; return -1; }
    *out_a = NULL; *out_a_len = 0;
    *out_b = NULL; *out_b_len = 0;

    GloWinFdReader ra = { out_fd, {NULL, 0, 0}, 1, 0 };
    GloWinFdReader rb = { err_fd, {NULL, 0, 0}, 1, 0 };
    HANDLE tb = NULL;
    if (err_fd >= 0) {
        tb = CreateThread(NULL, 0, glo_win_read_fd_thread, &rb, 0, NULL);
    }
    if (out_fd >= 0) {
        glo_win_read_fd_thread(&ra);
    }
    if (tb) {
        WaitForSingleObject(tb, INFINITE);
        CloseHandle(tb);
    } else if (err_fd >= 0) {
        glo_win_read_fd_thread(&rb);
    }

    if (!ra.ok || !rb.ok) {
        free(ra.buf.ptr);
        free(rb.buf.ptr);
        errno = !ra.ok ? ra.saved_errno : rb.saved_errno;
        return -1;
    }
    *out_a = ra.buf.ptr;
    *out_a_len = ra.buf.len;
    *out_b = rb.buf.ptr;
    *out_b_len = rb.buf.len;
    return 0;
}

#else

static int glo_posix_pipe_cloexec(int fds[2]) {
#if defined(__linux__)
    return pipe2(fds, O_CLOEXEC);
#else
    if (pipe(fds) < 0) return -1;
    (void)fcntl(fds[0], F_SETFD, FD_CLOEXEC);
    (void)fcntl(fds[1], F_SETFD, FD_CLOEXEC);
    return 0;
#endif
}

int32_t glo_abi_run_process(
    const char *program,
    const char *const *argv,
    size_t argc,
    const uint8_t *in_buf,
    size_t in_len,
    int32_t *out_code,
    uint8_t **out_stdout,
    size_t *out_stdout_len,
    uint8_t **out_stderr,
    size_t *out_stderr_len
) {
    if (!program || !out_code || !out_stdout || !out_stdout_len || !out_stderr || !out_stderr_len) {
        errno = EINVAL;
        return -1;
    }
    *out_code = -1;
    *out_stdout = NULL; *out_stdout_len = 0;
    *out_stderr = NULL; *out_stderr_len = 0;

    char **c_argv = (char **)malloc((argc + 2) * sizeof(char *));
    if (!c_argv) { errno = ENOMEM; return -1; }
    c_argv[0] = (char *)program;
    for (size_t i = 0; i < argc; i++) c_argv[i + 1] = (char *)(argv[i] ? argv[i] : "");
    c_argv[argc + 1] = NULL;

    int in_p[2] = {-1, -1}, out_p[2] = {-1, -1}, err_p[2] = {-1, -1};
    if (glo_posix_pipe_cloexec(in_p) < 0 ||
        glo_posix_pipe_cloexec(out_p) < 0 ||
        glo_posix_pipe_cloexec(err_p) < 0) {
        int saved = errno;
        if (in_p[0] >= 0) close(in_p[0]); if (in_p[1] >= 0) close(in_p[1]);
        if (out_p[0] >= 0) close(out_p[0]); if (out_p[1] >= 0) close(out_p[1]);
        if (err_p[0] >= 0) close(err_p[0]); if (err_p[1] >= 0) close(err_p[1]);
        free(c_argv);
        errno = saved;
        return -1;
    }

    (void)signal(SIGPIPE, SIG_IGN);
    pid_t pid = fork();
    if (pid == 0) {
        (void)dup2(in_p[0], 0);
        (void)dup2(out_p[1], 1);
        (void)dup2(err_p[1], 2);
        close(in_p[0]); close(in_p[1]);
        close(out_p[0]); close(out_p[1]);
        close(err_p[0]); close(err_p[1]);
        (void)signal(SIGPIPE, SIG_DFL);
        execvp(program, c_argv);
        _exit(127);
    }
    int fork_err = errno;
    free(c_argv);
    close(in_p[0]);
    close(out_p[1]);
    close(err_p[1]);
    if (pid < 0) {
        close(in_p[1]);
        close(out_p[0]);
        close(err_p[0]);
        errno = fork_err;
        return -1;
    }

    /* Non-blocking stdin write + stdout/stderr poll loop (deadlock-free on all POSIX). */
    if (in_len == 0) {
        close(in_p[1]);
        in_p[1] = -1;
    } else {
        int fl = fcntl(in_p[1], F_GETFL, 0);
        if (fl >= 0) (void)fcntl(in_p[1], F_SETFL, fl | O_NONBLOCK);
    }
    int fl_out = fcntl(out_p[0], F_GETFL, 0);
    if (fl_out >= 0) (void)fcntl(out_p[0], F_SETFL, fl_out | O_NONBLOCK);
    int fl_err = fcntl(err_p[0], F_GETFL, 0);
    if (fl_err >= 0) (void)fcntl(err_p[0], F_SETFL, fl_err | O_NONBLOCK);

    GloBuf b_out = {NULL, 0, 0};
    GloBuf b_err = {NULL, 0, 0};
    size_t in_off = 0;
    int io_ok = 1;
    uint8_t tmp[65536];

    while (in_p[1] >= 0 || out_p[0] >= 0 || err_p[0] >= 0) {
        struct pollfd pfds[3];
        pfds[0].fd = in_p[1];  pfds[0].events = POLLOUT; pfds[0].revents = 0;
        pfds[1].fd = out_p[0]; pfds[1].events = POLLIN;  pfds[1].revents = 0;
        pfds[2].fd = err_p[0]; pfds[2].events = POLLIN;  pfds[2].revents = 0;
        int pr = poll(pfds, 3, -1);
        if (pr < 0) {
            if (errno == EINTR) continue;
            io_ok = 0;
            break;
        }
        if (in_p[1] >= 0 && (pfds[0].revents & (POLLOUT | POLLERR | POLLHUP))) {
            ssize_t w = write(in_p[1], in_buf + in_off, in_len - in_off);
            if (w > 0) {
                in_off += (size_t)w;
                if (in_off >= in_len) { close(in_p[1]); in_p[1] = -1; }
            } else if (w < 0 && (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR)) {
                /* retry */
            } else {
                close(in_p[1]);
                in_p[1] = -1;
            }
        }
        if (out_p[0] >= 0 && (pfds[1].revents & (POLLIN | POLLHUP | POLLERR))) {
            ssize_t n = read(out_p[0], tmp, sizeof(tmp));
            if (n > 0) {
                if (!glo_buf_push(&b_out, tmp, (size_t)n)) { io_ok = 0; break; }
            } else if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR)) {
                /* retry */
            } else {
                close(out_p[0]);
                out_p[0] = -1;
            }
        }
        if (err_p[0] >= 0 && (pfds[2].revents & (POLLIN | POLLHUP | POLLERR))) {
            ssize_t n = read(err_p[0], tmp, sizeof(tmp));
            if (n > 0) {
                if (!glo_buf_push(&b_err, tmp, (size_t)n)) { io_ok = 0; break; }
            } else if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR)) {
                /* retry */
            } else {
                close(err_p[0]);
                err_p[0] = -1;
            }
        }
    }

    if (in_p[1] >= 0) close(in_p[1]);
    if (out_p[0] >= 0) close(out_p[0]);
    if (err_p[0] >= 0) close(err_p[0]);

    int status = 0;
    pid_t w;
    do {
        w = waitpid(pid, &status, 0);
    } while (w < 0 && errno == EINTR);
    if (w < 0 || !io_ok) {
        int saved = errno;
        free(b_out.ptr);
        free(b_err.ptr);
        errno = saved;
        return -1;
    }

    int code = WIFEXITED(status) ? WEXITSTATUS(status) : (WIFSIGNALED(status) ? 128 + WTERMSIG(status) : 1);
    *out_code = (int32_t)code;
    *out_stdout = b_out.ptr;
    *out_stdout_len = b_out.len;
    *out_stderr = b_err.ptr;
    *out_stderr_len = b_err.len;
    return 0;
}

static int glo_child_make_stream(int mode, int is_input, int *child_fd, int *parent_fd) {
    *child_fd = -1;
    *parent_fd = -1;
    if (mode == 1) {
        int p[2];
        if (glo_posix_pipe_cloexec(p) < 0) return -1;
        if (is_input) { *child_fd = p[0]; *parent_fd = p[1]; }
        else { *child_fd = p[1]; *parent_fd = p[0]; }
        return 0;
    }
    if (mode == 2) {
        int fd = open("/dev/null", O_RDWR | O_CLOEXEC);
        if (fd < 0) return -1;
        *child_fd = fd;
        return 0;
    }
    return 0;
}

static void glo_child_dup(int fd, int target) {
    if (fd >= 0) {
        if (fd == target) (void)fcntl(fd, F_SETFD, 0);
        else (void)dup2(fd, target);
    }
}

int32_t glo_abi_child_spawn(const char *program, const char *const *argv, size_t argc, int32_t modes, int32_t *out4) {
    int ci = -1, pi_fd = -1, co = -1, po_fd = -1, ce = -1, pe_fd = -1;
    int errp[2] = {-1, -1};
    if (glo_child_make_stream(modes & 3, 1, &ci, &pi_fd) < 0 ||
        glo_child_make_stream((modes >> 2) & 3, 0, &co, &po_fd) < 0 ||
        glo_child_make_stream((modes >> 4) & 3, 0, &ce, &pe_fd) < 0 ||
        glo_posix_pipe_cloexec(errp) < 0) {
        int saved = errno;
        if (ci >= 0) close(ci); if (pi_fd >= 0) close(pi_fd);
        if (co >= 0) close(co); if (po_fd >= 0) close(po_fd);
        if (ce >= 0) close(ce); if (pe_fd >= 0) close(pe_fd);
        if (errp[0] >= 0) close(errp[0]); if (errp[1] >= 0) close(errp[1]);
        errno = saved;
        return -1;
    }

    char **c_argv = (char **)malloc((argc + 2) * sizeof(char *));
    if (!c_argv) {
        if (ci >= 0) close(ci); if (pi_fd >= 0) close(pi_fd);
        if (co >= 0) close(co); if (po_fd >= 0) close(po_fd);
        if (ce >= 0) close(ce); if (pe_fd >= 0) close(pe_fd);
        close(errp[0]); close(errp[1]);
        errno = ENOMEM;
        return -1;
    }
    c_argv[0] = (char *)program;
    for (size_t i = 0; i < argc; i++) c_argv[i + 1] = (char *)(argv[i] ? argv[i] : "");
    c_argv[argc + 1] = NULL;

    (void)signal(SIGPIPE, SIG_IGN);
    pid_t pid = fork();
    if (pid == 0) {
        glo_child_dup(ci, 0);
        glo_child_dup(co, 1);
        glo_child_dup(ce, 2);
        (void)signal(SIGPIPE, SIG_DFL);
        execvp(program, c_argv);
        int e = errno;
        (void)write(errp[1], &e, sizeof(e));
        _exit(127);
    }
    int fork_err = errno;
    free(c_argv);
    if (ci >= 0) close(ci);
    if (co >= 0) close(co);
    if (ce >= 0) close(ce);
    close(errp[1]);

    if (pid < 0) {
        close(errp[0]);
        if (pi_fd >= 0) close(pi_fd);
        if (po_fd >= 0) close(po_fd);
        if (pe_fd >= 0) close(pe_fd);
        errno = fork_err;
        return -1;
    }

    int child_err = 0;
    size_t got = 0;
    while (got < sizeof(child_err)) {
        ssize_t n = read(errp[0], ((uint8_t *)&child_err) + got, sizeof(child_err) - got);
        if (n > 0) got += (size_t)n;
        else if (n < 0 && errno == EINTR) continue;
        else break;
    }
    close(errp[0]);

    if (got == sizeof(child_err)) {
        int st = 0;
        while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
        if (pi_fd >= 0) close(pi_fd);
        if (po_fd >= 0) close(po_fd);
        if (pe_fd >= 0) close(pe_fd);
        errno = child_err;
        return -1;
    }

    out4[0] = (int32_t)pid;
    out4[1] = (int32_t)pi_fd;
    out4[2] = (int32_t)po_fd;
    out4[3] = (int32_t)pe_fd;
    return 0;
}

int32_t glo_abi_child_wait(int32_t pid, int32_t block, int32_t *out_has, int32_t *out_code) {
    int status = 0;
    pid_t w;
    do {
        w = waitpid((pid_t)pid, &status, block ? 0 : WNOHANG);
    } while (w < 0 && errno == EINTR);
    if (w < 0) return -1;
    if (w == 0) {
        *out_has = 0;
        *out_code = 0;
        return 0;
    }
    *out_has = 1;
    *out_code = WIFEXITED(status) ? WEXITSTATUS(status) : (WIFSIGNALED(status) ? 128 + WTERMSIG(status) : 1);
    return 0;
}

int32_t glo_abi_child_kill(int32_t pid, int32_t sig) {
    int s = (sig == 9) ? SIGKILL : SIGTERM;
    return (int32_t)kill((pid_t)pid, s);
}

int32_t glo_abi_child_collect(int32_t out_fd, int32_t err_fd, uint8_t **out_a, size_t *out_a_len, uint8_t **out_b, size_t *out_b_len) {
    *out_a = NULL; *out_a_len = 0;
    *out_b = NULL; *out_b_len = 0;
    struct pollfd pfds[2];
    pfds[0].fd = out_fd; pfds[0].events = POLLIN; pfds[0].revents = 0;
    pfds[1].fd = err_fd; pfds[1].events = POLLIN; pfds[1].revents = 0;
    GloBuf a = {NULL, 0, 0};
    GloBuf b = {NULL, 0, 0};
    uint8_t tmp[65536];
    int failed = 0;
    int saved = 0;

    while (!failed && (pfds[0].fd >= 0 || pfds[1].fd >= 0)) {
        int r = poll(pfds, 2, -1);
        if (r < 0) {
            if (errno == EINTR) continue;
            failed = 1; saved = errno; break;
        }
        for (int j = 0; j < 2; j++) {
            if (pfds[j].fd >= 0 && pfds[j].revents != 0) {
                ssize_t k = read(pfds[j].fd, tmp, sizeof(tmp));
                if (k > 0) {
                    if (!glo_buf_push(j == 0 ? &a : &b, tmp, (size_t)k)) {
                        failed = 1; saved = ENOMEM; break;
                    }
                } else if (k < 0 && errno == EINTR) {
                    continue;
                } else {
                    if (k < 0) { failed = 1; saved = errno; }
                    close(pfds[j].fd);
                    pfds[j].fd = -1;
                }
            }
        }
    }
    if (pfds[0].fd >= 0) close(pfds[0].fd);
    if (pfds[1].fd >= 0) close(pfds[1].fd);
    if (failed) {
        free(a.ptr);
        free(b.ptr);
        errno = saved;
        return -1;
    }
    *out_a = a.ptr; *out_a_len = a.len;
    *out_b = b.ptr; *out_b_len = b.len;
    return 0;
}
#endif

/* ============================================================================
 * Buffered `std::host::read_line` carry-over buffer (thread-safe)
 * ============================================================================ */

#if defined(_WIN32)
static SRWLOCK glo_stdin_lock = SRWLOCK_INIT;
#define GLO_STDIN_LOCK() AcquireSRWLockExclusive(&glo_stdin_lock)
#define GLO_STDIN_UNLOCK() ReleaseSRWLockExclusive(&glo_stdin_lock)
#else
static pthread_mutex_t glo_stdin_lock = PTHREAD_MUTEX_INITIALIZER;
#define GLO_STDIN_LOCK() pthread_mutex_lock(&glo_stdin_lock)
#define GLO_STDIN_UNLOCK() pthread_mutex_unlock(&glo_stdin_lock)
#endif

static uint8_t *glo_stdin_carry = NULL;
static size_t glo_stdin_carry_len = 0;

size_t glo_abi_stdin_buf_take(uint8_t *dst, size_t cap) {
    GLO_STDIN_LOCK();
    size_t n = glo_stdin_carry_len;
    if (n > cap) n = cap;
    if (n > 0 && dst && glo_stdin_carry) {
        memcpy(dst, glo_stdin_carry, n);
        size_t rem = glo_stdin_carry_len - n;
        if (rem > 0) {
            memmove(glo_stdin_carry, glo_stdin_carry + n, rem);
            glo_stdin_carry_len = rem;
        } else {
            free(glo_stdin_carry);
            glo_stdin_carry = NULL;
            glo_stdin_carry_len = 0;
        }
    }
    GLO_STDIN_UNLOCK();
    return n;
}

void glo_abi_stdin_buf_put(const uint8_t *src, size_t len) {
    if (!src || len == 0) return;
    GLO_STDIN_LOCK();
    uint8_t *nb = (uint8_t *)malloc(len + glo_stdin_carry_len);
    if (nb) {
        memcpy(nb, src, len);
        if (glo_stdin_carry_len > 0 && glo_stdin_carry) {
            memcpy(nb + len, glo_stdin_carry, glo_stdin_carry_len);
        }
        free(glo_stdin_carry);
        glo_stdin_carry = nb;
        glo_stdin_carry_len += len;
    }
    GLO_STDIN_UNLOCK();
}

/* ============================================================================
 * Reactor ABI shims (`epoll`, `eventfd`, `timerfd`, `O_NONBLOCK`)
 * Uses exact target-native struct layouts (`struct epoll_event` is 12B packed
 * on x86-64 Linux, 16B aligned on aarch64 Linux!).
 * ============================================================================ */

int32_t glo_abi_set_nonblocking(int32_t fd, int32_t on) {
#if defined(_WIN32)
    u_long mode = on ? 1UL : 0UL;
    if (ioctlsocket((SOCKET)(intptr_t)fd, FIONBIO, &mode) != 0) {
        errno = EIO;
        return -1;
    }
    return 0;
#else
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags < 0) return -1;
    int next = on ? (flags | O_NONBLOCK) : (flags & ~O_NONBLOCK);
    return (fcntl(fd, F_SETFL, next) < 0) ? -1 : 0;
#endif
}

int32_t glo_abi_epoll_create(void) {
#if defined(__linux__)
    return (int32_t)epoll_create1(EPOLL_CLOEXEC);
#else
    errno = ENOSYS;
    return -1;
#endif
}

int32_t glo_abi_epoll_ctl(int32_t epfd, int32_t op, int32_t fd, uint32_t events, uint64_t token) {
#if defined(__linux__)
    if (op == EPOLL_CTL_DEL) {
        return (int32_t)epoll_ctl(epfd, EPOLL_CTL_DEL, fd, NULL);
    }
    struct epoll_event ev;
    memset(&ev, 0, sizeof(ev));
    ev.events = events;
    ev.data.u64 = token;
    return (int32_t)epoll_ctl(epfd, op, fd, &ev);
#else
    (void)epfd; (void)op; (void)fd; (void)events; (void)token;
    errno = ENOSYS;
    return -1;
#endif
}

int32_t glo_abi_epoll_wait(int32_t epfd, uint32_t *out_events, uint64_t *out_tokens, int32_t maxevents, int32_t timeout_ms) {
#if defined(__linux__)
    if (maxevents <= 0) return 0;
    struct epoll_event stack_evs[64];
    struct epoll_event *evs = stack_evs;
    if (maxevents > 64) {
        evs = (struct epoll_event *)malloc((size_t)maxevents * sizeof(struct epoll_event));
        if (!evs) { errno = ENOMEM; return -1; }
    }
    int n;
    do {
        n = epoll_wait(epfd, evs, maxevents, timeout_ms);
    } while (n < 0 && errno == EINTR);
    if (n > 0) {
        for (int i = 0; i < n; i++) {
            out_events[i] = evs[i].events;
            out_tokens[i] = evs[i].data.u64;
        }
    }
    if (evs != stack_evs) free(evs);
    return (int32_t)n;
#else
    (void)epfd; (void)out_events; (void)out_tokens; (void)maxevents; (void)timeout_ms;
    errno = ENOSYS;
    return -1;
#endif
}

int32_t glo_abi_eventfd_create(uint32_t initval, int32_t nonblocking) {
#if defined(__linux__)
    int flags = EFD_CLOEXEC | (nonblocking ? EFD_NONBLOCK : 0);
    return (int32_t)eventfd(initval, flags);
#else
    (void)initval; (void)nonblocking;
    errno = ENOSYS;
    return -1;
#endif
}

int32_t glo_abi_timerfd_create(void) {
#if defined(__linux__)
    return (int32_t)timerfd_create(CLOCK_MONOTONIC, TFD_CLOEXEC | TFD_NONBLOCK);
#else
    errno = ENOSYS;
    return -1;
#endif
}

int32_t glo_abi_timerfd_settime(int32_t fd, int32_t abstime, int64_t secs, int64_t nanos) {
#if defined(__linux__)
    struct itimerspec spec;
    memset(&spec, 0, sizeof(spec));
    spec.it_value.tv_sec = (time_t)secs;
    spec.it_value.tv_nsec = (long)nanos;
    return (int32_t)timerfd_settime(fd, abstime ? TFD_TIMER_ABSTIME : 0, &spec, NULL);
#else
    (void)fd; (void)abstime; (void)secs; (void)nanos;
    errno = ENOSYS;
    return -1;
#endif
}

/* ============================================================================
 * Task pool sync & completion event ABI shims (`std::task`)
 * Uses exact target-native `pthread_mutex_t` / `pthread_cond_t` (or Win32
 * SRWLOCK + CONDITION_VARIABLE + Event on Windows) with zero hardcoded offsets.
 * ============================================================================ */

typedef struct {
#if defined(_WIN32)
    SRWLOCK mu;
    CONDITION_VARIABLE cv;
#else
    pthread_mutex_t mu;
    pthread_cond_t cv;
#endif
    int64_t epoch;
    int64_t shutdown;
} GloPoolSync;

void *glo_abi_pool_sync_new(void) {
    GloPoolSync *s = (GloPoolSync *)calloc(1, sizeof(GloPoolSync));
    if (!s) return NULL;
#if defined(_WIN32)
    InitializeSRWLock(&s->mu);
    InitializeConditionVariable(&s->cv);
#else
    (void)pthread_mutex_init(&s->mu, NULL);
    (void)pthread_cond_init(&s->cv, NULL);
#endif
    return (void *)s;
}

void glo_abi_pool_sync_destroy(void *p) {
    GloPoolSync *s = (GloPoolSync *)p;
    if (!s) return;
#if !defined(_WIN32)
    (void)pthread_cond_destroy(&s->cv);
    (void)pthread_mutex_destroy(&s->mu);
#endif
    free(s);
}

int64_t glo_abi_pool_sync_read_epoch(void *p) {
    GloPoolSync *s = (GloPoolSync *)p;
#if defined(_WIN32)
    AcquireSRWLockExclusive(&s->mu);
    int64_t ep = s->epoch;
    ReleaseSRWLockExclusive(&s->mu);
    return ep;
#else
    (void)pthread_mutex_lock(&s->mu);
    int64_t ep = s->epoch;
    (void)pthread_mutex_unlock(&s->mu);
    return ep;
#endif
}

void glo_abi_pool_sync_notify_one(void *p) {
    GloPoolSync *s = (GloPoolSync *)p;
#if defined(_WIN32)
    AcquireSRWLockExclusive(&s->mu);
    s->epoch += 1;
    WakeConditionVariable(&s->cv);
    ReleaseSRWLockExclusive(&s->mu);
#else
    (void)pthread_mutex_lock(&s->mu);
    s->epoch += 1;
    (void)pthread_cond_signal(&s->cv);
    (void)pthread_mutex_unlock(&s->mu);
#endif
}

void glo_abi_pool_sync_shutdown_all(void *p) {
    GloPoolSync *s = (GloPoolSync *)p;
#if defined(_WIN32)
    AcquireSRWLockExclusive(&s->mu);
    s->epoch += 1;
    s->shutdown = 1;
    WakeAllConditionVariable(&s->cv);
    ReleaseSRWLockExclusive(&s->mu);
#else
    (void)pthread_mutex_lock(&s->mu);
    s->epoch += 1;
    s->shutdown = 1;
    (void)pthread_cond_broadcast(&s->cv);
    (void)pthread_mutex_unlock(&s->mu);
#endif
}

int32_t glo_abi_pool_sync_wait_if_unchanged(void *p, int64_t seen_epoch) {
    GloPoolSync *s = (GloPoolSync *)p;
#if defined(_WIN32)
    AcquireSRWLockExclusive(&s->mu);
    while (s->epoch == seen_epoch && s->shutdown == 0) {
        SleepConditionVariableSRW(&s->cv, &s->mu, INFINITE, 0);
    }
    int32_t sd = (s->shutdown != 0) ? 1 : 0;
    ReleaseSRWLockExclusive(&s->mu);
    return sd;
#else
    (void)pthread_mutex_lock(&s->mu);
    while (s->epoch == seen_epoch && s->shutdown == 0) {
        (void)pthread_cond_wait(&s->cv, &s->mu);
    }
    int32_t sd = (s->shutdown != 0) ? 1 : 0;
    (void)pthread_mutex_unlock(&s->mu);
    return sd;
#endif
}

typedef struct {
#if defined(_WIN32)
    HANDLE ev;
#elif defined(__linux__)
    int fd;
#else
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int signaled;
#endif
} GloTaskEvent;

void *glo_abi_task_event_new(void) {
    GloTaskEvent *e = (GloTaskEvent *)calloc(1, sizeof(GloTaskEvent));
    if (!e) return NULL;
#if defined(_WIN32)
    e->ev = CreateEventA(NULL, TRUE, FALSE, NULL);
    if (!e->ev) { free(e); return NULL; }
#elif defined(__linux__)
    e->fd = eventfd(0, EFD_CLOEXEC);
    if (e->fd < 0) { free(e); return NULL; }
#else
    (void)pthread_mutex_init(&e->mu, NULL);
    (void)pthread_cond_init(&e->cv, NULL);
    e->signaled = 0;
#endif
    return (void *)e;
}

void glo_abi_task_event_signal(void *ev) {
    GloTaskEvent *e = (GloTaskEvent *)ev;
    if (!e) return;
#if defined(_WIN32)
    SetEvent(e->ev);
#elif defined(__linux__)
    if (e->fd >= 0) {
        uint64_t one = 1;
        ssize_t ignored = write(e->fd, &one, sizeof(one));
        (void)ignored;
    }
#else
    (void)pthread_mutex_lock(&e->mu);
    e->signaled = 1;
    (void)pthread_cond_broadcast(&e->cv);
    (void)pthread_mutex_unlock(&e->mu);
#endif
}

void glo_abi_task_event_wait(void *ev) {
    GloTaskEvent *e = (GloTaskEvent *)ev;
    if (!e) return;
#if defined(_WIN32)
    WaitForSingleObject(e->ev, INFINITE);
#elif defined(__linux__)
    if (e->fd >= 0) {
        uint64_t val = 0;
        while (read(e->fd, &val, sizeof(val)) < 0 && errno == EINTR) {}
    }
#else
    (void)pthread_mutex_lock(&e->mu);
    while (!e->signaled) {
        (void)pthread_cond_wait(&e->cv, &e->mu);
    }
    (void)pthread_mutex_unlock(&e->mu);
#endif
}

void glo_abi_task_event_destroy(void *ev) {
    GloTaskEvent *e = (GloTaskEvent *)ev;
    if (!e) return;
#if defined(_WIN32)
    if (e->ev) CloseHandle(e->ev);
#elif defined(__linux__)
    if (e->fd >= 0) close(e->fd);
#else
    (void)pthread_cond_destroy(&e->cv);
    (void)pthread_mutex_destroy(&e->mu);
#endif
    free(e);
}

/* ============================================================================
 * Portable networking ABI shims (`std::net`)
 *
 * Canonical 20-byte address layout (`addr20`):
 *   [0]      family: 4 (IPv4) or 6 (IPv6)
 *   [1]      reserved (0)
 *   [2..3]   port (big-endian u16)
 *   [4..7]   IPv4 octets (when family == 4)
 *   [4..19]  IPv6 octets (when family == 6)
 *
 * Eliminates Linux-only `AF_INET6=10`, `SOL_SOCKET=1`, `SOCK_CLOEXEC`,
 * `accept4`, `MSG_NOSIGNAL`, `struct sockaddr_in6`, `struct timeval`, and
 * `struct addrinfo` offsets across Linux, macOS, and Windows (Winsock2).
 * ============================================================================ */

#if defined(_WIN32)
static INIT_ONCE glo_wsa_once = INIT_ONCE_STATIC_INIT;
static int glo_wsa_status = 0;

static BOOL CALLBACK glo_wsa_init_cb(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    (void)once; (void)param; (void)ctx;
    WSADATA wsa;
    glo_wsa_status = WSAStartup(MAKEWORD(2, 2), &wsa);
    return TRUE;
}

static int glo_net_ensure_init(void) {
    InitOnceExecuteOnce(&glo_wsa_once, glo_wsa_init_cb, NULL, NULL);
    return glo_wsa_status == 0 ? 0 : -1;
}

static int32_t glo_wsa_to_errno(int wsa) {
    switch (wsa) {
        case 0:                return 0;
        case WSAEINTR:         return 4;   /* EINTR */
        case WSAEBADF:         return 9;   /* EBADF */
        case WSAEACCES:        return 13;  /* EACCES */
        case WSAEFAULT:        return 14;  /* EFAULT */
        case WSAEINVAL:        return 22;  /* EINVAL */
        case WSAEMFILE:        return 24;  /* EMFILE */
        case WSAEWOULDBLOCK:   return 11;  /* EAGAIN */
        case WSAEINPROGRESS:
        case WSAEALREADY:      return 115; /* EINPROGRESS */
        case WSAEMSGSIZE:      return 90;  /* EMSGSIZE */
        case WSAEADDRINUSE:    return 98;  /* EADDRINUSE */
        case WSAEADDRNOTAVAIL: return 99;  /* EADDRNOTAVAIL */
        case WSAENETDOWN:      return 100; /* ENETDOWN */
        case WSAENETUNREACH:   return 101; /* ENETUNREACH */
        case WSAECONNABORTED:  return 103; /* ECONNABORTED */
        case WSAECONNRESET:
        case WSAESHUTDOWN:     return 104; /* ECONNRESET */
        case WSAENOBUFS:       return 105; /* ENOBUFS */
        case WSAEISCONN:       return 106; /* EISCONN */
        case WSAENOTCONN:      return 107; /* ENOTCONN */
        case WSAETIMEDOUT:     return 110; /* ETIMEDOUT */
        case WSAECONNREFUSED:  return 111; /* ECONNREFUSED */
        case WSAEHOSTUNREACH:  return 113; /* EHOSTUNREACH */
        default:               return 5;   /* EIO */
    }
}

static int32_t glo_net_set_last_err(int wsa) {
    int32_t code = glo_wsa_to_errno(wsa);
    errno = code;
    return code;
}
#else
static int glo_net_ensure_init(void) { return 0; }

static int32_t glo_posix_norm_errno(int e) {
    if (e == EAGAIN || e == EWOULDBLOCK) return 11;
    if (e == EINPROGRESS) return 115;
    if (e == ETIMEDOUT) return 110;
    if (e == EINTR) return 4;
    return (int32_t)e;
}
#endif

int32_t glo_abi_net_last_error(void) {
#if defined(_WIN32)
    return (int32_t)errno;
#else
    return glo_posix_norm_errno(errno);
#endif
}

static socklen_t glo_net_pack_addr(const uint8_t *addr20, struct sockaddr_storage *ss) {
    memset(ss, 0, sizeof(*ss));
    uint16_t port = (uint16_t)(((uint16_t)addr20[2] << 8) | (uint16_t)addr20[3]);
    if (addr20[0] == 6) {
        struct sockaddr_in6 *s6 = (struct sockaddr_in6 *)ss;
        s6->sin6_family = AF_INET6;
        s6->sin6_port = htons(port);
        memcpy(&s6->sin6_addr, addr20 + 4, 16);
        return (socklen_t)sizeof(struct sockaddr_in6);
    } else {
        struct sockaddr_in *s4 = (struct sockaddr_in *)ss;
        s4->sin_family = AF_INET;
        s4->sin_port = htons(port);
        memcpy(&s4->sin_addr, addr20 + 4, 4);
        return (socklen_t)sizeof(struct sockaddr_in);
    }
}

static void glo_net_unpack_addr(const struct sockaddr *sa, uint8_t *addr20) {
    memset(addr20, 0, 20);
    if (!sa) {
        addr20[0] = 4;
        return;
    }
    if (sa->sa_family == AF_INET) {
        const struct sockaddr_in *s4 = (const struct sockaddr_in *)sa;
        uint16_t port = ntohs(s4->sin_port);
        addr20[0] = 4;
        addr20[2] = (uint8_t)(port >> 8);
        addr20[3] = (uint8_t)(port & 0xFF);
        memcpy(addr20 + 4, &s4->sin_addr, 4);
    } else if (sa->sa_family == AF_INET6) {
        const struct sockaddr_in6 *s6 = (const struct sockaddr_in6 *)sa;
        uint16_t port = ntohs(s6->sin6_port);
        addr20[0] = 6;
        addr20[2] = (uint8_t)(port >> 8);
        addr20[3] = (uint8_t)(port & 0xFF);
        memcpy(addr20 + 4, &s6->sin6_addr, 16);
    } else {
        addr20[0] = 4;
    }
}

int32_t glo_abi_net_socket(int32_t family, int32_t kind, int32_t nonblock) {
    if (glo_net_ensure_init() < 0) { errno = EIO; return -1; }
    int af = (family == 6) ? AF_INET6 : AF_INET;
    int stype = (kind == 2) ? SOCK_DGRAM : SOCK_STREAM;
#if defined(_WIN32)
    SOCKET s = WSASocketA(af, stype, 0, NULL, 0, WSA_FLAG_NO_HANDLE_INHERIT);
    if (s == INVALID_SOCKET) {
        glo_net_set_last_err(WSAGetLastError());
        return -1;
    }
    if (stype == SOCK_DGRAM) {
        /* Disable Windows-specific WSAECONNRESET on unconnected UDP sockets
         * (RFC 1122 / POSIX parity; re-enabled on connect()). */
        BOOL connreset = FALSE;
        DWORD br = 0;
        (void)WSAIoctl(s, (DWORD)0x9800000C /* SIO_UDP_CONNRESET */,
                       &connreset, (DWORD)sizeof(connreset), NULL, 0, &br, NULL, NULL);
    }
    if (nonblock) {
        u_long mode = 1UL;
        if (ioctlsocket(s, FIONBIO, &mode) != 0) {
            int wsa = WSAGetLastError();
            closesocket(s);
            glo_net_set_last_err(wsa);
            return -1;
        }
    }
    return (int32_t)(intptr_t)s;
#else
    int flags = stype;
#  if defined(SOCK_CLOEXEC)
    flags |= SOCK_CLOEXEC;
#  endif
#  if defined(SOCK_NONBLOCK)
    if (nonblock) flags |= SOCK_NONBLOCK;
#  endif
    int fd = socket(af, flags, 0);
    if (fd < 0) return -1;
#  if !defined(SOCK_CLOEXEC)
    (void)fcntl(fd, F_SETFD, FD_CLOEXEC);
#  endif
#  if !defined(SOCK_NONBLOCK)
    if (nonblock) {
        int fl = fcntl(fd, F_GETFL, 0);
        if (fl >= 0) (void)fcntl(fd, F_SETFL, fl | O_NONBLOCK);
    }
#  endif
#  if defined(SO_NOSIGPIPE)
    int one = 1;
    (void)setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#  endif
    return (int32_t)fd;
#endif
}

int32_t glo_abi_net_close(int32_t fd) {
    if (fd < 0) return 0;
#if defined(_WIN32)
    if (closesocket((SOCKET)(intptr_t)fd) != 0) {
        glo_net_set_last_err(WSAGetLastError());
        return -1;
    }
    return 0;
#else
    return (int32_t)close(fd);
#endif
}

int32_t glo_abi_net_bind(int32_t fd, const uint8_t *addr20, int32_t reuse_addr) {
    struct sockaddr_storage ss;
    socklen_t slen = glo_net_pack_addr(addr20, &ss);
#if defined(_WIN32)
    SOCKET s = (SOCKET)(intptr_t)fd;
    if (reuse_addr) {
        int one = 1;
        (void)setsockopt(s, SOL_SOCKET, SO_REUSEADDR, (const char *)&one, (int)sizeof(one));
    }
    if (bind(s, (const struct sockaddr *)&ss, (int)slen) != 0) {
        glo_net_set_last_err(WSAGetLastError());
        return -1;
    }
    return 0;
#else
    if (reuse_addr) {
        int one = 1;
        (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    }
    return (bind(fd, (const struct sockaddr *)&ss, slen) < 0) ? -1 : 0;
#endif
}

int32_t glo_abi_net_listen(int32_t fd, int32_t backlog) {
#if defined(_WIN32)
    if (listen((SOCKET)(intptr_t)fd, backlog) != 0) {
        glo_net_set_last_err(WSAGetLastError());
        return -1;
    }
    return 0;
#else
    return (listen(fd, backlog) < 0) ? -1 : 0;
#endif
}

int32_t glo_abi_net_accept(int32_t fd, uint8_t *out_addr20, int32_t nonblock) {
    struct sockaddr_storage ss;
    socklen_t slen = (socklen_t)sizeof(ss);
#if defined(_WIN32)
    int wlen = (int)slen;
    SOCKET c = accept((SOCKET)(intptr_t)fd, (struct sockaddr *)&ss, &wlen);
    if (c == INVALID_SOCKET) {
        glo_net_set_last_err(WSAGetLastError());
        return -1;
    }
    SetHandleInformation((HANDLE)c, HANDLE_FLAG_INHERIT, 0);
    if (nonblock) {
        u_long mode = 1UL;
        if (ioctlsocket(c, FIONBIO, &mode) != 0) {
            int wsa = WSAGetLastError();
            closesocket(c);
            glo_net_set_last_err(wsa);
            return -1;
        }
    }
    if (out_addr20) glo_net_unpack_addr((const struct sockaddr *)&ss, out_addr20);
    return (int32_t)(intptr_t)c;
#else
    int c;
#  if defined(__linux__)
    int aflags = SOCK_CLOEXEC | (nonblock ? SOCK_NONBLOCK : 0);
    do {
        slen = (socklen_t)sizeof(ss);
        c = accept4(fd, (struct sockaddr *)&ss, &slen, aflags);
    } while (c < 0 && errno == EINTR);
#  else
    do {
        slen = (socklen_t)sizeof(ss);
        c = accept(fd, (struct sockaddr *)&ss, &slen);
    } while (c < 0 && errno == EINTR);
    if (c >= 0) {
        (void)fcntl(c, F_SETFD, FD_CLOEXEC);
        if (nonblock) {
            int fl = fcntl(c, F_GETFL, 0);
            if (fl >= 0) (void)fcntl(c, F_SETFL, fl | O_NONBLOCK);
        }
#    if defined(SO_NOSIGPIPE)
        int one = 1;
        (void)setsockopt(c, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#    endif
    }
#  endif
    if (c < 0) return -1;
    if (out_addr20) glo_net_unpack_addr((const struct sockaddr *)&ss, out_addr20);
    return (int32_t)c;
#endif
}

int32_t glo_abi_net_connect(int32_t fd, const uint8_t *addr20) {
    struct sockaddr_storage ss;
    socklen_t slen = glo_net_pack_addr(addr20, &ss);
#if defined(_WIN32)
    SOCKET s = (SOCKET)(intptr_t)fd;
    if (connect(s, (const struct sockaddr *)&ss, (int)slen) != 0) {
        int wsa = WSAGetLastError();
        if (wsa == WSAEWOULDBLOCK || wsa == WSAEINPROGRESS) {
            errno = 115; /* EINPROGRESS */
        } else {
            glo_net_set_last_err(wsa);
        }
        return -1;
    }
    int stype = 0;
    int stlen = (int)sizeof(stype);
    if (getsockopt(s, SOL_SOCKET, SO_TYPE, (char *)&stype, &stlen) == 0 && stype == SOCK_DGRAM) {
        BOOL connreset = TRUE;
        DWORD br = 0;
        (void)WSAIoctl(s, (DWORD)0x9800000C /* SIO_UDP_CONNRESET */,
                       &connreset, (DWORD)sizeof(connreset), NULL, 0, &br, NULL, NULL);
    }
    return 0;
#else
    if (connect(fd, (const struct sockaddr *)&ss, slen) < 0) return -1;
    return 0;
#endif
}

int32_t glo_abi_net_so_error(int32_t fd) {
    int err = 0;
#if defined(_WIN32)
    int len = (int)sizeof(err);
    if (getsockopt((SOCKET)(intptr_t)fd, SOL_SOCKET, SO_ERROR, (char *)&err, &len) != 0) {
        glo_net_set_last_err(WSAGetLastError());
        return -1;
    }
    return glo_wsa_to_errno(err);
#else
    socklen_t len = (socklen_t)sizeof(err);
    if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &len) < 0) return -1;
    return glo_posix_norm_errno(err);
#endif
}

int32_t glo_abi_net_connect_timeout(int32_t fd, const uint8_t *addr20, int32_t timeout_ms) {
    struct sockaddr_storage ss;
    socklen_t slen = glo_net_pack_addr(addr20, &ss);
    if (timeout_ms <= 0) timeout_ms = 1;
#if defined(_WIN32)
    SOCKET s = (SOCKET)(intptr_t)fd;
    u_long nb = 1UL;
    if (ioctlsocket(s, FIONBIO, &nb) != 0) {
        glo_net_set_last_err(WSAGetLastError());
        return -1;
    }
    int r = connect(s, (const struct sockaddr *)&ss, (int)slen);
    int out_rc = 0;
    int saved_err = 0;
    if (r != 0) {
        int wsa = WSAGetLastError();
        if (wsa != WSAEWOULDBLOCK && wsa != WSAEINPROGRESS) {
            out_rc = -1;
            saved_err = glo_wsa_to_errno(wsa);
        } else {
            WSAPOLLFD pfd;
            pfd.fd = s;
            pfd.events = POLLWRNORM;
            pfd.revents = 0;
            int pn = WSAPoll(&pfd, 1, timeout_ms);
            if (pn < 0) {
                out_rc = -1;
                saved_err = glo_wsa_to_errno(WSAGetLastError());
            } else if (pn == 0) {
                out_rc = -1;
                saved_err = 110; /* ETIMEDOUT */
            } else {
                int soe = glo_abi_net_so_error(fd);
                if (soe < 0) {
                    out_rc = -1;
                    saved_err = errno;
                } else if (soe != 0) {
                    out_rc = -1;
                    saved_err = soe;
                }
            }
        }
    }
    nb = 0UL;
    (void)ioctlsocket(s, FIONBIO, &nb);
    if (out_rc < 0) errno = saved_err;
    return out_rc;
#else
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags < 0) return -1;
    (void)fcntl(fd, F_SETFL, flags | O_NONBLOCK);
    int r = connect(fd, (const struct sockaddr *)&ss, slen);
    int out_rc = 0;
    int saved_err = 0;
    if (r < 0) {
        if (errno != EINPROGRESS) {
            out_rc = -1;
            saved_err = errno;
        } else {
            struct pollfd pfd;
            pfd.fd = fd;
            pfd.events = POLLOUT;
            pfd.revents = 0;
            int pn;
            do {
                pn = poll(&pfd, 1, timeout_ms);
            } while (pn < 0 && errno == EINTR);
            if (pn < 0) {
                out_rc = -1;
                saved_err = errno;
            } else if (pn == 0) {
                out_rc = -1;
                saved_err = ETIMEDOUT;
            } else {
                int soe = 0;
                socklen_t sl = sizeof(soe);
                if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &soe, &sl) < 0) {
                    out_rc = -1;
                    saved_err = errno;
                } else if (soe != 0) {
                    out_rc = -1;
                    saved_err = soe;
                }
            }
        }
    }
    (void)fcntl(fd, F_SETFL, flags);
    if (out_rc < 0) errno = saved_err;
    return out_rc;
#endif
}

intptr_t glo_abi_net_recv(int32_t fd, uint8_t *buf, size_t len, int32_t peek, int32_t nonblock) {
#if defined(_WIN32)
    (void)nonblock;
    int flags = peek ? MSG_PEEK : 0;
    int n = (len > (size_t)INT32_MAX) ? INT32_MAX : (int)len;
    int k = recv((SOCKET)(intptr_t)fd, (char *)buf, n, flags);
    if (k < 0) {
        glo_net_set_last_err(WSAGetLastError());
        return -1;
    }
    return (intptr_t)k;
#else
    int flags = (peek ? MSG_PEEK : 0);
#  if defined(MSG_DONTWAIT)
    if (nonblock) flags |= MSG_DONTWAIT;
#  else
    (void)nonblock;
#  endif
    ssize_t k;
    do {
        k = recv(fd, buf, len, flags);
    } while (k < 0 && errno == EINTR);
    return (intptr_t)k;
#endif
}

intptr_t glo_abi_net_send(int32_t fd, const uint8_t *buf, size_t len, int32_t nonblock) {
#if defined(_WIN32)
    (void)nonblock;
    int n = (len > (size_t)INT32_MAX) ? INT32_MAX : (int)len;
    int k = send((SOCKET)(intptr_t)fd, (const char *)buf, n, 0);
    if (k < 0) {
        glo_net_set_last_err(WSAGetLastError());
        return -1;
    }
    return (intptr_t)k;
#else
    int flags = 0;
#  if defined(MSG_NOSIGNAL)
    flags |= MSG_NOSIGNAL;
#  endif
#  if defined(MSG_DONTWAIT)
    if (nonblock) flags |= MSG_DONTWAIT;
#  else
    (void)nonblock;
#  endif
    ssize_t k;
    do {
        k = send(fd, buf, len, flags);
    } while (k < 0 && errno == EINTR);
    return (intptr_t)k;
#endif
}

intptr_t glo_abi_net_recv_from(int32_t fd, uint8_t *buf, size_t len, int32_t peek, int32_t nonblock, uint8_t *out_addr20) {
    struct sockaddr_storage ss;
#if defined(_WIN32)
    (void)nonblock;
    int flags = peek ? MSG_PEEK : 0;
    int n = (len > (size_t)INT32_MAX) ? INT32_MAX : (int)len;
    int slen = (int)sizeof(ss);
    int k = recvfrom((SOCKET)(intptr_t)fd, (char *)buf, n, flags, (struct sockaddr *)&ss, &slen);
    if (k < 0) {
        glo_net_set_last_err(WSAGetLastError());
        return -1;
    }
    if (out_addr20) glo_net_unpack_addr((const struct sockaddr *)&ss, out_addr20);
    return (intptr_t)k;
#else
    int flags = (peek ? MSG_PEEK : 0);
#  if defined(MSG_DONTWAIT)
    if (nonblock) flags |= MSG_DONTWAIT;
#  else
    (void)nonblock;
#  endif
    socklen_t slen = (socklen_t)sizeof(ss);
    ssize_t k;
    do {
        slen = (socklen_t)sizeof(ss);
        k = recvfrom(fd, buf, len, flags, (struct sockaddr *)&ss, &slen);
    } while (k < 0 && errno == EINTR);
    if (k < 0) return -1;
    if (out_addr20) glo_net_unpack_addr((const struct sockaddr *)&ss, out_addr20);
    return (intptr_t)k;
#endif
}

intptr_t glo_abi_net_send_to(int32_t fd, const uint8_t *buf, size_t len, int32_t nonblock, const uint8_t *addr20) {
    struct sockaddr_storage ss;
    socklen_t slen = glo_net_pack_addr(addr20, &ss);
#if defined(_WIN32)
    (void)nonblock;
    int n = (len > (size_t)INT32_MAX) ? INT32_MAX : (int)len;
    int k = sendto((SOCKET)(intptr_t)fd, (const char *)buf, n, 0, (const struct sockaddr *)&ss, (int)slen);
    if (k < 0) {
        glo_net_set_last_err(WSAGetLastError());
        return -1;
    }
    return (intptr_t)k;
#else
    int flags = 0;
#  if defined(MSG_NOSIGNAL)
    flags |= MSG_NOSIGNAL;
#  endif
#  if defined(MSG_DONTWAIT)
    if (nonblock) flags |= MSG_DONTWAIT;
#  else
    (void)nonblock;
#  endif
    ssize_t k;
    do {
        k = sendto(fd, buf, len, flags, (const struct sockaddr *)&ss, slen);
    } while (k < 0 && errno == EINTR);
    return (intptr_t)k;
#endif
}

int32_t glo_abi_net_shutdown(int32_t fd, int32_t how) {
#if defined(_WIN32)
    int h = (how == 0) ? SD_RECEIVE : ((how == 1) ? SD_SEND : SD_BOTH);
    if (shutdown((SOCKET)(intptr_t)fd, h) != 0) {
        glo_net_set_last_err(WSAGetLastError());
        return -1;
    }
    return 0;
#else
    int h = (how == 0) ? SHUT_RD : ((how == 1) ? SHUT_WR : SHUT_RDWR);
    return (shutdown(fd, h) < 0) ? -1 : 0;
#endif
}

int32_t glo_abi_net_addr(int32_t fd, int32_t peer, uint8_t *out_addr20) {
    struct sockaddr_storage ss;
#if defined(_WIN32)
    int slen = (int)sizeof(ss);
    SOCKET s = (SOCKET)(intptr_t)fd;
    int r = peer ? getpeername(s, (struct sockaddr *)&ss, &slen)
                 : getsockname(s, (struct sockaddr *)&ss, &slen);
    if (r != 0) {
        glo_net_set_last_err(WSAGetLastError());
        return -1;
    }
    if (out_addr20) glo_net_unpack_addr((const struct sockaddr *)&ss, out_addr20);
    return 0;
#else
    socklen_t slen = (socklen_t)sizeof(ss);
    int r = peer ? getpeername(fd, (struct sockaddr *)&ss, &slen)
                 : getsockname(fd, (struct sockaddr *)&ss, &slen);
    if (r < 0) return -1;
    if (out_addr20) glo_net_unpack_addr((const struct sockaddr *)&ss, out_addr20);
    return 0;
#endif
}

int32_t glo_abi_net_set_option(int32_t fd, int32_t opt, int64_t val1, int64_t val2) {
#if defined(_WIN32)
    SOCKET s = (SOCKET)(intptr_t)fd;
    int r = 0;
    if (opt == 1) { /* NoDelay */
        int v = val1 ? 1 : 0;
        r = setsockopt(s, IPPROTO_TCP, TCP_NODELAY, (const char *)&v, (int)sizeof(v));
    } else if (opt == 2) { /* Broadcast */
        int v = val1 ? 1 : 0;
        r = setsockopt(s, SOL_SOCKET, SO_BROADCAST, (const char *)&v, (int)sizeof(v));
    } else if (opt == 3) { /* Ttl */
        struct sockaddr_storage ss;
        int slen = (int)sizeof(ss);
        int v = (int)val1;
        if (getsockname(s, (struct sockaddr *)&ss, &slen) == 0 && ss.ss_family == AF_INET6) {
            r = setsockopt(s, IPPROTO_IPV6, IPV6_UNICAST_HOPS, (const char *)&v, (int)sizeof(v));
        } else {
            r = setsockopt(s, IPPROTO_IP, IP_TTL, (const char *)&v, (int)sizeof(v));
        }
    } else if (opt == 4 || opt == 5) { /* ReadTimeout / WriteTimeout */
        DWORD ms = 0;
        if (val1 >= 0) {
            int64_t total = val1 * 1000 + (val2 + 999) / 1000;
            if (total <= 0) total = 1;
            if (total > (int64_t)UINT32_MAX) total = (int64_t)UINT32_MAX;
            ms = (DWORD)total;
        }
        r = setsockopt(s, SOL_SOCKET, (opt == 4) ? SO_RCVTIMEO : SO_SNDTIMEO, (const char *)&ms, (int)sizeof(ms));
    } else {
        errno = EINVAL;
        return -1;
    }
    if (r != 0) {
        glo_net_set_last_err(WSAGetLastError());
        return -1;
    }
    return 0;
#else
    int r = 0;
    if (opt == 1) { /* NoDelay */
        int v = val1 ? 1 : 0;
        r = setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &v, sizeof(v));
    } else if (opt == 2) { /* Broadcast */
        int v = val1 ? 1 : 0;
        r = setsockopt(fd, SOL_SOCKET, SO_BROADCAST, &v, sizeof(v));
    } else if (opt == 3) { /* Ttl */
        struct sockaddr_storage ss;
        socklen_t slen = (socklen_t)sizeof(ss);
        int v = (int)val1;
        if (getsockname(fd, (struct sockaddr *)&ss, &slen) == 0 && ss.ss_family == AF_INET6) {
            r = setsockopt(fd, IPPROTO_IPV6, IPV6_UNICAST_HOPS, &v, sizeof(v));
        } else {
            r = setsockopt(fd, IPPROTO_IP, IP_TTL, &v, sizeof(v));
        }
    } else if (opt == 4 || opt == 5) { /* ReadTimeout / WriteTimeout */
        struct timeval tv;
        if (val1 < 0) {
            tv.tv_sec = 0;
            tv.tv_usec = 0;
        } else {
            tv.tv_sec = (time_t)val1;
            tv.tv_usec = (suseconds_t)((val1 == 0 && val2 == 0) ? 1 : val2);
        }
        r = setsockopt(fd, SOL_SOCKET, (opt == 4) ? SO_RCVTIMEO : SO_SNDTIMEO, &tv, sizeof(tv));
    } else {
        errno = EINVAL;
        return -1;
    }
    return (r < 0) ? -1 : 0;
#endif
}

int32_t glo_abi_net_resolve(const char *host, uint16_t port, uint8_t **out_addrs, size_t *out_count) {
    if (!host || !out_addrs || !out_count) { errno = EINVAL; return -1; }
    *out_addrs = NULL;
    *out_count = 0;
    if (glo_net_ensure_init() < 0) { errno = EIO; return -1; }

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_socktype = SOCK_STREAM;
    struct addrinfo *res = NULL;
    int rc = getaddrinfo(host, NULL, &hints, &res);
    if (rc != 0) {
#if defined(_WIN32)
        return glo_net_set_last_err(rc);
#else
        if (rc == EAI_SYSTEM) return glo_posix_norm_errno(errno);
        return (int32_t)rc;
#endif
    }

    GloBuf b = {NULL, 0, 0};
    size_t count = 0;
    for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
        if (p->ai_family != AF_INET && p->ai_family != AF_INET6) continue;
        uint8_t a20[20];
        glo_net_unpack_addr(p->ai_addr, a20);
        a20[2] = (uint8_t)(port >> 8);
        a20[3] = (uint8_t)(port & 0xFF);
        if (!glo_buf_push(&b, a20, 20)) {
            free(b.ptr);
            freeaddrinfo(res);
            errno = ENOMEM;
            return ENOMEM;
        }
        count++;
    }
    freeaddrinfo(res);
    if (count == 0) {
        free(b.ptr);
        errno = EINVAL;
        return EINVAL;
    }
    *out_addrs = b.ptr;
    *out_count = count;
    return 0;
}

/* ============================================================================
 * RFC 7301 ALPN wire-format protocol selector callback (OpenSSL-compatible
 * signature, zero OpenSSL header/library dependency in `libglorious_rt.a`).
 * Prefers `"h2"`, falling back to `"http/1.1"`.
 * ============================================================================ */

static int glo_alpn_find(const uint8_t *in, unsigned int inlen, const char *proto, uint8_t plen) {
    unsigned int i = 0;
    while (i < inlen) {
        uint8_t n = in[i];
        if (n == 0 || i + 1U + (unsigned int)n > inlen) return 0;
        if (n == plen && memcmp(in + i + 1U, proto, plen) == 0) return 1;
        i += 1U + (unsigned int)n;
    }
    return 0;
}

static int glo_abi_alpn_select_h2(
    void *ssl,
    const uint8_t **out,
    uint8_t *outlen,
    const uint8_t *in,
    unsigned int inlen,
    void *arg
) {
    (void)ssl;
    (void)arg;
    static const uint8_t H2[2] = { 'h', '2' };
    static const uint8_t H11[8] = { 'h', 't', 't', 'p', '/', '1', '.', '1' };
    if (glo_alpn_find(in, inlen, "h2", 2)) {
        *out = H2;
        *outlen = 2;
        return 0; /* SSL_TLSEXT_ERR_OK */
    }
    if (glo_alpn_find(in, inlen, "http/1.1", 8)) {
        *out = H11;
        *outlen = 8;
        return 0; /* SSL_TLSEXT_ERR_OK */
    }
    return 3; /* SSL_TLSEXT_ERR_NOACK */
}

void *glo_abi_alpn_select_h2_ptr(void) {
    return (void *)(uintptr_t)&glo_abi_alpn_select_h2;
}

/* ============================================================================
 * Cross-platform TLS 1.2/1.3 + ALPN (`h2` / `http/1.1`) shim (`packages/http/tls`)
 *
 * - Windows (`_WIN32`): Native OS SChannel (`secur32.dll` + `crypt32.dll`) loaded
 *   dynamically via `LoadLibraryA` — zero OpenSSL or extra linker flags required.
 * - Linux / macOS: System OpenSSL (`libssl.so.3` / `libssl.so.1.1` / `libssl.so`
 *   / `libssl.dylib`) loaded lazily via `dlopen` — zero link-time `-lssl` needed
 *   in `libglorious_rt.a`.
 * ============================================================================ */

#if defined(_WIN32)

typedef PSecurityFunctionTableA (SEC_ENTRY *GloInitSecIfFn)(void);
typedef HCERTSTORE (WINAPI *GloPfxImportFn)(CRYPT_DATA_BLOB *, LPCWSTR, DWORD);
typedef PCCERT_CONTEXT (WINAPI *GloCertEnumFn)(HCERTSTORE, PCCERT_CONTEXT);
typedef BOOL (WINAPI *GloCertFreeCtxFn)(PCCERT_CONTEXT);
typedef BOOL (WINAPI *GloCertCloseStoreFn)(HCERTSTORE, DWORD);

static INIT_ONCE glo_sspi_once = INIT_ONCE_STATIC_INIT;
static PSecurityFunctionTableA glo_sspi = NULL;
static GloPfxImportFn glo_pfx_import = NULL;
static GloCertEnumFn glo_cert_enum = NULL;
static GloCertFreeCtxFn glo_cert_free_ctx = NULL;
static GloCertCloseStoreFn glo_cert_close_store = NULL;

static BOOL CALLBACK glo_sspi_init_cb(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    (void)once; (void)param; (void)ctx;
    HMODULE sec = LoadLibraryA("secur32.dll");
    if (sec) {
        GloInitSecIfFn init_fn = (GloInitSecIfFn)(uintptr_t)GetProcAddress(sec, "InitSecurityInterfaceA");
        if (init_fn) glo_sspi = init_fn();
    }
    HMODULE crypt = LoadLibraryA("crypt32.dll");
    if (crypt) {
        glo_pfx_import = (GloPfxImportFn)(uintptr_t)GetProcAddress(crypt, "PFXImportCertStore");
        glo_cert_enum = (GloCertEnumFn)(uintptr_t)GetProcAddress(crypt, "CertEnumCertificatesInStore");
        glo_cert_free_ctx = (GloCertFreeCtxFn)(uintptr_t)GetProcAddress(crypt, "CertFreeCertificateContext");
        glo_cert_close_store = (GloCertCloseStoreFn)(uintptr_t)GetProcAddress(crypt, "CertCloseStore");
    }
    return TRUE;
}

static int glo_sspi_ensure(void) {
    InitOnceExecuteOnce(&glo_sspi_once, glo_sspi_init_cb, NULL, NULL);
    return glo_sspi ? 0 : -1;
}

typedef struct {
    int is_server;
    int verify_peer;
    CredHandle cred;
    int has_cred;
    HCERTSTORE store;
    PCCERT_CONTEXT cert;
} GloWinTlsCtx;

typedef struct {
    SOCKET sock;
    CredHandle cred;
    CtxtHandle ctxt;
    int has_ctxt;
    int is_server;
    SecPkgContext_StreamSizes sizes;
    uint8_t *enc_buf;
    size_t enc_len;
    size_t enc_cap;
    uint8_t *dec_buf;
    size_t dec_off;
    size_t dec_len;
    size_t dec_cap;
    char alpn[32];
    size_t alpn_len;
} GloWinTlsStream;

static int glo_win_send_all(SOCKET s, const uint8_t *buf, size_t len) {
    size_t off = 0;
    while (off < len) {
        int chunk = (len - off > (size_t)INT32_MAX) ? INT32_MAX : (int)(len - off);
        int k = send(s, (const char *)(buf + off), chunk, 0);
        if (k <= 0) return -1;
        off += (size_t)k;
    }
    return 0;
}

static int glo_win_buf_grow(uint8_t **ptr, size_t *cap, size_t need) {
    if (need <= *cap) return 1;
    size_t ncap = (*cap) ? (*cap) * 2 : 16384;
    while (ncap < need) ncap *= 2;
    uint8_t *np = (uint8_t *)realloc(*ptr, ncap);
    if (!np) return 0;
    *ptr = np;
    *cap = ncap;
    return 1;
}

static void glo_win_query_alpn(GloWinTlsStream *st) {
    st->alpn[0] = '\0';
    st->alpn_len = 0;
    typedef struct {
        DWORD ProtoNegoStatus;
        DWORD ProtoNegoExt;
        BYTE ProtocolIdSize;
        BYTE ProtocolId[255];
    } GloSecAp;
    GloSecAp ap;
    memset(&ap, 0, sizeof(ap));
    if (glo_sspi->QueryContextAttributesA(&st->ctxt, SECPKG_ATTR_APPLICATION_PROTOCOL, &ap) == SEC_E_OK) {
        if (ap.ProtoNegoStatus == 1 && ap.ProtocolIdSize > 0 && ap.ProtocolIdSize < sizeof(st->alpn)) {
            memcpy(st->alpn, ap.ProtocolId, ap.ProtocolIdSize);
            st->alpn[ap.ProtocolIdSize] = '\0';
            st->alpn_len = (size_t)ap.ProtocolIdSize;
        }
    }
}

void *glo_abi_tls_client_ctx(int32_t verify_peer) {
    if (glo_sspi_ensure() < 0) return NULL;
    GloWinTlsCtx *c = (GloWinTlsCtx *)calloc(1, sizeof(GloWinTlsCtx));
    if (!c) return NULL;
    c->is_server = 0;
    c->verify_peer = verify_peer ? 1 : 0;

    SCHANNEL_CRED sc;
    memset(&sc, 0, sizeof(sc));
    sc.dwVersion = SCHANNEL_CRED_VERSION;
    sc.dwFlags = SCH_USE_STRONG_CRYPTO | SCH_CRED_NO_DEFAULT_CREDS;
    if (!verify_peer) {
        sc.dwFlags |= SCH_CRED_MANUAL_CRED_VALIDATION | SCH_CRED_IGNORE_NO_REVOCATION_CHECK | SCH_CRED_IGNORE_REVOCATION_OFFLINE;
    } else {
        sc.dwFlags |= SCH_CRED_AUTO_CRED_VALIDATION;
    }

    TimeStamp ts;
    SECURITY_STATUS ss = glo_sspi->AcquireCredentialsHandleA(
        NULL,
        (SEC_CHAR *)UNISP_NAME_A,
        SECPKG_CRED_OUTBOUND,
        NULL,
        &sc,
        NULL,
        NULL,
        &c->cred,
        &ts
    );
    if (ss != SEC_E_OK) {
        free(c);
        return NULL;
    }
    c->has_cred = 1;
    return (void *)c;
}

void *glo_abi_tls_server_ctx(const char *cert_path, const char *key_path) {
    (void)key_path;
    if (glo_sspi_ensure() < 0 || !cert_path || !glo_pfx_import || !glo_cert_enum) return NULL;
    /* On Windows SChannel, `cert_path` may be a PKCS#12 (.pfx/.p12) file (empty password). */
    FILE *fp = fopen(cert_path, "rb");
    if (!fp) return NULL;
    fseek(fp, 0, SEEK_END);
    long fsz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    if (fsz <= 0 || fsz > 10 * 1024 * 1024) { fclose(fp); return NULL; }
    uint8_t *raw = (uint8_t *)malloc((size_t)fsz);
    if (!raw) { fclose(fp); return NULL; }
    if (fread(raw, 1, (size_t)fsz, fp) != (size_t)fsz) { free(raw); fclose(fp); return NULL; }
    fclose(fp);

    CRYPT_DATA_BLOB blob;
    blob.cbData = (DWORD)fsz;
    blob.pbData = raw;
    HCERTSTORE store = glo_pfx_import(&blob, L"", 0);
    free(raw);
    if (!store) return NULL;

    PCCERT_CONTEXT cert = glo_cert_enum(store, NULL);
    if (!cert) {
        if (glo_cert_close_store) glo_cert_close_store(store, 0);
        return NULL;
    }

    GloWinTlsCtx *c = (GloWinTlsCtx *)calloc(1, sizeof(GloWinTlsCtx));
    if (!c) {
        if (glo_cert_free_ctx) glo_cert_free_ctx(cert);
        if (glo_cert_close_store) glo_cert_close_store(store, 0);
        return NULL;
    }
    c->is_server = 1;
    c->store = store;
    c->cert = cert;

    SCHANNEL_CRED sc;
    memset(&sc, 0, sizeof(sc));
    sc.dwVersion = SCHANNEL_CRED_VERSION;
    sc.cCreds = 1;
    sc.paCred = &c->cert;
    sc.dwFlags = SCH_USE_STRONG_CRYPTO;

    TimeStamp ts;
    SECURITY_STATUS ss = glo_sspi->AcquireCredentialsHandleA(
        NULL,
        (SEC_CHAR *)UNISP_NAME_A,
        SECPKG_CRED_INBOUND,
        NULL,
        &sc,
        NULL,
        NULL,
        &c->cred,
        &ts
    );
    if (ss != SEC_E_OK) {
        if (glo_cert_free_ctx) glo_cert_free_ctx(c->cert);
        if (glo_cert_close_store) glo_cert_close_store(c->store, 0);
        free(c);
        return NULL;
    }
    c->has_cred = 1;
    return (void *)c;
}

void glo_abi_tls_ctx_free(void *ctx) {
    GloWinTlsCtx *c = (GloWinTlsCtx *)ctx;
    if (!c) return;
    if (c->has_cred && glo_sspi) glo_sspi->FreeCredentialsHandle(&c->cred);
    if (c->cert && glo_cert_free_ctx) glo_cert_free_ctx(c->cert);
    if (c->store && glo_cert_close_store) glo_cert_close_store(c->store, 0);
    free(c);
}

static void glo_win_build_alpn_ext(uint8_t out[22]) {
    /* ProtocolListsSize = 18 (4 + 2 + 12) */
    uint32_t total = 18;
    uint32_t ext_type = 2; /* SecApplicationProtocolNegotiationExt_ALPN */
    uint16_t list_len = 12;
    static const uint8_t protos[12] = { 2, 'h', '2', 8, 'h', 't', 't', 'p', '/', '1', '.', '1' };
    memcpy(out, &total, 4);
    memcpy(out + 4, &ext_type, 4);
    memcpy(out + 8, &list_len, 2);
    memcpy(out + 10, protos, 12);
}

void *glo_abi_tls_connect_fd(void *ctx, int32_t fd, const char *host, int32_t verify_host) {
    GloWinTlsCtx *c = (GloWinTlsCtx *)ctx;
    if (!c || !glo_sspi || fd < 0) return NULL;
    SOCKET s = (SOCKET)(intptr_t)fd;
    GloWinTlsStream *st = (GloWinTlsStream *)calloc(1, sizeof(GloWinTlsStream));
    if (!st) { closesocket(s); return NULL; }
    st->sock = s;
    st->cred = c->cred;
    st->is_server = 0;

    DWORD flags = ISC_REQ_SEQUENCE_DETECT | ISC_REQ_REPLAY_DETECT | ISC_REQ_CONFIDENTIALITY |
                  ISC_REQ_ALLOCATE_MEMORY | ISC_REQ_STREAM;
    if (!verify_host || !c->verify_peer) {
        flags |= ISC_REQ_MANUAL_CRED_VALIDATION;
    }

    uint8_t alpn_buf[22];
    glo_win_build_alpn_ext(alpn_buf);
    SecBuffer in_init_buf;
    in_init_buf.BufferType = SECBUFFER_APPLICATION_PROTOCOLS;
    in_init_buf.cbBuffer = (unsigned long)sizeof(alpn_buf);
    in_init_buf.pvBuffer = alpn_buf;
    SecBufferDesc in_init_desc = { SECBUFFER_VERSION, 1, &in_init_buf };

    SecBuffer out_buf = { 0, SECBUFFER_TOKEN, NULL };
    SecBufferDesc out_desc = { SECBUFFER_VERSION, 1, &out_buf };
    DWORD out_flags = 0;
    TimeStamp ts;

    SECURITY_STATUS ss = glo_sspi->InitializeSecurityContextA(
        &st->cred,
        NULL,
        (SEC_CHAR *)(host ? host : ""),
        flags,
        0,
        0,
        &in_init_desc,
        0,
        &st->ctxt,
        &out_desc,
        &out_flags,
        &ts
    );
    if (ss != SEC_I_CONTINUE_NEEDED && ss != SEC_E_OK) {
        if (out_buf.pvBuffer) glo_sspi->FreeContextBuffer(out_buf.pvBuffer);
        closesocket(s);
        free(st);
        return NULL;
    }
    st->has_ctxt = 1;
    if (out_buf.cbBuffer > 0 && out_buf.pvBuffer) {
        int sr = glo_win_send_all(s, (const uint8_t *)out_buf.pvBuffer, out_buf.cbBuffer);
        glo_sspi->FreeContextBuffer(out_buf.pvBuffer);
        if (sr < 0) goto fail;
    }

    while (ss == SEC_I_CONTINUE_NEEDED || ss == SEC_E_INCOMPLETE_MESSAGE || ss == SEC_I_INCOMPLETE_CREDENTIALS) {
        if (st->enc_len == 0 || ss == SEC_E_INCOMPLETE_MESSAGE) {
            if (!glo_win_buf_grow(&st->enc_buf, &st->enc_cap, st->enc_len + 16384)) goto fail;
            int k = recv(s, (char *)(st->enc_buf + st->enc_len), (int)(st->enc_cap - st->enc_len), 0);
            if (k <= 0) goto fail;
            st->enc_len += (size_t)k;
        }
        SecBuffer in_bufs[2];
        in_bufs[0].pvBuffer = st->enc_buf;
        in_bufs[0].cbBuffer = (unsigned long)st->enc_len;
        in_bufs[0].BufferType = SECBUFFER_TOKEN;
        in_bufs[1].pvBuffer = NULL;
        in_bufs[1].cbBuffer = 0;
        in_bufs[1].BufferType = SECBUFFER_EMPTY;
        SecBufferDesc in_desc = { SECBUFFER_VERSION, 2, in_bufs };

        out_buf.pvBuffer = NULL;
        out_buf.cbBuffer = 0;
        out_buf.BufferType = SECBUFFER_TOKEN;
        out_desc.cBuffers = 1;
        out_desc.pBuffers = &out_buf;

        ss = glo_sspi->InitializeSecurityContextA(
            &st->cred,
            &st->ctxt,
            (SEC_CHAR *)(host ? host : ""),
            flags,
            0,
            0,
            &in_desc,
            0,
            NULL,
            &out_desc,
            &out_flags,
            &ts
        );
        if (ss == SEC_E_OK || ss == SEC_I_CONTINUE_NEEDED || ss == SEC_I_INCOMPLETE_CREDENTIALS) {
            if (out_buf.cbBuffer > 0 && out_buf.pvBuffer) {
                int sr = glo_win_send_all(s, (const uint8_t *)out_buf.pvBuffer, out_buf.cbBuffer);
                glo_sspi->FreeContextBuffer(out_buf.pvBuffer);
                if (sr < 0) goto fail;
            }
            if (in_bufs[1].BufferType == SECBUFFER_EXTRA && in_bufs[1].cbBuffer > 0) {
                size_t extra = (size_t)in_bufs[1].cbBuffer;
                memmove(st->enc_buf, st->enc_buf + (st->enc_len - extra), extra);
                st->enc_len = extra;
            } else {
                st->enc_len = 0;
            }
        } else if (ss == SEC_E_INCOMPLETE_MESSAGE) {
            if (out_buf.pvBuffer) glo_sspi->FreeContextBuffer(out_buf.pvBuffer);
            continue;
        } else {
            if (out_buf.pvBuffer) glo_sspi->FreeContextBuffer(out_buf.pvBuffer);
            goto fail;
        }
    }

    if (ss != SEC_E_OK) goto fail;
    if (glo_sspi->QueryContextAttributesA(&st->ctxt, SECPKG_ATTR_STREAM_SIZES, &st->sizes) != SEC_E_OK) goto fail;
    glo_win_query_alpn(st);
    return (void *)st;

fail:
    if (st->has_ctxt) glo_sspi->DeleteSecurityContext(&st->ctxt);
    closesocket(s);
    free(st->enc_buf);
    free(st->dec_buf);
    free(st);
    return NULL;
}

void *glo_abi_tls_accept_fd(void *ctx, int32_t fd) {
    GloWinTlsCtx *c = (GloWinTlsCtx *)ctx;
    if (!c || !glo_sspi || fd < 0) return NULL;
    SOCKET s = (SOCKET)(intptr_t)fd;
    GloWinTlsStream *st = (GloWinTlsStream *)calloc(1, sizeof(GloWinTlsStream));
    if (!st) { closesocket(s); return NULL; }
    st->sock = s;
    st->cred = c->cred;
    st->is_server = 1;

    DWORD flags = ASC_REQ_SEQUENCE_DETECT | ASC_REQ_REPLAY_DETECT | ASC_REQ_CONFIDENTIALITY |
                  ASC_REQ_ALLOCATE_MEMORY | ASC_REQ_STREAM;
    SECURITY_STATUS ss = SEC_I_CONTINUE_NEEDED;
    int first = 1;

    while (ss == SEC_I_CONTINUE_NEEDED || ss == SEC_E_INCOMPLETE_MESSAGE) {
        if (st->enc_len == 0 || ss == SEC_E_INCOMPLETE_MESSAGE) {
            if (!glo_win_buf_grow(&st->enc_buf, &st->enc_cap, st->enc_len + 16384)) goto fail;
            int k = recv(s, (char *)(st->enc_buf + st->enc_len), (int)(st->enc_cap - st->enc_len), 0);
            if (k <= 0) goto fail;
            st->enc_len += (size_t)k;
        }
        SecBuffer in_bufs[2];
        in_bufs[0].pvBuffer = st->enc_buf;
        in_bufs[0].cbBuffer = (unsigned long)st->enc_len;
        in_bufs[0].BufferType = SECBUFFER_TOKEN;
        in_bufs[1].pvBuffer = NULL;
        in_bufs[1].cbBuffer = 0;
        in_bufs[1].BufferType = SECBUFFER_EMPTY;
        SecBufferDesc in_desc = { SECBUFFER_VERSION, 2, in_bufs };

        SecBuffer out_buf = { 0, SECBUFFER_TOKEN, NULL };
        SecBufferDesc out_desc = { SECBUFFER_VERSION, 1, &out_buf };
        DWORD out_flags = 0;
        TimeStamp ts;

        ss = glo_sspi->AcceptSecurityContext(
            &st->cred,
            first ? NULL : &st->ctxt,
            &in_desc,
            flags,
            0,
            &st->ctxt,
            &out_desc,
            &out_flags,
            &ts
        );
        if (first && (ss == SEC_E_OK || ss == SEC_I_CONTINUE_NEEDED)) {
            st->has_ctxt = 1;
            first = 0;
        }
        if (ss == SEC_E_OK || ss == SEC_I_CONTINUE_NEEDED) {
            if (out_buf.cbBuffer > 0 && out_buf.pvBuffer) {
                int sr = glo_win_send_all(s, (const uint8_t *)out_buf.pvBuffer, out_buf.cbBuffer);
                glo_sspi->FreeContextBuffer(out_buf.pvBuffer);
                if (sr < 0) goto fail;
            }
            if (in_bufs[1].BufferType == SECBUFFER_EXTRA && in_bufs[1].cbBuffer > 0) {
                size_t extra = (size_t)in_bufs[1].cbBuffer;
                memmove(st->enc_buf, st->enc_buf + (st->enc_len - extra), extra);
                st->enc_len = extra;
            } else {
                st->enc_len = 0;
            }
        } else if (ss == SEC_E_INCOMPLETE_MESSAGE) {
            if (out_buf.pvBuffer) glo_sspi->FreeContextBuffer(out_buf.pvBuffer);
            continue;
        } else {
            if (out_buf.pvBuffer) glo_sspi->FreeContextBuffer(out_buf.pvBuffer);
            goto fail;
        }
    }

    if (ss != SEC_E_OK) goto fail;
    if (glo_sspi->QueryContextAttributesA(&st->ctxt, SECPKG_ATTR_STREAM_SIZES, &st->sizes) != SEC_E_OK) goto fail;
    glo_win_query_alpn(st);
    return (void *)st;

fail:
    if (st->has_ctxt) glo_sspi->DeleteSecurityContext(&st->ctxt);
    closesocket(s);
    free(st->enc_buf);
    free(st->dec_buf);
    free(st);
    return NULL;
}

int32_t glo_abi_tls_alpn(void *stream, char *out_buf, size_t out_cap) {
    GloWinTlsStream *st = (GloWinTlsStream *)stream;
    if (!st || !out_buf || out_cap == 0) return 0;
    size_t n = st->alpn_len;
    if (n >= out_cap) n = out_cap - 1;
    if (n > 0) memcpy(out_buf, st->alpn, n);
    out_buf[n] = '\0';
    return (int32_t)n;
}

int32_t glo_abi_tls_read(void *stream, uint8_t *buf, size_t max_bytes) {
    GloWinTlsStream *st = (GloWinTlsStream *)stream;
    if (!st || !buf || max_bytes == 0) return -1;

    while (st->dec_off == st->dec_len) {
        st->dec_off = 0;
        st->dec_len = 0;

        if (st->enc_len == 0) {
            if (!glo_win_buf_grow(&st->enc_buf, &st->enc_cap, 16384)) return -1;
            int k = recv(st->sock, (char *)st->enc_buf, (int)st->enc_cap, 0);
            if (k == 0) return 0;
            if (k < 0) return -1;
            st->enc_len = (size_t)k;
        }

        SecBuffer bufs[4];
        memset(bufs, 0, sizeof(bufs));
        bufs[0].pvBuffer = st->enc_buf;
        bufs[0].cbBuffer = (unsigned long)st->enc_len;
        bufs[0].BufferType = SECBUFFER_DATA;
        bufs[1].BufferType = SECBUFFER_EMPTY;
        bufs[2].BufferType = SECBUFFER_EMPTY;
        bufs[3].BufferType = SECBUFFER_EMPTY;
        SecBufferDesc desc = { SECBUFFER_VERSION, 4, bufs };

        SECURITY_STATUS ss = glo_sspi->DecryptMessage(&st->ctxt, &desc, 0, NULL);
        if (ss == SEC_E_INCOMPLETE_MESSAGE) {
            if (!glo_win_buf_grow(&st->enc_buf, &st->enc_cap, st->enc_len + 16384)) return -1;
            int k = recv(st->sock, (char *)(st->enc_buf + st->enc_len), (int)(st->enc_cap - st->enc_len), 0);
            if (k <= 0) return (k == 0) ? 0 : -1;
            st->enc_len += (size_t)k;
            continue;
        }
        if (ss == SEC_I_CONTEXT_EXPIRED) {
            return 0;
        }
        if (ss != SEC_E_OK && ss != SEC_I_RENEGOTIATE) {
            return -1;
        }

        SecBuffer *data_b = NULL;
        SecBuffer *extra_b = NULL;
        for (int i = 0; i < 4; i++) {
            if (bufs[i].BufferType == SECBUFFER_DATA && !data_b) data_b = &bufs[i];
            if (bufs[i].BufferType == SECBUFFER_EXTRA && !extra_b) extra_b = &bufs[i];
        }
        if (data_b && data_b->cbBuffer > 0) {
            if (!glo_win_buf_grow(&st->dec_buf, &st->dec_cap, data_b->cbBuffer)) return -1;
            memcpy(st->dec_buf, data_b->pvBuffer, data_b->cbBuffer);
            st->dec_len = (size_t)data_b->cbBuffer;
            st->dec_off = 0;
        }
        if (extra_b && extra_b->cbBuffer > 0) {
            memmove(st->enc_buf, extra_b->pvBuffer, extra_b->cbBuffer);
            st->enc_len = (size_t)extra_b->cbBuffer;
        } else {
            st->enc_len = 0;
        }
    }

    size_t avail = st->dec_len - st->dec_off;
    size_t take = (avail < max_bytes) ? avail : max_bytes;
    memcpy(buf, st->dec_buf + st->dec_off, take);
    st->dec_off += take;
    return (int32_t)take;
}

int32_t glo_abi_tls_write(void *stream, const uint8_t *buf, size_t len) {
    GloWinTlsStream *st = (GloWinTlsStream *)stream;
    if (!st || !buf) return -1;
    if (len == 0) return 0;

    size_t max_msg = st->sizes.cbMaximumMessage ? (size_t)st->sizes.cbMaximumMessage : 16384;
    size_t take = (len < max_msg) ? len : max_msg;
    size_t total = (size_t)st->sizes.cbHeader + take + (size_t)st->sizes.cbTrailer;
    uint8_t *pkt = (uint8_t *)malloc(total);
    if (!pkt) return -1;

    memcpy(pkt + st->sizes.cbHeader, buf, take);
    SecBuffer bufs[4];
    memset(bufs, 0, sizeof(bufs));
    bufs[0].pvBuffer = pkt;
    bufs[0].cbBuffer = st->sizes.cbHeader;
    bufs[0].BufferType = SECBUFFER_STREAM_HEADER;
    bufs[1].pvBuffer = pkt + st->sizes.cbHeader;
    bufs[1].cbBuffer = (unsigned long)take;
    bufs[1].BufferType = SECBUFFER_DATA;
    bufs[2].pvBuffer = pkt + st->sizes.cbHeader + take;
    bufs[2].cbBuffer = st->sizes.cbTrailer;
    bufs[2].BufferType = SECBUFFER_STREAM_TRAILER;
    bufs[3].BufferType = SECBUFFER_EMPTY;
    SecBufferDesc desc = { SECBUFFER_VERSION, 4, bufs };

    SECURITY_STATUS ss = glo_sspi->EncryptMessage(&st->ctxt, 0, &desc, 0);
    if (ss != SEC_E_OK) {
        free(pkt);
        return -1;
    }
    size_t wire_len = (size_t)bufs[0].cbBuffer + (size_t)bufs[1].cbBuffer + (size_t)bufs[2].cbBuffer;
    int sr = glo_win_send_all(st->sock, pkt, wire_len);
    free(pkt);
    return (sr < 0) ? -1 : (int32_t)take;
}

void glo_abi_tls_close(void *stream) {
    GloWinTlsStream *st = (GloWinTlsStream *)stream;
    if (!st) return;
    if (st->has_ctxt && glo_sspi) {
        DWORD shutdown_tok = SCHANNEL_SHUTDOWN;
        SecBuffer sb = { sizeof(shutdown_tok), SECBUFFER_TOKEN, &shutdown_tok };
        SecBufferDesc sbd = { SECBUFFER_VERSION, 1, &sb };
        (void)glo_sspi->ApplyControlToken(&st->ctxt, &sbd);
        glo_sspi->DeleteSecurityContext(&st->ctxt);
    }
    if (st->sock != INVALID_SOCKET) closesocket(st->sock);
    free(st->enc_buf);
    free(st->dec_buf);
    free(st);
}

#else

/* POSIX (Linux / macOS): dynamically load system OpenSSL via `dlopen`. */

typedef struct {
    void *lib;
    void *(*TLS_client_method)(void);
    void *(*TLS_server_method)(void);
    void *(*SSL_CTX_new)(void *);
    void (*SSL_CTX_free)(void *);
    int (*SSL_CTX_set_default_verify_paths)(void *);
    void (*SSL_CTX_set_verify)(void *, int, void *);
    int (*SSL_CTX_set_alpn_protos)(void *, const uint8_t *, unsigned int);
    void (*SSL_CTX_set_alpn_select_cb)(void *, void *, void *);
    int (*SSL_CTX_use_certificate_file)(void *, const char *, int);
    int (*SSL_CTX_use_PrivateKey_file)(void *, const char *, int);
    void *(*SSL_new)(void *);
    void (*SSL_free)(void *);
    int (*SSL_set_fd)(void *, int);
    long (*SSL_ctrl)(void *, int, long, void *);
    int (*SSL_set1_host)(void *, const char *);
    int (*SSL_connect)(void *);
    int (*SSL_accept)(void *);
    int (*SSL_read)(void *, void *, int);
    int (*SSL_write)(void *, const void *, int);
    int (*SSL_shutdown)(void *);
    void (*SSL_get0_alpn_selected)(void *, const uint8_t **, unsigned int *);
} GloOpenSslApi;

static pthread_once_t glo_ossl_once = PTHREAD_ONCE_INIT;
static GloOpenSslApi glo_ossl;
static int glo_ossl_ok = 0;

static void glo_ossl_init(void) {
    memset(&glo_ossl, 0, sizeof(glo_ossl));
    static const char *const NAMES[] = {
#if defined(__APPLE__)
        "libssl.3.dylib", "libssl.1.1.dylib", "libssl.dylib",
#else
        "libssl.so.3", "libssl.so.1.1", "libssl.so",
#endif
        NULL
    };
    void *h = NULL;
    for (int i = 0; NAMES[i] != NULL; i++) {
        h = dlopen(NAMES[i], RTLD_NOW | RTLD_LOCAL);
        if (h) break;
    }
    if (!h) return;
    glo_ossl.lib = h;
    *(void **)(&glo_ossl.TLS_client_method) = dlsym(h, "TLS_client_method");
    *(void **)(&glo_ossl.TLS_server_method) = dlsym(h, "TLS_server_method");
    *(void **)(&glo_ossl.SSL_CTX_new) = dlsym(h, "SSL_CTX_new");
    *(void **)(&glo_ossl.SSL_CTX_free) = dlsym(h, "SSL_CTX_free");
    *(void **)(&glo_ossl.SSL_CTX_set_default_verify_paths) = dlsym(h, "SSL_CTX_set_default_verify_paths");
    *(void **)(&glo_ossl.SSL_CTX_set_verify) = dlsym(h, "SSL_CTX_set_verify");
    *(void **)(&glo_ossl.SSL_CTX_set_alpn_protos) = dlsym(h, "SSL_CTX_set_alpn_protos");
    *(void **)(&glo_ossl.SSL_CTX_set_alpn_select_cb) = dlsym(h, "SSL_CTX_set_alpn_select_cb");
    *(void **)(&glo_ossl.SSL_CTX_use_certificate_file) = dlsym(h, "SSL_CTX_use_certificate_file");
    *(void **)(&glo_ossl.SSL_CTX_use_PrivateKey_file) = dlsym(h, "SSL_CTX_use_PrivateKey_file");
    *(void **)(&glo_ossl.SSL_new) = dlsym(h, "SSL_new");
    *(void **)(&glo_ossl.SSL_free) = dlsym(h, "SSL_free");
    *(void **)(&glo_ossl.SSL_set_fd) = dlsym(h, "SSL_set_fd");
    *(void **)(&glo_ossl.SSL_ctrl) = dlsym(h, "SSL_ctrl");
    *(void **)(&glo_ossl.SSL_set1_host) = dlsym(h, "SSL_set1_host");
    *(void **)(&glo_ossl.SSL_connect) = dlsym(h, "SSL_connect");
    *(void **)(&glo_ossl.SSL_accept) = dlsym(h, "SSL_accept");
    *(void **)(&glo_ossl.SSL_read) = dlsym(h, "SSL_read");
    *(void **)(&glo_ossl.SSL_write) = dlsym(h, "SSL_write");
    *(void **)(&glo_ossl.SSL_shutdown) = dlsym(h, "SSL_shutdown");
    *(void **)(&glo_ossl.SSL_get0_alpn_selected) = dlsym(h, "SSL_get0_alpn_selected");
    if (glo_ossl.TLS_client_method && glo_ossl.SSL_CTX_new && glo_ossl.SSL_new &&
        glo_ossl.SSL_connect && glo_ossl.SSL_accept && glo_ossl.SSL_read && glo_ossl.SSL_write) {
        glo_ossl_ok = 1;
    }
}

static int glo_ossl_ensure(void) {
    (void)pthread_once(&glo_ossl_once, glo_ossl_init);
    return glo_ossl_ok ? 0 : -1;
}

typedef struct {
    void *ssl;
    int32_t fd;
} GloPosixTlsStream;

void *glo_abi_tls_client_ctx(int32_t verify_peer) {
    if (glo_ossl_ensure() < 0) return NULL;
    void *ctx = glo_ossl.SSL_CTX_new(glo_ossl.TLS_client_method());
    if (!ctx) return NULL;
    if (glo_ossl.SSL_CTX_set_default_verify_paths) (void)glo_ossl.SSL_CTX_set_default_verify_paths(ctx);
    if (glo_ossl.SSL_CTX_set_verify) glo_ossl.SSL_CTX_set_verify(ctx, verify_peer ? 1 : 0, NULL);
    static const uint8_t ALPN[12] = { 2, 'h', '2', 8, 'h', 't', 't', 'p', '/', '1', '.', '1' };
    if (glo_ossl.SSL_CTX_set_alpn_protos) (void)glo_ossl.SSL_CTX_set_alpn_protos(ctx, ALPN, 12);
    return ctx;
}

void *glo_abi_tls_server_ctx(const char *cert_pem_path, const char *key_pem_path) {
    if (glo_ossl_ensure() < 0 || !cert_pem_path || !key_pem_path) return NULL;
    void *ctx = glo_ossl.SSL_CTX_new(glo_ossl.TLS_server_method());
    if (!ctx) return NULL;
    if (glo_ossl.SSL_CTX_use_certificate_file(ctx, cert_pem_path, 1) != 1 ||
        glo_ossl.SSL_CTX_use_PrivateKey_file(ctx, key_pem_path, 1) != 1) {
        glo_ossl.SSL_CTX_free(ctx);
        return NULL;
    }
    if (glo_ossl.SSL_CTX_set_alpn_select_cb) {
        glo_ossl.SSL_CTX_set_alpn_select_cb(ctx, glo_abi_alpn_select_h2_ptr(), NULL);
    }
    return ctx;
}

void glo_abi_tls_ctx_free(void *ctx) {
    if (ctx && glo_ossl_ok && glo_ossl.SSL_CTX_free) glo_ossl.SSL_CTX_free(ctx);
}

void *glo_abi_tls_connect_fd(void *ctx, int32_t fd, const char *host, int32_t verify_host) {
    if (!ctx || !glo_ossl_ok || fd < 0) return NULL;
    void *ssl = glo_ossl.SSL_new(ctx);
    if (!ssl) { close(fd); return NULL; }
    (void)glo_ossl.SSL_set_fd(ssl, fd);
    if (host && host[0] != '\0') {
        if (glo_ossl.SSL_ctrl) (void)glo_ossl.SSL_ctrl(ssl, 55, 0, (void *)host); /* SNI */
        if (verify_host && glo_ossl.SSL_set1_host) (void)glo_ossl.SSL_set1_host(ssl, host);
    }
    if (glo_ossl.SSL_connect(ssl) != 1) {
        glo_ossl.SSL_free(ssl);
        close(fd);
        return NULL;
    }
    GloPosixTlsStream *st = (GloPosixTlsStream *)malloc(sizeof(GloPosixTlsStream));
    if (!st) { glo_ossl.SSL_free(ssl); close(fd); return NULL; }
    st->ssl = ssl;
    st->fd = fd;
    return (void *)st;
}

void *glo_abi_tls_accept_fd(void *ctx, int32_t fd) {
    if (!ctx || !glo_ossl_ok || fd < 0) return NULL;
    void *ssl = glo_ossl.SSL_new(ctx);
    if (!ssl) { close(fd); return NULL; }
    (void)glo_ossl.SSL_set_fd(ssl, fd);
    if (glo_ossl.SSL_accept(ssl) != 1) {
        glo_ossl.SSL_free(ssl);
        close(fd);
        return NULL;
    }
    GloPosixTlsStream *st = (GloPosixTlsStream *)malloc(sizeof(GloPosixTlsStream));
    if (!st) { glo_ossl.SSL_free(ssl); close(fd); return NULL; }
    st->ssl = ssl;
    st->fd = fd;
    return (void *)st;
}

int32_t glo_abi_tls_alpn(void *stream, char *out_buf, size_t out_cap) {
    GloPosixTlsStream *st = (GloPosixTlsStream *)stream;
    if (!st || !out_buf || out_cap == 0 || !glo_ossl.SSL_get0_alpn_selected) return 0;
    const uint8_t *p = NULL;
    unsigned int n = 0;
    glo_ossl.SSL_get0_alpn_selected(st->ssl, &p, &n);
    if (!p || n == 0) { out_buf[0] = '\0'; return 0; }
    size_t take = (n >= out_cap) ? (out_cap - 1) : (size_t)n;
    memcpy(out_buf, p, take);
    out_buf[take] = '\0';
    return (int32_t)take;
}

int32_t glo_abi_tls_read(void *stream, uint8_t *buf, size_t max_bytes) {
    GloPosixTlsStream *st = (GloPosixTlsStream *)stream;
    if (!st || !buf || max_bytes == 0) return -1;
    int cap = (max_bytes > 65536) ? 65536 : (int)max_bytes;
    int n = glo_ossl.SSL_read(st->ssl, buf, cap);
    if (n > 0) return (int32_t)n;
    if (n == 0) return 0;
    return -1;
}

int32_t glo_abi_tls_write(void *stream, const uint8_t *buf, size_t len) {
    GloPosixTlsStream *st = (GloPosixTlsStream *)stream;
    if (!st || !buf) return -1;
    if (len == 0) return 0;
    int chunk = (len > 65536) ? 65536 : (int)len;
    int n = glo_ossl.SSL_write(st->ssl, buf, chunk);
    return (n > 0) ? (int32_t)n : -1;
}

void glo_abi_tls_close(void *stream) {
    GloPosixTlsStream *st = (GloPosixTlsStream *)stream;
    if (!st) return;
    if (st->ssl) {
        if (glo_ossl.SSL_shutdown) (void)glo_ossl.SSL_shutdown(st->ssl);
        glo_ossl.SSL_free(st->ssl);
    }
    if (st->fd >= 0) close(st->fd);
    free(st);
}

#endif

/* ============================================================================
 * Lazy-loaded CUDA driver memory shims (`std::gpu_hostcall` & `std::gpu_alloc`).
 *
 * Avoids hard link-time `-lcuda` dependencies so CPU-backed `HostcallServer`,
 * `GpuArena`, and `GpuSlab` binaries compile and run cleanly on machines
 * without an NVIDIA driver installed, while transparently forwarding to the
 * real CUDA driver when `libcuda.so.1` / `nvcuda.dll` is present at runtime.
 * ============================================================================ */

typedef int32_t (*GloCuMemHostAllocFn)(void **, size_t, uint32_t);
typedef int32_t (*GloCuMemFreeHostFn)(void *);
typedef int32_t (*GloCuMemHostGetDevicePtrFn)(uint64_t *, void *, uint32_t);
typedef int32_t (*GloCuMemAllocFn)(uint64_t *, size_t);
typedef int32_t (*GloCuMemFreeFn)(uint64_t);
typedef int32_t (*GloCuMemsetD32Fn)(uint64_t, uint32_t, size_t);
typedef int32_t (*GloCuMemcpyDtoHFn)(void *, uint64_t, size_t);

typedef struct {
    GloCuMemHostAllocFn mem_host_alloc;
    GloCuMemFreeHostFn mem_free_host;
    GloCuMemHostGetDevicePtrFn mem_host_get_device_ptr;
    GloCuMemAllocFn mem_alloc;
    GloCuMemFreeFn mem_free;
    GloCuMemsetD32Fn memset_d32;
    GloCuMemcpyDtoHFn memcpy_dtoh;
} GloCudaHostApi;

static GloCudaHostApi glo_cuda_host;
static int glo_cuda_host_ok = 0;

#if defined(_WIN32)
static INIT_ONCE glo_cuda_host_once = INIT_ONCE_STATIC_INIT;

static BOOL CALLBACK glo_cuda_host_init_cb(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    (void)once; (void)param; (void)ctx;
    HMODULE mod = LoadLibraryA("nvcuda.dll");
    if (!mod) return TRUE;
    glo_cuda_host.mem_host_alloc = (GloCuMemHostAllocFn)(void *)GetProcAddress(mod, "cuMemHostAlloc");
    glo_cuda_host.mem_free_host = (GloCuMemFreeHostFn)(void *)GetProcAddress(mod, "cuMemFreeHost");
    glo_cuda_host.mem_host_get_device_ptr = (GloCuMemHostGetDevicePtrFn)(void *)GetProcAddress(mod, "cuMemHostGetDevicePointer_v2");
    glo_cuda_host.mem_alloc = (GloCuMemAllocFn)(void *)GetProcAddress(mod, "cuMemAlloc_v2");
    glo_cuda_host.mem_free = (GloCuMemFreeFn)(void *)GetProcAddress(mod, "cuMemFree_v2");
    glo_cuda_host.memset_d32 = (GloCuMemsetD32Fn)(void *)GetProcAddress(mod, "cuMemsetD32_v2");
    glo_cuda_host.memcpy_dtoh = (GloCuMemcpyDtoHFn)(void *)GetProcAddress(mod, "cuMemcpyDtoH_v2");
    if (glo_cuda_host.mem_host_alloc && glo_cuda_host.mem_free_host && glo_cuda_host.mem_host_get_device_ptr
        && glo_cuda_host.mem_alloc && glo_cuda_host.mem_free && glo_cuda_host.memset_d32 && glo_cuda_host.memcpy_dtoh) {
        glo_cuda_host_ok = 1;
    }
    return TRUE;
}

static int glo_cuda_host_ensure(void) {
    InitOnceExecuteOnce(&glo_cuda_host_once, glo_cuda_host_init_cb, NULL, NULL);
    return glo_cuda_host_ok;
}
#else
static pthread_once_t glo_cuda_host_once = PTHREAD_ONCE_INIT;

static void glo_cuda_host_init(void) {
    static const char *const NAMES[] = {
        "libcuda.so.1", "libcuda.so", NULL
    };
    void *h = NULL;
    for (int i = 0; NAMES[i] && !h; i++) {
        h = dlopen(NAMES[i], RTLD_LAZY | RTLD_LOCAL);
    }
    if (!h) return;
    glo_cuda_host.mem_host_alloc = (GloCuMemHostAllocFn)dlsym(h, "cuMemHostAlloc");
    glo_cuda_host.mem_free_host = (GloCuMemFreeHostFn)dlsym(h, "cuMemFreeHost");
    glo_cuda_host.mem_host_get_device_ptr = (GloCuMemHostGetDevicePtrFn)dlsym(h, "cuMemHostGetDevicePointer_v2");
    glo_cuda_host.mem_alloc = (GloCuMemAllocFn)dlsym(h, "cuMemAlloc_v2");
    glo_cuda_host.mem_free = (GloCuMemFreeFn)dlsym(h, "cuMemFree_v2");
    glo_cuda_host.memset_d32 = (GloCuMemsetD32Fn)dlsym(h, "cuMemsetD32_v2");
    glo_cuda_host.memcpy_dtoh = (GloCuMemcpyDtoHFn)dlsym(h, "cuMemcpyDtoH_v2");
    if (glo_cuda_host.mem_host_alloc && glo_cuda_host.mem_free_host && glo_cuda_host.mem_host_get_device_ptr
        && glo_cuda_host.mem_alloc && glo_cuda_host.mem_free && glo_cuda_host.memset_d32 && glo_cuda_host.memcpy_dtoh) {
        glo_cuda_host_ok = 1;
    }
}

static int glo_cuda_host_ensure(void) {
    pthread_once(&glo_cuda_host_once, glo_cuda_host_init);
    return glo_cuda_host_ok;
}
#endif

int32_t glo_abi_cu_mem_host_alloc(void **pp, size_t bytesize, uint32_t flags) {
    if (!glo_cuda_host_ensure()) return 100; /* CUDA_ERROR_NO_DEVICE */
    return glo_cuda_host.mem_host_alloc(pp, bytesize, flags);
}

int32_t glo_abi_cu_mem_free_host(void *p) {
    if (!glo_cuda_host_ensure()) return 100; /* CUDA_ERROR_NO_DEVICE */
    return glo_cuda_host.mem_free_host(p);
}

int32_t glo_abi_cu_mem_host_get_device_ptr(uint64_t *pdptr, void *p, uint32_t flags) {
    if (!glo_cuda_host_ensure()) return 100; /* CUDA_ERROR_NO_DEVICE */
    return glo_cuda_host.mem_host_get_device_ptr(pdptr, p, flags);
}

int32_t glo_abi_cu_mem_alloc(uint64_t *dptr, size_t bytesize) {
    if (!glo_cuda_host_ensure()) return 100; /* CUDA_ERROR_NO_DEVICE */
    return glo_cuda_host.mem_alloc(dptr, bytesize);
}

int32_t glo_abi_cu_mem_free(uint64_t dptr) {
    if (!glo_cuda_host_ensure()) return 100; /* CUDA_ERROR_NO_DEVICE */
    return glo_cuda_host.mem_free(dptr);
}

int32_t glo_abi_cu_memset_d32(uint64_t dst, uint32_t ui, size_t n) {
    if (!glo_cuda_host_ensure()) return 100; /* CUDA_ERROR_NO_DEVICE */
    return glo_cuda_host.memset_d32(dst, ui, n);
}

int32_t glo_abi_cu_memcpy_dtoh(void *dst, uint64_t src, size_t bytesize) {
    if (!glo_cuda_host_ensure()) return 100; /* CUDA_ERROR_NO_DEVICE */
    return glo_cuda_host.memcpy_dtoh(dst, src, bytesize);
}
