/*
 * Glorious Zero-Overhead Live Binary Hotpatching Engine & Side-Table Runtime
 * (`runtime/hotpatch.c`).
 *
 * Self-contained C11 implementation:
 *   1. Thread-safe side-table extension storage (`__glo_ext_get`/`__glo_ext_set`)
 *      keyed by live object memory address (zero-move struct field addition).
 *   2. ELF64 reader for `.note.glorious.meta`, `.symtab`, `.dynsym`, and `PT_TLS`.
 *   3. Multi-thread-safe Linux `ptrace` + `process_vm_writev` live injector:
 *      - Freezes all threads in `/proc/<pid>/task/`
 *      - Safe-point RIP check + single-step past patched 5-byte prologues
 *      - Near-`.text` `mmap` injection (5-byte `E9 rel32` atomic jump, with
 *        automatic 14-byte `FF 25 00 00 00 00 <addr64>` trampoline fallback)
 *      - Full ELF64 `.o` relocator (`PC32`, `PLT32`, `64`, `GOTTPOFF`) with
 *        automatic 14-byte call veneers for distant shared-library targets
 *      - Transparent on-demand side-table injection for normal binaries built
 *        WITHOUT `--hot` and without linking `hotpatch.c`
 *      - Multi-level live rollback (`glo_hp_rollback`)
 */

#define _GNU_SOURCE
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
#include <dirent.h>
#include <signal.h>
#include <elf.h>
#include <pthread.h>
#include <sys/stat.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <sys/ptrace.h>
#include <sys/user.h>
#include <sys/uio.h>
#include <sys/prctl.h>
#include <sys/syscall.h>

#ifndef PR_SET_PTRACER
#define PR_SET_PTRACER 0x59616d61
#endif
#ifndef PR_SET_PTRACER_ANY
#define PR_SET_PTRACER_ANY ((unsigned long)-1)
#endif
#ifndef R_X86_64_GOTPCREL
#define R_X86_64_GOTPCREL 9
#endif
#ifndef R_X86_64_32
#define R_X86_64_32 10
#endif
#ifndef R_X86_64_32S
#define R_X86_64_32S 11
#endif
#ifndef R_X86_64_GOTPCRELX
#define R_X86_64_GOTPCRELX 41
#endif
#ifndef R_X86_64_REX_GOTPCRELX
#define R_X86_64_REX_GOTPCRELX 42
#endif

/* =========================================================================
 * Part 1: In-process Side-Table Extension Storage (zero-move struct fields)
 * ========================================================================= */

#define EXT_CAP 4096
typedef struct {
    uint64_t obj_addr;
    uint64_t field_key;
    int64_t  value;
    uint64_t state; /* 0 = empty, 1 = occupied, 2 = tombstone */
} ExtSlot;

static pthread_mutex_t g_ext_mu = PTHREAD_MUTEX_INITIALIZER;
static ExtSlot g_ext_tbl[EXT_CAP];

static inline uint32_t ext_hash(uint64_t obj, uint64_t key) {
    uint64_t h = (obj ^ (key * 11400714819323198485ULL));
    h ^= h >> 30;
    h *= 13787848793156543929ULL;
    return (uint32_t)((h >> 3) & (EXT_CAP - 1));
}

int64_t __glo_ext_get(uint64_t obj_addr, uint64_t field_key) {
    pthread_mutex_lock(&g_ext_mu);
    uint32_t idx = ext_hash(obj_addr, field_key);
    int64_t res = 0;
    for (uint32_t n = 0; n < EXT_CAP; n++) {
        ExtSlot *s = &g_ext_tbl[(idx + n) & (EXT_CAP - 1)];
        if (s->state == 0) break;
        if (s->state == 1 && s->obj_addr == obj_addr && s->field_key == field_key) {
            res = s->value;
            break;
        }
    }
    pthread_mutex_unlock(&g_ext_mu);
    return res;
}

void __glo_ext_set(uint64_t obj_addr, uint64_t field_key, int64_t value) {
    pthread_mutex_lock(&g_ext_mu);
    uint32_t idx = ext_hash(obj_addr, field_key);
    ExtSlot *first_tomb = NULL;
    for (uint32_t n = 0; n < EXT_CAP; n++) {
        ExtSlot *s = &g_ext_tbl[(idx + n) & (EXT_CAP - 1)];
        if (s->state == 0) {
            ExtSlot *dst = first_tomb ? first_tomb : s;
            dst->obj_addr = obj_addr;
            dst->field_key = field_key;
            dst->value = value;
            dst->state = 1;
            break;
        }
        if (s->state == 2) {
            if (!first_tomb) first_tomb = s;
            continue;
        }
        if (s->obj_addr == obj_addr && s->field_key == field_key) {
            s->value = value;
            break;
        }
    }
    pthread_mutex_unlock(&g_ext_mu);
}

int64_t __glo_ext_has(uint64_t obj_addr, uint64_t field_key) {
    pthread_mutex_lock(&g_ext_mu);
    uint32_t idx = ext_hash(obj_addr, field_key);
    int64_t found = 0;
    for (uint32_t n = 0; n < EXT_CAP; n++) {
        ExtSlot *s = &g_ext_tbl[(idx + n) & (EXT_CAP - 1)];
        if (s->state == 0) break;
        if (s->state == 1 && s->obj_addr == obj_addr && s->field_key == field_key) {
            found = 1;
            break;
        }
    }
    pthread_mutex_unlock(&g_ext_mu);
    return found;
}

void __glo_ext_remove(uint64_t obj_addr, uint64_t field_key) {
    pthread_mutex_lock(&g_ext_mu);
    uint32_t idx = ext_hash(obj_addr, field_key);
    for (uint32_t n = 0; n < EXT_CAP; n++) {
        ExtSlot *s = &g_ext_tbl[(idx + n) & (EXT_CAP - 1)];
        if (s->state == 0) break;
        if (s->state == 1 && s->obj_addr == obj_addr && s->field_key == field_key) {
            s->state = 2;
            break;
        }
    }
    pthread_mutex_unlock(&g_ext_mu);
}

int32_t __glo_hot_allow_attach(void) {
    return (int32_t)prctl(PR_SET_PTRACER, PR_SET_PTRACER_ANY, 0, 0, 0);
}

/* =========================================================================
 * Part 2: Helpers & ELF64 Parsing
 * ========================================================================= */

static void set_err(char *buf, int64_t cap, const char *fmt, ...) {
    if (!buf || cap <= 0) return;
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(buf, (size_t)cap, fmt, ap);
    va_end(ap);
}

static uint64_t align_up_u64(uint64_t v, uint64_t al) {
    if (al <= 1) return v;
    return (v + al - 1) & ~(al - 1);
}

static uint8_t *read_entire_file(const char *path, size_t *out_len) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return NULL;
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size <= 0) {
        close(fd);
        return NULL;
    }
    size_t sz = (size_t)st.st_size;
    uint8_t *buf = (uint8_t *)malloc(sz);
    if (!buf) { close(fd); return NULL; }
    size_t got = 0;
    while (got < sz) {
        ssize_t r = read(fd, buf + got, sz - got);
        if (r <= 0) {
            if (r < 0 && errno == EINTR) continue;
            free(buf);
            close(fd);
            return NULL;
        }
        got += (size_t)r;
    }
    close(fd);
    *out_len = sz;
    return buf;
}

static const Elf64_Shdr *elf_find_section(const uint8_t *img, size_t len, const char *name) {
    if (len < sizeof(Elf64_Ehdr)) return NULL;
    const Elf64_Ehdr *eh = (const Elf64_Ehdr *)img;
    if (memcmp(eh->e_ident, ELFMAG, SELFMAG) != 0 || eh->e_ident[EI_CLASS] != ELFCLASS64) return NULL;
    if (eh->e_shoff == 0 || eh->e_shnum == 0 || eh->e_shstrndx >= eh->e_shnum) return NULL;
    if (eh->e_shoff + (uint64_t)eh->e_shnum * eh->e_shentsize > len) return NULL;
    const Elf64_Shdr *shs = (const Elf64_Shdr *)(img + eh->e_shoff);
    const Elf64_Shdr *shstr = &shs[eh->e_shstrndx];
    if (shstr->sh_offset + shstr->sh_size > len) return NULL;
    const char *strs = (const char *)(img + shstr->sh_offset);
    for (uint16_t i = 0; i < eh->e_shnum; i++) {
        if (shs[i].sh_name < shstr->sh_size) {
            if (strcmp(strs + shs[i].sh_name, name) == 0) {
                if (shs[i].sh_type != SHT_NOBITS && shs[i].sh_offset + shs[i].sh_size > len) return NULL;
                return &shs[i];
            }
        }
    }
    return NULL;
}

int64_t glo_hp_read_meta(const char *elf_path, uint8_t *out_buf, int64_t out_cap) {
    size_t len = 0;
    uint8_t *img = read_entire_file(elf_path, &len);
    if (!img) return -1;
    const Elf64_Shdr *sec = elf_find_section(img, len, ".note.glorious.meta");
    if (!sec || sec->sh_size < 12) {
        free(img);
        return -2;
    }
    const uint8_t *p = img + sec->sh_offset;
    const uint8_t *end = p + sec->sh_size;
    /* Scan ELF notes in section for GLORIOUS note (type 1, desc starting with GLOMETA1). */
    while (p + 12 <= end) {
        uint32_t namesz = 0, descsz = 0, ntype = 0;
        memcpy(&namesz, p, 4);
        memcpy(&descsz, p + 4, 4);
        memcpy(&ntype, p + 8, 4);
        const uint8_t *name_p = p + 12;
        uint64_t name_pad = align_up_u64(namesz, 4);
        uint64_t desc_pad = align_up_u64(descsz, 4);
        if (name_p + name_pad + desc_pad > end) break;
        const uint8_t *desc_p = name_p + name_pad;
        if (namesz >= 8 && memcmp(name_p, "GLORIOUS", 8) == 0 && ntype == 1) {
            if (out_buf && out_cap > 0) {
                int64_t copy_n = (int64_t)descsz < out_cap ? (int64_t)descsz : out_cap;
                memcpy(out_buf, desc_p, (size_t)copy_n);
            }
            free(img);
            return (int64_t)descsz;
        }
        p = desc_p + desc_pad;
    }
    free(img);
    return -3;
}

int64_t glo_hp_pid_exe_path(int32_t pid, char *out_buf, int64_t out_cap) {
    char link_p[64];
    snprintf(link_p, sizeof(link_p), "/proc/%d/exe", pid);
    ssize_t r = readlink(link_p, out_buf, (size_t)(out_cap > 0 ? out_cap - 1 : 0));
    if (r < 0) return -1;
    out_buf[r] = '\0';
    return (int64_t)r;
}

/* =========================================================================
 * Part 3: Live Process Symbol Table, Maps & TLS Resolution
 * ========================================================================= */

typedef struct {
    char *name;
    uint64_t addr;
} LiveSym;

typedef struct {
    LiveSym *items;
    size_t len;
    size_t cap;
} SymMap;

static void sym_map_init(SymMap *m) { m->items = NULL; m->len = 0; m->cap = 0; }
static void sym_map_free(SymMap *m) {
    for (size_t i = 0; i < m->len; i++) free(m->items[i].name);
    free(m->items);
    m->items = NULL; m->len = 0; m->cap = 0;
}
static void sym_map_put(SymMap *m, const char *name, uint64_t addr) {
    if (!name || !name[0]) return;
    if (m->len == m->cap) {
        size_t nc = m->cap ? m->cap * 2 : 256;
        LiveSym *ni = (LiveSym *)realloc(m->items, nc * sizeof(LiveSym));
        if (!ni) return;
        m->items = ni; m->cap = nc;
    }
    m->items[m->len].name = strdup(name);
    m->items[m->len].addr = addr;
    m->len++;
}
static bool sym_map_get(const SymMap *m, const char *name, uint64_t *out) {
    /* Prefer exact match; iterate forward so exe symbols win over shared libs. */
    for (size_t i = 0; i < m->len; i++) {
        if (strcmp(m->items[i].name, name) == 0) {
            *out = m->items[i].addr;
            return true;
        }
    }
    return false;
}

typedef struct {
    uint64_t start;
    uint64_t end;
    uint64_t file_off;
    char perms[8];
    char path[512];
} MapEntry;

static MapEntry *read_proc_maps(int32_t pid, size_t *out_n) {
    char p[64];
    snprintf(p, sizeof(p), "/proc/%d/maps", pid);
    FILE *f = fopen(p, "r");
    if (!f) return NULL;
    MapEntry *arr = NULL;
    size_t len = 0, cap = 0;
    char line[1024];
    while (fgets(line, sizeof(line), f)) {
        uint64_t s = 0, e = 0, off = 0;
        char perms[8] = {0}, path[512] = {0};
        unsigned dev_hi = 0, dev_lo = 0;
        unsigned long inode = 0;
        int matched = sscanf(line, "%lx-%lx %7s %lx %x:%x %lu %511[^\n]",
                             &s, &e, perms, &off, &dev_hi, &dev_lo, &inode, path);
        if (matched < 7) continue;
        if (len == cap) {
            size_t nc = cap ? cap * 2 : 64;
            MapEntry *na = (MapEntry *)realloc(arr, nc * sizeof(MapEntry));
            if (!na) break;
            arr = na; cap = nc;
        }
        arr[len].start = s;
        arr[len].end = e;
        arr[len].file_off = off;
        memcpy(arr[len].perms, perms, sizeof(perms));
        /* Trim leading spaces on path */
        char *pp = path;
        while (*pp == ' ' || *pp == '\t') pp++;
        snprintf(arr[len].path, sizeof(arr[len].path), "%s", pp);
        len++;
    }
    fclose(f);
    *out_n = len;
    return arr;
}

static uint64_t elf_lowest_load_vaddr(const uint8_t *img, size_t len) {
    if (len < sizeof(Elf64_Ehdr)) return 0;
    const Elf64_Ehdr *eh = (const Elf64_Ehdr *)img;
    if (eh->e_phoff == 0 || eh->e_phoff + (uint64_t)eh->e_phnum * eh->e_phentsize > len) return 0;
    const Elf64_Phdr *ph = (const Elf64_Phdr *)(img + eh->e_phoff);
    uint64_t lo = UINT64_MAX;
    for (uint16_t i = 0; i < eh->e_phnum; i++) {
        if (ph[i].p_type == PT_LOAD && ph[i].p_vaddr < lo) lo = ph[i].p_vaddr;
    }
    return lo == UINT64_MAX ? 0 : lo;
}

static void load_elf_syms_into(const uint8_t *img, size_t len, uint64_t bias, bool is_exe,
                               SymMap *syms, int64_t *out_tls_tpoff, bool *got_tls) {
    if (len < sizeof(Elf64_Ehdr)) return;
    const Elf64_Ehdr *eh = (const Elf64_Ehdr *)img;
    if (eh->e_shoff == 0 || eh->e_shoff + (uint64_t)eh->e_shnum * eh->e_shentsize > len) return;
    const Elf64_Shdr *shs = (const Elf64_Shdr *)(img + eh->e_shoff);

    uint64_t tls_memsz = 0, tls_align = 1;
    if (is_exe && eh->e_phoff != 0 && eh->e_phoff + (uint64_t)eh->e_phnum * eh->e_phentsize <= len) {
        const Elf64_Phdr *ph = (const Elf64_Phdr *)(img + eh->e_phoff);
        for (uint16_t i = 0; i < eh->e_phnum; i++) {
            if (ph[i].p_type == PT_TLS) {
                tls_memsz = ph[i].p_memsz;
                tls_align = ph[i].p_align ? ph[i].p_align : 1;
            }
        }
    }

    for (uint16_t i = 0; i < eh->e_shnum; i++) {
        if (shs[i].sh_type != SHT_SYMTAB && shs[i].sh_type != SHT_DYNSYM) continue;
        if (shs[i].sh_link >= eh->e_shnum) continue;
        const Elf64_Shdr *str_sh = &shs[shs[i].sh_link];
        if (shs[i].sh_offset + shs[i].sh_size > len || str_sh->sh_offset + str_sh->sh_size > len) continue;
        const Elf64_Sym *st = (const Elf64_Sym *)(img + shs[i].sh_offset);
        const char *strs = (const char *)(img + str_sh->sh_offset);
        size_t n = shs[i].sh_size / sizeof(Elf64_Sym);
        for (size_t k = 0; k < n; k++) {
            if (st[k].st_shndx == SHN_UNDEF || st[k].st_name >= str_sh->sh_size) continue;
            const char *nm = strs + st[k].st_name;
            if (!nm[0]) continue;
            uint8_t stype = ELF64_ST_TYPE(st[k].st_info);
            if (is_exe && stype == STT_TLS && strcmp(nm, "glo3_tls") == 0 && tls_memsz > 0) {
                *out_tls_tpoff = -(int64_t)align_up_u64(tls_memsz, tls_align) + (int64_t)st[k].st_value;
                *got_tls = true;
            }
            if (stype == STT_TLS) continue;
            uint64_t addr = bias + st[k].st_value;
            sym_map_put(syms, nm, addr);
        }
    }
}

static uint64_t find_near_free_hint(const MapEntry *maps, size_t nmaps, uint64_t anchor, uint64_t want_sz) {
    /* Look for a free gap right after the target binary's mappings (within +512MB),
     * or below anchor (within -512MB), so 5-byte `E9 rel32` jumps always reach! */
    uint64_t cand = align_up_u64(anchor + 0x200000ULL, 0x1000ULL);
    for (int step = 0; step < 512; step++) {
        uint64_t c0 = cand + (uint64_t)step * 0x100000ULL;
        uint64_t c1 = c0 + want_sz;
        bool overlap = false;
        for (size_t i = 0; i < nmaps; i++) {
            if (c0 < maps[i].end && c1 > maps[i].start) { overlap = true; break; }
        }
        if (!overlap) return c0;
    }
    return 0;
}

/* =========================================================================
 * Part 4: Verified 167-byte Position-Independent Side-Table x86-64 Stubs
 * ========================================================================= */

static const uint8_t G_EXT_STUBS[167] = {
    0x49, 0xba, 0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11,
    0x48, 0x89, 0xf8, 0x48, 0x31, 0xf0, 0x48, 0xc1, 0xe8, 0x03,
    0x25, 0xff, 0x07, 0x00, 0x00, 0xb9, 0x00, 0x08, 0x00, 0x00,
    0x49, 0x89, 0xc0, 0x49, 0xc1, 0xe0, 0x05, 0x4d, 0x01, 0xd0,
    0x49, 0x83, 0x78, 0x18, 0x00, 0x74, 0x1b, 0x49, 0x39, 0x38,
    0x75, 0x0b, 0x49, 0x39, 0x70, 0x08, 0x75, 0x05, 0x49, 0x8b,
    0x40, 0x10, 0xc3, 0xff, 0xc0, 0x25, 0xff, 0x07, 0x00, 0x00,
    0xff, 0xc9, 0x75, 0xd4, 0x31, 0xc0, 0xc3,
    /* offset 0x4d: ext_set_stub */
    0x49, 0xba, 0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11,
    0x48, 0x89, 0xf8, 0x48, 0x31, 0xf0, 0x48, 0xc1, 0xe8, 0x03,
    0x25, 0xff, 0x07, 0x00, 0x00, 0xb9, 0x00, 0x08, 0x00, 0x00,
    0x49, 0x89, 0xc0, 0x49, 0xc1, 0xe0, 0x05, 0x4d, 0x01, 0xd0,
    0x49, 0x83, 0x78, 0x18, 0x00, 0x74, 0x0b, 0x49, 0x39, 0x38,
    0x75, 0x1a, 0x49, 0x39, 0x70, 0x08, 0x75, 0x14, 0x49, 0x89,
    0x38, 0x49, 0x89, 0x70, 0x08, 0x49, 0x89, 0x50, 0x10, 0x49,
    0xc7, 0x40, 0x18, 0x01, 0x00, 0x00, 0x00, 0xc3, 0xff, 0xc0,
    0x25, 0xff, 0x07, 0x00, 0x00, 0xff, 0xc9, 0x75, 0xc5, 0xc3
};
#define EXT_GET_OFF     0x00
#define EXT_GET_IMM_OFF 0x02
#define EXT_SET_OFF     0x4d
#define EXT_SET_IMM_OFF 0x4f

/* =========================================================================
 * Part 5: ptrace Multi-Thread Freeze, Memory Access & Syscall Injection
 * ========================================================================= */

static int remote_read_mem(int32_t pid, uint64_t addr, void *buf, size_t len) {
    struct iovec local_iv = { .iov_base = buf, .iov_len = len };
    struct iovec remote_iv = { .iov_base = (void *)addr, .iov_len = len };
    ssize_t r = process_vm_readv(pid, &local_iv, 1, &remote_iv, 1, 0);
    if (r == (ssize_t)len) return 0;
    /* Fallback to PTRACE_PEEKDATA */
    uint8_t *dst = (uint8_t *)buf;
    size_t i = 0;
    while (i < len) {
        errno = 0;
        long w = ptrace(PTRACE_PEEKDATA, pid, (void *)(addr + i), NULL);
        if (w == -1 && errno != 0) return -1;
        size_t chunk = (len - i) < sizeof(long) ? (len - i) : sizeof(long);
        memcpy(dst + i, &w, chunk);
        i += chunk;
    }
    return 0;
}

static int remote_write_mem_ptrace(int32_t pid, uint64_t addr, const void *buf, size_t len) {
    const uint8_t *src = (const uint8_t *)buf;
    size_t i = 0;
    while (i < len) {
        long w = 0;
        size_t chunk = (len - i) < sizeof(long) ? (len - i) : sizeof(long);
        if (chunk < sizeof(long)) {
            errno = 0;
            w = ptrace(PTRACE_PEEKDATA, pid, (void *)(addr + i), NULL);
            if (w == -1 && errno != 0) return -1;
        }
        memcpy(&w, src + i, chunk);
        if (ptrace(PTRACE_POKEDATA, pid, (void *)(addr + i), (void *)w) != 0) return -1;
        i += chunk;
    }
    return 0;
}

static int remote_write_mem(int32_t pid, uint64_t addr, const void *buf, size_t len) {
    struct iovec local_iv = { .iov_base = (void *)buf, .iov_len = len };
    struct iovec remote_iv = { .iov_base = (void *)addr, .iov_len = len };
    ssize_t r = process_vm_writev(pid, &local_iv, 1, &remote_iv, 1, 0);
    if (r == (ssize_t)len) return 0;
    return remote_write_mem_ptrace(pid, addr, buf, len);
}

static int collect_tids(int32_t pid, int32_t **out_tids, size_t *out_n) {
    char dpath[64];
    snprintf(dpath, sizeof(dpath), "/proc/%d/task", pid);
    DIR *d = opendir(dpath);
    if (!d) return -1;
    int32_t *tids = NULL;
    size_t len = 0, cap = 0;
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        if (ent->d_name[0] < '0' || ent->d_name[0] > '9') continue;
        int32_t tid = atoi(ent->d_name);
        if (tid <= 0) continue;
        if (len == cap) {
            size_t nc = cap ? cap * 2 : 16;
            int32_t *nt = (int32_t *)realloc(tids, nc * sizeof(int32_t));
            if (!nt) { closedir(d); free(tids); return -1; }
            tids = nt; cap = nc;
        }
        tids[len++] = tid;
    }
    closedir(d);
    /* Ensure main thread `pid` is index 0 */
    for (size_t i = 1; i < len; i++) {
        if (tids[i] == pid) { int32_t tmp = tids[0]; tids[0] = tids[i]; tids[i] = tmp; break; }
    }
    *out_tids = tids;
    *out_n = len;
    return 0;
}

static int attach_all_threads(int32_t pid, int32_t **out_tids, size_t *out_n, char *err, int64_t ecap) {
    if (collect_tids(pid, out_tids, out_n) != 0 || *out_n == 0) {
        set_err(err, ecap, "hotpatch: cannot enumerate threads for pid %d: %s", pid, strerror(errno));
        return -1;
    }
    size_t attached = 0;
    for (size_t i = 0; i < *out_n; i++) {
        int32_t tid = (*out_tids)[i];
        if (ptrace(PTRACE_ATTACH, tid, NULL, NULL) != 0) {
            int e = errno;
            for (size_t j = 0; j < attached; j++) ptrace(PTRACE_DETACH, (*out_tids)[j], NULL, NULL);
            free(*out_tids);
            *out_tids = NULL; *out_n = 0;
            if (e == EPERM) {
                set_err(err, ecap,
                        "hotpatch: PTRACE_ATTACH EPERM on pid %d (Linux yama/ptrace_scope=1 only allows "
                        "an ancestor process, root/CAP_SYS_PTRACE, or a process with PR_SET_PTRACER_ANY)",
                        pid);
            } else {
                set_err(err, ecap, "hotpatch: PTRACE_ATTACH tid %d failed: %s", tid, strerror(e));
            }
            return -1;
        }
        int status = 0;
        while (waitpid(tid, &status, __WALL) < 0 && errno == EINTR) {}
        attached++;
    }
    return 0;
}

static void detach_all_threads(int32_t *tids, size_t ntids) {
    if (!tids) return;
    for (size_t i = 0; i < ntids; i++) {
        ptrace(PTRACE_DETACH, tids[i], NULL, NULL);
    }
    free(tids);
}

/* Inject a single Linux x86-64 syscall into stopped thread `tid` at `inject_ip`.
 * Preserves and restores the original code bytes at `inject_ip`. */
static int remote_syscall(int32_t tid, uint64_t inject_ip, const struct user_regs_struct *base_regs,
                          uint64_t nr, uint64_t a1, uint64_t a2, uint64_t a3,
                          uint64_t a4, uint64_t a5, uint64_t a6, int64_t *out_ret,
                          char *err, int64_t ecap) {
    errno = 0;
    long orig_word = ptrace(PTRACE_PEEKTEXT, tid, (void *)inject_ip, NULL);
    if (orig_word == -1 && errno != 0) {
        set_err(err, ecap, "hotpatch: PEEKTEXT at 0x%lx failed: %s", inject_ip, strerror(errno));
        return -1;
    }
    /* Replace low 3 bytes with `syscall; int3` (0F 05 CC) */
    long trap_word = (orig_word & ~0xFFFFFFL) | 0xCC050FL;
    if (ptrace(PTRACE_POKETEXT, tid, (void *)inject_ip, (void *)trap_word) != 0) {
        set_err(err, ecap, "hotpatch: POKETEXT syscall stub failed: %s", strerror(errno));
        return -1;
    }

    struct user_regs_struct r = *base_regs;
    r.rip = inject_ip;
    r.rax = nr;
    r.orig_rax = nr;
    r.rdi = a1;
    r.rsi = a2;
    r.rdx = a3;
    r.r10 = a4;
    r.r8  = a5;
    r.r9  = a6;
    if (ptrace(PTRACE_SETREGS, tid, NULL, &r) != 0) {
        ptrace(PTRACE_POKETEXT, tid, (void *)inject_ip, (void *)orig_word);
        set_err(err, ecap, "hotpatch: SETREGS for syscall %lu failed: %s", nr, strerror(errno));
        return -1;
    }
    if (ptrace(PTRACE_CONT, tid, NULL, NULL) != 0) {
        ptrace(PTRACE_POKETEXT, tid, (void *)inject_ip, (void *)orig_word);
        set_err(err, ecap, "hotpatch: CONT for syscall %lu failed: %s", nr, strerror(errno));
        return -1;
    }
    int status = 0;
    for (;;) {
        if (waitpid(tid, &status, __WALL) < 0) {
            if (errno == EINTR) continue;
            ptrace(PTRACE_POKETEXT, tid, (void *)inject_ip, (void *)orig_word);
            set_err(err, ecap, "hotpatch: waitpid failed: %s", strerror(errno));
            return -1;
        }
        if (WIFSTOPPED(status)) {
            int sig = WSTOPSIG(status);
            if (sig == SIGTRAP) break;
            /* Forward unrelated signal if needed, or stop on fatal signal */
            if (sig == SIGSEGV || sig == SIGILL || sig == SIGBUS) {
                ptrace(PTRACE_POKETEXT, tid, (void *)inject_ip, (void *)orig_word);
                set_err(err, ecap, "hotpatch: target crashed with signal %d during syscall %lu", sig, nr);
                return -1;
            }
            ptrace(PTRACE_CONT, tid, NULL, (void *)(long)sig);
        } else {
            set_err(err, ecap, "hotpatch: target exited unexpectedly during syscall %lu", nr);
            return -1;
        }
    }

    struct user_regs_struct after;
    if (ptrace(PTRACE_GETREGS, tid, NULL, &after) != 0) {
        ptrace(PTRACE_POKETEXT, tid, (void *)inject_ip, (void *)orig_word);
        set_err(err, ecap, "hotpatch: GETREGS after syscall failed: %s", strerror(errno));
        return -1;
    }
    /* Always restore original instruction word! */
    ptrace(PTRACE_POKETEXT, tid, (void *)inject_ip, (void *)orig_word);
    *out_ret = (int64_t)after.rax;
    return 0;
}

static void fixup_restartable_syscall(struct user_regs_struct *r) {
    /* If the target was interrupted mid-syscall (e.g. nanosleep/clock_nanosleep),
     * Linux leaves rax = -ERESTART* (-512..-516). After injecting our own syscall
     * and trapping on int3, the kernel's restart_block is gone; translate
     * -ERESTART_RESTARTBLOCK (-516) -> -EINTR (-4) (handled cleanly by libc/std::host)
     * and -ERESTARTSYS/-ERESTARTNOINTR/-ERESTARTNOHAND -> re-execute syscall! */
    int64_t rax = (int64_t)r->rax;
    if (rax == -516) {
        r->rax = (uint64_t)(int64_t)(-EINTR);
    } else if (rax == -512 || rax == -513 || rax == -514) {
        r->rax = r->orig_rax;
        r->rip -= 2;
    }
}

/* =========================================================================
 * Part 6: Persistent Per-PID State (Side-Table Addr + Rollback Stack)
 * ========================================================================= */

typedef struct {
    uint64_t addr;
    uint8_t  orig_bytes[16];
    uint32_t patch_len;
} SavedSite;

static void state_file_path(int32_t pid, char *out, size_t cap) {
    snprintf(out, cap, "/tmp/glorious-patch-%d.state", pid);
}

static uint64_t load_ext_table_addr(int32_t pid) {
    char p[128];
    state_file_path(pid, p, sizeof(p));
    FILE *f = fopen(p, "r");
    if (!f) return 0;
    char line[256];
    uint64_t ext = 0;
    while (fgets(line, sizeof(line), f)) {
        if (strncmp(line, "EXT ", 4) == 0) {
            ext = strtoull(line + 4, NULL, 16);
        }
    }
    fclose(f);
    return ext;
}

static void append_patch_state(int32_t pid, uint64_t ext_table, const SavedSite *sites, size_t nsites) {
    char p[128];
    state_file_path(pid, p, sizeof(p));
    FILE *f = fopen(p, "a");
    if (!f) return;
    if (ext_table != 0) fprintf(f, "EXT %lx\n", (unsigned long)ext_table);
    fprintf(f, "PATCH %zu\n", nsites);
    for (size_t i = 0; i < nsites; i++) {
        fprintf(f, "SITE %lx %u ", (unsigned long)sites[i].addr, sites[i].patch_len);
        for (uint32_t b = 0; b < sites[i].patch_len; b++) {
            fprintf(f, "%02x", sites[i].orig_bytes[b]);
        }
        fprintf(f, "\n");
    }
    fprintf(f, "ENDPATCH\n");
    fclose(f);
}

/* =========================================================================
 * Part 7: Patch ELF64 `.o` Relocator & Live Injector
 * ========================================================================= */

typedef struct {
    char old_sym[256];
    char new_sym[256];
    uint64_t old_addr;
    uint64_t new_off;
} RedirectSpec;

static size_t parse_redirects(const char *spec, RedirectSpec **out) {
    if (!spec || !spec[0]) { *out = NULL; return 0; }
    size_t len = 0, cap = 16;
    RedirectSpec *arr = (RedirectSpec *)calloc(cap, sizeof(RedirectSpec));
    if (!arr) { *out = NULL; return 0; }
    const char *p = spec;
    while (*p) {
        const char *nl = strchr(p, '\n');
        size_t l = nl ? (size_t)(nl - p) : strlen(p);
        if (l > 0) {
            const char *tab = (const char *)memchr(p, '\t', l);
            if (tab) {
                size_t l1 = (size_t)(tab - p);
                size_t l2 = l - l1 - 1;
                if (l1 > 0 && l2 > 0 && l1 < 255 && l2 < 255) {
                    if (len == cap) {
                        cap *= 2;
                        arr = (RedirectSpec *)realloc(arr, cap * sizeof(RedirectSpec));
                    }
                    memset(&arr[len], 0, sizeof(RedirectSpec));
                    memcpy(arr[len].old_sym, p, l1);
                    memcpy(arr[len].new_sym, tab + 1, l2);
                    len++;
                }
            }
        }
        p = nl ? nl + 1 : p + l;
    }
    *out = arr;
    return len;
}

int32_t glo_hp_inject_patch(int32_t pid, const uint8_t *patch_obj, int64_t patch_obj_len,
                            const char *redirects_spec, char *err_buf, int64_t err_cap) {
    if (!patch_obj || patch_obj_len < (int64_t)sizeof(Elf64_Ehdr)) {
        set_err(err_buf, err_cap, "hotpatch: invalid patch ELF object");
        return -1;
    }

    /* 1. Parse redirect pairs */
    RedirectSpec *redirs = NULL;
    size_t nredirs = parse_redirects(redirects_spec, &redirs);
    if (nredirs == 0) {
        set_err(err_buf, err_cap, "hotpatch: no function redirects specified");
        free(redirs);
        return -1;
    }

    /* 2. Inspect target process `/proc/<pid>/maps` and `/proc/<pid>/exe` */
    size_t nmaps = 0;
    MapEntry *maps = read_proc_maps(pid, &nmaps);
    if (!maps || nmaps == 0) {
        set_err(err_buf, err_cap, "hotpatch: cannot read /proc/%d/maps: %s", pid, strerror(errno));
        free(redirs);
        return -1;
    }
    char exe_link[64];
    snprintf(exe_link, sizeof(exe_link), "/proc/%d/exe", pid);
    char exe_real[512] = {0};
    ssize_t rl = readlink(exe_link, exe_real, sizeof(exe_real) - 1);
    if (rl > 0) exe_real[rl] = '\0';

    size_t exe_len = 0;
    uint8_t *exe_img = read_entire_file(exe_link, &exe_len);
    if (!exe_img) {
        set_err(err_buf, err_cap, "hotpatch: cannot read %s: %s", exe_link, strerror(errno));
        free(maps); free(redirs);
        return -1;
    }
    uint64_t exe_low_vaddr = elf_lowest_load_vaddr(exe_img, exe_len);
    uint64_t exe_base = 0, exe_text_anchor = 0;
    for (size_t i = 0; i < nmaps; i++) {
        if (exe_real[0] && strcmp(maps[i].path, exe_real) == 0) {
            if (exe_base == 0 && maps[i].file_off == 0) exe_base = maps[i].start;
            if (strchr(maps[i].perms, 'x')) exe_text_anchor = maps[i].end;
        }
    }
    if (exe_base == 0) exe_base = maps[0].start;
    if (exe_text_anchor == 0) exe_text_anchor = exe_base;
    uint64_t exe_bias = exe_base - exe_low_vaddr;

    SymMap live_syms;
    sym_map_init(&live_syms);
    int64_t tls_tpoff = -0x48;
    bool got_tls = false;
    load_elf_syms_into(exe_img, exe_len, exe_bias, true, &live_syms, &tls_tpoff, &got_tls);
    free(exe_img);

    /* Load exported symbols of mapped shared libraries (libc, libm, etc.) so
     * newly called libc symbols in patched functions always resolve! */
    for (size_t i = 0; i < nmaps; i++) {
        if (maps[i].file_off != 0 || maps[i].path[0] != '/') continue;
        if (exe_real[0] && strcmp(maps[i].path, exe_real) == 0) continue;
        if (!strstr(maps[i].path, ".so")) continue;
        size_t slen = 0;
        uint8_t *simg = read_entire_file(maps[i].path, &slen);
        if (!simg) continue;
        uint64_t slo = elf_lowest_load_vaddr(simg, slen);
        uint64_t sbias = maps[i].start - slo;
        load_elf_syms_into(simg, slen, sbias, false, &live_syms, &tls_tpoff, &got_tls);
        free(simg);
    }

    /* Resolve every redirect's old target address in live binary */
    for (size_t i = 0; i < nredirs; i++) {
        if (!sym_map_get(&live_syms, redirs[i].old_sym, &redirs[i].old_addr)) {
            set_err(err_buf, err_cap, "hotpatch: target symbol '%s' not found in live binary", redirs[i].old_sym);
            sym_map_free(&live_syms); free(maps); free(redirs);
            return -1;
        }
    }

    /* 3. Parse patch ELF64 `.o` sections (supports both x86-backend and LLVM `clang -fPIC -c` `.o`!) */
    const size_t plen = (size_t)patch_obj_len;
    const Elf64_Ehdr *p_eh = (const Elf64_Ehdr *)patch_obj;
    if (p_eh->e_shoff == 0 || p_eh->e_shnum == 0 || p_eh->e_shstrndx >= p_eh->e_shnum ||
        p_eh->e_shoff + (size_t)p_eh->e_shnum * sizeof(Elf64_Shdr) > plen) {
        set_err(err_buf, err_cap, "hotpatch: invalid patch .o section header table");
        sym_map_free(&live_syms); free(maps); free(redirs);
        return -1;
    }
    const Elf64_Shdr *p_shdrs = (const Elf64_Shdr *)(patch_obj + p_eh->e_shoff);
    const size_t p_shnum = p_eh->e_shnum;
    const Elf64_Shdr *p_shstr = &p_shdrs[p_eh->e_shstrndx];
    if (p_shstr->sh_offset + p_shstr->sh_size > plen) {
        set_err(err_buf, err_cap, "hotpatch: invalid patch .o shstrtab");
        sym_map_free(&live_syms); free(maps); free(redirs);
        return -1;
    }
    const char *p_shnames = (const char *)(patch_obj + p_shstr->sh_offset);
    const Elf64_Shdr *p_symtab = elf_find_section(patch_obj, plen, ".symtab");
    const Elf64_Shdr *p_strtab = elf_find_section(patch_obj, plen, ".strtab");
    if (!p_symtab || !p_strtab) {
        set_err(err_buf, err_cap, "hotpatch: patch .o missing .symtab/.strtab");
        sym_map_free(&live_syms); free(maps); free(redirs);
        return -1;
    }
    const Elf64_Sym *p_syms = (const Elf64_Sym *)(patch_obj + p_symtab->sh_offset);
    size_t n_psyms = p_symtab->sh_size / sizeof(Elf64_Sym);
    const char *p_strs = (const char *)(patch_obj + p_strtab->sh_offset);

    /* Classify & lay out all SHF_ALLOC sections into RX (text/rodata) + optional page-aligned RW (data/bss).
     * Skip metadata/unwind sections (`__patchable_function_entries`, `.eh_frame`, `.note.*`). */
    bool *sec_loaded = (bool *)calloc(p_shnum, sizeof(bool));
    uint64_t *sec_remote_off = (uint64_t *)calloc(p_shnum, sizeof(uint64_t));
    if (!sec_loaded || !sec_remote_off) {
        set_err(err_buf, err_cap, "hotpatch: out of memory");
        free(sec_loaded); free(sec_remote_off);
        sym_map_free(&live_syms); free(maps); free(redirs);
        return -1;
    }

    uint64_t rx_cur = 0;
    bool has_text = false;
    for (size_t si = 1; si < p_shnum; si++) {
        const Elf64_Shdr *sh = &p_shdrs[si];
        if (!(sh->sh_flags & SHF_ALLOC) || (sh->sh_flags & SHF_WRITE)) continue;
        if (sh->sh_type != SHT_PROGBITS && sh->sh_type != SHT_NOBITS) continue;
        const char *sname = (sh->sh_name < p_shstr->sh_size) ? (p_shnames + sh->sh_name) : "";
        if (strcmp(sname, ".eh_frame") == 0 || strncmp(sname, ".note.", 6) == 0 ||
            strcmp(sname, "__patchable_function_entries") == 0) continue;
        if (sh->sh_type == SHT_PROGBITS && sh->sh_offset + sh->sh_size > plen) continue;
        uint64_t al = sh->sh_addralign > 16 ? sh->sh_addralign : 16;
        rx_cur = align_up_u64(rx_cur, al);
        sec_loaded[si] = true;
        sec_remote_off[si] = rx_cur;
        rx_cur += sh->sh_size;
        if (sh->sh_flags & SHF_EXECINSTR) has_text = true;
    }
    if (!has_text) {
        set_err(err_buf, err_cap, "hotpatch: patch .o has no executable .text section");
        free(sec_loaded); free(sec_remote_off);
        sym_map_free(&live_syms); free(maps); free(redirs);
        return -1;
    }

    /* Map redirect new_sym -> offset inside remote patch image */
    for (size_t i = 0; i < nredirs; i++) {
        bool found = false;
        for (size_t k = 0; k < n_psyms; k++) {
            uint16_t shix = p_syms[k].st_shndx;
            if (shix == SHN_UNDEF || shix >= p_shnum || !sec_loaded[shix]) continue;
            if (p_syms[k].st_name >= p_strtab->sh_size) continue;
            if (strcmp(p_strs + p_syms[k].st_name, redirs[i].new_sym) == 0) {
                redirs[i].new_off = sec_remote_off[shix] + p_syms[k].st_value;
                found = true;
                break;
            }
        }
        if (!found) {
            set_err(err_buf, err_cap, "hotpatch: patch symbol '%s' not found in patch .o", redirs[i].new_sym);
            free(sec_loaded); free(sec_remote_off);
            sym_map_free(&live_syms); free(maps); free(redirs);
            return -1;
        }
    }

    /* Count all relocations across loaded sections & check whether on-demand side-table stubs are needed */
    bool need_ext_stubs = false;
    uint64_t dummy_addr = 0;
    size_t total_relas = 0;
    for (size_t si = 1; si < p_shnum; si++) {
        const Elf64_Shdr *sh = &p_shdrs[si];
        if (sh->sh_type != SHT_RELA || sh->sh_info >= p_shnum || !sec_loaded[sh->sh_info]) continue;
        if (sh->sh_offset + sh->sh_size > plen) continue;
        const Elf64_Rela *rs = (const Elf64_Rela *)(patch_obj + sh->sh_offset);
        size_t nr = sh->sh_size / sizeof(Elf64_Rela);
        total_relas += nr;
        for (size_t i = 0; i < nr; i++) {
            uint32_t sym_i = (uint32_t)ELF64_R_SYM(rs[i].r_info);
            if (sym_i < n_psyms && p_syms[sym_i].st_name < p_strtab->sh_size) {
                const char *sn = p_strs + p_syms[sym_i].st_name;
                if ((strcmp(sn, "__glo_ext_get") == 0 || strcmp(sn, "__glo_ext_set") == 0) &&
                    !sym_map_get(&live_syms, sn, &dummy_addr)) {
                    need_ext_stubs = true;
                }
            }
        }
    }

    /* Layout of remote patch image:
     *   [0 .. rx_cur]                 all RX/RO loaded sections (.text*, .rodata*)
     *   [ext_code_off ..]             optional 167-byte __glo_ext_get/set stubs
     *   [got_off ..]                  8-byte local GOT slots (GOTPCREL*, GOTTPOFF)
     *   [veneer_off ..]               14-byte jmp [rip+0] veneers
     *   -- page boundary (4096B) --
     *   [rw_off .. total_sz]          optional RW loaded sections (.data*, .bss*)
     */
    uint64_t ext_code_off = align_up_u64(rx_cur, 16);
    uint64_t ext_code_sz = need_ext_stubs ? sizeof(G_EXT_STUBS) : 0;
    uint64_t got_off = align_up_u64(ext_code_off + ext_code_sz, 8);
    uint64_t got_cap = (total_relas + 8) * 8;
    uint64_t veneer_off = align_up_u64(got_off + got_cap, 16);
    uint64_t veneer_cap = (total_relas + 8) * 16;
    uint64_t rx_pages_sz = align_up_u64(veneer_off + veneer_cap, 4096);

    uint64_t rw_off = rx_pages_sz;
    uint64_t rw_cur = rw_off;
    bool has_rw = false;
    for (size_t si = 1; si < p_shnum; si++) {
        const Elf64_Shdr *sh = &p_shdrs[si];
        if (!(sh->sh_flags & SHF_ALLOC) || !(sh->sh_flags & SHF_WRITE)) continue;
        if (sh->sh_type != SHT_PROGBITS && sh->sh_type != SHT_NOBITS) continue;
        const char *sname = (sh->sh_name < p_shstr->sh_size) ? (p_shnames + sh->sh_name) : "";
        if (strcmp(sname, "__patchable_function_entries") == 0) continue;
        if (sh->sh_type == SHT_PROGBITS && sh->sh_offset + sh->sh_size > plen) continue;
        uint64_t al = sh->sh_addralign > 16 ? sh->sh_addralign : 16;
        rw_cur = align_up_u64(rw_cur, al);
        sec_loaded[si] = true;
        sec_remote_off[si] = rw_cur;
        rw_cur += sh->sh_size;
        has_rw = true;
    }
    uint64_t total_sz = has_rw ? align_up_u64(rw_cur, 4096) : rx_pages_sz;
    uint64_t rw_pages_sz = total_sz - rx_pages_sz;

    uint64_t near_hint = find_near_free_hint(maps, nmaps, exe_text_anchor, total_sz);

    /* 4. Attach & stop ALL threads in target process */
    int32_t *tids = NULL;
    size_t ntids = 0;
    if (attach_all_threads(pid, &tids, &ntids, err_buf, err_cap) != 0) {
        free(sec_loaded); free(sec_remote_off);
        sym_map_free(&live_syms); free(maps); free(redirs);
        return -1;
    }

    /* 5. Safe-point RIP check on EVERY thread: single-step out of any 5-byte entry being patched! */
    for (size_t ti = 0; ti < ntids; ti++) {
        int32_t tid = tids[ti];
        for (int tries = 0; tries < 16; tries++) {
            struct user_regs_struct tr;
            if (ptrace(PTRACE_GETREGS, tid, NULL, &tr) != 0) break;
            bool in_danger = false;
            for (size_t ri = 0; ri < nredirs; ri++) {
                if (tr.rip >= redirs[ri].old_addr && tr.rip < redirs[ri].old_addr + 14) {
                    in_danger = true;
                    break;
                }
            }
            if (!in_danger) break;
            if (ptrace(PTRACE_SINGLESTEP, tid, NULL, NULL) != 0) break;
            int st = 0;
            while (waitpid(tid, &st, __WALL) < 0 && errno == EINTR) {}
        }
    }

    int32_t main_tid = tids[0];
    struct user_regs_struct orig_regs;
    if (ptrace(PTRACE_GETREGS, main_tid, NULL, &orig_regs) != 0) {
        set_err(err_buf, err_cap, "hotpatch: GETREGS main thread failed: %s", strerror(errno));
        detach_all_threads(tids, ntids);
        free(sec_loaded); free(sec_remote_off);
        sym_map_free(&live_syms); free(maps); free(redirs);
        return -1;
    }
    struct user_regs_struct restore_regs = orig_regs;
    fixup_restartable_syscall(&restore_regs);

    /* Pick a clean executable address for temporary `syscall; int3` injection:
     * using `exe_text_anchor - 16` or `orig_regs.rip` (orig_regs.rip is always executable!). */
    uint64_t inject_ip = orig_regs.rip;

    /* 6. Inject SYS_mmap(near_hint, total_sz, RWX, PRIVATE|ANON, -1, 0) */
    int64_t mm_ret = -1;
    if (remote_syscall(main_tid, inject_ip, &orig_regs, SYS_mmap,
                       near_hint, total_sz, PROT_READ | PROT_WRITE | PROT_EXEC,
                       MAP_PRIVATE | MAP_ANONYMOUS, (uint64_t)-1, 0, &mm_ret, err_buf, err_cap) != 0) {
        ptrace(PTRACE_SETREGS, main_tid, NULL, &restore_regs);
        detach_all_threads(tids, ntids);
        free(sec_loaded); free(sec_remote_off);
        sym_map_free(&live_syms); free(maps); free(redirs);
        return -1;
    }
    if (mm_ret < 0 && mm_ret > -4096) {
        /* Retry with kernel-chosen address (hint = 0) */
        if (remote_syscall(main_tid, inject_ip, &orig_regs, SYS_mmap,
                           0, total_sz, PROT_READ | PROT_WRITE | PROT_EXEC,
                           MAP_PRIVATE | MAP_ANONYMOUS, (uint64_t)-1, 0, &mm_ret, err_buf, err_cap) != 0 ||
            (mm_ret < 0 && mm_ret > -4096)) {
            set_err(err_buf, err_cap, "hotpatch: remote mmap(%lu) failed: %ld", total_sz, mm_ret);
            ptrace(PTRACE_SETREGS, main_tid, NULL, &restore_regs);
            detach_all_threads(tids, ntids);
            free(sec_loaded); free(sec_remote_off);
            sym_map_free(&live_syms); free(maps); free(redirs);
            return -1;
        }
    }
    uint64_t remote_base = (uint64_t)mm_ret;

    /* Allocate or reuse persistent 64KB side-table if needed */
    uint64_t ext_table_addr = load_ext_table_addr(pid);
    if (need_ext_stubs && ext_table_addr == 0) {
        int64_t ext_ret = -1;
        if (remote_syscall(main_tid, inject_ip, &orig_regs, SYS_mmap,
                           0, 65536, PROT_READ | PROT_WRITE,
                           MAP_PRIVATE | MAP_ANONYMOUS, (uint64_t)-1, 0, &ext_ret, err_buf, err_cap) != 0 ||
            (ext_ret < 0 && ext_ret > -4096)) {
            set_err(err_buf, err_cap, "hotpatch: remote side-table mmap failed");
            ptrace(PTRACE_SETREGS, main_tid, NULL, &restore_regs);
            detach_all_threads(tids, ntids);
            free(sec_loaded); free(sec_remote_off);
            sym_map_free(&live_syms); free(maps); free(redirs);
            return -1;
        }
        ext_table_addr = (uint64_t)ext_ret;
    }

    /* 7. Build & relocate patch image locally */
    uint8_t *img = (uint8_t *)calloc(1, total_sz);
    if (!img) {
        set_err(err_buf, err_cap, "hotpatch: out of memory");
        ptrace(PTRACE_SETREGS, main_tid, NULL, &restore_regs);
        detach_all_threads(tids, ntids);
        free(sec_loaded); free(sec_remote_off);
        sym_map_free(&live_syms); free(maps); free(redirs);
        return -1;
    }
    for (size_t si = 1; si < p_shnum; si++) {
        if (!sec_loaded[si]) continue;
        const Elf64_Shdr *sh = &p_shdrs[si];
        if (sh->sh_type == SHT_PROGBITS && sh->sh_size > 0) {
            memcpy(img + sec_remote_off[si], patch_obj + sh->sh_offset, sh->sh_size);
        }
    }
    if (need_ext_stubs) {
        memcpy(img + ext_code_off, G_EXT_STUBS, sizeof(G_EXT_STUBS));
        memcpy(img + ext_code_off + EXT_GET_IMM_OFF, &ext_table_addr, 8);
        memcpy(img + ext_code_off + EXT_SET_IMM_OFF, &ext_table_addr, 8);
    }

    uint64_t got_cur = got_off;
    uint64_t veneer_cur = veneer_off;
    bool reloc_ok = true;
    for (size_t rsec = 1; rsec < p_shnum && reloc_ok; rsec++) {
        const Elf64_Shdr *rsh = &p_shdrs[rsec];
        if (rsh->sh_type != SHT_RELA || rsh->sh_info >= p_shnum || !sec_loaded[rsh->sh_info]) continue;
        if (rsh->sh_offset + rsh->sh_size > plen) continue;
        const Elf64_Shdr *tsh = &p_shdrs[rsh->sh_info];
        uint64_t t_base_off = sec_remote_off[rsh->sh_info];
        uint64_t t_sz = tsh->sh_size;
        const Elf64_Rela *rs = (const Elf64_Rela *)(patch_obj + rsh->sh_offset);
        size_t nr = rsh->sh_size / sizeof(Elf64_Rela);
        for (size_t i = 0; i < nr && reloc_ok; i++) {
            uint64_t rel_off = rs[i].r_offset;
            uint32_t rtype = (uint32_t)ELF64_R_TYPE(rs[i].r_info);
            uint32_t si = (uint32_t)ELF64_R_SYM(rs[i].r_info);
            int64_t addend = rs[i].r_addend;
            size_t rel_sz = (rtype == R_X86_64_64) ? 8 : 4;
            if (rel_off > t_sz || t_sz - rel_off < rel_sz || si >= n_psyms) {
                set_err(err_buf, err_cap, "hotpatch: invalid relocation #%zu in sec %zu", i, rsec);
                reloc_ok = false; break;
            }
            uint64_t roff = t_base_off + rel_off;
            const Elf64_Sym *sym = &p_syms[si];
            const char *sn = (sym->st_name < p_strtab->sh_size) ? (p_strs + sym->st_name) : "";
            uint64_t place = remote_base + roff;

            if (rtype == R_X86_64_GOTTPOFF) {
                uint64_t slot_off = got_cur;
                got_cur += 8;
                memcpy(img + slot_off, &tls_tpoff, 8);
                int64_t disp = (int64_t)(remote_base + slot_off) + addend - (int64_t)place;
                int32_t d32 = (int32_t)disp;
                memcpy(img + roff, &d32, 4);
                continue;
            }

            uint64_t target = 0;
            uint16_t sym_sh = sym->st_shndx;
            if (sym_sh != SHN_UNDEF && sym_sh < p_shnum && sec_loaded[sym_sh]) {
                target = remote_base + sec_remote_off[sym_sh] + sym->st_value;
            } else if (need_ext_stubs && strcmp(sn, "__glo_ext_get") == 0) {
                target = remote_base + ext_code_off + EXT_GET_OFF;
            } else if (need_ext_stubs && strcmp(sn, "__glo_ext_set") == 0) {
                target = remote_base + ext_code_off + EXT_SET_OFF;
            } else if (!sym_map_get(&live_syms, sn, &target)) {
                set_err(err_buf, err_cap, "hotpatch: unresolved relocation symbol '%s'", sn);
                reloc_ok = false; break;
            }

            if (rtype == R_X86_64_GOTPCREL || rtype == R_X86_64_GOTPCRELX || rtype == R_X86_64_REX_GOTPCRELX) {
                uint64_t slot_off = got_cur;
                got_cur += 8;
                memcpy(img + slot_off, &target, 8);
                int64_t disp = (int64_t)(remote_base + slot_off) + addend - (int64_t)place;
                if (disp < INT32_MIN || disp > INT32_MAX) {
                    set_err(err_buf, err_cap, "hotpatch: GOT slot out of range for '%s'", sn);
                    reloc_ok = false; break;
                }
                int32_t d32 = (int32_t)disp;
                memcpy(img + roff, &d32, 4);
            } else if (rtype == R_X86_64_64) {
                uint64_t val = (uint64_t)((int64_t)target + addend);
                memcpy(img + roff, &val, 8);
            } else if (rtype == R_X86_64_32 || rtype == R_X86_64_32S) {
                int64_t val = (int64_t)target + addend;
                if ((rtype == R_X86_64_32S && (val < INT32_MIN || val > INT32_MAX)) ||
                    (rtype == R_X86_64_32 && ((uint64_t)val > UINT32_MAX))) {
                    set_err(err_buf, err_cap, "hotpatch: 32-bit absolute reloc out of range for '%s'", sn);
                    reloc_ok = false; break;
                }
                uint32_t v32 = (uint32_t)val;
                memcpy(img + roff, &v32, 4);
            } else if (rtype == R_X86_64_PC32 || rtype == R_X86_64_PLT32) {
                int64_t disp = (int64_t)target + addend - (int64_t)place;
                if (disp >= INT32_MIN && disp <= INT32_MAX) {
                    int32_t d32 = (int32_t)disp;
                    memcpy(img + roff, &d32, 4);
                } else {
                    /* Emit 14-byte `jmp qword ptr [rip+0]; dq target` veneer inside patch buffer! */
                    uint64_t v_off = veneer_cur;
                    veneer_cur += 16;
                    static const uint8_t v_hdr[6] = { 0xFF, 0x25, 0x00, 0x00, 0x00, 0x00 };
                    memcpy(img + v_off, v_hdr, 6);
                    memcpy(img + v_off + 6, &target, 8);
                    int64_t vdisp = (int64_t)(remote_base + v_off) + addend - (int64_t)place;
                    if (vdisp < INT32_MIN || vdisp > INT32_MAX) {
                        set_err(err_buf, err_cap, "hotpatch: veneer out of range for '%s'", sn);
                        reloc_ok = false; break;
                    }
                    int32_t d32 = (int32_t)vdisp;
                    memcpy(img + roff, &d32, 4);
                }
            } else {
                set_err(err_buf, err_cap, "hotpatch: unsupported relocation type %u for '%s'", rtype, sn);
                reloc_ok = false; break;
            }
        }
    }

    free(sec_loaded);
    free(sec_remote_off);

    if (!reloc_ok) {
        free(img);
        ptrace(PTRACE_SETREGS, main_tid, NULL, &restore_regs);
        detach_all_threads(tids, ntids);
        sym_map_free(&live_syms); free(maps); free(redirs);
        return -1;
    }

    /* 8. Copy relocated patch buffer into target process & enforce strict W^X (RX + optional RW) */
    if (remote_write_mem(pid, remote_base, img, total_sz) != 0) {
        set_err(err_buf, err_cap, "hotpatch: failed to write patch image to 0x%lx: %s", remote_base, strerror(errno));
        free(img);
        ptrace(PTRACE_SETREGS, main_tid, NULL, &restore_regs);
        detach_all_threads(tids, ntids);
        sym_map_free(&live_syms); free(maps); free(redirs);
        return -1;
    }
    free(img);

    int64_t mp_ret = 0;
    (void)remote_syscall(main_tid, inject_ip, &orig_regs, SYS_mprotect,
                         remote_base, rx_pages_sz, PROT_READ | PROT_EXEC, 0, 0, 0, &mp_ret, err_buf, err_cap);
    if (has_rw && rw_pages_sz > 0) {
        (void)remote_syscall(main_tid, inject_ip, &orig_regs, SYS_mprotect,
                             remote_base + rw_off, rw_pages_sz, PROT_READ | PROT_WRITE, 0, 0, 0, &mp_ret, err_buf, err_cap);
    }

    /* 9. Atomically patch each redirected function's 5-byte NOP entry! */
    SavedSite *saved = (SavedSite *)calloc(nredirs, sizeof(SavedSite));
    bool patch_ok = true;
    for (size_t i = 0; i < nredirs && patch_ok; i++) {
        uint64_t old_addr = redirs[i].old_addr;
        uint64_t new_addr = remote_base + redirs[i].new_off;
        int64_t rel = (int64_t)new_addr - (int64_t)(old_addr + 5);
        uint8_t jmp_bytes[16];
        uint32_t jlen = 0;
        if (rel >= INT32_MIN && rel <= INT32_MAX) {
            jmp_bytes[0] = 0xE9;
            int32_t r32 = (int32_t)rel;
            memcpy(jmp_bytes + 1, &r32, 4);
            jlen = 5;
        } else {
            /* Automatic 14-byte `jmp [rip+0]; dq new_addr` fallback when > ±2GB */
            jmp_bytes[0] = 0xFF; jmp_bytes[1] = 0x25;
            jmp_bytes[2] = 0x00; jmp_bytes[3] = 0x00; jmp_bytes[4] = 0x00; jmp_bytes[5] = 0x00;
            memcpy(jmp_bytes + 6, &new_addr, 8);
            jlen = 14;
        }

        saved[i].addr = old_addr;
        saved[i].patch_len = jlen;
        if (remote_read_mem(pid, old_addr, saved[i].orig_bytes, jlen) != 0) {
            set_err(err_buf, err_cap, "hotpatch: failed to read original prologue at 0x%lx", old_addr);
            patch_ok = false; break;
        }

        uint64_t pg0 = old_addr & ~0xFFFULL;
        uint64_t pg1 = align_up_u64(old_addr + jlen, 4096);
        uint64_t pglen = pg1 - pg0;
        (void)remote_syscall(main_tid, inject_ip, &orig_regs, SYS_mprotect,
                             pg0, pglen, PROT_READ | PROT_WRITE | PROT_EXEC, 0, 0, 0, &mp_ret, err_buf, err_cap);
        if (remote_write_mem(pid, old_addr, jmp_bytes, jlen) != 0) {
            set_err(err_buf, err_cap, "hotpatch: failed to patch jump at 0x%lx: %s", old_addr, strerror(errno));
            patch_ok = false;
        }
        (void)remote_syscall(main_tid, inject_ip, &orig_regs, SYS_mprotect,
                             pg0, pglen, PROT_READ | PROT_EXEC, 0, 0, 0, &mp_ret, err_buf, err_cap);
    }

    if (patch_ok) {
        append_patch_state(pid, ext_table_addr, saved, nredirs);
    }
    free(saved);

    /* 10. Restore registers & detach all threads! */
    ptrace(PTRACE_SETREGS, main_tid, NULL, &restore_regs);
    detach_all_threads(tids, ntids);
    sym_map_free(&live_syms);
    free(maps);
    free(redirs);
    return patch_ok ? 0 : -1;
}

/* =========================================================================
 * Part 8: Live Multi-Level Rollback (`glo_hp_rollback`)
 * ========================================================================= */

static int parse_hex_bytes(const char *hex, uint8_t *out, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) {
        unsigned v = 0;
        if (sscanf(hex + i * 2, "%2x", &v) != 1) return -1;
        out[i] = (uint8_t)v;
    }
    return 0;
}

int32_t glo_hp_rollback(int32_t pid, char *err_buf, int64_t err_cap) {
    char p[128];
    state_file_path(pid, p, sizeof(p));
    FILE *f = fopen(p, "r");
    if (!f) {
        set_err(err_buf, err_cap, "hotpatch: no patch history found for pid %d", pid);
        return -1;
    }
    /* Read all lines, find the LAST `PATCH ... ENDPATCH` block to undo! */
    char **lines = NULL;
    size_t nlines = 0, cap = 0;
    char buf[512];
    while (fgets(buf, sizeof(buf), f)) {
        if (nlines == cap) {
            cap = cap ? cap * 2 : 64;
            lines = (char **)realloc(lines, cap * sizeof(char *));
        }
        lines[nlines++] = strdup(buf);
    }
    fclose(f);

    ssize_t last_start = -1, last_end = -1;
    for (size_t i = 0; i < nlines; i++) {
        if (strncmp(lines[i], "PATCH ", 6) == 0) last_start = (ssize_t)i;
        else if (strncmp(lines[i], "ENDPATCH", 8) == 0) last_end = (ssize_t)i;
    }
    if (last_start < 0 || last_end <= last_start) {
        for (size_t i = 0; i < nlines; i++) free(lines[i]);
        free(lines);
        set_err(err_buf, err_cap, "hotpatch: no active patch to rollback for pid %d", pid);
        return -1;
    }

    SavedSite *sites = NULL;
    size_t nsites = 0;
    for (ssize_t i = last_start + 1; i < last_end; i++) {
        if (strncmp(lines[i], "SITE ", 5) == 0) {
            unsigned long addr = 0;
            unsigned plen = 0;
            char hex[64] = {0};
            if (sscanf(lines[i] + 5, "%lx %u %63s", &addr, &plen, hex) == 3 && plen <= 16) {
                sites = (SavedSite *)realloc(sites, (nsites + 1) * sizeof(SavedSite));
                sites[nsites].addr = (uint64_t)addr;
                sites[nsites].patch_len = plen;
                parse_hex_bytes(hex, sites[nsites].orig_bytes, plen);
                nsites++;
            }
        }
    }

    if (nsites == 0) {
        for (size_t i = 0; i < nlines; i++) free(lines[i]);
        free(lines); free(sites);
        set_err(err_buf, err_cap, "hotpatch: empty rollback record for pid %d", pid);
        return -1;
    }

    int32_t *tids = NULL;
    size_t ntids = 0;
    if (attach_all_threads(pid, &tids, &ntids, err_buf, err_cap) != 0) {
        for (size_t i = 0; i < nlines; i++) free(lines[i]);
        free(lines); free(sites);
        return -1;
    }
    for (size_t ti = 0; ti < ntids; ti++) {
        for (int tries = 0; tries < 16; tries++) {
            struct user_regs_struct tr;
            if (ptrace(PTRACE_GETREGS, tids[ti], NULL, &tr) != 0) break;
            bool in_danger = false;
            for (size_t si = 0; si < nsites; si++) {
                if (tr.rip >= sites[si].addr && tr.rip < sites[si].addr + sites[si].patch_len) {
                    in_danger = true; break;
                }
            }
            if (!in_danger) break;
            if (ptrace(PTRACE_SINGLESTEP, tids[ti], NULL, NULL) != 0) break;
            int st = 0;
            while (waitpid(tids[ti], &st, __WALL) < 0 && errno == EINTR) {}
        }
    }

    int32_t main_tid = tids[0];
    struct user_regs_struct orig_regs;
    ptrace(PTRACE_GETREGS, main_tid, NULL, &orig_regs);
    struct user_regs_struct restore_regs = orig_regs;
    fixup_restartable_syscall(&restore_regs);
    uint64_t inject_ip = orig_regs.rip;

    bool ok = true;
    int64_t mp_ret = 0;
    for (size_t i = 0; i < nsites && ok; i++) {
        uint64_t pg0 = sites[i].addr & ~0xFFFULL;
        uint64_t pg1 = align_up_u64(sites[i].addr + sites[i].patch_len, 4096);
        (void)remote_syscall(main_tid, inject_ip, &orig_regs, SYS_mprotect,
                             pg0, pg1 - pg0, PROT_READ | PROT_WRITE | PROT_EXEC, 0, 0, 0, &mp_ret, err_buf, err_cap);
        if (remote_write_mem(pid, sites[i].addr, sites[i].orig_bytes, sites[i].patch_len) != 0) {
            set_err(err_buf, err_cap, "hotpatch: rollback write failed at 0x%lx", sites[i].addr);
            ok = false;
        }
        (void)remote_syscall(main_tid, inject_ip, &orig_regs, SYS_mprotect,
                             pg0, pg1 - pg0, PROT_READ | PROT_EXEC, 0, 0, 0, &mp_ret, err_buf, err_cap);
    }

    ptrace(PTRACE_SETREGS, main_tid, NULL, &restore_regs);
    detach_all_threads(tids, ntids);

    if (ok) {
        /* Rewrite state file without the popped patch block */
        FILE *fw = fopen(p, "w");
        if (fw) {
            for (ssize_t i = 0; i < last_start; i++) fputs(lines[i], fw);
            fclose(fw);
        }
    }
    for (size_t i = 0; i < nlines; i++) free(lines[i]);
    free(lines);
    free(sites);
    return ok ? 0 : -1;
}
