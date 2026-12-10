/*
 * Glorious native intrinsics runtime (`runtime/intrinsics.c`).
 *
 * Provides portable, hardware-native implementations for:
 *   - std::atomic  (__atomic_* loads, stores, swaps, CAS, RMW, fences)
 *   - std::ptr     (volatile loads/stores, UB-free unaligned loads/stores, bulk memcpy/memmove/memset/memcmp)
 *   - std::hint    (CPU pause/yield, black_box barrier, branch prediction, assume, prefetch)
 *   - std::bits    (ctz/clz/popcnt/bswap/rotate/bitreverse, 128-bit widening mul, carrying add, borrowing sub)
 *
 * Designed to work identically across LLVM, direct x86-64, and C99 backends,
 * and inline down to single hardware instructions under LTO.
 */

#include <stdint.h>
#include <stddef.h>
#include <string.h>

/* ============================================================================
 * Memory ordering helpers (0=Relaxed, 1=Acquire, 2=Release, 3=AcqRel, 4=SeqCst)
 * ============================================================================ */

static inline int glo_load_order(int32_t ord) {
    switch (ord) {
        case 0: return __ATOMIC_RELAXED;
        case 1: return __ATOMIC_ACQUIRE;
        case 2: return __ATOMIC_ACQUIRE;
        case 3: return __ATOMIC_ACQUIRE;
        default: return __ATOMIC_SEQ_CST;
    }
}

static inline int glo_rmw_order(int32_t ord) {
    switch (ord) {
        case 0: return __ATOMIC_RELAXED;
        case 1: return __ATOMIC_ACQUIRE;
        case 2: return __ATOMIC_RELEASE;
        case 3: return __ATOMIC_ACQ_REL;
        default: return __ATOMIC_SEQ_CST;
    }
}

static inline int glo_cas_fail_order(int32_t fail, int32_t succ_mo) {
    int f = glo_load_order(fail);
    if (succ_mo == __ATOMIC_RELAXED || succ_mo == __ATOMIC_RELEASE) {
        return __ATOMIC_RELAXED;
    }
    if ((succ_mo == __ATOMIC_ACQUIRE || succ_mo == __ATOMIC_ACQ_REL) && f == __ATOMIC_SEQ_CST) {
        return __ATOMIC_ACQUIRE;
    }
    return f;
}

/* ============================================================================
 * Hardware Atomics & Fences (std::atomic)
 * ============================================================================ */

#define GLO_DEFINE_ATOMIC_BASE(SUFFIX, T)                                                   \
    T glo_intr_atomic_load_##SUFFIX(uintptr_t addr, int32_t ord) {                          \
        const T *p = (const T *)addr;                                                       \
        switch (ord) {                                                                      \
            case 0: return __atomic_load_n(p, __ATOMIC_RELAXED);                            \
            case 1:                                                                         \
            case 2:                                                                         \
            case 3: return __atomic_load_n(p, __ATOMIC_ACQUIRE);                            \
            default: return __atomic_load_n(p, __ATOMIC_SEQ_CST);                           \
        }                                                                                   \
    }                                                                                       \
    void glo_intr_atomic_store_##SUFFIX(uintptr_t addr, T val, int32_t ord) {               \
        T *p = (T *)addr;                                                                   \
        switch (ord) {                                                                      \
            case 0: __atomic_store_n(p, val, __ATOMIC_RELAXED); break;                      \
            case 1:                                                                         \
            case 2:                                                                         \
            case 3: __atomic_store_n(p, val, __ATOMIC_RELEASE); break;                      \
            default: __atomic_store_n(p, val, __ATOMIC_SEQ_CST); break;                     \
        }                                                                                   \
    }                                                                                       \
    T glo_intr_atomic_swap_##SUFFIX(uintptr_t addr, T val, int32_t ord) {                   \
        T *p = (T *)addr;                                                                   \
        switch (ord) {                                                                      \
            case 0: return __atomic_exchange_n(p, val, __ATOMIC_RELAXED);                   \
            case 1: return __atomic_exchange_n(p, val, __ATOMIC_ACQUIRE);                   \
            case 2: return __atomic_exchange_n(p, val, __ATOMIC_RELEASE);                   \
            case 3: return __atomic_exchange_n(p, val, __ATOMIC_ACQ_REL);                   \
            default: return __atomic_exchange_n(p, val, __ATOMIC_SEQ_CST);                  \
        }                                                                                   \
    }                                                                                       \
    int32_t glo_intr_atomic_cas_##SUFFIX(                                                   \
        uintptr_t addr, uintptr_t expected_ptr, T desired,                                  \
        int32_t weak, int32_t succ, int32_t fail                                            \
    ) {                                                                                     \
        T *p = (T *)addr;                                                                   \
        T *exp = (T *)expected_ptr;                                                         \
        int smo = glo_rmw_order(succ);                                                      \
        int fmo = glo_cas_fail_order(fail, smo);                                            \
        return __atomic_compare_exchange_n(p, exp, desired, weak != 0, smo, fmo) ? 1 : 0;   \
    }                                                                                       \
    T glo_intr_atomic_fetch_and_##SUFFIX(uintptr_t addr, T val, int32_t ord) {              \
        return __atomic_fetch_and((T *)addr, val, glo_rmw_order(ord));                      \
    }                                                                                       \
    T glo_intr_atomic_fetch_or_##SUFFIX(uintptr_t addr, T val, int32_t ord) {               \
        return __atomic_fetch_or((T *)addr, val, glo_rmw_order(ord));                       \
    }                                                                                       \
    T glo_intr_atomic_fetch_xor_##SUFFIX(uintptr_t addr, T val, int32_t ord) {              \
        return __atomic_fetch_xor((T *)addr, val, glo_rmw_order(ord));                      \
    }

#define GLO_DEFINE_ATOMIC_INT(SUFFIX, T)                                                    \
    GLO_DEFINE_ATOMIC_BASE(SUFFIX, T)                                                       \
    T glo_intr_atomic_fetch_add_##SUFFIX(uintptr_t addr, T val, int32_t ord) {              \
        return __atomic_fetch_add((T *)addr, val, glo_rmw_order(ord));                      \
    }                                                                                       \
    T glo_intr_atomic_fetch_sub_##SUFFIX(uintptr_t addr, T val, int32_t ord) {              \
        return __atomic_fetch_sub((T *)addr, val, glo_rmw_order(ord));                      \
    }                                                                                       \
    T glo_intr_atomic_fetch_max_##SUFFIX(uintptr_t addr, T val, int32_t ord) {              \
        T *p = (T *)addr;                                                                   \
        int mo = glo_rmw_order(ord);                                                        \
        int fmo = glo_cas_fail_order(0, mo);                                                \
        T cur = __atomic_load_n(p, __ATOMIC_RELAXED);                                       \
        for (;;) {                                                                          \
            T next = (cur > val) ? cur : val;                                               \
            if (__atomic_compare_exchange_n(p, &cur, next, 1, mo, fmo)) {                   \
                return cur;                                                                 \
            }                                                                               \
        }                                                                                   \
    }                                                                                       \
    T glo_intr_atomic_fetch_min_##SUFFIX(uintptr_t addr, T val, int32_t ord) {              \
        T *p = (T *)addr;                                                                   \
        int mo = glo_rmw_order(ord);                                                        \
        int fmo = glo_cas_fail_order(0, mo);                                                \
        T cur = __atomic_load_n(p, __ATOMIC_RELAXED);                                       \
        for (;;) {                                                                          \
            T next = (cur < val) ? cur : val;                                               \
            if (__atomic_compare_exchange_n(p, &cur, next, 1, mo, fmo)) {                   \
                return cur;                                                                 \
            }                                                                               \
        }                                                                                   \
    }

GLO_DEFINE_ATOMIC_BASE(u8, uint8_t)
GLO_DEFINE_ATOMIC_INT(i32, int32_t)
GLO_DEFINE_ATOMIC_INT(i64, int64_t)
GLO_DEFINE_ATOMIC_INT(u32, uint32_t)
GLO_DEFINE_ATOMIC_INT(u64, uint64_t)
GLO_DEFINE_ATOMIC_INT(usize, size_t)

void glo_intr_atomic_fence(int32_t ord) {
    switch (ord) {
        case 0: break;
        case 1: __atomic_thread_fence(__ATOMIC_ACQUIRE); break;
        case 2: __atomic_thread_fence(__ATOMIC_RELEASE); break;
        case 3: __atomic_thread_fence(__ATOMIC_ACQ_REL); break;
        default: __atomic_thread_fence(__ATOMIC_SEQ_CST); break;
    }
}

void glo_intr_compiler_fence(int32_t ord) {
    switch (ord) {
        case 0: break;
        case 1: __atomic_signal_fence(__ATOMIC_ACQUIRE); break;
        case 2: __atomic_signal_fence(__ATOMIC_RELEASE); break;
        case 3: __atomic_signal_fence(__ATOMIC_ACQ_REL); break;
        default: __atomic_signal_fence(__ATOMIC_SEQ_CST); break;
    }
}

/* ============================================================================
 * Volatile, Unaligned & Bulk Memory Ops (std::ptr / std::mem)
 * ============================================================================ */

#define GLO_DEFINE_VOLATILE(SUFFIX, T)                                     \
    T glo_intr_volatile_read_##SUFFIX(uintptr_t addr) {                    \
        return *(const volatile T *)addr;                                  \
    }                                                                      \
    void glo_intr_volatile_write_##SUFFIX(uintptr_t addr, T val) {         \
        *(volatile T *)addr = val;                                         \
    }

GLO_DEFINE_VOLATILE(u8, uint8_t)
GLO_DEFINE_VOLATILE(u16, uint16_t)
GLO_DEFINE_VOLATILE(u32, uint32_t)
GLO_DEFINE_VOLATILE(u64, uint64_t)
GLO_DEFINE_VOLATILE(i32, int32_t)
GLO_DEFINE_VOLATILE(i64, int64_t)
GLO_DEFINE_VOLATILE(usize, size_t)
GLO_DEFINE_VOLATILE(f32, float)
GLO_DEFINE_VOLATILE(f64, double)

void glo_intr_volatile_copy_in(uintptr_t dst_normal, uintptr_t src_volatile, size_t n) {
    if (n == 0) return;
    if (n == 8 && (src_volatile & 7u) == 0) {
        uint64_t v = *(const volatile uint64_t *)src_volatile;
        memcpy((void *)dst_normal, &v, 8);
        return;
    }
    if (n == 4 && (src_volatile & 3u) == 0) {
        uint32_t v = *(const volatile uint32_t *)src_volatile;
        memcpy((void *)dst_normal, &v, 4);
        return;
    }
    if (n == 2 && (src_volatile & 1u) == 0) {
        uint16_t v = *(const volatile uint16_t *)src_volatile;
        memcpy((void *)dst_normal, &v, 2);
        return;
    }
    uint8_t *dst = (uint8_t *)dst_normal;
    const volatile uint8_t *src = (const volatile uint8_t *)src_volatile;
    for (size_t i = 0; i < n; ++i) {
        dst[i] = src[i];
    }
}

void glo_intr_volatile_copy_out(uintptr_t dst_volatile, uintptr_t src_normal, size_t n) {
    if (n == 0) return;
    if (n == 8 && (dst_volatile & 7u) == 0) {
        uint64_t v;
        memcpy(&v, (const void *)src_normal, 8);
        *(volatile uint64_t *)dst_volatile = v;
        return;
    }
    if (n == 4 && (dst_volatile & 3u) == 0) {
        uint32_t v;
        memcpy(&v, (const void *)src_normal, 4);
        *(volatile uint32_t *)dst_volatile = v;
        return;
    }
    if (n == 2 && (dst_volatile & 1u) == 0) {
        uint16_t v;
        memcpy(&v, (const void *)src_normal, 2);
        *(volatile uint16_t *)dst_volatile = v;
        return;
    }
    volatile uint8_t *dst = (volatile uint8_t *)dst_volatile;
    const uint8_t *src = (const uint8_t *)src_normal;
    for (size_t i = 0; i < n; ++i) {
        dst[i] = src[i];
    }
}

#define GLO_DEFINE_UNALIGNED(SUFFIX, T)                                    \
    T glo_intr_read_unaligned_##SUFFIX(uintptr_t addr) {                   \
        T val;                                                             \
        memcpy(&val, (const void *)addr, sizeof(T));                       \
        return val;                                                        \
    }                                                                      \
    void glo_intr_write_unaligned_##SUFFIX(uintptr_t addr, T val) {        \
        memcpy((void *)addr, &val, sizeof(T));                             \
    }

GLO_DEFINE_UNALIGNED(u16, uint16_t)
GLO_DEFINE_UNALIGNED(u32, uint32_t)
GLO_DEFINE_UNALIGNED(u64, uint64_t)
GLO_DEFINE_UNALIGNED(i32, int32_t)
GLO_DEFINE_UNALIGNED(i64, int64_t)
GLO_DEFINE_UNALIGNED(f32, float)
GLO_DEFINE_UNALIGNED(f64, double)

void glo_intr_memcpy(uintptr_t dst, uintptr_t src, size_t bytes) {
    if (bytes > 0) {
        memcpy((void *)dst, (const void *)src, bytes);
    }
}

void glo_intr_memmove(uintptr_t dst, uintptr_t src, size_t bytes) {
    if (bytes > 0) {
        memmove((void *)dst, (const void *)src, bytes);
    }
}

void glo_intr_memset(uintptr_t dst, uint8_t val, size_t bytes) {
    if (bytes > 0) {
        memset((void *)dst, (int)val, bytes);
    }
}

int32_t glo_intr_memcmp(uintptr_t a, uintptr_t b, size_t bytes) {
    if (bytes == 0) return 0;
    int r = memcmp((const void *)a, (const void *)b, bytes);
    return (r < 0) ? -1 : ((r > 0) ? 1 : 0);
}

/* ============================================================================
 * Optimizer, Branch & Cache Prefetch Hints (std::hint)
 * ============================================================================ */

void glo_intr_spin_loop(void) {
#if defined(__x86_64__) || defined(__i386__)
    __asm__ __volatile__("pause" ::: "memory");
#elif defined(__aarch64__)
    __asm__ __volatile__("yield" ::: "memory");
#else
    __atomic_signal_fence(__ATOMIC_SEQ_CST);
#endif
}

void glo_intr_black_box_bytes(uintptr_t ptr, size_t len) {
    __asm__ __volatile__("" : "+r"(ptr) : "r"(len) : "memory");
}

int32_t glo_intr_likely(int32_t cond) {
    return __builtin_expect(cond != 0, 1) ? 1 : 0;
}

int32_t glo_intr_unlikely(int32_t cond) {
    return __builtin_expect(cond != 0, 0) ? 1 : 0;
}

void glo_intr_assume(int32_t cond) {
    if (!cond) {
        __builtin_unreachable();
    }
}

void glo_intr_unreachable(void) {
    __builtin_unreachable();
}

void glo_intr_prefetch_read(uintptr_t addr) {
    __builtin_prefetch((const void *)addr, 0, 3);
}

void glo_intr_prefetch_write(uintptr_t addr) {
    __builtin_prefetch((const void *)addr, 1, 3);
}

/* ============================================================================
 * Hardware Bit Manipulation & Wide Arithmetic (std::bits)
 * ============================================================================ */

uint32_t glo_intr_ctz_u32(uint32_t x) {
    return (x == 0u) ? 32u : (uint32_t)__builtin_ctz(x);
}

uint32_t glo_intr_ctz_u64(uint64_t x) {
    return (x == 0ULL) ? 64u : (uint32_t)__builtin_ctzll(x);
}

uint32_t glo_intr_clz_u32(uint32_t x) {
    return (x == 0u) ? 32u : (uint32_t)__builtin_clz(x);
}

uint32_t glo_intr_clz_u64(uint64_t x) {
    return (x == 0ULL) ? 64u : (uint32_t)__builtin_clzll(x);
}

uint32_t glo_intr_popcnt_u32(uint32_t x) {
    return (uint32_t)__builtin_popcount(x);
}

uint32_t glo_intr_popcnt_u64(uint64_t x) {
    return (uint32_t)__builtin_popcountll(x);
}

uint16_t glo_intr_bswap_u16(uint16_t x) {
    return __builtin_bswap16(x);
}

uint32_t glo_intr_bswap_u32(uint32_t x) {
    return __builtin_bswap32(x);
}

uint64_t glo_intr_bswap_u64(uint64_t x) {
    return __builtin_bswap64(x);
}

int32_t glo_intr_is_big_endian(void) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
    return 1;
#else
    return 0;
#endif
}

uint32_t glo_intr_rotl_u32(uint32_t x, uint32_t r) {
    uint32_t s = r & 31u;
    return (s == 0u) ? x : ((x << s) | (x >> (32u - s)));
}

uint32_t glo_intr_rotr_u32(uint32_t x, uint32_t r) {
    uint32_t s = r & 31u;
    return (s == 0u) ? x : ((x >> s) | (x << (32u - s)));
}

uint64_t glo_intr_rotl_u64(uint64_t x, uint32_t r) {
    uint32_t s = r & 63u;
    return (s == 0u) ? x : ((x << s) | (x >> (64u - s)));
}

uint64_t glo_intr_rotr_u64(uint64_t x, uint32_t r) {
    uint32_t s = r & 63u;
    return (s == 0u) ? x : ((x >> s) | (x << (64u - s)));
}

uint32_t glo_intr_bit_reverse_u32(uint32_t x) {
#if defined(__has_builtin)
#if __has_builtin(__builtin_bitreverse32)
    return __builtin_bitreverse32(x);
#endif
#endif
    x = ((x & 0x55555555u) << 1) | ((x >> 1) & 0x55555555u);
    x = ((x & 0x33333333u) << 2) | ((x >> 2) & 0x33333333u);
    x = ((x & 0x0F0F0F0Fu) << 4) | ((x >> 4) & 0x0F0F0F0Fu);
    x = ((x & 0x00FF00FFu) << 8) | ((x >> 8) & 0x00FF00FFu);
    return (x << 16) | (x >> 16);
}

uint64_t glo_intr_bit_reverse_u64(uint64_t x) {
#if defined(__has_builtin)
#if __has_builtin(__builtin_bitreverse64)
    return __builtin_bitreverse64(x);
#endif
#endif
    x = ((x & 0x5555555555555555ULL) << 1) | ((x >> 1) & 0x5555555555555555ULL);
    x = ((x & 0x3333333333333333ULL) << 2) | ((x >> 2) & 0x3333333333333333ULL);
    x = ((x & 0x0F0F0F0F0F0F0F0FULL) << 4) | ((x >> 4) & 0x0F0F0F0F0F0F0F0FULL);
    x = ((x & 0x00FF00FF00FF00FFULL) << 8) | ((x >> 8) & 0x00FF00FF00FF00FFULL);
    x = ((x & 0x0000FFFF0000FFFFULL) << 16) | ((x >> 16) & 0x0000FFFF0000FFFFULL);
    return (x << 32) | (x >> 32);
}

uint64_t glo_intr_widening_mul_u64(uint64_t a, uint64_t b, uintptr_t hi_out_ptr) {
    __uint128_t prod = (__uint128_t)a * (__uint128_t)b;
    *(uint64_t *)hi_out_ptr = (uint64_t)(prod >> 64);
    return (uint64_t)prod;
}

uint64_t glo_intr_carrying_add_u64(uint64_t a, uint64_t b, int32_t carry_in, uintptr_t carry_out_ptr) {
    __uint128_t sum = (__uint128_t)a + (__uint128_t)b + (uint64_t)(carry_in != 0 ? 1u : 0u);
    *(int32_t *)carry_out_ptr = (int32_t)(sum >> 64);
    return (uint64_t)sum;
}

uint64_t glo_intr_borrowing_sub_u64(uint64_t a, uint64_t b, int32_t borrow_in, uintptr_t borrow_out_ptr) {
    __uint128_t rhs = (__uint128_t)b + (uint64_t)(borrow_in != 0 ? 1u : 0u);
    *(int32_t *)borrow_out_ptr = ((__uint128_t)a < rhs) ? 1 : 0;
    return (uint64_t)((__uint128_t)a - rhs);
}

uint64_t glo_intr_saturating_add_u64(uint64_t a, uint64_t b) {
    uint64_t r;
    return __builtin_add_overflow(a, b, &r) ? UINT64_MAX : r;
}

uint64_t glo_intr_saturating_sub_u64(uint64_t a, uint64_t b) {
    return (a > b) ? (a - b) : 0ULL;
}

uint64_t glo_intr_next_power_of_two_u64(uint64_t x) {
    if (x <= 1ULL) return 1ULL;
    if (x > (1ULL << 63)) return 0ULL;
    return 1ULL << (64u - (uint32_t)__builtin_clzll(x - 1ULL));
}

/* Portable symbol address getter for per-thread TLS destructor (Linux, macOS, Android, Windows).
 * Declared weak on ELF/Mach-O so Stage 0 C99 bootstrap seeds (which predate `glo3_tls_dtor`)
 * link cleanly while Stage 1/2 builds resolve the strong definition in `mem.glorious`. */
#if defined(__GNUC__) && !defined(_WIN32)
extern void glo3_tls_dtor(void *p) __attribute__((weak));
#else
extern void glo3_tls_dtor(void *p);
#endif
void *glo3_addr_tls_dtor(void) {
    return (void *)&glo3_tls_dtor;
}
