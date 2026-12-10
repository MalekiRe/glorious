// Low-level assembly helpers for the Glorious native runtime (x86-64 & AArch64,
// Linux glibc & Android Bionic):
//   - glo3_switch / glo3_fiber_start: raw fiber stack switching
//   - glo3_rt_data / glo3_rt_state: zero-initialized .bss global runtime state
//   - tiny indirect C-function-pointer call thunks & symbol address getters
//   - portable platform helpers (futex syscall #, sysconf, sigaction, callback trampoline, Android errno shim)

.bss
.balign 64
glo3_rt_data:
    .zero 4096

.text

#if defined(__x86_64__)
.intel_syntax noprefix

.globl glo3_rt_state
.type glo3_rt_state, @function
glo3_rt_state:
    lea rax, [rip + glo3_rt_data]
    ret

// void glo3_switch(void **save, void *to)
.globl glo3_switch
.type glo3_switch, @function
glo3_switch:
    push rbp
    push rbx
    push r12
    push r13
    push r14
    push r15
    lea rax, [rip + .Lswitch_ret]
    push rax
    mov [rdi], rsp
    mov rsp, rsi
    pop rax
    jmp rax
.Lswitch_ret:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

// Entry trampoline for a freshly created fiber stack (pop Fiber* into rdi).
.globl glo3_fiber_start
.hidden glo3_fiber_start
.type glo3_fiber_start, @function
glo3_fiber_start:
    pop rdi
#if defined(__PIC__) || defined(__PIE__)
    call glo3_fiber_main@PLT
#else
    call glo3_fiber_main
#endif
    ud2

// Entry trampoline for main-thread large stack (pop ctx* into rdi).
.globl glo3_main_start
.hidden glo3_main_start
.type glo3_main_start, @function
glo3_main_start:
    pop rdi
#if defined(__PIC__) || defined(__PIE__)
    call glo3_main_run@PLT
#else
    call glo3_main_run
#endif
    ud2

// Indirect C function pointer calls from Glorious runtime code:
// void glo3_call_void0(void (*fn)(void))
.globl glo3_call_void0
.type glo3_call_void0, @function
glo3_call_void0:
    jmp rdi

// void glo3_call_void1(void (*fn)(void*), void *a0)
.globl glo3_call_void1
.type glo3_call_void1, @function
glo3_call_void1:
    mov rax, rdi
    mov rdi, rsi
    jmp rax

// void *glo3_call_ptr0(void *(*fn)(void))
.globl glo3_call_ptr0
.type glo3_call_ptr0, @function
glo3_call_ptr0:
    jmp rdi

// u64 glo3_call_adapt(adapt, code, env, a0, a1, a2, a3, a4, unwound_ptr)
// On entry: rdi=adapt, rsi=code, rdx=env, rcx=a0, r8=a1, r9=a2,
//           [rsp+8]=a3, [rsp+16]=a4, [rsp+24]=unwound_ptr
// Calls adapt(code, env, a0, a1, a2, a3, a4, unwound_ptr):
//           rdi=code, rsi=env, rdx=a0, rcx=a1, r8=a2, r9=a3,
//           [rsp+8]=a4, [rsp+16]=unwound_ptr
.globl glo3_call_adapt
.type glo3_call_adapt, @function
glo3_call_adapt:
    mov rax, rdi
    mov rdi, rsi
    mov rsi, rdx
    mov rdx, rcx
    mov rcx, r8
    mov r8, r9
    mov r9, [rsp + 8]
    mov r10, [rsp + 16]
    mov r11, [rsp + 24]
    sub rsp, 24
    mov [rsp], r10
    mov [rsp + 8], r11
    call rax
    add rsp, 24
    ret

// Symbol address getters (PIC-safe for both executables and Android shared libs).
.globl glo3_addr_fiber_start
.type glo3_addr_fiber_start, @function
glo3_addr_fiber_start:
    lea rax, [rip + glo3_fiber_start]
    ret

.globl glo3_addr_main_start
.type glo3_addr_main_start, @function
glo3_addr_main_start:
    lea rax, [rip + glo3_main_start]
    ret

#if defined(__PIC__) || defined(__PIE__)
#define GLO3_LOAD_EXT(sym) mov rax, qword ptr [rip + sym@GOTPCREL]
#else
#define GLO3_LOAD_EXT(sym) lea rax, [rip + sym]
#endif

.globl glo3_addr_start_thread
.type glo3_addr_start_thread, @function
glo3_addr_start_thread:
    GLO3_LOAD_EXT(glo3_start_thread_entry)
    ret

.globl glo3_addr_overflowed
.type glo3_addr_overflowed, @function
glo3_addr_overflowed:
    GLO3_LOAD_EXT(glo3_overflowed)
    ret

.globl glo3_addr_called_back
.type glo3_addr_called_back, @function
glo3_addr_called_back:
    GLO3_LOAD_EXT(glo3_called_back)
    ret

.globl glo3_addr_os_thread_entry
.type glo3_addr_os_thread_entry, @function
glo3_addr_os_thread_entry:
    GLO3_LOAD_EXT(glo3_os_thread_entry)
    ret

.globl glo3_addr_pool_worker
.type glo3_addr_pool_worker, @function
glo3_addr_pool_worker:
    GLO3_LOAD_EXT(glo3_pool_worker)
    ret

.globl glo3_addr_run_cold
.type glo3_addr_run_cold, @function
glo3_addr_run_cold:
    GLO3_LOAD_EXT(glo3_run_cold)
    ret

.globl glo3_addr_run_scoped
.type glo3_addr_run_scoped, @function
glo3_addr_run_scoped:
    GLO3_LOAD_EXT(glo3_run_scoped)
    ret

.globl glo3_addr_run_join
.type glo3_addr_run_join, @function
glo3_addr_run_join:
    GLO3_LOAD_EXT(glo3_run_join)
    ret

// Portable platform constants & helpers
.globl glo3_sys_futex
.type glo3_sys_futex, @function
glo3_sys_futex:
    mov eax, 202
    ret

.globl glo3_sc_nprocessors_onln
.type glo3_sc_nprocessors_onln, @function
glo3_sc_nprocessors_onln:
#if defined(__ANDROID__)
    mov eax, 97
#else
    mov eax, 84
#endif
    ret

.globl glo3_default_thread_stack
.type glo3_default_thread_stack, @function
glo3_default_thread_stack:
#if defined(__ANDROID__)
    mov eax, 8388608
#else
    mov eax, 1073741824
#endif
    ret

.globl glo3_default_fiber_stack
.type glo3_default_fiber_stack, @function
glo3_default_fiber_stack:
#if defined(__ANDROID__)
    mov eax, 8388608
#else
    mov eax, 268435456
#endif
    ret

// void glo3_sigaction_set(void *act, void *handler, i64 flags)
.globl glo3_sigaction_set
.type glo3_sigaction_set, @function
glo3_sigaction_set:
#if defined(__ANDROID__)
    // Android Bionic 64-bit struct sigaction: sa_flags at 0, sa_handler at 8
    mov dword ptr [rdi], edx
    mov qword ptr [rdi + 8], rsi
#else
    // Linux glibc x86-64 struct sigaction: sa_handler at 0, sa_flags at 136
    mov qword ptr [rdi], rsi
    mov qword ptr [rdi + 136], rdx
#endif
    ret

// void glo3_write_cb_trampoline(void *page, void *ctx, void *target)
.globl glo3_write_cb_trampoline
.type glo3_write_cb_trampoline, @function
glo3_write_cb_trampoline:
    lea rcx, [rip + .Lcb_x86_head]
    mov rax, qword ptr [rcx]
    mov qword ptr [rdi], rax
    mov rax, qword ptr [rcx + 8]
    mov qword ptr [rdi + 8], rax
    mov al, byte ptr [rcx + 16]
    mov byte ptr [rdi + 16], al
    mov qword ptr [rdi + 17], rsi
    mov word ptr [rdi + 25], 0xB848
    mov qword ptr [rdi + 27], rdx
    mov word ptr [rdi + 35], 0xE0FF
    ret

.section .rodata
.Lcb_x86_head:
    // mov r9, r8; mov r8, rcx; mov rcx, rdx; mov rdx, rsi; mov rsi, rdi; movabs rdi, imm64
    .byte 0x4D, 0x89, 0xC1, 0x49, 0x89, 0xC8, 0x48, 0x89, 0xD1
    .byte 0x48, 0x89, 0xF2, 0x48, 0x89, 0xFE, 0x48, 0xBF
.text

#if defined(__ANDROID__)
// Android Bionic uses `__errno()` instead of glibc's `__errno_location()`.
// Providing `__errno_location` here transparently supports runtime and stdlib.
.globl __errno_location
.type __errno_location, @function
__errno_location:
    jmp __errno@PLT
#endif

#elif defined(__aarch64__)

.globl glo3_rt_state
.type glo3_rt_state, @function
glo3_rt_state:
    adrp x0, glo3_rt_data
    add  x0, x0, :lo12:glo3_rt_data
    ret

// void glo3_switch(void **save, void *to)
// Saves AAPCS64 callee-saved x19-x30 and d8-d15 plus resume PC in a 176-byte
// 16-byte-aligned stack frame. On entry to a fresh fiber, `to` points to
// `[glo3_fiber_start, Fiber*, 0, 0]` (16-byte aligned).
.globl glo3_switch
.type glo3_switch, @function
glo3_switch:
    sub  sp, sp, #176
    adr  x2, .Lswitch_ret
    stp  x2,  xzr, [sp, #0]
    stp  x19, x20, [sp, #16]
    stp  x21, x22, [sp, #32]
    stp  x23, x24, [sp, #48]
    stp  x25, x26, [sp, #64]
    stp  x27, x28, [sp, #80]
    stp  x29, x30, [sp, #96]
    stp  d8,  d9,  [sp, #112]
    stp  d10, d11, [sp, #128]
    stp  d12, d13, [sp, #144]
    stp  d14, d15, [sp, #160]
    mov  x2, sp
    str  x2, [x0]
    mov  sp, x1
    ldr  x2, [sp, #0]
    br   x2
.Lswitch_ret:
    ldp  x19, x20, [sp, #16]
    ldp  x21, x22, [sp, #32]
    ldp  x23, x24, [sp, #48]
    ldp  x25, x26, [sp, #64]
    ldp  x27, x28, [sp, #80]
    ldp  x29, x30, [sp, #96]
    ldp  d8,  d9,  [sp, #112]
    ldp  d10, d11, [sp, #128]
    ldp  d12, d13, [sp, #144]
    ldp  d14, d15, [sp, #160]
    add  sp, sp, #176
    ret

// Entry trampoline for a freshly created fiber stack.
// On entry: sp points to `[glo3_fiber_start, Fiber*, 0, 0]` (16-byte aligned).
.globl glo3_fiber_start
.hidden glo3_fiber_start
.type glo3_fiber_start, @function
glo3_fiber_start:
    ldr  x0, [sp, #8]
    add  sp, sp, #16
    mov  x29, #0
    bl   glo3_fiber_main
    brk  #1

.globl glo3_main_start
.hidden glo3_main_start
.type glo3_main_start, @function
glo3_main_start:
    ldr  x0, [sp, #8]
    add  sp, sp, #16
    mov  x29, #0
    bl   glo3_main_run
    brk  #1

// Indirect C function pointer calls from Glorious runtime code:
.globl glo3_call_void0
.type glo3_call_void0, @function
glo3_call_void0:
    br   x0

.globl glo3_call_void1
.type glo3_call_void1, @function
glo3_call_void1:
    mov  x2, x0
    mov  x0, x1
    br   x2

.globl glo3_call_ptr0
.type glo3_call_ptr0, @function
glo3_call_ptr0:
    br   x0

// u64 glo3_call_adapt(adapt, code, env, a0, a1, a2, a3, a4, unwound_ptr)
// AAPCS64 entry: x0=adapt, x1=code, x2=env, x3=a0, x4=a1, x5=a2, x6=a3, x7=a4, [sp]=unwound_ptr
// Tail-calls adapt(code, env, a0, a1, a2, a3, a4, unwound_ptr) in x0..x7!
.globl glo3_call_adapt
.type glo3_call_adapt, @function
glo3_call_adapt:
    mov  x9, x0
    mov  x0, x1
    mov  x1, x2
    mov  x2, x3
    mov  x3, x4
    mov  x4, x5
    mov  x5, x6
    mov  x6, x7
    ldr  x7, [sp, #0]
    br   x9

// Symbol address getters (PIC/GOT-safe for Android PIE & shared libraries).
.globl glo3_addr_fiber_start
.type glo3_addr_fiber_start, @function
glo3_addr_fiber_start:
    adrp x0, glo3_fiber_start
    add  x0, x0, :lo12:glo3_fiber_start
    ret

.globl glo3_addr_main_start
.type glo3_addr_main_start, @function
glo3_addr_main_start:
    adrp x0, glo3_main_start
    add  x0, x0, :lo12:glo3_main_start
    ret

#define GLO3_A64_EXT(name, sym) \
.globl name; \
.type name, @function; \
name: \
    adrp x0, :got:sym; \
    ldr  x0, [x0, :got_lo12:sym]; \
    ret

GLO3_A64_EXT(glo3_addr_start_thread, glo3_start_thread_entry)
GLO3_A64_EXT(glo3_addr_overflowed, glo3_overflowed)
GLO3_A64_EXT(glo3_addr_called_back, glo3_called_back)
GLO3_A64_EXT(glo3_addr_os_thread_entry, glo3_os_thread_entry)
GLO3_A64_EXT(glo3_addr_pool_worker, glo3_pool_worker)
GLO3_A64_EXT(glo3_addr_run_cold, glo3_run_cold)
GLO3_A64_EXT(glo3_addr_run_scoped, glo3_run_scoped)
GLO3_A64_EXT(glo3_addr_run_join, glo3_run_join)

// Portable platform constants & helpers
.globl glo3_sys_futex
.type glo3_sys_futex, @function
glo3_sys_futex:
    mov  x0, #98
    ret

.globl glo3_sc_nprocessors_onln
.type glo3_sc_nprocessors_onln, @function
glo3_sc_nprocessors_onln:
#if defined(__ANDROID__)
    mov  w0, #97
#else
    mov  w0, #84
#endif
    ret

.globl glo3_default_thread_stack
.type glo3_default_thread_stack, @function
glo3_default_thread_stack:
#if defined(__ANDROID__)
    movz x0, #0x0080, lsl #16
#else
    movz x0, #0x4000, lsl #16
#endif
    ret

.globl glo3_default_fiber_stack
.type glo3_default_fiber_stack, @function
glo3_default_fiber_stack:
#if defined(__ANDROID__)
    movz x0, #0x0080, lsl #16
#else
    movz x0, #0x1000, lsl #16
#endif
    ret

// void glo3_sigaction_set(void *act, void *handler, i64 flags)
.globl glo3_sigaction_set
.type glo3_sigaction_set, @function
glo3_sigaction_set:
#if defined(__ANDROID__)
    str  w2, [x0, #0]
    str  x1, [x0, #8]
#else
    str  x1, [x0, #0]
    str  x2, [x0, #136]
#endif
    ret

// void glo3_write_cb_trampoline(void *page, void *ctx, void *target)
// Copies the 32-byte AArch64 callback thunk template, writes (ctx, target) at
// +32 / +40, and flushes I-cache via __clear_cache(page, page + 48).
.globl glo3_write_cb_trampoline
.type glo3_write_cb_trampoline, @function
glo3_write_cb_trampoline:
    stp  x29, x30, [sp, #-16]!
    mov  x29, sp
    adrp x3, .Lcb_a64_tpl
    add  x3, x3, :lo12:.Lcb_a64_tpl
    ldp  x4, x5, [x3, #0]
    stp  x4, x5, [x0, #0]
    ldp  x4, x5, [x3, #16]
    stp  x4, x5, [x0, #16]
    stp  x1, x2, [x0, #32]
    add  x1, x0, #48
    bl   __clear_cache
    ldp  x29, x30, [sp], #16
    ret

.section .rodata
.balign 8
.Lcb_a64_tpl:
    mov  x5, x4
    mov  x4, x3
    mov  x3, x2
    mov  x2, x1
    mov  x1, x0
    ldr  x0,  .Lcb_a64_tpl + 32
    ldr  x16, .Lcb_a64_tpl + 40
    br   x16
.text

#if defined(__ANDROID__)
.globl __errno_location
.type __errno_location, @function
__errno_location:
    b    __errno
#endif

#else
#error "Unsupported architecture for runtime/switch.S (expected x86_64 or aarch64)"
#endif

.section .note.GNU-stack,"",@progbits
