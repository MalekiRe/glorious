// Low-level x86-64 System V assembly helpers for the Glorious native runtime:
//   - glo3_switch / glo3_fiber_start: raw fiber stack switching
//   - glo3_rt_data / glo3_rt_state: zero-initialized .bss global runtime state
//   - tiny indirect C-function-pointer call thunks & symbol address getters

.intel_syntax noprefix

.bss
.balign 64
glo3_rt_data:
    .zero 4096

.text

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
.type glo3_fiber_start, @function
glo3_fiber_start:
    pop rdi
    call glo3_fiber_main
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
// Tail-calls adapt(code, env, a0, a1, a2, a3, a4, unwound_ptr):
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

// Symbol address getters so Glorious code can pass function pointers to
// sigaction, pthread_create, mmap trampolines, and task descriptors.
.globl glo3_addr_fiber_start
glo3_addr_fiber_start:
    lea rax, [rip + glo3_fiber_start]
    ret

.globl glo3_addr_start_thread
glo3_addr_start_thread:
    lea rax, [rip + glo3_start_thread_entry]
    ret

.globl glo3_addr_overflowed
glo3_addr_overflowed:
    lea rax, [rip + glo3_overflowed]
    ret

.globl glo3_addr_called_back
glo3_addr_called_back:
    lea rax, [rip + glo3_called_back]
    ret

.globl glo3_addr_os_thread_entry
glo3_addr_os_thread_entry:
    lea rax, [rip + glo3_os_thread_entry]
    ret

.globl glo3_addr_pool_worker
glo3_addr_pool_worker:
    lea rax, [rip + glo3_pool_worker]
    ret

.globl glo3_addr_run_cold
glo3_addr_run_cold:
    lea rax, [rip + glo3_run_cold]
    ret

.globl glo3_addr_run_scoped
glo3_addr_run_scoped:
    lea rax, [rip + glo3_run_scoped]
    ret

.globl glo3_addr_run_join
glo3_addr_run_join:
    lea rax, [rip + glo3_run_join]
    ret

.section .note.GNU-stack,"",@progbits
