# The allocator's entry points, the system-call wrappers and the relocation loop; what mem.s's head says holds here too.

    .section .text.rt, "ax", @progbits

# u64 rt_alloc(records, size, align): 0 when the class is exhausted. x86::alloc_code::alloc_code
    .balign 16
    .globl rt_alloc
    .type rt_alloc, @function
rt_alloc:
    sub $1,%rsi
    sub $1,%rdx
    or %rdx,%rsi
    or $15,%rsi
    bsr %rsi,%rcx
    shl $6,%rcx
    add %rcx,%rdi
    mov (%rdi),%rcx
    mov 8(%rdi),%rdx
    cmp %rdx,%rcx
    je 1f
    sub $8,%rcx
    mov (%rcx),%rax
    mov %rcx,(%rdi)
    ret
1: mov 16(%rdi),%rax
    mov 24(%rdi),%rcx
    cmp %rcx,%rax
    je 2f
    mov 32(%rdi),%rcx
    add %rax,%rcx
    mov %rcx,16(%rdi)
    ret
2: xor %eax,%eax
    ret
    .size rt_alloc, . - rt_alloc
    .fill 15, 1, 0xcc

# void rt_free(records, ptr, size, align). x86::alloc_code::free_code
    .balign 16
    .globl rt_free
    .type rt_free, @function
rt_free:
    sub $1,%rdx
    sub $1,%rcx
    or %rcx,%rdx
    or $15,%rdx
    bsr %rdx,%rcx
    shl $6,%rcx
    add %rcx,%rdi
    mov (%rdi),%rcx
    mov %rsi,(%rcx)
    add $8,%rcx
    mov %rcx,(%rdi)
    ret
    .size rt_free, . - rt_free
    .fill 15, 1, 0xcc

# i64 rt_sys6(number, a0, .., a5), not for exit_group. x86::rt_sys::sys6_code
    .balign 16
    .globl rt_sys6
    .type rt_sys6, @function
rt_sys6:
    mov %rdi,%rax
    mov %rsi,%rdi
    mov %rdx,%rsi
    mov %rcx,%rdx
    mov %r8,%r10
    mov %r9,%r8
    mov 8(%rsp),%r9
    syscall
    ret
    .size rt_sys6, . - rt_sys6
    .fill 15, 1, 0xcc

# rt_exit(code): exit_group, then a faulting instruction, since the model lets a run go on past the call. x86::rt_sys::exit_code
    .balign 16
    .globl rt_exit
    .type rt_exit, @function
rt_exit:
    mov $231,%eax
    syscall
    ud2
    .size rt_exit, . - rt_exit
    .fill 15, 1, 0xcc

# void rt_reloc(base, lo, hi): applies the RELATIVE relocations of the table [lo, hi). x86::rt_sys::reloc_code
    .balign 16
    .globl rt_reloc
    .type rt_reloc, @function
rt_reloc:
.Lreloc:
    cmp %rdx,%rsi
    je 3f
    mov (%rsi),%rax
    mov 16(%rsi),%rcx
    add %rdi,%rax
    add %rdi,%rcx
    mov %rcx,(%rax)
    add $24,%rsi
    jmp .Lreloc
3: ret
    .size rt_reloc, . - rt_reloc
    .fill 15, 1, 0xcc
