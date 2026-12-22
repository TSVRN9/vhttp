# The executable's own instruction sequences (docs/x86/runtime.md §3), AT&T syntax. Not trusted: `x86::mem::check_mem`,
# `x86::alloc::check_alloc` and `x86::rt_sys::check_sys` compare the linked image with the bytes their proofs run, 15 bytes of
# INT3 after each routine included. A change here fails that check.

    .section .text.rt, "ax", @progbits

# void *memcpy(void *d, const void *s, size_t n), and memmove: x86::mem_code::cpy_code
    .balign 16
    .globl memcpy
    .type memcpy, @function
memcpy:
    .globl memmove
    .type memmove, @function
memmove:
    .byte 0x48, 0x89, 0xf8                             # mov %rdi,%rax
    .byte 0x48, 0x89, 0xf9                             # mov %rdi,%rcx
    .byte 0x48, 0x29, 0xf1                             # sub %rsi,%rcx
    .byte 0x48, 0x39, 0xd1                             # cmp %rdx,%rcx
    .byte 0x72, 0x33                                   # jb 0x41
    .byte 0x48, 0x83, 0xfa, 0x10                       # cmp $0x10,%rdx
    .byte 0x72, 0x14                                   # jb 0x28
    .byte 0x0f, 0x10, 0x06                             # movups (%rsi),%xmm0
    .byte 0x0f, 0x11, 0x07                             # movups %xmm0,(%rdi)
    .byte 0x48, 0x83, 0xc6, 0x10                       # add $0x10,%rsi
    .byte 0x48, 0x83, 0xc7, 0x10                       # add $0x10,%rdi
    .byte 0x48, 0x83, 0xea, 0x10                       # sub $0x10,%rdx
    .byte 0xeb, 0xe6                                   # jmp 0xe
    .byte 0x48, 0x85, 0xd2                             # test %rdx,%rdx
    .byte 0x74, 0x13                                   # je 0x40
    .byte 0x0f, 0xb6, 0x0e                             # movzbl (%rsi),%ecx
    .byte 0x88, 0x0f                                   # mov %cl,(%rdi)
    .byte 0x48, 0x83, 0xc6, 0x01                       # add $0x1,%rsi
    .byte 0x48, 0x83, 0xc7, 0x01                       # add $0x1,%rdi
    .byte 0x48, 0x83, 0xea, 0x01                       # sub $0x1,%rdx
    .byte 0xeb, 0xe8                                   # jmp 0x28
    .byte 0xc3                                         # ret
    .byte 0x48, 0x01, 0xd6                             # add %rdx,%rsi
    .byte 0x48, 0x01, 0xd7                             # add %rdx,%rdi
    .byte 0x48, 0x83, 0xfa, 0x10                       # cmp $0x10,%rdx
    .byte 0x72, 0x14                                   # jb 0x61
    .byte 0x48, 0x83, 0xee, 0x10                       # sub $0x10,%rsi
    .byte 0x48, 0x83, 0xef, 0x10                       # sub $0x10,%rdi
    .byte 0x0f, 0x10, 0x06                             # movups (%rsi),%xmm0
    .byte 0x0f, 0x11, 0x07                             # movups %xmm0,(%rdi)
    .byte 0x48, 0x83, 0xea, 0x10                       # sub $0x10,%rdx
    .byte 0xeb, 0xe6                                   # jmp 0x47
    .byte 0x48, 0x85, 0xd2                             # test %rdx,%rdx
    .byte 0x74, 0xda                                   # je 0x40
    .byte 0x48, 0x83, 0xee, 0x01                       # sub $0x1,%rsi
    .byte 0x48, 0x83, 0xef, 0x01                       # sub $0x1,%rdi
    .byte 0x0f, 0xb6, 0x0e                             # movzbl (%rsi),%ecx
    .byte 0x88, 0x0f                                   # mov %cl,(%rdi)
    .byte 0x48, 0x83, 0xea, 0x01                       # sub $0x1,%rdx
    .byte 0xeb, 0xe8                                   # jmp 0x61
    .size memcpy, . - memcpy
    .size memmove, . - memmove
    .fill 15, 1, 0xcc

# void *memset(void *d, int c, size_t n): x86::mem_code::set_code
    .balign 16
    .globl memset
    .type memset, @function
memset:
    .byte 0x48, 0x89, 0xf8                             # mov %rdi,%rax
    .byte 0x40, 0x0f, 0xb6, 0xf6                       # movzbl %sil,%esi
    .byte 0x48, 0xb9, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01 # movabs $0x101010101010101,%rcx
    .byte 0x48, 0x0f, 0xaf, 0xf1                       # imul %rcx,%rsi
    .byte 0x48, 0x83, 0xfa, 0x08                       # cmp $0x8,%rdx
    .byte 0x72, 0x0d                                   # jb 0x28
    .byte 0x48, 0x89, 0x37                             # mov %rsi,(%rdi)
    .byte 0x48, 0x83, 0xc7, 0x08                       # add $0x8,%rdi
    .byte 0x48, 0x83, 0xea, 0x08                       # sub $0x8,%rdx
    .byte 0xeb, 0xed                                   # jmp 0x15
    .byte 0x48, 0x85, 0xd2                             # test %rdx,%rdx
    .byte 0x74, 0x0d                                   # je 0x3a
    .byte 0x40, 0x88, 0x37                             # mov %sil,(%rdi)
    .byte 0x48, 0x83, 0xc7, 0x01                       # add $0x1,%rdi
    .byte 0x48, 0x83, 0xea, 0x01                       # sub $0x1,%rdx
    .byte 0xeb, 0xee                                   # jmp 0x28
    .byte 0xc3                                         # ret
    .size memset, . - memset
    .fill 15, 1, 0xcc

# int bcmp(const void *a, const void *b, size_t n): x86::mem_code::cmp_code
    .balign 16
    .globl bcmp
    .type bcmp, @function
bcmp:
    .byte 0x31, 0xc0                                   # xor %eax,%eax
    .byte 0x48, 0x83, 0xfa, 0x08                       # cmp $0x8,%rdx
    .byte 0x72, 0x17                                   # jb 0x1f
    .byte 0x48, 0x8b, 0x0e                             # mov (%rsi),%rcx
    .byte 0x48, 0x33, 0x0f                             # xor (%rdi),%rcx
    .byte 0x48, 0x09, 0xc8                             # or %rcx,%rax
    .byte 0x48, 0x83, 0xc6, 0x08                       # add $0x8,%rsi
    .byte 0x48, 0x83, 0xc7, 0x08                       # add $0x8,%rdi
    .byte 0x48, 0x83, 0xea, 0x08                       # sub $0x8,%rdx
    .byte 0xeb, 0xe3                                   # jmp 0x2
    .byte 0x48, 0x85, 0xd2                             # test %rdx,%rdx
    .byte 0x74, 0x1b                                   # je 0x3f
    .byte 0x0f, 0xb6, 0x0e                             # movzbl (%rsi),%ecx
    .byte 0x44, 0x0f, 0xb6, 0x07                       # movzbl (%rdi),%r8d
    .byte 0x4c, 0x31, 0xc1                             # xor %r8,%rcx
    .byte 0x48, 0x09, 0xc8                             # or %rcx,%rax
    .byte 0x48, 0x83, 0xc6, 0x01                       # add $0x1,%rsi
    .byte 0x48, 0x83, 0xc7, 0x01                       # add $0x1,%rdi
    .byte 0x48, 0x83, 0xea, 0x01                       # sub $0x1,%rdx
    .byte 0xeb, 0xe0                                   # jmp 0x1f
    .byte 0x48, 0x85, 0xc0                             # test %rax,%rax
    .byte 0x0f, 0x95, 0xc0                             # setne %al
    .byte 0x0f, 0xb6, 0xc0                             # movzbl %al,%eax
    .byte 0xc3                                         # ret
    .size bcmp, . - bcmp
    .fill 15, 1, 0xcc
