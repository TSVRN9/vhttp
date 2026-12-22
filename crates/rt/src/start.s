# What mem.s's head says holds here too.

    .section .text.rt, "ax", @progbits

# The entry point. The kernel leaves argc, argv and the environment at rsp. Relocates the image, makes the relocated
# constants read-only, asks for the constant-time mode and reads it back (0 also where the control does not exist: both
# instructions are NOPs there), and calls rt_start(stack, mode).
    .balign 16
    .globl _start
    .type _start, @function
_start:
    mov %rsp, %rbx
    lea __ehdr_start(%rip), %rdi
    lea __rela_lo(%rip), %rsi
    lea __rela_hi(%rip), %rdx
    call rt_reloc
    lea __relro_lo(%rip), %rdi
    lea __relro_hi(%rip), %rsi
    mov %rdi, %rax
    and $4095, %rax
    sub %rax, %rdi
    sub %rdi, %rsi
    mov $1, %edx
    mov $10, %eax
    syscall
    test %rax, %rax
    jne .Lfail
    .byte 0xf3, 0x0f, 0x1e, 0xfc                     # setdoitm
    xor %eax, %eax
    .byte 0xf3, 0x48, 0x0f, 0x1e, 0xf0               # rddoitm %rax
    mov %rbx, %rdi
    mov %rax, %rsi
    call rt_start
    ud2
.Lfail:
    ud2
    .size _start, . - _start
    .fill 15, 1, 0xcc
