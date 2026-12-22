# What mem.s's head says holds here too.

    .section .text.rt, "ax", @progbits

# The entry point. Asks for the constant-time mode, reads it back (0 also where the control does not exist: both
# instructions are NOPs there) and calls rt_start(records, mode). What the kernel leaves at rsp is not read.
    .balign 16
    .globl _start
    .type _start, @function
_start:
    lea rt_recs(%rip), %rdi
    .byte 0xf3, 0x0f, 0x1e, 0xfc                     # setdoitm
    xor %eax, %eax
    .byte 0xf3, 0x48, 0x0f, 0x1e, 0xf0               # rddoitm %rax
    mov %rax, %rsi
    call rt_start
    ud2
    .size _start, . - _start
    .fill 15, 1, 0xcc
