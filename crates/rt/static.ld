/* The static executable's layout: one segment per permission, at fixed addresses, so that the linker fills in every address and
   nothing is left to relocate at start-up. Constants that hold addresses (.data.rel.ro, .got) are in the read-only segment.
   Not trusted: x86::rt_boot_x::check_boot reads the linked file. */
PHDRS { ro PT_LOAD FLAGS(4); rx PT_LOAD FLAGS(5); rw PT_LOAD FLAGS(6); stack PT_GNU_STACK FLAGS(6); }
SECTIONS {
    . = 0x200000;
    .rodata : { *(.rodata .rodata.*) *(.data.rel.ro .data.rel.ro.*) } :ro
    .got : { *(.got) *(.got.plt) } :ro
    . = ALIGN(4096);
    .text : { *(.text .text.*) } :rx
    . = ALIGN(4096);
    .data : { *(.data .data.*) } :rw
    .bss : { *(.bss .bss.*) *(COMMON) } :rw
    .symtab : { *(.symtab) }
    .strtab : { *(.strtab) }
    .shstrtab : { *(.shstrtab) }
    /DISCARD/ : { *(.eh_frame .eh_frame_hdr .gcc_except_table* .comment .note.*) }
}
