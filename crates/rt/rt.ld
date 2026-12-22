/* The ends of the relocation table and of the RELRO region for _start (start.s); x86::rt_sys checks both against the ELF headers. */
SECTIONS { __rela_lo = ADDR(.rela.dyn); __rela_hi = ADDR(.rela.dyn) + SIZEOF(.rela.dyn); } INSERT AFTER .rela.dyn;
SECTIONS { __relro_lo = ADDR(.data.rel.ro); __relro_hi = ADDR(.got) + SIZEOF(.got); } INSERT AFTER .got;
