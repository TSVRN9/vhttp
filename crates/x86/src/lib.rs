//! A formal x86-64 model and the checker that carries MIR-level proofs to the shipped executable (docs/x86/design.md).
//! `isa`, `state`, `leak`, `prim`, `decode`, `grp_*`, `step`, `sys`, `elf` and `abi` are specification: the CPU, the
//! kernel, the loaded image and the ABI as the claim reads them. `mem` holds our own `memcpy`, `memmove`, `memset` and
//! `bcmp`. `refine` and `eff` state the claim and `tv` checks it. The bodies marked with the stub marker are open tasks
//! (docs/x86/tasks.md); each spec stub refuses, so nothing can be concluded through one.
#![allow(unused_braces, unused_imports, unused_variables)]
#[cfg(not(target_pointer_width = "64"))]
compile_error!("x86 requires a 64-bit pointer width (it reads x86-64 executables)");
pub mod isa;
pub mod state;
pub mod leak;
pub mod xstate;
pub mod xops;
pub mod prim;
pub mod prim_ops;
pub mod grp_alu;
pub mod grp_mov;
pub mod grp_ctl;
pub mod grp_shift;
pub mod grp_shift_val;
pub mod grp_arith;
pub mod grp_arith_val;
pub mod grp_flag;
pub mod grp_sse;
pub mod grp_sse_val;
pub mod grp_sse_dec;
pub mod grp_sse_lane;
pub mod grp_str;
pub mod grp_atomic;
pub mod decode;
pub mod sys;
pub mod step;
pub mod elf;
pub mod elf_read;
pub mod abi;
pub mod abi_val;
pub mod abi_pass;
pub mod abi_wit;
pub mod asm;
pub mod mem;
pub mod mem_cmp;
pub mod mem_code;
pub mod mem_cpy;
pub mod mem_img;
pub mod mem_run;
pub mod mem_set;
pub mod mem_tr;
pub mod alloc;
pub mod alloc_rep;
pub mod alloc_run;
pub mod alloc_wit;
pub mod alloc_heap;
#[cfg(verus_keep_ghost)]
pub mod contract;
#[cfg(verus_keep_ghost)]
pub mod contract_row;
#[cfg(verus_keep_ghost)]
pub mod contract_int;
pub mod refine;
pub mod rt_code;
pub mod rt_run;
pub mod rt_call;
pub mod rt_call_wit;
pub mod rt_boot;
pub mod rt_boot_x;
pub mod rt_more;
pub mod rt_sys;
pub mod eff;
pub mod tv;
pub mod tv_bits;
pub mod tv_cut;
pub mod tv_leak;
pub mod tv_mir;
pub mod tv_entry;
pub mod tv_entry_sat;
pub mod tv_entry_sig;
pub mod tv_fun;
pub mod tv_mt;
pub mod tv_mx;
pub mod tv_mir_val;
pub mod tv_seg;
pub mod tv_step;
pub mod tv_step_alu;
pub mod tv_step_base;
pub mod tv_step_cc;
pub mod tv_step_ctl;
pub mod tv_step_flags;
pub mod tv_step_mov;
pub mod tv_step_opnd;
pub mod tv_step_rg;
pub mod tv_step_rot;
pub mod tv_step_un;
pub mod tv_sym;
pub mod tv_term;
pub mod tv_mir_int;
pub mod tv_mir_rv;
pub mod tv_mir_term;
