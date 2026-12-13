//! CT-ASM: the verified constant-time checker over the shipped machine code (docs/design/ct-asm.md). It reads the
//! linked ELF executable, the MIR dump and the CT manifests, and its pipeline's ensures (`pipeline::asm_report_sound`)
//! states, per manifest root, lockstep equality of the leakage traces of two runs that agree on the root's public
//! inputs (`theorem::ct_asm`). Interface stage (CT-ASM phase 1): the types and the statement are fixed; every
//! placeholder body is marked `SC-STUB: sc-ct-asm` and makes the pipeline's `Ok` unreachable, never the theorem
//! vacuous (`theorem::ct_asm` demands no fault, `pipeline::root_ok` a satisfiable entry).
#![allow(unused_braces)]
// the SC-STUB bodies ignore their parameters until the plan's tasks fill them (sc-ct-asm)
#![allow(unused_variables)]
#[cfg(not(target_pointer_width = "64"))]
compile_error!("ctasm requires a 64-bit pointer width (it reads x86-64 executables)");
pub mod isa;
pub mod elf;
pub mod elf_v0;
pub mod decode;
pub mod decode_core;
pub mod decode_help;
pub mod decode_shift;
pub mod decode_arith;
pub mod decode_flag;
pub mod decode_str;
pub mod decode_sse;
pub mod decode_ops;
pub mod decode_alu;
pub mod decode_fam;
pub mod decode_mov;
pub mod decode_ctl;
pub mod sem;
pub mod sem_core;
pub mod sem_alu;
pub mod sem_mov;
pub mod sem_ctl;
pub mod sem_shift;
pub mod sem_arith;
pub mod sem_flag;
pub mod sem_sse;
pub mod sem_str;
pub mod sem_data;
pub mod doit;
pub mod seed;
pub mod seed_abi;
pub mod seed_core;
pub mod seed_wit;
pub mod taint;
pub mod taint_ops;
pub mod theorem;
pub mod judge;
pub mod judge_mem;
pub mod judge_post;
pub mod judge_ctl;
pub mod judge_sse;
pub mod judge_wit;
pub mod judge_x;
pub mod sound;
pub mod sound_lane;
pub mod sound_entry;
pub mod sound_bytes;
pub mod sound_val;
pub mod sound_acc;
pub mod sound_rd;
pub mod sound_wr;
pub mod sound_opnd;
pub mod sound_sse_lane;
pub mod sound_sse_mem;
pub mod sound_sse_op;
pub mod sound_sse_cp;
pub mod sound_sse_rep;
pub mod sound_sse_str;
pub mod sound_saf_gen;
pub mod sound_saf_sh;
pub mod sound_saf_shd;
pub mod sound_saf_math;
pub mod sound_saf_unarith;
pub mod sound_saf_notbsw;
pub mod sound_saf_un;
pub mod sound_saf_mul;
pub mod sound_saf_imul;
pub mod sound_saf_cc;
pub mod sound_saf_bitm;
pub mod sound_saf_bit;
pub mod sound_saf_core;
pub mod sound_sh_ar_fl;
pub mod sound_thm;
pub mod sound_alu_mov_dec;
pub mod sound_alu_mov_val;
pub mod sound_alu_mov;
pub mod sound_ctl;
pub mod sound_ctl_ref;
pub mod post_xv;
pub mod post_xm;
pub mod post_x;
pub mod post_alu_mov_x;
pub mod post_ctl_x;
pub mod refine_ctl_x;
pub mod v0_path_x;
pub mod post_sh_saf_x;
pub mod post_ar_saf_x;
pub mod post_bit_saf_x;
pub mod post_sh_ar_fl_x;
pub mod post_sse_str_x;
pub mod mask_ss_x;
pub mod rep_ss_x;
pub mod infer;
pub mod infer_call;
pub mod pipeline;
pub mod pipeline_x;
