//! Verified MIR front end of the constant-time checker (Phase 8c). `json` reads the dump bytes,
//! with `print` (serde_json's compact writer as a spec) tying each parsed value to rustc's output.
//! `mir` mirrors the rustc_public types the dump holds, and `schema` decodes a parsed dump into
//! them against `decode_*`, serde's derive conventions as a spec.
#![allow(unused_braces)]
// The proofs hold for any width; what they are about (P-MIR, the binary audit) is 64-bit.
#[cfg(not(target_pointer_width = "64"))]
compile_error!("ctmir requires a 64-bit pointer width (it reads x86-64 MIR dumps, P-MIR's model)");
pub mod eval;
pub mod eval_const;
pub mod eval_run;
pub mod eval_tab;
pub mod interp_arith;
pub mod interp_val;
pub mod json;
pub mod json_inj;
pub mod look;
pub mod lower;
pub mod lower_const;
pub mod lower_fn;
pub mod lower_term;
pub mod mir;
pub mod pipeline;
pub mod policy;
pub mod rel;
pub mod schema;
pub mod sem;
pub mod sem_sanity;
pub mod sem_subset;
pub mod sim;
pub mod sim_call;
pub mod sim_exec;
pub mod sim_const;
pub mod sim_entry;
pub mod sim_op;
pub mod sim_rv;
pub mod sim_run;
pub mod sim_stmt;
pub mod text;
pub mod vectors;
// E9 (Task 16, FD-6), last: a module added before the others reorders every query's declarations
pub mod e9;
pub mod e9_check;
pub mod e9_cong;
pub mod e9_cong_mir;
pub mod e9_cong_run;
pub mod e9_lex;
pub mod e9_rec;
pub mod e9_run;
pub mod e9_view;
pub mod e9_feat;
// the secret-reach check (docs/rca/2026-12-07-ct-scope-unlisted-reach.md), last for the same reason
pub mod sem_heap;
pub mod taint;
pub mod taint_x;
pub mod taint_run;
pub mod taint_flow;
pub mod taint_len;
pub mod taint_lw;
pub mod taint_org;
pub mod taint_kind;
pub mod taint_kx;
pub mod taint_acc;
pub mod taint_ax;
pub mod taint_heap;
pub mod taint_vd;
pub mod shape;
pub mod declass;
#[cfg(verus_keep_ghost)]
pub mod contract;
#[cfg(verus_keep_ghost)]
pub mod contract_repr;
#[cfg(verus_keep_ghost)]
pub mod contract_sem;
#[cfg(verus_keep_ghost)]
pub mod contract_int;
pub mod sem_eff;
pub mod sem_eff_ty;
pub mod sem_eff_ev;
pub mod sem_eff_keep;
pub mod sem_eff_leaf;
pub mod sem_eff_same;
pub mod sem_eff_strict;
pub mod sem_eff_sys;
pub mod sem_eff_run;
pub mod sem_eff_val;
pub mod sem_eff_agree;
pub mod sem_eff_agree_b;
pub mod sem_eff_agree_r;
pub mod sem_eff_agree_n;
pub mod sem_eff_agree_p;
pub mod sem_eff_agree_v;
pub mod sem_eff_agree_f;
pub mod sem_eff_agree_d;
pub mod sem_eff_agree_j;
pub mod sem_eff_agree_c;
pub mod sem_eff_ok;
pub mod sem_eff_okx;
pub mod sem_eff_nest;
pub mod sem_eff_okp;
pub mod sem_eff_okr;
pub mod sem_eff_agree_i;
pub mod sem_eff_agree_o;
pub mod sem_eff_agree_e;
pub mod sem_eff_agree_g;
pub mod sem_eff_agree_s;
pub mod sem_eff_agree_k;
pub mod sem_eff_agree_w;
pub mod sem_eff_agree_z;
pub mod sem_eff_agree_t;
pub mod sem_eff_agree_u;
pub mod sem_eff_agree_m;
pub mod sem_eff_agree_h;
pub mod sem_eff_agree_q;
pub mod sem_eff_agree_l;
pub mod sem_eff_agree_y;
pub mod sem_eff_agree_x;
pub mod sem_eff_oks;
pub mod sem_eff_xb;
pub mod sem_eff_xm;
pub mod sem_eff_xt;
pub mod sem_eff_xe;
pub mod sem_eff_xv;
pub mod sem_eff_xs;
pub mod sem_eff_xl;
pub mod sem_eff_xr;
// two runs' bytes, last for the same reason
pub mod leak_val;
pub mod leak_mem;
pub mod leak_ev;
pub mod leak_rv;
pub mod leak_rval;
pub mod leak_leaf;
pub mod leak_sys;
pub mod leak_leaves;
pub mod leak_stm;
pub mod leak_call;
pub mod leak_term;
pub mod sem_leak;
pub mod leak_step;
pub mod leak_ob;
pub mod leak_ni;
pub mod leak_ct;
pub mod leak_cv;
pub mod leak_cm;
pub mod leak_ca;
pub mod leak_cp;
pub mod leak_cr;
