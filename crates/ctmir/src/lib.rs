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
pub mod taint_lb;
pub mod taint_nr;
pub mod taint_ni;
pub mod taint_ind;
pub mod taint_er;
pub mod taint_lp;
pub mod taint_lk;
pub mod shape;
pub mod cover;
pub mod declass;
// `decode_crate` is functional, last for the same reason
pub mod schema_fun;
// fuel monotonicity of `sem`, last for the same reason
pub mod fuel;
pub mod total;
// ct-front's decisions, last for the same reason
pub mod claim_text;
pub mod claim;
pub mod front;
// which `Stuck`s are UB, last for the same reason
pub mod ub;
pub mod typed;
pub mod typed_loc;
pub mod typed_x;
pub mod guard;
pub mod guard_x;
pub mod fmain;
pub mod budget_cover;
pub mod cost_ctl;
// `sem`'s view of box contents, last for the same reason
pub mod swap;
pub mod unbox;
pub mod boxes;
pub mod names;
// the forwarder check, last for the same reason
pub mod entry;
pub mod fwd;
pub mod fwd_sym;
pub mod fwd_x;
pub mod fwd_run;
