//! The machine code of the runtime's routines (`crates/rt/src/rt.s`) and what each of its instructions decodes to, as
//! `mem_code` has the byte routines'. No assembler is trusted: `alloc::check_alloc` and `rt_sys::check_sys` compare the linked
//! image with these bytes.
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
use vstd::prelude::*;

verus! {

/// `[r + d]`.
pub open spec fn mdd(r: Gpr, d: i64) -> Opnd { Opnd::Mem(Mem { base: Some(r), index: None, scale: 1, disp: d, rip: false }) }

/// `rt_alloc` (rdi the records, rsi the size, rdx the alignment): the class, then the last freed block, else the next unused
/// one, else 0.
pub open spec fn alloc_code() -> Seq<u8> {
    seq![
        0x48, 0x83, 0xee, 0x01, 0x48, 0x83, 0xea, 0x01, 0x48, 0x09, 0xd6, 0x48, 0x83, 0xce, 0x0f, 0x48,
        0x0f, 0xbd, 0xce, 0x48, 0xc1, 0xe1, 0x06, 0x48, 0x01, 0xcf, 0x48, 0x8b, 0x0f, 0x48, 0x8b, 0x57,
        0x08, 0x48, 0x39, 0xd1, 0x74, 0x0b, 0x48, 0x83, 0xe9, 0x08, 0x48, 0x8b, 0x01, 0x48, 0x89, 0x0f,
        0xc3, 0x48, 0x8b, 0x47, 0x10, 0x48, 0x8b, 0x4f, 0x18, 0x48, 0x39, 0xc8, 0x74, 0x0c, 0x48, 0x8b,
        0x4f, 0x20, 0x48, 0x01, 0xc1, 0x48, 0x89, 0x4f, 0x10, 0xc3, 0x31, 0xc0, 0xc3, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ]
}

pub fn alloc_code_x() -> (r: [u8; 92])
    ensures r@ == alloc_code(),
{
    let r: [u8; 92] = [
        0x48, 0x83, 0xee, 0x01, 0x48, 0x83, 0xea, 0x01, 0x48, 0x09, 0xd6, 0x48, 0x83, 0xce, 0x0f, 0x48,
        0x0f, 0xbd, 0xce, 0x48, 0xc1, 0xe1, 0x06, 0x48, 0x01, 0xcf, 0x48, 0x8b, 0x0f, 0x48, 0x8b, 0x57,
        0x08, 0x48, 0x39, 0xd1, 0x74, 0x0b, 0x48, 0x83, 0xe9, 0x08, 0x48, 0x8b, 0x01, 0x48, 0x89, 0x0f,
        0xc3, 0x48, 0x8b, 0x47, 0x10, 0x48, 0x8b, 0x4f, 0x18, 0x48, 0x39, 0xc8, 0x74, 0x0c, 0x48, 0x8b,
        0x4f, 0x20, 0x48, 0x01, 0xc1, 0x48, 0x89, 0x4f, 0x10, 0xc3, 0x31, 0xc0, 0xc3, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ];
    assert(r@ =~= alloc_code());
    r
}

/// The instruction at offset `o` of `alloc_code`, targets relative, and its length.
pub open spec fn alloc_i(o: int) -> (Instr, nat) {
    if o == 0x0 { (alu(Alu::Sub, rg(Gpr::Rsi), Opnd::Imm(0x1)), 4) }
    else if o == 0x4 { (alu(Alu::Sub, rg(Gpr::Rdx), Opnd::Imm(0x1)), 4) }
    else if o == 0x8 { (alu(Alu::Or, rg(Gpr::Rsi), rg(Gpr::Rdx)), 3) }
    else if o == 0xb { (alu(Alu::Or, rg(Gpr::Rsi), Opnd::Imm(0xf)), 4) }
    else if o == 0xf { (Instr::Scan { op: ScanOp::Bsr, w: Width::W8, dst: Gpr::Rcx, src: rg(Gpr::Rsi) }, 4) }
    else if o == 0x13 { (Instr::Sh { op: Shift::Shl, w: Width::W8, dst: rg(Gpr::Rcx), count: Count::Imm(6) }, 4) }
    else if o == 0x17 { (alu(Alu::Add, rg(Gpr::Rdi), rg(Gpr::Rcx)), 3) }
    else if o == 0x1a { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rcx), src: md(Gpr::Rdi) }, 3) }
    else if o == 0x1d { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rdx), src: mdd(Gpr::Rdi, 0x8) }, 4) }
    else if o == 0x21 { (alu(Alu::Cmp, rg(Gpr::Rcx), rg(Gpr::Rdx)), 3) }
    else if o == 0x24 { (Instr::Jcc { c: Cond::E, t: 0xb }, 2) }
    else if o == 0x26 { (alu(Alu::Sub, rg(Gpr::Rcx), Opnd::Imm(0x8)), 4) }
    else if o == 0x2a { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rax), src: md(Gpr::Rcx) }, 3) }
    else if o == 0x2d { (Instr::Mov { w: Width::W8, dst: md(Gpr::Rdi), src: rg(Gpr::Rcx) }, 3) }
    else if o == 0x30 { (Instr::Ret, 1) }
    else if o == 0x31 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rax), src: mdd(Gpr::Rdi, 0x10) }, 4) }
    else if o == 0x35 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rcx), src: mdd(Gpr::Rdi, 0x18) }, 4) }
    else if o == 0x39 { (alu(Alu::Cmp, rg(Gpr::Rax), rg(Gpr::Rcx)), 3) }
    else if o == 0x3c { (Instr::Jcc { c: Cond::E, t: 0xc }, 2) }
    else if o == 0x3e { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rcx), src: mdd(Gpr::Rdi, 0x20) }, 4) }
    else if o == 0x42 { (alu(Alu::Add, rg(Gpr::Rcx), rg(Gpr::Rax)), 3) }
    else if o == 0x45 { (Instr::Mov { w: Width::W8, dst: mdd(Gpr::Rdi, 0x10), src: rg(Gpr::Rcx) }, 4) }
    else if o == 0x49 { (Instr::Ret, 1) }
    else if o == 0x4a { (Instr::Alu { op: Alu::Xor, w: Width::W4, dst: rg(Gpr::Rax), src: rg(Gpr::Rax) }, 2) }
    else if o == 0x4c { (Instr::Ret, 1) }
    else { (Instr::Ud2, 0) }
}

#[verifier::spinoff_prover]
pub proof fn alloc_dec(o: int)
    requires alloc_i(o).1 != 0,
    ensures dec0(at15(alloc_code(), o)) == Some(alloc_i(o)), 0 <= o && o + 15 <= alloc_code().len(), alloc_code().len() == 92,
{
    assert(alloc_code().len() == 92) by (compute_only);
    if o == 0x0 { assert(dec0(at15(alloc_code(), 0x0)) == Some(alloc_i(0x0))) by (compute_only); }
    if o == 0x4 { assert(dec0(at15(alloc_code(), 0x4)) == Some(alloc_i(0x4))) by (compute_only); }
    if o == 0x8 { assert(dec0(at15(alloc_code(), 0x8)) == Some(alloc_i(0x8))) by (compute_only); }
    if o == 0xb { assert(dec0(at15(alloc_code(), 0xb)) == Some(alloc_i(0xb))) by (compute_only); }
    if o == 0xf { assert(dec0(at15(alloc_code(), 0xf)) == Some(alloc_i(0xf))) by (compute_only); }
    if o == 0x13 { assert(dec0(at15(alloc_code(), 0x13)) == Some(alloc_i(0x13))) by (compute_only); }
    if o == 0x17 { assert(dec0(at15(alloc_code(), 0x17)) == Some(alloc_i(0x17))) by (compute_only); }
    if o == 0x1a { assert(dec0(at15(alloc_code(), 0x1a)) == Some(alloc_i(0x1a))) by (compute_only); }
    if o == 0x1d { assert(dec0(at15(alloc_code(), 0x1d)) == Some(alloc_i(0x1d))) by (compute_only); }
    if o == 0x21 { assert(dec0(at15(alloc_code(), 0x21)) == Some(alloc_i(0x21))) by (compute_only); }
    if o == 0x24 { assert(dec0(at15(alloc_code(), 0x24)) == Some(alloc_i(0x24))) by (compute_only); }
    if o == 0x26 { assert(dec0(at15(alloc_code(), 0x26)) == Some(alloc_i(0x26))) by (compute_only); }
    if o == 0x2a { assert(dec0(at15(alloc_code(), 0x2a)) == Some(alloc_i(0x2a))) by (compute_only); }
    if o == 0x2d { assert(dec0(at15(alloc_code(), 0x2d)) == Some(alloc_i(0x2d))) by (compute_only); }
    if o == 0x30 { assert(dec0(at15(alloc_code(), 0x30)) == Some(alloc_i(0x30))) by (compute_only); }
    if o == 0x31 { assert(dec0(at15(alloc_code(), 0x31)) == Some(alloc_i(0x31))) by (compute_only); }
    if o == 0x35 { assert(dec0(at15(alloc_code(), 0x35)) == Some(alloc_i(0x35))) by (compute_only); }
    if o == 0x39 { assert(dec0(at15(alloc_code(), 0x39)) == Some(alloc_i(0x39))) by (compute_only); }
    if o == 0x3c { assert(dec0(at15(alloc_code(), 0x3c)) == Some(alloc_i(0x3c))) by (compute_only); }
    if o == 0x3e { assert(dec0(at15(alloc_code(), 0x3e)) == Some(alloc_i(0x3e))) by (compute_only); }
    if o == 0x42 { assert(dec0(at15(alloc_code(), 0x42)) == Some(alloc_i(0x42))) by (compute_only); }
    if o == 0x45 { assert(dec0(at15(alloc_code(), 0x45)) == Some(alloc_i(0x45))) by (compute_only); }
    if o == 0x49 { assert(dec0(at15(alloc_code(), 0x49)) == Some(alloc_i(0x49))) by (compute_only); }
    if o == 0x4a { assert(dec0(at15(alloc_code(), 0x4a)) == Some(alloc_i(0x4a))) by (compute_only); }
    if o == 0x4c { assert(dec0(at15(alloc_code(), 0x4c)) == Some(alloc_i(0x4c))) by (compute_only); }
}

/// `rt_free` (rdi the records, rsi the address, rdx the size, rcx the alignment): the class, then the address onto its stack.
pub open spec fn free_code() -> Seq<u8> {
    seq![
        0x48, 0x83, 0xea, 0x01, 0x48, 0x83, 0xe9, 0x01, 0x48, 0x09, 0xca, 0x48, 0x83, 0xca, 0x0f, 0x48,
        0x0f, 0xbd, 0xca, 0x48, 0xc1, 0xe1, 0x06, 0x48, 0x01, 0xcf, 0x48, 0x8b, 0x0f, 0x48, 0x89, 0x31,
        0x48, 0x83, 0xc1, 0x08, 0x48, 0x89, 0x0f, 0xc3, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ]
}

pub fn free_code_x() -> (r: [u8; 55])
    ensures r@ == free_code(),
{
    let r: [u8; 55] = [
        0x48, 0x83, 0xea, 0x01, 0x48, 0x83, 0xe9, 0x01, 0x48, 0x09, 0xca, 0x48, 0x83, 0xca, 0x0f, 0x48,
        0x0f, 0xbd, 0xca, 0x48, 0xc1, 0xe1, 0x06, 0x48, 0x01, 0xcf, 0x48, 0x8b, 0x0f, 0x48, 0x89, 0x31,
        0x48, 0x83, 0xc1, 0x08, 0x48, 0x89, 0x0f, 0xc3, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ];
    assert(r@ =~= free_code());
    r
}

/// The instruction at offset `o` of `free_code`, targets relative, and its length.
pub open spec fn free_i(o: int) -> (Instr, nat) {
    if o == 0x0 { (alu(Alu::Sub, rg(Gpr::Rdx), Opnd::Imm(0x1)), 4) }
    else if o == 0x4 { (alu(Alu::Sub, rg(Gpr::Rcx), Opnd::Imm(0x1)), 4) }
    else if o == 0x8 { (alu(Alu::Or, rg(Gpr::Rdx), rg(Gpr::Rcx)), 3) }
    else if o == 0xb { (alu(Alu::Or, rg(Gpr::Rdx), Opnd::Imm(0xf)), 4) }
    else if o == 0xf { (Instr::Scan { op: ScanOp::Bsr, w: Width::W8, dst: Gpr::Rcx, src: rg(Gpr::Rdx) }, 4) }
    else if o == 0x13 { (Instr::Sh { op: Shift::Shl, w: Width::W8, dst: rg(Gpr::Rcx), count: Count::Imm(6) }, 4) }
    else if o == 0x17 { (alu(Alu::Add, rg(Gpr::Rdi), rg(Gpr::Rcx)), 3) }
    else if o == 0x1a { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rcx), src: md(Gpr::Rdi) }, 3) }
    else if o == 0x1d { (Instr::Mov { w: Width::W8, dst: md(Gpr::Rcx), src: rg(Gpr::Rsi) }, 3) }
    else if o == 0x20 { (alu(Alu::Add, rg(Gpr::Rcx), Opnd::Imm(0x8)), 4) }
    else if o == 0x24 { (Instr::Mov { w: Width::W8, dst: md(Gpr::Rdi), src: rg(Gpr::Rcx) }, 3) }
    else if o == 0x27 { (Instr::Ret, 1) }
    else { (Instr::Ud2, 0) }
}

#[verifier::spinoff_prover]
pub proof fn free_dec(o: int)
    requires free_i(o).1 != 0,
    ensures dec0(at15(free_code(), o)) == Some(free_i(o)), 0 <= o && o + 15 <= free_code().len(), free_code().len() == 55,
{
    assert(free_code().len() == 55) by (compute_only);
    if o == 0x0 { assert(dec0(at15(free_code(), 0x0)) == Some(free_i(0x0))) by (compute_only); }
    if o == 0x4 { assert(dec0(at15(free_code(), 0x4)) == Some(free_i(0x4))) by (compute_only); }
    if o == 0x8 { assert(dec0(at15(free_code(), 0x8)) == Some(free_i(0x8))) by (compute_only); }
    if o == 0xb { assert(dec0(at15(free_code(), 0xb)) == Some(free_i(0xb))) by (compute_only); }
    if o == 0xf { assert(dec0(at15(free_code(), 0xf)) == Some(free_i(0xf))) by (compute_only); }
    if o == 0x13 { assert(dec0(at15(free_code(), 0x13)) == Some(free_i(0x13))) by (compute_only); }
    if o == 0x17 { assert(dec0(at15(free_code(), 0x17)) == Some(free_i(0x17))) by (compute_only); }
    if o == 0x1a { assert(dec0(at15(free_code(), 0x1a)) == Some(free_i(0x1a))) by (compute_only); }
    if o == 0x1d { assert(dec0(at15(free_code(), 0x1d)) == Some(free_i(0x1d))) by (compute_only); }
    if o == 0x20 { assert(dec0(at15(free_code(), 0x20)) == Some(free_i(0x20))) by (compute_only); }
    if o == 0x24 { assert(dec0(at15(free_code(), 0x24)) == Some(free_i(0x24))) by (compute_only); }
    if o == 0x27 { assert(dec0(at15(free_code(), 0x27)) == Some(free_i(0x27))) by (compute_only); }
}

/// `rt_sys6` (the number, then six arguments): the C argument registers into the kernel's, SYSCALL, RET.
pub open spec fn sys6_code() -> Seq<u8> {
    seq![
        0x48, 0x89, 0xf8, 0x48, 0x89, 0xf7, 0x48, 0x89, 0xd6, 0x48, 0x89, 0xca, 0x4d, 0x89, 0xc2, 0x4d,
        0x89, 0xc8, 0x4c, 0x8b, 0x4c, 0x24, 0x08, 0x0f, 0x05, 0xc3, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ]
}

pub fn sys6_code_x() -> (r: [u8; 41])
    ensures r@ == sys6_code(),
{
    let r: [u8; 41] = [
        0x48, 0x89, 0xf8, 0x48, 0x89, 0xf7, 0x48, 0x89, 0xd6, 0x48, 0x89, 0xca, 0x4d, 0x89, 0xc2, 0x4d,
        0x89, 0xc8, 0x4c, 0x8b, 0x4c, 0x24, 0x08, 0x0f, 0x05, 0xc3, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ];
    assert(r@ =~= sys6_code());
    r
}

/// The instruction at offset `o` of `sys6_code`, targets relative, and its length.
pub open spec fn sys6_i(o: int) -> (Instr, nat) {
    if o == 0x0 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rax), src: rg(Gpr::Rdi) }, 3) }
    else if o == 0x3 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rdi), src: rg(Gpr::Rsi) }, 3) }
    else if o == 0x6 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rsi), src: rg(Gpr::Rdx) }, 3) }
    else if o == 0x9 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rdx), src: rg(Gpr::Rcx) }, 3) }
    else if o == 0xc { (Instr::Mov { w: Width::W8, dst: rg(Gpr::R10), src: rg(Gpr::R8) }, 3) }
    else if o == 0xf { (Instr::Mov { w: Width::W8, dst: rg(Gpr::R8), src: rg(Gpr::R9) }, 3) }
    else if o == 0x12 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::R9), src: mdd(Gpr::Rsp, 0x8) }, 5) }
    else if o == 0x17 { (Instr::Syscall, 2) }
    else if o == 0x19 { (Instr::Ret, 1) }
    else { (Instr::Ud2, 0) }
}

#[verifier::spinoff_prover]
pub proof fn sys6_dec(o: int)
    requires sys6_i(o).1 != 0,
    ensures dec0(at15(sys6_code(), o)) == Some(sys6_i(o)), 0 <= o && o + 15 <= sys6_code().len(), sys6_code().len() == 41,
{
    assert(sys6_code().len() == 41) by (compute_only);
    if o == 0x0 { assert(dec0(at15(sys6_code(), 0x0)) == Some(sys6_i(0x0))) by (compute_only); }
    if o == 0x3 { assert(dec0(at15(sys6_code(), 0x3)) == Some(sys6_i(0x3))) by (compute_only); }
    if o == 0x6 { assert(dec0(at15(sys6_code(), 0x6)) == Some(sys6_i(0x6))) by (compute_only); }
    if o == 0x9 { assert(dec0(at15(sys6_code(), 0x9)) == Some(sys6_i(0x9))) by (compute_only); }
    if o == 0xc { assert(dec0(at15(sys6_code(), 0xc)) == Some(sys6_i(0xc))) by (compute_only); }
    if o == 0xf { assert(dec0(at15(sys6_code(), 0xf)) == Some(sys6_i(0xf))) by (compute_only); }
    if o == 0x12 { assert(dec0(at15(sys6_code(), 0x12)) == Some(sys6_i(0x12))) by (compute_only); }
    if o == 0x17 { assert(dec0(at15(sys6_code(), 0x17)) == Some(sys6_i(0x17))) by (compute_only); }
    if o == 0x19 { assert(dec0(at15(sys6_code(), 0x19)) == Some(sys6_i(0x19))) by (compute_only); }
}

/// `rt_exit` (edi the code): exit_group, then UD2.
pub open spec fn exit_code() -> Seq<u8> {
    seq![
        0xb8, 0xe7, 0x00, 0x00, 0x00, 0x0f, 0x05, 0x0f, 0x0b, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ]
}

pub fn exit_code_x() -> (r: [u8; 24])
    ensures r@ == exit_code(),
{
    let r: [u8; 24] = [
        0xb8, 0xe7, 0x00, 0x00, 0x00, 0x0f, 0x05, 0x0f, 0x0b, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ];
    assert(r@ =~= exit_code());
    r
}

/// The instruction at offset `o` of `exit_code`, targets relative, and its length.
pub open spec fn exit_i(o: int) -> (Instr, nat) {
    if o == 0x0 { (Instr::Mov { w: Width::W4, dst: rg(Gpr::Rax), src: Opnd::Imm(0xe7) }, 5) }
    else if o == 0x5 { (Instr::Syscall, 2) }
    else if o == 0x7 { (Instr::Ud2, 2) }
    else { (Instr::Ud2, 0) }
}

#[verifier::spinoff_prover]
pub proof fn exit_dec(o: int)
    requires exit_i(o).1 != 0,
    ensures dec0(at15(exit_code(), o)) == Some(exit_i(o)), 0 <= o && o + 15 <= exit_code().len(), exit_code().len() == 24,
{
    assert(exit_code().len() == 24) by (compute_only);
    if o == 0x0 { assert(dec0(at15(exit_code(), 0x0)) == Some(exit_i(0x0))) by (compute_only); }
    if o == 0x5 { assert(dec0(at15(exit_code(), 0x5)) == Some(exit_i(0x5))) by (compute_only); }
    if o == 0x7 { assert(dec0(at15(exit_code(), 0x7)) == Some(exit_i(0x7))) by (compute_only); }
}

/// `rt_reloc` (rdi the base, `[rsi, rdx)` the table): `base + addend` to `base + offset` for each entry of 24 bytes.
pub open spec fn reloc_code() -> Seq<u8> {
    seq![
        0x48, 0x39, 0xd6, 0x74, 0x16, 0x48, 0x8b, 0x06, 0x48, 0x8b, 0x4e, 0x10, 0x48, 0x01, 0xf8, 0x48,
        0x01, 0xf9, 0x48, 0x89, 0x08, 0x48, 0x83, 0xc6, 0x18, 0xeb, 0xe5, 0xc3, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ]
}

pub fn reloc_code_x() -> (r: [u8; 43])
    ensures r@ == reloc_code(),
{
    let r: [u8; 43] = [
        0x48, 0x39, 0xd6, 0x74, 0x16, 0x48, 0x8b, 0x06, 0x48, 0x8b, 0x4e, 0x10, 0x48, 0x01, 0xf8, 0x48,
        0x01, 0xf9, 0x48, 0x89, 0x08, 0x48, 0x83, 0xc6, 0x18, 0xeb, 0xe5, 0xc3, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ];
    assert(r@ =~= reloc_code());
    r
}

/// The instruction at offset `o` of `reloc_code`, targets relative, and its length.
pub open spec fn reloc_i(o: int) -> (Instr, nat) {
    if o == 0x0 { (alu(Alu::Cmp, rg(Gpr::Rsi), rg(Gpr::Rdx)), 3) }
    else if o == 0x3 { (Instr::Jcc { c: Cond::E, t: 0x16 }, 2) }
    else if o == 0x5 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rax), src: md(Gpr::Rsi) }, 3) }
    else if o == 0x8 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rcx), src: mdd(Gpr::Rsi, 0x10) }, 4) }
    else if o == 0xc { (alu(Alu::Add, rg(Gpr::Rax), rg(Gpr::Rdi)), 3) }
    else if o == 0xf { (alu(Alu::Add, rg(Gpr::Rcx), rg(Gpr::Rdi)), 3) }
    else if o == 0x12 { (Instr::Mov { w: Width::W8, dst: md(Gpr::Rax), src: rg(Gpr::Rcx) }, 3) }
    else if o == 0x15 { (alu(Alu::Add, rg(Gpr::Rsi), Opnd::Imm(0x18)), 4) }
    else if o == 0x19 { (Instr::Jmp { t: Target::Direct(0xffffffffffffffe5) }, 2) }
    else if o == 0x1b { (Instr::Ret, 1) }
    else { (Instr::Ud2, 0) }
}

#[verifier::spinoff_prover]
pub proof fn reloc_dec(o: int)
    requires reloc_i(o).1 != 0,
    ensures dec0(at15(reloc_code(), o)) == Some(reloc_i(o)), 0 <= o && o + 15 <= reloc_code().len(), reloc_code().len() == 43,
{
    assert(reloc_code().len() == 43) by (compute_only);
    if o == 0x0 { assert(dec0(at15(reloc_code(), 0x0)) == Some(reloc_i(0x0))) by (compute_only); }
    if o == 0x3 { assert(dec0(at15(reloc_code(), 0x3)) == Some(reloc_i(0x3))) by (compute_only); }
    if o == 0x5 { assert(dec0(at15(reloc_code(), 0x5)) == Some(reloc_i(0x5))) by (compute_only); }
    if o == 0x8 { assert(dec0(at15(reloc_code(), 0x8)) == Some(reloc_i(0x8))) by (compute_only); }
    if o == 0xc { assert(dec0(at15(reloc_code(), 0xc)) == Some(reloc_i(0xc))) by (compute_only); }
    if o == 0xf { assert(dec0(at15(reloc_code(), 0xf)) == Some(reloc_i(0xf))) by (compute_only); }
    if o == 0x12 { assert(dec0(at15(reloc_code(), 0x12)) == Some(reloc_i(0x12))) by (compute_only); }
    if o == 0x15 { assert(dec0(at15(reloc_code(), 0x15)) == Some(reloc_i(0x15))) by (compute_only); }
    if o == 0x19 { assert(dec0(at15(reloc_code(), 0x19)) == Some(reloc_i(0x19))) by (compute_only); }
    if o == 0x1b { assert(dec0(at15(reloc_code(), 0x1b)) == Some(reloc_i(0x1b))) by (compute_only); }
}

} // verus!
