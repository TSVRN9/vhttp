//! The machine code of the byte routines (`mem`) and what each of its instructions decodes to. The bytes are ours, so
//! no assembler or compiler is trusted: the proof in `mem_*` runs them through `step::run`. Each routine ends in 15 bytes
//! of INT3 padding, so that the 15 bytes the fetch of any of its instructions looks at are known.
use crate::decode::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::prim::*;
use vstd::prelude::*;

verus! {

/// `memcpy` and `memmove`: forwards unless the destination starts inside the source, 16 bytes at a time, then single
/// bytes.
pub open spec fn cpy_code() -> Seq<u8> {
    seq![
        0x48, 0x89, 0xf8, 0x48, 0x89, 0xf9, 0x48, 0x29, 0xf1, 0x48, 0x39, 0xd1, 0x72, 0x33, 0x48, 0x83,
        0xfa, 0x10, 0x72, 0x14, 0x0f, 0x10, 0x06, 0x0f, 0x11, 0x07, 0x48, 0x83, 0xc6, 0x10, 0x48, 0x83,
        0xc7, 0x10, 0x48, 0x83, 0xea, 0x10, 0xeb, 0xe6, 0x48, 0x85, 0xd2, 0x74, 0x13, 0x0f, 0xb6, 0x0e,
        0x88, 0x0f, 0x48, 0x83, 0xc6, 0x01, 0x48, 0x83, 0xc7, 0x01, 0x48, 0x83, 0xea, 0x01, 0xeb, 0xe8,
        0xc3, 0x48, 0x01, 0xd6, 0x48, 0x01, 0xd7, 0x48, 0x83, 0xfa, 0x10, 0x72, 0x14, 0x48, 0x83, 0xee,
        0x10, 0x48, 0x83, 0xef, 0x10, 0x0f, 0x10, 0x06, 0x0f, 0x11, 0x07, 0x48, 0x83, 0xea, 0x10, 0xeb,
        0xe6, 0x48, 0x85, 0xd2, 0x74, 0xda, 0x48, 0x83, 0xee, 0x01, 0x48, 0x83, 0xef, 0x01, 0x0f, 0xb6,
        0x0e, 0x88, 0x0f, 0x48, 0x83, 0xea, 0x01, 0xeb, 0xe8, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ]
}

/// `memset`: the fill byte in all 8 bytes of rsi, stored 8 bytes at a time, then single bytes.
pub open spec fn set_code() -> Seq<u8> {
    seq![
        0x48, 0x89, 0xf8, 0x40, 0x0f, 0xb6, 0xf6, 0x48, 0xb9, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
        0x01, 0x48, 0x0f, 0xaf, 0xf1, 0x48, 0x83, 0xfa, 0x08, 0x72, 0x0d, 0x48, 0x89, 0x37, 0x48, 0x83,
        0xc7, 0x08, 0x48, 0x83, 0xea, 0x08, 0xeb, 0xed, 0x48, 0x85, 0xd2, 0x74, 0x0d, 0x40, 0x88, 0x37,
        0x48, 0x83, 0xc7, 0x01, 0x48, 0x83, 0xea, 0x01, 0xeb, 0xee, 0xc3, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ]
}

/// `bcmp`: the differences of all bytes ORed into rax, 8 bytes at a time, then single bytes; no early exit.
pub open spec fn cmp_code() -> Seq<u8> {
    seq![
        0x31, 0xc0, 0x48, 0x83, 0xfa, 0x08, 0x72, 0x17, 0x48, 0x8b, 0x0e, 0x48, 0x33, 0x0f, 0x48, 0x09,
        0xc8, 0x48, 0x83, 0xc6, 0x08, 0x48, 0x83, 0xc7, 0x08, 0x48, 0x83, 0xea, 0x08, 0xeb, 0xe3, 0x48,
        0x85, 0xd2, 0x74, 0x1b, 0x0f, 0xb6, 0x0e, 0x44, 0x0f, 0xb6, 0x07, 0x4c, 0x31, 0xc1, 0x48, 0x09,
        0xc8, 0x48, 0x83, 0xc6, 0x01, 0x48, 0x83, 0xc7, 0x01, 0x48, 0x83, 0xea, 0x01, 0xeb, 0xe0, 0x48,
        0x85, 0xc0, 0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ]
}

/// `dec` before the parts that depend on the address.
pub open spec fn dec0(bs: Seq<u8>) -> Option<(Instr, nat)> {
    match prefixes(bs) { Some((p, n)) => dec_fam(fam(bs, p, n), bs, p, n), None => None }
}

pub open spec fn at15(bs: Seq<u8>, o: int) -> Seq<u8> { bs.subrange(o, o + 15) }

pub open spec fn rg(r: Gpr) -> Opnd { Opnd::Reg(r) }

pub open spec fn md(r: Gpr) -> Opnd { Opnd::Mem(Mem { base: Some(r), index: None, scale: 1, disp: 0, rip: false }) }

pub open spec fn alu(op: Alu, dst: Opnd, src: Opnd) -> Instr { Instr::Alu { op, w: Width::W8, dst, src } }

pub open spec fn ups(dst: Opnd, src: Opnd) -> Instr { Instr::Sse { op: Sse::Movups, ps: PsKind::Sll(0), dst, src, imm: 0 } }

/// The instruction at offset `o` of `cpy_code`, targets relative, and its length.
pub open spec fn cpy_i(o: int) -> (Instr, nat) {
    if o == 0x0 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rax), src: rg(Gpr::Rdi) }, 3) }
    else if o == 0x3 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rcx), src: rg(Gpr::Rdi) }, 3) }
    else if o == 0x6 { (alu(Alu::Sub, rg(Gpr::Rcx), rg(Gpr::Rsi)), 3) }
    else if o == 0x9 { (alu(Alu::Cmp, rg(Gpr::Rcx), rg(Gpr::Rdx)), 3) }
    else if o == 0xc { (Instr::Jcc { c: Cond::B, t: 0x33 }, 2) }
    else if o == 0xe { (alu(Alu::Cmp, rg(Gpr::Rdx), Opnd::Imm(0x10)), 4) }
    else if o == 0x12 { (Instr::Jcc { c: Cond::B, t: 0x14 }, 2) }
    else if o == 0x14 { (ups(Opnd::Xmm(0), md(Gpr::Rsi)), 3) }
    else if o == 0x17 { (ups(md(Gpr::Rdi), Opnd::Xmm(0)), 3) }
    else if o == 0x1a { (alu(Alu::Add, rg(Gpr::Rsi), Opnd::Imm(0x10)), 4) }
    else if o == 0x1e { (alu(Alu::Add, rg(Gpr::Rdi), Opnd::Imm(0x10)), 4) }
    else if o == 0x22 { (alu(Alu::Sub, rg(Gpr::Rdx), Opnd::Imm(0x10)), 4) }
    else if o == 0x26 { (Instr::Jmp { t: Target::Direct(0xffffffffffffffe6) }, 2) }
    else if o == 0x28 { (alu(Alu::Test, rg(Gpr::Rdx), rg(Gpr::Rdx)), 3) }
    else if o == 0x2b { (Instr::Jcc { c: Cond::E, t: 0x13 }, 2) }
    else if o == 0x2d { (Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: Gpr::Rcx, src: md(Gpr::Rsi) }, 3) }
    else if o == 0x30 { (Instr::Mov { w: Width::W1, dst: md(Gpr::Rdi), src: rg(Gpr::Rcx) }, 2) }
    else if o == 0x32 { (alu(Alu::Add, rg(Gpr::Rsi), Opnd::Imm(0x1)), 4) }
    else if o == 0x36 { (alu(Alu::Add, rg(Gpr::Rdi), Opnd::Imm(0x1)), 4) }
    else if o == 0x3a { (alu(Alu::Sub, rg(Gpr::Rdx), Opnd::Imm(0x1)), 4) }
    else if o == 0x3e { (Instr::Jmp { t: Target::Direct(0xffffffffffffffe8) }, 2) }
    else if o == 0x40 { (Instr::Ret, 1) }
    else if o == 0x41 { (alu(Alu::Add, rg(Gpr::Rsi), rg(Gpr::Rdx)), 3) }
    else if o == 0x44 { (alu(Alu::Add, rg(Gpr::Rdi), rg(Gpr::Rdx)), 3) }
    else if o == 0x47 { (alu(Alu::Cmp, rg(Gpr::Rdx), Opnd::Imm(0x10)), 4) }
    else if o == 0x4b { (Instr::Jcc { c: Cond::B, t: 0x14 }, 2) }
    else if o == 0x4d { (alu(Alu::Sub, rg(Gpr::Rsi), Opnd::Imm(0x10)), 4) }
    else if o == 0x51 { (alu(Alu::Sub, rg(Gpr::Rdi), Opnd::Imm(0x10)), 4) }
    else if o == 0x55 { (ups(Opnd::Xmm(0), md(Gpr::Rsi)), 3) }
    else if o == 0x58 { (ups(md(Gpr::Rdi), Opnd::Xmm(0)), 3) }
    else if o == 0x5b { (alu(Alu::Sub, rg(Gpr::Rdx), Opnd::Imm(0x10)), 4) }
    else if o == 0x5f { (Instr::Jmp { t: Target::Direct(0xffffffffffffffe6) }, 2) }
    else if o == 0x61 { (alu(Alu::Test, rg(Gpr::Rdx), rg(Gpr::Rdx)), 3) }
    else if o == 0x64 { (Instr::Jcc { c: Cond::E, t: 0xffffffffffffffda }, 2) }
    else if o == 0x66 { (alu(Alu::Sub, rg(Gpr::Rsi), Opnd::Imm(0x1)), 4) }
    else if o == 0x6a { (alu(Alu::Sub, rg(Gpr::Rdi), Opnd::Imm(0x1)), 4) }
    else if o == 0x6e { (Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: Gpr::Rcx, src: md(Gpr::Rsi) }, 3) }
    else if o == 0x71 { (Instr::Mov { w: Width::W1, dst: md(Gpr::Rdi), src: rg(Gpr::Rcx) }, 2) }
    else if o == 0x73 { (alu(Alu::Sub, rg(Gpr::Rdx), Opnd::Imm(0x1)), 4) }
    else if o == 0x77 { (Instr::Jmp { t: Target::Direct(0xffffffffffffffe8) }, 2) }
    else { (Instr::Ud2, 0) }
}

pub proof fn cpy_dec(o: int)
    requires cpy_i(o).1 != 0,
    ensures dec0(at15(cpy_code(), o)) == Some(cpy_i(o)), 0 <= o && o + 15 <= cpy_code().len(),
{
    assert(cpy_code().len() == 136) by (compute_only);
    if o == 0x0 { assert(dec0(at15(cpy_code(), 0x0)) == Some(cpy_i(0x0))) by (compute_only); }
    if o == 0x3 { assert(dec0(at15(cpy_code(), 0x3)) == Some(cpy_i(0x3))) by (compute_only); }
    if o == 0x6 { assert(dec0(at15(cpy_code(), 0x6)) == Some(cpy_i(0x6))) by (compute_only); }
    if o == 0x9 { assert(dec0(at15(cpy_code(), 0x9)) == Some(cpy_i(0x9))) by (compute_only); }
    if o == 0xc { assert(dec0(at15(cpy_code(), 0xc)) == Some(cpy_i(0xc))) by (compute_only); }
    if o == 0xe { assert(dec0(at15(cpy_code(), 0xe)) == Some(cpy_i(0xe))) by (compute_only); }
    if o == 0x12 { assert(dec0(at15(cpy_code(), 0x12)) == Some(cpy_i(0x12))) by (compute_only); }
    if o == 0x14 { assert(dec0(at15(cpy_code(), 0x14)) == Some(cpy_i(0x14))) by (compute_only); }
    if o == 0x17 { assert(dec0(at15(cpy_code(), 0x17)) == Some(cpy_i(0x17))) by (compute_only); }
    if o == 0x1a { assert(dec0(at15(cpy_code(), 0x1a)) == Some(cpy_i(0x1a))) by (compute_only); }
    if o == 0x1e { assert(dec0(at15(cpy_code(), 0x1e)) == Some(cpy_i(0x1e))) by (compute_only); }
    if o == 0x22 { assert(dec0(at15(cpy_code(), 0x22)) == Some(cpy_i(0x22))) by (compute_only); }
    if o == 0x26 { assert(dec0(at15(cpy_code(), 0x26)) == Some(cpy_i(0x26))) by (compute_only); }
    if o == 0x28 { assert(dec0(at15(cpy_code(), 0x28)) == Some(cpy_i(0x28))) by (compute_only); }
    if o == 0x2b { assert(dec0(at15(cpy_code(), 0x2b)) == Some(cpy_i(0x2b))) by (compute_only); }
    if o == 0x2d { assert(dec0(at15(cpy_code(), 0x2d)) == Some(cpy_i(0x2d))) by (compute_only); }
    if o == 0x30 { assert(dec0(at15(cpy_code(), 0x30)) == Some(cpy_i(0x30))) by (compute_only); }
    if o == 0x32 { assert(dec0(at15(cpy_code(), 0x32)) == Some(cpy_i(0x32))) by (compute_only); }
    if o == 0x36 { assert(dec0(at15(cpy_code(), 0x36)) == Some(cpy_i(0x36))) by (compute_only); }
    if o == 0x3a { assert(dec0(at15(cpy_code(), 0x3a)) == Some(cpy_i(0x3a))) by (compute_only); }
    if o == 0x3e { assert(dec0(at15(cpy_code(), 0x3e)) == Some(cpy_i(0x3e))) by (compute_only); }
    if o == 0x40 { assert(dec0(at15(cpy_code(), 0x40)) == Some(cpy_i(0x40))) by (compute_only); }
    if o == 0x41 { assert(dec0(at15(cpy_code(), 0x41)) == Some(cpy_i(0x41))) by (compute_only); }
    if o == 0x44 { assert(dec0(at15(cpy_code(), 0x44)) == Some(cpy_i(0x44))) by (compute_only); }
    if o == 0x47 { assert(dec0(at15(cpy_code(), 0x47)) == Some(cpy_i(0x47))) by (compute_only); }
    if o == 0x4b { assert(dec0(at15(cpy_code(), 0x4b)) == Some(cpy_i(0x4b))) by (compute_only); }
    if o == 0x4d { assert(dec0(at15(cpy_code(), 0x4d)) == Some(cpy_i(0x4d))) by (compute_only); }
    if o == 0x51 { assert(dec0(at15(cpy_code(), 0x51)) == Some(cpy_i(0x51))) by (compute_only); }
    if o == 0x55 { assert(dec0(at15(cpy_code(), 0x55)) == Some(cpy_i(0x55))) by (compute_only); }
    if o == 0x58 { assert(dec0(at15(cpy_code(), 0x58)) == Some(cpy_i(0x58))) by (compute_only); }
    if o == 0x5b { assert(dec0(at15(cpy_code(), 0x5b)) == Some(cpy_i(0x5b))) by (compute_only); }
    if o == 0x5f { assert(dec0(at15(cpy_code(), 0x5f)) == Some(cpy_i(0x5f))) by (compute_only); }
    if o == 0x61 { assert(dec0(at15(cpy_code(), 0x61)) == Some(cpy_i(0x61))) by (compute_only); }
    if o == 0x64 { assert(dec0(at15(cpy_code(), 0x64)) == Some(cpy_i(0x64))) by (compute_only); }
    if o == 0x66 { assert(dec0(at15(cpy_code(), 0x66)) == Some(cpy_i(0x66))) by (compute_only); }
    if o == 0x6a { assert(dec0(at15(cpy_code(), 0x6a)) == Some(cpy_i(0x6a))) by (compute_only); }
    if o == 0x6e { assert(dec0(at15(cpy_code(), 0x6e)) == Some(cpy_i(0x6e))) by (compute_only); }
    if o == 0x71 { assert(dec0(at15(cpy_code(), 0x71)) == Some(cpy_i(0x71))) by (compute_only); }
    if o == 0x73 { assert(dec0(at15(cpy_code(), 0x73)) == Some(cpy_i(0x73))) by (compute_only); }
    if o == 0x77 { assert(dec0(at15(cpy_code(), 0x77)) == Some(cpy_i(0x77))) by (compute_only); }
}

/// The instruction at offset `o` of `set_code`, targets relative, and its length.
pub open spec fn set_i(o: int) -> (Instr, nat) {
    if o == 0x0 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rax), src: rg(Gpr::Rdi) }, 3) }
    else if o == 0x3 { (Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: Gpr::Rsi, src: rg(Gpr::Rsi) }, 4) }
    else if o == 0x7 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rcx), src: Opnd::Imm(0x101010101010101) }, 10) }
    else if o == 0x11 { (Instr::Imul { w: Width::W8, dst: Gpr::Rsi, src: rg(Gpr::Rcx), imm: None }, 4) }
    else if o == 0x15 { (alu(Alu::Cmp, rg(Gpr::Rdx), Opnd::Imm(0x8)), 4) }
    else if o == 0x19 { (Instr::Jcc { c: Cond::B, t: 0xd }, 2) }
    else if o == 0x1b { (Instr::Mov { w: Width::W8, dst: md(Gpr::Rdi), src: rg(Gpr::Rsi) }, 3) }
    else if o == 0x1e { (alu(Alu::Add, rg(Gpr::Rdi), Opnd::Imm(0x8)), 4) }
    else if o == 0x22 { (alu(Alu::Sub, rg(Gpr::Rdx), Opnd::Imm(0x8)), 4) }
    else if o == 0x26 { (Instr::Jmp { t: Target::Direct(0xffffffffffffffed) }, 2) }
    else if o == 0x28 { (alu(Alu::Test, rg(Gpr::Rdx), rg(Gpr::Rdx)), 3) }
    else if o == 0x2b { (Instr::Jcc { c: Cond::E, t: 0xd }, 2) }
    else if o == 0x2d { (Instr::Mov { w: Width::W1, dst: md(Gpr::Rdi), src: rg(Gpr::Rsi) }, 3) }
    else if o == 0x30 { (alu(Alu::Add, rg(Gpr::Rdi), Opnd::Imm(0x1)), 4) }
    else if o == 0x34 { (alu(Alu::Sub, rg(Gpr::Rdx), Opnd::Imm(0x1)), 4) }
    else if o == 0x38 { (Instr::Jmp { t: Target::Direct(0xffffffffffffffee) }, 2) }
    else if o == 0x3a { (Instr::Ret, 1) }
    else { (Instr::Ud2, 0) }
}

pub proof fn set_dec(o: int)
    requires set_i(o).1 != 0,
    ensures dec0(at15(set_code(), o)) == Some(set_i(o)), 0 <= o && o + 15 <= set_code().len(),
{
    assert(set_code().len() == 74) by (compute_only);
    if o == 0x0 { assert(dec0(at15(set_code(), 0x0)) == Some(set_i(0x0))) by (compute_only); }
    if o == 0x3 { assert(dec0(at15(set_code(), 0x3)) == Some(set_i(0x3))) by (compute_only); }
    if o == 0x7 { assert(dec0(at15(set_code(), 0x7)) == Some(set_i(0x7))) by (compute_only); }
    if o == 0x11 { assert(dec0(at15(set_code(), 0x11)) == Some(set_i(0x11))) by (compute_only); }
    if o == 0x15 { assert(dec0(at15(set_code(), 0x15)) == Some(set_i(0x15))) by (compute_only); }
    if o == 0x19 { assert(dec0(at15(set_code(), 0x19)) == Some(set_i(0x19))) by (compute_only); }
    if o == 0x1b { assert(dec0(at15(set_code(), 0x1b)) == Some(set_i(0x1b))) by (compute_only); }
    if o == 0x1e { assert(dec0(at15(set_code(), 0x1e)) == Some(set_i(0x1e))) by (compute_only); }
    if o == 0x22 { assert(dec0(at15(set_code(), 0x22)) == Some(set_i(0x22))) by (compute_only); }
    if o == 0x26 { assert(dec0(at15(set_code(), 0x26)) == Some(set_i(0x26))) by (compute_only); }
    if o == 0x28 { assert(dec0(at15(set_code(), 0x28)) == Some(set_i(0x28))) by (compute_only); }
    if o == 0x2b { assert(dec0(at15(set_code(), 0x2b)) == Some(set_i(0x2b))) by (compute_only); }
    if o == 0x2d { assert(dec0(at15(set_code(), 0x2d)) == Some(set_i(0x2d))) by (compute_only); }
    if o == 0x30 { assert(dec0(at15(set_code(), 0x30)) == Some(set_i(0x30))) by (compute_only); }
    if o == 0x34 { assert(dec0(at15(set_code(), 0x34)) == Some(set_i(0x34))) by (compute_only); }
    if o == 0x38 { assert(dec0(at15(set_code(), 0x38)) == Some(set_i(0x38))) by (compute_only); }
    if o == 0x3a { assert(dec0(at15(set_code(), 0x3a)) == Some(set_i(0x3a))) by (compute_only); }
}

/// The instruction at offset `o` of `cmp_code`, targets relative, and its length.
pub open spec fn cmp_i(o: int) -> (Instr, nat) {
    if o == 0x0 { (Instr::Alu { op: Alu::Xor, w: Width::W4, dst: rg(Gpr::Rax), src: rg(Gpr::Rax) }, 2) }
    else if o == 0x2 { (alu(Alu::Cmp, rg(Gpr::Rdx), Opnd::Imm(0x8)), 4) }
    else if o == 0x6 { (Instr::Jcc { c: Cond::B, t: 0x17 }, 2) }
    else if o == 0x8 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rcx), src: md(Gpr::Rsi) }, 3) }
    else if o == 0xb { (alu(Alu::Xor, rg(Gpr::Rcx), md(Gpr::Rdi)), 3) }
    else if o == 0xe { (alu(Alu::Or, rg(Gpr::Rax), rg(Gpr::Rcx)), 3) }
    else if o == 0x11 { (alu(Alu::Add, rg(Gpr::Rsi), Opnd::Imm(0x8)), 4) }
    else if o == 0x15 { (alu(Alu::Add, rg(Gpr::Rdi), Opnd::Imm(0x8)), 4) }
    else if o == 0x19 { (alu(Alu::Sub, rg(Gpr::Rdx), Opnd::Imm(0x8)), 4) }
    else if o == 0x1d { (Instr::Jmp { t: Target::Direct(0xffffffffffffffe3) }, 2) }
    else if o == 0x1f { (alu(Alu::Test, rg(Gpr::Rdx), rg(Gpr::Rdx)), 3) }
    else if o == 0x22 { (Instr::Jcc { c: Cond::E, t: 0x1b }, 2) }
    else if o == 0x24 { (Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: Gpr::Rcx, src: md(Gpr::Rsi) }, 3) }
    else if o == 0x27 { (Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: Gpr::R8, src: md(Gpr::Rdi) }, 4) }
    else if o == 0x2b { (alu(Alu::Xor, rg(Gpr::Rcx), rg(Gpr::R8)), 3) }
    else if o == 0x2e { (alu(Alu::Or, rg(Gpr::Rax), rg(Gpr::Rcx)), 3) }
    else if o == 0x31 { (alu(Alu::Add, rg(Gpr::Rsi), Opnd::Imm(0x1)), 4) }
    else if o == 0x35 { (alu(Alu::Add, rg(Gpr::Rdi), Opnd::Imm(0x1)), 4) }
    else if o == 0x39 { (alu(Alu::Sub, rg(Gpr::Rdx), Opnd::Imm(0x1)), 4) }
    else if o == 0x3d { (Instr::Jmp { t: Target::Direct(0xffffffffffffffe0) }, 2) }
    else if o == 0x3f { (alu(Alu::Test, rg(Gpr::Rax), rg(Gpr::Rax)), 3) }
    else if o == 0x42 { (Instr::Setcc { c: Cond::Ne, dst: rg(Gpr::Rax) }, 3) }
    else if o == 0x45 { (Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: Gpr::Rax, src: rg(Gpr::Rax) }, 3) }
    else if o == 0x48 { (Instr::Ret, 1) }
    else { (Instr::Ud2, 0) }
}

pub proof fn cmp_dec(o: int)
    requires cmp_i(o).1 != 0,
    ensures dec0(at15(cmp_code(), o)) == Some(cmp_i(o)), 0 <= o && o + 15 <= cmp_code().len(),
{
    assert(cmp_code().len() == 88) by (compute_only);
    if o == 0x0 { assert(dec0(at15(cmp_code(), 0x0)) == Some(cmp_i(0x0))) by (compute_only); }
    if o == 0x2 { assert(dec0(at15(cmp_code(), 0x2)) == Some(cmp_i(0x2))) by (compute_only); }
    if o == 0x6 { assert(dec0(at15(cmp_code(), 0x6)) == Some(cmp_i(0x6))) by (compute_only); }
    if o == 0x8 { assert(dec0(at15(cmp_code(), 0x8)) == Some(cmp_i(0x8))) by (compute_only); }
    if o == 0xb { assert(dec0(at15(cmp_code(), 0xb)) == Some(cmp_i(0xb))) by (compute_only); }
    if o == 0xe { assert(dec0(at15(cmp_code(), 0xe)) == Some(cmp_i(0xe))) by (compute_only); }
    if o == 0x11 { assert(dec0(at15(cmp_code(), 0x11)) == Some(cmp_i(0x11))) by (compute_only); }
    if o == 0x15 { assert(dec0(at15(cmp_code(), 0x15)) == Some(cmp_i(0x15))) by (compute_only); }
    if o == 0x19 { assert(dec0(at15(cmp_code(), 0x19)) == Some(cmp_i(0x19))) by (compute_only); }
    if o == 0x1d { assert(dec0(at15(cmp_code(), 0x1d)) == Some(cmp_i(0x1d))) by (compute_only); }
    if o == 0x1f { assert(dec0(at15(cmp_code(), 0x1f)) == Some(cmp_i(0x1f))) by (compute_only); }
    if o == 0x22 { assert(dec0(at15(cmp_code(), 0x22)) == Some(cmp_i(0x22))) by (compute_only); }
    if o == 0x24 { assert(dec0(at15(cmp_code(), 0x24)) == Some(cmp_i(0x24))) by (compute_only); }
    if o == 0x27 { assert(dec0(at15(cmp_code(), 0x27)) == Some(cmp_i(0x27))) by (compute_only); }
    if o == 0x2b { assert(dec0(at15(cmp_code(), 0x2b)) == Some(cmp_i(0x2b))) by (compute_only); }
    if o == 0x2e { assert(dec0(at15(cmp_code(), 0x2e)) == Some(cmp_i(0x2e))) by (compute_only); }
    if o == 0x31 { assert(dec0(at15(cmp_code(), 0x31)) == Some(cmp_i(0x31))) by (compute_only); }
    if o == 0x35 { assert(dec0(at15(cmp_code(), 0x35)) == Some(cmp_i(0x35))) by (compute_only); }
    if o == 0x39 { assert(dec0(at15(cmp_code(), 0x39)) == Some(cmp_i(0x39))) by (compute_only); }
    if o == 0x3d { assert(dec0(at15(cmp_code(), 0x3d)) == Some(cmp_i(0x3d))) by (compute_only); }
    if o == 0x3f { assert(dec0(at15(cmp_code(), 0x3f)) == Some(cmp_i(0x3f))) by (compute_only); }
    if o == 0x42 { assert(dec0(at15(cmp_code(), 0x42)) == Some(cmp_i(0x42))) by (compute_only); }
    if o == 0x45 { assert(dec0(at15(cmp_code(), 0x45)) == Some(cmp_i(0x45))) by (compute_only); }
    if o == 0x48 { assert(dec0(at15(cmp_code(), 0x48)) == Some(cmp_i(0x48))) by (compute_only); }
}

} // verus!
