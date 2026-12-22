//! B3b's decoder fact: a `Movx` the decoder produces has an 8- or 16-bit source (`decode_mov::movx_row`), so `sext`
//! (which describes a pointer-kind source wrongly at 64 bits) is only ever applied to a narrow number.
#[cfg(verus_keep_ghost)]
use crate::decode::{encodes, rebase};
#[cfg(verus_keep_ghost)]
use crate::decode_alu::dec_alu;
#[cfg(verus_keep_ghost)]
use crate::decode_arith::dec_arith;
#[cfg(verus_keep_ghost)]
use crate::decode_core::{prefixes, Pfx};
#[cfg(verus_keep_ghost)]
use crate::decode_ctl::dec_ctl;
#[cfg(verus_keep_ghost)]
use crate::decode_flag::dec_flag;
#[cfg(verus_keep_ghost)]
use crate::decode_mov::dec_mov;
#[cfg(verus_keep_ghost)]
use crate::decode_shift::dec_shift;
#[cfg(verus_keep_ghost)]
use crate::decode_sse::dec_sse;
#[cfg(verus_keep_ghost)]
use crate::decode_str::dec_str;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov_val::narrow_alu_mov;
#[cfg(verus_keep_ghost)]
use crate::judge::{code_at, insn_at};
#[cfg(verus_keep_ghost)]
use crate::decode::MAX_LEN;
#[cfg(verus_keep_ghost)]
use crate::elf::Image;
use vstd::prelude::*;

verus! {

pub proof fn lemma_alu_no_movx_alu_mov(bs: Seq<u8>, p: Pfx, n: nat)
    ensures dec_alu(bs, p, n) matches Some((i, l)) ==> !(i is Movx),
{
}

pub proof fn lemma_ctl_no_movx_alu_mov(bs: Seq<u8>, p: Pfx, n: nat)
    ensures dec_ctl(bs, p, n) matches Some((i, l)) ==> !(i is Movx),
{
}

pub proof fn lemma_mov_movx_alu_mov(bs: Seq<u8>, p: Pfx, n: nat)
    ensures dec_mov(bs, p, n) matches Some((i, l)) ==> (i is Movx ==> narrow_alu_mov(i->Movx_src_w)),
{
}

pub proof fn lemma_other_no_movx_alu_mov(bs: Seq<u8>)
    ensures
        dec_shift(bs) matches Some((i, l)) ==> !(i is Movx),
        dec_arith(bs) matches Some((i, l)) ==> !(i is Movx),
        dec_flag(bs) matches Some((i, l)) ==> !(i is Movx),
        dec_sse(bs) matches Some((i, l)) ==> !(i is Movx),
        dec_str(bs) matches Some((i, l)) ==> !(i is Movx),
{
}

/// A `Movx` at an image offset has a narrow source.
pub proof fn lemma_movx_src_alu_mov(img: Image, pc: u64, i: Instr, n: nat)
    requires insn_at(img, pc) == Some((i, n)), i is Movx,
    ensures narrow_alu_mov(i->Movx_src_w),
{
    let (wi, wn) = choose|i: Instr, n: nat| 1 <= n <= MAX_LEN && code_at(img, pc, n) is Some
        && #[trigger] encodes(i, pc, code_at(img, pc, n)->Some_0);
    let w = (wi, wn);
    assert(1 <= w.1 <= MAX_LEN && code_at(img, pc, w.1) is Some && encodes(w.0, pc, code_at(img, pc, w.1)->Some_0));
    let bs = code_at(img, pc, n)->Some_0;
    assert(encodes(i, pc, bs));
    assert(rebase(i, (pc + bs.len()) as u64) == i);
    lemma_other_no_movx_alu_mov(bs);
    if let Some((p, n0)) = prefixes(bs) {
        lemma_alu_no_movx_alu_mov(bs, p, n0);
        lemma_ctl_no_movx_alu_mov(bs, p, n0);
        lemma_mov_movx_alu_mov(bs, p, n0);
    }
}

} // verus!
