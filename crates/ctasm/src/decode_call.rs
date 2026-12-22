//! A direct call's bytes (CTASM-STMT2): the subset encodes `call rel32` only as `E8` and four displacement bytes, with
//! no prefix, so a scan of the image for `E8` finds every direct call `insn_at` can decode.
#[cfg(verus_keep_ghost)]
use crate::decode::*;
#[cfg(verus_keep_ghost)]
use crate::decode_alu::dec_alu;
#[cfg(verus_keep_ghost)]
use crate::decode_arith::lemma_arith_kind;
#[cfg(verus_keep_ghost)]
use crate::decode_core::*;
#[cfg(verus_keep_ghost)]
use crate::decode_ctl::dec_ctl;
#[cfg(verus_keep_ghost)]
use crate::decode_flag::lemma_flag_kind;
#[cfg(verus_keep_ghost)]
use crate::decode_help::no_target;
#[cfg(verus_keep_ghost)]
use crate::decode_mov::dec_mov;
#[cfg(verus_keep_ghost)]
use crate::decode_shift::lemma_shift_kind;
#[cfg(verus_keep_ghost)]
use crate::decode_sse::lemma_sse_kind;
#[cfg(verus_keep_ghost)]
use crate::decode_str::lemma_str_kind;
use crate::elf::Image;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::{code_at, code_byte, insn_at};
use vstd::prelude::*;

verus! {

proof fn lemma_alu_kind_at(s: Seq<u8>, p: Pfx, n: nat)
    ensures dec_alu(s, p, n) matches Some((i, l)) ==> no_target(i),
{
}

proof fn lemma_mov_kind_at(s: Seq<u8>, p: Pfx, n: nat)
    ensures dec_mov(s, p, n) matches Some((i, l)) ==> no_target(i),
{
}

/// The prefix scan only sets fields, and it sets one whenever it reads a byte.
proof fn lemma_pfx_grow(bs: Seq<u8>, i: nat, p: Pfx)
    ensures prefixes_from(bs, i, p) matches Some((q, n)) ==> i <= n && (p.opsize ==> q.opsize) && (p.rep ==> q.rep)
        && (p.repne ==> q.repne) && (p.cs ==> q.cs) && (n > i ==> q.opsize || q.rep || q.repne || q.cs || q.rex is Some),
    decreases bs.len() - i,
{
    if i < bs.len() && is_legacy(bs[i as int]) {
        lemma_pfx_grow(bs, i + 1, add_legacy(p, bs[i as int]));
    }
}

/// `dec_ctl` gives a direct call only for `E8` with no prefix, five bytes in all.
proof fn lemma_ctl_call(bs: Seq<u8>, p: Pfx, n: nat, x: u64, l: nat)
    requires dec_ctl(bs, p, n) == Some((Instr::Call { t: Target::Direct(x) }, l)),
    ensures bs[n as int] == 0xe8u8, !p.opsize && !p.rep && !p.repne && !p.cs && p.rex is None, l == n + 5,
{
}

/// A direct call encodes as `E8` and four bytes.
pub proof fn lemma_call_bytes(at: u64, bs: Seq<u8>, a: u64)
    requires encodes(Instr::Call { t: Target::Direct(a) }, at, bs),
    ensures bs.len() == 5, bs[0] == 0xe8u8,
{
    let rel = rebase(Instr::Call { t: Target::Direct(a) }, (at + bs.len()) as u64);
    assert(!no_target(rel));
    if encodes_shift(rel, bs) { lemma_shift_kind(rel, bs); }
    if encodes_arith(rel, bs) { lemma_arith_kind(rel, bs); }
    if encodes_flag(rel, bs) { lemma_flag_kind(rel, bs); }
    if encodes_sse(rel, bs) { lemma_sse_kind(rel, bs); }
    if encodes_str(rel, bs) { lemma_str_kind(rel, bs); }
    let (p, n) = prefixes(bs)->Some_0;
    lemma_alu_kind_at(bs, p, n);
    lemma_mov_kind_at(bs, p, n);
    assert(encodes_ctl(rel, bs));
    lemma_ctl_call(bs, p, n, rel->Call_t->Direct_0, bs.len());
    lemma_pfx_grow(bs, 0, no_pfx());
}

/// The instruction at image offset `o` is a direct call: its five code bytes start with `E8`.
pub proof fn lemma_insn_call(img: Image, o: u64)
    requires insn_at(img, o) matches Some((Instr::Call { t: Target::Direct(_) }, _)),
    ensures insn_at(img, o)->Some_0.1 == 5, code_at(img, o, 5) is Some, code_byte(img, o as int) == Some(0xe8u8),
{
    hide(encodes);
    let (i0, n0) = choose|i0: Instr, n0: nat| 1 <= n0 <= MAX_LEN && code_at(img, o, n0) is Some
        && #[trigger] encodes(i0, o, code_at(img, o, n0)->Some_0);
    let q0 = (i0, n0);
    assert(exists|q: (Instr, nat)| 1 <= q.1 <= MAX_LEN && code_at(img, o, q.1) is Some
        && #[trigger] encodes(q.0, o, code_at(img, o, q.1)->Some_0)) by { assert(encodes(q0.0, o, code_at(img, o, q0.1)->Some_0)); }
    let p = insn_at(img, o)->Some_0;
    assert(1 <= p.1 <= MAX_LEN && code_at(img, o, p.1) is Some && encodes(p.0, o, code_at(img, o, p.1)->Some_0));
    let bs = code_at(img, o, p.1)->Some_0;
    lemma_call_bytes(o, bs, p.0->Call_t->Direct_0);
    assert(bs[0] == code_byte(img, o + 0)->Some_0);
}

} // verus!
