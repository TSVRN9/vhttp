//! Decode group A5a: the string forms `F3 A4`, `F3 REX.W A5`, `F3 AA`, `F3 REX.W AB` (rep movsb/movsq/stosb/stosq, SDM Vol. 2
//! MOVS/STOS). See `decode_shift` for the structure.
use crate::decode::*;
use crate::decode_core::*;
use crate::decode_help::*;
use crate::decode_ops::*;
use crate::isa::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// F3 A4 REP MOVSB, F3 REX.W A5 REP MOVSQ, F3 AA REP STOSB, F3 REX.W AB REP STOSQ. Only REP: no 66, F2 or 2E. The
/// byte forms take no REX (a REX would be another operand size or register extension); the quadword forms exactly
/// REX.W.
pub open spec fn dec_str_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n >= bs.len() || !(p.rep && !p.opsize && !p.repne && !p.cs) {
        None
    } else {
        let op = bs[n as int];
        if (op == 0xa4 || op == 0xaa) && p.rex is None {
            Some((if op == 0xa4 { Instr::RepMovs { w: Width::W1 } } else { Instr::RepStos { w: Width::W1 } }, n + 1))
        } else if (op == 0xa5 || op == 0xab) && p.rex == Some(0x48u8) {
            Some((if op == 0xa5 { Instr::RepMovs { w: Width::W8 } } else { Instr::RepStos { w: Width::W8 } }, n + 1))
        } else {
            None
        }
    }
}

pub open spec fn dec_str(bs: Seq<u8>) -> Option<(Instr, nat)> {
    match prefixes(bs) {
        Some((p, n)) => dec_str_at(bs, p, n),
        None => None,
    }
}

pub open spec fn enc_str(i: Instr, bs: Seq<u8>) -> bool { dec_str(bs) == Some((i, bs.len())) }

pub proof fn lemma_str_kind_at(s: Seq<u8>, p: Pfx, n: nat)
    ensures dec_str_at(s, p, n) matches Some((i, l)) ==> no_target(i),
{
}

pub proof fn lemma_str_kind(i: Instr, bs: Seq<u8>)
    requires enc_str(i, bs),
    ensures no_target(i),
{
    if let Some((p, n)) = prefixes(bs) {
        lemma_str_kind_at(bs, p, n);
    }
}

pub proof fn lemma_str_len(s: Seq<u8>, p: Pfx, n: nat)
    ensures dec_str_at(s, p, n) matches Some((i, l)) ==> n < l && l <= s.len(),
{
}

pub proof fn lemma_str_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(),
    ensures
        dec_str_at(s.subrange(0, e as int), p, n) is Some ==> dec_str_at(s, p, n) == dec_str_at(
            s.subrange(0, e as int), p, n),
        dec_str_at(s, p, n) matches Some((i, l)) && l <= e ==> dec_str_at(s.subrange(0, e as int), p, n)
            == dec_str_at(s, p, n),
{
    let t = s.subrange(0, e as int);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] == s[j] by {}
}

pub proof fn lemma_unambiguous_str(i1: Instr, i2: Instr, at: u64, b1: Seq<u8>, b2: Seq<u8>)
    requires
        encodes_str(rebase(i1, (at + b1.len()) as u64), b1),
        encodes_str(rebase(i2, (at + b2.len()) as u64), b2),
        b1.len() <= b2.len(),
        b1 == b2.subrange(0, b1.len() as int),
    ensures i1 == i2 && b1 == b2,
{
    lemma_str_kind(rebase(i1, (at + b1.len()) as u64), b1);
    lemma_str_kind(rebase(i2, (at + b2.len()) as u64), b2);
    lemma_prefixes_unique(b1, b2);
    if let Some((p, n)) = prefixes(b1) {
        lemma_str_sub(b2, b1.len(), p, n);
    }
    assert(b1 =~= b2);
}

// ---- exec ----

fn dec_str_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    ensures
        match dec_str_at(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    if n >= s.len() || !(p.rep && !p.opsize && !p.repne && !p.cs) {
        return None;
    }
    let op = s[n];
    if (op == 0xa4 || op == 0xaa) && p.rex.is_none() {
        Some((if op == 0xa4 { Instr::RepMovs { w: Width::W1 } } else { Instr::RepStos { w: Width::W1 } }, n + 1))
    } else if (op == 0xa5 || op == 0xab) && matches!(p.rex, Some(0x48u8)) {
        Some((if op == 0xa5 { Instr::RepMovs { w: Width::W8 } } else { Instr::RepStos { w: Width::W8 } }, n + 1))
    } else {
        None
    }
}

/// The str instruction at `code[at..]` whose prefixes `p` end before the opcode at `code[op_at]`.
pub fn decode_str(code: &[u8], base: u64, at: usize, p: Pfx, op_at: usize) -> (r: Option<(Instr, usize)>)
    requires
        at <= op_at <= code@.len(),
        prefixes(code@.subrange(at as int, code@.len() as int)) == Some((p, (op_at - at) as nat)),
    ensures
        r matches Some((i, n)) ==> at + n <= code@.len() && base + at + n <= u64::MAX
            && encodes_str(rebase(i, (base + at + n) as u64), code@.subrange(at as int, at + n)),
{
    let s = slice_subrange(code, at, code.len());
    match dec_str_at_x(s, p, op_at - at) {
        None => None,
        Some((i, n)) => {
            proof {
                let sq = s@;
                let k = (op_at - at) as nat;
                let w = code@.subrange(at as int, at + n as int);
                lemma_str_len(sq, p, k);
                lemma_str_sub(sq, n as nat, p, k);
                lemma_prefixes_sub(sq, n as nat);
                assert(w =~= sq.subrange(0, n as int));
                lemma_str_kind_at(sq, p, k);
            }
            if base as u128 + at as u128 + n as u128 > u64::MAX as u128 {
                return None;
            }
            Some((i, n))
        },
    }
}

// ---- witnesses ----

/// SDM rows on concrete bytes: `f3 a4` (rep movsb), `f3 48 ab` (rep stosq); `a4` without REP, `f3 a5` without REX.W
/// and `f3 48 a4` reject; the unambiguity lemma is called on an instance.
proof fn witness_dec_str() {
    assert(dec_str_at(seq![0xf3u8, 0xa4u8], Pfx { opsize: false, rep: true, repne: false, cs: false, rex: None }, 1)
        == Some((Instr::RepMovs { w: Width::W1 }, 2nat))) by (compute);
    assert(dec_str_at(seq![0xf3u8, 0x48u8, 0xabu8], Pfx { opsize: false, rep: true, repne: false, cs: false,
        rex: Some(0x48u8) }, 2) == Some((Instr::RepStos { w: Width::W8 }, 3nat))) by (compute);
    assert(dec_str_at(seq![0xa4u8], Pfx { opsize: false, rep: false, repne: false, cs: false, rex: None }, 0) is None)
        by (compute);
    assert(dec_str_at(seq![0xf3u8, 0xa5u8], Pfx { opsize: false, rep: true, repne: false, cs: false, rex: None }, 1)
        is None) by (compute);
    assert(dec_str_at(seq![0xf3u8, 0x48u8, 0xa4u8], Pfx { opsize: false, rep: true, repne: false, cs: false,
        rex: Some(0x48u8) }, 2) is None) by (compute);
    let b = seq![0xf3u8, 0xa4u8];
    let i = Instr::RepMovs { w: Width::W1 };
    assert(prefixes(b) == Some((Pfx { opsize: false, rep: true, repne: false, cs: false, rex: None }, 1nat))) by {
        reveal_with_fuel(prefixes_from, 3);
    }
    assert(dec_str_at(b, Pfx { opsize: false, rep: true, repne: false, cs: false, rex: None }, 1) == Some((i, 2nat)))
        by (compute);
    assert(dec_str(b) == Some((i, 2nat)));
    assert(b.subrange(0, 2) =~= b);
    lemma_unambiguous_str(i, i, 0u64, b, b);
}

} // verus!
