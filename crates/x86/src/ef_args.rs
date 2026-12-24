//! **What the terms of a leaf's arguments and result say of its bytes** (docs/x86/calls.md §2.5, stage E7): the producer has chunks (`ef_val::Ck`) whose terms are the registers'
//! at the call; the routines want numbers and pointers (`ef_leaves::{num_in, ptr_in}`, `ef_leaves_sys::ptr_is`, `ef_ending::num32_in`).
//! Accepted: an argument that is one chunk, `Int(t)` for a number, `Int(t)` or `Word(t)` for a pointer, where `t` is the register's term or has the value it is asked to have.
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
use crate::ef_callee::SV;
#[cfg(verus_keep_ghost)]
use crate::ef_callee::{lemma_enc_bytes, sv_ok};
use crate::ef_cut::We;
#[cfg(verus_keep_ghost)]
use crate::ef_ending::num32_in;
#[cfg(verus_keep_ghost)]
use crate::ef_leaves::*;
use crate::ef_leaves::Got;
#[cfg(verus_keep_ghost)]
use crate::ef_leaves_sys::{num_got, ptr_is};
#[cfg(verus_keep_ghost)]
use crate::ef_toleaf::whole_args;
#[cfg(verus_keep_ghost)]
use crate::ef_val::*;
use crate::ef_val::{Ck, Vw, CK};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{byte_rep, bytes_rep, ptr_rep, word_at};
#[cfg(verus_keep_ghost)]
use crate::tv_term::val;
use crate::tv_term::{Node, Rho};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::num_arg;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{dec, dec_pv, enc, enc_pv, AB, PV};
use ctmir::sem_eff::EV;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// The argument is the `n` bytes of the term `t` and no part of a pointer.
pub open spec fn is_int(a: SV, n: usize, t: usize) -> bool { a.cs@ == seq![Ck { n, k: CK::Int(t) }] }

pub open spec fn is_word(a: SV, t: usize) -> bool { a.cs@ == seq![Ck { n: 8, k: CK::Word(t) }] }

pub fn int_x(a: &SV, n: usize) -> (r: Option<usize>)
    ensures r matches Some(t) ==> is_int(*a, n, t),
{
    if a.cs.len() != 1 { return None; }
    match a.cs[0].k { CK::Int(t) if a.cs[0].n == n => { assert(a.cs@ =~= seq![Ck { n, k: CK::Int(t) }]); Some(t) }, _ => None }
}

/// A pointer or a number.
pub fn word_x(a: &SV) -> (r: Option<usize>)
    ensures r matches Some(t) ==> is_int(*a, 8, t) || is_word(*a, t),
{
    if a.cs.len() != 1 || a.cs[0].n != 8 { return None; }
    match a.cs[0].k {
        CK::Int(t) => { assert(a.cs@ =~= seq![Ck { n: 8, k: CK::Int(t) }]); Some(t) },
        CK::Word(t) => { assert(a.cs@ =~= seq![Ck { n: 8, k: CK::Word(t) }]); Some(t) },
        _ => None,
    }
}

/// One chunk is all the bytes.
proof fn lemma_one_chunk(v: Vw, ns: Seq<Node>, q: Rho, c: Ck, bs: Seq<AB>)
    ensures cks_ok(v, ns, q, seq![c], bs) <==> ck_ok(v, ns, q, c, bs),
{
    reveal_with_fuel(cks_ok, 3);
    let cs = seq![c];
    assert(cs.drop_first() =~= seq![]);
    if c.n <= bs.len() { assert(bs.skip(c.n as int).len() == bs.len() - c.n); if bs.len() == c.n { assert(bs.take(c.n as int) =~= bs); } }
}

/// **A number of eight bytes.**
pub proof fn lemma_num_in(v: Vw, ns: Seq<Node>, q: Rho, a: SV, vs: Seq<EV>, i: int, t: usize)
    requires 0 <= i < vs.len(), sv_ok(v, ns, q, a, vs[i]), is_int(a, 8, t),
    ensures num_in(vs, i, val(ns, q, t)),
{
    let bs = vs[i].bs;
    lemma_one_chunk(v, ns, q, Ck { n: 8, k: CK::Int(t) }, bs);
    lemma2_to64_rest();
    if dec(bs) is Some {
        let w = val(ns, q, t);
        lemma_ints_dec(bs, w);
        assert(pow2(64) == 0x1_0000_0000_0000_0000);
        assert(w as nat % pow2(64) == w as nat) by { vstd::arithmetic::div_mod::lemma_small_mod(w as nat, pow2(64)); }
        assert(num_arg(vs[i]) == Ok::<nat, ctmir::sem_eff::Er>(w as nat));
    }
}

pub proof fn lemma_cap8()
    ensures ctmir::sem_eff_agree_b::cap(8) == 0x1_0000_0000_0000_0000,
{
    reveal_with_fuel(ctmir::sem_eff_agree_b::cap, 9);
}

/// **A number of four bytes.** The machine's word may have anything above.
pub proof fn lemma_num32_in(v: Vw, ns: Seq<Node>, q: Rho, a: SV, vs: Seq<EV>, i: int, t: usize, x: u64)
    requires 0 <= i < vs.len(), sv_ok(v, ns, q, a, vs[i]), is_int(a, 4, t), x % 0x1_0000_0000 == val(ns, q, t) % 0x1_0000_0000,
    ensures num32_in(vs, i, x),
{
    let bs = vs[i].bs;
    lemma_one_chunk(v, ns, q, Ck { n: 4, k: CK::Int(t) }, bs);
    if dec(bs) is Some { lemma_ints_dec(bs, val(ns, q, t)); lemma2_to64(); lemma2_to64_rest(); }
}

/// The bytes of a number are those of a pointer to nothing.
pub proof fn lemma_int_ptr(v: Vw, bs: Seq<AB>, w: u64)
    requires bs.len() == 8, ints(bs, w),
    ensures dec_pv(bs) matches Some(p) ==> p.prov is None && p.addr == w,
{
    lemma2_to64_rest();
    if dec(bs) is Some {
        lemma_ints_dec(bs, w);
        vstd::arithmetic::div_mod::lemma_small_mod(w as nat, pow2(64));
        assert(bs[0] is By && (bs[0] is Un || bs[0] == AB::By(byte_of(w, 0), None)));
    }
}

/// **A pointer.**
pub proof fn lemma_ptr_is(we: We, v: Vw, ns: Seq<Node>, q: Rho, a: SV, vs: Seq<EV>, i: int, t: usize)
    requires 0 <= i < vs.len(), v.kn == we.kn, whole_args(vs), sv_ok(v, ns, q, a, vs[i]), is_int(a, 8, t) || is_word(a, t),
    ensures ptr_is(we, v, vs, i, val(ns, q, t)), ptr_in(we, v, vs, i, val(ns, q, t)),
{
    hide(ptr_rep);
    hide(bytes_rep);
    let (bs, w) = (vs[i].bs, val(ns, q, t));
    if is_int(a, 8, t) {
        lemma_one_chunk(v, ns, q, Ck { n: 8, k: CK::Int(t) }, bs);
        lemma_int_ptr(v, bs, w);
        if dec_pv(bs) is Some { assert(ptr_rep(we.kn, v.mem, v.l, dec_pv(bs)->Some_0, w as nat)) by { reveal(ptr_rep); } }
    } else {
        lemma_one_chunk(v, ns, q, Ck { n: 8, k: CK::Word(t) }, bs);
        lemma_word_ptr(v, bs, w);
    }
}

/// **The word that a system call returned** is a number.
pub proof fn lemma_num_back(v: Vw, ns: Seq<Node>, q: Rho, t: usize, g: Got)
    requires num_got(g), val(ns, q, t) == g.m1.s.gpr[0],
    ensures cks_ok(v, ns, q, seq![Ck { n: 8, k: CK::Int(t) }], g.bs), g.bs.len() == 8,
{
    lemma_enc_bytes(g.m1.s.gpr[0], 8);
    lemma_one_chunk(v, ns, q, Ck { n: 8, k: CK::Int(t) }, g.bs);
}

/// **The pointer that the allocator returned.**
pub proof fn lemma_ptr_back(we: We, v: Vw, ns: Seq<Node>, q: Rho, t: usize, g: Got)
    requires ptr_got(we, g), v.kn == we.kn, v.mem == g.m1.mem, v.l == g.l1, val(ns, q, t) == g.m1.s.gpr[0],
    ensures cks_ok(v, ns, q, seq![Ck { n: 8, k: CK::Word(t) }], g.bs), g.bs.len() == 8,
{
    hide(ptr_rep);
    let (bs, w) = (g.bs, g.m1.s.gpr[0]);
    let p = choose|p: PV| bs == #[trigger] enc_pv(p) && p.addr <= u64::MAX && ptr_rep(we.kn, g.m1.mem, g.l1, p, w as nat);
    lemma_cap8();
    ctmir::sem_eff_agree_b::lemma_enc(p.addr, 8, p.prov);
    let rd = |i: int| byte_of(w, i);
    assert forall|i: int| 0 <= i < bs.len() implies #[trigger] byte_rep(v.kn, v.mem, v.l, bs, 0, i, rd) by {
        assert(bs[i] is By && bs[i]->By_1 == p.prov);
        if p.prov is None {
            assert(p.addr == w) by { reveal(ptr_rep); }
            lemma_enc_bytes(w, 8);
        } else {
            assert(bs.subrange(0, 8) =~= bs);
            assert(bs[0] is By && forall|i: int| 0 <= i < 8 ==> (#[trigger] bs[i]) is By && bs[i]->By_1 == bs[0]->By_1);
            assert(ctmir::sem_eff::prov_of(bs) == p.prov);
            assert(dec(bs) == Some(p.addr));
            assert(dec_pv(bs) == Some(p));
            lemma_word_rd(w);
        }
    }
    lemma_one_chunk(v, ns, q, Ck { n: 8, k: CK::Word(t) }, bs);
}

} // verus!
