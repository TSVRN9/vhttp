//! **Places and operands of the shipped MIR on terms**: `ef_block::Reads`, by the table of readable types and the table of where the image has the constants.
//!
//! A constant is settled by the twin of the semantics (`sem_eff_xe::x_const_ev`) in the dump's environment, which has the globals and functions where the runs have
//! them. Its integers are numbers here; a pointer to a read-only global is the address of the image's first copy, one to a function the first address that stands
//! for it. Of a pointer to what the image does not have nothing is claimed (`CK::Any`), and it can be passed on but not followed.
use crate::ef_block::Reads;
use crate::ef_callee::*;
#[cfg(verus_keep_ghost)]
use crate::ef_end::{oper_at, oper_goes};
use crate::ef_known::KTab;
#[cfg(verus_keep_ghost)]
use crate::ef_known::known_of;
use crate::ef_may::permit;
#[cfg(verus_keep_ghost)]
use crate::ef_go::{nums_of, spot};
#[cfg(verus_keep_ghost)]
use crate::ef_may::{granted, lemma_has_get};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
#[cfg(verus_keep_ghost)]
use crate::ef_means::rd_ok;
use crate::ef_means::reads_at;
use crate::ef_path::{facts_copy, place_x};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_site::{place_at, place_goes};
use crate::ef_state::*;
use crate::ef_take::take;
#[cfg(verus_keep_ghost)]
use crate::ef_take::{get_at, get_goes};
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_term::*;
use ctmir::mir::{Body, ConstOperand, Operand, Place};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Allocation, ConstantKind, MirCrate};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{abyte, alloc_bytes, alloc_ok, const_ev, get, oper, place};
use ctmir::sem_eff_xb::*;
use ctmir::sem_eff_xe::{x_const_ev, x_ub_checks};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xe::r_ev;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xm::ev;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::{cx_ok, vev};
use ctmir::sem_eff_xt::{x_szal, Cx as Dump};
use vstd::prelude::*;

verus! {

/// `rd` marks the types whose reads have a meaning; `k` says where the image has the constants and the functions.
pub struct Tables { pub rd: Vec<bool>, pub k: KTab, pub spots: Vec<Spot> }

// ---- the environment ----

/// A constant asks the environment for nothing but the places of the globals and functions.
proof fn lemma_const_env(m: MirCrate, e: EEnv, d: EEnv, c: ConstOperand)
    requires e.glob == d.glob, e.func == d.func,
    ensures const_ev(m, e, c) == const_ev(m, d, c),
{
    assert forall|a: Allocation, i: nat| #[trigger] abyte(m, e, a, i) == abyte(m, d, a, i) by {}
    if let ConstantKind::Allocated(a) = c.const_.kind {
        assert forall|i: nat| i < a.bytes@.len() && alloc_ok(m, e, a) implies (#[trigger] abyte(m, d, a, i)) is Some by { assert(abyte(m, e, a, i) is Some); }
        assert forall|i: nat| i < a.bytes@.len() && alloc_ok(m, d, a) implies (#[trigger] abyte(m, e, a, i)) is Some by { assert(abyte(m, d, a, i) is Some); }
        if alloc_ok(m, e, a) { assert(alloc_bytes(m, e, a)->Ok_0 =~= alloc_bytes(m, d, a)->Ok_0); }
    }
}

/// The image has the constants of `t`, and MIR has the globals among them where `at` says.
pub open spec fn placed(t: KTab, at: spec_fn(nat) -> nat, v: Vw) -> bool {
    let kn = known_of(t, 0);
    v.kn.copy == kn.copy && v.kn.code == kn.code && forall|k: nat, a: nat| #[trigger] kn.copy.contains((k, a)) ==> frozen(v.mem, k) && v.mem.objs[k as int].addr == at(k)
}

proof fn lemma_placed(w: Side, t: KTab, ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p), knows(w, b), w.kn == known_of(t, w.kn.recs),
    ensures placed(t, w.fx.glob, v),
{
    crate::ef_cut::lemma_anchored(b, v, w.fx.glob);
    assert(known_of(t, 0).copy == w.kn.copy && known_of(t, 0).code == w.kn.code);
    assert forall|k: nat, a: nat| #[trigger] w.kn.copy.contains((k, a)) implies frozen(v.mem, k) && v.mem.objs[k as int].addr == (w.fx.glob)(k) by { reveal(mem_rep); }
}

// ---- the bytes of a constant ----

/// The number in the bytes from `i` on, `n` of them; one that is not there counts as 0. `None`: one is of a pointer.
fn num_at(bs: &Vec<XB>, i: usize, n: usize) -> (r: Option<u64>)
    requires i + n <= bs@.len(), n <= 8,
    ensures r matches Some(w) ==> ints(vbs(bs@).subrange(i as int, i + n), w),
    decreases n,
{
    if n == 0 { return Some(0); }
    let _ = bs.len();
    let x: u64 = match &bs[i] { XB::Un => 0, XB::By(x, None) => *x as u64, XB::By(_, Some(_)) => return None };
    let y = num_at(bs, i + 1, n - 1)?;
    let mk = op_x(Op::Shr, u64::MAX, 56);
    let r = op_x(Op::Or, op_x(Op::And, x, mk), op_x(Op::Shl, y, 8));
    proof {
        let (z, t) = (vbs(bs@).subrange(i as int, i + n), vbs(bs@).subrange(i + 1, i + n));
        assert(r == glued(x, y, 1));
        assert forall|j: int| 0 <= j < z.len() implies #[trigger] z[j] is Un || z[j] == AB::By(byte_of(r, j), None) by {
            lemma_glued(x, y, 1, j);
            if j > 0 { assert(t[j - 1] == z[j]); }
        }
    }
    Some(r)
}

/// The address of the image's first copy of global `k`.
fn copy_at(t: &KTab, k: usize) -> (r: Option<u64>)
    ensures r matches Some(a) ==> known_of(*t, 0).copy.contains((k as nat, a as nat)),
{
    let mut j: usize = 0;
    while j < t.copy.len()
        decreases t.copy@.len() - j,
    {
        if t.copy[j].0 == k { proof { let _ = t.copy@[j as int]; } return Some(t.copy[j].1); }
        j += 1;
    }
    None
}

/// The first address that stands for function `i`.
fn code_at(t: &KTab, i: usize) -> (r: Option<u64>)
    ensures r matches Some(a) ==> known_of(*t, 0).code.contains((i, a as nat)),
{
    let mut j: usize = 0;
    while j < t.code.len()
        decreases t.code@.len() - j,
    {
        if t.code[j].0 == i { proof { let _ = t.code@[j as int]; } return Some(t.code[j].1); }
        j += 1;
    }
    None
}

/// The machine's word for the pointer `p` in a constant.
fn word_of_ptr(t: &KTab, globs: &Vec<u64>, p: &XPV, Ghost(at): Ghost<spec_fn(nat) -> nat>) -> (r: Option<u64>)
    requires forall|k: nat| k < globs@.len() ==> #[trigger] at(k) == globs@[k as int],
    ensures r matches Some(x) ==> forall|v: Vw| #[trigger] placed(*t, at, v) ==> ptr_rep(v.kn, v.mem, v.l, vpv(*p), x as nat),
{
    let x = match &p.prov {
        None => p.addr,
        Some(XProv::Fun(i)) => code_at(t, *i)?,
        Some(XProv::Obj { id, .. }) => {
            let k = *id as usize;
            if k >= globs.len() { return None; }
            let (a, g) = (copy_at(t, k)?, globs[k]);
            if p.addr < g || p.addr - g > u64::MAX - a { return None; }
            proof {
                let x = (a + (p.addr - g)) as u64;
                crate::ef_place::lemma_wrap_id(x);
                assert(at(k as nat) == g);
                assert(known_of(*t, 0).copy.contains((k as nat, a as nat)));
                assert forall|v: Vw| #[trigger] placed(*t, at, v) implies ptr_at(v.kn, v.mem, v.l, vpv(*p), x as nat) by {
                    assert(frozen(v.mem, k as nat));
                    assert(v.kn.copy.contains((k as nat, a as nat)) && x == wrap(a + vpv(*p).addr - v.mem.objs[k as int].addr));
                }
            }
            a + (p.addr - g)
        },
    };
    if (x == 0) != (p.addr == 0) { return None; }
    Some(x)
}

/// Eight bytes that hold a pointer whole are the machine's word for it.
proof fn lemma_ptr_word(v: Vw, bs: Seq<AB>, w: u64)
    requires bs.len() == 8, dec_pv(bs) matches Some(p) && p.prov is Some && ptr_rep(v.kn, v.mem, v.l, p, w as nat),
    ensures bytes_rep(v.kn, v.mem, v.l, bs, 0, |i: int| byte_of(w, i)),
{
    let rd = |i: int| byte_of(w, i);
    lemma_word_rd(w);
    assert(bs.subrange(0, 8) =~= bs);
    assert forall|i: int| 0 <= i < 8 implies #[trigger] byte_rep(v.kn, v.mem, v.l, bs, 0, i, rd) by {
        assert(bs[i] is By && bs[i]->By_1 == bs[0]->By_1);
        assert(word_of(0, i) == 0);
        assert(word_at(bs, 0, i) == dec_pv(bs));
    }
}

/// How many bytes from `i` on, to the end of the word, have a value if byte `i` has, or have none if it has none.
fn stretch(bs: &Vec<XB>, i: usize) -> (r: usize)
    requires i < bs@.len(),
    ensures 1 <= r <= 8, i + r <= bs@.len(), bs@[i as int] is Un ==> forall|j: int| i <= j < i + r ==> #[trigger] bs@[j] is Un,
{
    let un = match bs[i] { XB::Un => true, _ => false };
    let e = if bs.len() - i < 8 - i % 8 { bs.len() - i } else { 8 - i % 8 };
    let mut n: usize = 1;
    while n < e
        invariant 1 <= n <= 8, e <= 8, i + n <= bs@.len(), i + e <= bs@.len(), i + e <= usize::MAX, un == (bs@[i as int] is Un), un ==> forall|j: int| i <= j < i + n ==> #[trigger] bs@[j] is Un,
        decreases e - n,
    {
        let u = match bs[i + n] { XB::Un => true, _ => false };
        if u != un { return n; }
        n += 1;
    }
    n
}

/// The chunks of the bytes from `i` on.
fn chunks(a: &mut Arena, t: &KTab, globs: &Vec<u64>, bs: &Vec<XB>, Ghost(at): Ghost<spec_fn(nat) -> nat>) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), forall|k: nat| k < globs@.len() ==> #[trigger] at(k) == globs@[k as int],
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(cs) ==> cks_in(final(a).ns@, cs@) && forall|v: Vw, q: Rho| #[trigger] placed(*t, at, v) ==> #[trigger] cks_ok(v, final(a).ns@, q, cs@, vbs(bs@)),
{
    let ghost a0 = *a;
    let mut cs: Vec<Ck> = Vec::new();
    let mut i: usize = 0;
    proof { crate::tv_mt::lemma_ext_refl(a0); }
    while i < bs.len()
        invariant
            i <= bs@.len(), a0 == *old(a), a.wf(), ext(a0, *a), cks_in(a.ns@, cs@), forall|k: nat| k < globs@.len() ==> #[trigger] at(k) == globs@[k as int],
            forall|v: Vw, q: Rho| #[trigger] placed(*t, at, v) ==> #[trigger] cks_ok(v, a.ns@, q, cs@, vbs(bs@).take(i as int)),
        decreases bs@.len() - i,
    {
        let n = stretch(bs, i);
        let ghost (a1, z, cs0) = (*a, vbs(bs@).subrange(i as int, i + n), cs@);
        let k = if let XB::Un = bs[i] {
            proof {
                assert forall|v: Vw, q: Rho| #[trigger] placed(*t, at, v) implies ck_ok(v, a.ns@, #[trigger] nop(q), Ck { n, k: CK::Un }, z) by {
                    assert forall|j: int| 0 <= j < z.len() implies #[trigger] z[j] is Un by { assert(bs@[i + j] is Un); }
                }
            }
            CK::Un
        } else { match num_at(bs, i, n) {
            Some(w) => {
                let k = konst(a, w);
                proof { assert forall|v: Vw, q: Rho| #[trigger] placed(*t, at, v) implies ck_ok(v, a.ns@, #[trigger] nop(q), Ck { n, k: CK::Int(k) }, z) by { assert(val(a.ns@, q, k) == w); } }
                CK::Int(k)
            },
            None => {
                if n < 8 { return None; }
                let p = x_dec_pv(bs, i)?;
                if p.prov.is_none() { return None; }
                match word_of_ptr(t, globs, &p, Ghost(at)) {
                    Some(w) => {
                        let k = konst(a, w);
                        proof {
                            assert forall|v: Vw, q: Rho| #[trigger] placed(*t, at, v) implies ck_ok(v, a.ns@, #[trigger] nop(q), Ck { n, k: CK::Word(k) }, z) by {
                                assert(val(a.ns@, q, k) == w);
                                lemma_ptr_word(v, z, w);
                            }
                        }
                        CK::Word(k)
                    },
                    // the code never looked at it, and rustc or LLVM left the global out
                    None => {
                        proof { assert forall|v: Vw, q: Rho| #[trigger] placed(*t, at, v) implies ck_ok(v, a.ns@, #[trigger] nop(q), Ck { n, k: CK::Any }, z) by {} }
                        CK::Any
                    },
                }
            },
        } };
        let c = Ck { n, k };
        proof { lemma_ext_trans(a0, a1, *a); }
        cs.push(c);
        proof {
            lemma_all_ext(a1, *a, cs0);
            assert forall|v: Vw, q: Rho| #[trigger] placed(*t, at, v) implies #[trigger] cks_ok(v, a.ns@, q, cs@, vbs(bs@).take(i + n)) by {
                let y = vbs(bs@).take(i + n);
                assert(cks_ok(v, a1.ns@, q, cs0, vbs(bs@).take(i as int)));
                lemma_cks_ext(a1, *a, v, q, cs0, vbs(bs@).take(i as int));
                assert(y.take(i as int) =~= vbs(bs@).take(i as int) && y.skip(i as int) =~= z);
                assert(ck_ok(v, a.ns@, nop(q), c, z));
                assert(z.take(n as int) =~= z && z.skip(n as int).len() == 0);
                assert(seq![c].drop_first().len() == 0 && seq![c][0] == c);
                assert(cks_ok(v, a.ns@, q, seq![c], z)) by { reveal_with_fuel(cks_ok, 2); }
                assert(cs@ =~= cs0 + seq![c]);
                lemma_cks_cat(v, a.ns@, q, cs0, seq![c], y, i as int);
            }
        }
        i += n;
    }
    proof { assert(vbs(bs@).take(i as int) =~= vbs(bs@)); }
    Some(cs)
}

/// A term to choose a valuation by.
spec fn nop(q: Rho) -> Rho { q }

// ---- operands ----

/// What a copy or a move asks for: its place, then the bytes there.
proof fn lemma_place_get(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, x: Operand, y: Place)
    requires x == Operand::Copy(y) || x == Operand::Move(y),
    ensures oper(m, e, bd, mem, fr, x) == match place(m, e, bd, mem, fr, y) { Ok(pl) => get(m, e, mem, pl), Err(r) => Err(r) },
{
    hide(place);
    hide(get);
}

/// The read from one pair, once the place is known.
proof fn lemma_read_at(w: Side, bd: Body, x: Operand, y: Place, a1: Arena, a2: Arena, a3: Arena, st: SSt, f1: Seq<Fact>, f2: Seq<Fact>, n: usize, d: SPl, sv: SV, b: Bk, v: Vw, p: Pt, ch1: Ch, o1: Result<Pl, Er>)
    requires
        x == Operand::Copy(y) || x == Operand::Move(y), get_goes(w, a1.ns@, f1, st, d, a2.ns@, sv.cs@), sv.ty == d.ty, place_at(w, bd, y, a1.ns@, f1, st, d, b, v, p, ch1, o1), knows(w, b),
        ext(a1, a2), ext(a2, a3), st_in(a2.ns@, st), pl_in(a1.ns@, d), cks_in(a2.ns@, sv.cs@), facts_in(a2.ns@, f1), granted(a3.ns@, st, d, n as nat, false, f1, f2), szal(w.m, d.ty) matches Some((k, _)) && k == n,
    ensures exists|ch: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a3.ns@, f2, st, sv, b, v, p, ch, o),
{
    hide(place);
    hide(get);
    hide(oper);
    hide(mir_ok);
    hide(under);
    hide(pl_ok);
    hide(cks_ok);
    let (n1, n2, n3) = (a1.ns@, a2.ns@, a3.ns@);
    let (mem, fr) = (p.c.mem, p.c.stk.last());
    match o1 {
        Err(r) => {
            assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies oper(w.m, e, bd, mem, fr, x) == Err::<EV, Er>(r) by { lemma_place_get(w.m, e, bd, mem, fr, x, y); }
            assert(oper_at(w, bd, x, n3, f2, st, sv, b, v, p, ch1, Err(r)));
        },
        Ok(pl) => {
            let p1 = Pt { ch: ch1, ..p };
            assert(mir_ok(n1, st, b, v, p1) && pl_ok(v, n1, b.q, d, pl));
            assert(exists|ch2: Ch, o: Result<EV, Er>| #[trigger] get_at(w, n2, f1, st, sv.cs@, b, v, p1, pl, ch2, o)) by { reveal(get_goes); }
            let (ch2, o) = choose|ch2: Ch, o: Result<EV, Er>| #[trigger] get_at(w, n2, f1, st, sv.cs@, b, v, p1, pl, ch2, o);
            lemma_ch_trans(p.ch, ch1, ch2);
            assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies oper(w.m, e, bd, mem, fr, x) == o by {
                lemma_under(w, e, ch1, ch2);
                lemma_place_get(w.m, e, bd, mem, fr, x, y);
            }
            let p2 = Pt { ch: ch2, ..p };
            assert(Pt { ch: ch2, ..p1 } == p2);
            if let Ok(z) = o {
                let e = spot(w.fx, ch2, nums_of(ch2));
                assert(under(w, e, ch2)) by { crate::ef_take::lemma_under_env(w, ch2); }
                assert(get(w.m, e, mem, pl) == o);
                assert(v.mem == mem) by { reveal(mir_ok); crate::ef_store::lemma_st_facts(cx_of(b, v), n2, b.q, st, p2.c); }
                assert(pl.ty == d.ty) by { reveal(pl_ok); }
                lemma_has_get(w.m, e, mem, pl);
                lemma_ext_trans(a1, a2, a3);
                crate::ef_assign::lemma_pl_same(a1, a3, v, b.q, d, pl);
                lemma_mir_ext(a2, a3, st, b, v, p2);
                lemma_facts_ext(a2, a3, f1);
                lemma_cks_ext(a2, a3, v, b.q, sv.cs@, z.bs);
                assert(facts_ok(n3, b.q, f2)) by { reveal(granted); assert(mir_ok(n3, st, b, v, p2) && pl_ok(v, n3, b.q, d, pl)); }
            }
            assert(oper_at(w, bd, x, n3, f2, st, sv, b, v, p, ch2, o));
        },
    }
}

proof fn lemma_read(w: Side, bd: Body, x: Operand, y: Place, n0: Seq<Node>, a1: Arena, a2: Arena, a3: Arena, f0: Seq<Fact>, st: SSt, f1: Seq<Fact>, f2: Seq<Fact>, n: usize, d: SPl, sv: SV)
    requires
        x == Operand::Copy(y) || x == Operand::Move(y), place_goes(w, bd, y, n0, f0, st, a1.ns@, f1, d), get_goes(w, a1.ns@, f1, st, d, a2.ns@, sv.cs@), sv.ty == d.ty,
        ext(a1, a2), ext(a2, a3), st_in(a2.ns@, st), pl_in(a1.ns@, d), cks_in(a2.ns@, sv.cs@), facts_in(a2.ns@, f1), granted(a3.ns@, st, d, n as nat, false, f1, f2), szal(w.m, d.ty) matches Some((k, _)) && k == n,
    ensures oper_goes(w, bd, x, n0, f0, st, a3.ns@, f2, sv),
{
    hide(mir_ok);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a3.ns@, f2, st, sv, b, v, p, ch1, o) by {
        assert(exists|ch1: Ch, o: Result<Pl, Er>| #[trigger] place_at(w, bd, y, a1.ns@, f1, st, d, b, v, p, ch1, o)) by { reveal(place_goes); }
        let (ch1, o1) = choose|ch1: Ch, o: Result<Pl, Er>| #[trigger] place_at(w, bd, y, a1.ns@, f1, st, d, b, v, p, ch1, o);
        lemma_read_at(w, bd, x, y, a1, a2, a3, st, f1, f2, n, d, sv, b, v, p, ch1, o1);
    }
    reveal(oper_goes);
}

/// An operand that no state is asked for.
proof fn lemma_still(w: Side, bd: Body, x: Operand, a0: Arena, a1: Arena, f0: Seq<Fact>, st: SSt, sv: SV, z: EV, t: KTab)
    requires
        ext(a0, a1), facts_in(a0.ns@, f0), st_in(a0.ns@, st), w.kn == known_of(t, w.kn.recs), sv.ty == z.ty,
        forall|e: EEnv, mem: Mem, fr: EFr| e.glob == w.fx.glob && e.func == w.fx.func ==> #[trigger] oper(w.m, e, bd, mem, fr, x) == Ok::<EV, Er>(z),
        forall|v: Vw, q: Rho| #[trigger] placed(t, w.fx.glob, v) ==> #[trigger] cks_ok(v, a1.ns@, q, sv.cs@, z.bs),
    ensures oper_goes(w, bd, x, a0.ns@, f0, st, a1.ns@, f0, sv),
{
    let (n0, n1) = (a0.ns@, a1.ns@);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, n1, f0, st, sv, b, v, p, ch1, o) by {
        lemma_ch_refl(p.ch);
        lemma_placed(w, t, n0, st, b, v, p);
        lemma_mir_ext(a0, a1, st, b, v, p);
        lemma_facts_ext(a0, a1, f0);
        assert(Pt { ch: p.ch, ..p } == p);
        assert(sv_ok(v, n1, b.q, sv, z));
        assert forall|e: EEnv| #[trigger] under(w, e, p.ch) implies oper(w.m, e, bd, p.c.mem, p.c.stk.last(), x) == Ok::<EV, Er>(z) by {}
        assert(oper_at(w, bd, x, n1, f0, st, sv, b, v, p, p.ch, Ok(z)));
    }
    reveal(oper_goes);
}

/// Copies and moves, as they are.
fn read_as(a: &mut Arena, c: &Dump, t: &Tables, bd: &Body, fs: &Vec<Fact>, st: &SSt, y: &Place, Ghost(x): Ghost<Operand>) -> (r: Option<(Vec<Fact>, SV)>)
    requires old(a).wf(), cx_ok(*c), rd_ok(*c.m, t.rd@), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), x == Operand::Copy(*y) || x == Operand::Move(*y),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, sv)) ==> facts_in(final(a).ns@, f1@) && cks_in(final(a).ns@, sv.cs@) && forall|w: Side| w.m == *c.m ==> #[trigger] oper_goes(w, *bd, x, old(a).ns@, fs@, *st, final(a).ns@, f1@, sv),
{
    let ghost a0 = *a;
    let (f1, d) = place_x(a, c, &t.rd, bd, fs, st, y)?;
    let ghost a1 = *a;
    if !reads_at(&t.rd, d.ty) { return None; }
    proof { crate::ef_seg::lemma_st_ext(a0, a1, arbitrary(), arbitrary(), *st, arbitrary()); }
    let cs = take(a, c, &f1, st, &d, FUEL)?;
    let ghost a2 = *a;
    let (n, _) = x_szal(c, d.ty)?;
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_facts_ext(a1, a2, f1@);
        crate::ef_seg::lemma_st_ext(a1, a2, arbitrary(), arbitrary(), *st, arbitrary());
        crate::ef_assign::lemma_pl_same(a1, a2, arbitrary(), arbitrary(), d, arbitrary());
    }
    let ghost g1 = f1@;
    let f2 = permit(a, f1, Ghost(*st), &d, n, false);
    let sv = SV { ty: d.ty, cs };
    proof {
        lemma_ext_trans(a0, a2, *a);
        lemma_cks_ext(a2, *a, arbitrary(), arbitrary(), cs@, arbitrary());
        assert forall|w: Side| w.m == *c.m implies #[trigger] oper_goes(w, *bd, x, a0.ns@, fs@, *st, a.ns@, f2@, sv) by {
            assert(place_goes(w, *bd, *y, a0.ns@, fs@, *st, a1.ns@, g1, d));
            assert(get_goes(w, a1.ns@, g1, *st, d, a2.ns@, sv.cs@));
            lemma_read(w, *bd, x, *y, a0.ns@, a1, a2, *a, fs@, *st, g1, f2@, n, d, sv);
        }
    }
    let ghost s0 = sv;
    proof { crate::ef_seg::lemma_st_ext(a0, *a, arbitrary(), arbitrary(), *st, arbitrary()); }
    let sv = crate::ef_was::oper_told(a, &f2, sv, Ghost(*st), Ghost(*bd), Ghost(x), Ghost(a0.ns@), Ghost(fs@));
    proof { assert forall|w: Side| w.m == *c.m implies #[trigger] oper_goes(w, *bd, x, a0.ns@, fs@, *st, a.ns@, f2@, sv) by { assert(oper_goes(w, *bd, x, a0.ns@, fs@, *st, a.ns@, f2@, s0)); } }
    let ghost a4 = *a;
    let f3 = crate::ef_range::range_x(a, c, f2, &sv, Ghost(*st), Ghost(*bd), Ghost(x), Ghost(*y), Ghost(a0.ns@), Ghost(fs@));
    proof { lemma_ext_trans(a0, a4, *a); lemma_cks_ext(a4, *a, arbitrary(), arbitrary(), sv.cs@, arbitrary()); }
    Some((f3, sv))
}

/// The same, in an arena that has grown since `a0`.
fn read_past(a: &mut Arena, c: &Dump, t: &Tables, bd: &Body, fs: &Vec<Fact>, st: &SSt, y: &Place, Ghost(x): Ghost<Operand>, Ghost(a0): Ghost<Arena>) -> (r: Option<(Vec<Fact>, SV)>)
    requires old(a).wf(), cx_ok(*c), rd_ok(*c.m, t.rd@), ext(a0, *old(a)), a0.wf(), facts_in(a0.ns@, fs@), st_in(a0.ns@, *st), st_in(old(a).ns@, *st), x == Operand::Copy(*y) || x == Operand::Move(*y),
    ensures
        final(a).wf(), ext(a0, *final(a)), ext(*old(a), *final(a)),
        r matches Some((f1, sv)) ==> facts_in(final(a).ns@, f1@) && cks_in(final(a).ns@, sv.cs@) && forall|w: Side| w.m == *c.m ==> #[trigger] oper_goes(w, *bd, x, a0.ns@, fs@, *st, final(a).ns@, f1@, sv),
{
    let ghost a1 = *a;
    let ghost n1 = a1.ns@;
    proof { lemma_facts_ext(a0, a1, fs@); }
    let r = read_as(a, c, t, bd, fs, st, y, Ghost(x));
    proof { lemma_ext_trans(a0, a1, *a); }
    let r = r?;
    proof { lemma_ext_trans(a0, a1, *a); assert forall|w: Side| w.m == *c.m implies #[trigger] oper_goes(w, *bd, x, a0.ns@, fs@, *st, a.ns@, r.0@, r.1) by { assert(oper_goes(w, *bd, x, n1, fs@, *st, a.ns@, r.0@, r.1)); lemma_oper_from(w, *bd, x, a0, a1, fs@, *st, a.ns@, r.0@, r.1); } }
    Some(r)
}

/// Copies and moves. One of less than a word through a pointer says that the pointer was aligned (`ef_level`).
fn read_x(a: &mut Arena, c: &Dump, t: &Tables, bd: &Body, fs: &Vec<Fact>, st: &SSt, y: &Place, Ghost(x): Ghost<Operand>) -> (r: Option<(Vec<Fact>, SV)>)
    requires old(a).wf(), cx_ok(*c), rd_ok(*c.m, t.rd@), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), x == Operand::Copy(*y) || x == Operand::Move(*y),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, sv)) ==> facts_in(final(a).ns@, f1@) && cks_in(final(a).ns@, sv.cs@) && forall|w: Side| w.m == *c.m ==> #[trigger] oper_goes(w, *bd, x, old(a).ns@, fs@, *st, final(a).ns@, f1@, sv),
{
    let ghost a0 = *a;
    let j = crate::ef_level::last_star(y);
    let u = crate::ef_level::star_x(a, c, &t.rd, bd, fs, st, y, j);
    let ghost a1 = *a;
    proof { crate::ef_seg::lemma_st_ext(a0, a1, arbitrary(), arbitrary(), *st, arbitrary()); }
    match u {
        Some((f1, d, k, z, g)) => {
            let r = read_as(a, c, t, bd, &f1, st, y, Ghost(x));
            let ghost a3 = *a;
            proof { lemma_ext_trans(a0, a1, a3); crate::ef_seg::lemma_st_ext(a0, a3, arbitrary(), arbitrary(), *st, arbitrary()); crate::ef_seg::lemma_st_ext(a1, a3, arbitrary(), arbitrary(), *st, arbitrary()); }
            let (f3, sv) = r?;
            // the facts on the way are kept even where the alignment is of no use
            let (n, _) = x_szal(c, sv.ty)?;
            if n == 0 { return read_past(a, c, t, bd, fs, st, y, Ghost(x), Ghost(a0)); }
            let f4 = crate::ef_level::level_x(a, f3, z, g, Ghost(x), Ghost(*y), Ghost(j as nat), Ghost(*bd), Ghost(*st), Ghost(*c.m), Ghost(a0.ns@), Ghost(fs@), Ghost(a1), Ghost(f1@), Ghost(d), Ghost(k), &sv);
            proof { lemma_ext_trans(a0, a3, *a); lemma_cks_ext(a3, *a, arbitrary(), arbitrary(), sv.cs@, arbitrary()); }
            Some((f4, sv))
        },
        None => read_past(a, c, t, bd, fs, st, y, Ghost(x), Ghost(a0)),
    }
}

/// The claim from fewer terms.
proof fn lemma_oper_from(w: Side, bd: Body, x: Operand, a0: Arena, a1: Arena, fs: Seq<Fact>, st: SSt, n: Seq<Node>, f1: Seq<Fact>, sv: SV)
    requires ext(a0, a1), facts_in(a0.ns@, fs), st_in(a0.ns@, st), oper_goes(w, bd, x, a1.ns@, fs, st, n, f1, sv),
    ensures oper_goes(w, bd, x, a0.ns@, fs, st, n, f1, sv),
{
    hide(mir_ok);
    reveal(oper_goes);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, fs) && knows(w, b) implies exists|ch: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, n, f1, st, sv, b, v, p, ch, o) by {
        lemma_mir_ext(a0, a1, st, b, v, p);
        lemma_facts_ext(a0, a1, fs);
    }
}

/// How deep `take` looks into a type.
const FUEL: usize = 64;

/// The dump's environment gives a constant what that of every run gives it.
proof fn lemma_const_same(m: MirCrate, fx: Fx, d: EEnv, bd: Body, k: ConstOperand, z: EV)
    requires fx.glob == d.glob, fx.func == d.func, const_ev(m, d, k) == Ok::<EV, Er>(z),
    ensures forall|e: EEnv, mem: Mem, fr: EFr| e.glob == fx.glob && e.func == fx.func ==> #[trigger] oper(m, e, bd, mem, fr, Operand::Constant(k)) == Ok::<EV, Er>(z),
{
    hide(const_ev);
    assert forall|e: EEnv, mem: Mem, fr: EFr| e.glob == fx.glob && e.func == fx.func implies #[trigger] oper(m, e, bd, mem, fr, Operand::Constant(k)) == Ok::<EV, Er>(z) by { lemma_const_env(m, e, d, k); }
}

/// The chunk of a byte that is 0.
proof fn lemma_zero(ns: Seq<Node>, v: Vw, q: Rho, cs: Seq<Ck>, z: usize)
    requires cs == seq![Ck { n: 1, k: CK::Int(z) }], val(ns, q, z) == 0,
    ensures cks_ok(v, ns, q, cs, enc(0, 1, None)),
{
    reveal_with_fuel(enc, 2);
    let bs = enc(0, 1, None);
    assert(bs.take(1) =~= bs && bs[0] == AB::By(0, None) && byte_of(0, 0) == 0);
    assert(cs.drop_first().len() == 0 && bs.skip(1).len() == 0);
    reveal_with_fuel(cks_ok, 2);
}

fn const_x(a: &mut Arena, c: &Dump, t: &Tables, bd: &Body, fs: &Vec<Fact>, st: &SSt, k: &ConstOperand) -> (r: Option<(Vec<Fact>, SV)>)
    requires old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), t.sound(*c),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, sv)) ==> facts_in(final(a).ns@, f1@) && cks_in(final(a).ns@, sv.cs@)
            && forall|w: Side| w.m == *c.m && t.about(*c, w) ==> #[trigger] oper_goes(w, *bd, Operand::Constant(*k), old(a).ns@, fs@, *st, final(a).ns@, f1@, sv),
{
    let ghost (a0, e0) = (*a, ev(c.env));
    let z = match x_const_ev(c, k) { Ok(z) => z, Err(_) => return None };
    let cs = chunks(a, &t.k, &c.env.globs, &z.bs, Ghost(e0.glob))?;
    let f1 = facts_copy(fs);
    let sv = SV { ty: z.ty, cs };
    proof {
        lemma_facts_ext(a0, *a, fs@);
        assert forall|w: Side| w.m == *c.m && t.about(*c, w) implies #[trigger] oper_goes(w, *bd, Operand::Constant(*k), a0.ns@, fs@, *st, a.ns@, f1@, sv) by {
            lemma_const_same(*c.m, w.fx, e0, *bd, *k, vev(z));
            lemma_still(w, *bd, Operand::Constant(*k), a0, *a, fs@, *st, sv, vev(z), t.k);
        }
    }
    Some((f1, sv))
}

fn check_x(a: &mut Arena, c: &Dump, t: &Tables, bd: &Body, fs: &Vec<Fact>, st: &SSt, j: &ctmir::json::Json) -> (r: Option<(Vec<Fact>, SV)>)
    requires old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, sv)) ==> facts_in(final(a).ns@, f1@) && cks_in(final(a).ns@, sv.cs@)
            && forall|w: Side| w.m == *c.m && t.about(*c, w) ==> #[trigger] oper_goes(w, *bd, Operand::RuntimeChecks(*j), old(a).ns@, fs@, *st, final(a).ns@, f1@, sv),
{
    let ghost a0 = *a;
    let ty = c.bool_ty?;
    if !x_ub_checks(j) { return None; }
    let z = konst(a, 0);
    let mut cs: Vec<Ck> = Vec::new();
    cs.push(Ck { n: 1, k: CK::Int(z) });
    let f1 = facts_copy(fs);
    let sv = SV { ty, cs };
    proof {
        lemma_facts_ext(a0, *a, fs@);
        let y = EV { ty, bs: enc(0, 1, None) };
        assert forall|w: Side| w.m == *c.m && t.about(*c, w) implies #[trigger] oper_goes(w, *bd, Operand::RuntimeChecks(*j), a0.ns@, fs@, *st, a.ns@, f1@, sv) by {
            assert forall|v: Vw, q: Rho| #[trigger] placed(t.k, w.fx.glob, v) implies #[trigger] cks_ok(v, a.ns@, q, sv.cs@, y.bs) by {
                assert(val(a.ns@, q, z) == 0);
                assert(sv.cs@ =~= seq![Ck { n: 1, k: CK::Int(z) }]);
                lemma_zero(a.ns@, v, q, sv.cs@, z);
            }
            lemma_still(w, *bd, Operand::RuntimeChecks(*j), a0, *a, fs@, *st, sv, y, t.k);
        }
    }
    Some((f1, sv))
}

impl Tables {
    pub open spec fn sound(&self, c: Dump) -> bool { rd_ok(*c.m, self.rd@) }

    pub open spec fn about(&self, c: Dump, w: Side) -> bool { w.fx.glob == ev(c.env).glob && w.fx.func == ev(c.env).func && w.kn == known_of(self.k, w.kn.recs) }
}

impl Reads for Tables {
    open spec fn ok(&self, c: Dump) -> bool { self.sound(c) }

    open spec fn sees(&self, c: Dump, w: Side) -> bool { self.about(c, w) }

    fn spots(&self) -> &Vec<Spot> { &self.spots }

    fn copies_x(&self, c: &Dump, t: ctmir::mir::Ty) -> (r: bool) { crate::ef_means::reads_at(&self.rd, t) }

    fn place_x(&self, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, p: &Place) -> (r: Option<(Vec<Fact>, SPl)>) { place_x(a, c, &self.rd, bd, fs, st, p) }

    fn oper_x(&self, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, x: &Operand) -> (r: Option<(Vec<Fact>, SV)>) {
        match x {
            Operand::Copy(p) | Operand::Move(p) => read_x(a, c, self, bd, fs, st, p, Ghost(*x)),
            Operand::Constant(k) => const_x(a, c, self, bd, fs, st, k),
            Operand::RuntimeChecks(j) => check_x(a, c, self, bd, fs, st, j),
            _ => None,
        }
    }
}

} // verus!
