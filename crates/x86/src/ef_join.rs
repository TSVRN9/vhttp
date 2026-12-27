//! **Two states compared** (docs/x86/calls.md §2.4): that of a cut, over its own variables, with that of a node of a piece. The cut's terms, with the node's terms `ids` for its variables,
//! are built in the node's arena and compared with the node's. An arrival (`ef_arrive`) and a call (`ef_enter`) use this with different `ids`. It may refuse states that are the same.
#[cfg(verus_keep_ghost)]
use crate::ef_act::q_of;
use crate::ef_cut::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::ids_in;
use crate::tv_cut::IDEPTH;
#[cfg(verus_keep_ghost)]
use crate::tv_leak::valn;
use crate::tv_ret::x_off;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use vstd::prelude::*;

verus! {

// ---- terms ----

/// The cut's variables have the values of the terms `ids`, all of them.
pub open spec fn sq(ns: Seq<Node>, q: Rho, ids: Seq<usize>) -> Rho { q_of(valn(ns, q, ids)) }

/// Where the facts hold, the cut's term `i` is the node's `x`.
pub open spec fn term_is(cs: Seq<Node>, i: usize, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, x: usize) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> val(cs, sq(ns, q, ids), i) == val(ns, q, x)
}

/// What the checks here are given: the arena `a0` of the node, which `a` extends.
pub open spec fn jn_ok(cs: Arena, ids: Seq<usize>, a0: Arena, a: Arena, fs: Seq<Fact>) -> bool { a0.wf() && a.wf() && ext(a0, a) && ids_in(a0.ns@, ids) && facts_in(a0.ns@, fs) && plain(cs.ns@) }

/// A fact says that the two terms are equal: their exclusive or is 0, as a load that MIR has told is stated (`ef_cans`).
pub fn told_one(a: &Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: bool)
    requires a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, x) == val(a.ns@, q, y),
{
    let mut i = 0;
    while i < fs.len()
        invariant a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@),
        decreases fs.len() - i,
    {
        let f = fs[i];
        proof { assert(a.has(fs@[i as int].t)); }
        if f.v == 0 {
            if let Node::Bin(Op::Xor, u, v) = a.ns[f.t] {
                if (u == x && v == y) || (u == y && v == x) {
                    proof {
                        lemma_node_bin(*a, f.t, Op::Xor, u, v);
                        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, x) == val(a.ns@, q, y) by {
                            assert(val(a.ns@, q, fs@[i as int].t) == fs@[i as int].v);
                            let (s, t) = (val(a.ns@, q, u), val(a.ns@, q, v));
                            assert(s ^ t == 0 ==> s == t) by (bit_vector);
                        }
                    }
                    return true;
                }
            }
        }
        i += 1;
    }
    false
}

/// What `x` is: by a fact, or a constant more than what is known so.
fn valued(a: &Arena, fs: &Vec<Fact>, x: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures r matches Some(k) ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, x) == k,
{
    if let Some(k) = known(a, fs, x) { return Some(k); }
    if let Node::Bin(Op::Add, y, z) = a.ns[x] {
        proof { crate::tv_term::lemma_node_bin(*a, x, Op::Add, y, z); }
        if let (Some(u), Some(v)) = (known(a, fs, y), known(a, fs, z)) { return Some(u.wrapping_add(v)); }
    }
    None
}

/// Whether the facts say what `x` is, or that it is another term: else `one_val` finds no more than `x_off` does.
pub fn told_of(a: &Arena, fs: &Vec<Fact>, x: usize) -> (r: bool)
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
{
    let mut i = 0;
    while i < fs.len()
        invariant a.wf(), facts_in(a.ns@, fs@),
        decreases fs.len() - i,
    {
        let f = fs[i];
        proof { assert(a.has(fs@[i as int].t)); }
        if f.v == 0 { if let Node::Bin(Op::Xor, u, v) = a.ns[f.t] { if u == x || v == x { return true; } } }
        i += 1;
    }
    valued(a, fs, x).is_some()
}

/// Two terms have one value: the same term, or a difference of 0, or both known, or a fact says it.
pub fn one_val(a: &Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: bool)
    requires a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, x) == val(a.ns@, q, y),
{
    if x == y { return true; }
    if let Some(0) = x_off(a, x, y) {
        proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, x) == val(a.ns@, q, y) by { crate::tv_step_rg::lemma_wrap_id(val(a.ns@, q, y)); assert(val(a.ns@, q, x) == crate::state::wrap(val(a.ns@, q, y) + 0u64)); } }
        return true;
    }
    if let Some(u) = valued(a, fs, x) { if let Some(v) = valued(a, fs, y) { return u == v; } }
    told_one(a, fs, x, y)
}

/// `y` is the cut's term `i` over `ids`.
pub open spec fn sub_is(cs: Seq<Node>, i: usize, ids: Seq<usize>, n0: Seq<Node>, ns: Seq<Node>, y: usize) -> bool { forall|q: Rho| #[trigger] val(ns, q, y) == val(cs, sq(n0, q, ids), i) }

pub proof fn lemma_ids_ext(a: Arena, b: Arena, ids: Seq<usize>)
    requires ext(a, b), ids_in(a.ns@, ids),
    ensures ids_in(b.ns@, ids), forall|q: Rho| #[trigger] valn(b.ns@, q, ids) == valn(a.ns@, q, ids),
{
    assert forall|q: Rho| #[trigger] valn(b.ns@, q, ids) == valn(a.ns@, q, ids) by {
        assert forall|k: int| 0 <= k < ids.len() implies val(b.ns@, q, #[trigger] ids[k]) == val(a.ns@, q, ids[k]) by { lemma_ext_val(a, b, q, ids[k]); }
        assert(valn(b.ns@, q, ids) =~= valn(a.ns@, q, ids));
    }
}

/// Builds the cut's term `i` over `ids`.
pub fn build(cs: &Arena, i: usize, ids: &Vec<usize>, a: &mut Arena, fuel: u8) -> (r: Option<usize>)
    requires old(a).wf(), ids_in(old(a).ns@, ids@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(y) ==> final(a).has(y) && sub_is(cs.ns@, i, ids@, old(a).ns@, final(a).ns@, y),
    decreases fuel,
{
    if fuel == 0 || i >= cs.ns.len() { return None; }
    let ghost a0 = *a;
    match cs.ns[i] {
        Node::Var(k) => if k < ids.len() { proof { assert(ids@[k as int] < a.ns@.len()); } Some(ids[k]) } else { None },
        Node::Const(c) => Some(konst(a, c)),
        Node::Bin(op, x, y) => {
            if x >= i || y >= i { return None; }
            let u = match build(cs, x, ids, a, fuel - 1) { Some(u) => u, None => return None };
            let ghost a1 = *a;
            proof { lemma_ids_ext(a0, a1, ids@); }
            let v = match build(cs, y, ids, a, fuel - 1) { Some(v) => v, None => { proof { lemma_ext_trans(a0, a1, *a); } return None; } };
            let ghost a2 = *a;
            proof { lemma_ext_trans(a0, a1, a2); }
            let r = bin(a, op, u, v, 8);
            proof {
                lemma_ext_trans(a0, a2, *a);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(cs.ns@, sq(a0.ns@, q, ids@), i) by {
                    lemma_ext_val(a1, a2, q, u);
                    assert(valn(a1.ns@, q, ids@) == valn(a0.ns@, q, ids@));
                    assert(val(a1.ns@, q, u) == val(cs.ns@, sq(a0.ns@, q, ids@), x));
                    assert(val(a2.ns@, q, v) == val(cs.ns@, sq(a0.ns@, q, ids@), y));
                }
            }
            Some(r)
        },
        Node::Low(n, x) => {
            if x >= i { return None; }
            let u = match build(cs, x, ids, a, fuel - 1) { Some(u) => u, None => return None };
            let ghost a1 = *a;
            let r = low(a, n, u);
            proof {
                lemma_ext_trans(a0, a1, *a);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(cs.ns@, sq(a0.ns@, q, ids@), i) by { assert(val(a1.ns@, q, u) == val(cs.ns@, sq(a0.ns@, q, ids@), x)); }
            }
            Some(r)
        },
        Node::Can(_, _, _) | Node::Live(_, _) | Node::Load(_, _) => None,
    }
}

/// The same, with nothing made simpler: a fact stated so is found again among the node's own (`ef_apart`).
pub fn plainly(cs: &Arena, i: usize, ids: &Vec<usize>, a: &mut Arena, fuel: u8) -> (r: Option<usize>)
    requires old(a).wf(), ids_in(old(a).ns@, ids@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(y) ==> final(a).has(y) && sub_is(cs.ns@, i, ids@, old(a).ns@, final(a).ns@, y),
    decreases fuel,
{
    if fuel == 0 || i >= cs.ns.len() { return None; }
    let ghost a0 = *a;
    match cs.ns[i] {
        Node::Var(k) => if k < ids.len() { proof { assert(ids@[k as int] < a.ns@.len()); } Some(ids[k]) } else { None },
        Node::Const(c) => Some(konst(a, c)),
        Node::Bin(op, x, y) => {
            if x >= i || y >= i { return None; }
            let u = match plainly(cs, x, ids, a, fuel - 1) { Some(u) => u, None => return None };
            let ghost a1 = *a;
            proof { lemma_ids_ext(a0, a1, ids@); }
            let v = match plainly(cs, y, ids, a, fuel - 1) { Some(v) => v, None => { proof { lemma_ext_trans(a0, a1, *a); } return None; } };
            let ghost a2 = *a;
            proof { lemma_ext_trans(a0, a1, a2); }
            let r = intern(a, Node::Bin(op, u, v));
            proof {
                lemma_ext_trans(a0, a2, *a);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(cs.ns@, sq(a0.ns@, q, ids@), i) by {
                    lemma_ext_val(a1, a2, q, u);
                    lemma_ext_val(a2, *a, q, u);
                    lemma_ext_val(a2, *a, q, v);
                    assert(valn(a1.ns@, q, ids@) == valn(a0.ns@, q, ids@));
                    assert(val(a1.ns@, q, u) == val(cs.ns@, sq(a0.ns@, q, ids@), x));
                    assert(val(a2.ns@, q, v) == val(cs.ns@, sq(a0.ns@, q, ids@), y));
                }
            }
            Some(r)
        },
        Node::Low(n, x) => {
            if x >= i { return None; }
            let u = match plainly(cs, x, ids, a, fuel - 1) { Some(u) => u, None => return None };
            let ghost a1 = *a;
            let r = low(a, n, u);
            proof {
                lemma_ext_trans(a0, a1, *a);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(cs.ns@, sq(a0.ns@, q, ids@), i) by { assert(val(a1.ns@, q, u) == val(cs.ns@, sq(a0.ns@, q, ids@), x)); }
            }
            Some(r)
        },
        Node::Can(_, _, _) | Node::Live(_, _) | Node::Load(_, _) => None,
    }
}

pub fn term_same(cs: &Arena, i: usize, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, x: usize) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), a0.has(x),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> term_is(cs.ns@, i, ids@, a0.ns@, fs@, x),
{
    term_by(cs, i, ids, Ghost(a0), a, fs, x, false)
}

/// `near`: only as the two are written, with no search.
pub fn term_by(cs: &Arena, i: usize, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, x: usize, near: bool) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), a0.has(x),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> term_is(cs.ns@, i, ids@, a0.ns@, fs@, x),
{
    let ghost a1 = *a;
    proof { lemma_ids_ext(a0, a1, ids@); }
    let y = match build(cs, i, ids, a, IDEPTH) { Some(y) => y, None => { proof { lemma_ext_trans(a0, a1, *a); } return false; } };
    proof { lemma_ext_trans(a0, a1, *a); crate::tv_cut::lemma_facts_ext(a0, *a, fs@); }
    let r = if near { one_val(a, fs, x, y) } else { crate::ef_same::same_val(a, fs, x, y, crate::ef_same::NEST) };
    proof {
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(cs.ns@, sq(a0.ns@, q, ids@), i) == val(a0.ns@, q, x) by {
                assert(facts_ok(a.ns@, q, fs@));
                assert(valn(a1.ns@, q, ids@) == valn(a0.ns@, q, ids@));
                assert(val(a.ns@, q, y) == val(cs.ns@, sq(a1.ns@, q, ids@), i));
                lemma_ext_val(a0, *a, q, x);
            }
        }
    }
    r
}

/// `term_is` of the low `n` bytes: a chunk says no more of a number than what its bytes hold.
pub open spec fn bits_is(n: usize, cs: Seq<Node>, i: usize, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, x: usize) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> low_as(n, val(cs, sq(ns, q, ids), i), val(ns, q, x))
}

fn bits_same(n: usize, cs: &Arena, i: usize, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, x: usize) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), a0.has(x),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> bits_is(n, cs.ns@, i, ids@, a0.ns@, fs@, x),
{
    proof { reveal(low_as); }
    if n != 1 && n != 2 && n != 4 { return term_same(cs, i, ids, Ghost(a0), a, fs, x); }
    if term_by(cs, i, ids, Ghost(a0), a, fs, x, true) { return true; }
    let ghost a1 = *a;
    proof { lemma_ids_ext(a0, a1, ids@); }
    let y = match build(cs, i, ids, a, IDEPTH) { Some(y) => y, None => { proof { lemma_ext_trans(a0, a1, *a); } return false; } };
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    let u = low(a, n as u8, y);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); }
    let w = low(a, n as u8, x);
    proof { lemma_ext_trans(a0, a3, *a); lemma_ext_trans(a2, a3, *a); crate::tv_cut::lemma_facts_ext(a0, *a, fs@); }
    let ghost a4 = *a;
    let r = crate::ef_same::same_val(a, fs, u, w, crate::ef_same::NEST);
    proof {
        lemma_ext_trans(a0, a4, *a);
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies low_as(n, val(cs.ns@, sq(a0.ns@, q, ids@), i), val(a0.ns@, q, x)) by {
                assert(facts_ok(a4.ns@, q, fs@));
                assert(valn(a1.ns@, q, ids@) == valn(a0.ns@, q, ids@));
                assert(val(a2.ns@, q, y) == val(cs.ns@, sq(a1.ns@, q, ids@), i));
                lemma_ext_val(a0, a3, q, x);
                lemma_ext_val(a3, a4, q, u);
                assert(val(a4.ns@, q, u) == val(a4.ns@, q, w));
                assert(val(a3.ns@, q, u) == val(a2.ns@, q, y) as nat % bmod(n as u8));
                assert(val(a4.ns@, q, w) == val(a3.ns@, q, x) as nat % bmod(n as u8));
            }
        }
    }
    r
}

/// The cut's facts `gs` hold over `ids`.
pub fn facts_join(cs: &Arena, gs: &Vec<Fact>, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) ==> facts_ok(cs.ns@, sq(a0.ns@, q, ids@), gs@),
{
    let mut k: usize = 0;
    while k < gs.len()
        invariant
            k <= gs@.len(), jn_ok(*cs, ids@, a0, *a, fs@),
            forall|q: Rho, i: int| #[trigger] facts_ok(a0.ns@, q, fs@) && 0 <= i < k ==> val(cs.ns@, sq(a0.ns@, q, ids@), (#[trigger] gs@[i]).t) == gs@[i].v,
        decreases gs@.len() - k,
    {
        let ghost a1 = *a;
        proof { lemma_ids_ext(a0, a1, ids@); }
        let ghost mut a3 = a1;
        proof { lemma_ext_refl(a1); }
        // as it stands
        let mut y0: Option<usize> = None;
        if gs[k].t < cs.ns.len() && gs[k].v == 0 && matches!(cs.ns[gs[k].t], Node::Bin(Op::Mul, _, _)) {
            y0 = plainly(cs, gs[k].t, ids, a, IDEPTH);
            proof { a3 = *a; lemma_ext_trans(a0, a1, a3); crate::tv_cut::lemma_facts_ext(a0, a3, fs@); lemma_ids_ext(a0, a3, ids@); }
            if let Some(y) = y0 { if known(a, fs, y) != Some(0) { y0 = None; } }
        }
        let y = match y0 { Some(y) => y, None => {
            let y = match build(cs, gs[k].t, ids, a, IDEPTH) { Some(y) => y, None => { proof { lemma_ext_trans(a0, a3, *a); } return false; } };
            proof { lemma_ext_trans(a0, a3, *a); crate::tv_cut::lemma_facts_ext(a0, *a, fs@); }
            if !crate::ef_same::is_val(a, fs, y, gs[k].v) { return false; }
            y
        } };
        proof {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(cs.ns@, sq(a0.ns@, q, ids@), gs@[k as int].t) == gs@[k as int].v by {
                assert(facts_ok(a.ns@, q, fs@));
                assert(valn(a1.ns@, q, ids@) == valn(a0.ns@, q, ids@));
                assert(valn(a3.ns@, q, ids@) == valn(a0.ns@, q, ids@));
                assert(val(a.ns@, q, y) == val(cs.ns@, sq(a0.ns@, q, ids@), gs@[k as int].t));
            }
        }
        k += 1;
    }
    true
}

// ---- the machine ----

pub fn is_free(f: &SFl) -> (r: bool)
    ensures r ==> *f == (SFl { cf: None, zf: None, sf: None, of: None, lt: None }),
{
    f.cf.is_none() && f.zf.is_none() && f.sf.is_none() && f.of.is_none() && f.lt.is_none()
}

pub open spec fn slot_as(cs: Seq<Node>, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, k: Slot, stk: Seq<Slot>, j: int) -> bool {
    0 <= j < stk.len() && stk[j].off == k.off && stk[j].n == k.n && term_is(cs, k.t, ids, ns, fs, stk[j].t)
}

/// A slot of the node that is the cut's `k`.
pub fn slot_same_x(cs: &Arena, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, k: &Slot, stk: &Vec<Slot>) -> (r: Option<usize>)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), forall|j: int| 0 <= j < stk@.len() ==> (#[trigger] stk@[j]).t < a0.ns@.len(),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r matches Some(j) ==> slot_as(cs.ns@, ids@, a0.ns@, fs@, *k, stk@, j as int),
{
    let mut j: usize = 0;
    while j < stk.len()
        invariant jn_ok(*cs, ids@, a0, *a, fs@), forall|j: int| 0 <= j < stk@.len() ==> (#[trigger] stk@[j]).t < a0.ns@.len(),
        decreases stk@.len() - j,
    {
        if stk[j].off == k.off && stk[j].n == k.n {
            return if term_same(cs, k.t, ids, Ghost(a0), a, fs, stk[j].t) { Some(j) } else { None };
        }
        j += 1;
    }
    None
}

pub fn holes_same_x(a: &Vec<Hole>, b: &Vec<Hole>) -> (r: bool)
    ensures r ==> a@ == b@,
{
    if a.len() != b.len() { return false; }
    let mut k: usize = 0;
    while k < a.len()
        invariant a@.len() == b@.len(), k <= a@.len(), forall|i: int| 0 <= i < k ==> a@[i] == b@[i],
        decreases a@.len() - k,
    {
        if a[k].off != b[k].off || a[k].n != b[k].n { return false; }
        k += 1;
    }
    assert(a@ =~= b@);
    true
}

/// The cut's term is the node's plus `d`.
pub open spec fn term_off(cs: Seq<Node>, i: usize, ids: Seq<usize>, ns: Seq<Node>, x: usize, d: u64) -> bool { forall|q: Rho| #[trigger] val(cs, sq(ns, q, ids), i) == crate::state::wrap(val(ns, q, x) + d) }

pub fn term_off_x(cs: &Arena, i: usize, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, Ghost(fs): Ghost<Seq<Fact>>, x: usize, d: u64) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs), a0.has(x),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs), r ==> term_off(cs.ns@, i, ids@, a0.ns@, x, d),
{
    let ghost a1 = *a;
    proof { lemma_ids_ext(a0, a1, ids@); }
    let y = match build(cs, i, ids, a, IDEPTH) { Some(y) => y, None => { proof { lemma_ext_trans(a0, a1, *a); } return false; } };
    proof { lemma_ext_trans(a0, a1, *a); }
    match x_off(a, y, x) {
        Some(c) => {
            if c != d { return false; }
            proof {
                assert forall|q: Rho| #[trigger] val(cs.ns@, sq(a0.ns@, q, ids@), i) == crate::state::wrap(val(a0.ns@, q, x) + d) by {
                    assert(valn(a1.ns@, q, ids@) == valn(a0.ns@, q, ids@));
                    assert(val(a.ns@, q, y) == val(cs.ns@, sq(a1.ns@, q, ids@), i));
                    lemma_ext_val(a0, *a, q, x);
                }
            }
            true
        },
        None => false,
    }
}

pub fn mach_same(cs: &Arena, c: &MS, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, Ghost(stk): Ghost<u64>, m: &MS) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), ms_in(a0.ns@, stk, *m),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) ==> m_same(cs.ns@, sq(a0.ns@, q, ids@), *c, a0.ns@, q, *m),
{
    if c.pc != m.pc || !is_free(&c.fl) || c.x.len() != 0 || c.g.len() != 16 || m.g.len() != 16 || !holes_same_x(&c.hs, &m.hs) { return false; }
    let mut k: usize = 0;
    while k < 16
        invariant
            k <= 16, jn_ok(*cs, ids@, a0, *a, fs@), c.g@.len() == 16, m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a0.ns@.len(),
            forall|i: int| 0 <= i < k ==> term_is(cs.ns@, #[trigger] c.g@[i], ids@, a0.ns@, fs@, m.g@[i]),
        decreases 16 - k,
    {
        if !term_same(cs, c.g[k], ids, Ghost(a0), a, fs, m.g[k]) { return false; }
        k += 1;
    }
    let ghost mut js: Seq<int> = seq![];
    let mut k: usize = 0;
    proof { assert forall|j: int| 0 <= j < m.stk@.len() implies (#[trigger] m.stk@[j]).t < a0.ns@.len() by { assert(slot_in(a0.ns@, stk, m.stk@[j])); } }
    while k < c.stk.len()
        invariant
            k <= c.stk@.len(), jn_ok(*cs, ids@, a0, *a, fs@), forall|j: int| 0 <= j < m.stk@.len() ==> (#[trigger] m.stk@[j]).t < a0.ns@.len(),
            js.len() == k, forall|i: int| 0 <= i < k ==> slot_as(cs.ns@, ids@, a0.ns@, fs@, #[trigger] c.stk@[i], m.stk@, js[i]),
        decreases c.stk@.len() - k,
    {
        match slot_same_x(cs, ids, Ghost(a0), a, fs, &c.stk[k], &m.stk) { Some(j) => { proof { js = js.push(j as int); } }, None => return false }
        k += 1;
    }
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies m_same(cs.ns@, sq(a0.ns@, q, ids@), *c, a0.ns@, q, *m) by {
            let q2 = sq(a0.ns@, q, ids@);
            assert forall|i: int| 0 <= i < c.stk@.len() implies #[trigger] slot_same(cs.ns@, q2, c.stk@[i], a0.ns@, q, m.stk@) by {
                assert(slot_as(cs.ns@, ids@, a0.ns@, fs@, c.stk@[i], m.stk@, js[i]));
                assert(m.stk@[js[i]].off == c.stk@[i].off);
            }
        }
    }
    true
}

// ---- MIR ----

pub fn ob_is(ps: &Vec<usize>, i: usize, j: usize) -> (r: bool)
    ensures r == ob_to(ps@, i, j),
{
    i < ps.len() && ps[i] == j
}

pub open spec fn pk_is(cs: Seq<Node>, c: PK, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, k: PK, ps: Seq<usize>) -> bool {
    match (c, k) {
        (PK::Word(x), PK::Word(y)) => term_is(cs, x, ids, ns, fs, y),
        (PK::Own { ob: i, off: x }, PK::Own { ob: j, off: y }) => ob_to(ps, i, j) && term_is(cs, x, ids, ns, fs, y),
        _ => false,
    }
}

fn pk_join(cs: &Arena, c: PK, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, k: PK, ps: &Vec<usize>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), pk_in(a0.ns@, k),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> pk_is(cs.ns@, c, ids@, a0.ns@, fs@, k, ps@),
{
    match (c, k) {
        (PK::Word(x), PK::Word(y)) => term_same(cs, x, ids, Ghost(a0), a, fs, y),
        (PK::Own { ob: i, off: x }, PK::Own { ob: j, off: y }) => ob_is(ps, i, j) && term_same(cs, x, ids, Ghost(a0), a, fs, y),
        _ => false,
    }
}

pub open spec fn pl_is(cs: Seq<Node>, c: SPl, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, k: SPl, ps: Seq<usize>) -> bool {
    &&& pk_is(cs, c.p, ids, ns, fs, k.p, ps) && c.ty == k.ty && c.var == k.var
    &&& match (c.meta, k.meta) { (Some(x), Some(y)) => pk_is(cs, x, ids, ns, fs, y, ps), (None, None) => true, _ => false }
}

fn var_eq(a: Option<usize>, b: Option<usize>) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) { (Some(x), Some(y)) => x == y, (None, None) => true, _ => false }
}

pub fn pl_join(cs: &Arena, c: &SPl, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, k: &SPl, ps: &Vec<usize>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), pl_in(a0.ns@, *k),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> pl_is(cs.ns@, *c, ids@, a0.ns@, fs@, *k, ps@),
{
    if c.ty != k.ty || !var_eq(c.var, k.var) || !pk_join(cs, c.p, ids, Ghost(a0), a, fs, k.p, ps) { return false; }
    match (c.meta, k.meta) { (Some(x), Some(y)) => pk_join(cs, x, ids, Ghost(a0), a, fs, y, ps), (None, None) => true, _ => false }
}

pub open spec fn lk_is(cs: Seq<Node>, c: LK, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, k: LK, ps: Seq<usize>) -> bool {
    match (c, k) { (LK::Pub(x, n, h), LK::Pub(y, m, j)) => (if h { n == m && j } else { m <= n }) && term_is(cs, x, ids, ns, fs, y), (LK::Priv(i), LK::Priv(j)) => ob_to(ps, i, j), _ => false }
}

/// `ef_cut::fr_same` where the facts hold.
#[verifier::opaque]
pub open spec fn fr_is(cs: Seq<Node>, c: SFr, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, k: SFr, ps: Seq<usize>) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> fr_same(cs, sq(ns, q, ids), c, ns, q, k, ps)
}

pub fn fr_join(cs: &Arena, c: &SFr, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, k: &SFr, ps: &Vec<usize>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), fr_in(a0.ns@, *k),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> fr_is(cs.ns@, *c, ids@, a0.ns@, fs@, *k, ps@),
{
    if c.inst != k.inst || c.bb != k.bb || c.locs.len() != k.locs.len() || (k.out && !c.out) { return false; }
    if !c.out {
        if !var_eq(c.next, k.next) { return false; }
        let ok = match (&c.dest, &k.dest) { (Some(x), Some(y)) => pl_join(cs, x, ids, Ghost(a0), a, fs, y, ps), (None, None) => true, _ => false };
        if !ok { return false; }
    }
    let mut j: usize = 0;
    while j < c.locs.len()
        invariant
            j <= c.locs@.len(), c.locs@.len() == k.locs@.len(), jn_ok(*cs, ids@, a0, *a, fs@), fr_in(a0.ns@, *k),
            forall|i: int| 0 <= i < j ==> lk_is(cs.ns@, #[trigger] c.locs@[i], ids@, a0.ns@, fs@, k.locs@[i], ps@),
        decreases c.locs@.len() - j,
    {
        let ok = match (c.locs[j], k.locs[j]) { (LK::Pub(x, n, h), LK::Pub(y, m, j)) => (if h { n == m && j } else { m <= n }) && term_same(cs, x, ids, Ghost(a0), a, fs, y), (LK::Priv(i), LK::Priv(o)) => ob_is(ps, i, o), _ => false };
        if !ok { return false; }
        j += 1;
    }
    proof {
        reveal(fr_is);
        assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies fr_same(cs.ns@, sq(a0.ns@, q, ids@), *c, a0.ns@, q, *k, ps@) by {
            assert forall|i: int| 0 <= i < c.locs@.len() implies lk_same(cs.ns@, sq(a0.ns@, q, ids@), #[trigger] c.locs@[i], a0.ns@, q, k.locs@[i], ps@) by { assert(lk_is(cs.ns@, c.locs@[i], ids@, a0.ns@, fs@, k.locs@[i], ps@)); }
        }
    }
    true
}

pub open spec fn ck_is(cs: Seq<Node>, c: Ck, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, k: Ck, ps: Seq<usize>) -> bool {
    c.n == k.n && match (c.k, k.k) {
        (CK::Any, _) => true,
        (_, CK::Un) => c.k is Un || (c.k is Int && c.n <= 8) || (c.k is Word && c.n == 8),
        (CK::Int(x), CK::Int(y)) => bits_is(c.n, cs, x, ids, ns, fs, y),
        (CK::Word(x), CK::Word(y)) => term_is(cs, x, ids, ns, fs, y),
        (CK::Nil(x), CK::Nil(y)) => c.n == 8 && term_is(cs, x, ids, ns, fs, y),
        (CK::Word(x), CK::Int(y)) => c.n == 8 && term_is(cs, x, ids, ns, fs, y),
        (CK::Own { ob: i, off: x }, CK::Own { ob: j, off: y }) => ob_to(ps, i, j) && term_is(cs, x, ids, ns, fs, y),
        _ => false,
    }
}

fn ck_join(cs: &Arena, c: Ck, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, k: Ck, ps: &Vec<usize>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), ck_in(a0.ns@, k),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> ck_is(cs.ns@, c, ids@, a0.ns@, fs@, k, ps@),
{
    if c.n != k.n { return false; }
    match (c.k, k.k) {
        (CK::Any, _) => true,
        (CK::Un, CK::Un) => true,
        (CK::Int(_), CK::Un) => c.n <= 8,
        (CK::Word(_), CK::Un) => c.n == 8,
        (CK::Int(x), CK::Int(y)) => bits_same(c.n, cs, x, ids, Ghost(a0), a, fs, y),
        (CK::Word(x), CK::Word(y)) => term_same(cs, x, ids, Ghost(a0), a, fs, y),
        (CK::Nil(x), CK::Nil(y)) => c.n == 8 && term_same(cs, x, ids, Ghost(a0), a, fs, y),
        (CK::Word(x), CK::Int(y)) => c.n == 8 && term_same(cs, x, ids, Ghost(a0), a, fs, y),
        (CK::Own { ob: i, off: x }, CK::Own { ob: j, off: y }) => ob_is(ps, i, j) && term_same(cs, x, ids, Ghost(a0), a, fs, y),
        _ => false,
    }
}

/// How far the cut's `rsp`, the term `t`, lies below the node's.
fn drop_of(a: &Arena, t: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(t),
    ensures r matches Some(d) ==> forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(sp0(q) - d),
{
    match a.ns[t] {
        Node::Var(k) => if k == V_RSP { proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(sp0(q) - 0) by { crate::ef_place::lemma_wrap_id(sp0(q)); } } Some(0) } else { None },
        Node::Bin(Op::Add, x, y) => {
            proof { assert(node_ok(a.ns@[t as int], t as int)); }
            match (a.ns[x], a.ns[y]) {
                (Node::Var(k), Node::Const(c)) => if k == V_RSP {
                    let d = 0u64.wrapping_sub(c);
                    proof {
                        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(sp0(q) - d) by {
                            reveal_with_fuel(val, 2);
                            lemma_less_is(sp0(q), c, d);
                        }
                    }
                    Some(d)
                } else { None },
                _ => None,
            }
        },
        _ => None,
    }
}

proof fn lemma_less_is(r: u64, c: u64, d: u64)
    requires d == wrap(0 - c),
    ensures wrap(r + c) == wrap(r - d),
{
}

/// Whether the place `c` of the cut is the place `k` of the node.
fn pos_join(a: &Arena, ids: &Vec<usize>, c: u64, k: u64) -> (r: bool)
    requires a.wf(), forall|i: int| 0 <= i < ids@.len() ==> a.has(#[trigger] ids@[i]),
    ensures r ==> forall|q: Rho| ids@.len() > V_RSP ==> pos_same(#[trigger] val(a.ns@, q, ids@[V_RSP as int]), c, sp0(q), k), r ==> c == 0 || ids@.len() > V_RSP,
{
    if c == 0 { return true; }
    if k == 0 || ids.len() <= V_RSP { return false; }
    match drop_of(a, ids[V_RSP]) {
        Some(d) => {
            let s = c.wrapping_add(d);
            if s == k {
                proof { assert forall|q: Rho| pos_same(#[trigger] val(a.ns@, q, ids@[V_RSP as int]), c, sp0(q), k) by { lemma_two_down(sp0(q), c, d, k); } }
                true
            } else { false }
        },
        None => false,
    }
}

/// The two places are one, whatever the variables are.
pub open spec fn pos_is(ns: Seq<Node>, ids: Seq<usize>, c: u64, k: u64) -> bool { forall|q: Rho| pos_same(sp0(#[trigger] sq(ns, q, ids)), c, sp0(q), k) }

proof fn lemma_two_down(r: u64, c: u64, d: u64, k: u64)
    requires k == wrap(c + d),
    ensures down_by(wrap(r - d), c) == down_by(r, k),
{
    lemma_wrap_two(r, d);
    lemma_wrap_two(sub(r, d), c);
    lemma_wrap_two(c, d);
    lemma_wrap_two(r, k);
    assert(sub(sub(r, d), c) == sub(r, add(c, d))) by (bit_vector);
}

/// `wrap` of a sum and of a difference is the machine's.
pub proof fn lemma_wrap_two(x: u64, y: u64)
    ensures wrap(x - y) == sub(x, y), wrap(x + y) == add(x, y),
{
    if x >= y { assert(sub(x, y) == x - y); } else {
        assert(add(sub(x, y), y) == x && sub(x, y) == add(sub(0xffff_ffff_ffff_ffff, sub(y, x)), 1) && sub(y, x) >= 1) by (bit_vector) requires x < y;
        assert(sub(y, x) == y - x);
    }
    if x + y < 0x1_0000_0000_0000_0000 { assert(add(x, y) == x + y); } else {
        assert(add(x, y) == sub(x, add(sub(0xffff_ffff_ffff_ffff, y), 1)) || y == 0) by (bit_vector);
        assert(y > 0);
    }
}

/// `ef_cut::ob_same` where the facts hold.
#[verifier::opaque]
pub open spec fn ob_is_at(cs: Seq<Node>, c: Ob, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, k: Ob, ps: Seq<usize>) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> ob_same(cs, sq(ns, q, ids), c, ns, q, k, ps)
}

/// Whether the cut's `c` says of the bytes that `k` has only how many there are.
fn blank_x(c: &Vec<Ck>, k: &Vec<Ck>) -> (r: bool)
    ensures r ==> unsaid(c@, k@),
{
    if c.len() != 1 || !matches!(c[0].k, CK::Any) { return false; }
    match crate::ef_see::total_x(k, 0) { Some(n) => { proof { assert(k@.skip(0) =~= k@); } n == c[0].n }, None => false }
}

pub fn ob_join(cs: &Arena, c: &Ob, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, k: &Ob, ps: &Vec<usize>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), cks_in(a0.ns@, k.cs@),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> ob_is_at(cs.ns@, *c, ids@, a0.ns@, fs@, *k, ps@),
{
    if (c.live && !k.live) || c.al != k.al || !pos_join(a, ids, c.pos, k.pos) { return false; }
    let ghost a1 = *a;
    proof {
        assert forall|q: Rho| pos_same(sp0(#[trigger] sq(a0.ns@, q, ids@)), c.pos, sp0(q), k.pos) by {
            if c.pos != 0 {
                crate::tv_term::lemma_ext_val(a0, a1, q, ids@[V_RSP as int]);
                assert(pos_same(val(a1.ns@, q, ids@[V_RSP as int]), c.pos, sp0(q), k.pos));
                assert(sp0(sq(a0.ns@, q, ids@)) == val(a0.ns@, q, ids@[V_RSP as int]));
            }
        }
    }
    if !c.live { proof { reveal(ob_is_at); } return true; }
    if c.cs.len() != k.cs.len() {
        if blank_x(&c.cs, &k.cs) { proof { reveal(ob_is_at); } return true; }
        return false;
    }
    let mut j: usize = 0;
    while j < c.cs.len()
        invariant
            j <= c.cs@.len(), c.cs@.len() == k.cs@.len(), jn_ok(*cs, ids@, a0, *a, fs@), cks_in(a0.ns@, k.cs@),
            pos_is(a0.ns@, ids@, c.pos, k.pos),
            forall|i: int| 0 <= i < j ==> ck_is(cs.ns@, #[trigger] c.cs@[i], ids@, a0.ns@, fs@, k.cs@[i], ps@),
        decreases c.cs@.len() - j,
    {
        if !ck_join(cs, c.cs[j], ids, Ghost(a0), a, fs, k.cs[j], ps) { return false; }
        j += 1;
    }
    proof {
        reveal(ob_is_at);
        assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies ob_same(cs.ns@, sq(a0.ns@, q, ids@), *c, a0.ns@, q, *k, ps@) by {
            assert forall|i: int| 0 <= i < c.cs@.len() implies ck_same(cs.ns@, sq(a0.ns@, q, ids@), #[trigger] c.cs@[i], a0.ns@, q, k.cs@[i], ps@) by { assert(ck_is(cs.ns@, c.cs@[i], ids@, a0.ns@, fs@, k.cs@[i], ps@)); }
        }
    }
    true
}

/// The objects `ps` are different ones, of `n`.
pub fn picks_x(ps: &Vec<usize>, n: usize) -> (r: bool)
    ensures r ==> picks(ps@, n as nat),
{
    let mut i: usize = 0;
    while i < ps.len()
        invariant i <= ps@.len(), forall|k: int| 0 <= k < i ==> #[trigger] ps@[k] < n, forall|k: int, j: int| 0 <= k < j < i ==> #[trigger] ps@[k] != #[trigger] ps@[j],
        decreases ps@.len() - i,
    {
        if ps[i] >= n { return false; }
        let mut j: usize = 0;
        while j < i
            invariant j <= i < ps@.len(), forall|k: int| 0 <= k < j ==> #[trigger] ps@[k] != ps@[i as int],
            decreases i - j,
        {
            if ps[j] == ps[i] { return false; }
            j += 1;
        }
        i += 1;
    }
    true
}

pub fn mir_same(cs: &Arena, c: &SSt, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, st: &SSt, ps: &Vec<usize>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), st_in(a0.ns@, *st),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) ==> st_same(cs.ns@, sq(a0.ns@, q, ids@), *c, a0.ns@, q, *st, ps@),
{
    if c.log.len() != 0 || c.mark.1 != c.obs.len() || c.frs.len() != st.frs.len() || ps.len() != c.obs.len() || !picks_x(ps, st.obs.len()) { return false; }
    let mut j: usize = 0;
    while j < c.frs.len()
        invariant
            j <= c.frs@.len(), c.frs@.len() == st.frs@.len(), jn_ok(*cs, ids@, a0, *a, fs@), st_in(a0.ns@, *st),
            forall|i: int| 0 <= i < j ==> fr_is(cs.ns@, #[trigger] c.frs@[i], ids@, a0.ns@, fs@, st.frs@[i], ps@),
        decreases c.frs@.len() - j,
    {
        if !fr_join(cs, &c.frs[j], ids, Ghost(a0), a, fs, &st.frs[j], ps) { return false; }
        j += 1;
    }
    let mut j: usize = 0;
    while j < c.obs.len()
        invariant
            j <= c.obs@.len(), ps@.len() == c.obs@.len(), picks(ps@, st.obs@.len()), jn_ok(*cs, ids@, a0, *a, fs@), st_in(a0.ns@, *st),
            forall|i: int| 0 <= i < j ==> ob_is_at(cs.ns@, #[trigger] c.obs@[i], ids@, a0.ns@, fs@, st.obs@[ps@[i] as int], ps@),
        decreases c.obs@.len() - j,
    {
        proof { assert(ps@[j as int] < st.obs@.len()); }
        if !ob_join(cs, &c.obs[j], ids, Ghost(a0), a, fs, &st.obs[ps[j]], ps) { return false; }
        j += 1;
    }
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies st_same(cs.ns@, sq(a0.ns@, q, ids@), *c, a0.ns@, q, *st, ps@) by {
            let q2 = sq(a0.ns@, q, ids@);
            assert forall|i: int| 0 <= i < c.frs@.len() implies fr_same(cs.ns@, q2, #[trigger] c.frs@[i], a0.ns@, q, st.frs@[i], ps@) by { reveal(fr_is); assert(fr_is(cs.ns@, c.frs@[i], ids@, a0.ns@, fs@, st.frs@[i], ps@)); }
            assert forall|i: int| 0 <= i < c.obs@.len() implies ob_same(cs.ns@, q2, #[trigger] c.obs@[i], a0.ns@, q, st.obs@[ps@[i] as int], ps@) by { reveal(ob_is_at); assert(ob_is_at(cs.ns@, c.obs@[i], ids@, a0.ns@, fs@, st.obs@[ps@[i] as int], ps@)); }
        }
    }
    true
}

} // verus!
