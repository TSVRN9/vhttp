//! **A private object gets its place in the frame** (`ef_sight`): the code. A local that others may reach, because its address goes to a callee, was private until now; its bytes go
//! to the log, and its address is the frame's.
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{begun, We};
#[cfg(verus_keep_ghost)]
use crate::ef_few::ample;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{lemma_mir_ext, mir_ok, Bk};
use crate::ef_act::{Fun, Tab};
#[cfg(verus_keep_ghost)]
use crate::ef_sight::*;
use crate::ef_sight::Sp;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Pt;
use crate::ef_state::*;
use crate::tv_seg::arena_clone;
use crate::ef_store::{evens, log_all, no_word};
#[cfg(verus_keep_ghost)]
use crate::ef_store::{even, logged, total};
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_sym::V_RSP;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::{lemma_lmem_ext, lmem, log_in};
use crate::tv_mem::Wr;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use vstd::prelude::*;

verus! {

// ---- pointers to the object ----

/// The word `off` bytes into the object, if that is a constant within it.
fn word_at(a: &mut Arena, y: &Sp, off: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(y.x), old(a).has(off),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(u) ==> final(a).has(u) && off_to(final(a).ns@, *y, off, u),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let c = match a.ns[off] { Node::Const(c) => c, _ => return None };
    if c > y.n as u64 { return None; }
    let u = bin_c(a, Op::Add, y.x, c, 8);
    proof { lemma_ext(a0, *a); }
    Some(u)
}

fn less_x(j: usize, o: usize) -> (r: usize)
    ensures r == less(j, o),
{
    if j > o { j - 1 } else { j }
}

proof fn lemma_pk_to_ext(a: Arena, b: Arena, y: Sp, k: PK, k2: PK)
    requires ext(a, b), a.has(y.x), pk_in(a.ns@, k2), pk_to(a.ns@, y, k, k2),
    ensures pk_to(b.ns@, y, k, k2), pk_in(b.ns@, k2),
{
    lemma_ext(a, b);
}

proof fn lemma_ck_to_ext(a: Arena, b: Arena, y: Sp, c: Ck, c2: Ck)
    requires ext(a, b), a.has(y.x), ck_in(a.ns@, c2), ck_to(a.ns@, y, c, c2),
    ensures ck_to(b.ns@, y, c, c2), ck_in(b.ns@, c2),
{
    lemma_ext(a, b);
}

fn see_pk(a: &mut Arena, y: &Sp, k: PK) -> (r: Option<PK>)
    requires old(a).wf(), old(a).has(y.x), pk_in(old(a).ns@, k),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(k2) ==> pk_in(final(a).ns@, k2) && pk_to(final(a).ns@, *y, k, k2),
{
    proof { lemma_ext(*a, *a); }
    match k {
        PK::Word(_) => Some(k),
        PK::Own { ob, off } => if ob == y.o { Some(PK::Word(word_at(a, y, off)?)) } else { Some(PK::Own { ob: less_x(ob, y.o), off }) },
    }
}

fn see_cks(a: &mut Arena, y: &Sp, cs: &Vec<Ck>) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), old(a).has(y.x), cks_in(old(a).ns@, cs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(d) ==> cks_in(final(a).ns@, d@) && cks_to(final(a).ns@, *y, cs@, d@),
{
    let ghost a0 = *a;
    let mut d: Vec<Ck> = Vec::new();
    let mut i: usize = 0;
    proof { lemma_ext(a0, a0); }
    while i < cs.len()
        invariant
            a0 == *old(a), a.wf(), ext(a0, *a), a0.has(y.x), cks_in(a0.ns@, cs@), i <= cs@.len(), d@.len() == i, cks_in(a.ns@, d@), forall|j: int| 0 <= j < i ==> ck_to(a.ns@, *y, cs@[j], #[trigger] d@[j]),
        decreases cs.len() - i,
    {
        let ghost (a1, d1) = (*a, d@);
        let c = cs[i];
        proof { lemma_ext(a0, a1); assert(ck_in(a0.ns@, c)); }
        let c2 = match c.k {
            CK::Own { ob, off } => if ob == y.o {
                let u = word_at(a, y, off);
                proof { lemma_ext_trans(a0, a1, *a); }
                Ck { n: c.n, k: CK::Word(u?) }
            } else { Ck { n: c.n, k: CK::Own { ob: less_x(ob, y.o), off } } },
            _ => c,
        };
        proof {
            if *a == a1 { lemma_ext(a1, a1); }
            lemma_ext_trans(a0, a1, *a);
            lemma_ext(a1, *a);
        }
        d.push(c2);
        proof {
            assert forall|j: int| 0 <= j < d@.len() implies ck_in(a.ns@, #[trigger] d@[j]) && ck_to(a.ns@, *y, cs@[j], d@[j]) by {
                if j < i { assert(d@[j] == d1[j]); lemma_ck_to_ext(a1, *a, *y, cs@[j], d1[j]); }
            }
        }
        i += 1;
    }
    Some(d)
}

// ---- the state ----

fn see_pl(a: &mut Arena, y: &Sp, d: &SPl) -> (r: Option<SPl>)
    requires old(a).wf(), old(a).has(y.x), pl_in(old(a).ns@, *d),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(e) ==> pl_in(final(a).ns@, e) && dest_to(final(a).ns@, *y, Some(*d), Some(e)),
{
    let ghost a0 = *a;
    let p = see_pk(a, y, d.p)?;
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let meta = match d.meta {
        Some(m) => {
            assert(pk_in(a1.ns@, m));
            let m2 = see_pk(a, y, m)?;
            proof { lemma_ext_trans(a0, a1, *a); lemma_pk_to_ext(a1, *a, *y, d.p, p); }
            Some(m2)
        },
        None => None,
    };
    Some(SPl { p, meta, ty: d.ty, var: d.var })
}

proof fn lemma_fr_to_ext(a: Arena, b: Arena, y: Sp, f: SFr, g: SFr)
    requires ext(a, b), a.has(y.x), fr_in(a.ns@, g), fr_to(a.ns@, y, f, g),
    ensures fr_to(b.ns@, y, f, g), fr_in(b.ns@, g),
{
    lemma_ext(a, b);
    if let (Some(d), Some(e)) = (f.dest, g.dest) {
        lemma_pk_to_ext(a, b, y, d.p, e.p);
        if let (Some(m), Some(n)) = (d.meta, e.meta) { lemma_pk_to_ext(a, b, y, m, n); }
    }
}

fn see_fr(a: &mut Arena, y: &Sp, f: &SFr) -> (r: Option<SFr>)
    requires old(a).wf(), old(a).has(y.x), fr_in(old(a).ns@, *f),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(g) ==> fr_in(final(a).ns@, g) && fr_to(final(a).ns@, *y, *f, g),
{
    let ghost a0 = *a;
    let dest = match &f.dest { Some(d) => Some(see_pl(a, y, d)?), None => { proof { lemma_ext(a0, a0); } None } };
    proof { lemma_ext(a0, *a); }
    let mut locs: Vec<LK> = Vec::new();
    let mut i: usize = 0;
    while i < f.locs.len()
        invariant
            ext(a0, *a), a0.ns@.len() <= a.ns@.len(), a0.has(y.x), fr_in(a0.ns@, *f), i <= f.locs@.len(), locs@.len() == i,
            forall|j: int| 0 <= j < i ==> lk_to(*y, f.locs@[j], #[trigger] locs@[j]) && (locs@[j] matches LK::Pub(t, _, _) ==> t < a.ns@.len()),
        decreases f.locs.len() - i,
    {
        let k = f.locs[i];
        assert(f.locs@[i as int] matches LK::Pub(t, _, _) ==> t < a0.ns@.len());
        let k2 = match k { LK::Priv(j) => if j == y.o { LK::Pub(y.x, y.n, true) } else { LK::Priv(less_x(j, y.o)) }, k => k };
        locs.push(k2);
        i += 1;
    }
    Some(SFr { inst: f.inst, bb: f.bb, locs, out: f.out, dest, next: f.next })
}

fn see_frs(a: &mut Arena, y: &Sp, fs: &Vec<SFr>) -> (r: Option<Vec<SFr>>)
    requires old(a).wf(), old(a).has(y.x), forall|i: int| 0 <= i < fs@.len() ==> fr_in(old(a).ns@, #[trigger] fs@[i]),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(gs) ==> gs@.len() == fs@.len() && forall|i: int| 0 <= i < gs@.len() ==> fr_in(final(a).ns@, #[trigger] gs@[i]) && fr_to(final(a).ns@, *y, fs@[i], gs@[i]),
{
    let ghost a0 = *a;
    let mut gs: Vec<SFr> = Vec::new();
    proof { lemma_ext(a0, a0); }
    while gs.len() < fs.len()
        invariant
            a0 == *old(a), a.wf(), ext(a0, *a), a0.has(y.x), forall|i: int| 0 <= i < fs@.len() ==> fr_in(a0.ns@, #[trigger] fs@[i]), gs@.len() <= fs@.len(),
            forall|i: int| 0 <= i < gs@.len() ==> fr_in(a.ns@, #[trigger] gs@[i]) && fr_to(a.ns@, *y, fs@[i], gs@[i]),
        decreases fs.len() - gs.len(),
    {
        let ghost (a1, g1) = (*a, gs@);
        let i = gs.len();
        proof { lemma_ext(a0, a1); crate::ef_seg::lemma_fr_ext(a0, a1, arbitrary(), arbitrary(), fs@[i as int], arbitrary()); }
        let g = see_fr(a, y, &fs[i]);
        proof { lemma_ext_trans(a0, a1, *a); }
        let g = g?;
        gs.push(g);
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|j: int| 0 <= j < gs@.len() implies fr_in(a.ns@, #[trigger] gs@[j]) && fr_to(a.ns@, *y, fs@[j], gs@[j]) by {
                if j < i { assert(gs@[j] == g1[j]); lemma_fr_to_ext(a1, *a, *y, fs@[j], g1[j]); }
            }
        }
    }
    Some(gs)
}

proof fn lemma_ob_to_ext(a: Arena, b: Arena, y: Sp, o: Ob, o2: Ob)
    requires ext(a, b), a.has(y.x), cks_in(a.ns@, o2.cs@), ob_to(a.ns@, y, o, o2),
    ensures ob_to(b.ns@, y, o, o2), cks_in(b.ns@, o2.cs@),
{
    assert forall|i: int| 0 <= i < o2.cs@.len() implies ck_to(b.ns@, y, o.cs@[i], #[trigger] o2.cs@[i]) && ck_in(b.ns@, o2.cs@[i]) by { assert(ck_in(a.ns@, o2.cs@[i])); lemma_ck_to_ext(a, b, y, o.cs@[i], o2.cs@[i]); }
}

fn see_obs(a: &mut Arena, y: &Sp, os: &Vec<Ob>) -> (r: Option<Vec<Ob>>)
    requires old(a).wf(), old(a).has(y.x), y.o < os@.len(), forall|i: int| 0 <= i < os@.len() ==> cks_in(old(a).ns@, (#[trigger] os@[i]).cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(gs) ==> gs@.len() == os@.len() - 1 && forall|j: int| 0 <= j < gs@.len() ==> cks_in(final(a).ns@, (#[trigger] gs@[j]).cs@) && ob_to(final(a).ns@, *y, os@[up(j, y.o as int)], gs@[j]),
{
    let ghost a0 = *a;
    let mut gs: Vec<Ob> = Vec::new();
    proof { lemma_ext(a0, a0); }
    while gs.len() < os.len() - 1
        invariant
            a0 == *old(a), a.wf(), ext(a0, *a), a0.has(y.x), y.o < os@.len(), forall|i: int| 0 <= i < os@.len() ==> cks_in(a0.ns@, (#[trigger] os@[i]).cs@), gs@.len() <= os@.len() - 1,
            forall|j: int| 0 <= j < gs@.len() ==> cks_in(a.ns@, (#[trigger] gs@[j]).cs@) && ob_to(a.ns@, *y, os@[up(j, y.o as int)], gs@[j]),
        decreases os.len() - gs.len(),
    {
        let ghost (a1, g1) = (*a, gs@);
        let j = gs.len();
        let i = if j < y.o { j } else { j + 1 };
        proof { lemma_ext(a0, a1); lemma_cks_ext(a0, a1, arbitrary(), arbitrary(), os@[i as int].cs@, seq![]); }
        let cs = see_cks(a, y, &os[i].cs);
        proof { lemma_ext_trans(a0, a1, *a); }
        let cs = cs?;
        gs.push(Ob { cs, live: os[i].live, al: os[i].al, pos: os[i].pos });
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|h: int| 0 <= h < gs@.len() implies cks_in(a.ns@, (#[trigger] gs@[h]).cs@) && ob_to(a.ns@, *y, os@[up(h, y.o as int)], gs@[h]) by {
                if h < j { assert(gs@[h] == g1[h]); lemma_ob_to_ext(a1, *a, *y, os@[up(h, y.o as int)], g1[h]); }
            }
        }
    }
    Some(gs)
}

// ---- the place ----

pub fn down_x(a: &Arena, t: usize) -> (r: Option<u64>)
    ensures r is Some ==> r == down_of(a.ns@, t),
{
    if t >= a.ns.len() { return None; }
    match a.ns[t] {
        Node::Bin(Op::Add, r, k) => if r < t && k < t && matches!(a.ns[r], Node::Var(V_RSP)) { match a.ns[k] { Node::Const(w) => Some(0u64.wrapping_sub(w)), _ => None } } else { None },
        _ => None,
    }
}

/// Whether some hole of the frame has all of the object's bytes.
pub fn holed(u: &Fun, y: &Sp) -> (r: bool)
    requires y.n <= y.pos,
    ensures r ==> exists|j: int| 0 <= j < u.hs@.len() && y.pos <= (#[trigger] u.hs@[j]).off && u.hs@[j].off - u.hs@[j].n <= y.pos - y.n,
{
    let mut j: usize = 0;
    while j < u.hs.len()
        invariant y.n <= y.pos,
        decreases u.hs.len() - j,
    {
        let h = u.hs[j];
        if y.pos <= h.off && h.off - y.pos <= h.n && h.n - (h.off - y.pos) >= y.n as u64 { assert(u.hs@[j as int].off == h.off); return true; }
        j += 1;
    }
    false
}

/// The fact `k` says that `t` is no less than `stk` past the frame's lowest byte, in the form that the rules for sums give the distance: `(t - rsp) + stk`.
fn above_x(a: &Arena, fs: &Vec<Fact>, k: usize, stk: u64, t: usize) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@), k < fs@.len(),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && q.vars.len() > V_RSP ==> wrap(val(a.ns@, q, t) - wrap(q.vars[V_RSP as int] - stk)) >= stk,
{
    let l = fs[k].t;
    proof { assert(fs@[k as int].t < a.ns@.len()); }
    if fs[k].v != 0 { return false; }
    let (d, z) = match a.ns[l] { Node::Bin(Op::Lt, d, z) => (d, z), _ => return false };
    proof { lemma_node_bin(*a, l, Op::Lt, d, z); }
    let (e, c) = match a.ns[d] { Node::Bin(Op::Add, e, c) => (e, c), _ => return false };
    proof { lemma_node_bin(*a, d, Op::Add, e, c); }
    let (p, r) = match a.ns[e] { Node::Bin(Op::Sub, p, r) => (p, r), _ => return false };
    proof { lemma_node_bin(*a, e, Op::Sub, p, r); }
    match (as_const(a, z), as_const(a, c)) { (Some(z1), Some(c1)) => { if z1 < stk || c1 != stk { return false; } proof { lemma_node_const(*a, z, z1); lemma_node_const(*a, c, c1); } }, _ => return false }
    if p != t || !matches!(a.ns[r], Node::Var(V_RSP)) { return false; }
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && q.vars.len() > V_RSP implies wrap(val(a.ns@, q, t) - wrap(q.vars[V_RSP as int] - stk)) >= stk by {
            assert(val(a.ns@, q, fs@[k as int].t) == 0);
            let (x, y) = (val(a.ns@, q, t), q.vars[V_RSP as int]);
            assert(val(a.ns@, q, r) == y);
            assert(val(a.ns@, q, d) == wrap(wrap(x - y) + stk));
            lemma_above(x, y, stk);
        }
    }
    true
}

proof fn lemma_above(x: u64, y: u64, c: u64)
    ensures wrap(wrap(x - y) + c) == wrap(x - wrap(y - c)),
{
}

/// `clear`, by a pair of facts about the distance of the two places.
fn clear_x(a: &Arena, fs: &Vec<Fact>, stk: u64, t: usize, m: usize) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@),
    ensures r ==> clear(a.ns@, fs@, stk, t, m),
{
    let (mut one, mut two) = (false, false);
    let mut k: usize = 0;
    while k < fs.len() && !(one && two)
        invariant
            k <= fs@.len(), a.wf(), facts_in(a.ns@, fs@),
            one ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && q.vars.len() > V_RSP ==> wrap(wrap(q.vars[V_RSP as int] - stk) - val(a.ns@, q, t)) >= m,
            two ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && q.vars.len() > V_RSP ==> wrap(val(a.ns@, q, t) - wrap(q.vars[V_RSP as int] - stk)) >= stk,
        decreases fs@.len() - k,
    {
        if let Some((p, r, z)) = crate::ef_apart::gap_of(a, fs, k) {
            if !one && r == t && z >= m as u64 && down_x(a, p) == Some(stk) {
                proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && q.vars.len() > V_RSP implies wrap(wrap(q.vars[V_RSP as int] - stk) - val(a.ns@, q, t)) >= m by { lemma_down(a.ns@, q, p); } }
                one = true;
            }
            if !two && p == t && z >= stk && down_x(a, r) == Some(stk) {
                proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && q.vars.len() > V_RSP implies wrap(val(a.ns@, q, t) - wrap(q.vars[V_RSP as int] - stk)) >= stk by { lemma_down(a.ns@, q, r); } }
                two = true;
            }
        }
        if !two && above_x(a, fs, k, stk, t) { two = true; }
        k += 1;
    }
    one && two
}

/// Whether every other seen local of the state lies beside it.
pub fn alone(a: &Arena, fs: &Vec<Fact>, y: &Sp, stk: u64, st: &SSt) -> (r: bool)
    requires y.n <= y.pos, a.wf(), facts_in(a.ns@, fs@), y.fs@ == fs@,
    ensures r ==> pubs_off(a.ns@, *y, stk, *st),
{
    let mut i: usize = 0;
    while i < st.frs.len()
        invariant
            y.n <= y.pos, a.wf(), facts_in(a.ns@, fs@), y.fs@ == fs@, i <= st.frs@.len(), forall|h: int, k: int| 0 <= h < i && 0 <= k < st.frs@[h].locs@.len() ==> ((#[trigger] st.frs@[h].locs@[k]) matches LK::Pub(t, m, _) ==> beside(a.ns@, *y, stk, t, m)),
        decreases st.frs.len() - i,
    {
        let f = &st.frs[i];
        let mut k: usize = 0;
        while k < f.locs.len()
            invariant y.n <= y.pos, a.wf(), facts_in(a.ns@, fs@), y.fs@ == fs@, k <= f.locs@.len(), forall|h: int| 0 <= h < k ==> ((#[trigger] f.locs@[h]) matches LK::Pub(t, m, _) ==> beside(a.ns@, *y, stk, t, m)),
            decreases f.locs.len() - k,
        {
            if let LK::Pub(t, m, _) = f.locs[k] {
                let near = m == 0 || match down_x(a, t) { Some(c) => m as u64 <= c && c <= stk && (c - m as u64 >= y.pos || c <= y.pos - y.n as u64), None => false };
                if !near && !clear_x(a, fs, stk, t, m) { return false; }
            }
            k += 1;
        }
        i += 1;
    }
    true
}

// ---- the step ----

/// `st2` describes every pair that `st` does, where the facts `fs` hold.
#[verifier::opaque]
pub open spec fn sees(t: Tab, f: nat, fs: Seq<Fact>, n0: Seq<Node>, st: SSt, n1: Seq<Node>, st2: SSt) -> bool {
    forall|we: We, b: Bk, v: Vw, p: Pt| #![trigger begun(t, we, f, b), mir_ok(n0, st, b, v, p)]
        mir_ok(n0, st, b, v, p) && begun(t, we, f, b) && b.lay.rsp % 16 == 8 && ample(we) && facts_ok(n0, b.q, fs) ==> exists|v2: Vw| mir_ok(n1, st2, b, v2, p)
}

/// The place of object `o`, if it can have it. Refused: a place that is in no hole of the frame, or not certainly off the other seen locals; an object under the mark, whose number others know.
fn spot_x(u: &Fun, a: &mut Arena, fs: &Vec<Fact>, st: &SSt, o: usize) -> (r: Option<Sp>)
    requires old(a).wf(), st_in(old(a).ns@, *st), facts_in(old(a).ns@, fs@), o < st.obs@.len(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(y) ==> y.o == o && y.fs@ == fs@ && final(a).has(y.x) && place_ok(final(a).ns@, *u, y, *st) && y.n == total(st.obs@[o as int].cs@) && (o != st.mark.1 || st.obs@.len() == o + 1),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(a0); }
    let ob = &st.obs[o];
    let n = total_x(&ob.cs, 0)?;
    let pos = ob.pos;
    let al = ob.al;
    if !ob.live || n == 0 || n as u64 > pos || pos > u.g.stk || pos > 0x1000_0000 || !(al == 1 || al == 2 || al == 4 || al == 8 || al == 16) || (pos + 8) % (al as u64) != 0 { return None; }
    if o == st.mark.1 && st.obs.len() != o + 1 { return None; }
    let rsp = intern(a, Node::Var(V_RSP));
    let ghost a1 = *a;
    let x = bin_c(a, Op::Add, rsp, 0u64.wrapping_sub(pos), 8);
    proof { lemma_ext_trans(a0, a1, *a); lemma_x(a1, *a, rsp, x, pos); assert(ob.cs@.skip(0) =~= ob.cs@); }
    let y = Sp { o, n, pos, x, fs: Ghost(fs@) };
    proof { crate::tv_cut::lemma_facts_ext(a0, *a, fs@); }
    if !holed(u, &y) || !alone(a, fs, &y, u.g.stk, st) { return None; }
    assert(place_ok(a.ns@, *u, y, *st)) by { reveal(place_ok); }
    Some(y)
}

/// The parts of the state with the object in its place, and the object's chunks.
fn parts_x(a: &mut Arena, y: &Sp, st: &SSt) -> (r: Option<(Vec<Ck>, Vec<SFr>, Vec<Ob>)>)
    requires old(a).wf(), old(a).has(y.x), st_in(old(a).ns@, *st), y.o < st.obs@.len(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((cs, frs, obs)) ==> {
            &&& cks_in(final(a).ns@, cs@) && cks_to(final(a).ns@, *y, st.obs@[y.o as int].cs@, cs@)
            &&& frs@.len() == st.frs@.len() && forall|i: int| 0 <= i < frs@.len() ==> fr_in(final(a).ns@, #[trigger] frs@[i]) && fr_to(final(a).ns@, *y, st.frs@[i], frs@[i])
            &&& obs@.len() == st.obs@.len() - 1 && forall|j: int| 0 <= j < obs@.len() ==> cks_in(final(a).ns@, (#[trigger] obs@[j]).cs@) && ob_to(final(a).ns@, *y, st.obs@[up(j, y.o as int)], obs@[j])
        },
{
    let ghost a0 = *a;
    let cs = see_cks(a, y, &st.obs[y.o].cs)?;
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); crate::ef_seg::lemma_st_ext(a0, a1, arbitrary(), arbitrary(), *st, arbitrary()); }
    let frs = see_frs(a, y, &st.frs);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext(a0, a2); crate::ef_seg::lemma_st_ext(a0, a2, arbitrary(), arbitrary(), *st, arbitrary()); }
    let frs = frs?;
    let obs = see_obs(a, y, &st.obs);
    proof { lemma_ext_trans(a0, a2, *a); lemma_ext_trans(a1, a2, *a); }
    let obs = obs?;
    proof {
        let o = st.obs@[y.o as int];
        lemma_ob_to_ext(a1, *a, *y, o, Ob { cs, ..o });
        assert forall|i: int| 0 <= i < frs@.len() implies fr_in(a.ns@, #[trigger] frs@[i]) && fr_to(a.ns@, *y, st.frs@[i], frs@[i]) by { lemma_fr_to_ext(a2, *a, *y, st.frs@[i], frs@[i]); }
    }
    Some((cs, frs, obs))
}

/// **Object `o` gets its place.** Refused also: a pointer to another private object in it, or one far from its start.
pub fn see_x(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &mut Arena, fs: &Vec<Fact>, st: &SSt, o: usize, hint: &Vec<Wr>) -> (r: Option<SSt>)
    requires old(a).wf(), st_in(old(a).ns@, *st), facts_in(old(a).ns@, fs@), o < st.obs@.len(), f < t.funs.len(), t.funs[f as int] == *u,
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(st2) ==> st_in(final(a).ns@, st2) && st2.obs@.len() < st.obs@.len() && sees(t, f, fs@, old(a).ns@, *st, final(a).ns@, st2),
{
    let ghost a0 = *a;
    let y = spot_x(u, a, fs, st, o)?;
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); crate::ef_seg::lemma_st_ext(a0, a1, arbitrary(), arbitrary(), *st, arbitrary()); }
    let ps = parts_x(a, &y, st);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext(a0, a2); lemma_ext(a1, a2); crate::ef_seg::lemma_st_ext(a0, a2, arbitrary(), arbitrary(), *st, arbitrary()); }
    let (cs, frs, obs) = ps?;
    let al = st.obs[o].al;
    if !evens(&cs, 0, 0) || !(al % 8 == 0 || no_word(&cs)) { return None; }
    let mut log = st.log.clone();
    assert(log@ =~= st.log@);
    let ok = log_all(a, &mut log, y.x, &cs, 0, 0, hint);
    proof { lemma_ext_trans(a0, a2, *a); }
    if !ok { return None; }
    let r = SSt { frs, obs, log, mark: (st.mark.0, less_x(st.mark.1, o)), hint: st.hint.clone() };
    proof {
        assert(cs@.skip(0) =~= cs@);
        lemma_ext_trans(a1, a2, *a);
        lemma_to(a2, *a, y, cs@, *st, r);
        crate::tv_cut::lemma_facts_ext(a0, a1, fs@);
        lemma_place_ext(a1, *a, *u, y, *st);
        lemma_len_same(a.ns@, y, st.obs@[o as int].cs@, cs@);
        lemma_sees(t, f, a0, a2, *a, y, cs@, *st, r);
    }
    Some(r)
}

/// The second state is one in the larger arena too.
proof fn lemma_to(a: Arena, b: Arena, y: Sp, cs: Seq<Ck>, st: SSt, r: SSt)
    requires
        ext(a, b), a.has(y.x), y.o < st.obs@.len(), cks_in(a.ns@, cs), cks_to(a.ns@, y, st.obs@[y.o as int].cs@, cs), y.o != st.mark.1 || st.obs@.len() == y.o + 1, r.mark == (st.mark.0, less(st.mark.1, y.o)),
        r.frs@.len() == st.frs@.len(), forall|i: int| 0 <= i < r.frs@.len() ==> fr_in(a.ns@, #[trigger] r.frs@[i]) && fr_to(a.ns@, y, st.frs@[i], r.frs@[i]),
        r.obs@.len() == st.obs@.len() - 1, forall|j: int| 0 <= j < r.obs@.len() ==> cks_in(a.ns@, (#[trigger] r.obs@[j]).cs@) && ob_to(a.ns@, y, st.obs@[up(j, y.o as int)], r.obs@[j]),
    ensures
        st_to(b.ns@, y, st, r), cks_to(b.ns@, y, st.obs@[y.o as int].cs@, cs), forall|i: int| 0 <= i < r.frs@.len() ==> fr_in(b.ns@, #[trigger] r.frs@[i]),
        forall|j: int| 0 <= j < r.obs@.len() ==> cks_in(b.ns@, (#[trigger] r.obs@[j]).cs@),
{
    let o = st.obs@[y.o as int];
    assert forall|i: int| 0 <= i < cs.len() implies ck_to(b.ns@, y, o.cs@[i], #[trigger] cs[i]) by { assert(ck_in(a.ns@, cs[i])); lemma_ck_to_ext(a, b, y, o.cs@[i], cs[i]); }
    assert forall|i: int| 0 <= i < r.frs@.len() implies fr_in(b.ns@, #[trigger] r.frs@[i]) && fr_to(b.ns@, y, st.frs@[i], r.frs@[i]) by { lemma_fr_to_ext(a, b, y, st.frs@[i], r.frs@[i]); }
    assert forall|j: int| 0 <= j < r.obs@.len() implies cks_in(b.ns@, (#[trigger] r.obs@[j]).cs@) && ob_to(b.ns@, y, st.obs@[up(j, y.o as int)], r.obs@[j]) by { lemma_ob_to_ext(a, b, y, st.obs@[up(j, y.o as int)], r.obs@[j]); }
    assert(st_to(b.ns@, y, st, r)) by { reveal(st_to); }
}

/// How many bytes the chunks from `from` on have.
pub fn total_x(cs: &Vec<Ck>, from: usize) -> (r: Option<usize>)
    requires from <= cs@.len(),
    ensures r matches Some(n) ==> n == total(cs@.skip(from as int)),
    decreases cs@.len() - from,
{
    let ghost cf = cs@.skip(from as int);
    if from == cs.len() { return Some(0); }
    assert(cf[0] == cs@[from as int] && cf.drop_first() =~= cs@.skip(from + 1));
    let n = total_x(cs, from + 1)?;
    n.checked_add(cs[from].n)
}

/// The term for the place.
pub proof fn lemma_x(a1: Arena, a: Arena, rsp: usize, x: usize, pos: u64)
    requires a1.has(rsp), a1.ns@[rsp as int] == Node::Var(V_RSP), forall|q: Rho| #[trigger] val(a.ns@, q, x) == op_val(Op::Add, val(a1.ns@, q, rsp), wrap(0 - pos)),
    ensures forall|q: Rho| q.vars.len() > V_RSP ==> #[trigger] val(a.ns@, q, x) == wrap(q.vars[V_RSP as int] - pos),
{
    assert forall|q: Rho| q.vars.len() > V_RSP implies #[trigger] val(a.ns@, q, x) == wrap(q.vars[V_RSP as int] - pos) by {
        assert(val(a1.ns@, q, rsp) == q.vars[V_RSP as int]);
        lemma_add_neg(q.vars[V_RSP as int], pos);
    }
}

proof fn lemma_add_neg(r: u64, pos: u64)
    ensures op_val(Op::Add, r, wrap(0 - pos)) == wrap(r - pos),
{
}

proof fn lemma_beside_ext(a: Arena, b: Arena, y: Sp, stk: u64, t: usize, m: usize)
    requires ext(a, b), beside(a.ns@, y, stk, t, m), facts_in(a.ns@, y.fs@), a.has(t),
    ensures beside(b.ns@, y, stk, t, m),
{
    lemma_ext(a, b);
    if clear(a.ns@, y.fs@, stk, t, m) {
        assert forall|q: Rho| #[trigger] facts_ok(b.ns@, q, y.fs@) && q.vars.len() > V_RSP implies gap(wrap(q.vars[V_RSP as int] - stk), stk, val(b.ns@, q, t), m as int) by {
            crate::tv_cut::lemma_facts_ext(a, b, y.fs@);
            assert(facts_ok(a.ns@, q, y.fs@));
            lemma_ext_val(a, b, q, t);
        }
    }
}

proof fn lemma_place_ext(a: Arena, b: Arena, u: Fun, y: Sp, st: SSt)
    requires ext(a, b), a.has(y.x), place_ok(a.ns@, u, y, st), facts_in(a.ns@, y.fs@), st_in(a.ns@, st),
    ensures place_ok(b.ns@, u, y, st),
{
    reveal(place_ok);
    lemma_ext(a, b);
    assert forall|i: int, k: int| 0 <= i < st.frs@.len() && 0 <= k < st.frs@[i].locs@.len() implies ((#[trigger] st.frs@[i].locs@[k]) matches LK::Pub(t, m, _) ==> beside(b.ns@, y, u.g.stk, t, m)) by {
        if let LK::Pub(t, m, _) = st.frs@[i].locs@[k] { assert(fr_in(a.ns@, st.frs@[i])); assert(a.has(t)); lemma_beside_ext(a, b, y, u.g.stk, t, m); }
    }
    assert forall|q: Rho| q.vars.len() > V_RSP implies #[trigger] val(b.ns@, q, y.x) == wrap(q.vars[V_RSP as int] - y.pos) by { assert(val(a.ns@, q, y.x) == val(b.ns@, q, y.x)); }
}

proof fn lemma_sees(t: Tab, f: nat, a0: Arena, a5: Arena, a: Arena, y: Sp, cs: Seq<Ck>, st: SSt, st2: SSt)
    requires
        facts_in(a0.ns@, y.fs@), ext(a0, a), ext(a0, a5), ext(a5, a), st_in(a0.ns@, st), a5.has(y.x), st_to(a.ns@, y, st, st2), place_ok(a.ns@, t.funs[f as int], y, st), cks_to(a.ns@, y, st.obs@[y.o as int].cs@, cs),
        total(cs) == y.n, even(cs, 0), st.obs@[y.o as int].al % 8 == 0 || forall|k: int| 0 <= k < cs.len() ==> !((#[trigger] cs[k]).k is Word),
        logged(a5.ns@, a.ns@, cs, st.log@, st2.log@, y.x, 0),
    ensures sees(t, f, y.fs@, a0.ns@, st, a.ns@, st2),
{
    hide(mir_ok);
    hide(lmem);
    reveal(sees);
    assert forall|we: We, b: Bk, v: Vw, p: Pt| #![trigger begun(t, we, f, b), mir_ok(a0.ns@, st, b, v, p)]
        mir_ok(a0.ns@, st, b, v, p) && begun(t, we, f, b) && b.lay.rsp % 16 == 8 && ample(we) && facts_ok(a0.ns@, b.q, y.fs@) implies exists|v2: Vw| mir_ok(a.ns@, st2, b, v2, p) by {
        lemma_mir_ext(a0, a, st, b, v, p);
        crate::tv_cut::lemma_facts_ext(a0, a, y.fs@);
        assert(log_in(a0.ns@, st.log@));
        lemma_lmem_ext(a0, a5, b.q, st.log@);
        lemma_lmem_ext(a0, a, b.q, st.log@);
        lemma_ext(a5, a);
        assert(val(a.ns@, b.q, y.x) == val(a5.ns@, b.q, y.x));
        assert(sight(t, we, f, a.ns@, y, cs, st, st2, b, v, p));
        thm_sight(t, we, f, a.ns@, y, cs, st, st2, b, v, p);
    }
}

/// The place that `x` is to get has a byte of the `n` ones from `pos` below the return address on.
fn over_x(x: &Ob, pos: u64, n: u64) -> (r: bool) {
    match total_x(&x.cs, 0) { Some(k) => x.pos.saturating_sub(k as u64) < pos && pos.saturating_sub(n) < x.pos, None => false }
}

/// An object made after `o` is to get a place that `o` has bytes of: it dies first, so it goes first.
fn younger(st: &SSt, o: usize) -> (r: bool)
    requires o < st.obs@.len(),
{
    let pos = st.obs[o].pos;
    let n = match total_x(&st.obs[o].cs, 0) { Some(n) => n as u64, None => return false };
    let l = st.obs.len();
    let mut i: usize = o + 1;
    while i < l
        invariant o < i <= l, l == st.obs@.len(),
        decreases l - i,
    {
        let x = &st.obs[i];
        if x.live && x.pos > 0 && over_x(x, pos, n) { return true; }
        i += 1;
    }
    false
}

/// Nothing has been written to the object, and no other one holds a pointer to it: what is to run now cannot know of it. It may be that its place is lent to the function after that, for its result.
fn blank(st: &SSt, o: usize) -> (r: bool)
    requires o < st.obs@.len(),
{
    let cs = &st.obs[o].cs;
    let mut i: usize = 0;
    while i < cs.len()
        decreases cs.len() - i,
    {
        if !matches!(cs[i].k, CK::Un) { return false; }
        i += 1;
    }
    let mut j: usize = 0;
    while j < st.obs.len()
        decreases st.obs.len() - j,
    {
        let cs = &st.obs[j].cs;
        let mut i: usize = 0;
        while i < cs.len()
            decreases cs.len() - i,
        {
            if let CK::Own { ob, .. } = cs[i].k { if ob == o { return false; } }
            i += 1;
        }
        j += 1;
    }
    true
}

/// The first object from `o` on that can get its place now, with it there; `sole`: of those whose place no younger one is to get. `but`: so many bytes below the return address, and how many of them, lie
/// what is lent to a function that is about to run, which nothing may be seen in; nor is what is `blank` then.
pub fn see_next(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &mut Arena, fs: &Vec<Fact>, st: &SSt, o: usize, sole: bool, but: Option<(u64, u64)>, hint: &Vec<Wr>) -> (r: Option<SSt>)
    requires old(a).wf(), st_in(old(a).ns@, *st), facts_in(old(a).ns@, fs@), f < t.funs.len(), t.funs[f as int] == *u,
    ensures final(a).wf(), ext(*old(a), *final(a)), r is None ==> *final(a) == *old(a), r matches Some(st2) ==> st_in(final(a).ns@, st2) && st2.obs@.len() < st.obs@.len() && sees(t, f, fs@, old(a).ns@, *st, final(a).ns@, st2),
    decreases st.obs@.len() - o,
{
    proof { lemma_ext_refl(*a); }
    if o >= st.obs.len() { return None; }
    if st.obs[o].live && st.obs[o].pos > 0 && !(sole && younger(st, o)) && !(match but { Some((p, n)) => over_x(&st.obs[o], p, n) || blank(st, o), None => false }) {
        // a refusal leaves no terms behind
        let mut b = arena_clone(a);
        assert(b.ns@ == a.ns@);
        if let Some(r) = see_x(Ghost(t), Ghost(f), u, &mut b, fs, st, o, hint) { *a = b; return Some(r); }
    }
    see_next(Ghost(t), Ghost(f), u, a, fs, st, o + 1, sole, but, hint)
}

/// An object that can get its place now, with it there.
pub fn see_any(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &mut Arena, fs: &Vec<Fact>, st: &SSt, but: Option<(u64, u64)>, hint: &Vec<Wr>) -> (r: Option<SSt>)
    requires old(a).wf(), st_in(old(a).ns@, *st), facts_in(old(a).ns@, fs@), f < t.funs.len(), t.funs[f as int] == *u,
    ensures final(a).wf(), ext(*old(a), *final(a)), r is None ==> *final(a) == *old(a), r matches Some(st2) ==> st_in(final(a).ns@, st2) && st2.obs@.len() < st.obs@.len() && sees(t, f, fs@, old(a).ns@, *st, final(a).ns@, st2),
{
    match see_next(Ghost(t), Ghost(f), u, a, fs, st, 0, true, but, hint) { Some(r) => Some(r), None => see_next(Ghost(t), Ghost(f), u, a, fs, st, 0, false, but, hint) }
}

} // verus!
