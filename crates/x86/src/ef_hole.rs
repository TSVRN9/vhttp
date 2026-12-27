//! **What MIR has alive is off a hole of the frame where no local lies** (docs/x86/calls.md §2.4a). A callee has written its result there, or the machine something that MIR has yet to write, and the
//! machine reads on through a pointer out of it, whose object is not said to lie elsewhere. `Node::Live` does not say so either: a hole is counted with what may be alive (`ef_cut::may_has`), since
//! a local may get its place there later on.
//!
//! But what a block of MIR reads is alive when it reads it, and at that time no object is in the hole. The facts that a block shows (`ef_ahead`) hold whatever `Rho::lv` is, as long as it has the bytes of
//! all objects that there are. So they are asked for under a valuation whose `lv` is less those of the hole: a place that is alive there is off them, and that is a fact about two addresses.
use crate::ef_act::{Fun, Rd, Tab};
#[cfg(verus_keep_ghost)]
use crate::ef_ahead::{ahead, breaks};
use crate::ef_ahead::ahead_x;
#[cfg(verus_keep_ghost)]
use crate::ef_alike::turned;
use crate::ef_block::Reads;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{begun, We};
#[cfg(verus_keep_ghost)]
use crate::ef_few::ample;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_led::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
use crate::ef_see::{alone, down_x, holed};
use crate::ef_sight::Sp;
#[cfg(verus_keep_ghost)]
use crate::ef_sight::{bare_ok, lemma_heap_now, lemma_off_all, lemma_site, vs};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::private;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{extent, mem_rep, obj_rep, off, seen, within};
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_mem::Wr;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::{lmem, log_in, wr_in};
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{Cfg, EFr, EOut, Er, Mem, Pl, St, AB, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx as Dump;
use vstd::prelude::*;

verus! {

// ---- terms that do not ask what is alive ----

/// `d` marks terms that have no `Node::Live` in them.
#[verifier::opaque]
pub open spec fn marks(ns: Seq<Node>, d: Seq<bool>) -> bool {
    d.len() == ns.len() && forall|i: int| 0 <= i < d.len() && #[trigger] d[i] ==> match ns[i] {
        Node::Live(_, _) => false,
        Node::Bin(_, x, y) | Node::Can(_, x, y) => (x < i ==> d[x as int]) && (y < i ==> d[y as int]),
        Node::Low(_, x) | Node::Load(_, x) => x < i ==> d[x as int],
        _ => true,
    }
}

pub open spec fn marked(d: Seq<bool>, i: usize) -> bool { i < d.len() && d[i as int] }

/// The valuations differ in what is alive only.
pub open spec fn but_lv(q: Rho, q2: Rho) -> bool { q2.vars == q.vars && q2.mem == q.mem && q2.vals == q.vals && q2.gs == q.gs && q2.cs == q.cs && q2.may == q.may }

/// Term `i` is the same under both.
pub open spec fn one(ns: Seq<Node>, q: Rho, q2: Rho, i: usize) -> bool { val(ns, q2, i) == val(ns, q, i) }

proof fn lemma_one(ns: Seq<Node>, d: Seq<bool>, q: Rho, q2: Rho, i: usize)
    requires marks(ns, d), marked(d, i), but_lv(q, q2),
    ensures one(ns, q, q2, i),
    decreases i,
{
    assert(match ns[i as int] {
        Node::Live(_, _) => false,
        Node::Bin(_, x, y) | Node::Can(_, x, y) => (x < i ==> d[x as int]) && (y < i ==> d[y as int]),
        Node::Low(_, x) | Node::Load(_, x) => x < i ==> d[x as int],
        _ => true,
    }) by { reveal(marks); assert(d[i as int]); }
    assert(d.len() == ns.len()) by { reveal(marks); }
    match ns[i as int] {
        Node::Bin(_, x, y) | Node::Can(_, x, y) => { if x < i && y < i { lemma_one(ns, d, q, q2, x); lemma_one(ns, d, q, q2, y); } },
        Node::Low(_, x) | Node::Load(_, x) => { if x < i { lemma_one(ns, d, q, q2, x); } },
        _ => {},
    }
}

/// The marks of the arena.
fn marks_x(a: &Arena) -> (d: Vec<bool>)
    ensures marks(a.ns@, d@),
{
    let mut d: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    let n = a.ns.len();
    proof { assert(marks(a.ns@.take(0), d@)) by { reveal(marks); } }
    while i < n
        invariant i <= n == a.ns@.len(), d@.len() == i, marks(a.ns@.take(i as int), d@),
        decreases n - i,
    {
        let ghost d0 = d@;
        let r = match a.ns[i] {
            Node::Live(_, _) => false,
            Node::Bin(_, x, y) | Node::Can(_, x, y) => (x >= i || d[x]) && (y >= i || d[y]),
            Node::Low(_, x) | Node::Load(_, x) => x >= i || d[x],
            _ => true,
        };
        d.push(r);
        proof {
            let (s0, s1) = (a.ns@.take(i as int), a.ns@.take(i + 1));
            assert(marks(s1, d@)) by {
                reveal(marks);
                assert forall|k: int| 0 <= k < d@.len() && #[trigger] d@[k] implies match s1[k] {
                    Node::Live(_, _) => false,
                    Node::Bin(_, x, y) | Node::Can(_, x, y) => (x < k ==> d@[x as int]) && (y < k ==> d@[y as int]),
                    Node::Low(_, x) | Node::Load(_, x) => x < k ==> d@[x as int],
                    _ => true,
                } by { if k < i { assert(s1[k] == s0[k]); assert(d0[k]); } }
            }
        }
        i += 1;
    }
    proof { assert(a.ns@.take(n as int) =~= a.ns@); }
    d
}

fn is_marked(d: &Vec<bool>, i: usize) -> (r: bool)
    ensures r == marked(d@, i),
{ i < d.len() && d[i] }

// ---- a state of such terms ----

pub open spec fn pk_by(d: Seq<bool>, k: PK) -> bool { match k { PK::Word(t) => marked(d, t), PK::Own { off, .. } => marked(d, off) } }

pub open spec fn pl_by(d: Seq<bool>, p: SPl) -> bool { pk_by(d, p.p) && (p.meta matches Some(e) ==> pk_by(d, e)) }

pub open spec fn fr_by(d: Seq<bool>, f: SFr) -> bool { (forall|i: int| 0 <= i < f.locs@.len() ==> ((#[trigger] f.locs@[i]) matches LK::Pub(t, _, _) ==> marked(d, t))) && (f.dest matches Some(p) ==> pl_by(d, p)) }

pub open spec fn ck_by(d: Seq<bool>, c: Ck) -> bool { match c.k { CK::Un | CK::Any => true, CK::Int(t) | CK::Word(t) | CK::Nil(t) => marked(d, t), CK::Own { off, .. } => marked(d, off) } }

pub open spec fn cks_by(d: Seq<bool>, cs: Seq<Ck>) -> bool { forall|i: int| 0 <= i < cs.len() ==> ck_by(d, #[trigger] cs[i]) }

pub open spec fn log_by(d: Seq<bool>, l: Seq<Wr>) -> bool { forall|i: int| 0 <= i < l.len() ==> marked(d, (#[trigger] l[i]).at) && marked(d, l[i].t) }

#[verifier::opaque]
pub open spec fn st_by(d: Seq<bool>, st: SSt) -> bool {
    &&& forall|i: int| 0 <= i < st.frs@.len() ==> fr_by(d, #[trigger] st.frs@[i])
    &&& forall|i: int| 0 <= i < st.obs@.len() ==> cks_by(d, (#[trigger] st.obs@[i]).cs@)
    &&& log_by(d, st.log@)
}

fn pk_by_x(d: &Vec<bool>, k: &PK) -> (r: bool)
    ensures r ==> pk_by(d@, *k),
{ match k { PK::Word(t) => is_marked(d, *t), PK::Own { off, .. } => is_marked(d, *off) } }

fn pl_by_x(d: &Vec<bool>, p: &SPl) -> (r: bool)
    ensures r ==> pl_by(d@, *p),
{ pk_by_x(d, &p.p) && match &p.meta { Some(e) => pk_by_x(d, e), None => true } }

fn fr_by_x(d: &Vec<bool>, f: &SFr) -> (r: bool)
    ensures r ==> fr_by(d@, *f),
{
    let mut i: usize = 0;
    while i < f.locs.len()
        invariant i <= f.locs@.len(), forall|j: int| 0 <= j < i ==> ((#[trigger] f.locs@[j]) matches LK::Pub(t, _, _) ==> marked(d@, t)),
        decreases f.locs.len() - i,
    {
        if let LK::Pub(t, _, _) = f.locs[i] { if !is_marked(d, t) { return false; } }
        i += 1;
    }
    match &f.dest { Some(p) => pl_by_x(d, p), None => true }
}

fn cks_by_x(d: &Vec<bool>, cs: &Vec<Ck>) -> (r: bool)
    ensures r ==> cks_by(d@, cs@),
{
    let mut i: usize = 0;
    while i < cs.len()
        invariant i <= cs@.len(), forall|j: int| 0 <= j < i ==> ck_by(d@, #[trigger] cs@[j]),
        decreases cs.len() - i,
    {
        let ok = match cs[i].k { CK::Un | CK::Any => true, CK::Int(t) | CK::Word(t) | CK::Nil(t) => is_marked(d, t), CK::Own { off, .. } => is_marked(d, off) };
        if !ok { return false; }
        i += 1;
    }
    true
}

fn st_by_x(d: &Vec<bool>, st: &SSt) -> (r: bool)
    ensures r ==> st_by(d@, *st),
{
    let mut i: usize = 0;
    while i < st.frs.len()
        invariant i <= st.frs@.len(), forall|j: int| 0 <= j < i ==> fr_by(d@, #[trigger] st.frs@[j]),
        decreases st.frs.len() - i,
    {
        if !fr_by_x(d, &st.frs[i]) { return false; }
        i += 1;
    }
    let mut i: usize = 0;
    while i < st.obs.len()
        invariant i <= st.obs@.len(), forall|j: int| 0 <= j < i ==> cks_by(d@, (#[trigger] st.obs@[j]).cs@),
        decreases st.obs.len() - i,
    {
        if !cks_by_x(d, &st.obs[i].cs) { return false; }
        i += 1;
    }
    let mut i: usize = 0;
    while i < st.log.len()
        invariant i <= st.log@.len(), forall|j: int| 0 <= j < i ==> marked(d@, (#[trigger] st.log@[j]).at) && marked(d@, st.log@[j].t),
        decreases st.log.len() - i,
    {
        if !is_marked(d, st.log[i].at) || !is_marked(d, st.log[i].t) { return false; }
        i += 1;
    }
    proof { reveal(st_by); }
    true
}

// ---- it means the same ----

proof fn lemma_cks_by(v: Vw, ns: Seq<Node>, d: Seq<bool>, q: Rho, q2: Rho, cs: Seq<Ck>, bs: Seq<AB>)
    requires cks_ok(v, ns, q, cs, bs), marks(ns, d), but_lv(q, q2), cks_by(d, cs),
    ensures cks_ok(v, ns, q2, cs, bs),
    decreases cs.len(),
{
    if cs.len() > 0 {
        assert(ck_by(d, cs[0]));
        match cs[0].k { CK::Int(t) | CK::Word(t) | CK::Nil(t) => lemma_one(ns, d, q, q2, t), CK::Own { off, .. } => lemma_one(ns, d, q, q2, off), _ => {} }
        assert(ck_ok(v, ns, q2, cs[0], bs.take(cs[0].n as int)));
        assert(cks_by(d, cs.drop_first())) by { assert forall|i: int| 0 <= i < cs.len() - 1 implies ck_by(d, #[trigger] cs.drop_first()[i]) by { assert(ck_by(d, cs[i + 1])); } }
        lemma_cks_by(v, ns, d, q, q2, cs.drop_first(), bs.skip(cs[0].n as int));
    }
}

proof fn lemma_tells_by(ns: Seq<Node>, d: Seq<bool>, q: Rho, q2: Rho, cs: Seq<Ck>, g: Told, o: int)
    requires tells(ns, q, cs, g, o), marks(ns, d), but_lv(q, q2), cks_by(d, cs),
    ensures tells(ns, q2, cs, g, o),
    decreases cs.len(),
{
    if cs.len() > 0 {
        assert(ck_by(d, cs[0]));
        match cs[0].k { CK::Word(t) => lemma_one(ns, d, q, q2, t), CK::Own { off, .. } => lemma_one(ns, d, q, q2, off), _ => {} }
        assert(cks_by(d, cs.drop_first())) by { assert forall|i: int| 0 <= i < cs.len() - 1 implies ck_by(d, #[trigger] cs.drop_first()[i]) by { assert(ck_by(d, cs[i + 1])); } }
        lemma_tells_by(ns, d, q, q2, cs.drop_first(), g, o + cs[0].n);
    }
}

proof fn lemma_pk_by(v: Vw, ns: Seq<Node>, d: Seq<bool>, q: Rho, q2: Rho, k: PK, p: PV)
    requires marks(ns, d), but_lv(q, q2), pk_by(d, k), pk_ok(v, ns, q, k, p),
    ensures pk_ok(v, ns, q2, k, p),
{
    match k { PK::Word(t) => lemma_one(ns, d, q, q2, t), PK::Own { off, .. } => lemma_one(ns, d, q, q2, off) }
}

proof fn lemma_fr_by(v: Vw, ns: Seq<Node>, d: Seq<bool>, q: Rho, q2: Rho, s: SFr, f: EFr)
    requires fr_ok(v, ns, q, s, f), marks(ns, d), but_lv(q, q2), fr_by(d, s),
    ensures fr_ok(v, ns, q2, s, f),
{
    assert forall|i: int| 0 <= i < f.locs.len() implies loc_ok(v, ns, q2, #[trigger] s.locs@[i], f.locs[i]) by {
        assert(loc_ok(v, ns, q, s.locs@[i], f.locs[i]));
        if let LK::Pub(t, _, _) = s.locs@[i] { lemma_one(ns, d, q, q2, t); }
    }
    if !s.out {
        if let (Some(e), Some(p)) = (s.dest, f.dest) {
            lemma_pk_by(v, ns, d, q, q2, e.p, p.p);
            if let (Some(x), Some(y)) = (e.meta, p.meta) { lemma_pk_by(v, ns, d, q, q2, x, y); }
        }
    }
}

proof fn lemma_log_by(ns: Seq<Node>, d: Seq<bool>, q: Rho, q2: Rho, l: Seq<Wr>)
    requires marks(ns, d), but_lv(q, q2), log_by(d, l),
    ensures lmem(ns, q2, l) == lmem(ns, q, l),
    decreases l.len(),
{
    if l.len() > 0 {
        assert(marked(d, l[l.len() - 1].at));
        assert(log_by(d, l.drop_last())) by { assert forall|i: int| 0 <= i < l.len() - 1 implies marked(d, (#[trigger] l.drop_last()[i]).at) && marked(d, l.drop_last()[i].t) by { assert(marked(d, l[i].at)); } }
        lemma_log_by(ns, d, q, q2, l.drop_last());
        lemma_one(ns, d, q, q2, l.last().at);
        lemma_one(ns, d, q, q2, l.last().t);
    }
}

proof fn lemma_obs_by(v: Vw, ns: Seq<Node>, d: Seq<bool>, q: Rho, q2: Rho, obs: Seq<Ob>)
    requires obs_ok(v, ns, q, obs), marks(ns, d), but_lv(q, q2), forall|i: int| 0 <= i < obs.len() ==> cks_by(d, (#[trigger] obs[i]).cs@),
    ensures obs_ok(v, ns, q2, obs),
{
    assert forall|i: int| 0 <= i < obs.len() && obs[i].live implies cks_ok(v, ns, q2, #[trigger] obs[i].cs@, v.mem.objs[v.ob[i] as int].bytes) by {
        assert(private(v.mem, v.l, v.ob[i]));
        lemma_cks_by(v, ns, d, q, q2, obs[i].cs@, v.mem.objs[v.ob[i] as int].bytes);
    }
}

proof fn lemma_frs_by(v: Vw, ns: Seq<Node>, d: Seq<bool>, q: Rho, q2: Rho, frs: Seq<SFr>, stk: Seq<EFr>, lo: nat)
    requires marks(ns, d), but_lv(q, q2), forall|i: int| 0 <= i < frs.len() ==> fr_by(d, #[trigger] frs[i]), forall|i: int| 0 <= i < frs.len() ==> fr_ok(v, ns, q, #[trigger] frs[i], stk[lo + i]),
    ensures forall|i: int| 0 <= i < frs.len() ==> fr_ok(v, ns, q2, #[trigger] frs[i], stk[lo + i]),
{
    assert forall|i: int| 0 <= i < frs.len() implies fr_ok(v, ns, q2, #[trigger] frs[i], stk[lo + i]) by { lemma_fr_by(v, ns, d, q, q2, frs[i], stk[lo + i]); }
}

proof fn lemma_st_by(x: crate::ef_state::Cx, ns: Seq<Node>, d: Seq<bool>, q: Rho, q2: Rho, st: SSt, c: Cfg)
    requires st_ok(x, ns, q, st, c), marks(ns, d), but_lv(q, q2), st_by(d, st),
    ensures st_ok(x, ns, q2, st, c),
{
    assert(log_by(d, st.log@) && (forall|i: int| 0 <= i < st.frs@.len() ==> fr_by(d, #[trigger] st.frs@[i])) && forall|i: int| 0 <= i < st.obs@.len() ==> cks_by(d, (#[trigger] st.obs@[i]).cs@)) by { reveal(st_by); }
    lemma_log_by(ns, d, q, q2, st.log@);
    lemma_frs_by(x.v, ns, d, q, q2, st.frs@, c.stk, x.low.len());
    lemma_obs_by(x.v, ns, d, q, q2, st.obs@);
}

proof fn lemma_own_by(v: Vw, nu: Map<(Mem, PV), Seq<u8>>, ns: Seq<Node>, d: Seq<bool>, q: Rho, q2: Rho, st: SSt)
    requires told_own(v, nu, ns, q, st.obs@), marks(ns, d), but_lv(q, q2), st_by(d, st),
    ensures told_own(v, nu, ns, q2, st.obs@),
{
    hide(tells);
    reveal(told_own);
    reveal(st_by);
    let obs = st.obs@;
    assert(spots_of(q2, obs) =~= spots_of(q, obs));
    assert forall|p: PV, i: int| #![trigger nu.contains_key((v.mem, p)), v.ob[i]] nu.contains_key((v.mem, p)) && 0 <= i < obs.len() && obs[i].live
        implies (ctmir::sem_eff::target(v.mem, p, 0) matches Some((id, e)) ==> (id == v.ob[i] ==> tells(ns, q2, obs[i].cs@, mask(v.mem.objs[id as int].bytes, nu[(v.mem, p)], e, spots_of(q2, obs)), 0))) by {
        if let Some((id, e)) = ctmir::sem_eff::target(v.mem, p, 0) {
            if id == v.ob[i] { lemma_tells_by(ns, d, q, q2, obs[i].cs@, mask(v.mem.objs[id as int].bytes, nu[(v.mem, p)], e, spots_of(q, obs)), 0); }
        }
    }
}

/// MIR is where it was, whatever else is counted as alive.
proof fn lemma_mir_by(ns: Seq<Node>, d: Seq<bool>, st: SSt, b: Bk, q2: Rho, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p), marks(ns, d), but_lv(b.q, q2), st_by(d, st), reach(turned(b, q2), v),
    ensures mir_ok(ns, st, turned(b, q2), v, p),
{
    let b2 = turned(b, q2);
    assert(log_by(d, st.log@)) by { reveal(st_by); }
    lemma_log_by(ns, d, b.q, q2, st.log@);
    lemma_st_by(cx_of(b, v), ns, d, b.q, q2, st, p.c);
    lemma_own_by(v, p.ch.nu, ns, d, b.q, q2, st);
    assert(pinned(b2)) by { reveal(pinned); }
    assert(calm(b2, v));
    assert(cx_of(b2, v) == cx_of(b, v));
}

// ---- the hole ----

/// `q` without the `n` bytes at `a` among what is alive.
pub open spec fn less_lv(q: Rho, a: u64, n: usize) -> Rho { Rho { lv: q.lv.difference(ISet::new(|x: u64| a <= x < a + n)), ..q } }

/// No object has a byte of the place, so all are still counted.
proof fn lemma_less(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, st: SSt, b: Bk, v: Vw, p: Pt)
    requires facts_ok(ns, b.q, y.fs@), mir_ok(ns, st, b, v, p), begun(t, we, f, b), ample(we), bare_ok(ns, t.funs[f as int], y, st),
    ensures reach(turned(b, less_lv(b.q, val(ns, b.q, y.x), y.n)), v),
{
    hide(mem_rep);
    let (s, a) = (vs(ns, b, v, st), val(ns, b.q, y.x));
    let b2 = turned(b, less_lv(b.q, a, y.n));
    lemma_site(t, we, f, ns, y, st, b);
    if v.l.heap { lemma_heap_now(t, we, f, ns, st, b, v, p); }
    crate::ef_store::lemma_st_facts(cx_of(b, v), ns, b.q, st, p.c);
    lemma_off_all(t, we, f, ns, y, st, b, v, p, s);
    assert forall|k: nat, x: u64| #[trigger] on_obj(v.mem, v.l, k, x) implies b2.q.may.contains((x, false)) && b2.q.lv.contains(x) && (v.mem.objs[k as int].wr ==> b2.q.may.contains((x, true))) && (b2.lent.contains(x) ==> k >= b2.since && b2.sees) by {
        assert(seen(v.mem, v.l, k));
        crate::ef_leaf::lemma_extent(v.kn, v.mem, v.l, s, k);
        assert(off(extent(v.mem, v.l, k), (a as int, y.n as int)));
    }
    assert forall|k: nat, c: nat, x: u64| #[trigger] on_copy(v.kn, v.mem, k, c, x) implies b2.q.may.contains((x, false)) && b2.q.lv.contains(x) && !b2.lent.contains(x) by {
        lemma_copy_off(v, s, k, c, x);
        if a <= x < a + y.n { assert(crate::ef_sight::free_at(t.funs[f as int], b, x)); assert(b.s0.wr.contains(x)); }
    }
}

/// A byte of a read-only global may not be written.
proof fn lemma_copy_off(v: Vw, s: crate::state::MState, k: nat, c: nat, x: u64)
    requires mem_rep(v.kn, v.mem, v.l, s), on_copy(v.kn, v.mem, k, c, x),
    ensures !s.wr.contains(x),
{
    let o = v.mem.objs[k as int];
    assert(obj_rep(v.kn, v.mem, v.l, o, c, s));
    let i = x - c;
    crate::ef_place::lemma_wrap_id(x);
    assert(!s.wr.contains(wrap(c + i)));
}

/// The facts `f2` hold where `f1` do, if each place that `es` names is off the `n` bytes at `y.x`.
pub open spec fn off_them(ns: Seq<Node>, q: Rho, es: Seq<Rd>, x: usize, n: usize) -> bool { forall|i: int| 0 <= i < es.len() ==> crate::ef_left::clear_of(val(ns, q, (#[trigger] es[i]).t), es[i].h, val(ns, q, x), n as u64) }

/// `es` are places that some of the facts `g` say are alive, and that no `Node::Live` is part of.
#[verifier::opaque]
pub open spec fn alive_by(ns: Seq<Node>, d: Seq<bool>, g: Seq<Fact>, es: Seq<Rd>) -> bool {
    forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).h > 0 && marked(d, es[i].t) && forall|q: Rho| #[trigger] facts_ok(ns, q, g) ==> lv_at(q.lv, val(ns, q, es[i].t), es[i].h)
}

/// **MIR's block says so, or is undefined.** `g0` are facts with no `Node::Live` in them, `g1` those of the block after them.
proof fn lemma_off(w: Side, t: Tab, we: We, f: nat, a: Arena, a1: Arena, d: Seq<bool>, d1: Seq<bool>, y: Sp, st: SSt, g0: Seq<Fact>, g1: Seq<Fact>, es: Seq<Rd>, b: Bk, v: Vw, p: Pt)
    requires
        facts_ok(a.ns@, b.q, y.fs@), mir_ok(a.ns@, st, b, v, p), begun(t, we, f, b), ample(we), knows(w, b), bare_ok(a.ns@, t.funs[f as int], y, st), y.n <= u64::MAX,
        ext(a, a1), marks(a.ns@, d), st_by(d, st), forall|i: int| 0 <= i < g0.len() ==> marked(d, (#[trigger] g0[i]).t), facts_ok(a.ns@, b.q, g0),
        ahead(w, a.ns@, g0, st, a1.ns@, g1), marks(a1.ns@, d1), alive_by(a1.ns@, d1, g1, es), a.has(y.x),
    ensures off_them(a1.ns@, b.q, es, y.x, y.n) || breaks(w, p),
{
    hide(mir_ok);
    let at = val(a.ns@, b.q, y.x);
    let q2 = less_lv(b.q, at, y.n);
    let b2 = turned(b, q2);
    lemma_less(t, we, f, a.ns@, y, st, b, v, p);
    lemma_mir_by(a.ns@, d, st, b, q2, v, p);
    assert(facts_ok(a.ns@, q2, g0)) by { assert forall|i: int| 0 <= i < g0.len() implies val(a.ns@, q2, (#[trigger] g0[i]).t) == g0[i].v by { lemma_one(a.ns@, d, b.q, q2, g0[i].t); } }
    assert(facts_ok(a1.ns@, q2, g1) || breaks(w, p)) by { reveal(ahead); assert(mir_ok(a.ns@, st, b2, v, p)); assert(knows(w, b2)); }
    if !breaks(w, p) {
        assert(at + y.n <= u64::MAX) by { reveal(mir_ok); lemma_low(t, we, f, a.ns@, y, st, b); }
        lemma_ext_val(a, a1, b.q, y.x);
        assert forall|i: int| 0 <= i < es.len() implies crate::ef_left::clear_of(val(a1.ns@, b.q, (#[trigger] es[i]).t), es[i].h, val(a1.ns@, b.q, y.x), y.n as u64) by {
            assert(marked(d1, es[i].t) && es[i].h > 0 && lv_at(q2.lv, val(a1.ns@, q2, es[i].t), es[i].h)) by { reveal(alive_by); }
            lemma_one(a1.ns@, d1, b.q, q2, es[i].t);
            lemma_apart(q2, b.q, at, y.n, val(a1.ns@, b.q, es[i].t), es[i].h);
        }
    }
}

proof fn lemma_low(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, st: SSt, b: Bk)
    requires begun(t, we, f, b), ample(we), bare_ok(ns, t.funs[f as int], y, st), pinned(b),
    ensures val(ns, b.q, y.x) + y.n <= u64::MAX,
{
    lemma_site(t, we, f, ns, y, st, b);
}

proof fn lemma_apart(q2: Rho, q: Rho, a: u64, n: usize, p: u64, h: u64)
    requires q2 == less_lv(q, a, n), lv_at(q2.lv, p, h), h > 0, n > 0, a + n <= u64::MAX,
    ensures crate::ef_left::clear_of(p, h, a, n as u64),
{
    if !(p + h <= a || a + n <= p) {
        let x = if p >= a { p } else { a };
        assert(q2.lv.contains(x));
        assert(a <= x < a + n);
    }
}

// ---- the code ----

/// Where the facts `f0` hold and MIR is as `st` says, `f1` hold too, or MIR's next step is undefined.
#[verifier::opaque]
pub open spec fn off_now(w: Side, t: Tab, f: nat, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>) -> bool {
    forall|we: We, b: Bk, v: Vw, p: Pt| #![trigger begun(t, we, f, b), mir_ok(n0, st, b, v, p)]
        mir_ok(n0, st, b, v, p) && begun(t, we, f, b) && ample(we) && knows(w, b) && facts_ok(n0, b.q, f0) ==> facts_ok(n1, b.q, f1) || breaks(w, p)
}

/// How far down from the entry's `rsp` the writes of `log` in hole `h` begin, and how many bytes on they end.
fn region(a: &Arena, h: &Hole, log: &Vec<Wr>) -> (r: Option<(u64, u64)>) {
    let mut i: usize = 0;
    let (mut hi, mut lo): (u64, u64) = (0, u64::MAX);
    while i < log.len()
        decreases log.len() - i,
    {
        let n = log[i].n as u64;
        if let Some(o) = down_x(a, log[i].at) {
            if o <= h.off && n <= o && h.n <= h.off && o - n >= h.off - h.n {
                if o > hi { hi = o; }
                if o - n < lo { lo = o - n; }
            }
        }
        i += 1;
    }
    if lo < hi { Some((hi, hi - lo)) } else { None }
}

/// The facts of `fs` that have no `Node::Live` in them.
fn still_facts(d: &Vec<bool>, fs: &Vec<Fact>, Ghost(ns): Ghost<Seq<Node>>) -> (r: Vec<Fact>)
    requires facts_in(ns, fs@),
    ensures facts_in(ns, r@), forall|i: int| 0 <= i < r@.len() ==> marked(d@, (#[trigger] r@[i]).t), forall|q: Rho| #[trigger] facts_ok(ns, q, fs@) ==> facts_ok(ns, q, r@),
{
    let mut r: Vec<Fact> = Vec::new();
    let mut i: usize = 0;
    while i < fs.len()
        invariant i <= fs@.len(), facts_in(ns, fs@), facts_in(ns, r@), forall|j: int| 0 <= j < r@.len() ==> marked(d@, (#[trigger] r@[j]).t), forall|q: Rho| #[trigger] facts_ok(ns, q, fs@) ==> facts_ok(ns, q, r@),
        decreases fs.len() - i,
    {
        if is_marked(d, fs[i].t) {
            let ghost r0 = r@;
            r.push(Fact { t: fs[i].t, v: fs[i].v });
            proof {
                assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs@) implies facts_ok(ns, q, r@) by {
                    assert(facts_ok(ns, q, r0));
                    assert(val(ns, q, fs@[i as int].t) == fs@[i as int].v);
                    assert forall|j: int| 0 <= j < r@.len() implies val(ns, q, (#[trigger] r@[j]).t) == r@[j].v by { if j < r0.len() { assert(r@[j] == r0[j]); } }
                }
            }
        }
        i += 1;
    }
    r
}

/// So many places at once.
const PLACES: usize = 24;

proof fn lemma_alive_more(ns: Seq<Node>, d: Seq<bool>, g: Seq<Fact>, es: Seq<Rd>, e: Rd)
    requires alive_by(ns, d, g, es), e.h > 0, marked(d, e.t), forall|q: Rho| #[trigger] facts_ok(ns, q, g) ==> lv_at(q.lv, val(ns, q, e.t), e.h),
    ensures alive_by(ns, d, g, es.push(e)),
{
    reveal(alive_by);
    let e1 = es.push(e);
    assert forall|j: int| 0 <= j < e1.len() implies (#[trigger] e1[j]).h > 0 && marked(d, e1[j].t) && forall|q: Rho| #[trigger] facts_ok(ns, q, g) ==> lv_at(q.lv, val(ns, q, e1[j].t), e1[j].h) by {
        if j < es.len() { assert(e1[j] == es[j]); }
    }
}

/// The places that the facts `g` say are alive, but those of the frame.
fn alive_all(a: &Arena, d: &Vec<bool>, g: &Vec<Fact>) -> (es: Vec<Rd>)
    requires a.wf(), facts_in(a.ns@, g@),
    ensures alive_by(a.ns@, d@, g@, es@), crate::ef_apart::es_in(a.ns@, es@), forall|i: int| 0 <= i < es@.len() ==> (#[trigger] es@[i]).h > 0,
{
    let mut es: Vec<Rd> = Vec::new();
    let mut i: usize = 0;
    proof { assert(alive_by(a.ns@, d@, g@, es@)) by { reveal(alive_by); } }
    while i < g.len() && es.len() < PLACES
        invariant i <= g@.len(), a.wf(), facts_in(a.ns@, g@), alive_by(a.ns@, d@, g@, es@), crate::ef_apart::es_in(a.ns@, es@),
        decreases g.len() - i,
    {
        proof { assert(a.has(g@[i as int].t)); }
        if let Some((p, n)) = crate::ef_lent::alive_at(a, &g[i]) {
            if is_marked(d, p) && down_x(a, p).is_none() && as_const(a, p).is_none() {
                proof {
                    assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, g@) implies lv_at(q.lv, val(a.ns@, q, p), n) by { assert(val(a.ns@, q, g@[i as int].t) == g@[i as int].v); }
                    lemma_alive_more(a.ns@, d@, g@, es@, Rd { t: p, n: 0, w: None, h: n });
                }
                es.push(Rd { t: p, n: 0, w: None, h: n });
            }
        }
        i += 1;
    }
    proof { reveal(alive_by); }
    es
}

/// `gs` holds where `fs` does and the places are off the `n` bytes at `x`.
pub open spec fn told_off(ns: Seq<Node>, fs: Seq<Fact>, es: Seq<Rd>, x: usize, n: usize, gs: Seq<Fact>) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) && off_them(ns, q, es, x, n) ==> facts_ok(ns, q, gs) }

/// `x - y < z` is false.
fn gap(a: &mut Arena, x: usize, y: usize, z: usize) -> (f: Fact)
    requires old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(z),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), f.t < final(a).ns@.len(), f.v == 0,
        forall|q: Rho| wrap(val(old(a).ns@, q, x) - val(old(a).ns@, q, y)) >= val(old(a).ns@, q, z) ==> #[trigger] val(final(a).ns@, q, f.t) == 0,
{
    let ghost a0 = *a;
    let d = intern(a, Node::Bin(Op::Sub, x, y));
    let ghost a1 = *a;
    let t = intern(a, Node::Bin(Op::Lt, d, z));
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| wrap(val(a0.ns@, q, x) - val(a0.ns@, q, y)) >= val(a0.ns@, q, z) implies #[trigger] val(a.ns@, q, t) == 0 by {
            lemma_ext_val(a0, a1, q, x);
            lemma_ext_val(a0, a1, q, y);
            lemma_ext_val(a0, a1, q, z);
            lemma_ext_val(a1, *a, q, d);
            lemma_ext_val(a1, *a, q, z);
        }
    }
    Fact { t, v: 0 }
}

/// The two facts for each place.
fn gaps(a: &mut Arena, fs: &Vec<Fact>, es: &Vec<Rd>, x: usize, k: usize, Ghost(n): Ghost<usize>) -> (gs: Vec<Fact>)
    requires old(a).wf(), old(a).has(x), old(a).has(k), facts_in(old(a).ns@, fs@), crate::ef_apart::es_in(old(a).ns@, es@), forall|q: Rho| #[trigger] val(old(a).ns@, q, k) == n, 0 < n <= u64::MAX, forall|i: int| 0 <= i < es@.len() ==> (#[trigger] es@[i]).h > 0,
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, gs@), told_off(final(a).ns@, fs@, es@, x, n, gs@),
{
    let ghost a0 = *a;
    let mut gs = crate::tv_seg::facts_clone(fs);
    let mut i: usize = 0;
    proof { lemma_ext_refl(a0); }
    while i < es.len()
        invariant
            i <= es@.len(), a.wf(), ext(a0, *a), a0.has(x), a0.has(k), facts_in(a0.ns@, fs@), crate::ef_apart::es_in(a0.ns@, es@), facts_in(a.ns@, gs@), told_off(a.ns@, fs@, es@, x, n, gs@),
            forall|q: Rho| #[trigger] val(a0.ns@, q, k) == n, 0 < n <= u64::MAX, forall|i: int| 0 <= i < es@.len() ==> (#[trigger] es@[i]).h > 0,
        decreases es@.len() - i,
    {
        let p = es[i].t;
        let ghost (b0, g0) = (*a, gs@);
        proof { assert(es@[i as int].t < a0.ns@.len()); }
        let f = gap(a, p, x, k);
        let ghost b1 = *a;
        let h = konst(a, es[i].h);
        let ghost b2 = *a;
        proof { lemma_ext_trans(b0, b1, b2); }
        let g = gap(a, x, p, h);
        gs.push(f);
        gs.push(g);
        proof {
            lemma_ext_trans(b0, b2, *a);
            lemma_ext_trans(b1, b2, *a);
            lemma_ext_trans(a0, b0, *a);
            lemma_facts_as(a0, b0, fs@);
            lemma_facts_as(a0, *a, fs@);
            lemma_facts_as(b0, *a, g0);
            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && off_them(a.ns@, q, es@, x, n) implies facts_ok(a.ns@, q, gs@) by {
                assert(off_them(b0.ns@, q, es@, x, n)) by {
                    lemma_ext_val(b0, *a, q, x);
                    assert forall|j: int| 0 <= j < es@.len() implies crate::ef_left::clear_of(val(b0.ns@, q, (#[trigger] es@[j]).t), es@[j].h, val(b0.ns@, q, x), n as u64) by { lemma_ext_val(b0, *a, q, es@[j].t); }
                }
                assert(facts_ok(b0.ns@, q, fs@));
                assert(facts_ok(a.ns@, q, g0));
                assert(crate::ef_left::clear_of(val(b0.ns@, q, es@[i as int].t), es@[i as int].h, val(b0.ns@, q, x), n as u64));
                crate::ef_apart::lemma_gap(val(b0.ns@, q, p), es@[i as int].h, val(b0.ns@, q, x), n as u64);
                lemma_ext_val(a0, b0, q, k);
                lemma_ext_val(b0, b2, q, x);
                lemma_ext_val(b0, b2, q, p);
                lemma_ext_val(b1, *a, q, f.t);
                crate::ef_apart::lemma_push(a.ns@, q, g0, f);
                crate::ef_apart::lemma_push(a.ns@, q, g0.push(f), g);
            }
        }
        i += 1;
    }
    gs
}

/// The facts for one place of the frame, `pos` bytes down and `n` long.
fn off_one<R: Reads>(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, rd: &R, u: &Fun, a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: &SSt, pos: u64, n: u64) -> (r: Option<Vec<Fact>>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), f < t.funs.len(), t.funs[f as int] == *u,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(f1) ==> facts_in(final(a).ns@, f1@) && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] off_now(w, t, f, old(a).ns@, fs@, *st, final(a).ns@, f1@),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(a0); }
    if n == 0 || n > pos || pos > u.g.stk || pos > 0x1000_0000 { return None; }
    let rsp = intern(a, Node::Var(V_RSP));
    let ghost a1 = *a;
    let x = bin_c(a, Op::Add, rsp, 0u64.wrapping_sub(pos), 8);
    let ghost ax = *a;
    proof { lemma_ext_trans(a0, a1, ax); crate::ef_see::lemma_x(a1, ax, rsp, x, pos); }
    let k = konst(a, n);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, ax, a2); lemma_facts_as(a0, a2, fs@); crate::ef_block::lemma_st_in(a0, a2, *st); }
    let y = Sp { o: 0, n: n as usize, pos, x, fs: Ghost(fs@) };
    if !holed(u, &y) || !alone(a, fs, &y, u.g.stk, st) { return None; }
    proof {
        assert(bare_ok(a2.ns@, *u, y, *st)) by { assert forall|q: Rho| q.vars.len() > V_RSP implies #[trigger] val(a2.ns@, q, y.x) == wrap(q.vars[V_RSP as int] - y.pos) by { lemma_ext_val(ax, a2, q, x); } }
    }
    // (without what the machine has put there early, through which the block may not read)
    let s0 = crate::ef_unput::unput(Ghost(t), Ghost(f), a, st, &y);
    let d = marks_x(a);
    if !st_by_x(&d, &s0) { return None; }
    let g0 = still_facts(&d, fs, Ghost(a.ns@));
    let g1 = ahead_x(rd, a, c, &g0, &s0);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); }
    let g1 = match g1 { Some(g) => g, None => return None };
    let d1 = marks_x(a);
    let es = alive_all(a, &d1, &g1);
    if es.len() == 0 { return None; }
    proof { lemma_facts_as(a0, a3, fs@); }
    proof { assert forall|q: Rho| #[trigger] val(a3.ns@, q, k) == y.n by { lemma_ext_val(a2, a3, q, k); assert(val(a2.ns@, q, k) == n); } }
    let gs = gaps(a, fs, &es, x, k, Ghost(y.n));
    let ghost a4 = *a;
    proof { lemma_ext_trans(a0, a3, a4); lemma_facts_as(a0, a4, fs@); }
    let o = crate::ef_lent::told(Ghost(a.ns@), crate::ef_path::facts_copy(fs), gs);
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] off_now(w, t, f, a0.ns@, fs@, *st, a4.ns@, o@) by {
            assert(ahead(w, a2.ns@, g0@, s0, a3.ns@, g1@));
            lemma_off_now(w, t, f, a0, a2, a3, a4, d@, d1@, y, *st, s0, fs@, g0@, g1@, es@, k, gs@, o@);
        }
    }
    Some(o)
}

proof fn lemma_facts_as(a: Arena, b: Arena, fs: Seq<Fact>)
    requires ext(a, b), facts_in(a.ns@, fs),
    ensures facts_in(b.ns@, fs), forall|q: Rho| #[trigger] facts_ok(b.ns@, q, fs) == facts_ok(a.ns@, q, fs),
{
    crate::tv_cut::lemma_facts_ext(a, b, fs);
}

proof fn lemma_off_now(w: Side, t: Tab, f: nat, a0: Arena, a2: Arena, a3: Arena, a4: Arena, d: Seq<bool>, d1: Seq<bool>, y: Sp, st: SSt, s0: SSt, fs: Seq<Fact>, g0: Seq<Fact>, g1: Seq<Fact>, es: Seq<Rd>, k: usize, gs: Seq<Fact>, o: Seq<Fact>)
    requires
        ext(a0, a2), ext(a2, a3), ext(a3, a4), facts_in(a0.ns@, fs), st_in(a0.ns@, st), y.fs@ == fs, f < t.funs.len(), bare_ok(a2.ns@, t.funs[f as int], y, s0), crate::ef_unput::as_well(t, f, a2.ns@, fs, st, s0), a2.has(y.x), a2.has(k), forall|q: Rho| #[trigger] val(a2.ns@, q, k) == y.n, y.n <= u64::MAX,
        marks(a2.ns@, d), st_by(d, s0), forall|i: int| 0 <= i < g0.len() ==> marked(d, (#[trigger] g0[i]).t), forall|q: Rho| #[trigger] facts_ok(a2.ns@, q, fs) ==> facts_ok(a2.ns@, q, g0),
        ahead(w, a2.ns@, g0, s0, a3.ns@, g1), marks(a3.ns@, d1), alive_by(a3.ns@, d1, g1, es), crate::ef_apart::es_in(a3.ns@, es), told_off(a4.ns@, fs, es, y.x, y.n, gs),
        forall|q: Rho| #[trigger] facts_ok(a4.ns@, q, fs) && facts_ok(a4.ns@, q, gs) ==> facts_ok(a4.ns@, q, o),
    ensures off_now(w, t, f, a0.ns@, fs, st, a4.ns@, o),
{
    reveal(off_now);
    lemma_ext_trans(a0, a2, a3);
    lemma_ext_trans(a0, a3, a4);
    lemma_ext_trans(a2, a3, a4);
    lemma_facts_as(a0, a2, fs);
    lemma_facts_as(a0, a4, fs);
    assert forall|we: We, b: Bk, v: Vw, p: Pt| #![trigger begun(t, we, f, b), mir_ok(a0.ns@, st, b, v, p)]
        mir_ok(a0.ns@, st, b, v, p) && begun(t, we, f, b) && ample(we) && knows(w, b) && facts_ok(a0.ns@, b.q, fs) implies facts_ok(a4.ns@, b.q, o) || breaks(w, p) by {
        lemma_mir_ext(a0, a2, st, b, v, p);
        assert(facts_ok(a2.ns@, b.q, fs));
        assert(mir_ok(a2.ns@, s0, b, v, p)) by { reveal(crate::ef_unput::as_well); }
        lemma_off(w, t, we, f, a2, a3, d, d1, y, s0, g0, g1, es, b, v, p);
        if !breaks(w, p) {
            assert(off_them(a4.ns@, b.q, es, y.x, y.n)) by {
                lemma_ext_val(a3, a4, b.q, y.x);
                assert forall|i: int| 0 <= i < es.len() implies crate::ef_left::clear_of(val(a4.ns@, b.q, (#[trigger] es[i]).t), es[i].h, val(a4.ns@, b.q, y.x), y.n as u64) by { lemma_ext_val(a3, a4, b.q, es[i].t); }
            }
            assert(facts_ok(a4.ns@, b.q, fs));
            assert(facts_ok(a4.ns@, b.q, gs));
        }
    }
}

/// **The facts, with those that keep what MIR's block reads off the bytes that the machine has written to a hole of its frame where no local lies.** One hole at a time: the first that gives something new.
pub fn hole_x<R: Reads>(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, rd: &R, u: &Fun, a: &mut Arena, c: &Dump, fs: &Vec<Fact>, log: &Vec<Wr>, st: &SSt) -> (r: Option<Vec<Fact>>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), f < t.funs.len(), t.funs[f as int] == *u,
    ensures
        final(a).wf(), ext(*old(a), *final(a)), r is None ==> final(a).ns@ == old(a).ns@,
        r matches Some(f1) ==> f1@.len() > fs@.len() && facts_in(final(a).ns@, f1@) && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] off_now(w, t, f, old(a).ns@, fs@, *st, final(a).ns@, f1@),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(a0); }
    let n0 = a.ns.len();
    let mut j: usize = 0;
    while j < u.hs.len()
        invariant a.wf(), a.ns@ == a0.ns@, a0 == *old(a), n0 == a0.ns@.len(), cx_ok(*c), rd.ok(*c), facts_in(a0.ns@, fs@), st_in(a0.ns@, *st), f < t.funs.len(), t.funs[f as int] == *u,
        decreases u.hs.len() - j,
    {
        if let Some((pos, n)) = region(a, &u.hs[j], log) {
            let r = off_one(Ghost(t), Ghost(f), rd, u, a, c, fs, st, pos, n);
            if let Some(g) = r { if g.len() > fs.len() { return Some(g); } }
            crate::tv_case::back_to(a, n0, Ghost(a0));
        }
        j += 1;
    }
    proof { lemma_ext_refl(a0); }
    None
}

/// **A node with these facts.**
pub proof fn thm_led_hole(z: Wk, f: nat, a0: Arena, a1: Arena, f0: Seq<Fact>, f1: Seq<Fact>, m: MS, st: SSt, h: Went)
    requires
        tb_ok(z), ext(a0, a1), ms_in(a0.ns@, gl(z, f).stk, m), st_in(a0.ns@, st), forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) ==> #[trigger] off_now(w, tab(z.t), f, a0.ns@, f0, st, a1.ns@, f1),
        led(z, f, a1.ns@, f1, m, st, h),
    ensures led(z, f, a0.ns@, f0, m, st, h),
{
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), a0.ns@, f0, m, st, h) by {
        let (inv, hy, g) = (inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f));
        lemma_hy(z, f, w, we);
        assert(seg(w, inv, hy, g, a1.ns@, f1, m, st, h)) by { reveal(led); assert(runs(z, w, we, n)); }
        assert(off_now(w, tab(z.t), f, a0.ns@, f0, st, a1.ns@, f1));
        reveal(seg);
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, a0.ns@, m, b, p) && #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && hy(b) implies goal(w, inv, p, h) by {
            assert(hy_of(z.t, we, f)(b));
            assert(facts_ok(a1.ns@, b.q, f1) || breaks(w, p)) by { reveal(off_now); assert(begun(tab(z.t), we, f, b)); }
            if breaks(w, p) {
                let (ch1, r) = choose|ch1: Ch, r: Er| ch_le(p.ch, ch1) && r is Ub && #[trigger] ends(w, ch1, p.c, St::Halt(EOut::Stop(r, p.c.io)));
                lemma_mir_stop(w, inv, p, ch1, r, h);
            } else {
                lemma_mac_ext(w, g, a0, a1, m, b, p);
                lemma_mir_ext(a0, a1, st, b, v, p);
            }
        }
    }
    reveal(led);
}

} // verus!
