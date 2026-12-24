//! What an accepted function leaks, as a function of its MIR trace (docs/x86/design.md §8). The checker unfolds each
//! segment between two cuts into a tree: the MIR events first, then the machine's leaks. `li` interprets the trees of a
//! function against a MIR trace: it reads events, whose payloads give values to terms, and emits the machine's leaks of a
//! segment once the segment's events have been read. It never sees a register or memory, only the layout words, so it
//! is a `LeakFn` by construction. `pt_pub` checks that every term it needs is one it can evaluate.
use crate::mem::MemFn;
#[cfg(verus_keep_ghost)]
use crate::mem::mem_leak;
#[cfg(verus_keep_ghost)]
use crate::refine::prefix;
use crate::state::Leak;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_sym::*;
use crate::tv_term::*;
use ctcore::sem::{Event, Val};
use vstd::prelude::*;

verus! {

/// A segment: a MIR event; a split on a term (nonzero: left); leaks of the machine; a call to row `j`, the values of the callee's first
/// variables, `fl` the public ones among them (`None`: the callee has no leakage function), `v` its first variable; a run of a byte routine; the return; cut
/// `c` with the terms of its variables; no run. The MIR events of a path come before the machine's leaks but for a call, which has both.
pub enum PT { Ev(SE, Box<PT>), If(usize, Box<PT>, Box<PT>), Lk(Vec<SL>, Box<PT>), Call(CT, Box<PT>), Mem(MC, Box<PT>), End, Goto(usize, Vec<usize>), Dead }

pub struct CT { pub v: usize, pub j: usize, pub ids: Vec<usize>, pub fl: Option<Vec<bool>> }

/// A run of a byte routine at image offset `at`; `ids`: `rsp`, the pointers and the length (a store of one byte everywhere has no second pointer: any term).
pub struct MC { pub f: MemFn, pub at: u64, pub ids: Vec<usize> }

/// What the routine at `at` leaks with these four.
#[verifier::opaque]
pub open spec fn mem_ls(f: MemFn, at: u64, xs: Seq<u64>) -> Seq<Leak> { mem_leak(f, at, xs[0], xs[1], xs[2], xs[3]) }

/// A cut's tree over its own arena.
pub struct PCut { pub a: Arena, pub t: PT }

pub struct Prog { pub cuts: Seq<PCut>, pub gs: Seq<Rg> }

// ---- evaluation without the secrets ----

/// The value an event gave term `i`.
pub open spec fn bound(bs: Seq<(usize, u64)>, i: usize) -> Option<u64>
    decreases bs.len(),
{
    if bs.len() == 0 { None } else if bs.last().0 == i { Some(bs.last().1) } else { bound(bs.drop_last(), i) }
}

/// `val` from the variables `vars` and the terms events gave; a load has no value here.
pub open spec fn pv(ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, i: usize) -> u64
    decreases i,
{
    if bound(bs, i) is Some { bound(bs, i)->Some_0 } else if i >= ns.len() { 0 } else {
        match ns[i as int] {
            Node::Var(k) => if k < vars.len() { vars[k as int] } else { 0 },
            Node::Const(c) => c,
            Node::Bin(op, x, y) => if x < i && y < i { op_val(op, pv(ns, vars, bs, x), pv(ns, vars, bs, y)) } else { 0 },
            Node::Low(n, x) => if x < i { (pv(ns, vars, bs, x) as nat % bmod(n)) as u64 } else { 0 },
            Node::Load(_, _) | Node::Can(_, _, _) | Node::Live(_, _) => 0,
        }
    }
}

/// `pv` gives term `i` its value: it is built from the variables `fl` marks and the terms in `bd`.
pub open spec fn ispub(ns: Seq<Node>, fl: Seq<bool>, bd: Seq<usize>, i: usize) -> bool
    decreases i,
{
    bd.contains(i) || i < ns.len() && match ns[i as int] {
        Node::Var(k) => k < fl.len() && fl[k as int],
        Node::Const(_) => true,
        Node::Bin(_, x, y) => x < i && y < i && ispub(ns, fl, bd, x) && ispub(ns, fl, bd, y),
        Node::Low(_, x) => x < i && ispub(ns, fl, bd, x),
        Node::Load(_, _) | Node::Can(_, _, _) | Node::Live(_, _) => false,
    }
}

/// `vars` has `q`'s value wherever `fl` marks a variable.
pub open spec fn agree(q: Rho, vars: Seq<u64>, fl: Seq<bool>) -> bool {
    &&& vars.len() <= q.vars.len() && fl.len() == vars.len()
    &&& forall|k: int| 0 <= k < fl.len() && #[trigger] fl[k] ==> vars[k] == q.vars[k]
}

/// `bs` are values under `q` of the terms `bd`.
pub open spec fn bs_ok(ns: Seq<Node>, q: Rho, bs: Seq<(usize, u64)>, bd: Seq<usize>) -> bool {
    &&& bs.len() == bd.len()
    &&& forall|k: int| 0 <= k < bs.len() ==> (#[trigger] bs[k]).0 == bd[k] && bs[k].1 == val(ns, q, bd[k])
}

proof fn lemma_bound(ns: Seq<Node>, q: Rho, bs: Seq<(usize, u64)>, bd: Seq<usize>, i: usize)
    requires bs_ok(ns, q, bs, bd),
    ensures bd.contains(i) ==> bound(bs, i) is Some, bound(bs, i) matches Some(v) ==> v == val(ns, q, i),
    decreases bs.len(),
{
    if bs.len() > 0 {
        let n = bs.len() - 1;
        assert(bs[n].0 == bd[n]);
        lemma_bound(ns, q, bs.drop_last(), bd.drop_last(), i);
        if bd.contains(i) && bd[n] != i {
            let j = choose|j: int| 0 <= j < bd.len() && bd[j] == i;
            assert(bd.drop_last()[j] == i);
        }
    }
}

pub proof fn lemma_pv(ns: Seq<Node>, q: Rho, vars: Seq<u64>, fl: Seq<bool>, bs: Seq<(usize, u64)>, bd: Seq<usize>, i: usize)
    requires agree(q, vars, fl), bs_ok(ns, q, bs, bd), ispub(ns, fl, bd, i),
    ensures pv(ns, vars, bs, i) == val(ns, q, i),
    decreases i,
{
    lemma_bound(ns, q, bs, bd, i);
    if bound(bs, i) is None {
        match ns[i as int] {
            Node::Bin(_, x, y) => { lemma_pv(ns, q, vars, fl, bs, bd, x); lemma_pv(ns, q, vars, fl, bs, bd, y); },
            Node::Low(_, x) => lemma_pv(ns, q, vars, fl, bs, bd, x),
            _ => {},
        }
    }
}

/// The terms the event `e` gives a value, with the payload of `x`; `None` if `x` is another kind of event.
pub open spec fn binds(e: SE, x: Event) -> Option<Seq<(usize, u64)>> {
    match (e.k, x) {
        (EK::Cond, Event::Cond(v)) | (EK::Idx, Event::Idx(v)) | (EK::Shamt, Event::Shamt(v)) => Some(seq![(e.a, v as u64)]),
        (EK::Div, Event::DivOps(v, w)) | (EK::Range, Event::Range(v, w)) => Some(seq![(e.a, v as u64), (e.b, w as u64)]),
        (EK::Declass, Event::Declass(Val::Int(v))) => Some(seq![(e.a, v as u64)]),
        _ => None,
    }
}

pub open spec fn bds(e: SE) -> Seq<usize> { if e.k is Div || e.k is Range { seq![e.a, e.b] } else { seq![e.a] } }

pub open spec fn sl_pv(ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, l: SL) -> Leak {
    match l {
        SL::Pc(o) => Leak::Pc(wrap(vars[0] + o)),
        SL::Rd(a, n) => Leak::Rd(pv(ns, vars, bs, a), n as nat),
        SL::Wr(a, n) => Leak::Wr(pv(ns, vars, bs, a), n as nat),
        SL::Vt(xs) => Leak::Vt(Seq::new(xs@.len(), |i: int| pv(ns, vars, bs, xs@[i]))),
    }
}

pub open spec fn sl_pvs(ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, ls: Seq<SL>) -> Seq<Leak> {
    Seq::new(ls.len(), |i: int| sl_pv(ns, vars, bs, ls[i]))
}

// ---- the interpreter ----

/// What was leaked, and the rest of the trace; `None` if the trace ended first.
pub type Lo = (Seq<Leak>, Option<Seq<Event>>);

/// The leaks of row `k` of `ps` from its cut `c`, whose variables are `vars`, on what is left of the MIR trace, `t`. A call goes to an earlier row.
pub open spec fn li(ps: Seq<Prog>, k: nat, c: nat, vars: Seq<u64>, t: Seq<Event>) -> Lo
    decreases k, t.len(), 1nat, PT::Dead,
{
    if k < ps.len() && c < ps[k as int].cuts.len() { let u = ps[k as int].cuts[c as int]; walk(ps, k, t.len(), u.t, u.a.ns@, vars, seq![], t) } else { (seq![], None) }
}

pub open spec fn first(l: Seq<Leak>, r: Lo) -> Lo { (l + r.0, r.1) }

/// A segment that began with `n0` events left. One that reads no event ends the interpretation at its `Goto`: a MIR loop
/// without an event has no exit.
pub open spec fn walk(ps: Seq<Prog>, k: nat, n0: nat, w: PT, ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, t: Seq<Event>) -> Lo
    decreases k, n0, 0nat, w,
{
    match w {
        PT::Ev(e, x) => if t.len() == 0 { (seq![], None) } else {
            match binds(e, t[0]) { Some(b) => walk(ps, k, n0, *x, ns, vars, bs + b, t.drop_first()), None => (seq![], None) }
        },
        PT::If(i, x, y) => if pv(ns, vars, bs, i) != 0 { walk(ps, k, n0, *x, ns, vars, bs, t) } else { walk(ps, k, n0, *y, ns, vars, bs, t) },
        PT::Lk(ls, x) => first(sl_pvs(ns, vars, bs, ls@), walk(ps, k, n0, *x, ns, vars, bs, t)),
        PT::Call(c, x) => if c.j < k {
            let r = li(ps, c.j as nat, 0, pvs(ns, vars, bs, c.ids@), t);
            match r.1 { Some(t2) => first(r.0, walk(ps, k, n0, *x, ns, vars, bs, t2)), None => r }
        } else { (seq![], None) },
        PT::Mem(c, x) => first(mem_ls(c.f, wrap(vars[0] + c.at), pvs(ns, vars, bs, c.ids@)), walk(ps, k, n0, *x, ns, vars, bs, t)),
        PT::End => (seq![], Some(t)),
        PT::Goto(c, ids) => if t.len() < n0 { li(ps, k, c as nat, new_vars(ns, vars, bs, ids@), t) } else { (seq![], None) },
        PT::Dead => (seq![], None),
    }
}

pub open spec fn pvs(ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, ids: Seq<usize>) -> Seq<u64> { Seq::new(ids.len(), |k: int| pv(ns, vars, bs, ids[k])) }

pub open spec fn new_vars(ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, ids: Seq<usize>) -> Seq<u64> { vars.take(V_CUT as int) + pvs(ns, vars, bs, ids) }

// ---- monotone in the trace ----

/// `s` is a beginning of `t`, which has `d` events more.
pub open spec fn begins(s: Seq<Event>, t: Seq<Event>, d: nat) -> bool { s.len() + d == t.len() && t.take(s.len() as int) == s }

/// The result `a` on a beginning of the trace that gave `b`: the same leaks if it came to its end, else some of the first.
pub open spec fn lo_mono(a: Lo, b: Lo, d: nat) -> bool {
    match a.1 { None => prefix(a.0, b.0), Some(s) => a.0 == b.0 && b.1 is Some && begins(s, b.1->Some_0, d) }
}

proof fn lemma_first_mono(l: Seq<Leak>, a: Lo, b: Lo, d: nat)
    requires lo_mono(a, b, d),
    ensures lo_mono(first(l, a), first(l, b), d),
{
    if a.1 is None { assert((l + b.0).take((l + a.0).len() as int) =~= l + b.0.take(a.0.len() as int)); }
}

proof fn lemma_none_mono(b: Lo, d: nat)
    ensures lo_mono((seq![], None), b, d),
{
    assert(b.0.take(0) =~= Seq::<Leak>::empty());
}

/// `li` on a longer trace. `n0` differs between the two runs by what the longer trace has more.
proof fn lemma_li_mono(ps: Seq<Prog>, k: nat, c: nat, vars: Seq<u64>, s: Seq<Event>, t: Seq<Event>, d: nat)
    requires begins(s, t, d),
    ensures lo_mono(li(ps, k, c, vars, s), li(ps, k, c, vars, t), d),
    decreases k, s.len(), 1nat, PT::Dead,
{
    if k < ps.len() && c < ps[k as int].cuts.len() {
        let u = ps[k as int].cuts[c as int];
        lemma_walk_mono(ps, k, s.len(), t.len(), u.t, u.a.ns@, vars, seq![], s, t, d);
    } else { lemma_none_mono((seq![], None), d); }
}

#[verifier::spinoff_prover]
proof fn lemma_walk_mono(ps: Seq<Prog>, k: nat, m0: nat, n0: nat, w: PT, ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, s: Seq<Event>, t: Seq<Event>, d: nat)
    requires begins(s, t, d), m0 + d == n0,
    ensures lo_mono(walk(ps, k, m0, w, ns, vars, bs, s), walk(ps, k, n0, w, ns, vars, bs, t), d),
    decreases k, m0, 0nat, w,
{
    hide(pv);
    hide(lo_mono);
    let b = walk(ps, k, n0, w, ns, vars, bs, t);
    lemma_none_mono(b, d);
    match w {
        PT::Ev(e, x) => if s.len() > 0 {
            assert(s[0] == t[0]);
            if let Some(b) = binds(e, t[0]) {
                assert(t.drop_first().take(s.drop_first().len() as int) =~= s.drop_first());
                lemma_walk_mono(ps, k, m0, n0, *x, ns, vars, bs + b, s.drop_first(), t.drop_first(), d);
            }
        },
        PT::If(i, x, y) => if pv(ns, vars, bs, i) != 0 { lemma_walk_mono(ps, k, m0, n0, *x, ns, vars, bs, s, t, d); } else {
            lemma_walk_mono(ps, k, m0, n0, *y, ns, vars, bs, s, t, d);
        },
        PT::Lk(ls, x) => {
            lemma_walk_mono(ps, k, m0, n0, *x, ns, vars, bs, s, t, d);
            lemma_first_mono(sl_pvs(ns, vars, bs, ls@), walk(ps, k, m0, *x, ns, vars, bs, s), walk(ps, k, n0, *x, ns, vars, bs, t), d);
        },
        PT::Call(c, x) => if c.j < k {
            let nv = pvs(ns, vars, bs, c.ids@);
            let (a, b) = (li(ps, c.j as nat, 0, nv, s), li(ps, c.j as nat, 0, nv, t));
            lemma_li_mono(ps, c.j as nat, 0, nv, s, t, d);
            reveal(lo_mono);
            if let Some(s2) = a.1 {
                let t2 = b.1->Some_0;
                lemma_walk_mono(ps, k, m0, n0, *x, ns, vars, bs, s2, t2, d);
                lemma_first_mono(a.0, walk(ps, k, m0, *x, ns, vars, bs, s2), walk(ps, k, n0, *x, ns, vars, bs, t2), d);
            } else if let Some(t2) = b.1 {
                let z = walk(ps, k, n0, *x, ns, vars, bs, t2).0;
                assert((b.0 + z).take(a.0.len() as int) =~= b.0.take(a.0.len() as int));
            }
        },
        PT::Mem(c, x) => {
            lemma_walk_mono(ps, k, m0, n0, *x, ns, vars, bs, s, t, d);
            lemma_first_mono(mem_ls(c.f, wrap(vars[0] + c.at), pvs(ns, vars, bs, c.ids@)), walk(ps, k, m0, *x, ns, vars, bs, s), walk(ps, k, n0, *x, ns, vars, bs, t), d);
        },
        PT::End => { reveal(lo_mono); },
        PT::Goto(c, ids) => if s.len() < m0 { lemma_li_mono(ps, k, c as nat, new_vars(ns, vars, bs, ids@), s, t, d); },
        PT::Dead => {},
    }
}

pub proof fn lemma_mono(ps: Seq<Prog>, k: nat, c: nat, vars: Seq<u64>, t: Seq<Event>, j: int)
    requires 0 <= j <= t.len(),
    ensures prefix(li(ps, k, c, vars, t.take(j)).0, li(ps, k, c, vars, t).0),
{
    lemma_li_mono(ps, k, c, vars, t.take(j), t, (t.len() - j) as nat);
    let l = li(ps, k, c, vars, t).0;
    assert(l.take(l.len() as int) =~= l);
}

/// Row `k`'s leaks are made of its own trees and those of the rows before it.
pub proof fn lemma_li_take(ps: Seq<Prog>, qs: Seq<Prog>, k: nat, c: nat, vars: Seq<u64>, t: Seq<Event>)
    requires k < ps.len(), k < qs.len(), forall|j: int| 0 <= j <= k ==> #[trigger] ps[j] == qs[j],
    ensures li(ps, k, c, vars, t) == li(qs, k, c, vars, t),
    decreases k, t.len(), 1nat, PT::Dead,
{
    assert(ps[k as int] == qs[k as int]);
    if c < ps[k as int].cuts.len() { let u = ps[k as int].cuts[c as int]; lemma_walk_take(ps, qs, k, t.len(), u.t, u.a.ns@, vars, seq![], t); }
}

proof fn lemma_walk_take(ps: Seq<Prog>, qs: Seq<Prog>, k: nat, n0: nat, w: PT, ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, t: Seq<Event>)
    requires k < ps.len(), k < qs.len(), forall|j: int| 0 <= j <= k ==> #[trigger] ps[j] == qs[j],
    ensures walk(ps, k, n0, w, ns, vars, bs, t) == walk(qs, k, n0, w, ns, vars, bs, t),
    decreases k, n0, 0nat, w,
{
    hide(pv);
    match w {
        PT::Ev(e, x) => if t.len() > 0 { if let Some(b) = binds(e, t[0]) { lemma_walk_take(ps, qs, k, n0, *x, ns, vars, bs + b, t.drop_first()); } },
        PT::If(i, x, y) => { if pv(ns, vars, bs, i) != 0 { lemma_walk_take(ps, qs, k, n0, *x, ns, vars, bs, t); } else { lemma_walk_take(ps, qs, k, n0, *y, ns, vars, bs, t); } },
        PT::Lk(_, x) | PT::Mem(_, x) => lemma_walk_take(ps, qs, k, n0, *x, ns, vars, bs, t),
        PT::Call(c, x) => if c.j < k {
            let nv = pvs(ns, vars, bs, c.ids@);
            lemma_li_take(ps, qs, c.j as nat, 0, nv, t);
            if let Some(t2) = li(ps, c.j as nat, 0, nv, t).1 { lemma_walk_take(ps, qs, k, n0, *x, ns, vars, bs, t2); }
        },
        PT::Goto(c, ids) => if t.len() < n0 { lemma_li_take(ps, qs, k, c as nat, new_vars(ns, vars, bs, ids@), t); },
        _ => {},
    }
}

// ---- the tree under a valuation ----

/// Where a segment ends.
pub enum XE { End, Goto(usize, Seq<usize>), Dead }

/// The events, the leaks and the end of the path `q` takes.
pub open spec fn pend(ns: Seq<Node>, q: Rho, w: PT) -> (Seq<Event>, Seq<Leak>, XE)
    decreases w,
{
    match w {
        PT::Ev(e, x) => { let r = pend(ns, q, *x); (seq![sev(ns, q, e)] + r.0, r.1, r.2) },
        PT::If(i, x, y) => if val(ns, q, i) != 0 { pend(ns, q, *x) } else { pend(ns, q, *y) },
        PT::Lk(ls, x) => { let r = pend(ns, q, *x); (r.0, sl_vals(ns, q, ls@) + r.1, r.2) },
        PT::Call(c, x) => { let r = pend(ns, q, *x); (q.cs[c.v].0 + r.0, q.cs[c.v].1 + r.1, r.2) },
        PT::Mem(c, x) => { let r = pend(ns, q, *x); (r.0, mem_ls(c.f, wrap(q.vars[0] + c.at), valn(ns, q, c.ids@)) + r.1, r.2) },
        PT::End => (seq![], seq![], XE::End),
        PT::Goto(c, ids) => (seq![], seq![], XE::Goto(c, ids@)),
        PT::Dead => (seq![], seq![], XE::Dead),
    }
}

pub open spec fn valn(ns: Seq<Node>, q: Rho, ids: Seq<usize>) -> Seq<u64> { Seq::new(ids.len(), |k: int| val(ns, q, ids[k])) }

/// `vars` has the values `xs` where `fl` says.
pub open spec fn agrees(xs: Seq<u64>, vars: Seq<u64>, fl: Seq<bool>) -> bool {
    vars.len() == xs.len() && fl.len() == xs.len() && forall|k: int| 0 <= k < fl.len() && #[trigger] fl[k] ==> vars[k] == xs[k]
}

/// Row `j`, at cut `c` with the variables `xs`, leaked `ls` on the events `t` from there on, by its leakage function.
pub open spec fn leaks_at(ps: Seq<Prog>, j: nat, c: nat, xs: Seq<u64>, fl: Seq<bool>, t: Seq<Event>, ls: Seq<Leak>) -> bool {
    forall|vars: Seq<u64>, t2: Seq<Event>| #![trigger li(ps, j, c, vars, t + t2)] agrees(xs, vars, fl) ==> li(ps, j, c, vars, t + t2) == (ls, Some(t2))
}

pub open spec fn leaks_as(ps: Seq<Prog>, j: nat, xs: Seq<u64>, fl: Seq<bool>, t: Seq<Event>, ls: Seq<Leak>) -> bool { leaks_at(ps, j, 0, xs, fl, t, ls) }

/// The rows after `j` do not matter.
pub proof fn lemma_leaks_take(ps: Seq<Prog>, qs: Seq<Prog>, j: nat, xs: Seq<u64>, fl: Seq<bool>, t: Seq<Event>, ls: Seq<Leak>)
    requires j < ps.len(), j < qs.len(), forall|i: int| 0 <= i <= j ==> #[trigger] ps[i] == qs[i], leaks_as(ps, j, xs, fl, t, ls),
    ensures leaks_as(qs, j, xs, fl, t, ls),
{
    hide(li);
    assert forall|vars: Seq<u64>, t2: Seq<Event>| #![trigger li(qs, j, 0, vars, t + t2)] agrees(xs, vars, fl) implies li(qs, j, 0, vars, t + t2) == (ls, Some(t2)) by {
        lemma_li_take(ps, qs, j, 0, vars, t + t2);
    }
}

/// The calls on a path that the interpreter reads leak the same by a table that goes on after them.
pub proof fn lemma_cs_take(ps: Seq<Prog>, qs: Seq<Prog>, k: nat, ns: Seq<Node>, fls: Seq<Seq<bool>>, q: Rho, fl: Seq<bool>, bd: Seq<usize>, got: bool, w: PT)
    requires k <= ps.len(), k <= qs.len(), forall|i: int| 0 <= i < k ==> #[trigger] ps[i] == qs[i], cs_ok(ps, ns, q, w), pt_pub(k, ns, fls, fl, bd, got, w),
    ensures cs_ok(qs, ns, q, w),
    decreases w,
{
    hide(leaks_as);
    match w {
        PT::Ev(e, x) => lemma_cs_take(ps, qs, k, ns, fls, q, fl, bd + bds(e), true, *x),
        PT::Lk(_, x) | PT::Mem(_, x) => lemma_cs_take(ps, qs, k, ns, fls, q, fl, bd, got, *x),
        PT::If(i, x, y) => if val(ns, q, i) != 0 { lemma_cs_take(ps, qs, k, ns, fls, q, fl, bd, got, *x) } else { lemma_cs_take(ps, qs, k, ns, fls, q, fl, bd, got, *y) },
        PT::Call(c, x) => {
            lemma_cs_take(ps, qs, k, ns, fls, q, fl, bd, got, *x);
            lemma_leaks_take(ps, qs, c.j as nat, valn(ns, q, c.ids@), c.fl->Some_0@, q.cs[c.v].0, q.cs[c.v].1);
        },
        _ => {},
    }
}

/// Every call on `q`'s path leaked by its row's leakage function, if it has one.
pub open spec fn cs_ok(ps: Seq<Prog>, ns: Seq<Node>, q: Rho, w: PT) -> bool
    decreases w,
{
    match w {
        PT::Ev(_, x) | PT::Lk(_, x) | PT::Mem(_, x) => cs_ok(ps, ns, q, *x),
        PT::If(i, x, y) => if val(ns, q, i) != 0 { cs_ok(ps, ns, q, *x) } else { cs_ok(ps, ns, q, *y) },
        PT::Call(c, x) => (c.fl matches Some(fl) ==> leaks_as(ps, c.j as nat, valn(ns, q, c.ids@), fl@, q.cs[c.v].0, q.cs[c.v].1)) && cs_ok(ps, ns, q, *x),
        _ => true,
    }
}

pub open spec fn in_ids(ns: Seq<Node>, ids: Seq<usize>) -> bool { forall|k: int| 0 <= k < ids.len() ==> #[trigger] ids[k] < ns.len() }

pub open spec fn pt_in(ns: Seq<Node>, w: PT) -> bool
    decreases w,
{
    match w {
        PT::Ev(e, x) => e.a < ns.len() && e.b < ns.len() && pt_in(ns, *x),
        PT::If(i, x, y) => i < ns.len() && pt_in(ns, *x) && pt_in(ns, *y),
        PT::Lk(ls, x) => sls_in(ns, ls@) && pt_in(ns, *x),
        PT::Call(c, x) => in_ids(ns, c.ids@) && pt_in(ns, *x),
        PT::Mem(c, x) => in_ids(ns, c.ids@) && pt_in(ns, *x),
        PT::Goto(_, ids) => in_ids(ns, ids@),
        PT::End | PT::Dead => true,
    }
}

pub proof fn lemma_sls_ext(a: Arena, b: Arena, ls: Seq<SL>)
    requires ext(a, b), sls_in(a.ns@, ls),
    ensures sls_in(b.ns@, ls), forall|q: Rho| #[trigger] sl_vals(b.ns@, q, ls) == sl_vals(a.ns@, q, ls),
{
    assert forall|i: int| 0 <= i < ls.len() implies sl_in(b.ns@, #[trigger] ls[i]) by {
        assert(sl_in(a.ns@, ls[i]));
        if let SL::Vt(xs) = ls[i] { assert forall|j: int| 0 <= j < xs@.len() implies #[trigger] xs@[j] < b.ns@.len() by { assert(xs@[j] < a.ns@.len()); } }
    }
    assert forall|q: Rho| #[trigger] sl_vals(b.ns@, q, ls) == sl_vals(a.ns@, q, ls) by {
        assert forall|i: int| 0 <= i < ls.len() implies sl_val(b.ns@, q, #[trigger] ls[i]) == sl_val(a.ns@, q, ls[i]) by {
            assert(sl_in(a.ns@, ls[i]));
            match ls[i] {
                SL::Pc(_) => {},
                SL::Rd(x, _) | SL::Wr(x, _) => lemma_ext_val(a, b, q, x),
                SL::Vt(xs) => {
                    assert forall|j: int| 0 <= j < xs@.len() implies val(b.ns@, q, xs@[j]) == val(a.ns@, q, #[trigger] xs@[j]) by { lemma_ext_val(a, b, q, xs@[j]); }
                    assert(sl_val(b.ns@, q, ls[i])->Vt_0 =~= sl_val(a.ns@, q, ls[i])->Vt_0);
                },
            }
        }
        assert(sl_vals(b.ns@, q, ls) =~= sl_vals(a.ns@, q, ls));
    }
}

pub proof fn lemma_valn_ext(a: Arena, b: Arena, ids: Seq<usize>)
    requires ext(a, b), in_ids(a.ns@, ids),
    ensures in_ids(b.ns@, ids), forall|q: Rho| #[trigger] valn(b.ns@, q, ids) == valn(a.ns@, q, ids),
{
    assert forall|k: int| 0 <= k < ids.len() implies #[trigger] ids[k] < b.ns@.len() by { assert(ids[k] < a.ns@.len()); }
    assert forall|q: Rho| #[trigger] valn(b.ns@, q, ids) == valn(a.ns@, q, ids) by {
        assert forall|k: int| 0 <= k < ids.len() implies val(b.ns@, q, #[trigger] ids[k]) == val(a.ns@, q, ids[k]) by { lemma_ext_val(a, b, q, ids[k]); }
        assert(valn(b.ns@, q, ids) =~= valn(a.ns@, q, ids));
    }
}

pub proof fn lemma_pt_ext(a: Arena, b: Arena, ps: Seq<Prog>, w: PT)
    requires ext(a, b), pt_in(a.ns@, w),
    ensures pt_in(b.ns@, w), forall|q: Rho| #[trigger] pend(b.ns@, q, w) == pend(a.ns@, q, w), forall|q: Rho| #[trigger] cs_ok(ps, b.ns@, q, w) == cs_ok(ps, a.ns@, q, w),
{
    lemma_pt_ext1(a, b, ps, rho0(), w);
    assert forall|q: Rho| #[trigger] pend(b.ns@, q, w) == pend(a.ns@, q, w) by { lemma_pt_ext1(a, b, ps, q, w); }
    assert forall|q: Rho| #[trigger] cs_ok(ps, b.ns@, q, w) == cs_ok(ps, a.ns@, q, w) by { lemma_pt_ext1(a, b, ps, q, w); }
}

proof fn lemma_pt_ext1(a: Arena, b: Arena, ps: Seq<Prog>, q: Rho, w: PT)
    requires ext(a, b), pt_in(a.ns@, w),
    ensures pt_in(b.ns@, w), pend(b.ns@, q, w) == pend(a.ns@, q, w), cs_ok(ps, b.ns@, q, w) == cs_ok(ps, a.ns@, q, w),
    decreases w,
{
    hide(leaks_as);
    match w {
        PT::Ev(e, x) => { lemma_pt_ext1(a, b, ps, q, *x); lemma_ext_val(a, b, q, e.a); lemma_ext_val(a, b, q, e.b); },
        PT::If(i, x, y) => { lemma_ext_val(a, b, q, i); lemma_pt_ext1(a, b, ps, q, *x); lemma_pt_ext1(a, b, ps, q, *y); },
        PT::Lk(ls, x) => { lemma_sls_ext(a, b, ls@); lemma_pt_ext1(a, b, ps, q, *x); assert(sl_vals(b.ns@, q, ls@) == sl_vals(a.ns@, q, ls@)); },
        PT::Call(c, x) => { lemma_valn_ext(a, b, c.ids@); lemma_pt_ext1(a, b, ps, q, *x); assert(valn(b.ns@, q, c.ids@) == valn(a.ns@, q, c.ids@)); },
        PT::Mem(c, x) => { lemma_valn_ext(a, b, c.ids@); lemma_pt_ext1(a, b, ps, q, *x); assert(valn(b.ns@, q, c.ids@) == valn(a.ns@, q, c.ids@)); },
        PT::Goto(_, ids) => lemma_valn_ext(a, b, ids@),
        PT::End | PT::Dead => {},
    }
}

/// Every term the interpreter evaluates is one it can: `fls[c]` marks the public variables of cut `c`, `k` is the row. `got`: an event has been
/// read, without which a `Goto` ends the interpretation.
pub open spec fn pt_pub(k: nat, ns: Seq<Node>, fls: Seq<Seq<bool>>, fl: Seq<bool>, bd: Seq<usize>, got: bool, w: PT) -> bool
    decreases w,
{
    match w {
        PT::Ev(e, x) => pt_pub(k, ns, fls, fl, bd + bds(e), true, *x),
        PT::If(i, x, y) => ispub(ns, fl, bd, i) && pt_pub(k, ns, fls, fl, bd, got, *x) && pt_pub(k, ns, fls, fl, bd, got, *y),
        PT::Lk(ls, x) => (forall|i: int| 0 <= i < ls@.len() ==> sl_pub(ns, fl, bd, #[trigger] ls@[i])) && pt_pub(k, ns, fls, fl, bd, got, *x),
        PT::Call(c, x) => c.j < k && c.fl is Some && c.fl->Some_0@.len() == c.ids@.len()
            && (forall|i: int| 0 <= i < c.ids@.len() && c.fl->Some_0@[i] ==> ispub(ns, fl, bd, #[trigger] c.ids@[i])) && pt_pub(k, ns, fls, fl, bd, got, *x),
        PT::Mem(c, x) => (forall|i: int| 0 <= i < c.ids@.len() ==> ispub(ns, fl, bd, #[trigger] c.ids@[i])) && pt_pub(k, ns, fls, fl, bd, got, *x),
        PT::End | PT::Dead => true,
        PT::Goto(c, ids) => got && c < fls.len() && fls[c as int].len() == V_CUT + ids@.len()
            && (forall|k: int| 0 <= k < V_CUT ==> #[trigger] fls[c as int][k] ==> fl[k])
            && forall|k: int| 0 <= k < ids@.len() && fls[c as int][V_CUT + k] ==> ispub(ns, fl, bd, #[trigger] ids@[k]),
    }
}

pub open spec fn sl_pub(ns: Seq<Node>, fl: Seq<bool>, bd: Seq<usize>, l: SL) -> bool {
    match l {
        SL::Pc(_) => true,
        SL::Rd(a, _) | SL::Wr(a, _) => ispub(ns, fl, bd, a),
        SL::Vt(xs) => forall|i: int| 0 <= i < xs@.len() ==> ispub(ns, fl, bd, #[trigger] xs@[i]),
    }
}

/// The valuation at cut `c` reached from `q`: the entry's variables, then the values of `ids`.
pub open spec fn next_vars(ns: Seq<Node>, q: Rho, ids: Seq<usize>) -> Seq<u64> { q.vars.take(V_CUT as int) + valn(ns, q, ids) }

/// What the interpreter emits after the segment that ended in `e` with `t2` left.
pub open spec fn rest(ps: Seq<Prog>, k: nat, e: XE, nv: Seq<u64>, t2: Seq<Event>) -> Lo {
    match e { XE::Goto(c, _) => li(ps, k, c as nat, nv, t2), _ => (seq![], Some(t2)) }
}

proof fn lemma_sl_pv(ns: Seq<Node>, q: Rho, vars: Seq<u64>, fl: Seq<bool>, bs: Seq<(usize, u64)>, bd: Seq<usize>, l: SL)
    requires agree(q, vars, fl), bs_ok(ns, q, bs, bd), sl_pub(ns, fl, bd, l), vars.len() > 0, fl[0],
    ensures sl_pv(ns, vars, bs, l) == sl_val(ns, q, l),
{
    match l {
        SL::Pc(_) => {},
        SL::Rd(a, _) | SL::Wr(a, _) => lemma_pv(ns, q, vars, fl, bs, bd, a),
        SL::Vt(xs) => {
            assert forall|i: int| 0 <= i < xs@.len() implies pv(ns, vars, bs, xs@[i]) == val(ns, q, #[trigger] xs@[i]) by { lemma_pv(ns, q, vars, fl, bs, bd, xs@[i]); }
            assert(sl_pv(ns, vars, bs, l)->Vt_0 =~= sl_val(ns, q, l)->Vt_0);
        },
    }
}

proof fn lemma_goto_vars(fls: Seq<Seq<bool>>, c: usize, ids: Seq<usize>, ns: Seq<Node>, q: Rho, vars: Seq<u64>, fl: Seq<bool>, bs: Seq<(usize, u64)>, bd: Seq<usize>)
    requires
        agree(q, vars, fl), bs_ok(ns, q, bs, bd), vars.len() >= V_CUT, c < fls.len(), fls[c as int].len() == V_CUT + ids.len(),
        forall|k: int| 0 <= k < V_CUT ==> #[trigger] fls[c as int][k] ==> fl[k],
        forall|k: int| 0 <= k < ids.len() && fls[c as int][V_CUT + k] ==> ispub(ns, fl, bd, #[trigger] ids[k]),
    ensures agrees(next_vars(ns, q, ids), new_vars(ns, vars, bs, ids), fls[c as int]),
{
    let (nv, v2) = (new_vars(ns, vars, bs, ids), next_vars(ns, q, ids));
    assert forall|k: int| 0 <= k < fls[c as int].len() && #[trigger] fls[c as int][k] implies nv[k] == v2[k] by {
        if k >= V_CUT {
            let _ = ids[k - V_CUT];
            assert(fls[c as int][V_CUT + (k - V_CUT)]);
            lemma_pv(ns, q, vars, fl, bs, bd, ids[k - V_CUT]);
        } else {
            assert(fl[k]);
        }
    }
}

/// **The interpreter follows the run**: on a trace that begins with the events of `q`'s path it emits that path's leaks, then what the next cut
/// leaks from variables that agree with `q`'s.
#[verifier::spinoff_prover]
pub proof fn lemma_walk(ps: Seq<Prog>, k: nat, fls: Seq<Seq<bool>>, n0: nat, w: PT, ns: Seq<Node>, q: Rho, vars: Seq<u64>, fl: Seq<bool>, bs: Seq<(usize, u64)>, bd: Seq<usize>, got: bool, t2: Seq<Event>) -> (nv: Seq<u64>)
    requires
        agree(q, vars, fl), bs_ok(ns, q, bs, bd), pt_pub(k, ns, fls, fl, bd, got, w), vars.len() >= V_CUT, fl[0], cs_ok(ps, ns, q, w),
        got ==> pend(ns, q, w).0.len() + t2.len() < n0,
        pend(ns, q, w).0.len() + t2.len() <= n0,
        !(pend(ns, q, w).2 is Dead),
    ensures
        walk(ps, k, n0, w, ns, vars, bs, pend(ns, q, w).0 + t2) == first(pend(ns, q, w).1, rest(ps, k, pend(ns, q, w).2, nv, t2)),
        pend(ns, q, w).2 matches XE::Goto(c, ids) ==> c < fls.len() && agrees(next_vars(ns, q, ids), nv, fls[c as int]),
    decreases w,
{
    hide(pv);
    hide(ispub);
    hide(val);
    hide(li);
    let t = pend(ns, q, w).0 + t2;
    match w {
        PT::Ev(e, x) => {
            let r = pend(ns, q, *x);
            assert(t[0] == sev(ns, q, e));
            assert(t.drop_first() =~= r.0 + t2);
            let b = binds(e, t[0])->Some_0;
            assert(bs_ok(ns, q, bs + b, bd + bds(e))) by {
                assert forall|k: int| 0 <= k < (bs + b).len() implies (#[trigger] (bs + b)[k]).0 == (bd + bds(e))[k] && (bs + b)[k].1 == val(ns, q, (bd + bds(e))[k]) by {
                    if k < bs.len() { assert(bs[k].0 == bd[k]); }
                }
            }
            let nv = lemma_walk(ps, k, fls, n0, *x, ns, q, vars, fl, bs + b, bd + bds(e), true, t2);
            assert(walk(ps, k, n0, w, ns, vars, bs, t) == walk(ps, k, n0, *x, ns, vars, bs + b, r.0 + t2));
            nv
        },
        PT::If(i, x, y) => {
            lemma_pv(ns, q, vars, fl, bs, bd, i);
            let nv = if val(ns, q, i) != 0 { lemma_walk(ps, k, fls, n0, *x, ns, q, vars, fl, bs, bd, got, t2) } else { lemma_walk(ps, k, fls, n0, *y, ns, q, vars, fl, bs, bd, got, t2) };
            assert(walk(ps, k, n0, w, ns, vars, bs, t) == first(pend(ns, q, w).1, rest(ps, k, pend(ns, q, w).2, nv, t2)));
            nv
        },
        PT::Lk(ls, x) => {
            let nv = lemma_walk(ps, k, fls, n0, *x, ns, q, vars, fl, bs, bd, got, t2);
            assert forall|k: int| 0 <= k < ls@.len() implies sl_pv(ns, vars, bs, ls@[k]) == sl_val(ns, q, #[trigger] ls@[k]) by { lemma_sl_pv(ns, q, vars, fl, bs, bd, ls@[k]); }
            assert(sl_pvs(ns, vars, bs, ls@) =~= sl_vals(ns, q, ls@));
            lemma_first_two(sl_vals(ns, q, ls@), pend(ns, q, *x).1, rest(ps, k, pend(ns, q, *x).2, nv, t2));
            assert(walk(ps, k, n0, w, ns, vars, bs, t) == first(pend(ns, q, w).1, rest(ps, k, pend(ns, q, w).2, nv, t2)));
            nv
        },
        PT::Call(c, x) => {
            let (r, u) = (pend(ns, q, *x), q.cs[c.v]);
            let cv = pvs(ns, vars, bs, c.ids@);
            assert forall|i: int| 0 <= i < c.ids@.len() && #[trigger] c.fl->Some_0@[i] implies cv[i] == valn(ns, q, c.ids@)[i] by { let _ = c.ids@[i]; lemma_pv(ns, q, vars, fl, bs, bd, c.ids@[i]); }
            assert(cv.len() == c.ids@.len());
            assert(agrees(valn(ns, q, c.ids@), cv, c.fl->Some_0@));
            assert(t =~= u.0 + (r.0 + t2));
            assert(li(ps, c.j as nat, 0, cv, u.0 + (r.0 + t2)) == (u.1, Some(r.0 + t2)));
            let nv = lemma_walk(ps, k, fls, n0, *x, ns, q, vars, fl, bs, bd, got, t2);
            lemma_first_two(u.1, r.1, rest(ps, k, r.2, nv, t2));
            lemma_walk_call(ps, k, n0, c, x, ns, vars, bs, t);
            assert(walk(ps, k, n0, w, ns, vars, bs, t) == first(pend(ns, q, w).1, rest(ps, k, pend(ns, q, w).2, nv, t2)));
            nv
        },
        PT::Mem(c, x) => {
            let nv = lemma_walk(ps, k, fls, n0, *x, ns, q, vars, fl, bs, bd, got, t2);
            assert forall|i: int| 0 <= i < c.ids@.len() implies pv(ns, vars, bs, c.ids@[i]) == val(ns, q, #[trigger] c.ids@[i]) by { lemma_pv(ns, q, vars, fl, bs, bd, c.ids@[i]); }
            assert(pvs(ns, vars, bs, c.ids@) =~= valn(ns, q, c.ids@));
            lemma_first_two(mem_ls(c.f, wrap(q.vars[0] + c.at), valn(ns, q, c.ids@)), pend(ns, q, *x).1, rest(ps, k, pend(ns, q, *x).2, nv, t2));
            assert(walk(ps, k, n0, w, ns, vars, bs, t) == first(pend(ns, q, w).1, rest(ps, k, pend(ns, q, w).2, nv, t2)));
            nv
        },
        PT::End => { assert(t =~= t2); lemma_first_none(rest(ps, k, XE::End, seq![], t2)); seq![] },
        PT::Goto(c, ids) => {
            assert(t =~= t2);
            let nv = new_vars(ns, vars, bs, ids@);
            lemma_goto_vars(fls, c, ids@, ns, q, vars, fl, bs, bd);
            lemma_first_none(li(ps, k, c as nat, nv, t2));
            lemma_walk_goto(ps, k, n0, c, ids, ns, vars, bs, t);
            assert(walk(ps, k, n0, w, ns, vars, bs, t) == first(pend(ns, q, w).1, rest(ps, k, pend(ns, q, w).2, nv, t2)));
            nv
        },
        PT::Dead => seq![],
    }
}

proof fn lemma_walk_call(ps: Seq<Prog>, k: nat, n0: nat, c: CT, x: Box<PT>, ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, t: Seq<Event>)
    requires c.j < k,
    ensures
        walk(ps, k, n0, PT::Call(c, x), ns, vars, bs, t) == ({
            let r = li(ps, c.j as nat, 0, pvs(ns, vars, bs, c.ids@), t);
            match r.1 { Some(t2) => first(r.0, walk(ps, k, n0, *x, ns, vars, bs, t2)), None => r }
        }),
{
}

proof fn lemma_walk_goto(ps: Seq<Prog>, k: nat, n0: nat, c: usize, ids: Vec<usize>, ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, t: Seq<Event>)
    requires t.len() < n0,
    ensures walk(ps, k, n0, PT::Goto(c, ids), ns, vars, bs, t) == li(ps, k, c as nat, new_vars(ns, vars, bs, ids@), t),
{
}

proof fn lemma_first_two(l: Seq<Leak>, l2: Seq<Leak>, r: Lo)
    ensures first(l, first(l2, r)) == first(l + l2, r),
{
    assert(l + (l2 + r.0) =~= (l + l2) + r.0);
}

proof fn lemma_first_none(r: Lo)
    ensures first(seq![], r) == r,
{
    assert(Seq::<Leak>::empty() + r.0 =~= r.0);
}

// ---- the check ----

pub open spec fn views(v: Seq<Vec<bool>>) -> Seq<Seq<bool>> { Seq::new(v.len(), |i: int| v[i]@) }

/// `fuel` bounds the depth, so that a deep term is refused rather than walked for ever.
pub fn is_pub(a: &Arena, fl: &Vec<bool>, bd: &Vec<usize>, i: usize, fuel: u8) -> (r: bool)
    ensures r ==> ispub(a.ns@, fl@, bd@, i),
    decreases fuel,
{
    let mut k: usize = 0;
    while k < bd.len()
        decreases bd@.len() - k,
    {
        if bd[k] == i { proof { assert(bd@[k as int] == i); } return true; }
        k += 1;
    }
    if i >= a.ns.len() || fuel == 0 { return false; }
    match a.ns[i] {
        Node::Var(k) => k < fl.len() && fl[k],
        Node::Const(_) => true,
        Node::Bin(_, x, y) => x < i && y < i && is_pub(a, fl, bd, x, fuel - 1) && is_pub(a, fl, bd, y, fuel - 1),
        Node::Low(_, x) => x < i && is_pub(a, fl, bd, x, fuel - 1),
        Node::Load(_, _) | Node::Can(_, _, _) | Node::Live(_, _) => false,
    }
}

pub const PDEPTH: u8 = 16;

fn all_pub(a: &Arena, fl: &Vec<bool>, bd: &Vec<usize>, xs: &Vec<usize>) -> (r: bool)
    ensures r ==> forall|i: int| 0 <= i < xs@.len() ==> ispub(a.ns@, fl@, bd@, #[trigger] xs@[i]),
{
    let mut k: usize = 0;
    while k < xs.len()
        invariant k <= xs@.len(), forall|i: int| 0 <= i < k ==> ispub(a.ns@, fl@, bd@, #[trigger] xs@[i]),
        decreases xs@.len() - k,
    {
        if !is_pub(a, fl, bd, xs[k], PDEPTH) { return false; }
        k += 1;
    }
    true
}

fn sls_pub(a: &Arena, fl: &Vec<bool>, bd: &Vec<usize>, ls: &Vec<SL>) -> (r: bool)
    ensures r ==> forall|i: int| 0 <= i < ls@.len() ==> sl_pub(a.ns@, fl@, bd@, #[trigger] ls@[i]),
{
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), forall|i: int| 0 <= i < k ==> sl_pub(a.ns@, fl@, bd@, #[trigger] ls@[i]),
        decreases ls@.len() - k,
    {
        let ok = match &ls[k] {
            SL::Pc(_) => true,
            SL::Rd(x, _) | SL::Wr(x, _) => is_pub(a, fl, bd, *x, PDEPTH),
            SL::Vt(xs) => all_pub(a, fl, bd, xs),
        };
        if !ok { return false; }
        k += 1;
    }
    true
}

fn goto_pub(a: &Arena, f2: &Vec<bool>, fl: &Vec<bool>, bd: &Vec<usize>, ids: &Vec<usize>) -> (r: bool)
    requires fl@.len() >= V_CUT,
    ensures
        r ==> f2@.len() == V_CUT + ids@.len() && (forall|k: int| 0 <= k < V_CUT ==> #[trigger] f2@[k] ==> fl@[k])
            && forall|k: int| 0 <= k < ids@.len() && f2@[V_CUT + k] ==> ispub(a.ns@, fl@, bd@, #[trigger] ids@[k]),
{
    if ids.len() > usize::MAX - V_CUT || f2.len() != V_CUT + ids.len() { return false; }
    let mut k: usize = 0;
    while k < V_CUT
        invariant k <= V_CUT, f2@.len() == V_CUT + ids@.len(), fl@.len() >= V_CUT, forall|j: int| 0 <= j < k ==> #[trigger] f2@[j] ==> fl@[j],
        decreases V_CUT - k,
    {
        if f2[k] && !fl[k] { return false; }
        k += 1;
    }
    let mut k: usize = 0;
    while k < ids.len()
        invariant
            k <= ids@.len(), f2@.len() == V_CUT + ids@.len(), f2@.len() <= usize::MAX,
            forall|j: int| 0 <= j < k && f2@[V_CUT + j] ==> ispub(a.ns@, fl@, bd@, #[trigger] ids@[j]),
        decreases ids@.len() - k,
    {
        if f2[V_CUT + k] && !is_pub(a, fl, bd, ids[k], PDEPTH) { return false; }
        k += 1;
    }
    true
}

fn call_pub(a: &Arena, k: usize, c: &CT, fl: &Vec<bool>, bd: &Vec<usize>) -> (r: bool)
    ensures
        r ==> c.j < k && c.fl is Some && c.fl->Some_0@.len() == c.ids@.len()
            && forall|i: int| 0 <= i < c.ids@.len() && c.fl->Some_0@[i] ==> ispub(a.ns@, fl@, bd@, #[trigger] c.ids@[i]),
{
    if c.j >= k { return false; }
    let f = match &c.fl { Some(f) => f, None => return false };
    if f.len() != c.ids.len() { return false; }
    let mut i: usize = 0;
    while i < f.len()
        invariant i <= f@.len() == c.ids@.len(), forall|j: int| 0 <= j < i && f@[j] ==> ispub(a.ns@, fl@, bd@, #[trigger] c.ids@[j]),
        decreases f@.len() - i,
    {
        if f[i] && !is_pub(a, fl, bd, c.ids[i], PDEPTH) { return false; }
        i += 1;
    }
    true
}

pub fn pt_pub_x(k: usize, a: &Arena, fls: &Vec<Vec<bool>>, fl: &Vec<bool>, bd: &mut Vec<usize>, got: bool, w: &PT) -> (r: bool)
    requires fl@.len() >= V_CUT,
    ensures r ==> pt_pub(k as nat, a.ns@, views(fls@), fl@, old(bd)@, got, *w), final(bd)@ == old(bd)@,
    decreases w,
{
    match w {
        PT::Ev(e, x) => {
            let ghost b0 = bd@;
            let two = match e.k { EK::Div | EK::Range => true, _ => false };
            bd.push(e.a);
            if two { bd.push(e.b); }
            proof { assert(bd@ =~= b0 + bds(*e)); }
            let r = pt_pub_x(k, a, fls, fl, bd, true, x);
            if two { bd.pop(); }
            bd.pop();
            proof { assert(bd@ =~= b0); }
            r
        },
        PT::If(i, x, y) => is_pub(a, fl, bd, *i, PDEPTH) && pt_pub_x(k, a, fls, fl, bd, got, x) && pt_pub_x(k, a, fls, fl, bd, got, y),
        PT::Lk(ls, x) => sls_pub(a, fl, bd, ls) && pt_pub_x(k, a, fls, fl, bd, got, x),
        PT::Call(c, x) => call_pub(a, k, c, fl, bd) && pt_pub_x(k, a, fls, fl, bd, got, x),
        PT::Mem(c, x) => all_pub(a, fl, bd, &c.ids) && pt_pub_x(k, a, fls, fl, bd, got, x),
        PT::End | PT::Dead => true,
        PT::Goto(c, ids) => got && *c < fls.len() && goto_pub(a, &fls[*c], fl, bd, ids),
    }
}

} // verus!
