//! What an accepted function leaks, as a function of its MIR trace (docs/x86/design.md §8). The checker unfolds each
//! segment between two cuts into a tree: the MIR events first, then the machine's leaks. `li` interprets the trees of a
//! function against a MIR trace: it reads events, whose payloads give values to terms, and emits the machine's leaks of a
//! segment once the segment's events have been read. It never sees a register or memory, only the layout words, so it
//! is a `LeakFn` by construction. `pt_pub` checks that every term it needs is one it can evaluate.
#[cfg(verus_keep_ghost)]
use crate::refine::prefix;
use crate::state::Leak;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_sym::*;
use crate::tv_term::*;
use ctcore::sem::Event;
use vstd::prelude::*;

verus! {

/// The machine's part: leaks, a split on a 0/1 term, the return, or cut `c` with the terms of its variables.
pub enum XT { Lk(Vec<SL>, Box<XT>), If(usize, Box<XT>, Box<XT>), End, Goto(usize, Vec<usize>) }

/// A segment: a MIR event, a split on a term (nonzero: left), the machine's part, or no run.
pub enum PT { Ev(SE, Box<PT>), If(usize, Box<PT>, Box<PT>), X(XT), Dead }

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
            Node::Load(_, _) => 0,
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
        Node::Load(_, _) => false,
    }
}

/// `vars` has `q`'s value wherever `fl` marks a variable.
pub open spec fn agree(q: Rho, vars: Seq<u64>, fl: Seq<bool>) -> bool {
    &&& vars.len() == q.vars.len() && fl.len() == vars.len()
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
        (EK::Div, Event::DivOps(v, w)) => Some(seq![(e.a, v as u64), (e.b, w as u64)]),
        _ => None,
    }
}

pub open spec fn bds(e: SE) -> Seq<usize> { if e.k is Div { seq![e.a, e.b] } else { seq![e.a] } }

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

/// The leaks of the run from cut `c`, whose variables are `vars`, on what is left of the MIR trace, `t`.
pub open spec fn li(p: Prog, c: nat, vars: Seq<u64>, t: Seq<Event>) -> Seq<Leak>
    decreases t.len(), 2nat, PT::Dead,
{
    if c < p.cuts.len() { walk(p, t.len(), p.cuts[c as int].t, p.cuts[c as int].a.ns@, vars, seq![], t) } else { seq![] }
}

/// A segment that began with `n0` events left. One that reads no event ends the interpretation at its `Goto`: a MIR loop
/// without an event has no exit.
pub open spec fn walk(p: Prog, n0: nat, w: PT, ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, t: Seq<Event>) -> Seq<Leak>
    decreases n0, 1nat, w,
{
    match w {
        PT::Ev(e, x) => if t.len() == 0 { seq![] } else {
            match binds(e, t[0]) { Some(b) => walk(p, n0, *x, ns, vars, bs + b, t.drop_first()), None => seq![] }
        },
        PT::If(i, x, y) => if pv(ns, vars, bs, i) != 0 { walk(p, n0, *x, ns, vars, bs, t) } else { walk(p, n0, *y, ns, vars, bs, t) },
        PT::X(x) => xwalk(p, n0, x, ns, vars, bs, t),
        PT::Dead => seq![],
    }
}

pub open spec fn new_vars(ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, ids: Seq<usize>) -> Seq<u64> {
    vars.take(V_CUT as int) + Seq::new(ids.len(), |k: int| pv(ns, vars, bs, ids[k]))
}

pub open spec fn xwalk(p: Prog, n0: nat, w: XT, ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, t: Seq<Event>) -> Seq<Leak>
    decreases n0, 0nat, w,
{
    match w {
        XT::Lk(ls, x) => sl_pvs(ns, vars, bs, ls@) + xwalk(p, n0, *x, ns, vars, bs, t),
        XT::If(i, x, y) => if pv(ns, vars, bs, i) != 0 { xwalk(p, n0, *x, ns, vars, bs, t) } else { xwalk(p, n0, *y, ns, vars, bs, t) },
        XT::End => seq![],
        XT::Goto(c, ids) => if t.len() < n0 { li(p, c as nat, new_vars(ns, vars, bs, ids@), t) } else { seq![] },
    }
}

// ---- monotone in the trace ----

/// `li` on a longer trace. `n0` differs between the two runs by what the longer trace has more.
proof fn lemma_li_mono(p: Prog, c: nat, vars: Seq<u64>, s: Seq<Event>, t: Seq<Event>)
    requires s.len() <= t.len(), t.take(s.len() as int) == s,
    ensures prefix(li(p, c, vars, s), li(p, c, vars, t)),
    decreases s.len(), 2nat, PT::Dead,
{
    if c < p.cuts.len() {
        lemma_walk_mono(p, s.len(), t.len(), p.cuts[c as int].t, p.cuts[c as int].a.ns@, vars, seq![], s, t);
    }
    assert(forall|z: Seq<Leak>| #[trigger] z.take(0) =~= Seq::<Leak>::empty());
}

proof fn lemma_walk_mono(p: Prog, m0: nat, n0: nat, w: PT, ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, s: Seq<Event>, t: Seq<Event>)
    requires s.len() <= t.len(), t.take(s.len() as int) == s, m0 - s.len() == n0 - t.len(),
    ensures prefix(walk(p, m0, w, ns, vars, bs, s), walk(p, n0, w, ns, vars, bs, t)),
    decreases m0, 1nat, w,
{
    match w {
        PT::Ev(e, x) => if s.len() > 0 {
            assert(s[0] == t[0]);
            if let Some(b) = binds(e, t[0]) {
                assert(t.drop_first().take(s.drop_first().len() as int) =~= s.drop_first());
                lemma_walk_mono(p, m0, n0, *x, ns, vars, bs + b, s.drop_first(), t.drop_first());
            }
        },
        PT::If(i, x, y) => if pv(ns, vars, bs, i) != 0 { lemma_walk_mono(p, m0, n0, *x, ns, vars, bs, s, t); } else {
            lemma_walk_mono(p, m0, n0, *y, ns, vars, bs, s, t);
        },
        PT::X(x) => lemma_xwalk_mono(p, m0, n0, x, ns, vars, bs, s, t),
        PT::Dead => {},
    }
    assert(forall|z: Seq<Leak>| #[trigger] z.take(0) =~= Seq::<Leak>::empty());
}

proof fn lemma_xwalk_mono(p: Prog, m0: nat, n0: nat, w: XT, ns: Seq<Node>, vars: Seq<u64>, bs: Seq<(usize, u64)>, s: Seq<Event>, t: Seq<Event>)
    requires s.len() <= t.len(), t.take(s.len() as int) == s, m0 - s.len() == n0 - t.len(),
    ensures prefix(xwalk(p, m0, w, ns, vars, bs, s), xwalk(p, n0, w, ns, vars, bs, t)),
    decreases m0, 0nat, w,
{
    match w {
        XT::Lk(ls, x) => {
            lemma_xwalk_mono(p, m0, n0, *x, ns, vars, bs, s, t);
            let (l, u, v) = (sl_pvs(ns, vars, bs, ls@), xwalk(p, m0, *x, ns, vars, bs, s), xwalk(p, n0, *x, ns, vars, bs, t));
            assert((l + v).take((l + u).len() as int) =~= l + v.take(u.len() as int));
        },
        XT::If(i, x, y) => if pv(ns, vars, bs, i) != 0 { lemma_xwalk_mono(p, m0, n0, *x, ns, vars, bs, s, t); } else {
            lemma_xwalk_mono(p, m0, n0, *y, ns, vars, bs, s, t);
        },
        XT::End => {},
        XT::Goto(c, ids) => if s.len() < m0 { lemma_li_mono(p, c as nat, new_vars(ns, vars, bs, ids@), s, t); },
    }
    assert(forall|z: Seq<Leak>| #[trigger] z.take(0) =~= Seq::<Leak>::empty());
}

pub proof fn lemma_mono(p: Prog, c: nat, vars: Seq<u64>, t: Seq<Event>, j: int)
    requires 0 <= j <= t.len(),
    ensures prefix(li(p, c, vars, t.take(j)), li(p, c, vars, t)),
{
    lemma_li_mono(p, c, vars, t.take(j), t);
}

// ---- the tree under a valuation ----

/// Where a segment ends.
pub enum XE { End, Goto(usize, Seq<usize>), Dead }

pub open spec fn xend(ns: Seq<Node>, q: Rho, w: XT) -> (Seq<Leak>, XE)
    decreases w,
{
    match w {
        XT::Lk(ls, x) => { let r = xend(ns, q, *x); (sl_vals(ns, q, ls@) + r.0, r.1) },
        XT::If(i, x, y) => if val(ns, q, i) != 0 { xend(ns, q, *x) } else { xend(ns, q, *y) },
        XT::End => (seq![], XE::End),
        XT::Goto(c, ids) => (seq![], XE::Goto(c, ids@)),
    }
}

/// The events, the leaks and the end of the path `q` takes.
pub open spec fn pend(ns: Seq<Node>, q: Rho, w: PT) -> (Seq<Event>, Seq<Leak>, XE)
    decreases w,
{
    match w {
        PT::Ev(e, x) => { let r = pend(ns, q, *x); (seq![sev(ns, q, e)] + r.0, r.1, r.2) },
        PT::If(i, x, y) => if val(ns, q, i) != 0 { pend(ns, q, *x) } else { pend(ns, q, *y) },
        PT::X(x) => { let r = xend(ns, q, x); (seq![], r.0, r.1) },
        PT::Dead => (seq![], seq![], XE::Dead),
    }
}

pub open spec fn xt_in(ns: Seq<Node>, w: XT) -> bool
    decreases w,
{
    match w {
        XT::Lk(ls, x) => sls_in(ns, ls@) && xt_in(ns, *x),
        XT::If(i, x, y) => i < ns.len() && xt_in(ns, *x) && xt_in(ns, *y),
        XT::End => true,
        XT::Goto(_, ids) => forall|k: int| 0 <= k < ids@.len() ==> #[trigger] ids@[k] < ns.len(),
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

pub proof fn lemma_xt_ext(a: Arena, b: Arena, w: XT)
    requires ext(a, b), xt_in(a.ns@, w),
    ensures xt_in(b.ns@, w), forall|q: Rho| #[trigger] xend(b.ns@, q, w) == xend(a.ns@, q, w),
    decreases w,
{
    match w {
        XT::Lk(ls, x) => { lemma_sls_ext(a, b, ls@); lemma_xt_ext(a, b, *x); },
        XT::If(i, x, y) => { lemma_ext(a, b); lemma_xt_ext(a, b, *x); lemma_xt_ext(a, b, *y); },
        XT::End => {},
        XT::Goto(_, ids) => assert forall|k: int| 0 <= k < ids@.len() implies #[trigger] ids@[k] < b.ns@.len() by { assert(ids@[k] < a.ns@.len()); },
    }
    assert forall|q: Rho| #[trigger] xend(b.ns@, q, w) == xend(a.ns@, q, w) by {
        match w {
            XT::Lk(ls, x) => {
                assert(sl_vals(b.ns@, q, ls@) == sl_vals(a.ns@, q, ls@));
                assert(xend(b.ns@, q, *x) == xend(a.ns@, q, *x));
            },
            XT::If(i, x, y) => {
                assert(val(b.ns@, q, i) == val(a.ns@, q, i));
                assert(xend(b.ns@, q, *x) == xend(a.ns@, q, *x) && xend(b.ns@, q, *y) == xend(a.ns@, q, *y));
            },
            _ => {},
        }
    }
}

/// Every term the interpreter evaluates is one it can: `fls[c]` marks the public variables of cut `c`.
pub open spec fn xt_pub(ns: Seq<Node>, fls: Seq<Seq<bool>>, fl: Seq<bool>, bd: Seq<usize>, w: XT) -> bool
    decreases w,
{
    match w {
        XT::Lk(ls, x) => (forall|k: int| 0 <= k < ls@.len() ==> sl_pub(ns, fl, bd, #[trigger] ls@[k])) && xt_pub(ns, fls, fl, bd, *x),
        XT::If(i, x, y) => ispub(ns, fl, bd, i) && xt_pub(ns, fls, fl, bd, *x) && xt_pub(ns, fls, fl, bd, *y),
        XT::End => true,
        XT::Goto(c, ids) => c < fls.len() && fls[c as int].len() == V_CUT + ids@.len()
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

/// `got`: an event has been read, without which a `Goto` ends the interpretation.
pub open spec fn pt_pub(ns: Seq<Node>, fls: Seq<Seq<bool>>, fl: Seq<bool>, bd: Seq<usize>, got: bool, w: PT) -> bool
    decreases w,
{
    match w {
        PT::Ev(e, x) => pt_pub(ns, fls, fl, bd + bds(e), true, *x),
        PT::If(i, x, y) => ispub(ns, fl, bd, i) && pt_pub(ns, fls, fl, bd, got, *x) && pt_pub(ns, fls, fl, bd, got, *y),
        PT::X(x) => xt_pub(ns, fls, fl, bd, x) && (got || no_goto(x)),
        PT::Dead => true,
    }
}

pub open spec fn no_goto(w: XT) -> bool
    decreases w,
{
    match w { XT::Lk(_, x) => no_goto(*x), XT::If(_, x, y) => no_goto(*x) && no_goto(*y), XT::End => true, XT::Goto(_, _) => false }
}

/// The valuation at cut `c` reached from `q`: the entry's variables, then the values of `ids`.
pub open spec fn next_vars(ns: Seq<Node>, q: Rho, ids: Seq<usize>) -> Seq<u64> {
    q.vars.take(V_CUT as int) + Seq::new(ids.len(), |k: int| val(ns, q, ids[k]))
}

/// What the interpreter emits after the segment that ended in `e` with `t2` left.
pub open spec fn rest(p: Prog, e: XE, nv: Seq<u64>, t2: Seq<Event>) -> Seq<Leak> {
    match e { XE::Goto(c, _) => li(p, c as nat, nv, t2), _ => seq![] }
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

/// The interpreter's machine part is what `q` leaks, then what the next cut leaks from variables that agree with `q`'s.
proof fn lemma_xwalk(p: Prog, fls: Seq<Seq<bool>>, n0: nat, w: XT, ns: Seq<Node>, q: Rho, vars: Seq<u64>, fl: Seq<bool>, bs: Seq<(usize, u64)>, bd: Seq<usize>, t: Seq<Event>) -> (nv: Seq<u64>)
    requires
        agree(q, vars, fl), bs_ok(ns, q, bs, bd), xt_pub(ns, fls, fl, bd, w), vars.len() >= V_CUT, fl[0],
        t.len() < n0 || no_goto(w),
    ensures
        xwalk(p, n0, w, ns, vars, bs, t) == xend(ns, q, w).0 + rest(p, xend(ns, q, w).1, nv, t),
        xend(ns, q, w).1 matches XE::Goto(c, ids) ==> c < fls.len()
            && agree(Rho { vars: next_vars(ns, q, ids), ..q }, nv, fls[c as int]),
        !(xend(ns, q, w).1 is Dead),
    decreases w,
{
    match w {
        XT::Lk(ls, x) => {
            let nv = lemma_xwalk(p, fls, n0, *x, ns, q, vars, fl, bs, bd, t);
            assert forall|k: int| 0 <= k < ls@.len() implies sl_pv(ns, vars, bs, ls@[k]) == sl_val(ns, q, #[trigger] ls@[k]) by { lemma_sl_pv(ns, q, vars, fl, bs, bd, ls@[k]); }
            assert(sl_pvs(ns, vars, bs, ls@) =~= sl_vals(ns, q, ls@));
            let r = xend(ns, q, *x);
            assert(sl_vals(ns, q, ls@) + (r.0 + rest(p, r.1, nv, t)) =~= (sl_vals(ns, q, ls@) + r.0) + rest(p, r.1, nv, t));
            nv
        },
        XT::If(i, x, y) => {
            lemma_pv(ns, q, vars, fl, bs, bd, i);
            if val(ns, q, i) != 0 { lemma_xwalk(p, fls, n0, *x, ns, q, vars, fl, bs, bd, t) } else { lemma_xwalk(p, fls, n0, *y, ns, q, vars, fl, bs, bd, t) }
        },
        XT::End => { assert(Seq::<Leak>::empty() + Seq::<Leak>::empty() =~= Seq::<Leak>::empty()); seq![] },
        XT::Goto(c, ids) => {
            let nv = new_vars(ns, vars, bs, ids@);
            let q2 = Rho { vars: next_vars(ns, q, ids@), ..q };
            assert forall|k: int| 0 <= k < fls[c as int].len() && #[trigger] fls[c as int][k] implies nv[k] == q2.vars[k] by {
                if k >= V_CUT {
                    let _ = ids@[k - V_CUT];
                    assert(fls[c as int][V_CUT + (k - V_CUT)]);
                    lemma_pv(ns, q, vars, fl, bs, bd, ids@[k - V_CUT]);
                } else {
                    assert(fl[k]);
                }
            }
            let l = li(p, c as nat, nv, t);
            assert(Seq::<Leak>::empty() + l =~= l);
            nv
        },
    }
}

/// **The interpreter follows the run**: on a trace that begins with the events of `q`'s path it emits that path's leaks.
pub proof fn lemma_walk(p: Prog, fls: Seq<Seq<bool>>, n0: nat, w: PT, ns: Seq<Node>, q: Rho, vars: Seq<u64>, fl: Seq<bool>, bs: Seq<(usize, u64)>, bd: Seq<usize>, got: bool, t2: Seq<Event>) -> (nv: Seq<u64>)
    requires
        agree(q, vars, fl), bs_ok(ns, q, bs, bd), pt_pub(ns, fls, fl, bd, got, w), vars.len() >= V_CUT, fl[0],
        got ==> pend(ns, q, w).0.len() + t2.len() < n0,
        pend(ns, q, w).0.len() + t2.len() <= n0,
        !(pend(ns, q, w).2 is Dead),
    ensures
        walk(p, n0, w, ns, vars, bs, pend(ns, q, w).0 + t2) == pend(ns, q, w).1 + rest(p, pend(ns, q, w).2, nv, t2),
        pend(ns, q, w).2 matches XE::Goto(c, ids) ==> c < fls.len() && agree(Rho { vars: next_vars(ns, q, ids), ..q }, nv, fls[c as int]),
    decreases w,
{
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
            lemma_walk(p, fls, n0, *x, ns, q, vars, fl, bs + b, bd + bds(e), true, t2)
        },
        PT::If(i, x, y) => {
            lemma_pv(ns, q, vars, fl, bs, bd, i);
            if val(ns, q, i) != 0 { lemma_walk(p, fls, n0, *x, ns, q, vars, fl, bs, bd, got, t2) } else { lemma_walk(p, fls, n0, *y, ns, q, vars, fl, bs, bd, got, t2) }
        },
        PT::X(x) => { assert(t =~= t2); lemma_xwalk(p, fls, n0, x, ns, q, vars, fl, bs, bd, t2) },
        PT::Dead => seq![],
    }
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
        Node::Load(_, _) => false,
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

pub fn xt_pub_x(a: &Arena, fls: &Vec<Vec<bool>>, fl: &Vec<bool>, bd: &Vec<usize>, w: &XT) -> (r: bool)
    requires fl@.len() >= V_CUT,
    ensures r ==> xt_pub(a.ns@, views(fls@), fl@, bd@, *w),
    decreases w,
{
    match w {
        XT::Lk(ls, x) => sls_pub(a, fl, bd, ls) && xt_pub_x(a, fls, fl, bd, x),
        XT::If(i, x, y) => is_pub(a, fl, bd, *i, PDEPTH) && xt_pub_x(a, fls, fl, bd, x) && xt_pub_x(a, fls, fl, bd, y),
        XT::End => true,
        XT::Goto(c, ids) => *c < fls.len() && goto_pub(a, &fls[*c], fl, bd, ids),
    }
}

fn no_goto_x(w: &XT) -> (r: bool)
    ensures r == no_goto(*w),
    decreases w,
{
    match w { XT::Lk(_, x) => no_goto_x(x), XT::If(_, x, y) => no_goto_x(x) && no_goto_x(y), XT::End => true, XT::Goto(_, _) => false }
}

pub fn pt_pub_x(a: &Arena, fls: &Vec<Vec<bool>>, fl: &Vec<bool>, bd: &mut Vec<usize>, got: bool, w: &PT) -> (r: bool)
    requires fl@.len() >= V_CUT,
    ensures r ==> pt_pub(a.ns@, views(fls@), fl@, old(bd)@, got, *w), final(bd)@ == old(bd)@,
    decreases w,
{
    match w {
        PT::Ev(e, x) => {
            let ghost b0 = bd@;
            let two = match e.k { EK::Div => true, _ => false };
            bd.push(e.a);
            if two { bd.push(e.b); }
            proof { assert(bd@ =~= b0 + bds(*e)); }
            let r = pt_pub_x(a, fls, fl, bd, true, x);
            if two { bd.pop(); }
            bd.pop();
            proof { assert(bd@ =~= b0); }
            r
        },
        PT::If(i, x, y) => is_pub(a, fl, bd, *i, PDEPTH) && pt_pub_x(a, fls, fl, bd, got, x) && pt_pub_x(a, fls, fl, bd, got, y),
        PT::X(x) => xt_pub_x(a, fls, fl, bd, x) && (got || no_goto_x(x)),
        PT::Dead => true,
    }
}

} // verus!
