//! Cuts (docs/x86/design.md §8): a point where the MIR and the machine meet, as a symbolic frame and a symbolic state over
//! an arena of its own, whose variables past the entry's are the cut's. `enter` checks that a path of another segment
//! arrives in it: the cut's variables are read off the arriving state (`src`), and every other term of the cut, rebuilt
//! over them in the arriving arena, must be the term found there.
use crate::abi::Layout;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::tv_leak::next_vars;
use crate::tv_sym::*;
use crate::tv_term::*;
use ctcore::sem::Frame;
use ctmir::interp_val::CVal;
use vstd::prelude::*;

verus! {

/// Where the value of a cut's variable is found on arrival: a register, a stack slot (`Slot`'s `off`, `n`), or an int local.
#[derive(Clone, Copy)]
pub enum Src { Reg(usize), Stk(u64, u8), Loc(usize) }

/// `bb` is the block of the MIR body the cut is at, `m.pc` the image offset. Variable `V_CUT + k` is found at `src[k]`; `fl` marks
/// the variables the leakage may depend on. `facts` hold there.
pub struct Cut { pub a: Arena, pub m: MS, pub f: SF, pub bb: usize, pub facts: Vec<Fact>, pub src: Vec<Src>, pub fl: Vec<bool> }

pub open spec fn cut_in(c: Cut, stk: u64) -> bool {
    &&& c.a.wf() && ms_in(c.a.ns@, stk, c.m) && sf_in(c.a.ns@, c.f) && facts_in(c.a.ns@, c.facts@)
    &&& c.fl@.len() == V_CUT + c.src@.len()
}

/// The MIR frame `fr` and the machine state `s` are at cut `c` under `q`.
pub open spec fn at_cut(c: Cut, q: Rho, lay: Layout, s0: MState, fr: Frame, s: MState) -> bool {
    &&& q.vars.len() == V_CUT + c.src@.len()
    &&& facts_ok(c.a.ns@, q, c.facts@)
    &&& fr == sframe(c.a.ns@, q, c.f)
    &&& msim(c.a.ns@, q, lay, s0, c.m, s)
}

/// The valuation at a cut entered from `q` with the variables' terms `ids` and the frame `g`.
pub open spec fn enter_q(ns: Seq<Node>, q: Rho, ids: Seq<usize>, g: SF) -> Rho {
    Rho { vars: next_vars(ns, q, ids), mem: q.mem, vals: svals(ns, q, g.locals@), gs: q.gs, cs: q.cs, may: q.may, lv: q.lv }
}

pub open spec fn ids_in(ns: Seq<Node>, ids: Seq<usize>) -> bool { forall|k: int| 0 <= k < ids.len() ==> #[trigger] ids[k] < ns.len() }

/// Term `r` of `ns` is the cut's term `i` over `ids`.
pub open spec fn inst_is(bs: Seq<Node>, i: usize, ids: Seq<usize>, n0: Seq<Node>, ns: Seq<Node>, r: usize) -> bool {
    forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && q2.vars == next_vars(n0, q, ids) && q2.mem == q.mem ==>
        #[trigger] val(ns, q, r) == #[trigger] val(bs, q2, i)
}

pub proof fn lemma_inst_ext(a: Arena, b: Arena, ids: Seq<usize>)
    requires ext(a, b), ids_in(a.ns@, ids),
    ensures ids_in(b.ns@, ids), forall|q: Rho| #[trigger] next_vars(b.ns@, q, ids) == next_vars(a.ns@, q, ids),
{
    assert forall|q: Rho| #[trigger] next_vars(b.ns@, q, ids) == next_vars(a.ns@, q, ids) by {
        assert forall|k: int| 0 <= k < ids.len() implies val(b.ns@, q, ids[k]) == val(a.ns@, q, #[trigger] ids[k]) by { lemma_ext_val(a, b, q, ids[k]); }
        assert(next_vars(b.ns@, q, ids) =~= next_vars(a.ns@, q, ids));
    }
    assert forall|k: int| 0 <= k < ids.len() implies #[trigger] ids[k] < b.ns@.len() by {}
}

/// Rebuilds the cut's term `i` over `ids`.
pub fn inst(b: &Arena, i: usize, ids: &Vec<usize>, a: &mut Arena, fuel: u8) -> (r: Option<usize>)
    requires old(a).wf(), ids_in(old(a).ns@, ids@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(x) ==> final(a).has(x) && inst_is(b.ns@, i, ids@, old(a).ns@, final(a).ns@, x),
    decreases fuel,
{
    if fuel == 0 || i >= b.ns.len() { return None; }
    let ghost a0 = *a;
    match b.ns[i] {
        Node::Var(k) => if k >= V_CUT {
            if k - V_CUT < ids.len() {
                proof { assert(ids@[k - V_CUT] < a.ns@.len()); }
                Some(ids[k - V_CUT])
            } else { None }
        } else {
            let r = intern(a, Node::Var(k));
            Some(r)
        },
        Node::Const(c) => Some(konst(a, c)),
        Node::Bin(op, x, y) => {
            if x >= i || y >= i { return None; }
            let u = match inst(b, x, ids, a, fuel - 1) { Some(u) => u, None => return None };
            let ghost a1 = *a;
            proof { lemma_inst_ext(a0, a1, ids@); }
            let v = match inst(b, y, ids, a, fuel - 1) { Some(v) => v, None => return None };
            let ghost a2 = *a;
            proof { lemma_ext(a1, a2); }
            let r = bin(a, op, u, v, 8);
            proof {
                assert forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && q2.vars == next_vars(a0.ns@, q, ids@) && q2.mem == q.mem implies
                    #[trigger] val(a.ns@, q, r) == #[trigger] val(b.ns@, q2, i) by {
                    assert(next_vars(a1.ns@, q, ids@) == next_vars(a0.ns@, q, ids@));
                    assert(val(a1.ns@, q, u) == val(b.ns@, q2, x));
                    assert(val(a2.ns@, q, v) == val(b.ns@, q2, y));
                }
            }
            Some(r)
        },
        Node::Low(n, x) => {
            if x >= i { return None; }
            let u = match inst(b, x, ids, a, fuel - 1) { Some(u) => u, None => return None };
            let ghost a1 = *a;
            let r = low(a, n, u);
            proof {
                assert forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && q2.vars == next_vars(a0.ns@, q, ids@) && q2.mem == q.mem implies
                    #[trigger] val(a.ns@, q, r) == #[trigger] val(b.ns@, q2, i) by {
                    assert(val(a1.ns@, q, u) == val(b.ns@, q2, x));
                }
            }
            Some(r)
        },
        Node::Can(_, _, _) | Node::Live(_, _) => None,
        Node::Load(n, x) => {
            if x >= i || !(n == 1 || n == 2 || n == 4 || n == 8) { return None; }
            let u = match inst(b, x, ids, a, fuel - 1) { Some(u) => u, None => return None };
            let ghost a1 = *a;
            let r = load(a, n, u);
            proof {
                assert forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && q2.vars == next_vars(a0.ns@, q, ids@) && q2.mem == q.mem implies
                    #[trigger] val(a.ns@, q, r) == #[trigger] val(b.ns@, q2, i) by {
                    assert(val(a1.ns@, q, u) == val(b.ns@, q2, x));
                }
            }
            Some(r)
        },
    }
}

pub const IDEPTH: u8 = 32;

/// The cut's term `i` is the term `x` found on arrival.
fn same(b: &Arena, i: usize, ids: &Vec<usize>, a: &mut Arena, x: usize) -> (r: bool)
    requires old(a).wf(), ids_in(old(a).ns@, ids@), old(a).has(x),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> inst_is(b.ns@, i, ids@, old(a).ns@, old(a).ns@, x),
{
    let ghost a0 = *a;
    match inst(b, i, ids, a, IDEPTH) {
        Some(y) => {
            proof {
                if x == y {
                    assert forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && q2.vars == next_vars(a0.ns@, q, ids@) && q2.mem == q.mem implies
                        #[trigger] val(a0.ns@, q, x) == #[trigger] val(b.ns@, q2, i) by {
                        lemma_ext_val(a0, *a, q, x);
                        assert(val(a.ns@, q, y) == val(b.ns@, q2, i));
                    }
                }
            }
            x == y
        },
        None => false,
    }
}

/// The value `x` of a local on arrival is the cut's `t`.
pub open spec fn sv_is(bs: Seq<Node>, t: SV, ids: Seq<usize>, ns: Seq<Node>, x: SV) -> bool {
    forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && q2.vars == next_vars(ns, q, ids) && q2.mem == q.mem ==>
        #[trigger] sval(ns, q, x) == #[trigger] sval(bs, q2, t)
}

proof fn lemma_sv_is_ext(bs: Seq<Node>, t: SV, ids: Seq<usize>, a: Arena, b: Arena, x: SV)
    requires sv_is(bs, t, ids, b.ns@, x), ext(a, b), ids_in(a.ns@, ids), sv_in(a.ns@, x),
    ensures sv_is(bs, t, ids, a.ns@, x),
{
    lemma_inst_ext(a, b, ids);
    assert forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && q2.vars == next_vars(a.ns@, q, ids) && q2.mem == q.mem implies
        #[trigger] sval(a.ns@, q, x) == #[trigger] sval(bs, q2, t) by {
        lemma_sval_ext(a, b, q, x);
        assert(next_vars(b.ns@, q, ids) == next_vars(a.ns@, q, ids));
        assert(sval(b.ns@, q, x) == sval(bs, q2, t));
    }
}

fn sv_same(b: &Arena, t: &SV, ids: &Vec<usize>, a: &mut Arena, x: &SV) -> (r: bool)
    requires old(a).wf(), ids_in(old(a).ns@, ids@), sv_in(old(a).ns@, *x),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> sv_is(b.ns@, *t, ids@, old(a).ns@, *x),
    decreases t,
{
    let ghost a0 = *a;
    match (t, x) {
        (SV::Int(i), SV::Int(j)) => {
            let r = same(b, *i, ids, a, *j);
            proof {
                if r {
                    assert forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && q2.vars == next_vars(a0.ns@, q, ids@) && q2.mem == q.mem implies
                        #[trigger] sval(a0.ns@, q, *x) == #[trigger] sval(b.ns@, q2, *t) by { assert(val(a0.ns@, q, *j) == val(b.ns@, q2, *i)); }
                }
            }
            r
        },
        (SV::C(CVal::Unit), SV::C(CVal::Unit)) => true,
        (SV::Shr(u), SV::Shr(v)) => {
            let r = sv_same(b, u, ids, a, v);
            proof {
                if r {
                    assert forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && q2.vars == next_vars(a0.ns@, q, ids@) && q2.mem == q.mem implies
                        #[trigger] sval(a0.ns@, q, *x) == #[trigger] sval(b.ns@, q2, *t) by { assert(sval(a0.ns@, q, **v) == sval(b.ns@, q2, **u)); }
                }
            }
            r
        },
        (SV::Wide(p, n), SV::Wide(p1, n1)) => {
            if !same(b, *p, ids, a, *p1) { return false; }
            let ghost a1 = *a;
            proof { lemma_inst_ext(a0, a1, ids@); }
            let r = same(b, *n, ids, a, *n1);
            proof {
                lemma_ext_trans(a0, a1, *a);
                if r {
                    assert forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && q2.vars == next_vars(a0.ns@, q, ids@) && q2.mem == q.mem implies
                        #[trigger] sval(a0.ns@, q, *x) == #[trigger] sval(b.ns@, q2, *t) by {
                        lemma_ext_val(a0, a1, q, *n1);
                        assert(next_vars(a1.ns@, q, ids@) == next_vars(a0.ns@, q, ids@));
                        assert(val(a0.ns@, q, *p1) == val(b.ns@, q2, *p));
                        assert(val(a1.ns@, q, *n1) == val(b.ns@, q2, *n));
                    }
                }
            }
            r
        },
        (SV::Arr { p, n, w }, SV::Arr { p: p1, n: n1, w: w1 }) => {
            if *w != *w1 || !same(b, *p, ids, a, *p1) { return false; }
            let ghost a1 = *a;
            proof { lemma_inst_ext(a0, a1, ids@); }
            let r = same(b, *n, ids, a, *n1);
            proof {
                lemma_ext_trans(a0, a1, *a);
                if r {
                    assert forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && q2.vars == next_vars(a0.ns@, q, ids@) && q2.mem == q.mem implies
                        #[trigger] sval(a0.ns@, q, *x) == #[trigger] sval(b.ns@, q2, *t) by {
                        lemma_ext_val(a0, a1, q, *n1);
                        assert(next_vars(a1.ns@, q, ids@) == next_vars(a0.ns@, q, ids@));
                        assert(val(a0.ns@, q, *p1) == val(b.ns@, q2, *p));
                        assert(val(a1.ns@, q, *n1) == val(b.ns@, q2, *n));
                        assert(sval(a0.ns@, q, *x)->Arr_0 =~= sval(b.ns@, q2, *t)->Arr_0);
                    }
                }
            }
            r
        },
        (SV::Tup(us), SV::Tup(vs)) => {
            let r = svs_same(b, us, ids, a, vs);
            proof { if r { lemma_agg_is(b.ns@, *t, us@, ids@, a0.ns@, *x, vs@); } }
            r
        },
        (SV::Adt(j, us), SV::Adt(k, vs)) => {
            if *j != *k { return false; }
            let r = svs_same(b, us, ids, a, vs);
            proof { if r { lemma_agg_is(b.ns@, *t, us@, ids@, a0.ns@, *x, vs@); } }
            r
        },
        _ => false,
    }
}

proof fn lemma_agg_is(bs: Seq<Node>, t: SV, us: Seq<SV>, ids: Seq<usize>, ns: Seq<Node>, x: SV, vs: Seq<SV>)
    requires
        us.len() == vs.len(), forall|k: int| 0 <= k < us.len() ==> sv_is(bs, #[trigger] us[k], ids, ns, vs[k]),
        (t matches SV::Tup(u) && u@ == us && (x matches SV::Tup(v) && v@ == vs))
            || (t matches SV::Adt(i, u) && u@ == us && (x matches SV::Adt(j, v) && v@ == vs && i == j)),
    ensures sv_is(bs, t, ids, ns, x),
{
    assert forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && q2.vars == next_vars(ns, q, ids) && q2.mem == q.mem implies
        #[trigger] sval(ns, q, x) == #[trigger] sval(bs, q2, t) by {
        lemma_sval_agg(ns, q, x);
        lemma_sval_agg(bs, q2, t);
        assert forall|k: int| 0 <= k < us.len() implies sval(ns, q, vs[k]) == sval(bs, q2, #[trigger] us[k]) by { assert(sv_is(bs, us[k], ids, ns, vs[k])); }
        assert(svals(ns, q, vs) =~= svals(bs, q2, us));
    }
}

pub fn svs_same(b: &Arena, us: &Vec<SV>, ids: &Vec<usize>, a: &mut Arena, vs: &Vec<SV>) -> (r: bool)
    requires old(a).wf(), ids_in(old(a).ns@, ids@), svs_in(old(a).ns@, vs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> us@.len() == vs@.len() && forall|k: int| 0 <= k < us@.len() ==> sv_is(b.ns@, #[trigger] us@[k], ids@, old(a).ns@, vs@[k]),
    decreases us,
{
    let ghost a0 = *a;
    if us.len() != vs.len() { return false; }
    let mut k: usize = 0;
    while k < us.len()
        invariant
            k <= us@.len() == vs@.len(), a0 == *old(a), a.wf(), ext(a0, *a), ids_in(a0.ns@, ids@), svs_in(a0.ns@, vs@),
            forall|j: int| 0 <= j < k ==> sv_is(b.ns@, #[trigger] us@[j], ids@, a0.ns@, vs@[j]),
        decreases us@.len() - k,
    {
        let ghost a1 = *a;
        proof {
            assert(sv_in(a0.ns@, vs@[k as int]));
            lemma_inst_ext(a0, a1, ids@);
            lemma_sval_ext(a0, a1, rho0(), vs@[k as int]);
        }
        let ok = sv_same(b, &us[k], ids, a, &vs[k]);
        proof {
            lemma_ext_trans(a0, a1, *a);
        }
        if !ok { return false; }
        proof { lemma_sv_is_ext(b.ns@, us@[k as int], ids@, a0, a1, vs@[k as int]); }
        k += 1;
    }
    true
}

/// The ids the cut's variables get, from the arriving state.
fn read_src(c: &Cut, Ghost(ns): Ghost<Seq<Node>>, Ghost(stk): Ghost<u64>, m: &MS, g: &SF) -> (r: Option<Vec<usize>>)
    requires ms_in(ns, stk, *m), sf_in(ns, *g),
    ensures r matches Some(ids) ==> ids@.len() == c.src@.len() && ids_in(ns, ids@),
{
    let mut ids: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < c.src.len()
        invariant k <= c.src@.len(), ids@.len() == k, ids_in(ns, ids@), ms_in(ns, stk, *m), sf_in(ns, *g),
        decreases c.src@.len() - k,
    {
        let i = match c.src[k] {
            Src::Reg(j) => if j < 16 { m.g[j] } else { return None },
            Src::Stk(off, n) => match slot_at(m, off, n) {
                Some(j) => { proof { assert(slot_in(ns, stk, m.stk@[j as int])); } m.stk[j].t },
                None => return None,
            },
            Src::Loc(j) => if j < g.locals.len() {
                proof { assert(sv_in(ns, g.locals@[j as int])); }
                match &g.locals[j] { SV::Int(i) => *i, _ => return None }
            } else { return None },
        };
        ids.push(i);
        k += 1;
    }
    Some(ids)
}

pub fn slot_at(m: &MS, off: u64, n: u8) -> (r: Option<usize>)
    ensures r matches Some(j) ==> j < m.stk@.len() && m.stk@[j as int].off == off && m.stk@[j as int].n == n,
{
    let mut j: usize = 0;
    while j < m.stk.len()
        decreases m.stk@.len() - j,
    {
        if m.stk[j].off == off && m.stk[j].n == n { return Some(j); }
        j += 1;
    }
    None
}

fn regs_same(c: &Cut, ids: &Vec<usize>, a: &mut Arena, m: &MS) -> (r: bool)
    requires old(a).wf(), ids_in(old(a).ns@, ids@), c.m.g@.len() == 16, m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < old(a).ns@.len(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> forall|i: int| 0 <= i < 16 ==> inst_is(c.a.ns@, #[trigger] c.m.g@[i], ids@, old(a).ns@, old(a).ns@, m.g@[i]),
{
    let ghost a0 = *a;
    let mut k: usize = 0;
    while k < 16
        invariant
            k <= 16, a0 == *old(a), a.wf(), ext(a0, *a), ids_in(a0.ns@, ids@), c.m.g@.len() == 16, m.g@.len() == 16,
            forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a0.ns@.len(),
            forall|i: int| 0 <= i < k ==> inst_is(c.a.ns@, #[trigger] c.m.g@[i], ids@, a0.ns@, a0.ns@, m.g@[i]),
        decreases 16 - k,
    {
        let ghost a1 = *a;
        proof { lemma_inst_ext(a0, a1, ids@); }
        let ok = same(&c.a, c.m.g[k], ids, a, m.g[k]);
        proof { lemma_ext_trans(a0, a1, *a); }
        if !ok { return false; }
        proof { lemma_inst_back(c.a.ns@, c.m.g@[k as int], ids@, a0, a1, m.g@[k as int]); }
        k += 1;
    }
    true
}

proof fn lemma_inst_back(bs: Seq<Node>, i: usize, ids: Seq<usize>, a: Arena, b: Arena, x: usize)
    requires inst_is(bs, i, ids, b.ns@, b.ns@, x), ext(a, b), ids_in(a.ns@, ids), a.has(x),
    ensures inst_is(bs, i, ids, a.ns@, a.ns@, x),
{
    lemma_inst_ext(a, b, ids);
    assert forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && q2.vars == next_vars(a.ns@, q, ids) && q2.mem == q.mem implies
        #[trigger] val(a.ns@, q, x) == #[trigger] val(bs, q2, i) by {
        lemma_ext_val(a, b, q, x);
        assert(next_vars(b.ns@, q, ids) == next_vars(a.ns@, q, ids));
        assert(val(b.ns@, q, x) == val(bs, q2, i));
    }
}

/// Slot `k` of the cut is slot `j` of the arriving state.
pub open spec fn slot_is(c: Cut, ids: Seq<usize>, ns: Seq<Node>, m: MS, k: int, j: int) -> bool {
    0 <= j < m.stk@.len() && m.stk@[j].off == c.m.stk@[k].off && m.stk@[j].n == c.m.stk@[k].n && inst_is(c.a.ns@, c.m.stk@[k].t, ids, ns, ns, m.stk@[j].t)
}

pub open spec fn slot_found(c: Cut, ids: Seq<usize>, ns: Seq<Node>, m: MS, k: int) -> bool { exists|j: int| #[trigger] slot_is(c, ids, ns, m, k, j) }

fn slots_same(c: &Cut, ids: &Vec<usize>, a: &mut Arena, Ghost(stk): Ghost<u64>, m: &MS) -> (r: bool)
    requires old(a).wf(), ids_in(old(a).ns@, ids@), ms_in(old(a).ns@, stk, *m),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> forall|k: int| 0 <= k < c.m.stk@.len() ==> #[trigger] slot_found(*c, ids@, old(a).ns@, *m, k),
{
    let ghost a0 = *a;
    let mut k: usize = 0;
    while k < c.m.stk.len()
        invariant
            k <= c.m.stk@.len(), a0 == *old(a), a.wf(), ext(a0, *a), ids_in(a0.ns@, ids@), ms_in(a0.ns@, stk, *m),
            forall|i: int| 0 <= i < k ==> #[trigger] slot_found(*c, ids@, a0.ns@, *m, i),
        decreases c.m.stk@.len() - k,
    {
        let ghost a1 = *a;
        proof { lemma_inst_ext(a0, a1, ids@); }
        let t = c.m.stk[k];
        let j = match slot_at(m, t.off, t.n) { Some(j) => j, None => return false };
        proof { assert(slot_in(a0.ns@, stk, m.stk@[j as int])); }
        let ok = same(&c.a, t.t, ids, a, m.stk[j].t);
        proof { lemma_ext_trans(a0, a1, *a); }
        if !ok { return false; }
        proof {
            lemma_inst_back(c.a.ns@, t.t, ids@, a0, a1, m.stk@[j as int].t);
            assert(slot_is(*c, ids@, a0.ns@, *m, k as int, j as int));
            assert(slot_found(*c, ids@, a0.ns@, *m, k as int));
        }
        k += 1;
    }
    true
}

/// Local `j` of the cut's frame: whatever is found there, or the same value.
pub open spec fn loc_is(bs: Seq<Node>, t: SV, ids: Seq<usize>, ns: Seq<Node>, x: SV, j: int) -> bool { (t matches SV::Free(k) && k == j) || sv_is(bs, t, ids, ns, x) }

fn locals_same(c: &Cut, ids: &Vec<usize>, a: &mut Arena, g: &SF) -> (r: bool)
    requires old(a).wf(), ids_in(old(a).ns@, ids@), sf_in(old(a).ns@, *g),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> c.f.locals@.len() == g.locals@.len()
            && forall|j: int| 0 <= j < g.locals@.len() ==> loc_is(c.a.ns@, #[trigger] c.f.locals@[j], ids@, old(a).ns@, g.locals@[j], j),
{
    let ghost a0 = *a;
    if c.f.locals.len() != g.locals.len() { return false; }
    let mut k: usize = 0;
    while k < g.locals.len()
        invariant
            k <= g.locals@.len() == c.f.locals@.len(), a0 == *old(a), a.wf(), ext(a0, *a), ids_in(a0.ns@, ids@), sf_in(a0.ns@, *g),
            forall|j: int| 0 <= j < k ==> loc_is(c.a.ns@, #[trigger] c.f.locals@[j], ids@, a0.ns@, g.locals@[j], j),
        decreases g.locals@.len() - k,
    {
        let ghost a1 = *a;
        proof {
            assert(sv_in(a0.ns@, g.locals@[k as int]));
            lemma_inst_ext(a0, a1, ids@);
            lemma_sval_ext(a0, a1, rho0(), g.locals@[k as int]);
        }
        let free = match &c.f.locals[k] { SV::Free(j) => *j == k, _ => false };
        if !free {
            let ok = sv_same(&c.a, &c.f.locals[k], ids, a, &g.locals[k]);
            proof { lemma_ext_trans(a0, a1, *a); }
            if !ok { return false; }
            proof { lemma_sv_is_ext(c.a.ns@, c.f.locals@[k as int], ids@, a0, a1, g.locals@[k as int]); }
        }
        k += 1;
    }
    true
}

/// The cut's facts hold on arrival.
fn facts_same(c: &Cut, ids: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>) -> (r: bool)
    requires old(a).wf(), ids_in(old(a).ns@, ids@), facts_in(old(a).ns@, facts@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && #[trigger] facts_ok(old(a).ns@, q, facts@) && q2.vars == next_vars(old(a).ns@, q, ids@) && q2.mem == q.mem
            ==> #[trigger] facts_ok(c.a.ns@, q2, c.facts@),
{
    let ghost a0 = *a;
    let mut k: usize = 0;
    while k < c.facts.len()
        invariant
            k <= c.facts@.len(), a0 == *old(a), a.wf(), ext(a0, *a), ids_in(a0.ns@, ids@), facts_in(a0.ns@, facts@),
            forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && #[trigger] facts_ok(a0.ns@, q, facts@) && q2.vars == next_vars(a0.ns@, q, ids@) && q2.mem == q.mem
                ==> #[trigger] facts_ok(c.a.ns@, q2, c.facts@.take(k as int)),
        decreases c.facts@.len() - k,
    {
        let ghost a1 = *a;
        proof { lemma_inst_ext(a0, a1, ids@); }
        let t = c.facts[k];
        let r = inst(&c.a, t.t, ids, a, IDEPTH);
        proof { lemma_ext_trans(a0, a1, *a); lemma_facts_ext(a0, *a, facts@); }
        let x = match r { Some(x) => x, None => return false };
        let v = match known(a, facts, x) { Some(v) => v, None => match crate::tv_ord::ord(a, facts, x) { Some(v) => v, None => return false } };
        if v != t.v { return false; }
        proof {
            assert forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && #[trigger] facts_ok(a0.ns@, q, facts@) && q2.vars == next_vars(a0.ns@, q, ids@) && q2.mem == q.mem
                implies #[trigger] facts_ok(c.a.ns@, q2, c.facts@.take(k + 1)) by {
                assert(facts_ok(c.a.ns@, q2, c.facts@.take(k as int)));
                assert(next_vars(a1.ns@, q, ids@) == next_vars(a0.ns@, q, ids@));
                assert(val(a.ns@, q, x) == val(c.a.ns@, q2, t.t));
                assert(val(a.ns@, q, x) == v);
                assert forall|j: int| 0 <= j < k + 1 implies val(c.a.ns@, q2, (#[trigger] c.facts@.take(k + 1)[j]).t) == c.facts@.take(k + 1)[j].v by {
                    if j < k { assert(c.facts@.take(k + 1)[j] == c.facts@.take(k as int)[j]); }
                }
            }
        }
        k += 1;
    }
    proof { assert(c.facts@.take(k as int) =~= c.facts@); }
    true
}

fn no_flags(f: &SFl) -> (r: bool)
    ensures r ==> f.cf is None && f.zf is None && f.sf is None && f.of is None && f.lt is None,
{
    f.cf.is_none() && f.zf.is_none() && f.sf.is_none() && f.of.is_none() && f.lt.is_none()
}

pub fn all_unit(v: &Vec<SV>) -> (r: bool)
    ensures r ==> forall|ns: Seq<Node>, q: Rho| #[trigger] svals(ns, q, v@) == Seq::new(v@.len(), |i: int| ctcore::sem::Val::Unit),
{
    let mut k: usize = 0;
    while k < v.len()
        invariant k <= v@.len(), forall|j: int| 0 <= j < k ==> #[trigger] v@[j] == SV::C(CVal::Unit),
        decreases v@.len() - k,
    {
        match &v[k] { SV::C(CVal::Unit) => {}, _ => return false }
        k += 1;
    }
    proof {
        assert forall|ns: Seq<Node>, q: Rho| #[trigger] svals(ns, q, v@) == Seq::new(v@.len(), |i: int| ctcore::sem::Val::Unit) by {
            assert forall|j: int| 0 <= j < v@.len() implies sval(ns, q, #[trigger] v@[j]) == ctcore::sem::Val::Unit by { assert(v@[j] == SV::C(CVal::Unit)); }
            assert(svals(ns, q, v@) =~= Seq::new(v@.len(), |i: int| ctcore::sem::Val::Unit));
        }
    }
    true
}

/// What `enter` promises of the variables' terms `ids`.
pub open spec fn enters(c: Cut, n0: Seq<Node>, facts: Seq<Fact>, m: MS, g: SF, n1: Seq<Node>, ids: Seq<usize>) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| facts_ok(n0, q, facts) && #[trigger] msim(n0, q, lay, s0, m, s)
        ==> at_cut(c, enter_q(n1, q, ids, g), lay, s0, sframe(n0, q, g), s)
}

fn holes_same(a: &Vec<Hole>, b: &Vec<Hole>) -> (r: bool)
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

/// The state `m`, `g` under `facts` is an instance of the cut `c`: gives its variables.
pub fn enter(c: &Cut, stk: u64, a: &mut Arena, facts: &Vec<Fact>, m: &MS, g: &SF) -> (r: Option<Vec<usize>>)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), ms_in(old(a).ns@, stk, *m), sf_in(old(a).ns@, *g), cut_in(*c, stk),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(ids) ==> ids@.len() == c.src@.len() && ids_in(final(a).ns@, ids@)
            && enters(*c, old(a).ns@, facts@, *m, *g, final(a).ns@, ids@),
{
    let ghost a0 = *a;
    if m.log.len() > 0 || c.m.log.len() > 0 || c.m.x.len() > 0 { return None; }
    if !holes_same(&c.m.hs, &m.hs) { return None; }
    if c.m.pc != m.pc || !no_flags(&c.m.fl) || g.slots.len() != c.f.slots.len() || !all_unit(&g.slots) || !all_unit(&c.f.slots) { return None; }
    let ids = match read_src(c, Ghost(a0.ns@), Ghost(stk), m, g) { Some(ids) => ids, None => return None };
    if !regs_same(c, &ids, a, m) { return None; }
    let ghost a1 = *a;
    proof { lemma_inst_ext(a0, a1, ids@); lemma_ms_ext(a0, a1, stk, *m); }
    let ok = slots_same(c, &ids, a, Ghost(stk), m);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_inst_ext(a0, a2, ids@); lemma_sframe_ext(a0, a2, *g); }
    if !ok { return None; }
    let ok = locals_same(c, &ids, a, g);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); lemma_inst_ext(a0, a3, ids@); lemma_facts_ext(a0, a3, facts@); }
    if !ok { return None; }
    let ok = facts_same(c, &ids, a, facts);
    proof { lemma_ext_trans(a0, a3, *a); lemma_inst_ext(a0, *a, ids@); lemma_sframe_ext(a0, *a, *g); }
    if !ok { return None; }
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| facts_ok(a0.ns@, q, facts@) && #[trigger] msim(a0.ns@, q, lay, s0, *m, s)
            implies at_cut(*c, enter_q(a.ns@, q, ids@, *g), lay, s0, sframe(a0.ns@, q, *g), s) by {
            let q2 = enter_q(a.ns@, q, ids@, *g);
            assert(q2.vars == next_vars(a0.ns@, q, ids@) && next_vars(a1.ns@, q, ids@) == q2.vars && next_vars(a2.ns@, q, ids@) == q2.vars && next_vars(a3.ns@, q, ids@) == q2.vars);
            assert(facts_ok(a3.ns@, q, facts@));
            assert(facts_ok(c.a.ns@, q2, c.facts@));
            assert forall|i: int| 0 <= i < 16 implies s.gpr[i] == val(c.a.ns@, q2, #[trigger] c.m.g@[i]) by {
                assert(inst_is(c.a.ns@, c.m.g@[i], ids@, a0.ns@, a0.ns@, m.g@[i]));
                assert(val(a0.ns@, q, m.g@[i]) == val(c.a.ns@, q2, c.m.g@[i]));
            }
            assert forall|k: int| 0 <= k < c.m.stk@.len() implies crate::state::le_bytes(s.mem, (lay.rsp - (#[trigger] c.m.stk@[k]).off) as u64, c.m.stk@[k].n as nat)
                == val(c.a.ns@, q2, c.m.stk@[k].t) by {
                assert(slot_found(*c, ids@, a1.ns@, *m, k));
                let j = choose|j: int| #[trigger] slot_is(*c, ids@, a1.ns@, *m, k, j);
                assert(val(a1.ns@, q, m.stk@[j].t) == val(c.a.ns@, q2, c.m.stk@[k].t));
                assert(slot_in(a0.ns@, stk, m.stk@[j]));
                lemma_ext_val(a0, a1, q, m.stk@[j].t);
            }
            assert(sframe(a0.ns@, q, *g) == sframe(c.a.ns@, q2, c.f)) by {
                assert forall|j: int| 0 <= j < g.locals@.len() implies sval(a2.ns@, q, #[trigger] g.locals@[j]) == sval(c.a.ns@, q2, c.f.locals@[j]) by {
                    assert(loc_is(c.a.ns@, c.f.locals@[j], ids@, a2.ns@, g.locals@[j], j));
                    assert(sv_in(a0.ns@, g.locals@[j]));
                    lemma_sval_ext(a0, *a, q, g.locals@[j]);
                    lemma_sval_ext(a0, a2, q, g.locals@[j]);
                }
                assert(svals(a2.ns@, q, g.locals@) =~= svals(c.a.ns@, q2, c.f.locals@));
                assert(sframe(a0.ns@, q, *g) == sframe(a2.ns@, q, *g));
            }
            assert(pin(q2, lay, s0)) by {
                assert forall|i: int| 0 <= i < V_CUT implies q2.vars[i] == q.vars[i] by {}
                assert forall|i: int| 0 <= i < 16 implies #[trigger] q2.vars[V_GPR + i] == s0.gpr[i] by { assert(q.vars[V_GPR + i] == s0.gpr[i]); }
            }
        }
        assert(ids_in(a.ns@, ids@));
    }
    Some(ids)
}

pub proof fn lemma_facts_ext(a: Arena, b: Arena, fs: Seq<Fact>)
    requires ext(a, b), facts_in(a.ns@, fs),
    ensures facts_in(b.ns@, fs), forall|q: Rho| #[trigger] facts_ok(b.ns@, q, fs) == facts_ok(a.ns@, q, fs),
{
    assert forall|k: int| 0 <= k < fs.len() implies (#[trigger] fs[k]).t < b.ns@.len() by {}
    assert forall|q: Rho| #[trigger] facts_ok(b.ns@, q, fs) == facts_ok(a.ns@, q, fs) by {
        assert forall|k: int| 0 <= k < fs.len() implies val(b.ns@, q, (#[trigger] fs[k]).t) == val(a.ns@, q, fs[k].t) by { lemma_ext_val(a, b, q, fs[k].t); }
    }
}

pub proof fn lemma_ms_ext(a: Arena, b: Arena, stk: u64, m: MS)
    requires ext(a, b), ms_in(a.ns@, stk, m),
    ensures ms_in(b.ns@, stk, m),
{
    assert forall|i: int| 0 <= i < 16 implies #[trigger] m.g@[i] < b.ns@.len() by { assert(m.g@[i] < a.ns@.len()); }
    assert forall|i: int| 0 <= i < m.stk@.len() implies slot_in(b.ns@, stk, #[trigger] m.stk@[i]) by { assert(slot_in(a.ns@, stk, m.stk@[i])); }
    lemma_lmem_ext(a, b, rho0(), m.log@);
    assert forall|i: int| 0 <= i < m.x@.len() implies xm_in(b.ns@, #[trigger] m.x@[i]) by { assert(xm_in(a.ns@, m.x@[i])); }
}

/// The machine relation in a grown arena; the flags' terms must have been in the old one.
pub proof fn lemma_mrel_ext(a: Arena, b: Arena, stk: u64, m: MS, q: Rho, lay: Layout, s0: MState, s: MState)
    requires ext(a, b), ms_in(a.ns@, stk, m), mrel(a.ns@, q, lay, s0, m, s),
    ensures mrel(b.ns@, q, lay, s0, m, s),
{
    lemma_ext(a, b);
    assert forall|i: int| 0 <= i < 16 implies s.gpr[i] == val(b.ns@, q, #[trigger] m.g@[i]) by { assert(m.g@[i] < a.ns@.len()); }
    assert forall|i: int| 0 <= i < m.stk@.len() implies crate::state::le_bytes(s.mem, (lay.rsp - (#[trigger] m.stk@[i]).off) as u64, m.stk@[i].n as nat)
        == val(b.ns@, q, m.stk@[i].t) by { assert(slot_in(a.ns@, stk, m.stk@[i])); }
    lemma_lmem_ext(a, b, q, m.log@);
    assert forall|i: int| 0 <= i < m.x@.len() implies xm_ok(b.ns@, q, #[trigger] m.x@[i], s.xmm[i]) by {
        assert(xm_ok(a.ns@, q, m.x@[i], s.xmm[i]) && xm_in(a.ns@, m.x@[i]));
    }
}

} // verus!
