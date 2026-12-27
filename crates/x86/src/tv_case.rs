//! Case splits of the machine explorer (docs/x86/design.md §8): before a load through a table of the image whose index the facts do not fix,
//! the path is split over the values they leave to the term the index is made of, and each is explored on its own.
use crate::abi::Layout;
use crate::decode::decode;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::mem_run::Fix;
use crate::state::MState;
use crate::tv_cut::*;
use crate::tv_leak::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::{ml_in, todo};
use crate::tv_mt::{ML, MT};
use crate::tv_mx::*;
use crate::tv_run::*;
use crate::tv_rom::mem_of;
use crate::tv_step_opnd::{gix, FUEL};
use crate::tv_step_ro::off_base;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// At most this many values are tried.
pub const CASES: u64 = 1024;

/// The facts leave `t` only values of `ks` from the `j`th on.
pub open spec fn left(ns: Seq<Node>, fs: Seq<Fact>, t: usize, ks: Seq<u64>, j: int) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> among(ks, j, val(ns, q, t))
}

pub open spec fn among(ks: Seq<u64>, j: int, v: u64) -> bool { exists|i: int| j <= i < ks.len() && #[trigger] ks[i] == v }

/// The term an index is made of: under constants and truncations. A shifted word is taken as it is, for it has fewer values than the word.
fn atom(a: &Arena, t: usize, fuel: u8) -> (r: usize)
    requires a.wf(), a.has(t),
    ensures a.has(r),
    decreases fuel,
{
    if fuel == 0 { return t; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(Op::Shr, _, _) => t,
        Node::Bin(_, x, y) => if as_const(a, y).is_some() { atom(a, x, fuel - 1) } else { t },
        Node::Low(_, x) => match a.ns[x] { Node::Bin(..) => atom(a, x, fuel - 1), _ => t },
        _ => t,
    }
}

/// A condition that the term selects on (`tv_step_cc::sym_select`: `0 - c` as a mask), which the facts leave open.
fn chosen(a: &Arena, fs: &Vec<Fact>, t: usize, fuel: u8) -> (r: Option<usize>)
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@),
    ensures r matches Some(c) ==> a.has(c) && forall|q: Rho| #[trigger] val(a.ns@, q, c) <= 1,
    decreases fuel,
{
    if fuel == 0 { return None; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(op, x, y) => {
            if op_eq(op, Op::Sub) && matches!(as_const(a, x), Some(0)) && cmp_node(a, y) && known(a, fs, y).is_none() { return Some(y); }
            match chosen(a, fs, x, fuel - 1) { Some(c) => Some(c), None => chosen(a, fs, y, fuel - 1) }
        },
        Node::Low(_, x) => chosen(a, fs, x, fuel - 1),
        _ => None,
    }
}

/// What it says that `t` is `k`: of a comparison that was asked for as `(x == 0) = k`, what `x` is itself too.
fn alone(a: &Arena, t: usize, k: u64) -> (one: Vec<Fact>)
    requires a.wf(), a.has(t),
    ensures facts_in(a.ns@, one@), forall|q: Rho| val(a.ns@, q, t) == k ==> #[trigger] facts_ok(a.ns@, q, one@),
{
    let mut one: Vec<Fact> = Vec::new();
    one.push(Fact { t, v: k });
    if let Node::Bin(Op::Eq, x, y) = a.ns[t] {
        if let (Node::Const(0), Node::Bin(Op::Lt | Op::Slt | Op::Eq, ..)) = (a.ns[y], a.ns[x]) {
            if k <= 1 { one.push(Fact { t: x, v: 1 - k }); }
        }
    }
    proof {
        assert forall|q: Rho| val(a.ns@, q, t) == k implies #[trigger] facts_ok(a.ns@, q, one@) by {
            assert forall|i: int| 0 <= i < one@.len() implies val(a.ns@, q, (#[trigger] one@[i]).t) == one@[i].v by {
                assert(one@[0].t == t);
                if i == 1 {
                    let (n, x) = (a.ns@, one@[1].t);
                    assert(n[t as int] matches Node::Bin(Op::Eq, u, y) && u == x && n[y as int] == Node::Const(0) && x < t && y < t);
                    let y = n[t as int]->Bin_2 as int;
                    assert(val(n, q, y as usize) == 0);
                    assert(val(n, q, t) == op_val(Op::Eq, val(n, q, x), 0));
                    assert(n[x as int] matches Node::Bin(o, l, r) && val(n, q, x) == op_val(o, val(n, q, l), val(n, q, r)) && op_val(o, val(n, q, l), val(n, q, r)) <= 1);
                }
            }
        }
    }
    one
}

/// The facts rule out that `t` is `k`.
fn ruled_out(a: &mut Arena, fs: &Vec<Fact>, t: usize, k: u64) -> (r: bool)
    requires old(a).wf(), old(a).has(t), facts_in(old(a).ns@, fs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, t) != k,
{
    let ghost a0 = *a;
    let one = alone(a, t, k);
    let mut j: usize = 0;
    proof { lemma_ext(a0, *a); }
    while j < fs.len()
        invariant a0 == *old(a), a.wf(), ext(a0, *a), a0.wf(), a0.has(t), facts_in(a0.ns@, fs@), facts_in(a0.ns@, one@), forall|q: Rho| val(a0.ns@, q, t) == k ==> #[trigger] facts_ok(a0.ns@, q, one@),
        decreases fs@.len() - j,
    {
        let f = fs[j];
        let ghost a1 = *a;
        proof { assert(a0.has(fs@[j as int].t)); lemma_ext(a0, a1); lemma_facts_ext(a0, a1, one@); }
        let u = settle(a, &one, f.t);
        proof { lemma_ext_trans(a0, a1, *a); }
        if let Some(c) = as_const(a, u) {
            if c != f.v {
                proof {
                    lemma_node_const(*a, u, c);
                    assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, t) != k by {
                        assert(val(a0.ns@, q, fs@[j as int].t) == f.v);
                        lemma_ext_val(a0, a1, q, f.t);
                        lemma_ext_val(a0, a1, q, t);
                        if val(a0.ns@, q, t) == k {
                            assert(facts_ok(a0.ns@, q, one@));
                            assert(facts_ok(a1.ns@, q, one@));
                            assert(val(a.ns@, q, u) == val(a1.ns@, q, f.t));
                        }
                    }
                }
                return true;
            }
        }
        j += 1;
    }
    false
}

/// `ruled_out`, with the arena as it was.
pub fn never(a: &mut Arena, fs: &Vec<Fact>, t: usize, k: u64) -> (r: bool)
    requires old(a).wf(), old(a).has(t), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, t) != k,
{
    let ghost a0 = *a;
    let n = a.ns.len();
    let r = ruled_out(a, fs, t, k);
    back_to(a, n, Ghost(a0));
    r
}

/// The values the facts leave `t`; `None` if there may be too many.
fn values(a: &mut Arena, fs: &Vec<Fact>, t: usize) -> (r: Option<Vec<u64>>)
    requires old(a).wf(), old(a).has(t), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(ks) ==> left(old(a).ns@, fs@, t, ks@, 0),
{
    let ghost a0 = *a;
    let (lo, hi) = crate::tv_lows::range_le(a, fs, t);
    let mut ks: Vec<u64> = Vec::new();
    proof { lemma_ext(a0, *a); }
    if lo > hi {
        proof { assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies among(ks@, 0, val(a0.ns@, q, t)) by { assert(lo <= val(a0.ns@, q, t) <= hi); } }
        return Some(ks);
    }
    if hi - lo >= CASES { return None; }
    let n = hi - lo + 1;
    let mut i: u64 = 0;
    while i < n
        invariant
            a0 == *old(a), a.wf(), ext(a0, *a), a0.wf(), a0.has(t), facts_in(a0.ns@, fs@), i <= n, n == hi - lo + 1, n <= CASES,
            forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) ==> lo <= val(a0.ns@, q, t) <= hi && (val(a0.ns@, q, t) < lo + i ==> among(ks@, 0, val(a0.ns@, q, t))),
        decreases n - i,
    {
        let k = lo + i;
        let ghost (a1, k0) = (*a, ks@);
        proof { lemma_facts_ext(a0, a1, fs@); lemma_ext(a0, a1); }
        let no = ruled_out(a, fs, t, k);
        proof { lemma_ext_trans(a0, a1, *a); }
        if !no { ks.push(k); }
        i += 1;
        proof {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies lo <= val(a0.ns@, q, t) <= hi && (val(a0.ns@, q, t) < lo + i ==> among(ks@, 0, val(a0.ns@, q, t))) by {
                let v = val(a0.ns@, q, t);
                lemma_ext_val(a0, a1, q, t);
                assert(facts_ok(a1.ns@, q, fs@));
                if v < lo + i - 1 {
                    let j = choose|j: int| 0 <= j < k0.len() && #[trigger] k0[j] == v;
                    assert(ks@[j] == v);
                } else if v == k { assert(!no); assert(ks@[ks@.len() - 1] == v); }
            }
        }
    }
    proof { assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies among(ks@, 0, val(a0.ns@, q, t)) by { assert(val(a0.ns@, q, t) < lo + i); } }
    Some(ks)
}

/// If the instruction at `m` reads through a table of the image at an index the facts do not fix: what to split on, and its values. The arena
/// is as it was if not.
pub fn cases_of(code: &Vec<u8>, sym: u64, Ghost(stk): Ghost<u64>, a: &mut Arena, fs: &Vec<Fact>, m: &MS) -> (r: Option<(usize, Vec<u64>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), facts_in(old(a).ns@, fs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((t, ks)) ==> final(a).has(t) && left(final(a).ns@, fs@, t, ks@, 0),
        r is None ==> final(a).ns@ == old(a).ns@,
{
    let ghost a0 = *a;
    let n = a.ns.len();
    let r = cases0(code, sym, Ghost(stk), a, fs, m);
    if r.is_none() { back_to(a, n, Ghost(a0)); }
    r
}

pub fn cases(cx: &Cx, a: &mut Arena, fs: &Vec<Fact>, m: &MS) -> (r: Option<(usize, Vec<u64>)>)
    requires old(a).wf(), ms_in(old(a).ns@, cx.stk, *m), facts_in(old(a).ns@, fs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((t, ks)) ==> final(a).has(t) && left(final(a).ns@, fs@, t, ks@, 0),
        r is None ==> final(a).ns@ == old(a).ns@,
{
    cases_of(&cx.code, cx.sym, Ghost(cx.stk), a, fs, m)
}

/// The arena as it was when it had `n` nodes.
pub fn back_to(a: &mut Arena, n: usize, Ghost(a0): Ghost<Arena>)
    requires ext(a0, *old(a)), a0.wf(), n == a0.ns@.len(),
    ensures final(a).ns@ == a0.ns@, final(a).wf(),
{
    let ghost a1 = *a;
    a.ns.truncate(n);
    proof {
        assert(a.ns@ =~= a0.ns@) by { assert forall|i: int| 0 <= i < n implies #[trigger] a.ns@[i] == a0.ns@[i] by { assert(a1.ns@[i] == a0.ns@[i]); } }
        assert forall|i: int| 0 <= i < a.ns@.len() implies node_ok(#[trigger] a.ns@[i], i) by { assert(node_ok(a0.ns@[i], i)); }
    }
}

/// The facts put into `x`, and into what comes of it: a selection that they decide leaves comparisons of what was selected.
pub fn settle(a: &mut Arena, fs: &Vec<Fact>, x: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).has(r), ext(*old(a), *final(a)), forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(final(a).ns@, q, r) == val(old(a).ns@, q, x),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let mut u = x;
    let mut k: u8 = 0;
    while k < 6
        invariant a0 == *old(a), k <= 6, a.wf(), a.has(u), ext(a0, *a), facts_in(a0.ns@, fs@), forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) ==> val(a.ns@, q, u) == val(a0.ns@, q, x),
        decreases 6 - k,
    {
        let ghost (a1, u1) = (*a, u);
        proof { lemma_facts_ext(a0, a1, fs@); }
        let w = simp(a, fs, u, 32);
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a.ns@, q, w) == val(a0.ns@, q, x) by { assert(facts_ok(a1.ns@, q, fs@)); assert(val(a1.ns@, q, u1) == val(a0.ns@, q, x)); }
        }
        if w == u { return u; }
        u = w;
        k += 1;
    }
    u
}

/// The value the facts give `c`, once they are put into it.
pub fn decide(a: &mut Arena, fs: &Vec<Fact>, c: usize) -> (r: Option<u64>)
    requires old(a).wf(), old(a).has(c), facts_in(old(a).ns@, fs@),
    ensures
        final(a).wf(), final(a).ns@ == old(a).ns@,
        r matches Some(v) ==> forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(old(a).ns@, q, c) == v,
{
    if let Some(v) = known(a, fs, c) { return Some(v); }
    if let Some(v) = crate::tv_eqc::cond(a, fs, c) { return Some(v); }
    if let Some(v) = crate::tv_ord::ord(a, fs, c) { return Some(v); }
    let ghost a0 = *a;
    let n = a.ns.len();
    let u = simp(a, fs, c, 32);
    proof { lemma_facts_ext(a0, *a, fs@); }
    let r = match known(a, fs, u) { Some(v) => Some(v), None => crate::tv_ord::ord(a, fs, u) };
    proof {
        assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) && r is Some implies #[trigger] val(a0.ns@, q, c) == r->Some_0 by { assert(val(a.ns@, q, u) == val(a0.ns@, q, c)); }
    }
    let ghost a1 = *a;
    let mut r = r;
    if r.is_none() && u != c {
        // once more, and what was selected is compared as it stands
        let w = settle(a, fs, u);
        proof { lemma_facts_ext(a1, *a, fs@); lemma_ext_trans(a0, a1, *a); }
        if w != u { r = match known(a, fs, w) { Some(v) => Some(v), None => crate::tv_ord::ord(a, fs, w) }; }
        proof {
            assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) && r is Some implies #[trigger] val(a0.ns@, q, c) == r->Some_0 by {
                assert(facts_ok(a1.ns@, q, fs@));
                assert(val(a1.ns@, q, u) == val(a0.ns@, q, c));
                assert(val(a.ns@, q, w) == val(a1.ns@, q, u));
            }
        }
    }
    back_to(a, n, Ghost(a0));
    if r.is_none() {
        if let Node::Bin(Op::Eq, x, y) = a.ns[c] {
            proof { lemma_node_bin(a0, c, Op::Eq, x, y); }
            if matches!(a.ns[x], Node::Bin(Op::Or, _, _)) && matches!(as_const(a, y), Some(0)) && crate::tv_naught::naught(a, fs, x, 4) {
                proof { lemma_node_const(a0, y, 0); }
                return Some(1);
            }
        }
        if let Node::Bin(Op::Lt, x, y) = a.ns[c] {
            proof { lemma_node_bin(a0, c, Op::Lt, x, y); }
            if let Some(k) = as_const(a, y) {
                if crate::tv_few::no_less(a, fs, x, k) {
                    proof { lemma_node_const(a0, y, k); assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a0.ns@, q, c) == 0 by { assert(val(a0.ns@, q, x) >= k); } }
                    return Some(0);
                }
            } else if matches!(a.ns[x], Node::Bin(Op::Add, _, _)) {
                let r = crate::tv_over::over(a, fs, x, y);
                proof { assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) && r is Some implies #[trigger] val(a0.ns@, q, c) == r->Some_0 by { assert(op_val(Op::Lt, val(a0.ns@, q, x), val(a0.ns@, q, y)) == r->Some_0); } }
                return r;
            }
        }
    }
    r
}

/// If the instruction at `m` reads through a table of the image at an index the facts do not fix: what to split on, and its values.
fn cases0(code: &Vec<u8>, sym: u64, Ghost(stk): Ghost<u64>, a: &mut Arena, fs: &Vec<Fact>, m: &MS) -> (r: Option<(usize, Vec<u64>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), facts_in(old(a).ns@, fs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((t, ks)) ==> final(a).has(t) && left(final(a).ns@, fs@, t, ks@, 0),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, *a); }
    let p = m.pc;
    if p < sym || code.len() < 15 || p - sym > (code.len() - 15) as u64 { return None; }
    let o = (p - sym) as usize;
    let (i, _) = match decode(vstd::slice::slice_subrange(code.as_slice(), o, o + 15), p) { Some(x) => x, None => return None };
    let (mm, w) = match mem_of(&i) { Some(x) => x, None => return None };
    if w == 0 { return None; }
    let (b, x) = match (mm.base, mm.index) { (Some(b), Some(x)) => (b, x), _ => return None };
    let (gb, gx) = (gix(b), gix(x));
    // with scale 1 either register may hold the table's address
    let mut k: u8 = 0;
    while k < 2
        invariant a.ns@ == a0.ns@, a.wf(), facts_in(a.ns@, fs@), ms_in(a.ns@, stk, *m), a0 == *old(a), a0.wf(), gb < 16, gx < 16,
        decreases 2 - k,
    {
        let n = a.ns.len();
        let ghost ab = *a;
        proof { assert(m.g@[gb as int] < a.ns@.len() && m.g@[gx as int] < a.ns@.len()); lemma_ext(a0, *a); }
        let (b, x) = if k == 0 { (m.g[gb], m.g[gx]) } else { (m.g[gx], m.g[gb]) };
        let r = through(a, fs, b, x);
        proof { lemma_ext_trans(a0, ab, *a); }
        if r.is_some() { return r; }
        back_to(a, n, Ghost(ab));
        k += 1;
        if mm.scale != 1 { return None; }
    }
    None
}

/// `cases` for the register terms `b`, the table's address, and `x`, the index.
fn through(a: &mut Arena, fs: &Vec<Fact>, b: usize, x: usize) -> (r: Option<(usize, Vec<u64>)>)
    requires old(a).wf(), old(a).has(b), old(a).has(x), facts_in(old(a).ns@, fs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((t, ks)) ==> final(a).has(t) && left(final(a).ns@, fs@, t, ks@, 0),
{
    let ghost a0 = *a;
    let u = simp(a, fs, b, 32);
    let ghost a1 = *a;
    if off_base(a, u).is_none() { return None; }
    proof { lemma_facts_ext(a0, a1, fs@); lemma_ext(a0, a1); }
    let y = simp(a, fs, x, 32);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_facts_ext(a0, a2, fs@); }
    if as_const(a, y).is_some() { return None; }
    // a condition first: that it holds says more than what the index is
    if let Some(c) = chosen(a, fs, y, 8) {
        let (no1, no0) = (never(a, fs, c, 1), never(a, fs, c, 0));
        let mut ks: Vec<u64> = Vec::new();
        if !no1 { ks.push(1); }
        if !no0 { ks.push(0); }
        proof {
            lemma_ext_trans(a0, a2, *a);
            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies among(ks@, 0, val(a.ns@, q, c)) by {
                assert(val(a.ns@, q, c) <= 1);
                if !no1 { assert(ks@[0] == 1); if !no0 { assert(ks@[1] == 0); } } else if !no0 { assert(ks@[0] == 0); }
            }
        }
        return Some((c, ks));
    }
    let t = atom(a, y, 32);
    let ks = match values(a, fs, t) { Some(ks) => ks, None => return None };
    proof {
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies among(ks@, 0, val(a.ns@, q, t)) by {
            lemma_ext_val(a2, *a, q, t);
            assert(facts_ok(a2.ns@, q, fs@)) by {
                assert forall|k: int| 0 <= k < fs@.len() implies val(a2.ns@, q, (#[trigger] fs@[k]).t) == fs@[k].v by { lemma_ext_val(a2, *a, q, fs@[k].t); }
            }
        }
    }
    Some((t, ks))
}

/// `t`, or for what is told of a load the same with the load first, as `ef_cans` writes it: `tv_was::told` puts the second for the first, and must not find a fact each way.
fn load_first(a: &mut Arena, t: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(t),
    ensures final(a).wf(), ext(*old(a), *final(a)), final(a).has(r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, t),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[t as int], t as int)); }
    let (x, y) = match a.ns[t] { Node::Bin(Op::Xor, x, y) => (x, y), _ => return t };
    if !matches!(a.ns[y], Node::Load(..)) || matches!(a.ns[x], Node::Load(..)) { return t; }
    let r = intern(a, Node::Bin(Op::Xor, y, x));
    proof {
        lemma_node_bin(a0, t, Op::Xor, x, y);
        lemma_node_bin(*a, r, Op::Xor, y, x);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, t) by {
            lemma_ext_val(a0, *a, q, x);
            lemma_ext_val(a0, *a, q, y);
            let (u, v) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
            assert(u ^ v == v ^ u) by (bit_vector);
        }
    }
    r
}

/// Adds what the facts say once `t` is `k`.
pub fn retold(a: &mut Arena, fs: &mut Vec<Fact>, t: usize, k: u64)
    requires old(a).wf(), old(a).has(t), facts_in(old(a).ns@, old(fs)@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, final(fs)@),
        forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, final(fs)@) <== facts_ok(final(a).ns@, q, old(fs)@) && val(final(a).ns@, q, t) == k,
{
    let ghost (a0, f0) = (*a, fs@);
    let one = alone(a, t, k);
    let ghost g1 = one@;
    let (mut j, n): (usize, usize) = (0, fs.len());
    proof { lemma_ext(a0, *a); }
    while j < n
        invariant
            a.wf(), ext(a0, *a), a0.wf(), a0.has(t), facts_in(a0.ns@, f0), facts_in(a.ns@, fs@), one@ == g1, facts_in(a0.ns@, g1), forall|q: Rho| val(a0.ns@, q, t) == k ==> #[trigger] facts_ok(a0.ns@, q, g1), n == f0.len(), n <= fs@.len(), fs@.take(n as int) == f0,
            forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) <== facts_ok(a.ns@, q, f0) && val(a.ns@, q, t) == k,
        decreases n - j,
    {
        let f = fs[j];
        let ghost (a1, f1) = (*a, fs@);
        proof { assert(f0[j as int] == fs@.take(n as int)[j as int]); assert(a0.has(f0[j as int].t)); lemma_ext(a0, a1); }
        let u = settle(a, &one, f.t);
        let ghost am = *a;
        let u = load_first(a, u);
        proof { lemma_ext_trans(a1, am, *a); lemma_ext_trans(a0, a1, *a); lemma_facts_ext(a1, *a, f1); }
        // a number says nothing new, unless it is another one: then this case is none
        let new = match as_const(a, u) { Some(c) => c != f.v, None => u != f.t };
        if new { fs.push(Fact { t: u, v: f.v }); }
        proof {
            assert(fs@.take(n as int) =~= f0);
            assert forall|q: Rho| facts_ok(a.ns@, q, f0) && val(a.ns@, q, t) == k implies #[trigger] facts_ok(a.ns@, q, fs@) by {
                lemma_ext_val(a1, *a, q, t);
                assert(facts_ok(a1.ns@, q, f0)) by { assert forall|i: int| 0 <= i < f0.len() implies val(a1.ns@, q, (#[trigger] f0[i]).t) == f0[i].v by { assert(a0.has(f0[i].t)); lemma_ext_val(a1, *a, q, f0[i].t); } }
                lemma_ext_val(a0, a1, q, t);
                assert(facts_ok(a0.ns@, q, g1));
                assert(facts_ok(a1.ns@, q, one@)) by { lemma_facts_ext(a0, a1, g1); assert forall|i: int| 0 <= i < g1.len() implies val(a1.ns@, q, (#[trigger] g1[i]).t) == g1[i].v by { lemma_ext_val(a0, a1, q, g1[i].t); } }
                assert(facts_ok(a1.ns@, q, f1));
                assert(val(a.ns@, q, u) == val(a1.ns@, q, f.t));
                assert(val(a1.ns@, q, f0[j as int].t) == f.v);
                assert forall|i: int| 0 <= i < fs@.len() implies val(a.ns@, q, (#[trigger] fs@[i]).t) == fs@[i].v by { if i < f1.len() { assert(f1[i] == fs@[i]); lemma_ext_val(a1, *a, q, f1[i].t); } }
            }
        }
        j += 1;
    }
}

/// The next instruction is RET.
pub fn at_c3(cx: &Cx, m: &MS) -> bool {
    m.pc >= cx.sym && m.pc - cx.sym < cx.code.len() as u64 && cx.code[(m.pc - cx.sym) as usize] == 0xc3
}

/// For a return that does not match: a byte the facts compare but do not fix, and the values they leave it. At most one on a path.
pub fn a_byte(a: &mut Arena, fs: &Vec<Fact>) -> (r: Option<(usize, Vec<u64>)>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((t, ks)) ==> final(a).has(t) && left(final(a).ns@, fs@, t, ks@, 0),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, *a); }
    let mut k: usize = 0;
    let mut at: Option<usize> = None;
    while k < fs.len()
        invariant a.wf(), facts_in(a.ns@, fs@), at matches Some(t) ==> a.has(t),
        decreases fs@.len() - k,
    {
        let ft = fs[k].t;
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if let Node::Low(1, _) = a.ns[ft] { return None; }
        let mut t = ft;
        let mut d: usize = 0;
        while d < 8
            invariant a.wf(), a.has(t),
            decreases 8 - d,
        {
            proof { assert(node_ok(a.ns@[t as int], t as int)); }
            match a.ns[t] { Node::Bin(_, x, _) => { t = x; }, _ => {} }
            d += 1;
        }
        if at.is_none() { if let Node::Low(1, _) = a.ns[t] { at = Some(t); } }
        k += 1;
    }
    let t = match at { Some(t) => t, None => return None };
    let ks = match values(a, fs, t) { Some(ks) => ks, None => return None };
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies among(ks@, 0, val(a.ns@, q, t)) by {
            lemma_ext_val(a0, *a, q, t);
            assert(facts_ok(a0.ns@, q, fs@)) by {
                assert forall|k: int| 0 <= k < fs@.len() implies val(a0.ns@, q, (#[trigger] fs@[k]).t) == fs@[k].v by { lemma_ext_val(a0, *a, q, fs@[k].t); }
            }
        }
    }
    Some((t, ks))
}

/// The facts and that `t` is `k`.
pub fn with_eq(a: &Arena, fs: &mut Vec<Fact>, c: usize, t: usize, k: u64)
    requires a.wf(), a.has(c), a.has(t), facts_in(a.ns@, old(fs)@),
    ensures
        facts_in(a.ns@, final(fs)@), final(fs)@.len() >= old(fs)@.len(), final(fs)@.take(old(fs)@.len() as int) == old(fs)@,
        forall|q: Rho| #[trigger] facts_ok(a.ns@, q, final(fs)@) <== facts_ok(a.ns@, q, old(fs)@) && val(a.ns@, q, c) == 1 && val(a.ns@, q, t) == k,
{
    let ghost f0 = fs@;
    add_fact(a, fs, c, 1);
    let ghost f1 = fs@;
    fs.push(Fact { t, v: k });
    proof {
        assert(fs@.take(f0.len() as int) =~= f1.take(f0.len() as int));
        assert forall|q: Rho| facts_ok(a.ns@, q, f0) && val(a.ns@, q, c) == 1 && val(a.ns@, q, t) == k implies #[trigger] facts_ok(a.ns@, q, fs@) by {
            assert(facts_ok(a.ns@, q, f1));
            assert forall|i: int| 0 <= i < fs@.len() implies val(a.ns@, q, (#[trigger] fs@[i]).t) == fs@[i].v by { if i < f1.len() { assert(f1[i] == fs@[i]); } }
        }
    }
}

pub proof fn lemma_weaker(cx: Cx, cuts: Seq<Cut>, a0: Arena, a1: Arena, a2: Arena, f0: Seq<Fact>, f1: Seq<Fact>, m: MS, l: ML, w: PT)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, f0), ms_in(a0.ns@, cx.stk, m), ml_in(a0.ns@, l), mx_right(cx, cuts, a1.ns@, f1, m, l, a2.ns@, w),
        forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, f0) ==> facts_ok(a1.ns@, q, f1),
    ensures mx_right(cx, cuts, a0.ns@, f0, m, l, a2.ns@, w),
{
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem| #[trigger] at(cx, a0.ns@, f0, m, q, z, lay, s0, s) && #[trigger] left_l(cx, a0.ns@, q, l, r)
        implies good(cx, cuts, a0.ns@, q, a2.ns@, z, lay, s0, s, r, w) by {
        lemma_at_ext(cx, a0, a1, f0, m, q, z, lay, s0, s);
        assert(at(cx, a1.ns@, f1, m, q, z, lay, s0, s));
        lemma_left_l_ext(cx, a0, a1, q, l, r);
        lemma_good_back(cx, cuts, a0, a1, q, a2.ns@, z, lay, s0, s, r, w);
    }
}

/// Two sides of `c`, both from `m`, are the split on it.
#[verifier::spinoff_prover]
proof fn lemma_either(cx: Cx, cuts: Seq<Cut>, a0: Arena, a1: Arena, a2: Arena, a3: Arena, f0: Seq<Fact>, f1: Seq<Fact>, f2: Seq<Fact>, m: MS, c: usize, l: ML, x: Box<PT>, y: Box<PT>)
    requires
        ext(a0, a1), ext(a1, a2), ext(a2, a3), facts_in(a0.ns@, f0), ml_in(a0.ns@, l), ms_in(a0.ns@, cx.stk, m), a1.has(c),
        forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, f1) <== facts_ok(a1.ns@, q, f0) && val(a1.ns@, q, c) == 1,
        forall|q: Rho| #[trigger] facts_ok(a2.ns@, q, f2) <== facts_ok(a2.ns@, q, f0) && val(a2.ns@, q, c) == 0,
        forall|q: Rho| #[trigger] val(a1.ns@, q, c) <= 1,
        mx_right(cx, cuts, a1.ns@, f1, m, l, a2.ns@, *x), pt_in(a2.ns@, *x),
        mx_right(cx, cuts, a2.ns@, f2, m, l, a3.ns@, *y), pt_in(a3.ns@, *y),
    ensures
        ext(a0, a3), pt_in(a3.ns@, PT::If(c, x, y)), mx_right(cx, cuts, a0.ns@, f0, m, l, a3.ns@, PT::If(c, x, y)),
{
    lemma_ext_trans(a0, a1, a2);
    lemma_ext_trans(a1, a2, a3);
    lemma_ext_trans(a0, a1, a3);
    lemma_pt_ext(a2, a3, cx.gh@.ps, *x);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem| #[trigger] at(cx, a0.ns@, f0, m, q, z, lay, s0, s) && #[trigger] left_l(cx, a0.ns@, q, l, r)
        implies good(cx, cuts, a0.ns@, q, a3.ns@, z, lay, s0, s, r, PT::If(c, x, y)) by {
        lemma_ext_val(a1, a2, q, c);
        lemma_at_ext(cx, a0, a1, f0, m, q, z, lay, s0, s);
        lemma_at_ext(cx, a0, a2, f0, m, q, z, lay, s0, s);
        lemma_left_l_ext(cx, a0, a1, q, l, r);
        lemma_left_l_ext(cx, a0, a2, q, l, r);
        if val(a1.ns@, q, c) == 1 {
            assert(at(cx, a1.ns@, f1, m, q, z, lay, s0, s));
            lemma_good_ext(cx, cuts, a1.ns@, q, a2, a3, z, lay, s0, s, r, *x);
        } else {
            assert(at(cx, a2.ns@, f2, m, q, z, lay, s0, s));
            lemma_good_back(cx, cuts, a1, a2, q, a3.ns@, z, lay, s0, s, r, *y);
        }
        lemma_good_if(cx, cuts, a1, q, a3, z, lay, s0, s, r, c, x, y);
        lemma_good_back(cx, cuts, a0, a1, q, a3.ns@, z, lay, s0, s, r, PT::If(c, x, y));
    }
}

/// `mx` from `m` for each value of `ks` from the `j`th on that `t` may have.
#[verifier::spinoff_prover]
pub fn mx_cases(cx: &Cx, cuts: &Vec<Cut>, a: &mut Arena, facts: &mut Vec<Fact>, m: &MS, l: &ML, t: usize, ks: &Vec<u64>, j: usize, fuel: u64) -> (r: Option<PT>)
    requires
        cx_ok(*cx), old(a).wf(), ms_in(old(a).ns@, cx.stk, *m), ml_in(old(a).ns@, *l), facts_in(old(a).ns@, old(facts)@), cuts_in(cuts@, cx.stk),
        old(a).has(t), j <= ks@.len(), left(old(a).ns@, old(facts)@, t, ks@, j as int),
    ensures
        r matches Some(w) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && pt_in(final(a).ns@, w) && final(facts)@ == old(facts)@
            &&& mx_right(*cx, cuts@, old(a).ns@, old(facts)@, *m, *l, final(a).ns@, w)
        },
    decreases fuel, 1 + ks@.len() - j, MT::End(ML::Dead),
{
    let ghost (a0, f0) = (*a, facts@);
    if j >= ks.len() {
        proof {
            lemma_ext(a0, a0);
            assert(mx_right(*cx, cuts@, a0.ns@, f0, *m, *l, a0.ns@, PT::End)) by {
                reveal(mx_right);
                assert forall|q: Rho| !facts_ok(a0.ns@, q, f0) by { if facts_ok(a0.ns@, q, f0) { assert(among(ks@, j as int, val(a0.ns@, q, t))); } }
            }
        }
        return Some(PT::End);
    }
    let n0 = facts.len();
    let kt = konst(a, ks[j]);
    let ghost ak = *a;
    let c = bin(a, Op::Eq, t, kt, FUEL);
    let ghost a1 = *a;
    proof {
        lemma_ext_trans(a0, ak, a1);
        lemma_facts_ext(a0, a1, f0);
        lemma_ms_ext(a0, a1, cx.stk, *m);
        lemma_left_l_ext(*cx, a0, a1, rho0(), *l, arbitrary());
        assert forall|q: Rho| #[trigger] val(a1.ns@, q, c) == b2u(val(a0.ns@, q, t) == ks@[j as int]) by { lemma_ext_val(a0, ak, q, t); }
        assert forall|q: Rho| #[trigger] val(a1.ns@, q, t) == val(a0.ns@, q, t) by { lemma_ext_val(a0, a1, q, t); }
    }
    with_eq(a, facts, c, t, ks[j]);
    let ghost f1 = facts@;
    let x = match mx(cx, cuts, a, facts, ms_clone(m, m.pc), l, fuel) { Some(x) => x, None => return None };
    let ghost a2 = *a;
    facts.truncate(n0);
    proof { assert(facts@ =~= f0); lemma_ms_same(a1.ns@, *cx, cuts@, f1, *m, *l, a2.ns@, x); lemma_ext_trans(a0, a1, a2); }
    if j + 1 == ks.len() {
        proof {
            assert forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, f0) implies facts_ok(a1.ns@, q, f1) by {
                assert(facts_ok(a0.ns@, q, f0)) by { assert forall|k: int| 0 <= k < f0.len() implies val(a0.ns@, q, (#[trigger] f0[k]).t) == f0[k].v by { lemma_ext_val(a0, a1, q, f0[k].t); } }
                assert(among(ks@, j as int, val(a0.ns@, q, t)));
            }
            lemma_weaker(*cx, cuts@, a0, a1, a2, f0, f1, *m, *l, x);
        }
        return Some(x);
    }
    proof { lemma_facts_ext(a0, a2, f0); lemma_ms_ext(a0, a2, cx.stk, *m); lemma_left_l_ext(*cx, a0, a2, rho0(), *l, arbitrary()); }
    facts.push(Fact { t: c, v: 0 });
    let ghost f2 = facts@;
    proof {
        assert(a2.has(c));
        assert(f2.take(f0.len() as int) =~= f0);
        assert(f2[f0.len() as int] == Fact { t: c, v: 0 });
        assert forall|q: Rho| facts_ok(a2.ns@, q, f0) && val(a2.ns@, q, c) == 0 implies #[trigger] facts_ok(a2.ns@, q, f2) by {
            assert forall|i: int| 0 <= i < f2.len() implies val(a2.ns@, q, (#[trigger] f2[i]).t) == f2[i].v by { if i < f0.len() { assert(f0[i] == f2[i]); } }
        }
        assert forall|q: Rho| #[trigger] val(a2.ns@, q, c) == b2u(val(a2.ns@, q, t) == ks@[j as int]) by { lemma_ext_val(a1, a2, q, c); lemma_ext_val(a0, a2, q, t); }
        assert(left(a2.ns@, f2, t, ks@, j + 1)) by {
            assert forall|q: Rho| #[trigger] facts_ok(a2.ns@, q, f2) implies among(ks@, j + 1, val(a2.ns@, q, t)) by {
                assert forall|k: int| 0 <= k < f0.len() implies val(a0.ns@, q, (#[trigger] f0[k]).t) == f0[k].v by { assert(f2.take(f0.len() as int)[k] == f2[k]); lemma_ext_val(a0, a2, q, f0[k].t); }
                assert(facts_ok(a0.ns@, q, f0));
                lemma_ext_val(a0, a2, q, t);
                let i = choose|i: int| j <= i < ks@.len() && #[trigger] ks@[i] == val(a0.ns@, q, t);
                assert(val(a2.ns@, q, c) == 0);
                assert(ks@[i] == val(a2.ns@, q, t));
            }
        }
    }
    let y = match mx_cases(cx, cuts, a, facts, m, l, t, ks, j + 1, fuel) { Some(y) => y, None => return None };
    facts.truncate(n0);
    let (bx, by_) = (Box::new(x), Box::new(y));
    proof {
        assert(facts@ =~= f0);
        assert forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, f1) <== facts_ok(a1.ns@, q, f0) && val(a1.ns@, q, c) == 1 by {}
        lemma_either(*cx, cuts@, a0, a1, a2, *a, f0, f1, f2, *m, c, *l, bx, by_);
    }
    Some(PT::If(c, bx, by_))
}

/// `ms_clone` at the same `pc` is the same state to `mx_right`.
pub proof fn lemma_ms_same(n0: Seq<Node>, cx: Cx, cuts: Seq<Cut>, fs: Seq<Fact>, m: MS, l: ML, n1: Seq<Node>, w: PT)
    requires exists|c: MS| #[trigger] mx_right(cx, cuts, n0, fs, c, l, n1, w) && same_ms(c, m),
    ensures mx_right(cx, cuts, n0, fs, m, l, n1, w),
{
    let c = choose|c: MS| #[trigger] mx_right(cx, cuts, n0, fs, c, l, n1, w) && same_ms(c, m);
    lemma_ms_view(n0, cx.stk, m, c);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem| #[trigger] at(cx, n0, fs, m, q, z, lay, s0, s) && #[trigger] left_l(cx, n0, q, l, r)
        implies good(cx, cuts, n0, q, n1, z, lay, s0, s, r, w) by {
        assert(mrel(n0, q, lay, s0, c, s) == mrel(n0, q, lay, s0, m, s));
        assert(at(cx, n0, fs, c, q, z, lay, s0, s));
    }
}

pub open spec fn same_ms(c: MS, m: MS) -> bool { c.g@ == m.g@ && c.fl == m.fl && c.stk@ == m.stk@ && c.log@ == m.log@ && c.x@ == m.x@ && c.hs@ == m.hs@ && c.pc == m.pc }

} // verus!
