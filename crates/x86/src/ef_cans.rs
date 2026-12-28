//! **The places that a cut says may be read** (docs/x86/calls.md §2.4): LLVM loads through a reference before MIR does, or more at once, because the referent is there whether it is read or
//! not. A cut and a site list such places, and may say what is there (`Rd::w`): a value that the machine keeps in a register while MIR has it in memory. It is there as long as the bytes are of
//! living objects (`Rho::lv`), as MIR's own later read shows. What may be read is the same at every cut of an activation (`ef_cut::may_has`), so that a place on the list of one may go on the list of the next.
#[cfg(verus_keep_ghost)]
use crate::ef_act::{old_at, Act, Tab};
use crate::ef_act::{Old, Rd};
use crate::ef_join::*;
#[cfg(verus_keep_ghost)]
use crate::ef_logs::lit;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{free, Bk};
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{footing, lemma_plain, plain, We};
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap, MState};
use crate::tv_mem::*;
use crate::tv_ret::x_off;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The place may be read, by what `q` lets the run do, and in the memory of `q` it has what the list says. The terms are over `r`.
pub open spec fn rd_ok(cs: Seq<Node>, r: Rho, e: Rd, q: Rho) -> bool { may_at(q.may, val(cs, r, e.t), e.n, false) && old_ok(cs, r, e, q) && held_ok(cs, r, e, q) }

/// So many bytes at the place are none of the allocator's.
pub open spec fn held_ok(cs: Seq<Node>, r: Rho, e: Rd, q: Rho) -> bool { e.h <= e.n && lv_at(q.lv, val(cs, r, e.t), e.h) }

pub open spec fn old_ok(cs: Seq<Node>, r: Rho, e: Rd, q: Rho) -> bool { e.w matches Some(o) ==> n_ok(o.n) && o.n <= e.n && old_at(q.lv, q.mem, val(cs, r, e.t), o.n, val(cs, r, o.t)) }

/// So it is with all of the list.
pub open spec fn rds_ok(cs: Seq<Node>, r: Rho, es: Seq<Rd>, q: Rho) -> bool { forall|i: int| 0 <= i < es.len() ==> rd_ok(cs, r, #[trigger] es[i], q) }

/// The valuation once the writes of `log` are made.
pub open spec fn now(ns: Seq<Node>, q: Rho, log: Seq<Wr>) -> Rho { Rho { mem: lmem(ns, q, log), ..q } }

pub open spec fn rd_in(n: nat, e: Rd) -> bool { e.t < n && (e.w matches Some(o) ==> o.t < n) }

/// The list is of terms of the arena.
pub open spec fn rds_in(cs: Seq<Node>, es: Seq<Rd>) -> bool { forall|i: int| 0 <= i < es.len() ==> rd_in(cs.len(), #[trigger] es[i]) }

pub fn rds_x(n: usize, es: &Vec<Rd>, Ghost(cs): Ghost<Seq<Node>>) -> (r: bool)
    requires n == cs.len(),
    ensures r ==> rds_in(cs, es@),
{
    let mut k: usize = 0;
    while k < es.len()
        invariant k <= es@.len(), n == cs.len(), forall|i: int| 0 <= i < k ==> rd_in(cs.len(), #[trigger] es@[i]),
        decreases es.len() - k,
    {
        if es[k].t >= n { return false; }
        if let Some(o) = es[k].w { if o.t >= n { return false; } }
        k += 1;
    }
    true
}

pub fn rds_clone(es: &Vec<Rd>) -> (r: Vec<Rd>)
    ensures r@ == es@,
{
    let mut r: Vec<Rd> = Vec::new();
    let mut k: usize = 0;
    while k < es.len()
        invariant k <= es@.len(), r@ == es@.take(k as int),
        decreases es.len() - k,
    {
        r.push(Rd { t: es[k].t, n: es[k].n, w: es[k].w, h: es[k].h });
        proof { assert(es@.take(k + 1) =~= es@.take(k as int).push(es@[k as int])); }
        k += 1;
    }
    proof { assert(es@.take(k as int) =~= es@); }
    r
}

// ---- the check of an arrival ----

/// Some fact lets the run read `n` bytes at the term `y` or more.
pub fn has_can(a: &Arena, fs: &Vec<Fact>, y: usize, n: u64) -> (r: bool)
    requires a.wf(), a.has(y), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a.ns@, q, fs@) ==> may_at(q.may, val(a.ns@, q, y), n, false),
{
    let told = crate::ef_join::told_of(a, fs, y);
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(y), facts_in(a.ns@, fs@), k <= fs@.len(),
        decreases fs.len() - k,
    {
        let (t, v) = (fs[k].t, fs[k].v);
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if v == 1 {
            if let Node::Can(w, p, l) = a.ns[t] {
                proof { assert(node_ok(a.ns@[t as int], t as int)); }
                if let Some(z) = as_const(a, l) {
                    let d = match x_off(a, y, p) { Some(d) => Some(d), None => if n <= z && told && one_val(a, fs, y, p) { Some(0u64) } else { None } };
                    if n <= z && d.is_some() && d.unwrap() <= z - n {
                        let ghost d = d->0;
                        proof {
                            assert forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a.ns@, q, fs@) implies may_at(q.may, val(a.ns@, q, y), n, false) by {
                                assert(val(a.ns@, q, fs@[k as int].t) == 1);
                                assert(val(a.ns@, q, l) == z);
                                assert(may_at(q.may, val(a.ns@, q, p), z, w));
                                let (lay, s0) = choose|lay: crate::abi::Layout, s0: MState| #[trigger] pin(q, lay, s0);
                                assert(may_ok(q.may, lay, s0));
                                let x = val(a.ns@, q, y);
                                let e = val(a.ns@, q, p);
                                crate::tv_step_rg::lemma_wrap_id(e);
                                assert(x == wrap(e + d));
                                assert(e + d + n <= 0x1_0000_0000_0000_0000);
                                if n > 0 {
                                    crate::tv_step_rg::lemma_wrap_id((e + d) as u64);
                                    assert(x == e + d);
                                }
                                assert forall|b: u64| x <= b < x + n implies #[trigger] q.may.contains((b, false)) by { assert(q.may.contains((b, w))); }
                            }
                        }
                        return true;
                    }
                }
            }
        }
        k += 1;
    }
    within_can(a, fs, y, n)
}

/// The same of an entry of a table: the facts have a number that its index is below.
fn within_can(a: &Arena, fs: &Vec<Fact>, y: usize, n: u64) -> (r: bool)
    requires a.wf(), a.has(y), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a.ns@, q, fs@) ==> may_at(q.may, val(a.ns@, q, y), n, false),
{
    match a.ns[y] {
        Node::Bin(Op::Add, _, c) => { proof { assert(node_ok(a.ns@[y as int], y as int)); } if !matches!(a.ns[c], Node::Bin(..)) { return false; } },
        _ => return false,
    }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(y), facts_in(a.ns@, fs@), k <= fs@.len(),
        decreases fs.len() - k,
    {
        let (t, v) = (fs[k].t, fs[k].v);
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        k += 1;
        if v != 1 { continue; }
        let (w, p, l) = match a.ns[t] { Node::Can(w, p, l) => (w, p, l), _ => continue };
        proof { assert(node_ok(a.ns@[t as int], t as int)); }
        let Some(z) = as_const(a, l) else { continue };
        if n == 0 || n > z || !matches!(a.ns[p], Node::Var(_)) { continue; }
        let Some(h) = crate::tv_gap::off_of(a, fs, y, p) else { continue };
        if h > z - n { continue; }
        proof {
            assert forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a.ns@, q, fs@) implies may_at(q.may, val(a.ns@, q, y), n, false) by {
                assert(val(a.ns@, q, fs@[k - 1].t) == 1);
                assert(val(a.ns@, q, l) == z);
                let d = choose|i: int| 0 <= i <= h && val(a.ns@, q, y) == #[trigger] wrap(val(a.ns@, q, p) + i);
                let (lay, s0) = choose|lay: crate::abi::Layout, s0: MState| #[trigger] pin(q, lay, s0);
                assert(may_ok(q.may, lay, s0));
                lemma_may_off(q.may, val(a.ns@, q, p), z, val(a.ns@, q, y), d as u64, n, w);
            }
        }
        return true;
    }
    false
}

proof fn lemma_may_off(may: ISet<(u64, bool)>, e: u64, z: u64, x: u64, d: u64, n: u64, w: bool)
    requires may_at(may, e, z, w), forall|b: u64, w: bool| #[trigger] may.contains((b, w)) ==> may.contains((b, false)), x == wrap(e + d), d + n <= z, n > 0,
    ensures may_at(may, x, n, false),
{
    crate::tv_step_rg::lemma_wrap_id((e + d) as u64);
    assert(x == e + d);
    assert forall|b: u64| x <= b < x + n implies #[trigger] may.contains((b, false)) by { assert(may.contains((b, w))); }
}

/// Some fact says that `n` bytes at the term `y` or more are none of the allocator's.
pub fn has_live(a: &Arena, fs: &Vec<Fact>, y: usize, n: u64) -> (r: bool)
    requires a.wf(), a.has(y), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> lv_at(q.lv, val(a.ns@, q, y), n),
{
    let told = crate::ef_join::told_of(a, fs, y);
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(y), facts_in(a.ns@, fs@), k <= fs@.len(),
        decreases fs.len() - k,
    {
        let (t, v) = (fs[k].t, fs[k].v);
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if v == 1 {
            if let Node::Live(p, l) = a.ns[t] {
                proof { assert(node_ok(a.ns@[t as int], t as int)); }
                if let Some(z) = as_const(a, l) {
                    let d = match x_off(a, y, p) { Some(d) => Some(d), None => if n <= z && told && one_val(a, fs, y, p) { Some(0u64) } else { None } };
                    if n <= z && d.is_some() && d.unwrap() <= z - n {
                        let ghost d = d->0;
                        proof {
                            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies lv_at(q.lv, val(a.ns@, q, y), n) by {
                                assert(val(a.ns@, q, fs@[k as int].t) == 1);
                                assert(val(a.ns@, q, l) == z);
                                lemma_lv_off(q.lv, val(a.ns@, q, p), z, val(a.ns@, q, y), d, n);
                            }
                        }
                        return true;
                    }
                }
            }
        }
        k += 1;
    }
    false
}

proof fn lemma_lv_off(lv: ISet<u64>, e: u64, z: u64, x: u64, d: u64, n: u64)
    requires lv_at(lv, e, z), x == wrap(e + d), d + n <= z,
    ensures lv_at(lv, x, n),
{
    crate::tv_step_rg::lemma_wrap_id(e);
    if n > 0 { crate::tv_step_rg::lemma_wrap_id((e + d) as u64); assert(x == e + d); }
    assert forall|b: u64| x <= b < x + n implies #[trigger] lv.contains(b) by {}
}

/// The fact that the bytes at `y` are of living objects, with others.
pub open spec fn with_live(ns: Seq<Node>, y: usize, n: u8, fs: Seq<Fact>, gs: Seq<Fact>) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) && lv_at(q.lv, val(ns, q, y), n as u64) ==> facts_ok(ns, q, gs) }

fn living(a: &mut Arena, y: usize, n: u8, fs: &Vec<Fact>) -> (gs: Vec<Fact>)
    requires old(a).wf(), old(a).has(y), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, gs@), with_live(final(a).ns@, y, n, fs@, gs@),
{
    let ghost a0 = *a;
    let l = konst(a, n as u64);
    let ghost a1 = *a;
    let t = intern(a, Node::Live(y, l));
    let mut gs = crate::tv_seg::facts_clone(fs);
    gs.push(Fact { t, v: 1 });
    proof {
        lemma_ext_trans(a0, a1, *a);
        crate::tv_cut::lemma_facts_ext(a0, *a, fs@);
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && lv_at(q.lv, val(a.ns@, q, y), n as u64) implies facts_ok(a.ns@, q, gs@) by {
            lemma_ext_val(a1, *a, q, l);
            lemma_ext_val(a1, *a, q, y);
            assert(val(a.ns@, q, t) == 1);
            assert forall|j: int| 0 <= j < gs@.len() implies val(a.ns@, q, (#[trigger] gs@[j]).t) == gs@[j].v by { if j < fs@.len() { assert(gs@[j] == fs@[j]); } }
        }
    }
    let ws = crate::tv_was::woken(a, &gs, y, n as u64);
    let ghost g1 = gs@;
    let gs = crate::tv_was::with_facts(a, gs, &ws);
    proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && lv_at(q.lv, val(a.ns@, q, y), n as u64) implies facts_ok(a.ns@, q, gs@) by { assert(facts_ok(a.ns@, q, g1)); assert(facts_ok(a.ns@, q, ws@)); } }
    gs
}

/// Where the facts hold, the bytes at `y`, if they are of living objects, have the value of the cut's term once the writes of `log` are made.
pub open spec fn old_is(cs: Seq<Node>, o: Old, ids: Seq<usize>, ns: Seq<Node>, y: usize, n0: Seq<Node>, fs: Seq<Fact>, log: Seq<Wr>) -> bool {
    n_ok(o.n) && forall|q: Rho| lit(q, None) && #[trigger] facts_ok(n0, q, fs) ==> old_at(q.lv, lmem(n0, q, log), val(ns, q, y), o.n, val(cs, sq(n0, q, ids), o.t))
}

fn old_join(cs: &Arena, o: Old, ids: &Vec<usize>, y: usize, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, log: &Vec<Wr>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), old(a).has(y), log_in(a0.ns@, log@),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), ext(*old(a), *final(a)), r ==> old_is(cs.ns@, o, ids@, final(a).ns@, y, a0.ns@, fs@, log@),
{
    let ghost a1 = *a;
    proof { lemma_ext_refl(a1); }
    if !(o.n == 1 || o.n == 2 || o.n == 4 || o.n == 8) { return false; }
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, fs@); lemma_lmem_ext(a0, a1, rho0(), log@); }
    let gs = living(a, y, o.n, fs);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); crate::tv_cut::lemma_facts_ext(a0, a2, fs@); lemma_lmem_ext(a0, a2, rho0(), log@); }
    let x = crate::ef_logs::read(a, &gs, log, y, o.n);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); lemma_ext_trans(a1, a2, a3); crate::tv_cut::lemma_facts_ext(a2, a3, gs@); lemma_ids_ext(a0, a3, ids@); }
    let x = match x { Some(x) => x, None => return false };
    let r = term_same(cs, o.t, ids, Ghost(a3), a, &gs, x);
    proof {
        lemma_ext_trans(a0, a3, *a);
        lemma_ext_trans(a1, a3, *a);
        if r { lemma_old_is(cs.ns@, o, ids@, a0, a1, a2, a3, *a, fs@, gs@, log@, y, x); }
    }
    r
}

proof fn lemma_old_is(cs: Seq<Node>, o: Old, ids: Seq<usize>, a0: Arena, a1: Arena, a2: Arena, a3: Arena, a4: Arena, fs: Seq<Fact>, gs: Seq<Fact>, log: Seq<Wr>, y: usize, x: usize)
    requires
        n_ok(o.n), ext(a0, a1), ext(a1, a2), ext(a2, a3), ext(a3, a4), facts_in(a0.ns@, fs), facts_in(a2.ns@, gs), log_in(a0.ns@, log), crate::tv_cut::ids_in(a0.ns@, ids), y < a1.ns@.len(),
        with_live(a2.ns@, y, o.n, fs, gs), crate::ef_logs::reads(a2.ns@, gs, log, y, o.n, a3.ns@, x), term_is(cs, o.t, ids, a3.ns@, gs, x),
    ensures old_is(cs, o, ids, a4.ns@, y, a0.ns@, fs, log),
{
    lemma_ext_trans(a0, a1, a2);
    lemma_ext_trans(a0, a2, a3);
    lemma_ext_trans(a2, a3, a4);
    crate::tv_cut::lemma_facts_ext(a0, a2, fs);
    crate::tv_cut::lemma_facts_ext(a2, a3, gs);
    lemma_ids_ext(a0, a3, ids);
    assert forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a0.ns@, q, fs) implies old_at(q.lv, lmem(a0.ns@, q, log), val(a4.ns@, q, y), o.n, val(cs, sq(a0.ns@, q, ids), o.t)) by {
        lemma_ext_val(a2, a4, q, y);
        if lv_at(q.lv, val(a4.ns@, q, y), o.n as u64) {
            let (lay, s0) = choose|lay: crate::abi::Layout, s0: MState| #[trigger] pin(q, lay, s0);
            lemma_lmem_ext(a0, a2, q, log);
            assert(facts_ok(a2.ns@, q, fs));
            assert(facts_ok(a2.ns@, q, gs));
            assert(facts_ok(a3.ns@, q, gs));
            assert(crate::tv_leak::valn(a3.ns@, q, ids) == crate::tv_leak::valn(a0.ns@, q, ids));
            assert(pin(q, lay, s0));
            reveal(crate::ef_logs::reads);
            assert(le_bytes(lmem(a2.ns@, q, log), val(a2.ns@, q, y), o.n as nat) == val(a3.ns@, q, x));
        }
    }
}

/// What the check of a list shows.
pub open spec fn rds_are(cs: Seq<Node>, es: Seq<Rd>, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, log: Seq<Wr>) -> bool {
    forall|q: Rho| lit(q, None) && #[trigger] facts_ok(ns, q, fs) ==> rds_ok(cs, sq(ns, q, ids), es, now(ns, q, log))
}

/// A term as another and a constant.
fn plus_const(a: &Arena, y: usize) -> (r: (usize, u64))
    requires a.wf(), a.has(y),
    ensures a.has(r.0), forall|q: Rho| #[trigger] val(a.ns@, q, y) == op_val(Op::Add, val(a.ns@, q, r.0), r.1),
{
    if let Node::Bin(Op::Add, u, c) = a.ns[y] {
        proof { lemma_node_bin(*a, y, Op::Add, u, c); }
        if let Some(k) = as_const(a, c) { return (u, k); }
    }
    proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, y) == op_val(Op::Add, val(a.ns@, q, y), 0) by { crate::tv_step_rg::lemma_wrap_id(val(a.ns@, q, y)); } }
    (y, 0)
}

/// Whether both are elements of one array. Only a guard: to compare any two terms takes long.
fn strides(a: &Arena, u: usize, w: usize) -> (r: bool)
    requires a.wf(), a.has(u), a.has(w),
{
    if let (Node::Bin(Op::Add, b, x), Node::Bin(Op::Add, d, y)) = (a.ns[u], a.ns[w]) {
        proof { lemma_node_bin(*a, u, Op::Add, b, x); lemma_node_bin(*a, w, Op::Add, d, y); }
        if b != d || x == y { return false; }
        if let (Node::Bin(Op::Mul, _, m), Node::Bin(Op::Mul, _, n)) = (a.ns[x], a.ns[y]) { return m == n; }
    }
    false
}

/// The address `y` in the words of a place that the facts let be read, if it is that far from one: an index of a ring, past the end or not, is written in more than one way.
pub fn over_can(a: &mut Arena, fs: &Vec<Fact>, y: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(y), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(r) ==> final(a).has(r) && forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, y),
{
    let ghost a0 = *a;
    let (u, k) = plus_const(a, y);
    let mut i: usize = 0;
    while i < fs.len()
        invariant i <= fs@.len(), a0 == *old(a), a.wf(), a.ns@ == a0.ns@, a0.wf(), a0.has(y), a0.has(u), facts_in(a0.ns@, fs@), forall|q: Rho| #[trigger] val(a0.ns@, q, y) == op_val(Op::Add, val(a0.ns@, q, u), k),
        decreases fs@.len() - i,
    {
        let t = fs[i].t;
        proof { assert(fs@[i as int].t < a0.ns@.len()); }
        if let Node::Can(_, p, _) = a.ns[t] {
            proof { assert(node_ok(a.ns@[t as int], t as int)); }
            let (w, _) = plus_const(a, p);
            if strides(a, u, w) && crate::ef_same::same_val(a, fs, u, w, crate::ef_same::NEST) {
                let r = bin_c(a, Op::Add, w, k, 8);
                proof {
                    assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, y) by { assert(val(a0.ns@, q, u) == val(a0.ns@, q, w)); }
                }
                return Some(r);
            }
        }
        i += 1;
    }
    proof { lemma_ext_refl(a0); }
    None
}

/// The address in the words of a place, else what the facts make of it.
fn over(a: &mut Arena, fs: &Vec<Fact>, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(y), facts_in(old(a).ns@, fs@),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, y),
{
    let ghost a0 = *a;
    if let Some(r) = over_can(a, fs, y) { return r; }
    let ghost a1 = *a;
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, fs@); }
    let r = crate::tv_mx::simp(a, fs, y, 16);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, y) by { assert(facts_ok(a1.ns@, q, fs@)); lemma_ext_val(a0, a1, q, y); }
    }
    r
}

/// **The places of a list may be read at the node, and have what it says once the writes of `log` are made.** `ids`: the cut's variables.
pub fn rds_join(cs: &Arena, es: &Vec<Rd>, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, log: &Vec<Wr>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), log_in(a0.ns@, log@),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> rds_are(cs.ns@, es@, ids@, a0.ns@, fs@, log@),
{
    let mut k: usize = 0;
    while k < es.len()
        invariant
            k <= es@.len(), jn_ok(*cs, ids@, a0, *a, fs@), log_in(a0.ns@, log@),
            forall|q: Rho, i: int| lit(q, None) && #[trigger] facts_ok(a0.ns@, q, fs@) && 0 <= i < k ==> rd_ok(cs.ns@, sq(a0.ns@, q, ids@), #[trigger] es@[i], now(a0.ns@, q, log@)),
        decreases es@.len() - k,
    {
        let ghost a1 = *a;
        proof { lemma_ids_ext(a0, a1, ids@); }
        let y = match build(cs, es[k].t, ids, a, crate::tv_cut::IDEPTH) { Some(y) => y, None => { proof { lemma_ext_trans(a0, a1, *a); } return false; } };
        let ghost (ab, yb) = (*a, y);
        proof { lemma_ext_trans(a0, a1, ab); crate::tv_cut::lemma_facts_ext(a0, ab, fs@); }
        // the facts may write the address otherwise: an index of a ring that is known to be past the end
        let y = if has_can(a, fs, y, es[k].n) { proof { lemma_ext_refl(ab); } y } else { over(a, fs, y) };
        let ghost a2 = *a;
        proof { lemma_ext_trans(a0, ab, a2); lemma_ext_trans(a1, ab, a2); crate::tv_cut::lemma_facts_ext(a0, a2, fs@); }
        if !has_can(a, fs, y, es[k].n) { return false; }
        if let Some(o) = es[k].w { if o.n as u64 > es[k].n || !old_join(cs, o, ids, y, Ghost(a0), a, fs, log) { return false; } }
        if es[k].h > 0 && (es[k].h > es[k].n || !has_live(&*a, fs, y, es[k].h) && !crate::ef_parts::in_parts(&*a, fs, y, es[k].h)) { return false; }
        proof {
            if es@[k as int].w is None { lemma_ext_refl(a2); }
            assert forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a0.ns@, q, fs@) implies rd_ok(cs.ns@, sq(a0.ns@, q, ids@), es@[k as int], now(a0.ns@, q, log@)) by {
                assert(facts_ok(a2.ns@, q, fs@));
                assert(crate::tv_leak::valn(a1.ns@, q, ids@) == crate::tv_leak::valn(a0.ns@, q, ids@));
                assert(facts_ok(ab.ns@, q, fs@));
                assert(val(ab.ns@, q, yb) == val(cs.ns@, sq(a1.ns@, q, ids@), es@[k as int].t));
                assert(val(a2.ns@, q, y) == val(ab.ns@, q, yb));
                lemma_ext_val(a2, *a, q, y);
                assert(facts_ok(a.ns@, q, fs@)) by { crate::tv_cut::lemma_facts_ext(a0, *a, fs@); }
                assert(held_ok(cs.ns@, sq(a0.ns@, q, ids@), es@[k as int], now(a0.ns@, q, log@)));
            }
        }
        k += 1;
    }
    true
}

// ---- the list again as facts ----

/// `f1` holds where `f0` does and the list is right.
pub open spec fn rds_told(cs: Seq<Node>, es: Seq<Rd>, ns: Seq<Node>, f0: Seq<Fact>, f1: Seq<Fact>) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, f0) && rds_ok(cs, q, es, q) ==> facts_ok(ns, q, f1)
}

/// One fact more.
proof fn lemma_more(ns: Seq<Node>, q: Rho, r1: Seq<Fact>, f: Fact)
    requires facts_ok(ns, q, r1), val(ns, q, f.t) == f.v,
    ensures facts_ok(ns, q, r1.push(f)),
{
    let r = r1.push(f);
    assert forall|j: int| 0 <= j < r.len() implies val(ns, q, (#[trigger] r[j]).t) == r[j].v by { if j < r1.len() { assert(r[j] == r1[j]); } }
}

/// That a place may be read.
fn can_open(Ghost(c): Ghost<Arena>, e: &Rd, a: &mut Arena) -> (f: Fact)
    requires old(a).wf(), ext(c, *old(a)), rd_in(c.ns@.len(), *e),
    ensures final(a).wf(), ext(*old(a), *final(a)), f.t < final(a).ns@.len(), forall|q: Rho| rd_ok(c.ns@, q, *e, q) ==> #[trigger] val(final(a).ns@, q, f.t) == f.v,
{
    let ghost a1 = *a;
    let l = konst(a, e.n);
    let ghost a2 = *a;
    let t = intern(a, Node::Can(false, e.t, l));
    proof {
        lemma_ext_trans(a1, a2, *a);
        assert forall|q: Rho| rd_ok(c.ns@, q, *e, q) implies #[trigger] val(a.ns@, q, t) == 1 by {
            lemma_ext_val(c, a1, q, e.t);
            lemma_ext_val(a1, a2, q, e.t);
            lemma_ext_val(a2, *a, q, e.t);
            lemma_ext_val(a2, *a, q, l);
        }
    }
    Fact { t, v: 1 }
}

proof fn lemma_mul_if(x: u64, l: bool, m: u64, v: u64)
    requires x == (if l { 1u64 } else { 0u64 }), l ==> m == v,
    ensures wrap(x * (m ^ v)) == 0,
{
    if l { assert(m ^ v == 0u64) by (bit_vector) requires m == v; }
}

/// That some of it is none of the allocator's.
fn held_open(Ghost(c): Ghost<Arena>, e: &Rd, a: &mut Arena) -> (f: Fact)
    requires old(a).wf(), ext(c, *old(a)), rd_in(c.ns@.len(), *e),
    ensures final(a).wf(), ext(*old(a), *final(a)), f.t < final(a).ns@.len(), forall|q: Rho| rd_ok(c.ns@, q, *e, q) ==> #[trigger] val(final(a).ns@, q, f.t) == f.v,
{
    let ghost a1 = *a;
    let l = konst(a, e.h);
    let ghost a2 = *a;
    let t = intern(a, Node::Live(e.t, l));
    proof {
        lemma_ext_trans(a1, a2, *a);
        assert forall|q: Rho| rd_ok(c.ns@, q, *e, q) implies #[trigger] val(a.ns@, q, t) == 1 by {
            lemma_ext_val(c, a1, q, e.t);
            lemma_ext_val(a1, a2, q, e.t);
            lemma_ext_val(a2, *a, q, e.t);
            lemma_ext_val(a2, *a, q, l);
        }
    }
    Fact { t, v: 1 }
}

/// What is there, where the place is held.
fn old_plain(Ghost(c): Ghost<Arena>, e: &Rd, o: Old, a: &mut Arena) -> (f: Fact)
    requires old(a).wf(), ext(c, *old(a)), rd_in(c.ns@.len(), *e), e.w == Some(o), o.n <= e.h,
    ensures final(a).wf(), ext(*old(a), *final(a)), f.t < final(a).ns@.len(), forall|q: Rho| rd_ok(c.ns@, q, *e, q) ==> #[trigger] val(final(a).ns@, q, f.t) == f.v,
{
    let ghost a1 = *a;
    let m = intern(a, Node::Load(o.n, e.t));
    let ghost a2 = *a;
    let t = intern(a, Node::Bin(Op::Xor, m, o.t));
    proof {
        lemma_ext_trans(a1, a2, *a);
        assert forall|q: Rho| rd_ok(c.ns@, q, *e, q) implies #[trigger] val(a.ns@, q, t) == 0 by {
            lemma_ext_val(c, a1, q, e.t);
            lemma_ext_val(c, a1, q, o.t);
            lemma_ext_val(a1, a2, q, e.t);
            lemma_ext_val(a1, a2, q, o.t);
            lemma_ext_val(a2, *a, q, m);
            lemma_ext_val(a2, *a, q, o.t);
            let at = val(c.ns@, q, e.t);
            assert(lv_at(q.lv, at, o.n as u64));
            lemma_mul_if(1, true, le_bytes(q.mem, at, o.n as nat) as u64, val(c.ns@, q, o.t));
            let y = val(c.ns@, q, o.t);
            assert(y ^ y == 0u64) by (bit_vector);
        }
    }
    Fact { t, v: 0 }
}

/// What is there: `live * (load ^ t) == 0`, which `ef_may` makes `load ^ t == 0` once MIR has read there.
fn old_open(Ghost(c): Ghost<Arena>, e: &Rd, o: Old, a: &mut Arena) -> (f: Fact)
    requires old(a).wf(), ext(c, *old(a)), rd_in(c.ns@.len(), *e), e.w == Some(o),
    ensures final(a).wf(), ext(*old(a), *final(a)), f.t < final(a).ns@.len(), forall|q: Rho| rd_ok(c.ns@, q, *e, q) ==> #[trigger] val(final(a).ns@, q, f.t) == f.v,
{
    let ghost a1 = *a;
    let l = konst(a, o.n as u64);
    let ghost a2 = *a;
    let v = intern(a, Node::Live(e.t, l));
    let ghost a3 = *a;
    proof { lemma_ext_trans(a1, a2, a3); }
    let m = intern(a, Node::Load(o.n, e.t));
    let ghost a4 = *a;
    proof { lemma_ext_trans(a1, a3, a4); }
    let d = intern(a, Node::Bin(Op::Xor, m, o.t));
    let ghost a5 = *a;
    proof { lemma_ext_trans(a1, a4, a5); }
    let t = intern(a, Node::Bin(Op::Mul, v, d));
    proof {
        lemma_ext_trans(a1, a5, *a);
        assert forall|q: Rho| rd_ok(c.ns@, q, *e, q) implies #[trigger] val(a.ns@, q, t) == 0 by {
            lemma_ext_val(c, a1, q, e.t);
            lemma_ext_val(c, a1, q, o.t);
            lemma_ext_val(a1, a2, q, e.t);
            lemma_ext_val(a2, a3, q, e.t);
            lemma_ext_val(a2, a3, q, l);
            lemma_ext_val(a3, a4, q, e.t);
            lemma_ext_val(a3, *a, q, v);
            lemma_ext_val(a4, a5, q, m);
            lemma_ext_val(a1, a5, q, o.t);
            lemma_ext_val(a5, *a, q, d);
            let at = val(c.ns@, q, e.t);
            lemma_mul_if(val(a.ns@, q, v), lv_at(q.lv, at, o.n as u64), le_bytes(q.mem, at, o.n as nat) as u64, val(c.ns@, q, o.t));
        }
    }
    Fact { t, v: 0 }
}

/// The facts of a cut whose terms are in `a`, and what its list says.
pub fn rds_open(Ghost(c): Ghost<Arena>, es: &Vec<Rd>, a: &mut Arena, facts: &Vec<Fact>) -> (r: Vec<Fact>)
    requires old(a).wf(), ext(c, *old(a)), rds_in(c.ns@, es@), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), rds_told(c.ns@, es@, final(a).ns@, facts@, r@),
{
    let ghost a0 = *a;
    let mut r = crate::tv_seg::facts_clone(facts);
    let mut k: usize = 0;
    proof { lemma_ext_refl(*a); }
    while k < es.len()
        invariant
            k <= es@.len(), a.wf(), ext(a0, *a), ext(c, a0), rds_in(c.ns@, es@), facts_in(a0.ns@, facts@), facts_in(a.ns@, r@), rds_told(c.ns@, es@, a.ns@, facts@, r@),
        decreases es@.len() - k,
    {
        let ghost (a1, r1) = (*a, r@);
        proof { assert(rd_in(c.ns@.len(), es@[k as int])); lemma_ext_trans(c, a0, a1); }
        let f = can_open(Ghost(c), &es[k], a);
        r.push(f);
        proof { lemma_told_more(c, es@, k as int, a0, a1, *a, facts@, r1, f); }
        if es[k].h > 0 {
            let ghost (a1, r1) = (*a, r@);
            proof { lemma_ext_trans(c, a0, a1); }
            let f = held_open(Ghost(c), &es[k], a);
            r.push(f);
            proof { lemma_told_more(c, es@, k as int, a0, a1, *a, facts@, r1, f); }
        }
        if let Some(o) = es[k].w {
            let ghost (a1, r1) = (*a, r@);
            proof { lemma_ext_trans(c, a0, a1); }
            let f = if o.n as u64 <= es[k].h { old_plain(Ghost(c), &es[k], o, a) } else { old_open(Ghost(c), &es[k], o, a) };
            r.push(f);
            proof { lemma_told_more(c, es@, k as int, a0, a1, *a, facts@, r1, f); }
        }
        k += 1;
    }
    r
}

proof fn lemma_told_more(c: Arena, es: Seq<Rd>, k: int, a0: Arena, a1: Arena, a2: Arena, facts: Seq<Fact>, r1: Seq<Fact>, f: Fact)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, facts), facts_in(a1.ns@, r1), rds_told(c.ns@, es, a1.ns@, facts, r1), 0 <= k < es.len(), f.t < a2.ns@.len(),
        forall|q: Rho| rd_ok(c.ns@, q, es[k], q) ==> #[trigger] val(a2.ns@, q, f.t) == f.v,
    ensures ext(a0, a2), rds_told(c.ns@, es, a2.ns@, facts, r1.push(f)), facts_in(a2.ns@, r1.push(f)),
{
    lemma_ext_trans(a0, a1, a2);
    crate::tv_cut::lemma_facts_ext(a1, a2, r1);
    crate::tv_cut::lemma_facts_ext(a0, a1, facts);
    crate::tv_cut::lemma_facts_ext(a0, a2, facts);
    assert forall|q: Rho| #[trigger] facts_ok(a2.ns@, q, facts) && rds_ok(c.ns@, q, es, q) implies facts_ok(a2.ns@, q, r1.push(f)) by {
        assert(facts_ok(a1.ns@, q, facts));
        assert(facts_ok(a1.ns@, q, r1));
        assert(rd_ok(c.ns@, q, es[k], q));
        lemma_more(a2.ns@, q, r1, f);
    }
}

// ---- after a leaf ----

/// The place `e` of the second cut is `es[j]` of the first, and has in it what that says.
pub open spec fn rd_at(cs: Seq<Node>, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, e: Rd, es: Seq<Rd>, j: int) -> bool {
    0 <= j < es.len() && e.n <= es[j].n && e.h <= es[j].h && e.h <= e.n && term_is(cs, e.t, ids, ns, fs, es[j].t) && (e.w matches Some(o) ==> o.n <= e.n && (es[j].w matches Some(p) && p.n == o.n && term_is(cs, o.t, ids, ns, fs, p.t)))
}

pub open spec fn rd_back(cs: Seq<Node>, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, e: Rd, es: Seq<Rd>) -> bool { exists|j: int| #[trigger] rd_at(cs, ids, ns, fs, e, es, j) }

fn old_back(cs: &Arena, e: &Rd, d: &Rd, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), rd_in(a0.ns@.len(), *d),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> (e.w matches Some(o) ==> o.n <= e.n && (d.w matches Some(p) && p.n == o.n && term_is(cs.ns@, o.t, ids@, a0.ns@, fs@, p.t))),
{
    match e.w { None => true, Some(o) => match d.w { None => false, Some(p) => p.n == o.n && o.n as u64 <= e.n && term_same(cs, o.t, ids, Ghost(a0), a, fs, p.t) } }
}

fn back_x(cs: &Arena, e: &Rd, e0: &Vec<Rd>, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>, near: bool) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), rds_in(a0.ns@, e0@),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> rd_back(cs.ns@, ids@, a0.ns@, fs@, *e, e0@),
{
    let mut j: usize = 0;
    while j < e0.len()
        invariant j <= e0@.len(), jn_ok(*cs, ids@, a0, *a, fs@), rds_in(a0.ns@, e0@),
        decreases e0@.len() - j,
    {
        proof { assert(rd_in(a0.ns@.len(), e0@[j as int])); }
        if e.n <= e0[j].n && e.h <= e0[j].h && e.h <= e.n && term_by(cs, e.t, ids, Ghost(a0), a, fs, e0[j].t, near) && old_back(cs, e, &e0[j], ids, Ghost(a0), a, fs) {
            proof { assert(rd_at(cs.ns@, ids@, a0.ns@, fs@, *e, e0@, j as int)); }
            return true;
        }
        j += 1;
    }
    false
}

pub fn rds_back(cs: &Arena, e1: &Vec<Rd>, e0: &Vec<Rd>, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), rds_in(a0.ns@, e0@),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> forall|i: int| 0 <= i < e1@.len() ==> rd_back(cs.ns@, ids@, a0.ns@, fs@, #[trigger] e1@[i], e0@),
{
    let mut i: usize = 0;
    while i < e1.len()
        invariant i <= e1@.len(), jn_ok(*cs, ids@, a0, *a, fs@), rds_in(a0.ns@, e0@), forall|l: int| 0 <= l < i ==> rd_back(cs.ns@, ids@, a0.ns@, fs@, #[trigger] e1@[l], e0@),
        decreases e1@.len() - i,
    {
        // as the addresses are written first: a search for each that is another place takes long
        let ok = back_x(cs, &e1[i], e0, ids, Ghost(a0), a, fs, true) || back_x(cs, &e1[i], e0, ids, Ghost(a0), a, fs, false);
        if !ok { return false; }
        i += 1;
    }
    true
}

/// Its value, and that it is no longer.
pub open spec fn rd_as(n1: Seq<Node>, q1: Rho, e: Rd, n0: Seq<Node>, q: Rho, es: Seq<Rd>, j: int) -> bool {
    0 <= j < es.len() && e.n <= es[j].n && e.h <= es[j].h && e.h <= e.n && val(n1, q1, e.t) == val(n0, q, es[j].t) && (e.w matches Some(o) ==> o.n <= e.n && (es[j].w matches Some(p) && p.n == o.n && val(n1, q1, o.t) == val(n0, q, p.t)))
}

pub open spec fn rd_from(n1: Seq<Node>, q1: Rho, e: Rd, n0: Seq<Node>, q: Rho, es: Seq<Rd>) -> bool { exists|j: int| #[trigger] rd_as(n1, q1, e, n0, q, es, j) }

// ---- the sites ----

/// The byte `x` is off the private stack, or in a hole of the frame.
pub open spec fn off_at(we: We, hs: Seq<Hole>, lay: crate::abi::Layout, x: u64) -> bool { !(we.floor <= x < lay.rsp) || in_hole(hs, lay, x) }

/// The places of the site of `a` are off the private stack.
#[verifier::opaque]
pub open spec fn rds_off(t: Tab, we: We, a: Act) -> bool {
    forall|i: int, x: u64| 0 <= i < crate::ef_act::site(t, a).cans@.len() && rd_has(t, a, i, x) ==> #[trigger] rd_off(t, we, a, i, x)
}

pub open spec fn rd_off(t: Tab, we: We, a: Act, i: int, x: u64) -> bool { off_at(we, crate::ef_act::fun(t, a).hs@, a.lay, x) }

/// `x` is a byte of the site's place `i`.
pub open spec fn rd_has(t: Tab, a: Act, i: int, x: u64) -> bool {
    let e = crate::ef_act::site(t, a).cans@[i];
    crate::ef_act::tv(t, a, e.t) <= x < crate::ef_act::tv(t, a, e.t) + e.n
}

/// What two pieces of one activation have in common.
pub open spec fn one_act(b: Bk, b2: Bk) -> bool { b2.floor == b.floor && b2.lay == b.lay && b.s0.mem.dom().subset_of(b2.s0.mem.dom()) }

/// What might be read before may be read next.
pub proof fn lemma_rd_next(t: Tab, we: We, f: nat, b: Bk, b2: Bk, x: u64, n: u64)
    requires footing(t, we, f, b), footing(t, we, f, b2), one_act(b, b2), may_at(b.q.may, x, n, false),
    ensures may_at(b2.q.may, x, n, false),
{
    let hs = t.funs[f as int].hs@;
    assert forall|y: u64| x <= y < x + n implies #[trigger] b2.q.may.contains((y, false)) by { assert(b.q.may.contains((y, false))); assert(free(b, y) || in_hole(hs, b.lay, y)); if free(b, y) { crate::eff_abi::lemma_full_sub(b.s0.mem.dom(), b2.s0.mem.dom(), y); } assert(free(b2, y) || in_hole(hs, b2.lay, y)); }
}

/// What `qb` may read of what `qa` may is no more alive, and has the same bytes while it is.
pub open spec fn flows(qa: Rho, qb: Rho) -> bool { forall|x: u64| #[trigger] qb.lv.contains(x) && qa.may.contains((x, false)) ==> qa.lv.contains(x) && qb.mem[x] == qa.mem[x] }

/// What `qa` may read and is none of the allocator's in `qa` is none in `qb`.
pub open spec fn lasts(qa: Rho, qb: Rho) -> bool { forall|x: u64| #[trigger] qa.lv.contains(x) && qa.may.contains((x, false)) ==> qb.lv.contains(x) }

/// And has the same bytes.
pub open spec fn keeps(qa: Rho, qb: Rho) -> bool { forall|x: u64| #[trigger] qa.lv.contains(x) && qa.may.contains((x, false)) ==> qb.lv.contains(x) && qb.mem[x] == qa.mem[x] }

/// What is in a place is there while its bytes stay as they are.
pub proof fn lemma_old_to(la: ISet<u64>, ma: Map<u64, u8>, lb: ISet<u64>, mb: Map<u64, u8>, at: u64, n: u8, x: u64)
    requires old_at(la, ma, at, n, x), forall|y: u64| at <= y < at + n && #[trigger] lb.contains(y) ==> la.contains(y) && mb[y] == ma[y],
    ensures old_at(lb, mb, at, n, x),
{
    if lv_at(lb, at, n as u64) {
        assert forall|y: u64| at <= y < at + n implies #[trigger] la.contains(y) by { assert(lb.contains(y)); }
        assert forall|k: int| 0 <= k < n implies mb[#[trigger] wrap(at + k)] == ma[wrap(at + k)] by { let y = wrap(at + k); assert(y == at + k); assert(lb.contains(y)); }
        crate::mem_run::lemma_le_same(mb, ma, at, n as nat);
    }
}

proof fn lemma_held_to(cs: Seq<Node>, r: Rho, e: Rd, q: Rho, c2: Seq<Node>, r2: Rho, e2: Rd, q2: Rho)
    requires rd_ok(cs, r, e, q), val(c2, r2, e2.t) == val(cs, r, e.t), e2.n <= e.n, e2.h <= e.h && e2.h <= e2.n, e2.h > 0 ==> lasts(q, q2),
    ensures held_ok(c2, r2, e2, q2),
{
    let at = val(cs, r, e.t);
    assert forall|y: u64| at <= y < at + e2.h implies #[trigger] q2.lv.contains(y) by { assert(q.lv.contains(y)); assert(q.may.contains((y, false))); }
}

/// One of a list that says only of what is held what it is, for a valuation that has the same bytes in what is held.
pub proof fn lemma_rd_kept(cs: Seq<Node>, r: Rho, e: Rd, q: Rho, c2: Seq<Node>, r2: Rho, e2: Rd, q2: Rho)
    requires
        rd_ok(cs, r, e, q), val(c2, r2, e2.t) == val(cs, r, e.t), e2.n <= e.n, may_at(q2.may, val(cs, r, e.t), e2.n, false), keeps(q, q2), e2.h <= e.h && e2.h <= e2.n,
        e2.w matches Some(o) ==> o.n <= e2.h && (e.w matches Some(p) && p.n == o.n && val(c2, r2, o.t) == val(cs, r, p.t)),
    ensures rd_ok(c2, r2, e2, q2),
{
    lemma_held_to(cs, r, e, q, c2, r2, e2, q2);
    if let Some(o) = e2.w {
        let at = val(cs, r, e.t);
        assert forall|y: u64| at <= y < at + o.n && #[trigger] q2.lv.contains(y) implies q.lv.contains(y) && q2.mem[y] == q.mem[y] by { assert(q.lv.contains(y)); assert(q.may.contains((y, false))); }
        lemma_old_to(q.lv, q.mem, q2.lv, q2.mem, at, o.n, val(c2, r2, o.t));
    }
}

/// One of a list, for a valuation that lets the run read it.
pub proof fn lemma_rd_to(cs: Seq<Node>, r: Rho, e: Rd, q: Rho, c2: Seq<Node>, r2: Rho, e2: Rd, q2: Rho)
    requires
        rd_ok(cs, r, e, q), val(c2, r2, e2.t) == val(cs, r, e.t), e2.n <= e.n, may_at(q2.may, val(cs, r, e.t), e2.n, false), e2.w is Some ==> flows(q, q2), e2.h <= e.h && e2.h <= e2.n, e2.h > 0 ==> lasts(q, q2),
        e2.w matches Some(o) ==> o.n <= e2.n && (e.w matches Some(p) && p.n == o.n && val(c2, r2, o.t) == val(cs, r, p.t)),
    ensures rd_ok(c2, r2, e2, q2),
{
    lemma_held_to(cs, r, e, q, c2, r2, e2, q2);
    if let Some(o) = e2.w {
        let at = val(cs, r, e.t);
        assert forall|y: u64| at <= y < at + o.n && #[trigger] q2.lv.contains(y) implies q.lv.contains(y) && q2.mem[y] == q.mem[y] by { assert(q.may.contains((y, false))); }
        lemma_old_to(q.lv, q.mem, q2.lv, q2.mem, at, o.n, val(c2, r2, o.t));
    }
}

/// The places of a cut, at the piece that begins there. `q2`: the cut's variables, as the check of the arrival had them; `q`: `b.q` with the writes made.
pub proof fn lemma_rds_next(t: Tab, we: We, f: nat, b: Bk, b2: Bk, cs: Seq<Node>, q2: Rho, es: Seq<Rd>, q: Rho)
    requires footing(t, we, f, b), footing(t, we, f, b2), one_act(b, b2), plain(cs), q2.vars == b2.q.vars, q.may == b.q.may, rds_ok(cs, q2, es, q), flows(q, b2.q), lasts(q, b2.q),
    ensures rds_ok(cs, b2.q, es, b2.q),
{
    assert forall|i: int| 0 <= i < es.len() implies rd_ok(cs, b2.q, #[trigger] es[i], b2.q) by {
        assert(rd_ok(cs, q2, es[i], q));
        lemma_plain(cs, q2, b2.q, es[i].t);
        if let Some(o) = es[i].w { lemma_plain(cs, q2, b2.q, o.t); }
        lemma_rd_next(t, we, f, b, b2, val(cs, q2, es[i].t), es[i].n);
        lemma_rd_to(cs, q2, es[i], q, cs, b2.q, es[i], b2.q);
    }
}

} // verus!
