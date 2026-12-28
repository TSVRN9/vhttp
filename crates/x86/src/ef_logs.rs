//! **The two write logs at the end of a piece** (docs/x86/calls.md §2.4): `ef_cut::logs` decided. Both say what they make of the memory of the last cut. If they are the same list,
//! there is nothing to do; else every place that one of them writes is read from both (`tv_log::log_read`), and what no write meets is as it was. The machine's writes to
//! the area lent for the result drop out first, where the two may differ.
#[cfg(verus_keep_ghost)]
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
use crate::ef_join::*;
use crate::ef_same::{same_val, NEST};
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, put_bytes, wrap, MState};
use crate::tv_log::log_read;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::tv_mem::{Rg, Wr};
use crate::tv_ret::x_off;
use crate::tv_sym::*;
use crate::tv_term::*;
use crate::tv_words::offset;
#[cfg(verus_keep_ghost)]
use crate::ef_bare::*;
use vstd::prelude::*;

verus! {

/// The write `w` meets byte `x`.
pub open spec fn hits(ns: Seq<Node>, q: Rho, w: Wr, x: u64) -> bool { exists|j: int| 0 <= j < w.n && x == #[trigger] wrap(val(ns, q, w.at) + j) }

proof fn lemma_put_off(m: Map<u64, u8>, a: u64, n: nat, v: nat, x: u64)
    requires forall|j: int| 0 <= j < n ==> x != #[trigger] wrap(a + j),
    ensures put_bytes(m, a, n, v)[x] == m[x],
    decreases n,
{
    if n > 0 {
        assert(wrap(a + 0) == a);
        assert forall|j: int| 0 <= j < n - 1 implies x != #[trigger] wrap(wrap(a + 1) + j) by { assert(wrap(wrap(a + 1) + j) == wrap(a + (j + 1))); }
        lemma_put_off(m.insert(a, (v % 0x100) as u8), wrap(a + 1), (n - 1) as nat, v / 0x100, x);
    }
}

/// A byte that no write meets is that of the last cut.
proof fn lemma_unhit(ns: Seq<Node>, q: Rho, log: Seq<Wr>, x: u64)
    requires forall|k: int| 0 <= k < log.len() ==> !hits(ns, q, #[trigger] log[k], x),
    ensures lmem(ns, q, log)[x] == q.mem[x],
    decreases log.len(),
{
    if log.len() > 0 {
        let w = log.last();
        assert(!hits(ns, q, log[log.len() - 1], x));
        assert forall|k: int| 0 <= k < log.drop_last().len() implies !hits(ns, q, #[trigger] log.drop_last()[k], x) by { assert(!hits(ns, q, log[k], x)); }
        lemma_unhit(ns, q, log.drop_last(), x);
        lemma_put_off(lmem(ns, q, log.drop_last()), val(ns, q, w.at), w.n as nat, val(ns, q, w.t) as nat, x);
    }
}

/// One more write.
proof fn lemma_one(ns: Seq<Node>, q: Rho, log: Seq<Wr>, w: Wr)
    ensures lmem(ns, q, log.push(w)) == put_bytes(lmem(ns, q, log), val(ns, q, w.at), w.n as nat, val(ns, q, w.t) as nat),
{
    assert(log.push(w).drop_last() =~= log);
}

proof fn lemma_put_like(m: Map<u64, u8>, m2: Map<u64, u8>, a: u64, n: nat, v: nat, x: u64)
    requires m[x] == m2[x], m.dom().contains(x) == m2.dom().contains(x),
    ensures put_bytes(m, a, n, v)[x] == put_bytes(m2, a, n, v)[x], put_bytes(m, a, n, v).dom().contains(x) == put_bytes(m2, a, n, v).dom().contains(x),
    decreases n,
{
    if n > 0 { lemma_put_like(m.insert(a, (v % 0x100) as u8), m2.insert(a, (v % 0x100) as u8), wrap(a + 1), (n - 1) as nat, v / 0x100, x); }
}

// ---- the area lent ----

pub open spec fn in_but(q: Rho, but: Option<u64>, x: u64) -> bool { but matches Some(n) && q.vars[V_GPR + 7] <= x < q.vars[V_GPR + 7] + n }

/// What the checks here range over.
pub open spec fn lit(q: Rho, but: Option<u64>) -> bool {
    q.vars.len() >= V_CUT && no_x(q.gs) && (exists|lay: Layout, s0: MState| #[trigger] pin(q, lay, s0)) && (but matches Some(n) ==> q.vars[V_GPR + 7] + n <= u64::MAX)
}

pub open spec fn like_at(m1: Map<u64, u8>, m2: Map<u64, u8>, x: u64) -> bool { m1[x] == m2[x] && m1.dom().contains(x) == m2.dom().contains(x) }

/// `l2` leaves the memory that `l1` leaves but in the area.
#[verifier::opaque]
pub open spec fn off_area(ns: Seq<Node>, fs: Seq<Fact>, l1: Seq<Wr>, l2: Seq<Wr>, but: Option<u64>) -> bool {
    forall|q: Rho, x: u64| lit(q, but) && #[trigger] facts_ok(ns, q, fs) && !in_but(q, but, x) ==> #[trigger] like_at(lmem(ns, q, l1), lmem(ns, q, l2), x)
}

proof fn lemma_wrap_on(a: u64, j: int)
    requires 0 <= j,
    ensures wrap(wrap(a + 1) + j) == wrap(a + (j + 1)), wrap(a + 0) == a,
{
}

proof fn lemma_dom_off(m: Map<u64, u8>, a: u64, n: nat, v: nat, x: u64)
    requires forall|j: int| 0 <= j < n ==> x != #[trigger] wrap(a + j),
    ensures put_bytes(m, a, n, v).dom().contains(x) == m.dom().contains(x),
    decreases n,
{
    hide(wrap);
    if n > 0 {
        lemma_wrap_on(a, 0);
        assert forall|j: int| 0 <= j < n - 1 implies x != #[trigger] wrap(wrap(a + 1) + j) by { lemma_wrap_on(a, j); }
        lemma_dom_off(m.insert(a, (v % 0x100) as u8), wrap(a + 1), (n - 1) as nat, v / 0x100, x);
    }
}

/// The write `w` is in the area, `c` bytes from its start.
pub open spec fn in_area(ns: Seq<Node>, but: Option<u64>, w: Wr, c: u64) -> bool {
    but matches Some(n) && c + w.n <= n && forall|q: Rho| #[trigger] at_rdi(ns, q, w.at, c)
}

pub open spec fn at_rdi(ns: Seq<Node>, q: Rho, at: usize, c: u64) -> bool { q.vars.len() >= V_CUT ==> val(ns, q, at) == wrap(q.vars[V_GPR + 7] + c) }

proof fn lemma_apart(rdi: u64, n: u64, at: u64, c: u64, k: u8, x: u64)
    requires at == wrap(rdi + c), c + k <= n, rdi + n <= u64::MAX, !(rdi <= x < rdi + n),
    ensures forall|j: int| 0 <= j < k ==> x != #[trigger] wrap(at + j),
{
    assert(at == rdi + c);
    assert forall|j: int| 0 <= j < k implies x != #[trigger] wrap(at + j) by { assert(wrap(at + j) == rdi + c + j); }
}

/// A write to the area, at one byte outside it.
proof fn lemma_area_drop(ns: Seq<Node>, q: Rho, l: Seq<Wr>, m2: Map<u64, u8>, n: u64, w: Wr, c: u64, x: u64)
    requires like_at(lmem(ns, q, l), m2, x), in_area(ns, Some(n), w, c), q.vars.len() >= V_CUT, q.vars[V_GPR + 7] + n <= u64::MAX, !in_but(q, Some(n), x),
    ensures like_at(lmem(ns, q, l.push(w)), m2, x),
{
    let (m1, at, t) = (lmem(ns, q, l), val(ns, q, w.at), val(ns, q, w.t) as nat);
    lemma_one(ns, q, l, w);
    assert(at_rdi(ns, q, w.at, c));
    lemma_apart(q.vars[V_GPR + 7], n, at, c, w.n, x);
    lemma_put_off(m1, at, w.n as nat, t, x);
    lemma_dom_off(m1, at, w.n as nat, t, x);
}

proof fn lemma_area_keep(ns: Seq<Node>, q: Rho, l: Seq<Wr>, r: Seq<Wr>, w: Wr, x: u64)
    requires like_at(lmem(ns, q, l), lmem(ns, q, r), x),
    ensures like_at(lmem(ns, q, l.push(w)), lmem(ns, q, r.push(w)), x),
{
    lemma_one(ns, q, l, w);
    lemma_one(ns, q, r, w);
    lemma_put_like(lmem(ns, q, l), lmem(ns, q, r), val(ns, q, w.at), w.n as nat, val(ns, q, w.t) as nat, x);
}

/// One more write, dropped or not.
proof fn lemma_area_step(ns: Seq<Node>, fs: Seq<Fact>, l: Seq<Wr>, r: Seq<Wr>, but: Option<u64>, w: Wr, drop: bool, c: u64)
    requires off_area(ns, fs, l, r, but), drop ==> in_area(ns, but, w, c),
    ensures off_area(ns, fs, l.push(w), if drop { r } else { r.push(w) }, but),
{
    let r2 = if drop { r } else { r.push(w) };
    assert forall|q: Rho, x: u64| lit(q, but) && #[trigger] facts_ok(ns, q, fs) && !in_but(q, but, x) implies #[trigger] like_at(lmem(ns, q, l.push(w)), lmem(ns, q, r2), x) by {
        assert(like_at(lmem(ns, q, l), lmem(ns, q, r), x)) by { reveal(off_area); }
        if drop { lemma_area_drop(ns, q, l, lmem(ns, q, r), but->Some_0, w, c, x); } else { lemma_area_keep(ns, q, l, r, w, x); }
    }
    reveal(off_area);
}

/// The machine's writes but those to the area.
pub fn no_area(a: &mut Arena, Ghost(fs): Ghost<Seq<Fact>>, log: &Vec<Wr>, but: Option<u64>) -> (r: Vec<Wr>)
    requires old(a).wf(), log_in(old(a).ns@, log@),
    ensures final(a).wf(), ext(*old(a), *final(a)), log_in(old(a).ns@, r@), off_area(old(a).ns@, fs, log@, r@, but),
{
    let ghost a0 = *a;
    let d = intern(a, Node::Var(V_GPR + 7));
    let mut r: Vec<Wr> = Vec::new();
    let mut k: usize = 0;
    proof { reveal(off_area); assert(log@.take(0) =~= r@); }
    while k < log.len()
        invariant
            k <= log@.len(), a0 == *old(a), a.wf(), ext(a0, *a), a0.wf(), a.has(d), a.ns@[d as int] == Node::Var((V_GPR + 7) as usize), log_in(a0.ns@, log@), log_in(a0.ns@, r@), off_area(a0.ns@, fs, log@.take(k as int), r@, but),
        decreases log@.len() - k,
    {
        let w = log[k];
        let ghost r0 = r@;
        proof { assert(wr_in(a0.ns@, log@[k as int])); assert(log@.take(k + 1) =~= log@.take(k as int).push(w)); }
        let ghost mut cc: u64 = 0;
        let drop = match but { Some(n) => match x_off(a, w.at, d) { Some(c) => { proof { cc = c; } c <= n && w.n as u64 <= n - c }, None => false }, None => false };
        if !drop { r.push(w); }
        proof {
            if drop {
                assert forall|q: Rho| #[trigger] at_rdi(a0.ns@, q, w.at, cc) by { lemma_ext_val(a0, *a, q, w.at); assert(val(a.ns@, q, w.at) == wrap(val(a.ns@, q, d) + cc)); }
                assert(in_area(a0.ns@, but, w, cc));
            }
            lemma_area_step(a0.ns@, fs, log@.take(k as int), r0, but, w, drop, cc);
        }
        k += 1;
    }
    proof { assert(log@.take(k as int) =~= log@); }
    r
}

// ---- the same list ----

pub open spec fn same_wr(ns: Seq<Node>, q: Rho, x: Wr, y: Wr) -> bool { x.n == y.n && val(ns, q, x.at) == val(ns, q, y.at) && val(ns, q, x.t) == val(ns, q, y.t) }

proof fn lemma_same_list(ns: Seq<Node>, q: Rho, l1: Seq<Wr>, l2: Seq<Wr>)
    requires l1.len() == l2.len(), forall|k: int| 0 <= k < l1.len() ==> same_wr(ns, q, #[trigger] l1[k], l2[k]),
    ensures lmem(ns, q, l1) == lmem(ns, q, l2),
    decreases l1.len(),
{
    if l1.len() > 0 {
        assert(same_wr(ns, q, l1[l1.len() - 1], l2[l1.len() - 1]));
        assert forall|k: int| 0 <= k < l1.drop_last().len() implies same_wr(ns, q, #[trigger] l1.drop_last()[k], l2.drop_last()[k]) by { assert(same_wr(ns, q, l1[k], l2[k])); }
        lemma_same_list(ns, q, l1.drop_last(), l2.drop_last());
    }
}

/// The lists are the same, write by write.
fn same_list(a: &mut Arena, fs: &Vec<Fact>, l1: &Vec<Wr>, l2: &Vec<Wr>) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), log_in(old(a).ns@, l1@), log_in(old(a).ns@, l2@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> lmem(old(a).ns@, q, l1@) == lmem(old(a).ns@, q, l2@),
{
    if l1.len() != l2.len() { return false; }
    let mut k: usize = 0;
    while k < l1.len()
        invariant
            k <= l1@.len(), l1@.len() == l2@.len(), a.wf(), a.ns@ == old(a).ns@, facts_in(a.ns@, fs@), log_in(a.ns@, l1@), log_in(a.ns@, l2@),
            forall|q: Rho, i: int| #[trigger] facts_ok(a.ns@, q, fs@) && 0 <= i < k ==> same_wr(a.ns@, q, #[trigger] l1@[i], l2@[i]),
        decreases l1@.len() - k,
    {
        proof { assert(wr_in(a.ns@, l1@[k as int]) && wr_in(a.ns@, l2@[k as int])); }
        if l1[k].n != l2[k].n || !one_val(a, fs, l1[k].at, l2[k].at) || !same_val(a, fs, l1[k].t, l2[k].t, NEST) { return false; }
        k += 1;
    }
    proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies lmem(a.ns@, q, l1@) == lmem(a.ns@, q, l2@) by { lemma_same_list(a.ns@, q, l1@, l2@); } }
    true
}

// ---- place by place ----

/// The `n` bytes at `at` are the same after both.
#[verifier::opaque]
pub open spec fn agree(ns: Seq<Node>, fs: Seq<Fact>, l1: Seq<Wr>, l2: Seq<Wr>, but: Option<u64>, at: usize, o: int, n: int) -> bool {
    forall|q: Rho, j: int| lit(q, but) && #[trigger] facts_ok(ns, q, fs) && o <= j < o + n ==> lmem(ns, q, l1)[#[trigger] wrap(val(ns, q, at) + j)] == lmem(ns, q, l2)[wrap(val(ns, q, at) + j)]
}

proof fn lemma_split(ns: Seq<Node>, fs: Seq<Fact>, l1: Seq<Wr>, l2: Seq<Wr>, but: Option<u64>, at: usize, o: int, n: int, k: int)
    requires agree(ns, fs, l1, l2, but, at, o, k), agree(ns, fs, l1, l2, but, at, o + k, n - k),
    ensures agree(ns, fs, l1, l2, but, at, o, n),
{
    reveal(agree);
}

/// One read of both, under one valuation.
proof fn lemma_read_at(m1: Map<u64, u8>, m2: Map<u64, u8>, v: u64, at: u64, o: u64, n: u8, j: int)
    requires n_ok(n), le_bytes(m1, v, n as nat) == le_bytes(m2, v, n as nat), v == wrap(at + o), o <= j < o + n,
    ensures m1[wrap(at + j)] == m2[wrap(at + j)],
{
    lemma_byte_at(m1, m2, v, n as nat, j - o);
    lemma_wrap_off(at, o, j - o);
}

proof fn lemma_byte_at(m1: Map<u64, u8>, m2: Map<u64, u8>, v: u64, n: nat, k: int)
    requires le_bytes(m1, v, n) == le_bytes(m2, v, n), 0 <= k < n,
    ensures m1[wrap(v + k)] == m2[wrap(v + k)],
    decreases n,
{
    assert(m1[v] == m2[v] && le_bytes(m1, wrap(v + 1), (n - 1) as nat) == le_bytes(m2, wrap(v + 1), (n - 1) as nat));
    if k > 0 { lemma_byte_at(m1, m2, wrap(v + 1), (n - 1) as nat, k - 1); lemma_wrap_off(v, 1, k - 1); } else { crate::tv_step_rg::lemma_wrap_id(v); }
}

proof fn lemma_wrap_off(at: u64, o: u64, k: int)
    requires 0 <= k,
    ensures wrap(wrap(at + o) + k) == wrap(at + (o + k)), wrap(wrap(at + o) + k) == wrap(at + o + k),
{
}

/// `x` is what the `n` bytes at `p` are after `log`.
#[verifier::opaque]
pub open spec fn reads(n0: Seq<Node>, fs: Seq<Fact>, log: Seq<Wr>, p: usize, n: u8, n1: Seq<Node>, x: usize) -> bool {
    forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(n0, q, p)] pin(q, lay, s0) && no_x(q.gs) && facts_ok(n0, q, fs) ==> le_bytes(lmem(n0, q, log), val(n0, q, p), n as nat) == val(n1, q, x)
}

pub fn read(a: &mut Arena, fs: &Vec<Fact>, log: &Vec<Wr>, at: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(at), facts_in(old(a).ns@, fs@), n_ok(n), log_in(old(a).ns@, log@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(t) ==> final(a).has(t) && reads(old(a).ns@, fs@, log@, at, n, final(a).ns@, t),
{
    let ghost a0 = *a;
    let r = crate::ef_bare::log_bare(a, fs, log, at, n);
    proof { reveal(reads); }
    if r.is_some() { return r; }
    let ghost a1 = *a;
    proof { crate::tv_mem::lemma_lmem_ext(a0, a1, rho0(), log@); }
    let r = crate::ef_hit::hit(a, log, at, n);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a1.ns@, q, at) == val(a0.ns@, q, at) && lmem(a1.ns@, q, log@) == lmem(a0.ns@, q, log@) by { lemma_ext_val(a0, a1, q, at); crate::tv_mem::lemma_lmem_ext(a0, a1, q, log@); }
        if let Some(t) = r {
            assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a0.ns@, q, at)] pin(q, lay, s0) && no_x(q.gs) && facts_ok(a0.ns@, q, fs@)
                implies le_bytes(lmem(a0.ns@, q, log@), val(a0.ns@, q, at), n as nat) == val(a.ns@, q, t) by { assert(val(a1.ns@, q, at) == val(a0.ns@, q, at)); }
        }
    }
    r
}

proof fn lemma_read(a0: Arena, a1: Arena, a2: Arena, a3: Arena, fs: Seq<Fact>, l1: Seq<Wr>, l2: Seq<Wr>, but: Option<u64>, at: usize, o: u64, n: u8, p: usize, x: usize, y: usize)
    requires
        ext(a0, a1), ext(a1, a2), ext(a2, a3), n_ok(n), at < a0.ns@.len(), p < a1.ns@.len(), x < a2.ns@.len(), facts_in(a0.ns@, fs), log_in(a0.ns@, l1), log_in(a0.ns@, l2),
        forall|q: Rho| #[trigger] val(a1.ns@, q, p) == wrap(val(a0.ns@, q, at) + o), reads(a1.ns@, fs, l1, p, n, a2.ns@, x), reads(a2.ns@, fs, l2, p, n, a3.ns@, y),
        forall|q: Rho| #[trigger] facts_ok(a3.ns@, q, fs) ==> val(a3.ns@, q, x) == val(a3.ns@, q, y),
    ensures agree(a0.ns@, fs, l1, l2, but, at, o as int, n as int),
{
    lemma_ext_trans(a0, a1, a2);
    lemma_ext_trans(a0, a2, a3);
    crate::tv_cut::lemma_facts_ext(a0, a1, fs);
    crate::tv_cut::lemma_facts_ext(a0, a2, fs);
    crate::tv_cut::lemma_facts_ext(a0, a3, fs);
    assert forall|q: Rho, j: int| lit(q, but) && #[trigger] facts_ok(a0.ns@, q, fs) && o <= j < o + n implies lmem(a0.ns@, q, l1)[#[trigger] wrap(val(a0.ns@, q, at) + j)] == lmem(a0.ns@, q, l2)[wrap(val(a0.ns@, q, at) + j)] by {
        let (lay, s0) = choose|lay: Layout, s0: MState| #[trigger] pin(q, lay, s0);
        lemma_lmem_ext(a0, a1, q, l1);
        lemma_lmem_ext(a0, a2, q, l2);
        lemma_ext_val(a1, a2, q, p);
        lemma_ext_val(a2, a3, q, x);
        let v = val(a1.ns@, q, p);
        assert(facts_ok(a1.ns@, q, fs) && facts_ok(a2.ns@, q, fs) && facts_ok(a3.ns@, q, fs));
        assert(le_bytes(lmem(a1.ns@, q, l1), val(a1.ns@, q, p), n as nat) == val(a2.ns@, q, x)) by { reveal(reads); }
        assert(le_bytes(lmem(a2.ns@, q, l2), val(a2.ns@, q, p), n as nat) == val(a3.ns@, q, y)) by { reveal(reads); }
        lemma_read_at(lmem(a0.ns@, q, l1), lmem(a0.ns@, q, l2), v, val(a0.ns@, q, at), o, n, j);
    }
    reveal(agree);
}

/// Reads the `n` bytes at `o` from `at` from both, and where that says nothing each half.
fn agree_x(a: &mut Arena, fs: &Vec<Fact>, l1: &Vec<Wr>, l2: &Vec<Wr>, Ghost(but): Ghost<Option<u64>>, at: usize, o: u64, n: u8) -> (r: bool)
    requires old(a).wf(), old(a).has(at), facts_in(old(a).ns@, fs@), n_ok(n), o + n <= 8, log_in(old(a).ns@, l1@), log_in(old(a).ns@, l2@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> agree(old(a).ns@, fs@, l1@, l2@, but, at, o as int, n as int),
    decreases n,
{
    let ghost a0 = *a;
    let p = offset(a, at, o);
    let ghost a1 = *a;
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, fs@); lemma_lmem_ext(a0, a1, rho0(), l1@); lemma_lmem_ext(a0, a1, rho0(), l2@); }
    let x = read(a, fs, l1, p, n);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); crate::tv_cut::lemma_facts_ext(a0, a2, fs@); lemma_lmem_ext(a0, a2, rho0(), l2@); }
    let y = read(a, fs, l2, p, n);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); crate::tv_cut::lemma_facts_ext(a0, a3, fs@); }
    if let (Some(x), Some(y)) = (x, y) {
        proof { lemma_ext(a2, a3); }
        if same_val(a, fs, x, y, NEST) {
            proof { lemma_read(a0, a1, a2, a3, fs@, l1@, l2@, but, at, o, n, p, x, y); }
            return true;
        }
    }
    if n == 1 { return false; }
    let h = n / 2;
    proof { lemma_ext(a0, a3); lemma_lmem_ext(a0, a3, rho0(), l1@); lemma_lmem_ext(a0, a3, rho0(), l2@); }
    if !agree_x(a, fs, l1, l2, Ghost(but), at, o, h) { proof { lemma_ext_trans(a0, a3, *a); } return false; }
    let ghost a4 = *a;
    proof { lemma_ext_trans(a0, a3, a4); lemma_ext(a0, a4); crate::tv_cut::lemma_facts_ext(a0, a4, fs@); lemma_lmem_ext(a0, a4, rho0(), l1@); lemma_lmem_ext(a0, a4, rho0(), l2@); }
    let r = agree_x(a, fs, l1, l2, Ghost(but), at, o + h as u64, h);
    proof {
        lemma_ext_trans(a0, a4, *a);
        if r {
            lemma_agree_back(a0, a3, fs@, l1@, l2@, but, at, o as int, h as int);
            lemma_agree_back(a0, a4, fs@, l1@, l2@, but, at, o + h, h as int);
            lemma_split(a0.ns@, fs@, l1@, l2@, but, at, o as int, n as int, h as int);
        }
    }
    r
}

proof fn lemma_agree_back(a: Arena, b: Arena, fs: Seq<Fact>, l1: Seq<Wr>, l2: Seq<Wr>, but: Option<u64>, at: usize, o: int, n: int)
    requires ext(a, b), a.has(at), facts_in(a.ns@, fs), log_in(a.ns@, l1), log_in(a.ns@, l2), agree(b.ns@, fs, l1, l2, but, at, o, n),
    ensures agree(a.ns@, fs, l1, l2, but, at, o, n),
{
    reveal(agree);
    crate::tv_cut::lemma_facts_ext(a, b, fs);
    assert forall|q: Rho, j: int| lit(q, but) && #[trigger] facts_ok(a.ns@, q, fs) && o <= j < o + n implies lmem(a.ns@, q, l1)[#[trigger] wrap(val(a.ns@, q, at) + j)] == lmem(a.ns@, q, l2)[wrap(val(a.ns@, q, at) + j)] by {
        lemma_lmem_ext(a, b, q, l1);
        lemma_lmem_ext(a, b, q, l2);
        lemma_ext_val(a, b, q, at);
        assert(facts_ok(b.ns@, q, fs));
        assert(lmem(b.ns@, q, l1)[wrap(val(b.ns@, q, at) + j)] == lmem(b.ns@, q, l2)[wrap(val(b.ns@, q, at) + j)]);
    }
}

pub open spec fn all_agree(ns: Seq<Node>, fs: Seq<Fact>, l1: Seq<Wr>, l2: Seq<Wr>, but: Option<u64>, ws: Seq<Wr>, k: int) -> bool {
    forall|i: int| 0 <= i < k ==> agree(ns, fs, l1, l2, but, (#[trigger] ws[i]).at, 0, ws[i].n as int)
}

/// The logs are the same at the place if those without the writes elsewhere (`l1`, `l2`), and without the last `k`, are.
proof fn lemma_agree_far(ns: Seq<Node>, fs: Seq<Fact>, m: Seq<Wr>, st: Seq<Wr>, l1: Seq<Wr>, l2: Seq<Wr>, k: int, but: Option<u64>, at: usize, n: u8)
    requires
        crate::ef_apart::like_far(ns, fs, m, l1, at, n), crate::ef_apart::like_far(ns, fs, st, l2, at, n), k >= 0, forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> ends_as(ns, q, l1, l2, k),
        agree(ns, fs, l1.take(l1.len() - k), l2.take(l2.len() - k), but, at, 0, n as int),
    ensures agree(ns, fs, m, st, but, at, 0, n as int),
{
    reveal(agree);
    assert forall|q: Rho, j: int| lit(q, but) && #[trigger] facts_ok(ns, q, fs) && 0 <= j < 0 + n implies lmem(ns, q, m)[#[trigger] wrap(val(ns, q, at) + j)] == lmem(ns, q, st)[wrap(val(ns, q, at) + j)] by {
        let x = wrap(val(ns, q, at) + j);
        assert(lmem(ns, q, l1.take(l1.len() - k))[x] == lmem(ns, q, l2.take(l2.len() - k))[x]);
        lemma_ends(ns, q, l1, l2, k, x);
    }
}

fn all_but_far(a: &Arena, fs: &Vec<Fact>, log: &Vec<Wr>, at: usize, n: u8) -> (r: Vec<Wr>)
    requires a.wf(), a.has(at), facts_in(a.ns@, fs@), log_in(a.ns@, log@),
    ensures log_in(a.ns@, r@), crate::ef_apart::like_far(a.ns@, fs@, log@, r@, at, n),
{
    match crate::ef_apart::far_log(a, fs, log, at, n) { Some(l) => l, None => { let r = head(log, log.len()); proof { assert(r@ =~= log@); } r } }
}

/// The `n` bytes at `at` read from both without the writes that are elsewhere, and then without those that both end with: a write to a place that may be this one, as through another
/// `&mut`, does the same to both.
fn agree_far(a: &mut Arena, fs: &Vec<Fact>, l1: &Vec<Wr>, l2: &Vec<Wr>, Ghost(but): Ghost<Option<u64>>, at: usize, n: u8) -> (r: bool)
    requires old(a).wf(), old(a).has(at), facts_in(old(a).ns@, fs@), n_ok(n), log_in(old(a).ns@, l1@), log_in(old(a).ns@, l2@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> agree(old(a).ns@, fs@, l1@, l2@, but, at, 0, n as int),
{
    let ghost a0 = *a;
    let (m, s) = (all_but_far(a, fs, l1, at, n), all_but_far(a, fs, l2, at, n));
    let k = ends(a, fs, &m, &s);
    if k == 0 { proof { lemma_ext(a0, *a); } return false; }
    let (m1, s1) = (head(&m, m.len() - k), head(&s, s.len() - k));
    proof {
        assert forall|i: int| 0 <= i < m1@.len() implies wr_in(a.ns@, #[trigger] m1@[i]) by { assert(wr_in(a.ns@, m@[i])); }
        assert forall|i: int| 0 <= i < s1@.len() implies wr_in(a.ns@, #[trigger] s1@[i]) by { assert(wr_in(a.ns@, s@[i])); }
    }
    let r = agree_x(a, fs, &m1, &s1, Ghost(but), at, 0, n);
    proof { if r { lemma_agree_far(a0.ns@, fs@, l1@, l2@, m@, s@, k as int, but, at, n); } }
    r
}

/// Every place that a write of `ws` meets.
fn each(a: &mut Arena, fs: &Vec<Fact>, l1: &Vec<Wr>, l2: &Vec<Wr>, Ghost(but): Ghost<Option<u64>>, ws: &Vec<Wr>) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), log_in(old(a).ns@, l1@), log_in(old(a).ns@, l2@), log_in(old(a).ns@, ws@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> all_agree(old(a).ns@, fs@, l1@, l2@, but, ws@, ws@.len() as int),
{
    let ghost a0 = *a;
    let mut k: usize = 0;
    let mut far = false;
    while k < ws.len()
        invariant
            k <= ws@.len(), a0 == *old(a), a.wf(), a0.wf(), ext(a0, *a), facts_in(a0.ns@, fs@), log_in(a0.ns@, l1@), log_in(a0.ns@, l2@), log_in(a0.ns@, ws@),
            all_agree(a0.ns@, fs@, l1@, l2@, but, ws@, k as int),
        decreases ws@.len() - k,
    {
        let ghost a1 = *a;
        proof { assert(wr_in(a0.ns@, ws@[k as int])); crate::tv_cut::lemma_facts_ext(a0, a1, fs@); lemma_lmem_ext(a0, a1, rho0(), l1@); lemma_lmem_ext(a0, a1, rho0(), l2@); }
        let n1 = a.ns.len();
        // (by the way that did for the last)
        let mut ok = if far { agree_far(a, fs, l1, l2, Ghost(but), ws[k].at, ws[k].n) } else { agree_x(a, fs, l1, l2, Ghost(but), ws[k].at, 0, ws[k].n) };
        if !ok {
            crate::tv_case::back_to(a, n1, Ghost(a1));
            far = !far;
            ok = if far { agree_far(a, fs, l1, l2, Ghost(but), ws[k].at, ws[k].n) } else { agree_x(a, fs, l1, l2, Ghost(but), ws[k].at, 0, ws[k].n) };
        }
        proof { lemma_ext_trans(a0, a1, *a); }
        if !ok { return false; }
        proof { lemma_agree_back(a0, a1, fs@, l1@, l2@, but, ws@[k as int].at, 0, ws@[k as int].n as int); }
        k += 1;
    }
    true
}

proof fn lemma_all(ns: Seq<Node>, fs: Seq<Fact>, l1: Seq<Wr>, l2: Seq<Wr>, but: Option<u64>, q: Rho, x: u64)
    requires all_agree(ns, fs, l1, l2, but, l1, l1.len() as int), all_agree(ns, fs, l1, l2, but, l2, l2.len() as int), lit(q, but), facts_ok(ns, q, fs),
    ensures lmem(ns, q, l1)[x] == lmem(ns, q, l2)[x],
{
    reveal(agree);
    if exists|k: int| 0 <= k < l1.len() && hits(ns, q, #[trigger] l1[k], x) {
        let k = choose|k: int| 0 <= k < l1.len() && hits(ns, q, #[trigger] l1[k], x);
        assert(agree(ns, fs, l1, l2, but, l1[k].at, 0, l1[k].n as int));
    } else if exists|k: int| 0 <= k < l2.len() && hits(ns, q, #[trigger] l2[k], x) {
        let k = choose|k: int| 0 <= k < l2.len() && hits(ns, q, #[trigger] l2[k], x);
        assert(agree(ns, fs, l1, l2, but, l2[k].at, 0, l2[k].n as int));
    } else { lemma_unhit(ns, q, l1, x); lemma_unhit(ns, q, l2, x); }
}

/// The comparison of the rest gives that of the logs.
proof fn lemma_logs(a0: Arena, a1: Arena, a2: Arena, fs: Seq<Fact>, m: Seq<Wr>, l1: Seq<Wr>, st: Seq<Wr>, but: Option<u64>)
    requires
        ext(a0, a1), ext(a1, a2), log_in(a0.ns@, l1), log_in(a0.ns@, st), facts_in(a0.ns@, fs), off_area(a0.ns@, fs, m, l1, but),
        all_agree(a1.ns@, fs, l1, st, but, l1, l1.len() as int), all_agree(a2.ns@, fs, l1, st, but, st, st.len() as int),
    ensures forall|q: Rho| lit(q, but) && #[trigger] facts_ok(a0.ns@, q, fs) ==> logs(a0.ns@, q, m, st, but),
{
    assert forall|q: Rho| lit(q, but) && #[trigger] facts_ok(a0.ns@, q, fs) implies logs(a0.ns@, q, m, st, but) by {
        assert forall|x: u64| !in_but(q, but, x) implies #[trigger] lmem(a0.ns@, q, m)[x] == lmem(a0.ns@, q, st)[x] by {
            assert(like_at(lmem(a0.ns@, q, m), lmem(a0.ns@, q, l1), x)) by { reveal(off_area); }
            lemma_all_at(a0, a1, a2, fs, l1, st, but, q, x);
        }
    }
}

proof fn lemma_logs_list(a0: Arena, a1: Arena, fs: Seq<Fact>, m: Seq<Wr>, l1: Seq<Wr>, st: Seq<Wr>, but: Option<u64>)
    requires
        ext(a0, a1), log_in(a0.ns@, l1), log_in(a0.ns@, st), facts_in(a0.ns@, fs), off_area(a0.ns@, fs, m, l1, but),
        forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, fs) ==> lmem(a1.ns@, q, l1) == lmem(a1.ns@, q, st),
    ensures forall|q: Rho| lit(q, but) && #[trigger] facts_ok(a0.ns@, q, fs) ==> logs(a0.ns@, q, m, st, but),
{
    crate::tv_cut::lemma_facts_ext(a0, a1, fs);
    assert forall|q: Rho| lit(q, but) && #[trigger] facts_ok(a0.ns@, q, fs) implies logs(a0.ns@, q, m, st, but) by {
        assert(facts_ok(a1.ns@, q, fs));
        lemma_lmem_ext(a0, a1, q, l1);
        lemma_lmem_ext(a0, a1, q, st);
        assert forall|x: u64| !in_but(q, but, x) implies #[trigger] lmem(a0.ns@, q, m)[x] == lmem(a0.ns@, q, st)[x] by {
            assert(like_at(lmem(a0.ns@, q, m), lmem(a0.ns@, q, l1), x)) by { reveal(off_area); }
        }
    }
}

/// **The machine's writes leave what MIR's leave**, but in the area.
fn by_place(a: &mut Arena, fs: &Vec<Fact>, m: &Vec<Wr>, st: &Vec<Wr>, but: Option<u64>) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), log_in(old(a).ns@, m@), log_in(old(a).ns@, st@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> forall|q: Rho| lit(q, but) && #[trigger] facts_ok(old(a).ns@, q, fs@) ==> logs(old(a).ns@, q, m@, st@, but),
{
    let ghost a0 = *a;
    proof { }
    let l1 = no_area(a, Ghost(fs@), m, but);
    let ghost a1 = *a;
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, fs@); lemma_lmem_ext(a0, a1, rho0(), l1@); lemma_lmem_ext(a0, a1, rho0(), st@); }
    if same_list(a, fs, &l1, st) {
        proof { lemma_logs_list(a0, a1, fs@, m@, l1@, st@, but); }
        return true;
    }
    if !each(a, fs, &l1, st, Ghost(but), &l1) { proof { lemma_ext_trans(a0, a1, *a); } return false; }
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); crate::tv_cut::lemma_facts_ext(a0, a2, fs@); lemma_lmem_ext(a0, a2, rho0(), l1@); lemma_lmem_ext(a0, a2, rho0(), st@); }
    let r = each(a, fs, &l1, st, Ghost(but), st);
    proof {
        lemma_ext_trans(a0, a2, *a);
        if r { lemma_logs(a0, a1, a2, fs@, m@, l1@, st@, but); }
    }
    r
}

// ---- the writes that both end with ----

proof fn lemma_put_val(m: Map<u64, u8>, m2: Map<u64, u8>, a: u64, n: nat, v: nat, x: u64)
    requires m[x] == m2[x],
    ensures put_bytes(m, a, n, v)[x] == put_bytes(m2, a, n, v)[x],
    decreases n,
{
    if n > 0 { lemma_put_val(m.insert(a, (v % 0x100) as u8), m2.insert(a, (v % 0x100) as u8), wrap(a + 1), (n - 1) as nat, v / 0x100, x); }
}

/// The last `k` writes of the one are those of the other.
pub open spec fn ends_as(ns: Seq<Node>, q: Rho, m: Seq<Wr>, st: Seq<Wr>, k: int) -> bool {
    k <= m.len() && k <= st.len() && forall|i: int| 0 <= i < k ==> same_wr(ns, q, #[trigger] m[m.len() - 1 - i], st[st.len() - 1 - i])
}

proof fn lemma_ends(ns: Seq<Node>, q: Rho, m: Seq<Wr>, st: Seq<Wr>, k: int, x: u64)
    requires ends_as(ns, q, m, st, k), k >= 0, lmem(ns, q, m.take(m.len() - k))[x] == lmem(ns, q, st.take(st.len() - k))[x],
    ensures lmem(ns, q, m)[x] == lmem(ns, q, st)[x],
    decreases k,
{
    if k == 0 {
        assert(m.take(m.len() as int) =~= m);
        assert(st.take(st.len() as int) =~= st);
    } else {
        let (m1, s1) = (m.drop_last(), st.drop_last());
        assert(same_wr(ns, q, m[m.len() - 1 - 0], st[st.len() - 1 - 0]));
        assert forall|i: int| 0 <= i < k - 1 implies same_wr(ns, q, #[trigger] m1[m1.len() - 1 - i], s1[s1.len() - 1 - i]) by { assert(same_wr(ns, q, m[m.len() - 1 - (i + 1)], st[st.len() - 1 - (i + 1)])); }
        assert(m1.take(m1.len() - (k - 1)) =~= m.take(m.len() - k));
        assert(s1.take(s1.len() - (k - 1)) =~= st.take(st.len() - k));
        lemma_ends(ns, q, m1, s1, k - 1, x);
        lemma_put_val(lmem(ns, q, m1), lmem(ns, q, s1), val(ns, q, m.last().at), m.last().n as nat, val(ns, q, m.last().t) as nat, x);
    }
}

/// How many writes both end with.
fn ends(a: &mut Arena, fs: &Vec<Fact>, m: &Vec<Wr>, st: &Vec<Wr>) -> (k: usize)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), log_in(old(a).ns@, m@), log_in(old(a).ns@, st@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, k <= m@.len(), k <= st@.len(), forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> ends_as(old(a).ns@, q, m@, st@, k as int),
{
    let mut k: usize = 0;
    while k < m.len() && k < st.len()
        invariant
            k <= m@.len(), k <= st@.len(), a.wf(), a.ns@ == old(a).ns@, facts_in(a.ns@, fs@), log_in(a.ns@, m@), log_in(a.ns@, st@),
            forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> ends_as(a.ns@, q, m@, st@, k as int),
        decreases m@.len() - k,
    {
        let (x, y) = (m[m.len() - 1 - k], st[st.len() - 1 - k]);
        proof { assert(wr_in(a.ns@, x) && wr_in(a.ns@, y)); }
        if x.n != y.n || !one_val(a, fs, x.at, y.at) || !same_val(a, fs, x.t, y.t, NEST) { return k; }
        proof {
            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies ends_as(a.ns@, q, m@, st@, k + 1) by {
                assert(ends_as(a.ns@, q, m@, st@, k as int));
                assert(same_wr(a.ns@, q, x, y));
            }
        }
        k += 1;
    }
    k
}

fn head(l: &Vec<Wr>, n: usize) -> (r: Vec<Wr>)
    requires n <= l@.len(),
    ensures r@ == l@.take(n as int),
{
    let mut r: Vec<Wr> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant i <= n <= l@.len(), r@ == l@.take(i as int),
        decreases n - i,
    {
        r.push(l[i]);
        i += 1;
        proof { assert(r@ =~= l@.take(i as int)); }
    }
    r
}

/// `by_place`, or that without the writes that both end with: where the last of them may lie on others, a reading back does not get past it.
pub fn logs_same(a: &mut Arena, fs: &Vec<Fact>, m: &Vec<Wr>, st: &Vec<Wr>, but: Option<u64>) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), log_in(old(a).ns@, m@), log_in(old(a).ns@, st@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> forall|q: Rho| lit(q, but) && #[trigger] facts_ok(old(a).ns@, q, fs@) ==> logs(old(a).ns@, q, m@, st@, but),
{
    let ghost a0 = *a;
    let n = a.ns.len();
    if by_place(a, fs, m, st, but) { return true; }
    crate::tv_case::back_to(a, n, Ghost(a0));
    let k = ends(a, fs, m, st);
    if k == 0 { proof { lemma_ext(a0, *a); } return false; }
    let (m1, s1) = (head(m, m.len() - k), head(st, st.len() - k));
    proof {
        assert forall|i: int| 0 <= i < m1@.len() implies wr_in(a.ns@, #[trigger] m1@[i]) by { assert(wr_in(a.ns@, m@[i])); }
        assert forall|i: int| 0 <= i < s1@.len() implies wr_in(a.ns@, #[trigger] s1@[i]) by { assert(wr_in(a.ns@, st@[i])); }
    }
    let r = by_place(a, fs, &m1, &s1, but);
    proof {
        if r {
            assert forall|q: Rho| lit(q, but) && #[trigger] facts_ok(a0.ns@, q, fs@) implies logs(a0.ns@, q, m@, st@, but) by {
                assert(logs(a0.ns@, q, m1@, s1@, but));
                assert forall|x: u64| (but matches Some(n) ==> !(q.vars[V_GPR + 7] <= x < q.vars[V_GPR + 7] + n)) implies #[trigger] lmem(a0.ns@, q, m@)[x] == lmem(a0.ns@, q, st@)[x] by {
                    assert(lmem(a0.ns@, q, m1@)[x] == lmem(a0.ns@, q, s1@)[x]);
                    lemma_ends(a0.ns@, q, m@, st@, k as int, x);
                }
            }
        }
    }
    r
}

proof fn lemma_all_at(a0: Arena, a1: Arena, a2: Arena, fs: Seq<Fact>, l1: Seq<Wr>, l2: Seq<Wr>, but: Option<u64>, q: Rho, x: u64)
    requires
        ext(a0, a1), ext(a1, a2), log_in(a0.ns@, l1), log_in(a0.ns@, l2), facts_in(a0.ns@, fs), all_agree(a1.ns@, fs, l1, l2, but, l1, l1.len() as int), all_agree(a2.ns@, fs, l1, l2, but, l2, l2.len() as int),
        lit(q, but), facts_ok(a0.ns@, q, fs),
    ensures lmem(a0.ns@, q, l1)[x] == lmem(a0.ns@, q, l2)[x],
{
    lemma_ext_trans(a0, a1, a2);
    assert forall|i: int| 0 <= i < l1.len() implies agree(a0.ns@, fs, l1, l2, but, (#[trigger] l1[i]).at, 0, l1[i].n as int) by { assert(wr_in(a0.ns@, l1[i])); lemma_agree_back(a0, a1, fs, l1, l2, but, l1[i].at, 0, l1[i].n as int); }
    assert forall|i: int| 0 <= i < l2.len() implies agree(a0.ns@, fs, l1, l2, but, (#[trigger] l2[i]).at, 0, l2[i].n as int) by { assert(wr_in(a0.ns@, l2[i])); lemma_agree_back(a0, a2, fs, l1, l2, but, l2[i].at, 0, l2[i].n as int); }
    lemma_all(a0.ns@, fs, l1, l2, but, q, x);
}

} // verus!
