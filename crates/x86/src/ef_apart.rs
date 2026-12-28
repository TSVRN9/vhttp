//! **Blocks that have no byte in common** (docs/x86/calls.md §2.4). An allocation returns a block that meets nothing that was held before it (`ef_left::set_apart`). The cut after the call may say so of a held
//! place, as two facts about differences of addresses (`apart_facts`), which pass from cut to cut as any fact without memory does. A read of the one place then leaves out what was written to the
//! other (`far_log`): LLVM keeps in registers what it has written to a new block, and MIR reads it back after it has written to the next.
use crate::ef_act::Rd;
#[cfg(verus_keep_ghost)]
use crate::ef_left::clear_of;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, put_bytes, wrap};
use crate::tv_mem::*;
use crate::tv_ret::x_off;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

// ---- the facts ----

/// Block `r` of `z` bytes meets none of the held places, in terms of `ns`.
pub open spec fn off_all(ns: Seq<Node>, q: Rho, es: Seq<Rd>, r: usize, z: usize) -> bool {
    val(ns, q, r) != 0 ==> forall|i: int| 0 <= i < es.len() ==> clear_of(val(ns, q, (#[trigger] es[i]).t), es[i].h, val(ns, q, r), val(ns, q, z))
}

pub proof fn lemma_gap(p: u64, n: u64, r: u64, z: u64)
    requires clear_of(p, n, r, z), n > 0, z > 0,
    ensures wrap(p - r) >= z, wrap(r - p) >= n,
{
    lemma_less(p, r);
    lemma_less(r, p);
}

/// `(x - y < z) * ((r == 0) ^ 1) == 0`.
fn gap_fact(a: &mut Arena, x: usize, y: usize, z: usize, on: usize) -> (f: Fact)
    requires old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(z), old(a).has(on),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), f.t < final(a).ns@.len(), f.v == 0,
        forall|q: Rho| (val(old(a).ns@, q, on) != 0 ==> wrap(val(old(a).ns@, q, x) - val(old(a).ns@, q, y)) >= val(old(a).ns@, q, z)) ==> #[trigger] val(final(a).ns@, q, f.t) == 0,
{
    let ghost a0 = *a;
    let d = intern(a, Node::Bin(Op::Sub, x, y));
    let ghost a1 = *a;
    let l = intern(a, Node::Bin(Op::Lt, d, z));
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    let t = intern(a, Node::Bin(Op::Mul, l, on));
    proof {
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho| (val(a0.ns@, q, on) != 0 ==> wrap(val(a0.ns@, q, x) - val(a0.ns@, q, y)) >= val(a0.ns@, q, z)) implies #[trigger] val(a.ns@, q, t) == 0 by {
            lemma_ext_val(a0, a1, q, x);
            lemma_ext_val(a0, a1, q, y);
            lemma_ext_val(a0, a1, q, z);
            lemma_ext_val(a1, a2, q, d);
            lemma_ext_val(a1, a2, q, z);
            lemma_ext_val(a0, a2, q, on);
            lemma_ext_val(a2, *a, q, l);
            lemma_ext_val(a2, *a, q, on);
            let (u, w) = (val(a2.ns@, q, l), val(a0.ns@, q, on));
            assert(u == 0 || w == 0);
            assert(u * w == 0) by (nonlinear_arith) requires u == 0 || w == 0;
        }
    }
    Fact { t, v: 0 }
}

pub proof fn lemma_push(ns: Seq<Node>, q: Rho, r1: Seq<Fact>, f: Fact)
    requires facts_ok(ns, q, r1), val(ns, q, f.t) == f.v,
    ensures facts_ok(ns, q, r1.push(f)),
{
    let r = r1.push(f);
    assert forall|j: int| 0 <= j < r.len() implies val(ns, q, (#[trigger] r[j]).t) == r[j].v by { if j < r1.len() { assert(r[j] == r1[j]); } }
}

pub open spec fn es_in(ns: Seq<Node>, es: Seq<Rd>) -> bool { forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).t < ns.len() }

/// `gs` holds where `fs` does and the block is off the places.
pub open spec fn told_apart(ns: Seq<Node>, fs: Seq<Fact>, es: Seq<Rd>, r: usize, z: usize, gs: Seq<Fact>) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, fs) && off_all(ns, q, es, r, z) ==> facts_ok(ns, q, gs)
}

/// **The facts of the block `r` of `z` bytes and the held places.** Of a size that is no number, for as many bytes as the facts say that it is at least.
pub fn apart_facts(a: &mut Arena, fs: &Vec<Fact>, es: &Vec<Rd>, r: usize, z: usize) -> (gs: Vec<Fact>)
    requires old(a).wf(), old(a).has(r), old(a).has(z), facts_in(old(a).ns@, fs@), es_in(old(a).ns@, es@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, gs@), told_apart(final(a).ns@, fs@, es@, r, z, gs@),
{
    let ghost a0 = *a;
    if as_const(a, z).is_some() { return apart_of(a, fs, es, r, z); }
    let lo = crate::tv_term::range(a, fs, z).0;
    let w = konst(a, lo);
    let ghost a1 = *a;
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, fs@); }
    let gs = apart_of(a, fs, es, r, w);
    proof {
        lemma_ext_trans(a0, a1, *a);
        let ns = a.ns@;
        crate::tv_cut::lemma_facts_ext(a0, *a, fs@);
        assert forall|q: Rho| facts_ok(ns, q, fs@) && off_all(ns, q, es@, r, z) implies off_all(ns, q, es@, r, w) by {
            assert(facts_ok(a0.ns@, q, fs@));
            lemma_ext_val(a0, *a, q, z);
            lemma_ext_val(a1, *a, q, w);
            assert(val(ns, q, w) == lo && lo <= val(ns, q, z));
            assert forall|i: int| 0 <= i < es@.len() && val(ns, q, r) != 0 implies clear_of(val(ns, q, (#[trigger] es@[i]).t), es@[i].h, val(ns, q, r), val(ns, q, w)) by {
                assert(clear_of(val(ns, q, es@[i].t), es@[i].h, val(ns, q, r), val(ns, q, z)));
            }
        }
    }
    gs
}

#[verifier::spinoff_prover]
fn apart_of(a: &mut Arena, fs: &Vec<Fact>, es: &Vec<Rd>, r: usize, z: usize) -> (gs: Vec<Fact>)
    requires old(a).wf(), old(a).has(r), old(a).has(z), facts_in(old(a).ns@, fs@), es_in(old(a).ns@, es@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, gs@), told_apart(final(a).ns@, fs@, es@, r, z, gs@),
{
    let ghost a0 = *a;
    match as_const(a, z) { Some(c) if c > 0 => {}, _ => { proof { crate::tv_mt::lemma_ext_refl(a0); } return crate::tv_seg::facts_clone(fs); } }
    proof { assert forall|q: Rho| #[trigger] val(a0.ns@, q, z) > 0 by {} }
    let zero = konst(a, 0);
    let ghost a1 = *a;
    let e = intern(a, Node::Bin(Op::Eq, r, zero));
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    let one = konst(a, 1);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); }
    let on = intern(a, Node::Bin(Op::Xor, e, one));
    let ghost a4 = *a;
    proof {
        lemma_ext_trans(a0, a3, a4);
        crate::tv_cut::lemma_facts_ext(a0, a4, fs@);
        assert forall|q: Rho| #[trigger] val(a4.ns@, q, on) != 0 implies val(a4.ns@, q, r) != 0 by {
            lemma_ext_val(a0, a1, q, r);
            lemma_ext_val(a0, a4, q, r);
            lemma_ext_val(a0, a2, q, r);
            lemma_ext_val(a1, a2, q, zero);
            lemma_ext_val(a2, a3, q, e);
            lemma_ext_val(a3, a4, q, e);
            lemma_ext_val(a3, a4, q, one);
            assert(1u64 ^ 1u64 == 0u64) by (bit_vector);
        }
    }
    let mut gs = crate::tv_seg::facts_clone(fs);
    let mut k: usize = 0;
    proof { crate::tv_mt::lemma_ext_refl(a4); }
    while k < es.len()
        invariant
            k <= es@.len(), a.wf(), ext(a0, a4), ext(a4, *a), ext(a0, *a), a0.has(r), a0.has(z), a4.has(on), facts_in(a0.ns@, fs@), es_in(a0.ns@, es@), facts_in(a.ns@, gs@),
            forall|q: Rho| #[trigger] val(a4.ns@, q, on) != 0 ==> val(a4.ns@, q, r) != 0, told_apart(a.ns@, fs@, es@, r, z, gs@), forall|q: Rho| #[trigger] val(a0.ns@, q, z) > 0,
        decreases es@.len() - k,
    {
        if es[k].h > 0 {
            let p = es[k].t;
            let ghost (b0, g0) = (*a, gs@);
            proof { assert(es@[k as int].t < a0.ns@.len()); }
            let f = gap_fact(a, p, r, z, on);
            let ghost b1 = *a;
            let h = konst(a, es[k].h);
            let ghost b2 = *a;
            proof { lemma_ext_trans(b0, b1, b2); }
            let g = gap_fact(a, r, p, h, on);
            gs.push(f);
            gs.push(g);
            proof {
                lemma_ext_trans(b0, b2, *a);
                lemma_ext_trans(b1, b2, *a);
                lemma_ext_trans(a0, b0, *a);
                lemma_ext_trans(a4, b0, *a);
                crate::tv_cut::lemma_facts_ext(a0, b0, fs@);
                crate::tv_cut::lemma_facts_ext(a0, *a, fs@);
                crate::tv_cut::lemma_facts_ext(b0, *a, g0);
                assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && off_all(a.ns@, q, es@, r, z) implies facts_ok(a.ns@, q, gs@) by {
                    lemma_same_all(b0, *a, q, es@, r, z);
                    lemma_ext_val(a0, b0, q, z);
                    assert(facts_ok(b0.ns@, q, fs@));
                    assert(facts_ok(a.ns@, q, g0));
                    lemma_two(a4, b0, b1, b2, *a, q, es@, k as int, r, z, h, on, f, g);
                    lemma_push(a.ns@, q, g0, f);
                    lemma_push(a.ns@, q, g0.push(f), g);
                }
            }
        }
        k += 1;
    }
    gs
}

proof fn lemma_same_all(a: Arena, b: Arena, q: Rho, es: Seq<Rd>, r: usize, z: usize)
    requires ext(a, b), a.has(r), a.has(z), es_in(a.ns@, es),
    ensures off_all(b.ns@, q, es, r, z) == off_all(a.ns@, q, es, r, z),
{
    lemma_ext_val(a, b, q, r);
    lemma_ext_val(a, b, q, z);
    assert forall|i: int| 0 <= i < es.len() implies val(b.ns@, q, (#[trigger] es[i]).t) == val(a.ns@, q, es[i].t) by { lemma_ext_val(a, b, q, es[i].t); }
}

proof fn lemma_two(a4: Arena, b0: Arena, b1: Arena, b2: Arena, b3: Arena, q: Rho, es: Seq<Rd>, k: int, r: usize, z: usize, h: usize, on: usize, f: Fact, g: Fact)
    requires
        ext(a4, b0), ext(b0, b1), ext(b1, b2), ext(b2, b3), ext(b0, b2), 0 <= k < es.len(), es[k].t < b0.ns@.len(), r < b0.ns@.len(), r < a4.ns@.len(), z < b0.ns@.len(), on < a4.ns@.len(), es[k].h > 0, off_all(b0.ns@, q, es, r, z),
        val(a4.ns@, q, on) != 0 ==> val(a4.ns@, q, r) != 0, h < b2.ns@.len(), val(b2.ns@, q, h) == es[k].h, f.t < b1.ns@.len(), f.v == 0, g.v == 0, val(b0.ns@, q, z) > 0,
        (val(b0.ns@, q, on) != 0 ==> wrap(val(b0.ns@, q, es[k].t) - val(b0.ns@, q, r)) >= val(b0.ns@, q, z)) ==> val(b1.ns@, q, f.t) == 0,
        (val(b2.ns@, q, on) != 0 ==> wrap(val(b2.ns@, q, r) - val(b2.ns@, q, es[k].t)) >= val(b2.ns@, q, h)) ==> val(b3.ns@, q, g.t) == 0,
    ensures val(b3.ns@, q, f.t) == f.v, val(b3.ns@, q, g.t) == g.v,
{
    lemma_ext_val(a4, b0, q, on);
    lemma_ext_val(a4, b0, q, r);
    lemma_ext_val(b0, b2, q, on);
    lemma_ext_val(b0, b2, q, r);
    lemma_ext_val(b0, b2, q, es[k].t);
    lemma_ext_trans(b1, b2, b3);
    lemma_ext_val(b1, b3, q, f.t);
    if val(b0.ns@, q, on) != 0 {
        assert(clear_of(val(b0.ns@, q, es[k].t), es[k].h, val(b0.ns@, q, r), val(b0.ns@, q, z)));
        lemma_gap(val(b0.ns@, q, es[k].t), es[k].h, val(b0.ns@, q, r), val(b0.ns@, q, z));
    }
}

// ---- their use ----

/// Where the facts hold, `p` is no less than `z` past `r`, around the end of the address space.
pub open spec fn past(ns: Seq<Node>, fs: Seq<Fact>, p: usize, r: usize, z: u64) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> wrap(val(ns, q, p) - val(ns, q, r)) >= z }

/// The fact `k` says that of two terms.
pub fn gap_of(a: &Arena, fs: &Vec<Fact>, k: usize) -> (o: Option<(usize, usize, u64)>)
    requires a.wf(), facts_in(a.ns@, fs@), k < fs@.len(),
    ensures o matches Some((p, r, z)) ==> a.has(p) && a.has(r) && past(a.ns@, fs@, p, r, z),
{
    let t = fs[k].t;
    proof { assert(fs@[k as int].t < a.ns@.len()); }
    if fs[k].v != 0 { return None; }
    let l = match a.ns[t] {
        Node::Bin(Op::Mul, l, on) => {
            proof { lemma_node_bin(*a, t, Op::Mul, l, on); }
            match a.ns[on] {
                Node::Bin(Op::Xor, e, one) => {
                    proof { lemma_node_bin(*a, on, Op::Xor, e, one); }
                    match (as_const(a, one), known(a, fs, e)) { (Some(1), Some(0)) => {}, _ => return None }
                    proof {
                        lemma_node_const(*a, one, 1);
                        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, l) == 0 by {
                            assert(val(a.ns@, q, fs@[k as int].t) == 0);
                            assert(val(a.ns@, q, e) == 0);
                            assert(0u64 ^ 1u64 == 1u64) by (bit_vector);
                            let u = val(a.ns@, q, l);
                            assert(u * 1 == u) by (nonlinear_arith);
                            crate::tv_step_rg::lemma_wrap_id(u);
                        }
                    }
                    l
                },
                _ => return None,
            }
        },
        _ => { proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, t) == 0 by { assert(val(a.ns@, q, fs@[k as int].t) == 0); } } t },
    };
    if let Node::Bin(Op::Lt, d, z) = a.ns[l] {
        proof { lemma_node_bin(*a, l, Op::Lt, d, z); }
        if let (Node::Bin(Op::Sub, p, r), Some(c)) = (a.ns[d], as_const(a, z)) {
            proof {
                lemma_node_bin(*a, d, Op::Sub, p, r);
                lemma_node_const(*a, z, c);
                assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies wrap(val(a.ns@, q, p) - val(a.ns@, q, r)) >= c by { assert(val(a.ns@, q, l) == 0); assert(val(a.ns@, q, z) == c); }
            }
            return Some((p, r, c));
        }
    }
    None
}

/// No byte of the `n` at `y` is one of the `k` at `at`.
pub open spec fn none_shared(y: u64, n: int, at: u64, k: int) -> bool { forall|b: int, c: int| 0 <= b < n && 0 <= c < k ==> #[trigger] wrap(y + b) != #[trigger] wrap(at + c) }

proof fn lemma_plus(p: u64, i: int, b: int)
    requires 0 <= i, 0 <= b < 256,
    ensures wrap(wrap(p + i) + b) == wrap(p + (i + b)),
{
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_mod_bound(p + i, m);
    vstd::arithmetic::div_mod::lemma_small_mod(b as nat, m as nat);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(p + i, b, m);
}

/// A sum below twice the size.
proof fn lemma_once(p: u64, u: int)
    requires 0 <= u <= 0x1_0000_0000_0000_0000,
    ensures wrap(p + u) == if p + u < 0x1_0000_0000_0000_0000 { p + u } else { p + u - 0x1_0000_0000_0000_0000 },
{
    let m = 0x1_0000_0000_0000_0000int;
    if p + u < m { vstd::arithmetic::div_mod::lemma_small_mod((p + u) as nat, m as nat); } else {
        assert(p + u == m + (p + u - m));
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(p + u - m, m);
        vstd::arithmetic::div_mod::lemma_small_mod((p + u - m) as nat, m as nat);
    }
}

proof fn lemma_less(p: u64, r: u64)
    ensures wrap(p - r) == if p >= r { p - r } else { p - r + 0x1_0000_0000_0000_0000 },
{
    let m = 0x1_0000_0000_0000_0000int;
    if p >= r { vstd::arithmetic::div_mod::lemma_small_mod((p - r) as nat, m as nat); } else {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(p - r, m);
        vstd::arithmetic::div_mod::lemma_small_mod((p - r + m) as nat, m as nat);
    }
}

proof fn lemma_far(p: u64, r: u64, z: u64, h: u64, y: u64, i: u64, n: u8, at: u64, j: u64, k: u8)
    requires wrap(p - r) >= z, wrap(r - p) >= h, y == wrap(p + i), at == wrap(r + j), i + n <= h, j + k <= z,
    ensures none_shared(y, n as int, at, k as int),
{
    assert forall|b: int, c: int| 0 <= b < n && 0 <= c < k implies #[trigger] wrap(y + b) != #[trigger] wrap(at + c) by {
        lemma_plus(p, i as int, b);
        lemma_plus(r, j as int, c);
        lemma_once(p, i + b);
        lemma_once(r, j + c);
        lemma_less(p, r);
        lemma_less(r, p);
    }
}

/// What `gap_of` gives, each once.
pub open spec fn gaps_ok(ns: Seq<Node>, fs: Seq<Fact>, gs: Seq<(usize, usize, u64)>) -> bool {
    forall|i: int| 0 <= i < gs.len() ==> (#[trigger] gs[i]).0 < ns.len() && gs[i].1 < ns.len() && past(ns, fs, gs[i].0, gs[i].1, gs[i].2)
}

/// All that the facts say of two terms: a reading of a place through a long log asks for it at each write.
pub fn gaps(a: &Arena, fs: &Vec<Fact>) -> (r: Vec<(usize, usize, u64)>)
    requires a.wf(), facts_in(a.ns@, fs@),
    ensures gaps_ok(a.ns@, fs@, r@),
{
    let mut r: Vec<(usize, usize, u64)> = Vec::new();
    let mut k: usize = 0;
    while k < fs.len()
        invariant k <= fs@.len(), a.wf(), facts_in(a.ns@, fs@), gaps_ok(a.ns@, fs@, r@),
        decreases fs@.len() - k,
    {
        if let Some(g) = gap_of(a, fs, k) {
            let mut had = false;
            let mut i: usize = 0;
            while i < r.len() && !had
                decreases r@.len() - i,
            {
                had = r[i].0 == g.0 && r[i].1 == g.1 && r[i].2 == g.2;
                i += 1;
            }
            if !had { r.push(g); }
        }
        k += 1;
    }
    r
}

/// The facts say that the two places share no byte; `gs` are their gaps.
fn far(a: &Arena, Ghost(fs): Ghost<Seq<Fact>>, gs: &Vec<(usize, usize, u64)>, y: usize, n: u8, at: usize, k: u8) -> (r: bool)
    requires a.wf(), a.has(y), a.has(at), gaps_ok(a.ns@, fs, gs@),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) ==> none_shared(val(a.ns@, q, y), n as int, val(a.ns@, q, at), k as int),
{
    let mut e: usize = 0;
    while e < gs.len()
        invariant e <= gs@.len(), a.wf(), a.has(y), a.has(at), gaps_ok(a.ns@, fs, gs@),
        decreases gs@.len() - e,
    {
        let (p, r, z) = gs[e];
        proof { assert(gs@[e as int].0 < a.ns@.len()); }
        if let (Some(i), Some(j)) = (x_off(a, y, p), x_off(a, at, r)) {
            if k as u64 <= z && j <= z - k as u64 {
                let mut g: usize = 0;
                while g < gs.len()
                    invariant
                        g <= gs@.len(), a.wf(), a.has(y), a.has(at), gaps_ok(a.ns@, fs, gs@), past(a.ns@, fs, p, r, z), k as u64 <= z && j <= z - k as u64,
                        forall|q: Rho| #[trigger] val(a.ns@, q, y) == wrap(val(a.ns@, q, p) + i), forall|q: Rho| #[trigger] val(a.ns@, q, at) == wrap(val(a.ns@, q, r) + j),
                    decreases gs@.len() - g,
                {
                    let (r2, p2, h) = gs[g];
                    if r2 == r && p2 == p && n as u64 <= h && i <= h - n as u64 {
                        proof {
                            assert(past(a.ns@, fs, gs@[g as int].0, gs@[g as int].1, gs@[g as int].2));
                            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) implies none_shared(val(a.ns@, q, y), n as int, val(a.ns@, q, at), k as int) by {
                                lemma_far(val(a.ns@, q, p), val(a.ns@, q, r), z, h, val(a.ns@, q, y), i, n, val(a.ns@, q, at), j, k);
                            }
                        }
                        return true;
                    }
                    g += 1;
                }
            }
        }
        e += 1;
    }
    false
}

/// For each gap whose first place `y` is past by an index that the facts bound, up to how far: an array that is lent, and what the frame has.
pub open spec fn offs_ok(ns: Seq<Node>, fs: Seq<Fact>, ws: Seq<(usize, u64)>, y: usize) -> bool { forall|i: int| 0 <= i < ws.len() ==> crate::tv_gap::off_in(ns, fs, y, (#[trigger] ws[i]).0, 0, ws[i].1 as int) }

fn offs(a: &Arena, fs: &Vec<Fact>, gs: &Vec<(usize, usize, u64)>, y: usize) -> (r: Vec<(usize, u64)>)
    requires a.wf(), a.has(y), facts_in(a.ns@, fs@), gaps_ok(a.ns@, fs@, gs@),
    ensures offs_ok(a.ns@, fs@, r@, y),
{
    let mut r: Vec<(usize, u64)> = Vec::new();
    let mut k: usize = 0;
    while k < gs.len()
        invariant k <= gs@.len(), a.wf(), a.has(y), facts_in(a.ns@, fs@), gaps_ok(a.ns@, fs@, gs@), offs_ok(a.ns@, fs@, r@, y),
        decreases gs@.len() - k,
    {
        let p = gs[k].0;
        proof { assert(gs@[k as int].0 < a.ns@.len()); }
        // (a constant one is `far`'s)
        if x_off(a, y, p).is_some() { return Vec::new(); }
        let mut had = false;
        let mut i: usize = 0;
        while i < k && !had
            invariant k < gs@.len(),
            decreases k - i,
        {
            had = gs[i].0 == p;
            i += 1;
        }
        if !had { if let Some(h) = crate::tv_gap::off_of(a, fs, y, p) { r.push((p, h)); } }
        k += 1;
    }
    r
}

/// As `far`, for a place that `ws` tells.
fn far_by(a: &Arena, Ghost(fs): Ghost<Seq<Fact>>, gs: &Vec<(usize, usize, u64)>, ws: &Vec<(usize, u64)>, y: usize, n: u8, at: usize, k: u8) -> (r: bool)
    requires a.wf(), a.has(y), a.has(at), gaps_ok(a.ns@, fs, gs@), offs_ok(a.ns@, fs, ws@, y),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) ==> none_shared(val(a.ns@, q, y), n as int, val(a.ns@, q, at), k as int),
{
    let mut w: usize = 0;
    while w < ws.len()
        invariant w <= ws@.len(), a.wf(), a.has(y), a.has(at), gaps_ok(a.ns@, fs, gs@), offs_ok(a.ns@, fs, ws@, y),
        decreases ws@.len() - w,
    {
        let (p, i) = ws[w];
        let mut e: usize = 0;
        while e < gs.len()
            invariant e <= gs@.len(), w < ws@.len(), (p, i) == ws@[w as int], a.wf(), a.has(y), a.has(at), gaps_ok(a.ns@, fs, gs@), offs_ok(a.ns@, fs, ws@, y),
            decreases gs@.len() - e,
        {
            let (p1, r, z) = gs[e];
            proof { assert(gs@[e as int].0 < a.ns@.len()); }
            if p1 == p && k as u64 <= z { if let Some(j) = x_off(a, at, r) { if j <= z - k as u64 {
                if let Some(h) = back_gap(gs, r, p, n as u64, i) {
                    proof {
                        let h = gs@[h as int].2;
                        assert(past(a.ns@, fs, p, r, z));
                        assert(past(a.ns@, fs, r, p, h));
                        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) implies none_shared(val(a.ns@, q, y), n as int, val(a.ns@, q, at), k as int) by {
                            assert(crate::tv_gap::off_in(a.ns@, fs, y, ws@[w as int].0, 0, i as int));
                            let d = choose|d: int| 0 <= d <= i && val(a.ns@, q, y) == #[trigger] wrap(val(a.ns@, q, p) + d);
                            lemma_far(val(a.ns@, q, p), val(a.ns@, q, r), z, h, val(a.ns@, q, y), d as u64, n, val(a.ns@, q, at), j, k);
                        }
                    }
                    return true;
                }
            } } }
            e += 1;
        }
        w += 1;
    }
    false
}

/// The gap from `p` on to `r`, where it has room for `n` bytes at `i`.
fn back_gap(gs: &Vec<(usize, usize, u64)>, r: usize, p: usize, n: u64, i: u64) -> (o: Option<usize>)
    ensures o matches Some(g) ==> g < gs@.len() && gs@[g as int].0 == r && gs@[g as int].1 == p && i + n <= gs@[g as int].2,
{
    let mut g: usize = 0;
    while g < gs.len()
        decreases gs@.len() - g,
    {
        if gs[g].0 == r && gs[g].1 == p && n <= gs[g].2 && i <= gs[g].2 - n { return Some(g); }
        g += 1;
    }
    None
}

/// The bytes at `y` are after `log` what they are after `l2`.
pub open spec fn like_far(ns: Seq<Node>, fs: Seq<Fact>, log: Seq<Wr>, l2: Seq<Wr>, y: usize, n: u8) -> bool {
    forall|q: Rho, b: int| #[trigger] facts_ok(ns, q, fs) && 0 <= b < n ==> lmem(ns, q, log)[#[trigger] wrap(val(ns, q, y) + b)] == lmem(ns, q, l2)[wrap(val(ns, q, y) + b)]
}

proof fn lemma_put_off(m: Map<u64, u8>, a: u64, n: nat, v: nat, x: u64)
    requires forall|c: int| 0 <= c < n ==> #[trigger] wrap(a + c) != x,
    ensures put_bytes(m, a, n, v)[x] == m[x],
    decreases n,
{
    broadcast use vstd::map::group_map_lemmas;
    if n > 0 {
        crate::tv_step_rg::lemma_wrap_id(a);
        assert(wrap(a + 0) != x);
        assert forall|c: int| 0 <= c < n - 1 implies #[trigger] wrap(wrap(a + 1) + c) != x by { vstd::arithmetic::div_mod::lemma_add_mod_noop_right(c, a + 1, 0x1_0000_0000_0000_0000); assert(wrap(a + (c + 1)) != x); }
        lemma_put_off(m.insert(a, (v % 0x100) as u8), wrap(a + 1), (n - 1) as nat, v / 0x100, x);
    }
}

/// **The writes of `log` but those that the facts show to be elsewhere**; none if that is all of them.
#[verifier::spinoff_prover]
pub fn far_log(a: &Arena, fs: &Vec<Fact>, log: &Vec<Wr>, y: usize, n: u8) -> (o: Option<Vec<Wr>>)
    requires a.wf(), a.has(y), facts_in(a.ns@, fs@), log_in(a.ns@, log@),
    ensures o matches Some(l2) ==> log_in(a.ns@, l2@) && like_far(a.ns@, fs@, log@, l2@, y, n),
{
    hide(lmem);
    hide(facts_ok);
    let gs = gaps(a, fs);
    let ws = offs(a, fs, &gs, y);
    let mut r: Vec<Wr> = Vec::new();
    let mut cut = false;
    let mut i: usize = 0;
    assert(log@.take(0) =~= r@);
    while i < log.len()
        invariant i <= log@.len(), a.wf(), a.has(y), facts_in(a.ns@, fs@), gaps_ok(a.ns@, fs@, gs@), offs_ok(a.ns@, fs@, ws@, y), log_in(a.ns@, log@), log_in(a.ns@, r@), like_far(a.ns@, fs@, log@.take(i as int), r@, y, n),
        decreases log@.len() - i,
    {
        let w = log[i];
        let ghost (l0, r0) = (log@.take(i as int), r@);
        proof { assert(wr_in(a.ns@, log@[i as int])); assert(log@.take(i + 1) =~= l0.push(w)); }
        if far(a, Ghost(fs@), &gs, y, n, w.at, w.n) || far_by(a, Ghost(fs@), &gs, &ws, y, n, w.at, w.n) || (x_off(a, w.at, y).is_none() && crate::tv_gap::apart(a, fs, y, n, w.at, w.n)) {
            cut = true;
            proof {
                assert forall|q: Rho, b: int| #[trigger] facts_ok(a.ns@, q, fs@) && 0 <= b < n implies lmem(a.ns@, q, log@.take(i + 1))[#[trigger] wrap(val(a.ns@, q, y) + b)] == lmem(a.ns@, q, r@)[wrap(val(a.ns@, q, y) + b)] by {
                    let x = wrap(val(a.ns@, q, y) + b);
                    reveal(lmem);
                    assert(l0.push(w).drop_last() =~= l0);
                    assert(none_shared(val(a.ns@, q, y), n as int, val(a.ns@, q, w.at), w.n as int));
                    lemma_put_off(lmem(a.ns@, q, l0), val(a.ns@, q, w.at), w.n as nat, val(a.ns@, q, w.t) as nat, x);
                }
            }
        } else {
            r.push(w);
            proof {
                assert forall|h: int| 0 <= h < r@.len() implies wr_in(a.ns@, #[trigger] r@[h]) by { if h < r0.len() { assert(r@[h] == r0[h]); } }
                assert forall|q: Rho, b: int| #[trigger] facts_ok(a.ns@, q, fs@) && 0 <= b < n implies lmem(a.ns@, q, log@.take(i + 1))[#[trigger] wrap(val(a.ns@, q, y) + b)] == lmem(a.ns@, q, r@)[wrap(val(a.ns@, q, y) + b)] by {
                    reveal(lmem);
                    assert(l0.push(w).drop_last() =~= l0 && r0.push(w).drop_last() =~= r0);
                    crate::tv_step_wr::lemma_put_same(lmem(a.ns@, q, l0), lmem(a.ns@, q, r0), val(a.ns@, q, w.at), w.n as nat, val(a.ns@, q, w.t) as nat, wrap(val(a.ns@, q, y) + b));
                }
            }
        }
        i += 1;
    }
    proof { assert(log@.take(log@.len() as int) =~= log@); }
    if cut { Some(r) } else { None }
}

pub proof fn lemma_like_far(ns: Seq<Node>, fs: Seq<Fact>, log: Seq<Wr>, l2: Seq<Wr>, y: usize, n: u8, q: Rho)
    requires like_far(ns, fs, log, l2, y, n), facts_ok(ns, q, fs),
    ensures le_bytes(lmem(ns, q, log), val(ns, q, y), n as nat) == le_bytes(lmem(ns, q, l2), val(ns, q, y), n as nat),
{
    crate::mem_run::lemma_le_same(lmem(ns, q, log), lmem(ns, q, l2), val(ns, q, y), n as nat);
}

} // verus!
