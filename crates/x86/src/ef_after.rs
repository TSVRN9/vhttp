//! **The caller's state after a return** (docs/x86/calls.md §2.4), built from the site: `ef_ret::takes` holds of it. Its variables are the site's, the sixteen registers and the parts of
//! the result. A part in a register is the register's term, shifted; one in the area is a variable, which the machine's state has in a slot if the result goes to a place that is
//! this function's own and is in no hole, and else as a write of what is there, to stand against MIR's write.
use crate::ef_act::*;
use crate::ef_arrive::plain_x;
use crate::ef_cut::*;
use crate::ef_end::st_copy;
#[cfg(verus_keep_ghost)]
use crate::ef_end::{fr_like, ob_like};
use crate::ef_exit::*;
use crate::ef_ret::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_mem::*;
use crate::tv_ret::x_off;
use crate::tv_seg::{arena_clone, facts_clone};
use crate::tv_sym::*;
use crate::tv_term::*;
use crate::tv_words::offset;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

fn under_x(a: &Arena, z: usize) -> (r: bool)
    ensures r ==> vars_under(a.ns@, z as int),
{
    let mut k: usize = 0;
    while k < a.ns.len()
        invariant k <= a.ns@.len(), forall|i: int| 0 <= i < k ==> ((#[trigger] a.ns@[i]) matches Node::Var(j) ==> j < z),
        decreases a.ns@.len() - k,
    {
        if let Node::Var(j) = a.ns[k] { if j >= z { return false; } }
        k += 1;
    }
    true
}

pub open spec fn vars_at_z(ns: Seq<Node>, ids: Seq<usize>, z: int) -> bool { forall|i: int| 0 <= i < ids.len() ==> (#[trigger] ids[i]) < ns.len() && ns[ids[i] as int] == Node::Var((z + i) as usize) }

/// The variables `z ..`, `n` of them.
fn more(a: &mut Arena, z: usize, n: usize) -> (r: Vec<usize>)
    requires old(a).wf(), z + n <= usize::MAX,
    ensures final(a).wf(), ext(*old(a), *final(a)), r@.len() == n, vars_at_z(final(a).ns@, r@, z as int),
{
    let ghost a0 = *a;
    let mut r: Vec<usize> = Vec::new();
    proof { lemma_ext_same(a0); }
    while r.len() < n
        invariant r@.len() <= n, a0 == *old(a), z + n <= usize::MAX, a.wf(), ext(a0, *a), vars_at_z(a.ns@, r@, z as int),
        decreases n - r@.len(),
    {
        let ghost a1 = *a;
        let x = intern(a, Node::Var(z + r.len()));
        proof { lemma_ext_trans(a0, a1, *a); }
        r.push(x);
    }
    r
}

/// The machine's registers.
fn regs_of(s: &Site, u2: &Fun, vs: &Vec<usize>) -> (r: Vec<usize>)
    requires s.m.g@.len() == 16, vs@.len() >= 16,
    ensures r@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] r@[i] == if saved(i) || i == 4 { s.m.g@[i] } else { vs@[i] },
{
    let mut r: Vec<usize> = Vec::new();
    while r.len() < 16
        invariant r@.len() <= 16, s.m.g@.len() == 16, vs@.len() >= 16, forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] == if saved(i) || i == 4 { s.m.g@[i] } else { vs@[i] },
        decreases 16 - r@.len(),
    {
        let k = r.len();
        r.push(if crate::ef_enter::saved_x(k) || k == 4 { s.m.g[k] } else { vs[k] });
    }
    r
}

/// The chunk of part `i`.
pub open spec fn chunk_ok(u: Fun, s: Site, u2: Fun, ns: Seq<Node>, i: int, c: Ck) -> bool {
    let z = V_CUT + s.nv;
    forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) ==> part_to(u2.res@[i], ex[16 + i], c, ns, q_of(vs + ex))
}

proof fn lemma_shifted(w: u64, s: u8, n: nat, x: u64)
    requires s < 8, n <= 8, x == (w as nat / pow2(8 * s as nat)) % pow2(8 * n),
    ensures crate::ef_ret::low_same(x, op_val(Op::Shr, w, (8 * s) as u64), n),
{
    crate::tv_step_rot::lemma_shr_val(w, (8 * s) as u64);
    lemma_low_all(op_val(Op::Shr, w, (8 * s) as u64), x, n);
}

proof fn lemma_same_low(x: u64, n: nat)
    ensures crate::ef_ret::low_same(x, x, n),
{
}

/// The term of part `i` and its chunk.
fn chunk(u: &Fun, s: &Site, u2: &Fun, a: &mut Arena, vs: &Vec<usize>, i: usize) -> (r: Option<Ck>)
    requires old(a).wf(), i < u2.res@.len(), vs@.len() == 16 + u2.res@.len(), V_CUT + s.nv + 16 + u2.res@.len() <= usize::MAX, vars_at_z(old(a).ns@, vs@, V_CUT + s.nv),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(c) ==> ck_in(final(a).ns@, c) && chunk_ok(*u, *s, *u2, final(a).ns@, i as int, c),
{
    let ghost a0 = *a;
    proof { lemma_ext_same(a0); }
    let p = &u2.res[i];
    let word = match p.k { Rk::Un => return Some(Ck { n: p.n, k: CK::Un }), Rk::Int => false, Rk::Word => true };
    if p.n > 8 || (word && p.n != 8) { return None; }
    let ghost z = (V_CUT + s.nv) as int;
    let t = match p.at {
        Rl::Area(_) => {
            proof {
                assert(vs@[16 + i] < a0.ns@.len());
                assert forall|xs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(*u, *s, *u2, xs, ex) implies crate::ef_ret::low_same(ex[16 + i], val(a0.ns@, q_of(xs + ex), vs@[16 + i]), p.n as nat) by {
                    assert((xs + ex)[z + 16 + i] == ex[16 + i]);
                    assert(val(a0.ns@, q_of(xs + ex), vs@[16 + i]) == ex[16 + i]);
                    lemma_same_low(ex[16 + i], p.n as nat);
                }
            }
            vs[16 + i]
        },
        Rl::Reg { d, s: sh } => {
            if sh >= 8 { return None; }
            let g = if d { vs[2] } else { vs[0] };
            let ghost gi = if d { 2int } else { 0int };
            proof { assert(vs@[gi] < a0.ns@.len()); }
            let k = konst(a, 8 * sh as u64);
            let ghost a1 = *a;
            let y = bin(a, Op::Shr, g, k, 8);
            proof {
                lemma_ext_trans(a0, a1, *a);
                assert forall|xs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(*u, *s, *u2, xs, ex) implies crate::ef_ret::low_same(ex[16 + i], val(a.ns@, q_of(xs + ex), y), p.n as nat) by {
                    let q = q_of(xs + ex);
                    assert((xs + ex)[z + gi] == ex[gi]);
                    assert(val(a0.ns@, q, g) == ex[gi]);
                    lemma_ext_val(a0, a1, q, g);
                    assert(val(a1.ns@, q, k) == 8 * sh);
                    assert(val(a.ns@, q, y) == op_val(Op::Shr, ex[gi], (8 * sh) as u64));
                    assert(part_held(u2.res@[i as int], ex[16 + i], ex));
                    lemma_pow2_pos(8 * p.n as nat);
                    lemma_part_reg(ex[gi], sh, p.n as nat);
                    lemma_shifted(ex[gi], sh, p.n as nat, ex[16 + i]);
                }
            }
            y
        },
    };
    let c = Ck { n: p.n, k: if word { CK::Word(t) } else { CK::Int(t) } };
    proof { assert(chunk_ok(*u, *s, *u2, a.ns@, i as int, c)); }
    Some(c)
}

proof fn lemma_part_reg(w: u64, s: u8, n: nat)
    requires n <= 8,
    ensures (w as nat / pow2(8 * s as nat)) % pow2(8 * n) <= u64::MAX,
{
    lemma_pow2_pos(8 * s as nat);
    lemma_pow2_pos(8 * n);
    vstd::arithmetic::div_mod::lemma_mod_decreases(w as nat / pow2(8 * s as nat), pow2(8 * n));
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(w as int, 1, pow2(8 * s as nat) as int);
}

proof fn lemma_chunk_ext(u: Fun, s: Site, u2: Fun, a: Arena, b: Arena, i: int, c: Ck)
    requires ext(a, b), ck_in(a.ns@, c), chunk_ok(u, s, u2, a.ns@, i, c),
    ensures ck_in(b.ns@, c), chunk_ok(u, s, u2, b.ns@, i, c),
{
    assert forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) implies part_to(u2.res@[i], ex[16 + i], c, b.ns@, q_of(vs + ex)) by {
        assert(part_to(u2.res@[i], ex[16 + i], c, a.ns@, q_of(vs + ex)));
        match c.k { CK::Int(t) | CK::Word(t) | CK::Nil(t) => { lemma_ext_val(a, b, q_of(vs + ex), t); }, _ => {} }
    }
}

pub open spec fn chunks_ok(u: Fun, s: Site, u2: Fun, ns: Seq<Node>, rs: Seq<Ck>) -> bool { forall|i: int| 0 <= i < rs.len() ==> ck_in(ns, #[trigger] rs[i]) && chunk_ok(u, s, u2, ns, i, rs[i]) }

fn chunks(u: &Fun, s: &Site, u2: &Fun, a: &mut Arena, vs: &Vec<usize>) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), vs@.len() == 16 + u2.res@.len(), V_CUT + s.nv + 16 + u2.res@.len() <= usize::MAX, vars_at_z(old(a).ns@, vs@, V_CUT + s.nv),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(rs) ==> rs@.len() == u2.res@.len() && chunks_ok(*u, *s, *u2, final(a).ns@, rs@),
{
    let ghost a0 = *a;
    let mut rs: Vec<Ck> = Vec::new();
    proof { lemma_ext_same(a0); }
    while rs.len() < u2.res.len()
        invariant
            rs@.len() <= u2.res@.len(), a0 == *old(a), a.wf(), ext(a0, *a), vs@.len() == 16 + u2.res@.len(), V_CUT + s.nv + 16 + u2.res@.len() <= usize::MAX, vars_at_z(a0.ns@, vs@, V_CUT + s.nv),
            chunks_ok(*u, *s, *u2, a.ns@, rs@),
        decreases u2.res@.len() - rs@.len(),
    {
        let ghost a1 = *a;
        proof { lemma_vars_ext(a0, a1, vs@, V_CUT + s.nv); }
        let i = rs.len();
        let c = match chunk(u, s, u2, a, vs, i) { Some(c) => c, None => { proof { lemma_ext_trans(a0, a1, *a); } return None; } };
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|j: int| 0 <= j < rs@.len() implies ck_in(a.ns@, #[trigger] rs@[j]) && chunk_ok(*u, *s, *u2, a.ns@, j, rs@[j]) by { lemma_chunk_ext(*u, *s, *u2, a1, *a, j, rs@[j]); }
        }
        rs.push(c);
    }
    Some(rs)
}

// ---- the bounds of the parts ----

/// Term `y` is part `i`.
pub open spec fn is_part(u: Fun, s: Site, u2: Fun, ns: Seq<Node>, i: int, y: usize) -> bool { forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) ==> val(ns, q_of(vs + ex), y) == ex[16 + i] }

pub open spec fn facts_told(u: Fun, s: Site, u2: Fun, ns: Seq<Node>, fs: Seq<Fact>) -> bool { forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) ==> facts_ok(ns, q_of(vs + ex), fs) }

fn part_term(u: &Fun, s: &Site, u2: &Fun, a: &mut Arena, vs: &Vec<usize>, i: usize) -> (r: Option<usize>)
    requires old(a).wf(), i < u2.res@.len(), vs@.len() == 16 + u2.res@.len(), V_CUT + s.nv + 16 + u2.res@.len() <= usize::MAX, vars_at_z(old(a).ns@, vs@, V_CUT + s.nv),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(y) ==> final(a).has(y) && is_part(*u, *s, *u2, final(a).ns@, i as int, y),
{
    let ghost a0 = *a;
    proof { lemma_ext_same(a0); }
    let p = &u2.res[i];
    if !(p.n == 1 || p.n == 2 || p.n == 4 || p.n == 8) { return None; }
    let n = p.n as u8;
    let ghost z = (V_CUT + s.nv) as int;
    proof { lemma_bmod(n); }
    match p.at {
        Rl::Area(_) => {
            let v = vs[16 + i];
            proof { assert(vs@[16 + i] < a0.ns@.len()); }
            let y = low(a, n, v);
            proof {
                assert forall|xs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(*u, *s, *u2, xs, ex) implies val(a.ns@, q_of(xs + ex), y) == ex[16 + i] by {
                    assert((xs + ex)[z + 16 + i] == ex[16 + i]);
                    assert(val(a0.ns@, q_of(xs + ex), v) == ex[16 + i]);
                    assert(part_held(u2.res@[i as int], ex[16 + i], ex));
                    vstd::arithmetic::div_mod::lemma_small_mod(ex[16 + i] as nat, pow2(8 * n as nat));
                }
            }
            Some(y)
        },
        Rl::Reg { d, s: sh } => {
            if sh >= 8 { return None; }
            let g = if d { vs[2] } else { vs[0] };
            let ghost gi = if d { 2int } else { 0int };
            proof { assert(vs@[gi] < a0.ns@.len()); }
            let k = konst(a, 8 * sh as u64);
            let ghost a1 = *a;
            let t = bin(a, Op::Shr, g, k, 8);
            let ghost a2 = *a;
            let y = low(a, n, t);
            proof {
                lemma_ext_trans(a0, a1, a2);
                lemma_ext_trans(a0, a2, *a);
                assert forall|xs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(*u, *s, *u2, xs, ex) implies val(a.ns@, q_of(xs + ex), y) == ex[16 + i] by {
                    let q = q_of(xs + ex);
                    assert((xs + ex)[z + gi] == ex[gi]);
                    assert(val(a0.ns@, q, g) == ex[gi]);
                    lemma_ext_val(a0, a1, q, g);
                    assert(val(a1.ns@, q, k) == 8 * sh);
                    assert(val(a2.ns@, q, t) == op_val(Op::Shr, ex[gi], (8 * sh) as u64));
                    assert(part_held(u2.res@[i as int], ex[16 + i], ex));
                    lemma_part_reg(ex[gi], sh, p.n as nat);
                    crate::tv_step_rot::lemma_shr_val(ex[gi], (8 * sh) as u64);
                }
            }
            Some(y)
        },
    }
}

/// `val(t) == v` is one more fact.
proof fn lemma_told_push(u: Fun, s: Site, u2: Fun, ns: Seq<Node>, fs: Seq<Fact>, f: Fact)
    requires facts_told(u, s, u2, ns, fs), forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) ==> val(ns, q_of(vs + ex), f.t) == f.v,
    ensures facts_told(u, s, u2, ns, fs.push(f)),
{
    assert forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) implies facts_ok(ns, q_of(vs + ex), fs.push(f)) by {
        assert(facts_ok(ns, q_of(vs + ex), fs));
        assert forall|k: int| 0 <= k < fs.push(f).len() implies val(ns, q_of(vs + ex), (#[trigger] fs.push(f)[k]).t) == fs.push(f)[k].v by { if k < fs.len() { assert(fs[k] == fs.push(f)[k]); } }
    }
}

/// One bound of part `i`, whose term is `y`, as a fact. `up`: the upper one.
fn told_one(u: &Fun, s: &Site, u2: &Fun, a: &mut Arena, facts: &mut Vec<Fact>, i: usize, y: usize, up: bool)
    requires old(a).wf(), i < u2.res@.len(), old(a).has(y), is_part(*u, *s, *u2, old(a).ns@, i as int, y), facts_in(old(a).ns@, old(facts)@), facts_told(*u, *s, *u2, old(a).ns@, old(facts)@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, final(facts)@), facts_told(*u, *s, *u2, final(a).ns@, final(facts)@),
{
    let ghost a0 = *a;
    let ghost f0 = facts@;
    proof { lemma_ext_same(a0); }
    let p = &u2.res[i];
    if (up && p.hi == u64::MAX) || (!up && p.lo == 0) { return; }
    // `y < hi + 1`; `y != 0`, or not `y < lo`
    let c = if up { p.hi + 1 } else if p.lo == 1 { 0 } else { p.lo };
    let op = if !up && p.lo == 1 { Op::Eq } else { Op::Lt };
    let k = konst(a, c);
    let ghost a1 = *a;
    proof { lemma_ext_val(a0, a1, rho0(), y); }
    let t = bin(a, op, y, k, 8);
    let f = Fact { t, v: if up { 1 } else { 0 } };
    facts.push(f);
    proof {
        lemma_ext_trans(a0, a1, *a);
        crate::tv_cut::lemma_facts_ext(a0, *a, f0);
        assert forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(*u, *s, *u2, vs, ex) implies val(a.ns@, q_of(vs + ex), t) == f.v by {
            let q = q_of(vs + ex);
            assert(val(a0.ns@, q, y) == ex[16 + i]);
            lemma_ext_val(a0, a1, q, y);
            assert(part_held(u2.res@[i as int], ex[16 + i], ex));
        }
        assert forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(*u, *s, *u2, vs, ex) implies facts_ok(a.ns@, q_of(vs + ex), f0) by { assert(facts_ok(a0.ns@, q_of(vs + ex), f0)); }
        lemma_told_push(*u, *s, *u2, a.ns@, f0, f);
    }
}

/// The site's facts, and between which bounds each part of the result is.
fn told(u: &Fun, s: &Site, u2: &Fun, a: &mut Arena, vs: &Vec<usize>, facts: &mut Vec<Fact>)
    requires
        old(a).wf(), vs@.len() == 16 + u2.res@.len(), V_CUT + s.nv + 16 + u2.res@.len() <= usize::MAX, vars_at_z(old(a).ns@, vs@, V_CUT + s.nv), facts_in(old(a).ns@, old(facts)@),
        facts_told(*u, *s, *u2, old(a).ns@, old(facts)@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, final(facts)@), facts_told(*u, *s, *u2, final(a).ns@, final(facts)@),
{
    let ghost a0 = *a;
    proof { lemma_ext_same(a0); }
    let mut i: usize = 0;
    while i < u2.res.len()
        invariant
            i <= u2.res@.len(), a0 == *old(a), a.wf(), ext(a0, *a), vs@.len() == 16 + u2.res@.len(), V_CUT + s.nv + 16 + u2.res@.len() <= usize::MAX, vars_at_z(a0.ns@, vs@, V_CUT + s.nv),
            facts_in(a.ns@, facts@), facts_told(*u, *s, *u2, a.ns@, facts@),
        decreases u2.res@.len() - i,
    {
        if u2.res[i].lo != 0 || u2.res[i].hi != u64::MAX {
            let ghost a1 = *a;
            proof { lemma_vars_ext(a0, a1, vs@, V_CUT + s.nv); }
            let y = part_term(u, s, u2, a, vs, i);
            let ghost a2 = *a;
            proof {
                lemma_ext_trans(a0, a1, a2);
                crate::tv_cut::lemma_facts_ext(a1, a2, facts@);
                assert forall|xs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(*u, *s, *u2, xs, ex) implies facts_ok(a2.ns@, q_of(xs + ex), facts@) by { assert(facts_ok(a1.ns@, q_of(xs + ex), facts@)); }
            }
            if let Some(y) = y {
                told_one(u, s, u2, a, facts, i, y, false);
                let ghost a3 = *a;
                proof {
                    lemma_ext_trans(a0, a2, a3);
                    lemma_ext_val(a2, a3, rho0(), y);
                    assert forall|xs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(*u, *s, *u2, xs, ex) implies val(a3.ns@, q_of(xs + ex), y) == ex[16 + i] by {
                        assert(val(a2.ns@, q_of(xs + ex), y) == ex[16 + i]);
                        lemma_ext_val(a2, a3, q_of(xs + ex), y);
                    }
                }
                told_one(u, s, u2, a, facts, i, y, true);
                proof { lemma_ext_trans(a0, a3, *a); }
            }
        }
        i += 1;
    }
}

proof fn lemma_vars_ext(a: Arena, b: Arena, vs: Seq<usize>, z: int)
    requires ext(a, b), vars_at_z(a.ns@, vs, z),
    ensures vars_at_z(b.ns@, vs, z),
{
}

// ---- the parts in the area ----

/// Every slot of `stk` and every write of `log` is what is there.
pub open spec fn area_ok(u: Fun, s: Site, u2: Fun, ns: Seq<Node>, stk: Seq<Slot>, log: Seq<Wr>) -> bool {
    forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) ==> {
        &&& forall|j: int| 0 <= j < stk.len() ==> slot_back(s, u2, ns, q_of(vs + ex), #[trigger] stk[j])
        &&& forall|j: int| 0 <= j < log.len() ==> wr_back(s, u2, ns, q_of(vs + ex), #[trigger] log[j])
    }
}

proof fn lemma_area_ext(u: Fun, s: Site, u2: Fun, a: Arena, b: Arena, stk: Seq<Slot>, log: Seq<Wr>)
    requires ext(a, b), s.area < a.ns@.len(), area_ok(u, s, u2, a.ns@, stk, log), log_in(a.ns@, log),
    ensures area_ok(u, s, u2, b.ns@, stk, log), log_in(b.ns@, log),
{
    lemma_lmem_ext(a, b, rho0(), log);
    assert forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) implies ({
        &&& forall|j: int| 0 <= j < stk.len() ==> slot_back(s, u2, b.ns@, q_of(vs + ex), #[trigger] stk[j])
        &&& forall|j: int| 0 <= j < log.len() ==> wr_back(s, u2, b.ns@, q_of(vs + ex), #[trigger] log[j])
    }) by {
        let q = q_of(vs + ex);
        lemma_ext_val(a, b, q, s.area);
        assert forall|j: int| 0 <= j < stk.len() implies slot_back(s, u2, b.ns@, q, #[trigger] stk[j]) by {
            let k = stk[j];
            assert(slot_back(s, u2, a.ns@, q, k));
            if !(s.m.stk@.contains(k) && k.t < s.a.ns@.len()) {
                let i = choose|i: int| #[trigger] in_area(s, u2, a.ns@, q, i, k.n, k.t, q.vars[V_RSP as int] - k.off);
                assert(in_area(s, u2, b.ns@, q, i, k.n, k.t, q.vars[V_RSP as int] - k.off));
            }
        }
        assert forall|j: int| 0 <= j < log.len() implies wr_back(s, u2, b.ns@, q, #[trigger] log[j]) by {
            let w = log[j];
            assert(wr_in(a.ns@, w));
            lemma_ext_val(a, b, q, w.at);
            assert(wr_back(s, u2, a.ns@, q, w));
            if exists|i: int| #[trigger] is_kept(s, a.ns@, q, i, w) {
                let i = choose|i: int| #[trigger] is_kept(s, a.ns@, q, i, w);
                assert(is_kept(s, b.ns@, q, i, w));
            } else if exists|i: int| #[trigger] is_bare(s, a.ns@, q, i, w) {
                let i = choose|i: int| #[trigger] is_bare(s, a.ns@, q, i, w);
                assert(is_bare(s, b.ns@, q, i, w));
            } else {
                let i = choose|i: int| #[trigger] in_area(s, u2, a.ns@, q, i, w.n, w.t, val(a.ns@, q, w.at) as int);
                assert(in_area(s, u2, b.ns@, q, i, w.n, w.t, val(b.ns@, q, w.at) as int));
            }
        }
    }
}

/// The site's slots.
fn site_stk(s: &Site) -> (r: Option<Vec<Slot>>)
    ensures r matches Some(k) ==> k@ == s.m.stk@ && forall|j: int| 0 <= j < k@.len() ==> (#[trigger] k@[j]).t < s.a.ns@.len(),
{
    let mut r: Vec<Slot> = Vec::new();
    while r.len() < s.m.stk.len()
        invariant r@.len() <= s.m.stk@.len(), r@ == s.m.stk@.take(r@.len() as int), forall|j: int| 0 <= j < r@.len() ==> (#[trigger] r@[j]).t < s.a.ns@.len(),
        decreases s.m.stk@.len() - r@.len(),
    {
        let k = s.m.stk[r.len()];
        if k.t >= s.a.ns.len() { return None; }
        let ghost r0 = r@;
        r.push(k);
        proof { assert(s.m.stk@.take(r0.len() as int + 1) =~= r0.push(k)); }
    }
    proof { assert(s.m.stk@.take(r@.len() as int) =~= s.m.stk@); }
    Some(r)
}

/// Part `i`, `o` bytes into the area, as a slot, `d` bytes below the return address, or as the write `w`.
proof fn lemma_area_slot(u: Fun, s: Site, u2: Fun, ns: Seq<Node>, rsp: usize, i: int, o: u64, n: u8, x: usize, d: u64)
    requires
        0 <= i < u2.res@.len(), n_ok(n), u2.res@[i].n == n, u2.res@[i].at == Rl::Area(o), u2.area matches Some(z) && o + n <= z, x < ns.len(), ns[x as int] == Node::Var((V_CUT + s.nv + 16 + i) as usize),
        rsp < ns.len(), ns[rsp as int] == Node::Var(V_RSP), forall|q: Rho| #[trigger] val(ns, q, rsp) == wrap(val(ns, q, s.area) + d), o <= d <= u.g.stk, forall|q: Rho| #[trigger] val(ns, q, s.area) == val(s.a.ns@, q, s.area),
        plain(s.a.ns@), vars_under(s.a.ns@, V_CUT + s.nv),
    ensures forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) ==> slot_back(s, u2, ns, q_of(vs + ex), Slot { off: (d - o) as u64, n, t: x }),
{
    assert forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) implies slot_back(s, u2, ns, q_of(vs + ex), Slot { off: (d - o) as u64, n, t: x }) by {
        let q = q_of(vs + ex);
        assert(q.vars[V_RSP as int] == vs[V_RSP as int]);
        assert(val(ns, q, rsp) == vs[V_RSP as int]);
        lemma_more_vars(s.a.ns@, vs, ex, q, s.area);
        let ar = val(ns, q, s.area);
        assert(vs[V_RSP as int] - d == ar) by { lemma_no_wrap(vs[V_RSP as int], ar, d); }
        let k = Slot { off: (d - o) as u64, n, t: x };
        assert(k.off == d - o);
        assert(in_area(s, u2, ns, q, i, k.n, k.t, q.vars[V_RSP as int] - k.off));
    }
}

proof fn lemma_no_wrap(r: u64, y: u64, d: u64)
    requires r == wrap(y + d), d <= r,
    ensures r - d == y,
{
}

proof fn lemma_area_wr(u: Fun, s: Site, u2: Fun, ns: Seq<Node>, i: int, o: u64, n: u8, x: usize, at: usize)
    requires
        0 <= i < u2.res@.len(), n_ok(n), u2.res@[i].n == n, u2.res@[i].at == Rl::Area(o), u2.area matches Some(z) && o + n <= z, x < ns.len(), ns[x as int] == Node::Var((V_CUT + s.nv + 16 + i) as usize),
        forall|q: Rho| #[trigger] val(ns, q, at) == wrap(val(ns, q, s.area) + o), forall|q: Rho| #[trigger] val(ns, q, s.area) == val(s.a.ns@, q, s.area),
        plain(s.a.ns@), vars_under(s.a.ns@, V_CUT + s.nv),
    ensures forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) ==> wr_back(s, u2, ns, q_of(vs + ex), Wr { at, n, t: x }),
{
    assert forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) implies wr_back(s, u2, ns, q_of(vs + ex), Wr { at, n, t: x }) by {
        let q = q_of(vs + ex);
        lemma_more_vars(s.a.ns@, vs, ex, q, s.area);
        let ar = val(ns, q, s.area);
        assert(ar + n + o <= u64::MAX);
        assert(val(ns, q, at) == wrap(ar + o) && wrap(ar + o) == ar + o);
        let w = Wr { at, n, t: x };
        assert(in_area(s, u2, ns, q, i, w.n, w.t, val(ns, q, w.at) as int));
    }
}

/// The parts of the result in the area, added to `stk`, or the writes; `own`: the result goes to an object of the function's own.
fn areas(u: &Fun, s: &Site, u2: &Fun, a: &mut Arena, vs: &Vec<usize>, stk: &mut Vec<Slot>, own: bool) -> (r: Option<Vec<Wr>>)
    requires
        old(a).wf(), ext(s.a, *old(a)), s.a.has(s.area), plain(s.a.ns@), vars_under(s.a.ns@, V_CUT + s.nv), vs@.len() == 16 + u2.res@.len(), V_CUT + s.nv + 16 + u2.res@.len() <= usize::MAX,
        vars_at_z(old(a).ns@, vs@, V_CUT + s.nv), old(stk)@ == s.m.stk@, forall|j: int| 0 <= j < old(stk)@.len() ==> (#[trigger] old(stk)@[j]).t < s.a.ns@.len(),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(log) ==> log_in(final(a).ns@, log@) && area_ok(*u, *s, *u2, final(a).ns@, final(stk)@, log@),
{
    let ghost a0 = *a;
    let rsp = intern(a, Node::Var(V_RSP));
    let ghost a1 = *a;
    let mut log: Vec<Wr> = Vec::new();
    let mut i: usize = 0;
    proof { lemma_ext_trans(s.a, a0, a1); lemma_vars_ext(a0, a1, vs@, V_CUT + s.nv); }
    while i < u2.res.len()
        invariant
            i <= u2.res@.len(), a0 == *old(a), a1.wf(), a.wf(), ext(a0, a1), ext(a1, *a), ext(s.a, a1), s.a.has(s.area), plain(s.a.ns@), vars_under(s.a.ns@, V_CUT + s.nv), vs@.len() == 16 + u2.res@.len(),
            V_CUT + s.nv + 16 + u2.res@.len() <= usize::MAX, vars_at_z(a1.ns@, vs@, V_CUT + s.nv), a1.has(rsp), a1.ns@[rsp as int] == Node::Var(V_RSP),
            log_in(a.ns@, log@), area_ok(*u, *s, *u2, a.ns@, stk@, log@),
        decreases u2.res@.len() - i,
    {
        let p = &u2.res[i];
        let ghost a2 = *a;
        let (stk0, log0) = (Ghost(stk@), Ghost(log@));
        proof {
            lemma_ext_trans(s.a, a1, a2);
            lemma_vars_ext(a1, a2, vs@, V_CUT + s.nv);
            assert(vs@[16 + i] < a2.ns@.len());
            assert forall|q: Rho| #[trigger] val(a2.ns@, q, s.area) == val(s.a.ns@, q, s.area) by { lemma_ext_val(s.a, a2, q, s.area); }
        }
        let un = match p.k { Rk::Un => true, _ => false };
        if let Rl::Area(o) = p.at {
            if !un {
                if !(p.n == 1 || p.n == 2 || p.n == 4 || p.n == 8) { return None; }
                let n = p.n as u8;
                match u2.area { Some(z) => if o > z || n as u64 > z - o { return None; }, None => return None }
                // two locals in the same bytes: what is there is to go to the one that others see
                let d = if own { match x_off(a, rsp, s.area) { Some(d) if o < d && n as u64 <= d - o && !crate::tv_step_opnd::holes_x(&u.hs, d - o, n) => None, d => d } } else { None };
                let x = vs[16 + i];
                match d {
                    Some(d) => {
                        if o > d || d > u.g.stk { return None; }
                        proof { lemma_area_slot(*u, *s, *u2, a.ns@, rsp, i as int, o, n, x, d); }
                        stk.push(Slot { off: d - o, n, t: x });
                    },
                    None => {
                        let at = offset(a, s.area, o);
                        proof {
                            lemma_ext_trans(a1, a2, *a);
                            lemma_ext_trans(s.a, a2, *a);
                            assert forall|q: Rho| #[trigger] val(a.ns@, q, s.area) == val(s.a.ns@, q, s.area) by { lemma_ext_val(s.a, *a, q, s.area); }
                            assert forall|q: Rho| #[trigger] val(a.ns@, q, at) == wrap(val(a.ns@, q, s.area) + o) by { assert(val(a2.ns@, q, s.area) == val(s.a.ns@, q, s.area)); }
                            lemma_area_wr(*u, *s, *u2, a.ns@, i as int, o, n, x, at);
                            lemma_area_ext(*u, *s, *u2, a2, *a, stk0@, log0@);
                        }
                        log.push(Wr { at, n, t: x });
                    },
                }
                proof { lemma_area_push(*u, *s, *u2, a.ns@, stk0@, log0@, stk@, log@); }
            }
        }
        i += 1;
    }
    proof { lemma_ext_trans(a0, a1, *a); }
    Some(log)
}

/// One more slot or write.
proof fn lemma_area_push(u: Fun, s: Site, u2: Fun, ns: Seq<Node>, k0: Seq<Slot>, l0: Seq<Wr>, k1: Seq<Slot>, l1: Seq<Wr>)
    requires
        area_ok(u, s, u2, ns, k0, l0),
        k1 == k0 || (k1.len() == k0.len() + 1 && k1 == k0.push(k1.last()) && forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) ==> slot_back(s, u2, ns, q_of(vs + ex), k1.last())),
        l1 == l0 || (l1.len() == l0.len() + 1 && l1 == l0.push(l1.last()) && forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) ==> wr_back(s, u2, ns, q_of(vs + ex), l1.last())),
    ensures area_ok(u, s, u2, ns, k1, l1),
{
    assert forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) implies ({
        &&& forall|j: int| 0 <= j < k1.len() ==> slot_back(s, u2, ns, q_of(vs + ex), #[trigger] k1[j])
        &&& forall|j: int| 0 <= j < l1.len() ==> wr_back(s, u2, ns, q_of(vs + ex), #[trigger] l1[j])
    }) by {
        assert forall|j: int| 0 <= j < k1.len() implies slot_back(s, u2, ns, q_of(vs + ex), #[trigger] k1[j]) by { if j < k0.len() { assert(k1[j] == k0[j]); } }
        assert forall|j: int| 0 <= j < l1.len() implies wr_back(s, u2, ns, q_of(vs + ex), #[trigger] l1[j]) by { if j < l0.len() { assert(l1[j] == l0[j]); } }
    }
}

/// What the caller had written to its own area, added to `log`.
fn kept(u: &Fun, s: &Site, u2: &Fun, a: &mut Arena, Ghost(stk): Ghost<Seq<Slot>>, log: &mut Vec<Wr>) -> (r: bool)
    requires old(a).wf(), ext(s.a, *old(a)), s.area < s.a.ns@.len(), log_in(old(a).ns@, old(log)@), area_ok(*u, *s, *u2, old(a).ns@, stk, old(log)@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> log_in(final(a).ns@, final(log)@) && area_ok(*u, *s, *u2, final(a).ns@, stk, final(log)@),
{
    let ghost a0 = *a;
    let rdi = intern(a, Node::Var(V_GPR + 7));
    let ghost a1 = *a;
    proof { lemma_ext_trans(s.a, a0, a1); lemma_area_ext(*u, *s, *u2, a0, a1, stk, log@); }
    let mut i: usize = 0;
    while i < s.kept.len()
        invariant
            i <= s.kept@.len(), a0 == *old(a), a1.wf(), a.wf(), ext(a0, a1), ext(a1, *a), ext(s.a, a1), s.area < s.a.ns@.len(), a1.has(rdi), a1.ns@[rdi as int] == Node::Var((V_GPR + 7) as usize),
            log_in(a.ns@, log@), area_ok(*u, *s, *u2, a.ns@, stk, log@),
        decreases s.kept@.len() - i,
    {
        let k = &s.kept[i];
        if k.t >= s.a.ns.len() || !(k.n == 1 || k.n == 2 || k.n == 4 || k.n == 8) { proof { lemma_ext_trans(a0, a1, *a); } return false; }
        let ghost a2 = *a;
        let ghost l0 = log@;
        let at = offset(a, rdi, k.off);
        let w = Wr { at, n: k.n, t: k.t };
        log.push(w);
        proof {
            lemma_ext_trans(a1, a2, *a);
            lemma_ext_trans(s.a, a1, a2);
            lemma_area_ext(*u, *s, *u2, a2, *a, stk, l0);
            assert(wr_in(a.ns@, w));
            assert forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(*u, *s, *u2, vs, ex) implies wr_back(*s, *u2, a.ns@, q_of(vs + ex), log@.last()) by {
                let q = q_of(vs + ex);
                assert(val(a2.ns@, q, rdi) == q.vars[V_GPR + 7]);
                assert(is_kept(*s, a.ns@, q, i as int, w));
            }
            lemma_area_push(*u, *s, *u2, a.ns@, stk, l0, stk, log@);
        }
        i += 1;
    }
    proof { lemma_ext_trans(a0, a1, *a); }
    true
}

/// What it had written to bare places of its frame, added to `log`.
fn bares(u: &Fun, s: &Site, u2: &Fun, a: &mut Arena, Ghost(stk): Ghost<Seq<Slot>>, log: &mut Vec<Wr>) -> (r: bool)
    requires old(a).wf(), ext(s.a, *old(a)), s.area < s.a.ns@.len(), log_in(old(a).ns@, old(log)@), area_ok(*u, *s, *u2, old(a).ns@, stk, old(log)@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> log_in(final(a).ns@, final(log)@) && area_ok(*u, *s, *u2, final(a).ns@, stk, final(log)@),
{
    let ghost a0 = *a;
    let rsp = intern(a, Node::Var(V_RSP));
    let ghost a1 = *a;
    proof { lemma_ext_trans(s.a, a0, a1); lemma_area_ext(*u, *s, *u2, a0, a1, stk, log@); }
    let mut i: usize = 0;
    while i < s.bare.len()
        invariant
            i <= s.bare@.len(), a0 == *old(a), a1.wf(), a.wf(), ext(a0, a1), ext(a1, *a), ext(s.a, a1), s.area < s.a.ns@.len(), a1.has(rsp), a1.ns@[rsp as int] == Node::Var(V_RSP),
            log_in(a.ns@, log@), area_ok(*u, *s, *u2, a.ns@, stk, log@),
        decreases s.bare@.len() - i,
    {
        let k = &s.bare[i];
        if k.t >= s.a.ns.len() || !(k.n == 1 || k.n == 2 || k.n == 4 || k.n == 8) || k.off == 0 { proof { lemma_ext_trans(a0, a1, *a); } return false; }
        let ghost a2 = *a;
        let ghost l0 = log@;
        let at = offset(a, rsp, u64::MAX - k.off + 1);
        let w = Wr { at, n: k.n, t: k.t };
        log.push(w);
        proof {
            lemma_ext_trans(a1, a2, *a);
            lemma_ext_trans(s.a, a1, a2);
            lemma_area_ext(*u, *s, *u2, a2, *a, stk, l0);
            assert(wr_in(a.ns@, w));
            assert forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(*u, *s, *u2, vs, ex) implies wr_back(*s, *u2, a.ns@, q_of(vs + ex), log@.last()) by {
                let q = q_of(vs + ex);
                assert(val(a2.ns@, q, rsp) == q.vars[V_RSP as int]);
                assert(is_bare(*s, a.ns@, q, i as int, w));
            }
            lemma_area_push(*u, *s, *u2, a.ns@, stk, l0, stk, log@);
        }
        i += 1;
    }
    proof { lemma_ext_trans(a0, a1, *a); }
    true
}

// ---- the whole ----

/// What a site in the table is, whatever the valuation: the preconditions here.
pub open spec fn site_ok(s: Site) -> bool {
    &&& s.a.wf() && plain(s.a.ns@) && vars_under(s.a.ns@, V_CUT + s.nv) && s.m.g@.len() == 16 && forall|i: int| 0 <= i < 16 ==> #[trigger] s.m.g@[i] < s.a.ns@.len()
    &&& s.area < s.a.ns@.len() && facts_in(s.a.ns@, s.facts@) && crate::ef_cans::rds_in(s.a.ns@, s.cans@) && s.st.frs@.len() > 0 && st_in(s.a.ns@, s.st) && to_in(s.a.ns@, s.dest) && s.st.log@.len() == 0 && s.st.mark.1 == s.st.obs@.len()
}

/// The state after the return to `s` of `u2`, without that of MIR after the write of the result.
pub struct Aft { pub a: Arena, pub facts: Vec<Fact>, pub m: MS, pub st0: SSt, pub rs: Vec<Ck>, pub nv: usize, pub cans: Vec<crate::ef_act::Rd> }

pub open spec fn rets(s: Site, f: Aft, st: SSt) -> Rets { Rets { r: Stop { f: s.f, a: f.a, facts: f.facts, m: f.m, st, nv: f.nv, cans: f.cans }, st0: f.st0, rs: f.rs } }

/// **The state after the return.**
pub fn after(u: &Fun, s: &Site, u2: &Fun) -> (r: Option<Aft>)
    requires site_ok(*s),
    ensures r matches Some(f) ==> f.a.wf() && ext(s.a, f.a) && cks_in(f.a.ns@, f.rs@) && facts_in(f.a.ns@, f.facts@) && st_in(f.a.ns@, f.st0) && forall|st: SSt| takes(*u, *u2, *s, #[trigger] rets(*s, f, st)),
{
    let k = u2.res.len();
    if s.nv > usize::MAX - V_CUT || k > usize::MAX - 16 || 16 + k > usize::MAX - V_CUT - s.nv { return None; }
    let mut a = arena_clone(&s.a);
    let ghost a0 = a;
    let vs = more(&mut a, V_CUT + s.nv, 16 + k);
    let ghost a1 = a;
    let g = regs_of(s, u2, &vs);
    let own = match &s.dest { Some(SPl { p: PK::Own { .. }, .. }) => true, _ => false };
    let mut stk = match site_stk(s) { Some(k) => k, None => return None };
    let mut log = match areas(u, s, u2, &mut a, &vs, &mut stk, own) { Some(l) => l, None => return None };
    proof { lemma_ext_trans(s.a, a1, a); }
    let ghost a3 = a;
    if !kept(u, s, u2, &mut a, Ghost(stk@), &mut log) { return None; }
    let ghost a4 = a;
    proof { lemma_ext_trans(s.a, a3, a4); }
    if !bares(u, s, u2, &mut a, Ghost(stk@), &mut log) { return None; }
    let ghost a2 = a;
    proof { lemma_ext_trans(a3, a4, a2); lemma_ext_trans(a1, a3, a2); lemma_ext_trans(s.a, a1, a2); lemma_vars_ext(a1, a2, vs@, V_CUT + s.nv); }
    let rs = match chunks(u, s, u2, &mut a, &vs) { Some(r) => r, None => return None };
    let ghost a5 = a;
    let mut facts = facts_clone(&s.facts);
    proof {
        lemma_ext_trans(s.a, a2, a5);
        crate::tv_cut::lemma_facts_ext(s.a, a5, s.facts@);
        lemma_vars_ext(a2, a5, vs@, V_CUT + s.nv);
        lemma_first_told(*u, *s, *u2, a5);
    }
    told(u, s, u2, &mut a, &vs, &mut facts);
    if !plain_x(&a) { return None; }
    let mut st0 = st_copy(&s.st);
    let n = st0.frs.len();
    let fr = match st0.frs.pop() { Some(f) => f, None => return None };
    let next = match s.next { Some(b) => b, None => return None };
    st0.frs.push(SFr { bb: next, ..fr });
    let mut hs: Vec<Hole> = Vec::new();
    while hs.len() < u.hs.len()
        invariant hs@.len() <= u.hs@.len(), hs@ == u.hs@.take(hs@.len() as int),
        decreases u.hs@.len() - hs@.len(),
    {
        let h = u.hs[hs.len()];
        let ghost h0 = hs@;
        hs.push(Hole { off: h.off, n: h.n });
        proof { assert(u.hs@.take(h0.len() as int + 1) =~= h0.push(h)); }
    }
    proof { assert(u.hs@.take(hs@.len() as int) =~= u.hs@); }
    let m = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk, pc: s.m.pc, log, x: Vec::new(), hs };
    let f = Aft { a, facts, m, st0, rs, nv: s.nv + 16 + k, cans: crate::ef_cans::rds_clone(&s.cans) };
    proof {
        lemma_ext_trans(a2, a5, a);
        lemma_ext_trans(s.a, a2, a);
        lemma_vars_ext(a2, a, vs@, V_CUT + s.nv);
        lemma_area_ext(*u, *s, *u2, a2, a, stk@, log@);
        assert forall|j: int| 0 <= j < rs@.len() implies ck_in(a.ns@, #[trigger] rs@[j]) && chunk_ok(*u, *s, *u2, a.ns@, j, rs@[j]) by { lemma_chunk_ext(*u, *s, *u2, a5, a, j, rs@[j]); }
        lemma_st0(*s, f.st0, a);
        assert forall|st: SSt| takes(*u, *u2, *s, #[trigger] rets(*s, f, st)) by { lemma_takes_it(*u, *s, *u2, f, st, vs@); }
    }
    Some(f)
}

proof fn lemma_st0(s: Site, st0: SSt, a: Arena)
    requires
        s.next is Some, site_ok(s), ext(s.a, a), st0.log@.len() == 0, st0.frs@.len() == s.st.frs@.len(), st0.obs@.len() == s.st.obs@.len(), forall|i: int| 0 <= i < s.st.frs@.len() ==> fr_like(fr_on(s, i), #[trigger] st0.frs@[i]),
        forall|i: int| 0 <= i < s.st.obs@.len() ==> ob_like(s.st.obs@[i], #[trigger] st0.obs@[i]),
    ensures st_in(a.ns@, st0),
{
    assert forall|i: int| 0 <= i < st0.frs@.len() implies fr_in(a.ns@, #[trigger] st0.frs@[i]) by { assert(fr_in(s.a.ns@, s.st.frs@[i])); assert(fr_like(fr_on(s, i), st0.frs@[i])); }
    assert forall|i: int| 0 <= i < st0.obs@.len() implies cks_in(a.ns@, (#[trigger] st0.obs@[i]).cs@) by {
        assert(cks_in(s.a.ns@, s.st.obs@[i].cs@));
        assert(ob_like(s.st.obs@[i], st0.obs@[i]));
        assert forall|j: int| 0 <= j < st0.obs@[i].cs@.len() implies ck_in(a.ns@, #[trigger] st0.obs@[i].cs@[j]) by { assert(ck_in(s.a.ns@, s.st.obs@[i].cs@[j])); }
    }
}

/// The site's own facts hold after the call.
proof fn lemma_first_told(u: Fun, s: Site, u2: Fun, a: Arena)
    requires site_ok(s), ext(s.a, a),
    ensures facts_told(u, s, u2, a.ns@, s.facts@),
{
    assert forall|xs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, xs, ex) implies facts_ok(a.ns@, q_of(xs + ex), s.facts@) by {
        let q = q_of(xs + ex);
        assert forall|k: int| 0 <= k < s.facts@.len() implies val(a.ns@, q, (#[trigger] s.facts@[k]).t) == s.facts@[k].v by {
            let t = s.facts@[k].t;
            lemma_ext_val(s.a, a, q, t);
            lemma_more_vars(s.a.ns@, xs, ex, q, t);
        }
    }
}

proof fn lemma_takes_it(u: Fun, s: Site, u2: Fun, f: Aft, st: SSt, vs: Seq<usize>)
    requires
        site_ok(s), takes_at(u, u2, s, rets(s, f, st)), vars_at_z(f.a.ns@, vs, V_CUT + s.nv), facts_told(u, s, u2, f.a.ns@, f.facts@), chunks_ok(u, s, u2, f.a.ns@, f.rs@), area_ok(u, s, u2, f.a.ns@, f.m.stk@, f.m.log@),
    ensures takes(u, u2, s, rets(s, f, st)),
{
    let y = rets(s, f, st);
    assert forall|xs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, xs, ex) implies takes_in(s, u2, y, ex, q_of(xs + ex)) by {
        let q = q_of(xs + ex);
        assert(facts_ok(f.a.ns@, q, f.facts@));
        assert forall|i: int| 0 <= i < u2.res@.len() implies part_to(u2.res@[i], ex[16 + i], #[trigger] y.rs@[i], f.a.ns@, q) by { assert(chunk_ok(u, s, u2, f.a.ns@, i, f.rs@[i])); }
    }
    reveal(takes);
}

/// What the parts say, in a larger arena.
proof fn lemma_part_back(r: Rp, x: u64, c: Ck, a: Arena, b: Arena, q: Rho)
    requires ext(a, b), ck_in(a.ns@, c), part_to(r, x, c, a.ns@, q),
    ensures part_to(r, x, c, b.ns@, q),
{
    match c.k { CK::Int(t) | CK::Word(t) | CK::Nil(t) => { lemma_ext_val(a, b, q, t); }, _ => {} }
}

/// The write of the result has added terms to the arena, and made the state `y2.r.st`.
pub proof fn lemma_takes_ext(u: Fun, s: Site, u2: Fun, y: Rets, y2: Rets)
    requires
        takes(u, u2, s, y), ext(y.r.a, y2.r.a), y2.r.a.wf(), plain(y2.r.a.ns@), cks_in(y.r.a.ns@, y.rs@), facts_in(y.r.a.ns@, y.r.facts@), log_in(y.r.a.ns@, y.r.m.log@), s.area < s.a.ns@.len(),
        y2 == (Rets { r: Stop { a: y2.r.a, st: y2.r.st, ..y.r }, ..y }),
    ensures takes(u, u2, s, y2),
{
    reveal(takes);
    let (a, b) = (y.r.a, y2.r.a);
    assert(takes_at(u, u2, s, y2)) by { lemma_ext_trans(s.a, a, b); }
    assert(area_ok(u, s, u2, a.ns@, y.r.m.stk@, y.r.m.log@)) by {
        assert forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) implies ({
            &&& forall|j: int| 0 <= j < y.r.m.stk@.len() ==> slot_back(s, u2, a.ns@, q_of(vs + ex), #[trigger] y.r.m.stk@[j])
            &&& forall|j: int| 0 <= j < y.r.m.log@.len() ==> wr_back(s, u2, a.ns@, q_of(vs + ex), #[trigger] y.r.m.log@[j])
        }) by { assert(takes_in(s, u2, y, ex, q_of(vs + ex))); }
    }
    lemma_area_ext(u, s, u2, a, b, y.r.m.stk@, y.r.m.log@);
    assert forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) implies takes_in(s, u2, y2, ex, q_of(vs + ex)) by {
        let q = q_of(vs + ex);
        assert(takes_in(s, u2, y, ex, q));
        crate::tv_cut::lemma_facts_ext(a, b, y.r.facts@);
        assert forall|i: int| 0 <= i < u2.res@.len() implies part_to(u2.res@[i], ex[16 + i], #[trigger] y2.rs@[i], b.ns@, q) by { lemma_part_back(u2.res@[i], ex[16 + i], y.rs@[i], a, b, q); }
        assert(area_ok(u, s, u2, b.ns@, y.r.m.stk@, y.r.m.log@));
    }
}

} // verus!
