//! **The check of a return** (docs/x86/calls.md §2.4): `ef_ret::gives` decided for a node of a piece, which is past RET and, in MIR, in the last activation of the piece at the end of a
//! block that returns: the caller's registers are as they were, both logs agree, and the result, MIR's chunks `cs`, is where the table says. It may refuse a node that returns right.
#[cfg(verus_keep_ghost)]
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
use crate::ef_act::*;
use crate::ef_arrive::*;
use crate::ef_cut::*;
use crate::ef_join::*;
#[cfg(verus_keep_ghost)]
use crate::ef_logs::{lit, reads};
use crate::ef_logs::logs_same;
use crate::ef_ret::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap, MState};
use crate::tv_mem::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use crate::tv_words::offset;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

use crate::tv_mx::eq_under;

verus! {

// ---- a part of the result ----

proof fn lemma_low_byte(w: u64, n: nat, i: int)
    requires 0 <= i < n <= 8,
    ensures byte_of((w as nat % pow2(8 * n)) as u64, i) == byte_of(w, i), w as nat % pow2(8 * n) <= w,
    decreases n,
{
    lemma2_to64();
    lemma_pow2_adds(8, (8 * (n - 1)) as nat);
    lemma_pow2_pos((8 * (n - 1)) as nat);
    let z = pow2((8 * (n - 1)) as nat);
    vstd::arithmetic::div_mod::lemma_mod_breakdown(w as int, 256, z as int);
    vstd::arithmetic::div_mod::lemma_mod_decreases(w as nat, pow2(8 * n));
    let r = (w as nat % pow2(8 * n)) as u64;
    let k = (w as int / 256) % (z as int);
    assert(r == 256 * k + w % 256);
    assert(r % 256 == w % 256 && r / 256 == k);
    if i > 0 { lemma_low_byte(w / 256, (n - 1) as nat, i - 1); }
}

pub proof fn lemma_bmod(n: u8)
    requires n_ok(n),
    ensures bmod(n) == pow2(8 * n as nat),
{
    lemma2_to64();
}

/// The part's value as a term `x`.
pub open spec fn part_x(r: Rp, n0: Seq<Node>, fs: Seq<Fact>, m: MS, n1: Seq<Node>, x: usize) -> bool {
    forall|q: Rho| lit(q, None) && #[trigger] facts_ok(n0, q, fs) ==> val(n1, q, x) == part_at(r, regs(n0, q, m), lmem(n0, q, m.log@), q.vars[V_GPR + 7])
}

/// The bytes `s ..` of a register.
fn reg_part(a: &mut Arena, r: &Rp, d: bool, s: u8, Ghost(fs): Ghost<Seq<Fact>>, m: &MS, n: u8) -> (x: Option<usize>)
    requires old(a).wf(), r.at == (Rl::Reg { d, s }), n == r.n, n_ok(n), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < old(a).ns@.len(),
    ensures final(a).wf(), ext(*old(a), *final(a)), x matches Some(x) ==> final(a).has(x) && part_x(*r, old(a).ns@, fs, *m, final(a).ns@, x),
{
    if s >= 8 { return None; }
    let ghost a0 = *a;
    let g = if d { m.g[2] } else { m.g[0] };
    let k = konst(a, 8 * s as u64);
    let ghost a1 = *a;
    proof { lemma_ext_val(a0, a1, rho0(), g); }
    let y = bin(a, Op::Shr, g, k, 8);
    let ghost a2 = *a;
    let x = low(a, n, y);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        lemma_bmod(n);
        assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs) implies val(a.ns@, q, x) == part_at(*r, regs(a0.ns@, q, *m), lmem(a0.ns@, q, m.log@), q.vars[V_GPR + 7]) by {
            let w = val(a0.ns@, q, g);
            lemma_ext_val(a0, a1, q, g);
            assert(val(a2.ns@, q, y) == op_val(Op::Shr, w, (8 * s) as u64)) by { assert(val(a1.ns@, q, k) == 8 * s); }
            crate::tv_step_rot::lemma_shr_val(w, (8 * s) as u64);
            assert(regs(a0.ns@, q, *m)[if d { 2int } else { 0int }] == w);
        }
    }
    Some(x)
}

/// The bytes `o ..` of the area.
fn area_part(a: &mut Arena, bs: &Vec<usize>, r: &Rp, o: u64, fs: &Vec<Fact>, m: &MS, n: u8) -> (x: Option<usize>)
    requires old(a).wf(), entry_ids(old(a).ns@, bs@), r.at == Rl::Area(o), n == r.n, n_ok(n), facts_in(old(a).ns@, fs@), log_in(old(a).ns@, m.log@),
    ensures final(a).wf(), ext(*old(a), *final(a)), x matches Some(x) ==> final(a).has(x) && part_x(*r, old(a).ns@, fs@, *m, final(a).ns@, x),
{
    let ghost a0 = *a;
    proof { assert(bs@[V_GPR + 7] < a0.ns@.len()); }
    let p = offset(a, bs[V_GPR + 7], o);
    let ghost a1 = *a;
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, fs@); lemma_lmem_ext(a0, a1, rho0(), m.log@); }
    let x = crate::ef_logs::read(a, fs, &m.log, p, n);
    proof {
        lemma_ext_trans(a0, a1, *a);
        if x is Some { lemma_area_part(a0, a1, *a, bs@, *r, o, fs@, *m, n, p, x->Some_0); }
    }
    x
}

proof fn lemma_area_part(a0: Arena, a1: Arena, a2: Arena, bs: Seq<usize>, r: Rp, o: u64, fs: Seq<Fact>, m: MS, n: u8, p: usize, x: usize)
    requires
        ext(a0, a1), entry_ids(a0.ns@, bs), r.at == Rl::Area(o), n == r.n, facts_in(a0.ns@, fs), log_in(a0.ns@, m.log@), forall|q: Rho| #[trigger] val(a1.ns@, q, p) == wrap(val(a0.ns@, q, bs[V_GPR + 7]) + o),
        reads(a1.ns@, fs, m.log@, p, n, a2.ns@, x),
    ensures part_x(r, a0.ns@, fs, m, a2.ns@, x),
{
    crate::tv_cut::lemma_facts_ext(a0, a1, fs);
    assert forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a0.ns@, q, fs) implies val(a2.ns@, q, x) == part_at(r, regs(a0.ns@, q, m), lmem(a0.ns@, q, m.log@), q.vars[V_GPR + 7]) by {
        let (lay, s0) = choose|lay: Layout, s0: MState| #[trigger] pin(q, lay, s0);
        lemma_lmem_ext(a0, a1, q, m.log@);
        assert(facts_ok(a1.ns@, q, fs));
        assert(val(a0.ns@, q, bs[V_GPR + 7]) == q.vars[V_GPR + 7]);
        assert(val(a1.ns@, q, p) == wrap(q.vars[V_GPR + 7] + o));
        assert(pin(q, lay, s0));
        reveal(reads);
    }
}

/// `part_is` where the facts hold.
#[verifier::opaque]
pub open spec fn part_ok(r: Rp, ns: Seq<Node>, fs: Seq<Fact>, m: MS, c: Ck) -> bool {
    forall|q: Rho| lit(q, None) && #[trigger] facts_ok(ns, q, fs) ==> part_is(r, part_at(r, regs(ns, q, m), lmem(ns, q, m.log@), q.vars[V_GPR + 7]), c, ns, q)
}

proof fn lemma_part_same(a0: Arena, a1: Arena, a2: Arena, r: Rp, fs: Seq<Fact>, m: MS, t: usize, x: usize, y: usize)
    requires
        ext(a0, a1), ext(a1, a2), a0.has(t), a1.has(x), facts_in(a0.ns@, fs), part_x(r, a0.ns@, fs, m, a1.ns@, x), n_ok(r.n as u8), r.n <= 8,
        forall|q: Rho| #[trigger] val(a2.ns@, q, y) == val(a1.ns@, q, t) as nat % bmod(r.n as u8), forall|q: Rho| #[trigger] facts_ok(a2.ns@, q, fs) ==> val(a2.ns@, q, x) == val(a2.ns@, q, y),
    ensures
        forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a0.ns@, q, fs) ==> low_same(part_at(r, regs(a0.ns@, q, m), lmem(a0.ns@, q, m.log@), q.vars[V_GPR + 7]), val(a0.ns@, q, t), r.n as nat),
{
    lemma_ext_trans(a0, a1, a2);
    crate::tv_cut::lemma_facts_ext(a0, a2, fs);
    lemma_bmod(r.n as u8);
    assert forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a0.ns@, q, fs) implies low_same(part_at(r, regs(a0.ns@, q, m), lmem(a0.ns@, q, m.log@), q.vars[V_GPR + 7]), val(a0.ns@, q, t), r.n as nat) by {
        let w = val(a0.ns@, q, t);
        lemma_ext_val(a1, a2, q, x);
        lemma_ext_val(a0, a1, q, t);
        assert(facts_ok(a2.ns@, q, fs));
        let z = part_at(r, regs(a0.ns@, q, m), lmem(a0.ns@, q, m.log@), q.vars[V_GPR + 7]);
        assert(z == val(a2.ns@, q, y));
        lemma_low_all(w, z, r.n as nat);
    }
}

pub proof fn lemma_low_all(w: u64, z: u64, n: nat)
    requires n <= 8, z == w as nat % pow2(8 * n),
    ensures low_same(z, w, n),
{
    assert forall|i: int| 0 <= i < n implies #[trigger] byte_of(z, i) == byte_of(w, i) by { lemma_low_byte(w, n, i); }
}

/// The low `n` bytes of `t` are the part.
fn part_same(a: &mut Arena, bs: &Vec<usize>, r: &Rp, fs: &Vec<Fact>, m: &MS, t: usize) -> (b: bool)
    requires
        old(a).wf(), old(a).has(t), entry_ids(old(a).ns@, bs@), facts_in(old(a).ns@, fs@), log_in(old(a).ns@, m.log@), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < old(a).ns@.len(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        b ==> n_ok(r.n as u8) && r.n <= 8 && forall|q: Rho| lit(q, None) && #[trigger] facts_ok(old(a).ns@, q, fs@)
            ==> low_same(part_at(*r, regs(old(a).ns@, q, *m), lmem(old(a).ns@, q, m.log@), q.vars[V_GPR + 7]), val(old(a).ns@, q, t), r.n as nat),
{
    let ghost a0 = *a;
    if !(r.n == 1 || r.n == 2 || r.n == 4 || r.n == 8) { return false; }
    let n = r.n as u8;
    let x = match r.at { Rl::Reg { d, s } => reg_part(a, r, d, s, Ghost(fs@), m, n), Rl::Area(o) => area_part(a, bs, r, o, fs, m, n) };
    let x = match x { Some(x) => x, None => return false };
    let ghost a1 = *a;
    proof { lemma_ext_val(a0, a1, rho0(), t); }
    let y = low(a, n, t);
    proof { lemma_ext_trans(a0, a1, *a); lemma_ext_val(a1, *a, rho0(), x); crate::tv_cut::lemma_facts_ext(a0, *a, fs@); }
    let ghost a2 = *a;
    let b = crate::ef_same::same_val(a, fs, x, y, crate::ef_same::NEST);
    proof {
        lemma_ext_trans(a0, a2, *a);
        if b { lemma_part_same(a0, a1, a2, *r, fs@, *m, t, x, y); }
    }
    b
}

fn part_join(a: &mut Arena, bs: &Vec<usize>, r: &Rp, fs: &Vec<Fact>, m: &MS, c: &Ck) -> (b: bool)
    requires
        old(a).wf(), ck_in(old(a).ns@, *c), entry_ids(old(a).ns@, bs@), facts_in(old(a).ns@, fs@), log_in(old(a).ns@, m.log@), m.g@.len() == 16,
        forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < old(a).ns@.len(),
    ensures final(a).wf(), ext(*old(a), *final(a)), b ==> part_ok(*r, old(a).ns@, fs@, *m, *c),
{
    let ghost a0 = *a;
    proof { lemma_ext_same(a0); }
    if !within(a, bs, r, fs, m) { return false; }
    let ghost a1 = *a;
    proof { lemma_in_ext(a0, a1, bs@, fs@, *m, seq![*c]); assert(ck_in(a1.ns@, seq![*c][0])); }
    let b = part_like(a, bs, r, fs, m, c);
    proof { lemma_ext_trans(a0, a1, *a); if b { lemma_part_both(a0, a1, *r, fs@, *m, *c); } }
    b
}

/// The part's number is between its bounds.
pub closed spec fn part_in(r: Rp, ns: Seq<Node>, fs: Seq<Fact>, m: MS) -> bool {
    forall|q: Rho| lit(q, None) && #[trigger] facts_ok(ns, q, fs) ==> r.lo <= part_at(r, regs(ns, q, m), lmem(ns, q, m.log@), q.vars[V_GPR + 7]) <= r.hi
}

fn within(a: &mut Arena, bs: &Vec<usize>, r: &Rp, fs: &Vec<Fact>, m: &MS) -> (b: bool)
    requires
        old(a).wf(), entry_ids(old(a).ns@, bs@), facts_in(old(a).ns@, fs@), log_in(old(a).ns@, m.log@), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < old(a).ns@.len(),
    ensures final(a).wf(), ext(*old(a), *final(a)), b ==> part_in(*r, old(a).ns@, fs@, *m),
{
    let ghost a0 = *a;
    proof { lemma_ext_same(a0); }
    if r.lo == 0 && r.hi == u64::MAX { return true; }
    if !(r.n == 1 || r.n == 2 || r.n == 4 || r.n == 8) { return false; }
    let n = r.n as u8;
    let x = match r.at { Rl::Reg { d, s } => reg_part(a, r, d, s, Ghost(fs@), m, n), Rl::Area(o) => area_part(a, bs, r, o, fs, m, n) };
    let x = match x { Some(x) => x, None => return false };
    proof { crate::tv_cut::lemma_facts_ext(a0, *a, fs@); }
    let (l, h) = range(a, fs, x);
    if r.lo <= l && h <= r.hi {
        proof {
            assert forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a0.ns@, q, fs@) implies r.lo <= part_at(*r, regs(a0.ns@, q, *m), lmem(a0.ns@, q, m.log@), q.vars[V_GPR + 7]) <= r.hi by {
                assert(facts_ok(a.ns@, q, fs@));
                assert(l <= val(a.ns@, q, x) <= h);
            }
        }
        return true;
    }
    false
}

/// `part_ok` but for the bounds.
pub closed spec fn part_alike(r: Rp, ns: Seq<Node>, fs: Seq<Fact>, m: MS, c: Ck) -> bool { part_ok(Rp { lo: 0, hi: u64::MAX, ..r }, ns, fs, m, c) }

proof fn lemma_part_both(a0: Arena, a1: Arena, r: Rp, fs: Seq<Fact>, m: MS, c: Ck)
    requires
        ext(a0, a1), facts_in(a0.ns@, fs), log_in(a0.ns@, m.log@), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a0.ns@.len(), ck_in(a0.ns@, c), part_in(r, a0.ns@, fs, m),
        part_alike(r, a1.ns@, fs, m, c),
    ensures part_ok(r, a0.ns@, fs, m, c),
{
    let r0 = Rp { lo: 0, hi: u64::MAX, ..r };
    lemma_part_back(a0, a1, r0, fs, m, c);
    reveal(part_ok);
    assert forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a0.ns@, q, fs) implies part_is(r, part_at(r, regs(a0.ns@, q, m), lmem(a0.ns@, q, m.log@), q.vars[V_GPR + 7]), c, a0.ns@, q) by {
        assert(part_is(r0, part_at(r0, regs(a0.ns@, q, m), lmem(a0.ns@, q, m.log@), q.vars[V_GPR + 7]), c, a0.ns@, q));
    }
}

fn part_like(a: &mut Arena, bs: &Vec<usize>, r: &Rp, fs: &Vec<Fact>, m: &MS, c: &Ck) -> (b: bool)
    requires
        old(a).wf(), ck_in(old(a).ns@, *c), entry_ids(old(a).ns@, bs@), facts_in(old(a).ns@, fs@), log_in(old(a).ns@, m.log@), m.g@.len() == 16,
        forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < old(a).ns@.len(),
    ensures final(a).wf(), ext(*old(a), *final(a)), b ==> part_alike(*r, old(a).ns@, fs@, *m, *c),
{
    let ghost a0 = *a;
    proof { reveal(part_ok); lemma_ext_same(a0); }
    if c.n != r.n { return false; }
    match (r.k, c.k) {
        (Rk::Un, CK::Un) => true,
        (Rk::Int, CK::Un) => r.n <= 8,
        (Rk::Word, CK::Un) => r.n == 8,
        (Rk::Int, CK::Int(t)) => part_same(a, bs, r, fs, m, t),
        (Rk::Word, CK::Word(t)) => r.n == 8 && part_same(a, bs, r, fs, m, t),
        (Rk::Word, CK::Int(t)) => r.n == 8 && part_same(a, bs, r, fs, m, t),
        _ => false,
    }
}

pub proof fn lemma_ext_same(a: Arena)
    ensures ext(a, a),
{
}

pub proof fn lemma_in_ext(a: Arena, b: Arena, bs: Seq<usize>, fs: Seq<Fact>, m: MS, cs: Seq<Ck>)
    requires ext(a, b), entry_ids(a.ns@, bs), facts_in(a.ns@, fs), log_in(a.ns@, m.log@), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len(), cks_in(a.ns@, cs),
    ensures entry_ids(b.ns@, bs), facts_in(b.ns@, fs), log_in(b.ns@, m.log@), forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < b.ns@.len(), cks_in(b.ns@, cs),
{
    crate::tv_cut::lemma_facts_ext(a, b, fs);
    lemma_lmem_ext(a, b, rho0(), m.log@);
    assert forall|i: int| 0 <= i < cs.len() implies ck_in(b.ns@, #[trigger] cs[i]) by { assert(ck_in(a.ns@, cs[i])); }
}

proof fn lemma_part_back(a: Arena, b: Arena, r: Rp, fs: Seq<Fact>, m: MS, c: Ck)
    requires ext(a, b), facts_in(a.ns@, fs), log_in(a.ns@, m.log@), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len(), ck_in(a.ns@, c), part_ok(r, b.ns@, fs, m, c),
    ensures part_ok(r, a.ns@, fs, m, c),
{
    reveal(part_ok);
    crate::tv_cut::lemma_facts_ext(a, b, fs);
    assert forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a.ns@, q, fs) implies part_is(r, part_at(r, regs(a.ns@, q, m), lmem(a.ns@, q, m.log@), q.vars[V_GPR + 7]), c, a.ns@, q) by {
        assert(facts_ok(b.ns@, q, fs));
        lemma_lmem_ext(a, b, q, m.log@);
        assert(regs(a.ns@, q, m) =~= regs(b.ns@, q, m)) by { assert forall|i: int| 0 <= i < 16 implies val(a.ns@, q, #[trigger] m.g@[i]) == val(b.ns@, q, m.g@[i]) by { lemma_ext_val(a, b, q, m.g@[i]); } }
        match c.k { CK::Int(t) | CK::Word(t) | CK::Nil(t) => { lemma_ext_val(a, b, q, t); }, _ => {} }
    }
}

/// Between which bounds each part of the result is at a return, for the producer of the table: nothing is claimed of them here.
pub fn between(a: &Arena, bs: &Vec<usize>, res: &Vec<Rp>, fs: &Vec<Fact>, m: &MS) -> (v: Vec<(u64, u64)>)
    requires a.wf(), entry_ids(a.ns@, bs@), facts_in(a.ns@, fs@), log_in(a.ns@, m.log@), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len(),
{
    let mut b = crate::tv_seg::arena_clone(a);
    let ghost a0 = b;
    proof { lemma_ext_same(a0); }
    let mut v: Vec<(u64, u64)> = Vec::new();
    let mut k: usize = 0;
    while k < res.len()
        invariant
            k <= res@.len(), b.wf(), ext(a0, b), a0.ns@ == a.ns@, entry_ids(a0.ns@, bs@), facts_in(a0.ns@, fs@), log_in(a0.ns@, m.log@), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a0.ns@.len(),
        decreases res@.len() - k,
    {
        let r = &res[k];
        let mut z = (0u64, u64::MAX);
        if r.n == 1 || r.n == 2 || r.n == 4 || r.n == 8 {
            let ghost a1 = b;
            proof { lemma_in_ext(a0, a1, bs@, fs@, *m, seq![]); }
            let x = match r.at { Rl::Reg { d, s } => reg_part(&mut b, r, d, s, Ghost(fs@), m, r.n as u8), Rl::Area(o) => area_part(&mut b, bs, r, o, fs, m, r.n as u8) };
            proof { lemma_ext_trans(a0, a1, b); crate::tv_cut::lemma_facts_ext(a0, b, fs@); }
            if let Some(x) = x { z = range(&b, fs, x); }
        }
        v.push(z);
        k += 1;
    }
    v
}

/// All parts.
fn parts_join(a: &mut Arena, bs: &Vec<usize>, res: &Vec<Rp>, fs: &Vec<Fact>, m: &MS, cs: &Vec<Ck>) -> (b: bool)
    requires
        old(a).wf(), cks_in(old(a).ns@, cs@), entry_ids(old(a).ns@, bs@), facts_in(old(a).ns@, fs@), log_in(old(a).ns@, m.log@), m.g@.len() == 16, cs@.len() == res@.len(),
        forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < old(a).ns@.len(),
    ensures final(a).wf(), ext(*old(a), *final(a)), b ==> forall|i: int| 0 <= i < cs@.len() ==> part_ok(res@[i], old(a).ns@, fs@, *m, #[trigger] cs@[i]),
{
    let ghost a0 = *a;
    let mut k: usize = 0;
    while k < cs.len()
        invariant
            k <= cs@.len(), a0 == *old(a), a.wf(), ext(a0, *a), cks_in(a0.ns@, cs@), entry_ids(a0.ns@, bs@), facts_in(a0.ns@, fs@), log_in(a0.ns@, m.log@), m.g@.len() == 16, cs@.len() == res@.len(),
            forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a0.ns@.len(), forall|i: int| 0 <= i < k ==> part_ok(res@[i], a0.ns@, fs@, *m, #[trigger] cs@[i]),
        decreases cs@.len() - k,
    {
        let ghost a1 = *a;
        proof { lemma_in_ext(a0, a1, bs@, fs@, *m, cs@); }
        let b = part_join(a, bs, &res[k], fs, m, &cs[k]);
        proof { lemma_ext_trans(a0, a1, *a); }
        if !b { return false; }
        proof { lemma_part_back(a0, a1, res@[k as int], fs@, *m, cs@[k as int]); }
        k += 1;
    }
    true
}

// ---- the check ----

/// The caller's registers are those of the entry.
fn kept(a: &Arena, bs: &Vec<usize>, fs: &Vec<Fact>, m: &MS) -> (b: bool)
    requires a.wf(), entry_ids(a.ns@, bs@), facts_in(a.ns@, fs@), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len(),
    ensures b ==> forall|q: Rho, r: int| q.vars.len() >= V_CUT && #[trigger] facts_ok(a.ns@, q, fs@) && 0 <= r < 16 && saved(r) ==> val(a.ns@, q, #[trigger] m.g@[r]) == q.vars[V_GPR + r],
{
    let mut k: usize = 0;
    while k < 16
        invariant
            k <= 16, a.wf(), entry_ids(a.ns@, bs@), facts_in(a.ns@, fs@), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len(),
            forall|q: Rho, r: int| q.vars.len() >= V_CUT && #[trigger] facts_ok(a.ns@, q, fs@) && 0 <= r < k && saved(r) ==> val(a.ns@, q, #[trigger] m.g@[r]) == q.vars[V_GPR + r],
        decreases 16 - k,
    {
        proof { assert(bs@[V_GPR + k] < a.ns@.len()); }
        if crate::ef_enter::saved_x(k) && !one_val(a, fs, m.g[k], bs[V_GPR + k]) { return false; }
        k += 1;
    }
    true
}

/// The parts in the area lie in it.
pub fn res_in(u: &Fun) -> (b: bool)
    ensures b ==> forall|i: int| 0 <= i < u.res@.len() ==> ((#[trigger] u.res@[i]).at matches Rl::Area(o) ==> u.area matches Some(n) && o + u.res@[i].n <= n),
{
    let mut k: usize = 0;
    while k < u.res.len()
        invariant k <= u.res@.len(), forall|i: int| 0 <= i < k ==> ((#[trigger] u.res@[i]).at matches Rl::Area(o) ==> u.area matches Some(n) && o + u.res@[i].n <= n),
        decreases u.res@.len() - k,
    {
        let r = &u.res[k];
        if let Rl::Area(o) = r.at { match u.area { Some(n) => if o > n || r.n as u64 > n - o { return false; }, None => return false } }
        k += 1;
    }
    true
}

/// **The node, in the code of `u`, has returned with the result `cs`.**
pub fn gives_x(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, bs: &Vec<usize>, a: &mut Arena, fs: &Vec<Fact>, Ghost(stk): Ghost<u64>, m: &MS, st: &SSt, cs: &Vec<Ck>) -> (r: bool)
    requires f < t.funs.len(), t.funs[f as int] == *u, old(a).wf(), entry_ids(old(a).ns@, bs@), facts_in(old(a).ns@, fs@), ms_in(old(a).ns@, stk, *m), st_in(old(a).ns@, *st), cks_in(old(a).ns@, cs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> gives(t, f, old(a).ns@, fs@, *m, *st, cs@),
{
    let ghost a0 = *a;
    proof { lemma_ext_same(a0); }
    if u.never || (u.still && m.log.len() > 0) || !holes_same_x(&m.hs, &u.hs) || st.frs.len() != 1 || cs.len() != u.res.len() || !res_in(u) || !kept(a, bs, fs, m) { return false; }
    if !parts_join(a, bs, &u.res, fs, m, cs) { return false; }
    let ghost a1 = *a;
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, fs@); lemma_lmem_ext(a0, a1, rho0(), m.log@); lemma_lmem_ext(a0, a1, rho0(), st.log@); }
    let r = logs_same(a, fs, &m.log, &st.log, but_x(u));
    proof {
        lemma_ext_trans(a0, a1, *a);
        if r { lemma_gives(t, f, bs@, a0, a1, fs@, *m, *st, cs@); }
    }
    r
}

proof fn lemma_gives(t: Tab, f: nat, bs: Seq<usize>, a0: Arena, a1: Arena, fs: Seq<Fact>, m: MS, st: SSt, cs: Seq<Ck>)
    requires
        f < t.funs.len(), !t.funs[f as int].never, t.funs[f as int].still ==> m.log@.len() == 0, m.hs@ == t.funs[f as int].hs@, m.g@.len() == 16, st.frs@.len() == 1, cs.len() == t.funs[f as int].res@.len(), entry_ids(a0.ns@, bs),
        forall|i: int| 0 <= i < cs.len() ==> ((#[trigger] t.funs[f as int].res@[i]).at matches Rl::Area(o) ==> t.funs[f as int].area matches Some(n) && o + t.funs[f as int].res@[i].n <= n),
        forall|q: Rho, r: int| q.vars.len() >= V_CUT && #[trigger] facts_ok(a0.ns@, q, fs) && 0 <= r < 16 && saved(r) ==> val(a0.ns@, q, #[trigger] m.g@[r]) == q.vars[V_GPR + r],
        forall|i: int| 0 <= i < cs.len() ==> part_ok(t.funs[f as int].res@[i], a0.ns@, fs, m, #[trigger] cs[i]),
        ext(a0, a1), facts_in(a0.ns@, fs), log_in(a0.ns@, m.log@), log_in(a0.ns@, st.log@),
        forall|q: Rho| lit(q, but(t.funs[f as int])) && #[trigger] facts_ok(a1.ns@, q, fs) ==> logs(a1.ns@, q, m.log@, st.log@, but(t.funs[f as int])),
    ensures gives(t, f, a0.ns@, fs, m, st, cs),
{
    let u = t.funs[f as int];
    crate::tv_cut::lemma_facts_ext(a0, a1, fs);
    assert forall|q: Rho| sane(u, q) && #[trigger] facts_ok(a0.ns@, q, fs) implies ({
        &&& logs(a0.ns@, q, m.log@, st.log@, but(u))
        &&& forall|r: int| 0 <= r < 16 && saved(r) ==> val(a0.ns@, q, #[trigger] m.g@[r]) == q.vars[V_GPR + r]
        &&& forall|i: int| 0 <= i < cs.len() ==> part_is(u.res@[i], part_at(u.res@[i], regs(a0.ns@, q, m), lmem(a0.ns@, q, m.log@), q.vars[V_GPR + 7]), #[trigger] cs[i], a0.ns@, q)
    }) by {
        lemma_lit(u, q);
        assert(lit(q, None));
        assert(facts_ok(a1.ns@, q, fs));
        lemma_lmem_ext(a0, a1, q, m.log@);
        lemma_lmem_ext(a0, a1, q, st.log@);
        assert(val(a0.ns@, q, bs[V_GPR + 7]) == q.vars[V_GPR + 7]);
        assert forall|i: int| 0 <= i < cs.len() implies part_is(u.res@[i], part_at(u.res@[i], regs(a0.ns@, q, m), lmem(a0.ns@, q, m.log@), q.vars[V_GPR + 7]), #[trigger] cs[i], a0.ns@, q) by {
            reveal(part_ok);
            assert(part_ok(u.res@[i], a0.ns@, fs, m, cs[i]));
        }
    }
    reveal(gives);
}

} // verus!
