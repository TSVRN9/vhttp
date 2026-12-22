//! A parameter by its shape (docs/x86/design.md §8.5): the symbolic value of what registers or memory hold by a shape of `tv_layout`
//! (`x_sv`), and a concrete one from chosen registers (`x_read`, for the witness entry). An enum becomes a choice on its tag (`SV::Sel`),
//! which `tv_fork` settles. Refused: a zero-sized part (its value is not in the bytes), and tags that do not tell the variants apart.
#[cfg(verus_keep_ghost)]
use crate::abi_pass::{byte_of, reg_rd, value_rd};
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::tv_entry_sig::{lemma_rd_mem, lemma_rd_shift, lemma_reg_le};
use crate::tv_layout::*;
use crate::tv_mir_agg::arr_of;
use crate::tv_mode::RM;
#[cfg(verus_keep_ghost)]
use crate::tv_mode::{mode_of, rm_ok};
#[cfg(verus_keep_ghost)]
use crate::tv_same::rv;
use crate::tv_sym::*;
use crate::tv_term::*;
use crate::tv_wrote::word_x;
#[cfg(verus_keep_ghost)]
use crate::tv_wrote::part_are;
#[cfg(verus_keep_ghost)]
use ctcore::sem::Val;
use ctmir::interp_val::CVal;
#[cfg(verus_keep_ghost)]
use ctmir::interp_val::{cv, cvs, lemma_cv};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, lemma_pow2_pos, pow2};
use vstd::prelude::*;

verus! {

/// Where the bytes are: in one or two registers, whose values are terms (`abi_pass::reg_rd`), in memory from a term on, or, `z` of them,
/// in the variables from `v` on, eight in each (`tv_wrote`).
#[derive(Clone, Copy)]
pub enum Wd { Reg { p0: usize, n0: usize, off1: usize, p1: usize }, Mem { p: usize }, Vars { v: usize, z: usize } }

pub open spec fn wd_in(ns: Seq<Node>, w: Wd) -> bool {
    match w { Wd::Reg { p0, n0, off1, p1 } => p0 < ns.len() && p1 < ns.len() && n0 <= off1 <= 8, Wd::Mem { p } => p < ns.len(), Wd::Vars { v, z } => v <= usize::MAX - 0x1000 && z <= 0x1000 }
}

pub open spec fn wd_rd(ns: Seq<Node>, q: Rho, w: Wd) -> spec_fn(int) -> u8 {
    match w {
        Wd::Reg { p0, n0, off1, p1 } => reg_rd(n0 as nat, val(ns, q, p0), off1 as nat, val(ns, q, p1)),
        Wd::Mem { p } => mem_rd(q.mem, val(ns, q, p) as int),
        Wd::Vars { v, .. } => |i: int| byte_of(rv(q, (v + i / 8) as usize), i % 8),
    }
}

proof fn lemma_wd_ext(a: Arena, b: Arena, w: Wd)
    requires ext(a, b), wd_in(a.ns@, w),
    ensures wd_in(b.ns@, w), forall|q: Rho| #[trigger] wd_rd(b.ns@, q, w) == wd_rd(a.ns@, q, w),
{
    lemma_ext(a, b);
    assert forall|q: Rho| #[trigger] wd_rd(b.ns@, q, w) == wd_rd(a.ns@, q, w) by {
        match w { Wd::Reg { p0, p1, .. } => { lemma_ext_val(a, b, q, p0); lemma_ext_val(a, b, q, p1); }, Wd::Mem { p } => lemma_ext_val(a, b, q, p), Wd::Vars { .. } => {} }
    }
}

/// Byte `o + i` of a word is byte `i` of the word shifted by `o` bytes.
proof fn lemma_byte_shift(w: u64, o: nat, i: int)
    requires 0 <= i,
    ensures byte_of(w, o + i) == byte_of((w as nat / pow2(8 * o)) as u64, i),
    decreases o,
{
    lemma2_to64();
    if o == 0 {
        assert(w as nat / 1 == w);
    } else {
        let u = (w / 256) as nat;
        lemma_byte_shift(w / 256, (o - 1) as nat, i);
        lemma_pow2_adds(8, 8 * (o - 1) as nat);
        lemma_pow2_pos(8 * (o - 1) as nat);
        vstd::arithmetic::div_mod::lemma_div_denominator(w as int, 256, pow2(8 * (o - 1) as nat) as int);
    }
}

/// The `n` bytes at `o` within a register of `n0` bytes.
proof fn lemma_part(w0: u64, n0: nat, off1: nat, w1: u64, o: nat, n: u8)
    requires o + n <= n0 <= 8, n == 1 || n == 2 || n == 4 || n == 8,
    ensures rd_le(reg_rd(n0, w0, off1, w1), o as int, n as nat) == (w0 as nat / pow2(8 * o)) % bmod(n), w0 as nat / pow2(8 * o) <= u64::MAX,
{
    lemma_pow2_pos(8 * o);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(w0 as int, 1, pow2(8 * o) as int);
    let u = (w0 as nat / pow2(8 * o)) as u64;
    lemma_reg_le(u, n, 8, 0);
    assert forall|k: int| 0 <= k < n implies reg_rd(n0, w0, off1, w1)(o as int + k) == #[trigger] reg_rd(n as nat, u, 8, 0)(0 + k) by { lemma_byte_shift(w0, o, k); }
    lemma_rd_shift(reg_rd(n0, w0, off1, w1), reg_rd(n as nat, u, 8, 0), o as int, 0, n as nat);
}

/// The `n` bytes in the second register.
proof fn lemma_part2(w0: u64, n0: nat, off1: nat, w1: u64, n: u8)
    requires n0 <= off1, n == 1 || n == 2 || n == 4 || n == 8,
    ensures rd_le(reg_rd(n0, w0, off1, w1), off1 as int, n as nat) == w1 as nat % bmod(n),
{
    lemma_reg_le(w1, n, 8, 0);
    assert forall|k: int| 0 <= k < n implies reg_rd(n0, w0, off1, w1)(off1 as int + k) == #[trigger] reg_rd(n as nat, w1, 8, 0)(0 + k) by {}
    lemma_rd_shift(reg_rd(n0, w0, off1, w1), reg_rd(n as nat, w1, 8, 0), off1 as int, 0, n as nat);
}

/// The shift that brings byte `o` down.
proof fn lemma_shr(x: u64, o: nat, c: u64)
    requires o < 8, c == 8 * o,
    ensures op_val(Op::Shr, x, c) as nat == x as nat / pow2(8 * o),
{
    lemma_pow2_pos(8 * o);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(x as int, 1, pow2(8 * o) as int);
    assert((c % 64) as nat == 8 * o);
}

/// The term of the `n` bytes at `o`.
fn x_int(a: &mut Arena, w: Wd, o: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), wd_in(old(a).ns@, w),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> t < final(a).ns@.len() && forall|q: Rho| #[trigger] val(final(a).ns@, q, t) == rd_le(wd_rd(old(a).ns@, q, w), o as int, n as nat),
{
    let ghost a0 = *a;
    if !(n == 1 || n == 2 || n == 4 || n == 8) || o > 0xffff_ffff { return None; }
    match w {
        Wd::Reg { p0, n0, off1, p1 } => {
            if n0 >= n as usize && o <= n0 - n as usize {
                let u = if o == 0 { p0 } else { bin_c(a, Op::Shr, p0, 8 * o as u64, 8) };
                let ghost a1 = *a;
                let r = low(a, n, u);
                proof {
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == rd_le(wd_rd(a0.ns@, q, w), o as int, n as nat) by {
                        let x = val(a0.ns@, q, p0);
                        lemma_part(x, n0 as nat, off1 as nat, val(a0.ns@, q, p1), o as nat, n);
                        lemma2_to64();
                        if o == 0 { assert(x as nat / 1 == x); } else {
                            lemma_shr(x, o as nat, (8 * o) as u64);
                            assert(val(a1.ns@, q, u) == op_val(Op::Shr, x, (8 * o) as u64));
                        }
                        assert(val(a1.ns@, q, u) as nat == x as nat / pow2(8 * (o as nat)));
                    }
                    lemma_ext_trans(a0, a1, *a);
                }
                return Some(r);
            }
            if o != off1 { return None; }
            let r = low(a, n, p1);
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == rd_le(wd_rd(a0.ns@, q, w), o as int, n as nat) by {
                    lemma_part2(val(a0.ns@, q, p0), n0 as nat, off1 as nat, val(a0.ns@, q, p1), n);
                }
            }
            Some(r)
        },
        Wd::Mem { p } => {
            let u = if o == 0 { p } else { bin_c(a, Op::Add, p, o as u64, 8) };
            let ghost a1 = *a;
            let r = load(a, n, u);
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == rd_le(wd_rd(a0.ns@, q, w), o as int, n as nat) by {
                    lemma_rd_mem(q.mem, val(a0.ns@, q, p) as int, o as int, n as nat);
                    assert(val(a1.ns@, q, u) == wrap(val(a0.ns@, q, p) + o));
                }
                lemma_ext_trans(a0, a1, *a);
            }
            Some(r)
        },
        Wd::Vars { v, z } => x_var_int(a, w, v, z, o, n),
    }
}

/// The term of the `n` bytes at `o` of the variables.
fn x_var_int(a: &mut Arena, w: Wd, v: usize, z: usize, o: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), wd_in(old(a).ns@, w), w == (Wd::Vars { v, z }), n_ok(n),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> t < final(a).ns@.len() && forall|q: Rho| #[trigger] val(final(a).ns@, q, t) == rd_le(wd_rd(old(a).ns@, q, w), o as int, n as nat),
{
    if o > z || n as usize > z - o || o % 8 + n as usize > 8 { return None; }
    let ghost a0 = *a;
    let t = word_x(a, v, o, n);
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == rd_le(wd_rd(a0.ns@, q, w), o as int, n as nat) by {
            assert(part_are(q, v as int, wd_rd(a0.ns@, q, w), o as int, n));
        }
    }
    Some(t)
}

/// `v` is the term of every value the bytes hold by `s` at `o`.
pub open spec fn sv_is(ns: Seq<Node>, s: Sh, w: Wd, o: int, v: SV) -> bool {
    sv_in(ns, v) && forall|q: Rho, x: Val| #[trigger] holds(s, x, wd_rd(ns, q, w), o) ==> x == sval(ns, q, v)
}

proof fn lemma_is_ext(a: Arena, b: Arena, s: Sh, w: Wd, o: int, v: SV)
    requires ext(a, b), sv_is(a.ns@, s, w, o, v), wd_in(a.ns@, w),
    ensures sv_is(b.ns@, s, w, o, v),
{
    lemma_wd_ext(a, b, w);
    lemma_sval_ext(a, b, rho0(), v);
    assert forall|q: Rho, x: Val| #[trigger] holds(s, x, wd_rd(b.ns@, q, w), o) implies x == sval(b.ns@, q, v) by {
        assert(wd_rd(b.ns@, q, w) == wd_rd(a.ns@, q, w));
        lemma_sval_ext(a, b, q, v);
    }
}

/// `vs` are the terms of the fields `fs` of a value at `o`.
pub open spec fn svs_are(ns: Seq<Node>, fs: Seq<(usize, Sh)>, w: Wd, o: int, vs: Seq<SV>) -> bool {
    vs.len() == fs.len() && forall|i: int| 0 <= i < vs.len() ==> sv_is(ns, fs[i].1, w, o + fs[i].0, #[trigger] vs[i])
}

/// Bytes hold `xs` by the fields `fs` at `o`.
pub open spec fn hold_all(fs: Seq<(usize, Sh)>, xs: Seq<Val>, rd: spec_fn(int) -> u8, o: int) -> bool {
    xs.len() == fs.len() && forall|i: int| 0 <= i < fs.len() ==> holds((#[trigger] fs[i]).1, xs[i], rd, o + fs[i].0)
}

proof fn lemma_all(ns: Seq<Node>, fs: Seq<(usize, Sh)>, w: Wd, o: int, vs: Seq<SV>, q: Rho, xs: Seq<Val>)
    requires svs_are(ns, fs, w, o, vs), hold_all(fs, xs, wd_rd(ns, q, w), o),
    ensures xs == svals(ns, q, vs),
{
    assert forall|i: int| 0 <= i < xs.len() implies xs[i] == #[trigger] svals(ns, q, vs)[i] by {
        assert(sv_is(ns, fs[i].1, w, o + fs[i].0, vs[i]));
        assert(holds(fs[i].1, xs[i], wd_rd(ns, q, w), o + fs[i].0));
    }
    assert(xs =~= svals(ns, q, vs));
}

fn x_svs(a: &mut Arena, fs: &Vec<(usize, Sh)>, w: Wd, o: usize) -> (r: Option<Vec<SV>>)
    requires old(a).wf(), wd_in(old(a).ns@, w),
    ensures r matches Some(vs) ==> final(a).wf() && ext(*old(a), *final(a)) && svs_are(final(a).ns@, fs@, w, o as int, vs@) && svs_in(final(a).ns@, vs@),
    decreases fs, 0nat,
{
    let ghost a0 = *a;
    let mut vs: Vec<SV> = Vec::new();
    let mut i: usize = 0;
    proof { lemma_ext_same(a0); }
    while i < fs.len()
        invariant
            a.wf(), ext(a0, *a), wd_in(a0.ns@, w), i <= fs@.len(), vs@.len() == i,
            forall|j: int| 0 <= j < i ==> sv_is(a.ns@, fs@[j].1, w, o + fs@[j].0, #[trigger] vs@[j]),
        decreases fs@.len() - i,
    {
        proof { lemma_wd_ext(a0, *a, w); assert(fs@[i as int] == fs[i as int]); }
        let at = match o.checked_add(fs[i].0) { Some(x) => x, None => return None };
        let ghost a1 = *a;
        let v = match x_sv(a, &fs[i].1, w, at) { Some(v) => v, None => return None };
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|j: int| 0 <= j < i implies sv_is(a.ns@, fs@[j].1, w, o + fs@[j].0, #[trigger] vs@[j]) by { lemma_is_ext(a1, *a, fs@[j].1, w, o + fs@[j].0, vs@[j]); }
        }
        vs.push(v);
        i += 1;
    }
    proof { assert forall|j: int| 0 <= j < vs@.len() implies sv_in(a.ns@, #[trigger] vs@[j]) by { assert(sv_is(a.ns@, fs@[j].1, w, o + fs@[j].0, vs@[j])); } }
    Some(vs)
}

proof fn lemma_ext_same(a: Arena)
    ensures ext(a, a),
{
}

/// The value of variant `k`.
fn x_var_sv(a: &mut Arena, ks: &Vec<Vr>, k: usize, w: Wd, o: usize) -> (r: Option<SV>)
    requires old(a).wf(), wd_in(old(a).ns@, w), k < ks@.len(),
    ensures
        r matches Some(v) ==> final(a).wf() && ext(*old(a), *final(a)) && of_var(final(a).ns@, *ks, w, o as int, v, |j: int| j == k),
    decreases ks, 1nat,
{
    let vr = &ks[k];
    let vs = match x_svs(a, &vr.fs, w, o) { Some(vs) => vs, None => return None };
    let ghost gs = vs@;
    let v = SV::Adt(k, vs);
    proof {
        assert forall|q: Rho, x: Val| #[trigger] holds(Sh::Adt(*ks), x, wd_rd(a.ns@, q, w), o as int) && x->Adt_0 == k implies x == sval(a.ns@, q, v) by {
            assert(hold_all(vr.fs@, x->Adt_1, wd_rd(a.ns@, q, w), o as int));
            lemma_all(a.ns@, vr.fs@, w, o as int, gs, q, x->Adt_1);
            lemma_sval_agg(a.ns@, q, v);
        }
    }
    Some(v)
}

/// `v` is the term of every value of an ADT with a variant in `on`.
pub open spec fn of_var(ns: Seq<Node>, ks: Vec<Vr>, w: Wd, o: int, v: SV, on: spec_fn(int) -> bool) -> bool {
    sv_in(ns, v) && forall|q: Rho, x: Val| #[trigger] holds(Sh::Adt(ks), x, wd_rd(ns, q, w), o) && on(x->Adt_0 as int) ==> x == sval(ns, q, v)
}

proof fn lemma_of_ext(a: Arena, b: Arena, ks: Vec<Vr>, w: Wd, o: int, v: SV, on: spec_fn(int) -> bool)
    requires ext(a, b), of_var(a.ns@, ks, w, o, v, on), wd_in(a.ns@, w),
    ensures of_var(b.ns@, ks, w, o, v, on),
{
    lemma_wd_ext(a, b, w);
    lemma_sval_ext(a, b, rho0(), v);
    assert forall|q: Rho, x: Val| #[trigger] holds(Sh::Adt(ks), x, wd_rd(b.ns@, q, w), o) && on(x->Adt_0 as int) implies x == sval(b.ns@, q, v) by {
        assert(wd_rd(b.ns@, q, w) == wd_rd(a.ns@, q, w));
        lemma_sval_ext(a, b, q, v);
    }
}

/// A tag that satisfies `t` is not the value `v` in the `n` bytes at `off`.
fn apart_from(t: &Tg, off: usize, n: u8, v: u64) -> (r: bool)
    ensures r ==> forall|rd: spec_fn(int) -> u8, o: int| #[trigger] tg_ok(*t, rd, o) ==> rd_le(rd, o + off, n as nat) != v,
{
    match t {
        Tg::Any => false,
        Tg::Is { off: f, n: c, v: u } => *f == off && *c == n && *u != v,
        Tg::Not { off: f, n: c, lo, hi } => *f == off && *c == n && *lo <= v && v <= *hi,
    }
}

/// Every variant but the `k`th has another tag than `v` in the `n` bytes at `off`.
fn all_apart(ks: &Vec<Vr>, k: usize, off: usize, n: u8, v: u64) -> (r: bool)
    ensures r ==> forall|j: int, rd: spec_fn(int) -> u8, o: int| 0 <= j < ks@.len() && j != k && #[trigger] tg_ok(ks@[j].tg, rd, o) ==> rd_le(rd, o + off, n as nat) != v,
{
    let mut j: usize = 0;
    while j < ks.len()
        invariant
            j <= ks@.len(),
            forall|i: int, rd: spec_fn(int) -> u8, o: int| 0 <= i < j && i != k && #[trigger] tg_ok(ks@[i].tg, rd, o) ==> rd_le(rd, o + off, n as nat) != v,
        decreases ks@.len() - j,
    {
        if j != k && !apart_from(&ks[j].tg, off, n, v) { return false; }
        j += 1;
    }
    true
}

/// The variant no test is made for: the first whose tag is no single value, else the last.
fn base_of(ks: &Vec<Vr>) -> (b: usize)
    requires ks@.len() > 0,
    ensures b < ks@.len(),
{
    let mut k: usize = 0;
    while k < ks.len()
        invariant k <= ks@.len(),
        decreases ks@.len() - k,
    {
        if !matches!(ks[k].tg, Tg::Is { .. }) { return k; }
        k += 1;
    }
    ks.len() - 1
}

/// One more variant in front of the choice `acc`.
proof fn lemma_sel(ns: Seq<Node>, ks: Vec<Vr>, w: Wd, o: int, b: int, k: int, c: usize, t: usize, off: usize, n: u8, u: u64, v: SV, acc: SV, r: SV)
    requires
        0 <= k < ks@.len(), k != b, ks@[k].tg == (Tg::Is { off, n, v: u }), c < ns.len(), of_var(ns, ks, w, o, v, |j: int| j == k), of_var(ns, ks, w, o, acc, |j: int| j == b || j < k),
        forall|j: int, rd: spec_fn(int) -> u8, o: int| 0 <= j < ks@.len() && j != k && #[trigger] tg_ok(ks@[j].tg, rd, o) ==> rd_le(rd, o + off, n as nat) != u,
        forall|q: Rho| #[trigger] val(ns, q, c) == b2u(rd_le(wd_rd(ns, q, w), o + off, n as nat) == u),
        r matches SV::Sel(c1, x, y) && c1 == c && *x == v && *y == acc,
    ensures of_var(ns, ks, w, o, r, |j: int| j == b || j < k + 1),
{
    let on = |j: int| j == k;
    let was = |j: int| j == b || j < k;
    let now = |j: int| j == b || j < k + 1;
    assert forall|q: Rho, x: Val| #[trigger] holds(Sh::Adt(ks), x, wd_rd(ns, q, w), o) && now(x->Adt_0 as int) implies x == sval(ns, q, r) by {
        let j = x->Adt_0 as int;
        assert(tg_ok(ks@[j].tg, wd_rd(ns, q, w), o));
        assert(val(ns, q, c) == b2u(rd_le(wd_rd(ns, q, w), o + off, n as nat) == u));
        if j == k { assert(on(j)); assert(x == sval(ns, q, v)); } else { assert(was(j)); assert(x == sval(ns, q, acc)); }
    }
}

fn x_adt(a: &mut Arena, ks: &Vec<Vr>, w: Wd, o: usize) -> (r: Option<SV>)
    requires old(a).wf(), wd_in(old(a).ns@, w),
    ensures r matches Some(v) ==> final(a).wf() && ext(*old(a), *final(a)) && sv_is(final(a).ns@, Sh::Adt(*ks), w, o as int, v),
    decreases ks, 2nat,
{
    let ghost a0 = *a;
    if ks.len() == 0 { return None; }
    let b = base_of(ks);
    let mut acc = match x_var_sv(a, ks, b, w, o) { Some(v) => v, None => return None };
    let mut k: usize = 0;
    proof {
        let (p, r) = (|j: int| j == b, |j: int| j == b || j < 0);
        assert forall|q: Rho, x: Val| #[trigger] holds(Sh::Adt(*ks), x, wd_rd(a.ns@, q, w), o as int) && r(x->Adt_0 as int) implies x == sval(a.ns@, q, acc) by { assert(p(x->Adt_0 as int)); }
    }
    while k < ks.len()
        invariant a.wf(), ext(a0, *a), wd_in(a0.ns@, w), k <= ks@.len(), b < ks@.len(), of_var(a.ns@, *ks, w, o as int, acc, |j: int| j == b || j < k),
        decreases ks@.len() - k,
    {
        if k != b {
            let (off, n, u) = match ks[k].tg { Tg::Is { off, n, v } => (off, n, v), _ => return None };
            if !all_apart(ks, k, off, n, u) { return None; }
            let at = match o.checked_add(off) { Some(x) => x, None => return None };
            let ghost a1 = *a;
            proof { lemma_wd_ext(a0, a1, w); }
            let t = match x_int(a, w, at, n) { Some(t) => t, None => return None };
            let ghost a2 = *a;
            let c = bin_c(a, Op::Eq, t, u, 8);
            let ghost a3 = *a;
            proof { lemma_wd_ext(a1, a2, w); lemma_wd_ext(a2, a3, w); }
            let v = match x_var_sv(a, ks, k, w, o) { Some(v) => v, None => return None };
            let ghost (gv, ga) = (v, acc);
            let r = SV::Sel(c, Box::new(v), Box::new(acc));
            proof {
                let ns = a.ns@;
                lemma_ext_trans(a2, a3, *a);
                lemma_ext_trans(a1, a2, *a);
                lemma_ext_trans(a0, a1, *a);
                lemma_of_ext(a1, *a, *ks, w, o as int, ga, |j: int| j == b || j < k);
                lemma_wd_ext(a1, *a, w);
                lemma_ext(a3, *a);
                assert forall|q: Rho| #[trigger] val(ns, q, c) == b2u(rd_le(wd_rd(ns, q, w), o + off, n as nat) == u) by {
                    lemma_ext_val(a3, *a, q, c);
                    assert(val(a2.ns@, q, t) == rd_le(wd_rd(a1.ns@, q, w), at as int, n as nat));
                    assert(wd_rd(ns, q, w) == wd_rd(a1.ns@, q, w));
                }
                lemma_sel(ns, *ks, w, o as int, b as int, k as int, c, t, off, n, u, gv, ga, r);
            }
            acc = r;
        }
        k += 1;
        proof {
            let (p, r) = (|j: int| j == b || j < k, |j: int| j == b || j < k - 1);
            assert forall|q: Rho, x: Val| #[trigger] holds(Sh::Adt(*ks), x, wd_rd(a.ns@, q, w), o as int) && p(x->Adt_0 as int) implies x == sval(a.ns@, q, acc) by { if k - 1 == b { assert(r(x->Adt_0 as int)); } }
        }
    }
    proof {
        let p = |j: int| j == b || j < k;
        assert forall|q: Rho, x: Val| #[trigger] holds(Sh::Adt(*ks), x, wd_rd(a.ns@, q, w), o as int) implies x == sval(a.ns@, q, acc) by { assert(p(x->Adt_0 as int)); }
    }
    Some(acc)
}

/// The term of what the bytes hold by `s` at `o`.
pub fn x_sv(a: &mut Arena, s: &Sh, w: Wd, o: usize) -> (r: Option<SV>)
    requires old(a).wf(), wd_in(old(a).ns@, w),
    ensures r matches Some(v) ==> final(a).wf() && ext(*old(a), *final(a)) && sv_is(final(a).ns@, *s, w, o as int, v),
    decreases s, 3nat,
{
    let ghost a0 = *a;
    match s {
        Sh::Int(n, _) => {
            let t = match x_int(a, w, o, *n) { Some(t) => t, None => return None };
            let v = SV::Int(t);
            proof {
                lemma_wd_ext(a0, *a, w);
                assert forall|q: Rho, x: Val| #[trigger] holds(*s, x, wd_rd(a.ns@, q, w), o as int) implies x == sval(a.ns@, q, v) by {
                    assert(wd_rd(a.ns@, q, w) == wd_rd(a0.ns@, q, w));
                    assert(val(a.ns@, q, t) == rd_le(wd_rd(a0.ns@, q, w), o as int, *n as nat));
                }
            }
            Some(v)
        },
        Sh::Tup(fs) => {
            let vs = match x_svs(a, fs, w, o) { Some(vs) => vs, None => return None };
            let ghost gs = vs@;
            let v = SV::Tup(vs);
            proof {
                assert forall|q: Rho, x: Val| #[trigger] holds(*s, x, wd_rd(a.ns@, q, w), o as int) implies x == sval(a.ns@, q, v) by {
                    assert(hold_all(fs@, x->Tup_0, wd_rd(a.ns@, q, w), o as int));
                    lemma_all(a.ns@, fs@, w, o as int, gs, q, x->Tup_0);
                    lemma_sval_agg(a.ns@, q, v);
                }
            }
            Some(v)
        },
        Sh::Adt(ks) => x_adt(a, ks, w, o),
        Sh::Arr { n, z, e } => x_arr(a, s, *n, *z, &**e, w, o),
        _ => None,
    }
}

/// Element `d` bytes on from `base + o`, by either sum.
proof fn lemma_arr_at(mem: Map<u64, u8>, base: u64, o: int, d: int, b: u8)
    requires 0 <= o, 0 <= d,
    ensures rd_le(mem_rd(mem, base as int), o + d, b as nat) == le_bytes(mem, wrap(wrap(base + o) + d), b as nat),
{
    lemma_rd_mem(mem, base as int, o + d, b as nat);
    vstd::arithmetic::div_mod::lemma_add_mod_noop_right(d, base + o, 0x1_0000_0000_0000_0000);
    assert(wrap(wrap(base + o) + d) == wrap(base + (o + d)));
}

/// An array of ints in the variables: a term for each.
#[verifier::spinoff_prover]
fn x_arr_vars(a: &mut Arena, s: &Sh, n: usize, z: usize, e: &Sh, w: Wd, o: usize) -> (r: Option<SV>)
    requires old(a).wf(), wd_in(old(a).ns@, w), *s matches Sh::Arr { n: n1, z: z1, e: e1 } && n1 == n && z1 == z && *e1 == *e,
    ensures r matches Some(v) ==> final(a).wf() && ext(*old(a), *final(a)) && sv_is(final(a).ns@, *s, w, o as int, v),
{
    let ghost a0 = *a;
    let b = match e { Sh::Int(b, _) => *b, _ => return None };
    if z > 8 || o > 0x1000 || n > 0x1000 { return None; }
    let mut ts: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    proof { lemma_ext_same(a0); }
    while i < n
        invariant
            i <= n <= 0x1000, z <= 8, o <= 0x1000, a.wf(), ext(a0, *a), wd_in(a0.ns@, w), ts@.len() == i,
            forall|j: int| 0 <= j < i ==> a.has(#[trigger] ts@[j]) && forall|q: Rho| #[trigger] val(a.ns@, q, ts@[j]) == rd_le(wd_rd(a0.ns@, q, w), o + j * z, b as nat),
        decreases n - i,
    {
        let ghost a1 = *a;
        proof { lemma_wd_ext(a0, a1, w); assert(i * z <= 0x1000 * 8) by (nonlinear_arith) requires i <= 0x1000, z <= 8; }
        let t = match x_int(a, w, o + i * z, b) { Some(t) => t, None => return None };
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|j: int| 0 <= j < i implies a.has(#[trigger] ts@[j]) && forall|q: Rho| #[trigger] val(a.ns@, q, ts@[j]) == rd_le(wd_rd(a0.ns@, q, w), o + j * z, b as nat) by {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, ts@[j]) == rd_le(wd_rd(a0.ns@, q, w), o + j * z, b as nat) by { lemma_ext_val(a1, *a, q, ts@[j]); }
            }
        }
        ts.push(t);
        i += 1;
    }
    let ghost a2 = *a;
    let v = arr_of(a, &ts);
    proof {
        lemma_ext_trans(a0, a2, *a);
        lemma_wd_ext(a0, *a, w);
        assert forall|q: Rho, x: Val| #[trigger] holds(*s, x, wd_rd(a.ns@, q, w), o as int) implies x == sval(a.ns@, q, v) by {
            let xs = x->Arr_0;
            let ys = sval(a.ns@, q, v)->Arr_0;
            assert forall|i: int| 0 <= i < xs.len() implies xs[i] == #[trigger] ys[i] by { assert(holds(*e, xs[i], wd_rd(a.ns@, q, w), o + i * z)); assert(val(a2.ns@, q, ts@[i]) == rd_le(wd_rd(a0.ns@, q, w), o + i * z, b as nat)); }
            assert(xs =~= ys);
        }
    }
    Some(v)
}

/// What an array in memory is.
proof fn lemma_arr_sval(ns: Seq<Node>, q: Rho, p: usize, k: usize, b: u8, n: usize)
    requires val(ns, q, k) == n,
    ensures
        sval(ns, q, SV::Arr { p, n: k, w: b }) matches Val::Arr(ys) && ys.len() == n
            && forall|i: int| 0 <= i < n ==> #[trigger] ys[i] == Val::Int(le_bytes(q.mem, wrap(val(ns, q, p) + i * b), b as nat) as u128),
{
    hide(le_bytes);
    hide(val);
}

/// An array of whole ints in memory.
#[verifier::spinoff_prover]
fn x_arr(a: &mut Arena, s: &Sh, n: usize, z: usize, e: &Sh, w: Wd, o: usize) -> (r: Option<SV>)
    requires old(a).wf(), wd_in(old(a).ns@, w), *s matches Sh::Arr { n: n1, z: z1, e: e1 } && n1 == n && z1 == z && *e1 == *e,
    ensures r matches Some(v) ==> final(a).wf() && ext(*old(a), *final(a)) && sv_is(final(a).ns@, *s, w, o as int, v),
{
    hide(holds);
    hide(op_val);
    let ghost a0 = *a;
    let p = match w { Wd::Mem { p } => p, Wd::Vars { .. } => return x_arr_vars(a, s, n, z, e, w, o), _ => return None };
    let b = match e { Sh::Int(b, _) => *b, _ => return None };
    if b as usize != z || !(b == 1 || b == 2 || b == 4 || b == 8) || o > 0xffff_ffff { return None; }
    let u = if o == 0 { p } else { bin_c(a, Op::Add, p, o as u64, 8) };
    let ghost a1 = *a;
    let k = konst(a, n as u64);
    let v = SV::Arr { p: u, n: k, w: b };
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a1, *a);
        lemma_wd_ext(a0, *a, w);
        assert(sv_in(a.ns@, v));
        assert forall|q: Rho, x: Val| #[trigger] holds(*s, x, wd_rd(a.ns@, q, w), o as int) implies x == sval(a.ns@, q, v) by {
            assert(val(a1.ns@, q, u) == wrap(val(a0.ns@, q, p) + o)) by { reveal(op_val); }
            lemma_ext_val(a1, *a, q, u);
            lemma_ext_val(a0, *a, q, p);
            lemma_arr_sv(a.ns@, q, *s, n, z, *e, b, x, p, u, k, o as int);
        }
    }
    Some(v)
}

/// The array at `val(p) + o` as the term `x_arr` gives.
#[verifier::spinoff_prover]
proof fn lemma_arr_sv(ns: Seq<Node>, q: Rho, s: Sh, n: usize, z: usize, e: Sh, b: u8, x: Val, p: usize, u: usize, k: usize, o: int)
    requires
        s matches Sh::Arr { n: n1, z: z1, e: e1 } && n1 == n && z1 == z && *e1 == e, e matches Sh::Int(b1, _) && b1 == b, b == z, 0 <= o,
        holds(s, x, wd_rd(ns, q, Wd::Mem { p }), o), val(ns, q, u) == wrap(val(ns, q, p) + o), val(ns, q, k) == n,
    ensures x == sval(ns, q, SV::Arr { p: u, n: k, w: b }),
{
    hide(holds);
    hide(le_bytes);
    lemma_arr_is(s, n, z, e, b, x, q.mem, val(ns, q, p), o, sval(ns, q, SV::Arr { p: u, n: k, w: b }));
}

#[verifier::spinoff_prover]
proof fn lemma_arr_is(s: Sh, n: usize, z: usize, e: Sh, b: u8, x: Val, mem: Map<u64, u8>, base: u64, o: int, y: Val)
    requires
        s matches Sh::Arr { n: n1, z: z1, e: e1 } && n1 == n && z1 == z && *e1 == e, e matches Sh::Int(b1, _) && b1 == b, b == z, 0 <= o,
        holds(s, x, mem_rd(mem, base as int), o),
        y matches Val::Arr(ys) && ys.len() == n && forall|i: int| 0 <= i < n ==> #[trigger] ys[i] == Val::Int(le_bytes(mem, wrap(wrap(base + o) + i * b), b as nat) as u128),
    ensures x == y,
{
    let (xs, ys) = (x->Arr_0, y->Arr_0);
    assert forall|i: int| 0 <= i < xs.len() implies xs[i] == #[trigger] ys[i] by {
        assert(holds(e, xs[i], mem_rd(mem, base as int), o + i * z));
        assert(0 <= i * z) by (nonlinear_arith) requires 0 <= i, 0 <= z;
        lemma_arr_at(mem, base, o, i * z, b);
    }
    assert(xs =~= ys);
}

// ---- a parameter in registers ----

/// The bytes of a parameter of mode `at` whose words are `w0` and, in a second register, `w1`.
pub open spec fn par_rd(at: RM, w0: u64, w1: u64) -> spec_fn(int) -> u8 { value_rd(mode_of(at), w0, if at is Two { w1 } else { 0 }) }

/// `v` is the term of every value two registers hold by `s`; their entry values are variables `g0` and `g1`.
pub open spec fn reg_sv(ns: Seq<Node>, at: RM, s: Sh, g0: int, g1: int, v: SV) -> bool {
    &&& sv_in(ns, v) && !(v is Free)
    &&& forall|q: Rho, x: Val| q.vars.len() >= V_CUT && #[trigger] holds(s, x, par_rd(at, q.vars[g0], q.vars[g1]), 0) ==> x == sval(ns, q, v)
}

pub proof fn lemma_reg_sv_ext(a: Arena, b: Arena, at: RM, s: Sh, g0: int, g1: int, v: SV)
    requires ext(a, b), reg_sv(a.ns@, at, s, g0, g1, v),
    ensures reg_sv(b.ns@, at, s, g0, g1, v),
{
    lemma_sval_ext(a, b, rho0(), v);
    assert forall|q: Rho, x: Val| q.vars.len() >= V_CUT && #[trigger] holds(s, x, par_rd(at, q.vars[g0], q.vars[g1]), 0) implies x == sval(b.ns@, q, v) by {
        lemma_sval_ext(a, b, q, v);
    }
}

/// The value of a parameter in the registers `g0` and, for a pair, `g1`.
pub fn x_reg_sv(a: &mut Arena, at: RM, s: &Sh, g0: usize, g1: usize) -> (r: Option<SV>)
    requires old(a).wf(), g0 < 16, g1 < 16, rm_ok(at), at is One || at is Two,
    ensures r matches Some(v) ==> final(a).wf() && ext(*old(a), *final(a)) && reg_sv(final(a).ns@, at, *s, V_GPR + g0, V_GPR + g1, v),
{
    let ghost a0 = *a;
    let p0 = intern(a, Node::Var(V_GPR + g0));
    let ghost a1 = *a;
    let (n0, off1, p1) = match at {
        RM::Two(n, o, _) => (n, o, intern(a, Node::Var(V_GPR + g1))),
        RM::One(n) => (n, n, konst(a, 0)),
        _ => return None,
    };
    let ghost a2 = *a;
    let w = Wd::Reg { p0, n0, off1, p1 };
    let v = match x_sv(a, s, w, 0) { Some(v) => v, None => return None };
    if let SV::Free(_) = v { return None; }
    proof {
        lemma_ext(a1, a2);
        lemma_wd_ext(a2, *a, w);
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho, x: Val| q.vars.len() >= V_CUT && #[trigger] holds(*s, x, par_rd(at, q.vars[V_GPR + g0], q.vars[V_GPR + g1]), 0) implies x == sval(a.ns@, q, v) by {
            assert(val(a1.ns@, q, p0) == q.vars[V_GPR + g0]);
            assert(val(a2.ns@, q, p0) == val(a1.ns@, q, p0));
            assert(val(a2.ns@, q, p1) == if at is Two { q.vars[V_GPR + g1] } else { 0 });
            assert(wd_rd(a.ns@, q, w) == wd_rd(a2.ns@, q, w));
            assert(wd_rd(a.ns@, q, w) == par_rd(at, q.vars[V_GPR + g0], q.vars[V_GPR + g1]));
        }
    }
    Some(v)
}

/// A value the two words hold by `s`.
pub fn x_reg_read(at: RM, s: &Sh, w0: u64, w1: u64) -> (r: Option<CVal>)
    requires rm_ok(at), at is One || at is Two,
    ensures r matches Some(v) ==> holds(*s, cv(v), par_rd(at, w0, w1), 0),
{
    let w = match at {
        RM::Two(n, o, _) => Src::Reg { w0, n0: n, off1: o, w1 },
        RM::One(n) => Src::Reg { w0, n0: n, off1: n, w1: 0 },
        _ => return None,
    };
    assert(src_is(w, par_rd(at, w0, w1)));
    x_read(s, w, 0)
}

// ---- a parameter in memory ----

/// `v` is the term of every value the memory holds by `s` at the address whose entry value is variable `g0`.
pub open spec fn mem_sv(ns: Seq<Node>, s: Sh, g0: int, v: SV) -> bool {
    &&& sv_in(ns, v) && !(v is Free)
    &&& forall|q: Rho, x: Val| q.vars.len() >= V_CUT && #[trigger] holds(s, x, mem_rd(q.mem, q.vars[g0] as int), 0) ==> x == sval(ns, q, v)
}

pub proof fn lemma_mem_sv_ext(a: Arena, b: Arena, s: Sh, g0: int, v: SV)
    requires ext(a, b), mem_sv(a.ns@, s, g0, v),
    ensures mem_sv(b.ns@, s, g0, v),
{
    lemma_sval_ext(a, b, rho0(), v);
    assert forall|q: Rho, x: Val| q.vars.len() >= V_CUT && #[trigger] holds(s, x, mem_rd(q.mem, q.vars[g0] as int), 0) implies x == sval(b.ns@, q, v) by {
        lemma_sval_ext(a, b, q, v);
    }
}

/// The value at the address in register `g0`.
pub fn x_mem_sv(a: &mut Arena, s: &Sh, g0: usize) -> (r: Option<SV>)
    requires old(a).wf(), g0 < 16,
    ensures r matches Some(v) ==> final(a).wf() && ext(*old(a), *final(a)) && mem_sv(final(a).ns@, *s, V_GPR + g0, v),
{
    let ghost a0 = *a;
    let p = intern(a, Node::Var(V_GPR + g0));
    let ghost a1 = *a;
    let w = Wd::Mem { p };
    let v = match x_sv(a, s, w, 0) { Some(v) => v, None => return None };
    if let SV::Free(_) = v { return None; }
    proof {
        lemma_wd_ext(a1, *a, w);
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho, x: Val| q.vars.len() >= V_CUT && #[trigger] holds(*s, x, mem_rd(q.mem, q.vars[V_GPR + g0] as int), 0) implies x == sval(a.ns@, q, v) by {
            assert(val(a1.ns@, q, p) == q.vars[V_GPR + g0]);
            assert(wd_rd(a.ns@, q, w) == wd_rd(a1.ns@, q, w));
        }
    }
    Some(v)
}

// ---- a concrete value, for the witness ----

/// The bytes of a try: two registers, or zeros in memory.
#[derive(Clone, Copy)]
pub enum Src { Reg { w0: u64, n0: usize, off1: usize, w1: u64 }, Zero }

/// How far the zeros reach.
pub const ZEROS: usize = 4096;

pub open spec fn zero_rd(rd: spec_fn(int) -> u8) -> bool { forall|i: int| 0 <= i < ZEROS ==> #[trigger] rd(i) == 0 }

/// `rd` reads the bytes of `w`.
pub open spec fn src_is(w: Src, rd: spec_fn(int) -> u8) -> bool {
    match w { Src::Reg { w0, n0, off1, w1 } => rd == reg_rd(n0 as nat, w0, off1 as nat, w1), Src::Zero => zero_rd(rd) }
}

pub open spec fn src_ok(w: Src) -> bool { w matches Src::Reg { n0, off1, .. } ==> n0 <= off1 <= 8 }

/// Whatever reads the bytes of `w` holds `v` by `s` at `o`.
pub open spec fn reads(s: Sh, v: Val, w: Src, o: int) -> bool { forall|rd: spec_fn(int) -> u8| src_is(w, rd) ==> #[trigger] holds(s, v, rd, o) }

proof fn lemma_zero_le(rd: spec_fn(int) -> u8, o: int, n: nat)
    requires zero_rd(rd), 0 <= o, o + n <= ZEROS,
    ensures rd_le(rd, o, n) == 0,
    decreases n,
{
    if n > 0 { lemma_zero_le(rd, o + 1, (n - 1) as nat); assert(rd(o) == 0); }
}

fn c_int(w: Src, o: usize, n: u8) -> (r: Option<u64>)
    requires src_ok(w),
    ensures r matches Some(x) ==> forall|rd: spec_fn(int) -> u8| src_is(w, rd) ==> x == #[trigger] rd_le(rd, o as int, n as nat),
{
    if !(n == 1 || n == 2 || n == 4 || n == 8) { return None; }
    let (w0, n0, off1, w1) = match w {
        Src::Reg { w0, n0, off1, w1 } => (w0, n0, off1, w1),
        Src::Zero => {
            if o > ZEROS - n as usize { return None; }
            proof { assert forall|rd: spec_fn(int) -> u8| src_is(w, rd) implies 0 == #[trigger] rd_le(rd, o as int, n as nat) by { lemma_zero_le(rd, o as int, n as nat); } }
            return Some(0);
        },
    };
    let ghost f = reg_rd(n0 as nat, w0, off1 as nat, w1);
    let u = if n0 >= n as usize && o <= n0 - n as usize {
        proof { lemma_part(w0, n0 as nat, off1 as nat, w1, o as nat, n); lemma_shr(w0, o as nat, (8 * o) as u64); }
        op_x(Op::Shr, w0, 8 * o as u64)
    } else if o == off1 {
        proof { lemma_part2(w0, n0 as nat, off1 as nat, w1, n); }
        w1
    } else { return None };
    proof { assert(rd_le(f, o as int, n as nat) == u as nat % bmod(n)); if n == 8 { vstd::arithmetic::div_mod::lemma_small_mod(u as nat, bmod(8)); } }
    Some(if n == 1 { u % 0x100 } else if n == 2 { u % 0x1_0000 } else if n == 4 { u % 0x1_0000_0000 } else { u })
}

fn c_tg(t: &Tg, w: Src, o: usize) -> (r: bool)
    requires src_ok(w),
    ensures r ==> forall|rd: spec_fn(int) -> u8| src_is(w, rd) ==> #[trigger] tg_ok(*t, rd, o as int),
{
    match t {
        Tg::Any => true,
        Tg::Is { off, n, v } => match o.checked_add(*off) { Some(at) => match c_int(w, at, *n) { Some(x) => x == *v, None => false }, None => false },
        Tg::Not { off, n, lo, hi } => match o.checked_add(*off) { Some(at) => match c_int(w, at, *n) { Some(x) => x < *lo || x > *hi, None => false }, None => false },
    }
}

fn c_fields(fs: &Vec<(usize, Sh)>, w: Src, o: usize) -> (r: Option<Vec<CVal>>)
    requires src_ok(w),
    ensures r matches Some(vs) ==> vs@.len() == fs@.len() && forall|j: int| 0 <= j < fs@.len() ==> reads((#[trigger] fs@[j]).1, cvs(vs@)[j], w, o + fs@[j].0),
    decreases fs, 0nat,
{
    let mut vs: Vec<CVal> = Vec::new();
    let mut i: usize = 0;
    while i < fs.len()
        invariant src_ok(w), i <= fs@.len(), vs@.len() == i, forall|j: int| 0 <= j < i ==> reads(fs@[j].1, cv(#[trigger] vs@[j]), w, o + fs@[j].0),
        decreases fs@.len() - i,
    {
        proof { assert(fs@[i as int] == fs[i as int]); }
        let at = match o.checked_add(fs[i].0) { Some(x) => x, None => return None };
        let v = match x_read(&fs[i].1, w, at) { Some(v) => v, None => return None };
        vs.push(v);
        i += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < fs@.len() implies reads((#[trigger] fs@[j]).1, cvs(vs@)[j], w, o + fs@[j].0) by { assert(cvs(vs@)[j] == cv(vs@[j])); }
    }
    Some(vs)
}

fn c_adt(ks: &Vec<Vr>, w: Src, o: usize) -> (r: Option<CVal>)
    requires src_ok(w),
    ensures r matches Some(v) ==> reads(Sh::Adt(*ks), cv(v), w, o as int),
    decreases ks, 0nat,
{
    let mut k: usize = 0;
    while k < ks.len()
        invariant src_ok(w), k <= ks@.len(),
        decreases ks@.len() - k,
    {
        if c_tg(&ks[k].tg, w, o) {
            let vs = match c_fields(&ks[k].fs, w, o) { Some(vs) => vs, None => return None };
            let ghost gs = vs@;
            let v = CVal::Adt(k, vs);
            proof {
                lemma_cv(v);
                assert forall|rd: spec_fn(int) -> u8| src_is(w, rd) implies #[trigger] holds(Sh::Adt(*ks), cv(v), rd, o as int) by {
                    let fs = ks@[k as int].fs@;
                    assert(tg_ok(ks@[k as int].tg, rd, o as int));
                    assert forall|j: int| 0 <= j < fs.len() implies holds((#[trigger] fs[j]).1, cvs(gs)[j], rd, o + fs[j].0) by { assert(reads(fs[j].1, cvs(gs)[j], w, o + fs[j].0)); }
                }
            }
            return Some(v);
        }
        k += 1;
    }
    None
}

/// `n` equal values, `z` bytes apart.
fn c_arr(s: &Sh, n: usize, z: usize, e: &Sh, w: Src, o: usize) -> (r: Option<CVal>)
    requires src_ok(w), *s matches Sh::Arr { n: n1, z: z1, e: e1 } && n1 == n && z1 == z && *e1 == *e,
    ensures r matches Some(v) ==> reads(*s, cv(v), w, o as int),
    decreases e, 4nat,
{
    let mut vs: Vec<CVal> = Vec::new();
    let mut i: usize = 0;
    let mut at: usize = o;
    while i < n
        invariant
            src_ok(w), i <= n, vs@.len() == i, at == o + i * z, forall|j: int| 0 <= j < i ==> reads(*e, cv(#[trigger] vs@[j]), w, o + j * z),
        decreases n - i,
    {
        let v = match x_read(e, w, at) { Some(v) => v, None => return None };
        vs.push(v);
        proof { assert((i + 1) * z == i * z + z) by (nonlinear_arith); }
        at = match at.checked_add(z) { Some(x) => x, None => return None };
        i += 1;
    }
    let ghost gs = vs@;
    let v = CVal::Arr(vs);
    proof {
        lemma_cv(v);
        assert forall|rd: spec_fn(int) -> u8| src_is(w, rd) implies #[trigger] holds(*s, cv(v), rd, o as int) by {
            assert forall|j: int| 0 <= j < n implies holds(*e, #[trigger] cvs(gs)[j], rd, o + j * z) by { assert(reads(*e, cv(gs[j]), w, o + j * z)); }
        }
    }
    Some(v)
}

/// A value the bytes `w` hold by `s` at `o`.
pub fn x_read(s: &Sh, w: Src, o: usize) -> (r: Option<CVal>)
    requires src_ok(w),
    ensures r matches Some(v) ==> reads(*s, cv(v), w, o as int),
    decreases s, 3nat,
{
    match s {
        Sh::Int(n, max) => match c_int(w, o, *n) {
            Some(x) => if x <= *max {
                let v = CVal::Int(x as u128);
                proof {
                    lemma_cv(v);
                    assert forall|rd: spec_fn(int) -> u8| src_is(w, rd) implies #[trigger] holds(*s, cv(v), rd, o as int) by { assert(x == rd_le(rd, o as int, *n as nat)); }
                }
                Some(v)
            } else { None },
            None => None,
        },
        Sh::Tup(fs) => match c_fields(fs, w, o) {
            Some(vs) => {
                let ghost gs = vs@;
                let v = CVal::Tup(vs);
                proof {
                    lemma_cv(v);
                    assert forall|rd: spec_fn(int) -> u8| src_is(w, rd) implies #[trigger] holds(*s, cv(v), rd, o as int) by {
                        assert forall|j: int| 0 <= j < fs@.len() implies holds((#[trigger] fs@[j]).1, cvs(gs)[j], rd, o + fs@[j].0) by { assert(reads(fs@[j].1, cvs(gs)[j], w, o + fs@[j].0)); }
                    }
                }
                Some(v)
            },
            None => None,
        },
        Sh::Adt(ks) => c_adt(ks, w, o),
        Sh::Arr { n, z, e } => c_arr(s, *n, *z, &**e, w, o),
        _ => None,
    }
}

} // verus!
