//! **Rvalues that take a place** (docs/x86/bytes.md §2, stage E3): references and raw addresses, lengths, discriminants; and `[x; n]`.
//!
//! A discriminant is a term over the tag's number. The three cases that `rustc` makes: every discriminant is its tag (`Direct`), then the term is the tag; a niche with one
//! variant, then a comparison with the niche's value; a niche with several, then a selection between `untagged` and a difference.
use crate::ef_callee::*;
use crate::ef_rv::{bytes_of, int_ck, int_of};
#[cfg(verus_keep_ghost)]
use crate::ef_rv::{done, num_ok};
#[cfg(verus_keep_ghost)]
use crate::ef_place::{owned, seats};
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
use ctmir::eval_tab::t_const_usize;
use ctmir::mir::{Adt, AdtKind, AdtVariant, Mutability, RigidTy, TagEncoding, Ty, TyConst, VariantsShape};
#[cfg(verus_keep_ghost)]
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::sem::{adt_row, const_usize, find_from, layout, rigid, tag_variant, tfuel};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{dec, enc, enc_pv, load, part, EEnv, Er, Mem, Pl, PV, Prov, Uk};
use ctmir::sem_eff::{AB, EV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{clean, clean_at, dsz, ptr_tag, enc_int, pl_active, pl_len, rdiscr, rref};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{active, frozen, int_val, pbytes, pointee, prim, szal, tag_at, tag_range};
use ctmir::sem_eff_xt::{x_arr_len, x_elem, x_layout, x_pbytes, x_pointee, x_prim, x_rigid, x_row, x_stride, x_szal, x_tag_at, x_tag_range, Cx as Dump};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma2_to64_rest, pow2};
use vstd::prelude::*;

verus! {

// ---- addresses ----

/// The address and the metadata are numbers of 64 bits.
pub open spec fn pl_fits(p: Pl) -> bool { p.p.addr <= u64::MAX && (p.meta matches Some(d) ==> d.addr <= u64::MAX) }

/// A length in the metadata is a number, as a typed copy left it.
pub open spec fn counted(m: MirCrate, p: Pl) -> bool { ctmir::sem_eff_ty::counts(m, p.ty) ==> (p.meta matches Some(d) ==> d.prov is None) }

/// The bytes of a pointer to `p`.
pub open spec fn addr_bs(p: Pl) -> Seq<AB> { match p.meta { Some(d) => enc_pv(p.p) + enc_pv(d), None => enc_pv(p.p) } }

/// **`&raw p`**, a pointer of type `dt`: `sem_eff_ev::rval` of `AddressOf`.
pub fn addr_rv(c: &Dump, p: &SPl, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires cx_ok(*c),
    ensures
        r matches Some(z) ==> pointee(*c.m, dt) == Some(p.ty) && forall|ns: Seq<Node>| #[trigger] pl_in(ns, *p) ==> cks_in(ns, z@),
        r matches Some(z) ==> forall|v: Vw, ns: Seq<Node>, q: Rho, pl: Pl| #[trigger] pl_ok(v, ns, q, *p, pl) && pl_fits(pl) ==> cks_ok(v, ns, q, z@, addr_bs(pl)),
{
    hide(cks_ok);
    match x_pointee(c, dt) { Some(t) => if t != p.ty { return None; }, None => return None }
    let r = glue_arg(p);
    proof { assert forall|v: Vw, ns: Seq<Node>, q: Rho, pl: Pl| #[trigger] pl_ok(v, ns, q, *p, pl) && pl_fits(pl) implies cks_ok(v, ns, q, r.cs@, addr_bs(pl)) by { assert(sv_ok(v, ns, q, r, glue_tgt(0, pl).vs[0])); } }
    Some(r.cs)
}

/// The pointer as a shared reference made now has it.
pub open spec fn since(m: MirCrate, mem: Mem, pl: Pl, shared: bool) -> PV {
    match pl.p.prov {
        Some(Prov::Obj { id, since: None, .. }) => if shared && frozen(m, pl.ty, tfuel(m)) { PV { addr: pl.p.addr, prov: Some(Prov::Obj { id, since: Some(mem.log.len()), gd: seq![] }) } } else { pl.p },
        _ => pl.p,
    }
}

proof fn lemma_rref(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, shared: bool, dt: Ty)
    requires
        rigid(m, dt) matches Some(RigidTy::Ref(_, q, mu)) && q == pl.ty && (if shared { mu is Not } else { mu is Mut }), dsz(m, mem, pl.ty, pl.meta, tfuel(m)) is Ok,
    ensures rref(m, e, mem, pl, shared, dt) matches Ok(bs) ==> bs == addr_bs(Pl { p: since(m, mem, pl, shared), ..pl }), rref(m, e, mem, pl, shared, dt) matches Err(r) ==> r is Ub,
{
    hide(dsz);
    hide(rigid);
    hide(frozen);
}

/// **`&p`** (`shared`) and **`&mut p`**: `rref`. Refused: a pointee whose size the metadata does not give at once (a trait object, a struct that ends in a slice).
pub fn ref_rv(c: &Dump, p: &SPl, shared: bool, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires cx_ok(*c),
    ensures
        r matches Some(z) ==> forall|ns: Seq<Node>| #[trigger] pl_in(ns, *p) ==> cks_in(ns, z@),
        r matches Some(z) ==> forall|v: Vw, ns: Seq<Node>, q: Rho, pl: Pl, e: EEnv| #[trigger] pl_ok(v, ns, q, *p, pl) && pl_fits(pl) ==> done(#[trigger] rref(*c.m, e, v.mem, pl, shared, dt), v, ns, q, z@),
{
    hide(cks_ok);
    hide(rref);
    let ok = match x_rigid(c, dt) { Some(RigidTy::Ref(_, q, mu)) => *q == p.ty && if shared { matches!(mu, Mutability::Not) } else { matches!(mu, Mutability::Mut) }, _ => false };
    if !ok { return None; }
    if p.meta.is_none() { if x_szal(c, p.ty).is_none() { return None; } } else {
        if !matches!(x_rigid(c, p.ty), Some(RigidTy::Slice(_)) | Some(RigidTy::Str)) || x_stride(c, p.ty).is_none() { return None; }
        match x_layout(c, p.ty) { Some(l) => if l.abi_align == 0 { return None; }, None => return None }
    }
    let r = glue_arg(p);
    proof {
        assert forall|v: Vw, ns: Seq<Node>, q: Rho, pl: Pl, e: EEnv| #[trigger] pl_ok(v, ns, q, *p, pl) && pl_fits(pl) implies done(#[trigger] rref(*c.m, e, v.mem, pl, shared, dt), v, ns, q, r.cs@) by {
            assert(tfuel(*c.m) > 0);
            assert(dsz(*c.m, v.mem, pl.ty, pl.meta, tfuel(*c.m)) is Ok);
            lemma_rref(*c.m, e, v.mem, pl, shared, dt);
            let p2 = Pl { p: since(*c.m, v.mem, pl, shared), ..pl };
            assert(pl_ok(v, ns, q, *p, p2));
            assert(sv_ok(v, ns, q, r, glue_tgt(0, p2).vs[0]));
        }
    }
    Some(r.cs)
}

/// **`Len`** of an array's place: `pl_len`.
pub fn len_rv(a: &mut Arena, c: &Dump, p: &SPl) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, pl: Pl| #[trigger] pl_ok(v, old(a).ns@, q, *p, pl)
            ==> (pl_len(*c.m, pl) matches Ok(n) && cks_ok(v, final(a).ns@, q, z@, enc(n, 8, None))),
{
    if p.meta.is_some() { return None; }
    let n = match x_arr_len(c, p.ty) { Some(n) => n, None => return None };
    let t = konst(a, n);
    let z = int_ck(8, t);
    proof {
        assert forall|v: Vw, q: Rho, pl: Pl| #[trigger] pl_ok(v, old(a).ns@, q, *p, pl) implies (pl_len(*c.m, pl) matches Ok(n) && cks_ok(v, a.ns@, q, z@, enc(n, 8, None))) by {
            assert(val(a.ns@, q, t) == n);
            assert(cks_ok(v, a.ns@, q, z@, enc(val(a.ns@, q, t) as nat, 8, None)));
        }
    }
    Some(z)
}

// ---- discriminants ----

/// The discriminant that a tag `t` of `n` bytes stands for is `o`, if it stands for one.
pub open spec fn stands(row: Adt, en: TagEncoding, n: nat, t: nat, o: u64) -> bool {
    tag_variant(row, en, t, 8 * n) matches Some(k) ==> k < row.variants@.len() ==> (row.variants@[k as int].discr matches Some(d) ==> d == o)
}

/// Every discriminant is below `lim` and, with `ix`, the number of its variant.
fn all_discr(row: &Adt, lim: u128, ix: bool) -> (r: bool)
    ensures r ==> forall|k: int| 0 <= k < row.variants@.len() ==> ((#[trigger] row.variants@[k]).discr matches Some(d) ==> d < lim && (ix ==> d == k)),
{
    let mut k: usize = 0;
    while k < row.variants.len()
        invariant k <= row.variants@.len(), forall|j: int| 0 <= j < k ==> ((#[trigger] row.variants@[j]).discr matches Some(d) ==> d < lim && (ix ==> d == j)),
        decreases row.variants.len() - k,
    {
        if let Some(d) = row.variants[k].discr { if d >= lim || ix && d != k as u128 { return false; } }
        k += 1;
    }
    true
}

proof fn lemma_found(s: Seq<AdtVariant>, p: spec_fn(AdtVariant) -> bool, k: nat)
    ensures find_from(s, p, k) matches Some(i) ==> i < s.len() && p(s[i as int]),
    decreases s.len() - k,
{
    if k < s.len() && !p(s[k as int]) { lemma_found(s, p, k + 1); }
}

proof fn lemma_sel(c: u64, x: u64, y: u64)
    requires c <= 1,
    ensures op_val(Op::Add, y, op_val(Op::Mul, c, op_val(Op::Sub, x, y))) == if c == 1 { x } else { y },
{
    let d = wrap(x - y);
    assert(c * d == if c == 1 { d as int } else { 0 }) by (nonlinear_arith) requires c <= 1;
}

/// `if c == 1 { x } else { y }`, for `c` a comparison.
fn select(a: &mut Arena, c: usize, x: usize, y: u64) -> (r: usize)
    requires old(a).wf(), old(a).has(c), old(a).has(x),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| val(old(a).ns@, q, c) <= 1 ==> #[trigger] val(final(a).ns@, q, r) == if val(old(a).ns@, q, c) == 1 { val(old(a).ns@, q, x) } else { y },
{
    match as_const(a, x) { Some(k) => pick(a, c, x, k, y), None => mixed(a, c, x, y) }
}

/// `select` of a constant.
fn pick(a: &mut Arena, c: usize, x: usize, k: u64, y: u64) -> (r: usize)
    requires old(a).wf(), old(a).has(c), old(a).has(x), old(a).ns@[x as int] == Node::Const(k),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| val(old(a).ns@, q, c) <= 1 ==> #[trigger] val(final(a).ns@, q, r) == if val(old(a).ns@, q, c) == 1 { val(old(a).ns@, q, x) } else { y },
{
    let ghost a0 = *a;
    assert forall|q: Rho| #[trigger] val(a0.ns@, q, x) == k by { reveal_with_fuel(val, 1); }
    if k == 1 && y == 0 { return c; }
    if k == 0 && y == 1 {
        let z = konst(a, 0);
        let ghost a1 = *a;
        let r = bin(a, Op::Eq, c, z, 8);
        proof { lemma_ext(a0, a1); lemma_ext_trans(a0, a1, *a); }
        return r;
    }
    mixed(a, c, x, y)
}

/// `select` of any two.
fn mixed(a: &mut Arena, c: usize, x: usize, y: u64) -> (r: usize)
    requires old(a).wf(), old(a).has(c), old(a).has(x),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| val(old(a).ns@, q, c) <= 1 ==> #[trigger] val(final(a).ns@, q, r) == if val(old(a).ns@, q, c) == 1 { val(old(a).ns@, q, x) } else { y },
{
    hide(op_val);
    hide(val);
    let ghost a0 = *a;
    let u = konst(a, y);
    let ghost a1 = *a;
    let d = bin(a, Op::Sub, x, u, 8);
    let ghost a2 = *a;
    let e = bin(a, Op::Mul, c, d, 8);
    let ghost a3 = *a;
    let r = bin(a, Op::Add, u, e, 8);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, *a);
        lemma_ext_trans(a1, a2, a3);
        assert forall|q: Rho| val(a0.ns@, q, c) <= 1 implies #[trigger] val(a.ns@, q, r) == if val(a0.ns@, q, c) == 1 { val(a0.ns@, q, x) } else { y } by {
            lemma_ext_val(a0, a1, q, x);
            lemma_ext_val(a0, a2, q, c);
            lemma_ext_val(a1, a3, q, u);
            assert(val(a1.ns@, q, u) == y);
            lemma_sel(val(a0.ns@, q, c), val(a0.ns@, q, x), y);
        }
    }
    r
}

pub open spec fn md_of(n: usize) -> nat { bmod(n as u8) }

/// `t - st` in `n` bytes.
pub open spec fn rel(t: u64, st: u128, n: usize) -> int { (t as int - st as int) % (md_of(n) as int) }

proof fn lemma_rel(t: u64, st: u128, ns: u64, n: usize)
    requires n_scalar(n), t < md_of(n), ns == st as nat % md_of(n),
    ensures op_val(Op::Sub, t, ns) as nat % md_of(n) == rel(t, st, n), 0 <= rel(t, st, n) < md_of(n), (rel(t, st, n) == 0) == (t == ns), pow2(8 * n as nat) == md_of(n),
{
    let md = md_of(n) as int;
    lemma2_to64();
    lemma2_to64_rest();
    vstd::arithmetic::div_mod::lemma_sub_mod_noop_right(t as int, st as int, md);
    lemma_wrap_mod(t as int - ns as int, md as nat);
    if t >= ns { vstd::arithmetic::div_mod::lemma_small_mod((t - ns) as nat, md as nat); }
    else { vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(t as int - ns as int, md); vstd::arithmetic::div_mod::lemma_small_mod((t - ns + md) as nat, md as nat); }
}

pub open spec fn held(lo: u64, hi: u64, k: int, c: u64, x: u64) -> bool { c == b2u(k <= hi - lo) && (k <= hi - lo ==> x == lo + k) }

/// The numbers of the niche's test.
proof fn lemma_held(lo: u64, hi: u64, l: u64, h: u64, c: u64, x: u64)
    requires lo <= hi <= 0xffff_ffff, h == hi - lo + 1, c == op_val(Op::Lt, l, h), x == op_val(Op::Add, l, lo),
    ensures held(lo, hi, l as int, c, x),
{
}

/// Whether the tag lies in the niche, and then the variant.
fn in_niche(a: &mut Arena, lo: u64, hi: u64, st: u128, n: usize, s: usize) -> (r: (usize, usize))
    requires old(a).wf(), old(a).has(s), n_scalar(n), lo <= hi <= 0xffff_ffff,
    ensures
        final(a).wf(), ext(*old(a), *final(a)), final(a).has(r.0), final(a).has(r.1),
        forall|q: Rho| (val(old(a).ns@, q, s) as nat) < md_of(n) ==> #[trigger] held(lo, hi, rel(val(old(a).ns@, q, s), st, n), val(final(a).ns@, q, r.0), val(final(a).ns@, q, r.1)),
{
    hide(op_val);
    hide(val);
    hide(rel);
    hide(bmod);
    let ghost a0 = *a;
    let md: u128 = match n { 1 => 0x100, 2 => 0x1_0000, 4 => 0x1_0000_0000, _ => 0x1_0000_0000_0000_0000 };
    assert(md == md_of(n)) by { reveal(bmod); }
    let ns = (st % md) as u64;
    let k = konst(a, ns);
    let ghost a1 = *a;
    proof {
        assert forall|q: Rho| (val(a0.ns@, q, s) as nat) < md_of(n) implies
            #[trigger] val(a1.ns@, q, s) == val(a0.ns@, q, s) && op_val(Op::Sub, val(a0.ns@, q, s), ns) as nat % md_of(n) == rel(val(a0.ns@, q, s), st, n)
            && (rel(val(a0.ns@, q, s), st, n) == 0) == (val(a0.ns@, q, s) == ns) && 0 <= rel(val(a0.ns@, q, s), st, n) by {
            lemma_ext_val(a0, a1, q, s);
            lemma_rel(val(a0.ns@, q, s), st, ns, n);
        }
    }
    if lo == hi {
        let c = bin(a, Op::Eq, s, k, 8);
        let ghost a2 = *a;
        let x = konst(a, lo);
        proof {
            lemma_ext_trans(a0, a1, a2);
            lemma_ext_trans(a0, a2, *a);
            assert forall|q: Rho| (val(a0.ns@, q, s) as nat) < md_of(n) implies #[trigger] held(lo, hi, rel(val(a0.ns@, q, s), st, n), val(a.ns@, q, c), val(a.ns@, q, x)) by {
                assert(val(a1.ns@, q, s) == val(a0.ns@, q, s));
                lemma_ext_val(a2, *a, q, c);
                assert(val(a1.ns@, q, k) == ns);
                assert(val(a2.ns@, q, c) == b2u(val(a0.ns@, q, s) == ns)) by { reveal(op_val); }
            }
        }
        return (c, x);
    }
    let d = bin(a, Op::Sub, s, k, 8);
    let ghost a2 = *a;
    let l = low(a, n as u8, d);
    let ghost a3 = *a;
    let h = konst(a, hi - lo + 1);
    let ghost a4 = *a;
    let c = bin(a, Op::Lt, l, h, 8);
    let ghost a5 = *a;
    let x = bin_c(a, Op::Add, l, lo, 8);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, a4);
        lemma_ext_trans(a0, a4, a5);
        lemma_ext_trans(a0, a5, *a);
        assert forall|q: Rho| (val(a0.ns@, q, s) as nat) < md_of(n) implies #[trigger] held(lo, hi, rel(val(a0.ns@, q, s), st, n), val(a.ns@, q, c), val(a.ns@, q, x)) by {
            assert(val(a1.ns@, q, s) == val(a0.ns@, q, s));
            assert(val(a1.ns@, q, k) == ns);
            assert(val(a3.ns@, q, l) == rel(val(a0.ns@, q, s), st, n));
            lemma_ext_val(a3, a4, q, l);
            lemma_ext_val(a4, a5, q, l);
            lemma_ext_val(a5, *a, q, c);
            assert(val(a4.ns@, q, h) == hi - lo + 1);
            lemma_ext_val(a4, a5, q, h);
            assert(val(a5.ns@, q, c) == op_val(Op::Lt, val(a4.ns@, q, l), val(a4.ns@, q, h)));
            assert(val(a.ns@, q, x) == op_val(Op::Add, val(a5.ns@, q, l), lo));
            lemma_held(lo, hi, val(a4.ns@, q, l), val(a4.ns@, q, h), val(a5.ns@, q, c), val(a.ns@, q, x));
        }
    }
    (c, x)
}

/// The variant of a niche: `start + rel` if `rel <= hi - lo`, else the untagged one.
fn niche(a: &mut Arena, en: &TagEncoding, n: usize, s: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(s), n_scalar(n), en is Niche,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(o) ==> final(a).has(o) && forall|q: Rho, row: Adt| (val(old(a).ns@, q, s) as nat) < bmod(n as u8)
            ==> #[trigger] tag_variant(row, *en, val(old(a).ns@, q, s) as nat, 8 * n as nat) == Some(val(final(a).ns@, q, o) as nat),
{
    hide(op_val);
    hide(val);
    let ghost a0 = *a;
    let (u, lo, hi, st) = match en { TagEncoding::Niche { untagged_variant, niche_variants, niche_start } => (*untagged_variant, niche_variants.start, niche_variants.end, *niche_start), _ => return None };
    if lo > hi || hi > 0xffff_ffff { return None; }
    let (c, x) = in_niche(a, lo as u64, hi as u64, st, n, s);
    let ghost a1 = *a;
    let o = select(a, c, x, u as u64);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho, row: Adt| (val(a0.ns@, q, s) as nat) < bmod(n as u8) implies
            #[trigger] tag_variant(row, *en, val(a0.ns@, q, s) as nat, 8 * n as nat) == Some(val(a.ns@, q, o) as nat) by {
            lemma2_to64();
            lemma2_to64_rest();
            assert(pow2(8 * n as nat) == bmod(n as u8));
            assert(held(lo as u64, hi as u64, rel(val(a0.ns@, q, s), st, n), val(a1.ns@, q, c), val(a1.ns@, q, x)));
        }
    }
    Some(o)
}

/// The machine's subtraction, cut to a width.
proof fn lemma_wrap_mod(x: int, md: nat)
    requires md == 0x100 || md == 0x1_0000 || md == 0x1_0000_0000 || md == 0x1_0000_0000_0000_0000,
    ensures wrap(x) as nat % md == x % (md as int),
{
    let w = 0x1_0000_0000_0000_0000int;
    let k = w / md as int;
    assert(w == md * k) by (nonlinear_arith) requires k == w / md as int, w == 0x1_0000_0000_0000_0000int, md == 0x100 || md == 0x1_0000 || md == 0x1_0000_0000 || md == 0x1_0000_0000_0000_0000;
    vstd::arithmetic::div_mod::lemma_mod_mod(x, md as int, k);
}

/// The discriminant that the tag `s` (`n` bytes) stands for.
fn of_tag(a: &mut Arena, row: &Adt, en: &TagEncoding, n: usize, s: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(s), n_scalar(n),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(o) ==> final(a).has(o) && forall|q: Rho| (val(old(a).ns@, q, s) as nat) < bmod(n as u8) ==> stands(*row, *en, n as nat, val(old(a).ns@, q, s) as nat, #[trigger] val(final(a).ns@, q, o)),
{
    let ghost a0 = *a;
    match en {
        TagEncoding::Direct => {
            let md: u128 = match n { 1 => 0x100, 2 => 0x1_0000, 4 => 0x1_0000_0000, _ => 0x1_0000_0000_0000_0000 };
            if !all_discr(row, md, false) { return None; }
            proof {
                lemma2_to64();
                lemma2_to64_rest();
                assert(pow2(8 * n as nat) == md);
                assert forall|q: Rho| (val(a0.ns@, q, s) as nat) < bmod(n as u8) implies stands(*row, *en, n as nat, val(a0.ns@, q, s) as nat, #[trigger] val(a.ns@, q, s)) by {
                    let t = val(a0.ns@, q, s) as nat;
                    let p = |v: AdtVariant| v.discr is Some && (v.discr->Some_0 as int) % (pow2(8 * n as nat) as int) == t as int;
                    lemma_found(row.variants@, p, 0);
                    if let Some(k) = tag_variant(*row, *en, t, 8 * n as nat) {
                        assert(p(row.variants@[k as int]));
                        vstd::arithmetic::div_mod::lemma_small_mod(row.variants@[k as int].discr->Some_0 as nat, md as nat);
                    }
                }
            }
            Some(s)
        },
        TagEncoding::Niche { .. } => {
            if !all_discr(row, 0x1_0000_0000_0000_0000, true) { return None; }
            let o = match niche(a, en, n, s) { Some(o) => o, None => return None };
            proof {
                assert forall|q: Rho| (val(a0.ns@, q, s) as nat) < bmod(n as u8) implies stands(*row, *en, n as nat, val(a0.ns@, q, s) as nat, #[trigger] val(a.ns@, q, o)) by {
                    assert(tag_variant(*row, *en, val(a0.ns@, q, s) as nat, 8 * n as nat) == Some(val(a.ns@, q, o) as nat));
                }
            }
            Some(o)
        },
        _ => None,
    }
}

/// The one chunk of a pointer.
fn a_ptr(cs: &Vec<Ck>) -> (r: Option<CK>)
    ensures r matches Some(k) ==> cs@ =~= seq![Ck { n: 8, k }] && (k is Word || k is Own),
{
    if cs.len() == 1 && cs[0].n == 8 && matches!(cs[0].k, CK::Word(_) | CK::Own { .. }) { Some(cs[0].k) } else { None }
}

/// A clean tag has one provenance.
proof fn lemma_clean(y: Seq<AB>, ptr: bool)
    requires clean(y, ptr),
    ensures one_prov(y),
{
}

/// A number that is 0 where the pointer in the bytes is: the machine has another address than MIR, but 0 for 0 (`eff_abi::ptr_rep`, `ef_place::seats`).
pub fn null_of(a: &mut Arena, cs: &Vec<Ck>, k: CK) -> (r: usize)
    requires old(a).wf(), cks_in(old(a).ns@, cs@), cs@ == seq![Ck { n: 8, k }], k is Word || k is Own,
    ensures
        grew(*old(a), *final(a), r),
        forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, old(a).ns@, q, cs@, bs) && one_prov(bs) && seats(v.kn, v.mem, v.l) && owned(v) ==> (dec(bs) matches Some(x) ==> (x == 0) == (val(final(a).ns@, q, r) == 0)),
{
    let ghost a0 = *a;
    assert(ck_in(a0.ns@, cs@[0]));
    let r = match k { CK::Word(t) => t, _ => konst(a, 1) };
    proof {
        assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, cs@, bs) && one_prov(bs) && seats(v.kn, v.mem, v.l) && owned(v) implies (dec(bs) matches Some(x) ==> (x == 0) == (val(a.ns@, q, r) == 0)) by {
            assert(cks_ok(v, a0.ns@, q, cs@.drop_first(), bs.skip(8)));
            assert(bs.take(8) =~= bs);
            assert(ck_ok(v, a0.ns@, q, cs@[0], bs));
            match k {
                CK::Word(t) => { lemma_word_ptr(v, bs, val(a0.ns@, q, t)); },
                CK::Own { ob, off } => { reveal(seats); reveal(owned); if dec(bs) is Some { assert(v.mem.objs[v.ob[ob as int] as int].addr > 0); } },
                _ => {},
            }
        }
    }
    r
}

/// A niche of one variant at 0, over any number `s` that is 0 where the tag is.
fn null_niche(a: &mut Arena, en: &TagEncoding, s: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(s),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(o) ==> final(a).has(o) && en is Niche && forall|q: Rho, row: Adt, t: nat| t < bmod(8) && (t == 0) == (val(old(a).ns@, q, s) == 0)
            ==> #[trigger] tag_variant(row, *en, t, 64) == Some(#[trigger] val(final(a).ns@, q, o) as nat),
{
    let ghost a0 = *a;
    let (u, lo) = match en {
        TagEncoding::Niche { untagged_variant, niche_variants, niche_start } => { if *niche_start != 0 || niche_variants.start != niche_variants.end { return None; } (*untagged_variant, niche_variants.start) },
        _ => return None,
    };
    let z = konst(a, 0);
    let ghost a1 = *a;
    let c = bin(a, Op::Eq, s, z, 8);
    let ghost a2 = *a;
    let x = konst(a, lo as u64);
    let ghost a3 = *a;
    let o = select(a, c, x, u as u64);
    proof {
        lemma_ext(a0, a1);
        lemma_ext(a2, a3);
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, *a);
        lemma2_to64();
        assert forall|q: Rho, row: Adt, t: nat| t < bmod(8) && (t == 0) == (val(a0.ns@, q, s) == 0) implies #[trigger] tag_variant(row, *en, t, 64) == Some(#[trigger] val(a.ns@, q, o) as nat) by {
            vstd::arithmetic::div_mod::lemma_small_mod(t, pow2(64));
            assert(val(a3.ns@, q, c) == b2u(val(a0.ns@, q, s) == 0));
        }
    }
    Some(o)
}

/// Where the discriminant is: nowhere (no enum: 0), known from the type, or in a tag of `n` bytes at `off`.
pub enum Dw { Zero, Of(usize), Tag { off: usize, n: usize } }

/// Where the discriminant of a value of type `t` is.
pub fn discr_at(c: &Dump, t: Ty) -> (r: Option<Dw>)
    requires cx_ok(*c),
    ensures r matches Some(Dw::Tag { off, n }) ==> layout(*c.m, t) matches Some(l) && l.variants is Multiple && (adt_row(*c.m, t) matches Some(row) && row.kind is Enum) && (tag_at(l) matches Some(x) && x.0 == off && x.1 == n),
{
    let row = x_row(c, t)?;
    if !matches!(row.kind, AdtKind::Enum) { return Some(Dw::Zero); }
    let l = x_layout(c, t)?;
    match &l.variants {
        VariantsShape::Single { index } => Some(Dw::Of(*index)),
        VariantsShape::Multiple { .. } => match x_tag_at(l) { Some((off, n, _)) => Some(Dw::Tag { off, n }), None => None },
        _ => None,
    }
}

/// The tag among `bs` is clean: `sem_eff_ev::clean_at`.
pub open spec fn tag_good(m: MirCrate, t: Ty, bs: Seq<AB>) -> bool {
    match layout(m, t) { Some(l) => match tag_at(l) { Some((off, k, _)) => clean(part(bs, off, k), ptr_tag(l)), None => true }, None => true }
}

/// `rdiscr` of a value with the bytes `bs`.
pub open spec fn discr_bs(m: MirCrate, t: Ty, bs: Seq<AB>, dt: Ty) -> Result<Seq<AB>, Er> {
    match (prim(m, dt), adt_row(m, t)) {
        (Some(it), Some(row)) => if !(rigid(m, t) is Some && rigid(m, t)->Some_0 is Adt) { Err(Er::Unsup) } else if row.kind is Enum {
            match active(m, t, bs) {
                Ok(k) => if !tag_good(m, t, bs) { Err(Er::Ub(Uk::Invalid)) } else if k < row.variants@.len() && row.variants@[k as int].discr is Some && dec(enc_int(it, row.variants@[k as int].discr->Some_0)) == Some(row.variants@[k as int].discr->Some_0 as nat) { Ok(enc_int(it, row.variants@[k as int].discr->Some_0)) } else { Err(Er::Unsup) },
                Err(r) => Err(r),
            }
        } else { Ok(enc(0, pbytes(it), None)) },
        _ => Err(Er::Unsup),
    }
}

/// `Discriminant` has a meaning at these types.
pub open spec fn discr_ty(m: MirCrate, t: Ty, dt: Ty) -> bool { prim(m, dt) is Some && adt_row(m, t) is Some && (rigid(m, t) matches Some(r) && r is Adt) }

/// A discriminant read in memory is that of the bytes loaded there, if the type is an enum.
pub proof fn lemma_rdiscr(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, dt: Ty)
    requires discr_ty(m, pl.ty, dt), szal(m, pl.ty) is Some,
    ensures ({
        let (n, al) = szal(m, pl.ty)->Some_0;
        ||| rdiscr(m, e, mem, pl, dt) matches Err(r) && r is Ub
        ||| load(e.strict, mem, pl.p, n, al) matches Ok(bs) && rdiscr(m, e, mem, pl, dt) == discr_bs(m, pl.ty, bs, dt)
        ||| !(adt_row(m, pl.ty)->Some_0.kind is Enum) && forall|bs: Seq<AB>| rdiscr(m, e, mem, pl, dt) == #[trigger] discr_bs(m, pl.ty, bs, dt)
    }),
{
    hide(active);
    hide(clean);
    reveal(clean_at);
}

/// `o` is the discriminant of the variant in `bs`, if they hold one.
pub open spec fn gives(m: MirCrate, t: Ty, bs: Seq<AB>, o: u64, lim: u128) -> bool {
    match active(m, t, bs) { Ok(k) => tag_good(m, t, bs) ==> (adt_row(m, t) matches Some(row) && k < row.variants@.len() && row.variants@[k as int].discr == Some(o as u128) && o < lim), Err(e) => e is Ub }
}

/// The number `o` as a discriminant of type `it`: `rdiscr`'s bytes, or it says undefined.
proof fn lemma_discr(m: MirCrate, t: Ty, dt: Ty, bs: Seq<AB>, o: u64, lim: u128)
    requires
        discr_ty(m, t, dt), pbytes(prim(m, dt)->Some_0) <= 8, lim == ctmir::sem_eff_agree_b::cap(pbytes(prim(m, dt)->Some_0)),
        adt_row(m, t)->Some_0.kind is Enum ==> gives(m, t, bs, o, lim),
        !(adt_row(m, t)->Some_0.kind is Enum) ==> o == 0,
    ensures discr_bs(m, t, bs, dt) matches Ok(x) ==> x == enc(o as nat, pbytes(prim(m, dt)->Some_0), None), discr_bs(m, t, bs, dt) matches Err(e) ==> e is Ub,
{
    hide(active);
    ctmir::sem_eff_agree_b::lemma_enc(o as nat, pbytes(prim(m, dt)->Some_0), None);
}

/// The bytes that the tag is in.
pub open spec fn tag_bs(w: Dw, bs: Seq<AB>) -> Seq<AB> { match w { Dw::Tag { off, n } => part(bs, off as nat, n as nat), _ => seq![] } }

/// Every variant has a discriminant.
fn named(row: &Adt) -> (r: bool)
    ensures r ==> forall|k: int| 0 <= k < row.variants@.len() ==> (#[trigger] row.variants@[k]).discr is Some,
{
    let mut k: usize = 0;
    while k < row.variants.len()
        invariant k <= row.variants@.len(), forall|j: int| 0 <= j < k ==> (#[trigger] row.variants@[j]).discr is Some,
        decreases row.variants.len() - k,
    {
        if row.variants[k].discr.is_none() { return false; }
        k += 1;
    }
    true
}

fn cap_of(n: usize) -> (r: Option<u128>)
    ensures r matches Some(p) ==> n <= 8 && p <= 0x1_0000_0000_0000_0000 && p == ctmir::sem_eff_agree_b::cap(n as nat),
{
    proof { reveal_with_fuel(ctmir::sem_eff_agree_b::cap, 9); }
    match n { 1 => Some(0x100), 2 => Some(0x1_0000), 4 => Some(0x1_0000_0000), 8 => Some(0x1_0000_0000_0000_0000), _ => None }
}

/// `enum_num` for a tag that is a pointer.
fn of_null(a: &mut Arena, c: &Dump, t: Ty, row: &Adt, lim: u128, w: &Dw, tag: &Vec<Ck>, p: CK, en: &TagEncoding, off: usize) -> (r: Option<usize>)
    requires
        old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, tag@), adt_row(*c.m, t) == Some(*row), lim <= 0x1_0000_0000_0000_0000, *w == (Dw::Tag { off, n: 8 }), tag@ == seq![Ck { n: 8, k: p }], p is Word || p is Own,
        layout(*c.m, t) matches Some(l) && l.variants is Multiple && tag_at(l) == Some((off as nat, 8nat, *en)),
        forall|k: int| 0 <= k < row.variants@.len() ==> ((#[trigger] row.variants@[k]).discr matches Some(d) && d < lim),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(o) ==> final(a).has(o) && forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, old(a).ns@, q, tag@, tag_bs(*w, bs)) && seats(v.kn, v.mem, v.l) && owned(v) ==> #[trigger] gives(*c.m, t, bs, val(final(a).ns@, q, o), lim),
{
    hide(cks_ok);
    hide(cks_in);
    if !all_discr(row, 0x1_0000_0000_0000_0000, true) { return None; }
    let ghost a0 = *a;
    let s = null_of(a, tag, p);
    let ghost a1 = *a;
    let o = match null_niche(a, en, s) { Some(o) => o, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, tag@, tag_bs(*w, bs)) && seats(v.kn, v.mem, v.l) && owned(v) implies #[trigger] gives(*c.m, t, bs, val(a.ns@, q, o), lim) by {
            let y = part(bs, off as nat, 8);
            lemma2_to64();
            ctmir::sem_eff_xb::lemma_dec_bound(y);
            if tag_good(*c.m, t, bs) { lemma_clean(y, ptr_tag(layout(*c.m, t)->Some_0)); }
            if let Some(x) = dec(y) { assert(tag_good(*c.m, t, bs) ==> (x == 0) == (val(a1.ns@, q, s) == 0)); }
            if tag_good(*c.m, t, bs) && dec(y) is Some { let x = dec(y)->Some_0; assert(tag_variant(*row, *en, x, 64) == Some(val(a.ns@, q, o) as nat)); }
        }
    }
    Some(o)
}

/// The number of an enum's discriminant.
fn enum_num(a: &mut Arena, c: &Dump, t: Ty, row: &Adt, lim: u128, w: &Dw, tag: &Vec<Ck>) -> (r: Option<usize>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, tag@), adt_row(*c.m, t) == Some(*row), lim <= 0x1_0000_0000_0000_0000,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(o) ==> final(a).has(o) && forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, old(a).ns@, q, tag@, tag_bs(*w, bs)) && seats(v.kn, v.mem, v.l) && owned(v) ==> #[trigger] gives(*c.m, t, bs, val(final(a).ns@, q, o), lim),
{
    hide(cks_ok);
    hide(cks_in);
    let ghost a0 = *a;
    let l = match x_layout(c, t) { Some(l) => l, None => return None };
    if !all_discr(row, lim, false) || !named(row) { return None; }
    match (w, &l.variants) {
        (Dw::Of(i), VariantsShape::Single { index }) => {
            if *i != *index || *i >= row.variants.len() { return None; }
            match row.variants[*i].discr { Some(d) => Some(konst(a, d as u64)), None => None }
        },
        (Dw::Tag { off, n: k }, VariantsShape::Multiple { .. }) => {
            let en = match x_tag_at(l) { Some((o1, n1, en)) => if o1 == *off && n1 == *k { en } else { return None }, None => return None };
            if !(*k == 1 || *k == 2 || *k == 4 || *k == 8) { return None; }
            if let Some(p) = a_ptr(tag) { return if *k == 8 { of_null(a, c, t, row, lim, w, tag, p, en, *off) } else { None }; }
            let s = match int_of(a, tag) { Some(s) => s, None => return None };
            let ghost a1 = *a;
            let o = match of_tag(a, row, en, *k, s) { Some(o) => o, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
            proof {
                lemma_ext_trans(a0, a1, *a);
                assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, tag@, tag_bs(*w, bs)) && seats(v.kn, v.mem, v.l) && owned(v) implies #[trigger] gives(*c.m, t, bs, val(a.ns@, q, o), lim) by {
                    let y = part(bs, *off as nat, *k as nat);
                    assert(num_ok(int_val(y), val(a1.ns@, q, s)));
                    lemma2_to64();
                    lemma2_to64_rest();
                    ctmir::sem_eff_xb::lemma_dec_bound(y);
                    if dec(y) is Some {
                        assert(stands(*row, *en, *k as nat, val(a1.ns@, q, s) as nat, val(a.ns@, q, o)));
                        if let Ok(j) = active(*c.m, t, bs) { assert(row.variants@[j as int].discr is Some); }
                    }
                }
            }
            Some(o)
        },
        _ => None,
    }
}

/// The tag of `k` bytes that is `v` is one that the layout allows.
proof fn lemma_tag_low(m: MirCrate, t: Ty, l: ctmir::mir::LayoutShape, off: nat, k: nat, hi: u64, bs: Seq<AB>, w: u64)
    requires layout(m, t) == Some(l), l.variants is Multiple, tag_at(l) matches Some(x) && x.0 == off && x.1 == k, tag_range(l) == (0u128, hi as u128), num_ok(int_val(part(bs, off, k)), w), k <= 8, active(m, t, bs) is Ok,
    ensures w <= hi,
{
    let y = part(bs, off, k);
    lemma2_to64();
    lemma2_to64_rest();
    ctmir::sem_eff_xb::lemma_dec_bound(y);
}

/// **What a tag that is read says of itself**: a term and its value, if the bytes `bs` are a value of type `t`. Nothing for a tag that is a pointer, may be any number, or whose
/// range does not begin at 0.
pub fn tag_fact(a: &mut Arena, c: &Dump, t: Ty, w: &Dw, tag: &Vec<Ck>) -> (r: Option<(usize, u64)>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, tag@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((x, u)) ==> w is Tag && final(a).has(x) && forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, old(a).ns@, q, tag@, tag_bs(*w, bs)) && active(*c.m, t, bs) is Ok ==> val(final(a).ns@, q, x) == u,
{
    hide(cks_ok);
    hide(cks_in);
    hide(active);
    hide(tag_range);
    let ghost a0 = *a;
    proof { crate::tv_mt::lemma_ext_refl(a0); }
    let (off, k) = match w { Dw::Tag { off, n } => (*off, *n), _ => return None };
    let l = x_layout(c, t)?;
    if !matches!(l.variants, VariantsShape::Multiple { .. }) || !(k == 1 || k == 2 || k == 4 || k == 8) { return None; }
    match x_tag_at(l) { Some((o1, n1, _)) => if o1 != off || n1 != k { return None; }, None => return None }
    let (lo, hi) = x_tag_range(l);
    if lo != 0 || hi >= u64::MAX as u128 { return None; }
    let hi = hi as u64;
    let s = int_of(a, tag);
    let ghost a1 = *a;
    let s = s?;
    let z = konst(a, hi + 1);
    let ghost a2 = *a;
    let x = bin(a, Op::Lt, s, z, crate::tv_step_opnd::FUEL);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        lemma_ext_trans(a1, a2, *a);
        assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, tag@, tag_bs(*w, bs)) && active(*c.m, t, bs) is Ok implies val(a.ns@, q, x) == 1 by {
            lemma_tag_low(*c.m, t, *l, off as nat, k as nat, hi, bs, val(a1.ns@, q, s));
            crate::tv_term::lemma_ext_val(a1, a2, q, s);
        }
    }
    if matches!(a.ns[x], Node::Const(_)) { return None; }
    Some((x, 1))
}

/// **The discriminant** of a value of type `t` whose tag is the chunks `tag`.
pub fn discr_rv(a: &mut Arena, c: &Dump, t: Ty, dt: Ty, w: &Dw, tag: &Vec<Ck>) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, tag@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> discr_ty(*c.m, t, dt) && cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, old(a).ns@, q, tag@, tag_bs(*w, bs)) && seats(v.kn, v.mem, v.l) && owned(v)
            ==> done(#[trigger] discr_bs(*c.m, t, bs, dt), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(gives);
    hide(discr_bs);
    let (row, it) = match (x_row(c, t), x_prim(c, dt)) { (Some(r), Some(i)) => (r, i), _ => return None };
    if !matches!(x_rigid(c, t), Some(RigidTy::Adt(_, _))) { return None; }
    let n = x_pbytes(&it);
    let lim = match cap_of(n) { Some(l) => l, None => return None };
    let ghost a0 = *a;
    let o = if !matches!(row.kind, AdtKind::Enum) { konst(a, 0) } else { match enum_num(a, c, t, row, lim, w, tag) { Some(o) => o, None => return None } };
    let z = int_ck(n, o);
    proof {
        assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, tag@, tag_bs(*w, bs)) && seats(v.kn, v.mem, v.l) && owned(v) implies done(#[trigger] discr_bs(*c.m, t, bs, dt), v, a.ns@, q, z@) by {
            if row.kind is Enum { assert(gives(*c.m, t, bs, val(a.ns@, q, o), lim)); }
            lemma_discr(*c.m, t, dt, bs, val(a.ns@, q, o), lim);
            assert(cks_ok(v, a.ns@, q, z@, enc(val(a.ns@, q, o) as nat, n as nat, None)));
        }
    }
    Some(z)
}

} // verus!
