//! The bytes of a type's values as `tv` checks them (docs/x86/design.md §8.5): a **shape** is a type with its layout read
//! off, so that a value can be compared with bytes without the crate. `x_shape` is right when `holds` implies
//! `abi_val::repr` (`sh_right`). What it does not know it calls `No`, which holds nothing: so an enum is usable through its
//! other variants, and nothing outside `repr` is accepted.
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
use crate::tv_mir_int::width;
use crate::tv_mode::{x_size, x_strip};
#[cfg(verus_keep_ghost)]
use ctcore::sem::{bits, Val};
use ctmir::eval_tab::{t_adt_row, t_const_usize, t_int_ty, t_layout, t_rigid, t_vec_elem, Tabs};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::lower_const::{x_tag_bytes, x_tag_variant};
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, pow2};
use vstd::prelude::*;

verus! {

/// What the tag's `n` bytes at `off` say of a variant: nothing, the value `v`, or none of `lo..=hi`.
#[derive(Clone, Copy)]
pub enum Tg { Any, Is { off: usize, n: u8, v: u64 }, Not { off: usize, n: u8, lo: u64, hi: u64 } }

/// `Zst`: no bytes; `Int(n, max)`: `n` bytes, at most `max`; `Tup`, `Adt`: the fields' offsets and shapes, an ADT's by
/// variant; `Arr`: `n` elements `z` bytes apart; `No`: not supported.
pub enum Sh { No, Zst, Int(u8, u64), Tup(Vec<(usize, Sh)>), Adt(Vec<Vr>), Arr { n: usize, z: usize, e: Box<Sh> } }

pub struct Vr { pub tg: Tg, pub fs: Vec<(usize, Sh)> }

pub open spec fn tg_ok(t: Tg, rd: spec_fn(int) -> u8, o: int) -> bool {
    match t {
        Tg::Any => true,
        Tg::Is { off, n, v } => rd_le(rd, o + off, n as nat) == v,
        Tg::Not { off, n, lo, hi } => !(lo <= rd_le(rd, o + off, n as nat) <= hi),
    }
}

/// `v` is what `rd` holds from offset `o`, by the shape `s`.
pub open spec fn holds(s: Sh, v: Val, rd: spec_fn(int) -> u8, o: int) -> bool
    decreases s,
{
    match s {
        Sh::No => false,
        Sh::Zst => true,
        Sh::Int(n, max) => v matches Val::Int(x) && x == rd_le(rd, o, n as nat) && x <= max,
        Sh::Tup(fs) => v matches Val::Tup(vs) && vs.len() == fs@.len()
            && forall|i: int| 0 <= i < fs@.len() ==> holds((#[trigger] fs@[i]).1, vs[i], rd, o + fs@[i].0),
        Sh::Adt(ks) => v matches Val::Adt(k, vs) && k < ks@.len() && tg_ok(ks@[k as int].tg, rd, o) && vs.len() == ks@[k as int].fs@.len()
            && forall|i: int| 0 <= i < ks@[k as int].fs@.len() ==> holds((#[trigger] ks@[k as int].fs@[i]).1, vs[i], rd, o + ks@[k as int].fs@[i].0),
        Sh::Arr { n, z, e } => v matches Val::Arr(vs) && vs.len() == n
            && forall|i: int| 0 <= i < vs.len() ==> holds(*e, #[trigger] vs[i], rd, o + i * z),
    }
}

/// Bytes that hold a value by `s` represent it as a `t`, whatever the memory.
pub open spec fn sh_right(m: MirCrate, t: Ty, s: Sh) -> bool {
    forall|v: Val, rd: spec_fn(int) -> u8, o: int, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool|
        #[trigger] holds(s, v, rd, o) ==> #[trigger] repr(m, t, v, rd, o, mem, ok)
}

pub open spec fn n_of(n: nat) -> bool { n == 1 || n == 2 || n == 4 || n == 8 }

/// `n` little-endian bytes are below `2^(8n)`.
pub proof fn lemma_rd_bound(rd: spec_fn(int) -> u8, o: int, n: nat)
    requires n_of(n),
    ensures rd_le(rd, o, n) < pow2(8 * n),
{
    lemma2_to64();
    reveal_with_fuel(rd_le, 9);
}

/// `(t - ns) mod md` for a niche that does not wrap.
proof fn lemma_rel(t: int, ns: int, md: int)
    requires 0 <= t < md, 0 <= ns, md > 0,
    ensures (t - ns) % md == if t >= ns % md { t - ns % md } else { t + (md - ns % md) },
{
    let nsm = ns % md;
    lemma_fundamental_div_mod(ns, md);
    let q = ns / md;
    lemma_mod_bound(ns, md);
    lemma_mod_multiples_vanish(-q, t - nsm, md);
    assert(md * (-q) + (t - nsm) == t - ns) by (nonlinear_arith) requires ns == md * q + nsm;
    if t >= nsm {
        lemma_small_mod((t - nsm) as nat, md as nat);
    } else {
        lemma_mod_multiples_vanish(1, t - nsm, md);
        lemma_small_mod((t + (md - nsm)) as nat, md as nat);
    }
}

/// The tag `tg` puts the bytes in variant `k`.
pub open spec fn tg_right(row: Adt, enc: TagEncoding, off: usize, n: nat, k: nat, tg: Tg) -> bool {
    forall|rd: spec_fn(int) -> u8, o: int| #[trigger] tg_ok(tg, rd, o) ==> tag_variant(row, enc, rd_le(rd, o + off, n), 8 * n) == Some(k)
}

/// The tag of variant `k` in `n` bytes at `off`.
fn x_tg(row: &Adt, enc: &TagEncoding, off: usize, n: usize, k: usize) -> (r: Option<Tg>)
    ensures r matches Some(tg) ==> tg_right(*row, *enc, off, n as nat, k as nat, tg),
{
    proof { lemma2_to64(); }
    let md: u128 = if n == 1 { 0x100 } else if n == 2 { 0x1_0000 } else if n == 4 { 0x1_0000_0000 } else if n == 8 { 0x1_0000_0000_0000_0000 } else { return None };
    assert(md == pow2(8 * n as nat));
    let v: u128 = match enc {
        TagEncoding::Direct => if k < row.variants.len() { match row.variants[k].discr { Some(d) => d % md, None => return None } } else { return None },
        TagEncoding::Niche { untagged_variant, niche_variants, niche_start } => {
            let (a, b) = (niche_variants.start, niche_variants.end);
            if a > b { return None; }
            let ns = *niche_start % md;
            let c = (b - a) as u128;
            if k == *untagged_variant {
                if ns + c >= md { return None; }
                let tg = Tg::Not { off, n: n as u8, lo: ns as u64, hi: (ns + c) as u64 };
                proof {
                    assert forall|rd: spec_fn(int) -> u8, o: int| #[trigger] tg_ok(tg, rd, o) implies tag_variant(*row, *enc, rd_le(rd, o + off, n as nat), 8 * n as nat) == Some(k as nat) by {
                        lemma_rd_bound(rd, o + off, n as nat);
                        lemma_rel(rd_le(rd, o + off, n as nat) as int, *niche_start as int, md as int);
                    }
                }
                return Some(tg);
            }
            if k < a || k > b { return None; }
            (ns + (k - a) as u128) % md
        },
        _ => return None,
    };
    match x_tag_variant(row, enc, v, 8 * n) {
        Some(j) => if j == k {
            let tg = Tg::Is { off, n: n as u8, v: v as u64 };
            assert(v < md);
            assert forall|rd: spec_fn(int) -> u8, o: int| #[trigger] tg_ok(tg, rd, o) implies tag_variant(*row, *enc, rd_le(rd, o + off, n as nat), 8 * n as nat) == Some(k as nat) by {}
            Some(tg)
        } else { None },
        None => None,
    }
}

/// `fs` are the offsets of `o` with shapes of the types `ts`.
pub open spec fn fields_are(m: MirCrate, ts: Seq<Ty>, o: Seq<MachineSize>, fs: Seq<(usize, Sh)>) -> bool {
    fs.len() == ts.len() && o.len() == ts.len()
        && forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).0 == o[i].num_bits / 8 && sh_right(m, ts[i], fs[i].1)
}

fn x_fields(m: &MirCrate, tb: &Tabs, ts: &Vec<Ty>, o: &Vec<MachineSize>, tf: usize, f: usize) -> (r: Option<Vec<(usize, Sh)>>)
    requires tabs_ok(*m, *tb), tf == tfuel(*m),
    ensures r matches Some(fs) ==> fields_are(*m, ts@, o@, fs@),
    decreases f, 1nat,
{
    if ts.len() != o.len() { return None; }
    let mut fs: Vec<(usize, Sh)> = Vec::new();
    let mut i: usize = 0;
    while i < ts.len()
        invariant
            tabs_ok(*m, *tb), tf == tfuel(*m), i <= ts@.len(), o@.len() == ts@.len(), fs@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] fs@[j]).0 == o@[j].num_bits / 8 && sh_right(*m, ts@[j], fs@[j].1),
        decreases ts@.len() - i,
    {
        let s = if f == 0 { Sh::No } else { x_shape(m, tb, ts[i], tf, f - 1) };
        proof { if f == 0 { assert(sh_right(*m, ts@[i as int], Sh::No)); } }
        fs.push((o[i].num_bits / 8, s));
        i += 1;
    }
    Some(fs)
}

/// The variants' tags and fields.
pub open spec fn vars_are(m: MirCrate, row: Adt, l: LayoutShape, ks: Seq<Vr>) -> bool {
    ks.len() <= row.variants@.len() && forall|k: int| 0 <= k < ks.len() ==> var_is(m, row, l, k, #[trigger] ks[k])
}

/// Bytes that hold variant `k` by `vr` have its tag, and its fields at the layout's offsets.
pub open spec fn var_is(m: MirCrate, row: Adt, l: LayoutShape, k: int, vr: Vr) -> bool {
    forall|rd: spec_fn(int) -> u8, o: int| #[trigger] tg_ok(vr.tg, rd, o) && (forall|i: int| 0 <= i < vr.fs@.len() ==> !((#[trigger] vr.fs@[i]).1 is No))
        ==> (variant_at(row, l, k as nat, rd, o) matches Some(os) && fields_are(m, row.variants@[k].fields@, os, vr.fs@))
}

/// A variant nothing is known of.
fn no_var() -> (r: Vr)
    ensures r.fs@.len() == 1, r.fs@[0].1 is No,
{
    let mut fs: Vec<(usize, Sh)> = Vec::new();
    fs.push((0, Sh::No));
    Vr { tg: Tg::Any, fs }
}

fn x_var(m: &MirCrate, tb: &Tabs, row: &Adt, l: &LayoutShape, k: usize, tf: usize, f: usize) -> (r: Vr)
    requires tabs_ok(*m, *tb), tf == tfuel(*m), k < row.variants@.len(),
    ensures var_is(*m, *row, *l, k as int, r),
    decreases f, 2nat,
{
    let ts = &row.variants[k].fields;
    match &l.variants {
        VariantsShape::Single { index } => {
            if *index != k { return no_var(); }
            match &l.fields {
                FieldsShape::Arbitrary { offsets } => match x_fields(m, tb, ts, offsets, tf, f) { Some(fs) => Vr { tg: Tg::Any, fs }, None => no_var() },
                _ => no_var(),
            }
        },
        VariantsShape::Multiple { tag, tag_encoding, tag_field, variants } => match (tag, &l.fields) {
            (Scalar::Initialized { value, valid_range: _ }, FieldsShape::Arbitrary { offsets }) => {
                if *tag_field >= offsets.len() || k >= variants.len() { return no_var(); }
                let n = match x_tag_bytes(value) { Some(n) => n, None => return no_var() };
                let off = offsets[*tag_field].num_bits / 8;
                let tg = match x_tg(row, tag_encoding, off, n, k) { Some(tg) => tg, None => return no_var() };
                match x_fields(m, tb, ts, &variants[k].offsets, tf, f) {
                    Some(fs) => {
                        let vr = Vr { tg, fs };
                        proof {
                            assert forall|rd: spec_fn(int) -> u8, o: int| #[trigger] tg_ok(vr.tg, rd, o) implies
                                variant_at(*row, *l, k as nat, rd, o) == Some(variants@[k as int].offsets@) by {
                                assert(tag_variant(*row, *tag_encoding, rd_le(rd, o + off, n as nat), 8 * n as nat) == Some(k as nat));
                            }
                        }
                        vr
                    },
                    None => no_var(),
                }
            },
            _ => no_var(),
        },
        _ => no_var(),
    }
}

proof fn lemma_adt_right(m: MirCrate, t: Ty, row: Adt, l: LayoutShape, ks: Vec<Vr>)
    requires
        rigid(m, t) is Some, rigid(m, t)->Some_0 is Adt, adt_row(m, t) == Some(row), layout(m, t) == Some(l), vec_elem(m, t) is None,
        !row.is_box, !(row.kind is Union), vars_are(m, row, l, ks@), strip_pat(m, t) == t,
    ensures sh_right(m, t, Sh::Adt(ks)),
{
    let s = Sh::Adt(ks);
    assert forall|v: Val, rd: spec_fn(int) -> u8, o: int, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool|
        #[trigger] holds(s, v, rd, o) implies #[trigger] repr(m, t, v, rd, o, mem, ok) by {
        let (k, vs) = (v->Adt_0, v->Adt_1);
        let vr = ks@[k as int];
        assert(var_is(m, row, l, k as int, vr));
        assert forall|i: int| 0 <= i < vr.fs@.len() implies !((#[trigger] vr.fs@[i]).1 is No) by { assert(holds(vr.fs@[i].1, vs[i], rd, o + vr.fs@[i].0)); }
        assert(tg_ok(vr.tg, rd, o));
        let os = variant_at(row, l, k, rd, o)->Some_0;
        assert forall|i: int| 0 <= i < vs.len() implies repr(m, row.variants@[k as int].fields@[i], #[trigger] vs[i], rd, o + os[i].num_bits / 8, mem, ok) by {
            assert(holds(vr.fs@[i].1, vs[i], rd, o + vr.fs@[i].0));
            assert(sh_right(m, row.variants@[k as int].fields@[i], vr.fs@[i].1));
        }
    }
}

proof fn lemma_strip_right(m: MirCrate, t0: Ty, s: Sh)
    requires sh_right(m, strip_pat(m, t0), s), strip_pat(m, strip_pat(m, t0)) == strip_pat(m, t0),
    ensures sh_right(m, t0, s),
{
    let t = strip_pat(m, t0);
    assert forall|v: Val, rd: spec_fn(int) -> u8, o: int, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool|
        #[trigger] holds(s, v, rd, o) implies #[trigger] repr(m, t0, v, rd, o, mem, ok) by {
        assert(repr(m, t, v, rd, o, mem, ok));
    }
}

/// The shape of `t`; `tf` is `tfuel(m)`, `f` bounds the nesting.
pub fn x_shape(m: &MirCrate, tb: &Tabs, t: Ty, tf: usize, f: usize) -> (r: Sh)
    requires tabs_ok(*m, *tb), tf == tfuel(*m),
    ensures sh_right(*m, t, r),
    decreases f, 3nat,
{
    let ghost t0 = t;
    let t = x_strip(m, tb, t);
    proof { lemma2_to64(); }
    if let Some(0) = x_size(m, tb, t, tf) { return Sh::Zst; }
    if let Some(it) = t_int_ty(m, tb, t) {
        let w = match width(&it) { Some(w) => w, None => return Sh::No };
        return if w == 1 { Sh::Int(1, 1) } else if w == 8 { Sh::Int(1, 0xff) } else if w == 16 { Sh::Int(2, 0xffff) }
            else if w == 32 { Sh::Int(4, 0xffff_ffff) } else { Sh::Int(8, u64::MAX) };
    }
    if f == 0 { return Sh::No; }
    match t_rigid(m, tb, t) {
        Some(RigidTy::Tuple(ts)) => match t_layout(m, tb, t) {
            Some(l) => match &l.fields {
                FieldsShape::Arbitrary { offsets } => match x_fields(m, tb, ts, offsets, tf, f - 1) {
                    Some(fs) => {
                        let s = Sh::Tup(fs);
                        proof {
                            assert forall|v: Val, rd: spec_fn(int) -> u8, o: int, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool|
                                #[trigger] holds(s, v, rd, o) implies #[trigger] repr(*m, t0, v, rd, o, mem, ok) by {
                                let vs = v->Tup_0;
                                assert forall|i: int| 0 <= i < vs.len() implies repr(*m, ts@[i], #[trigger] vs[i], rd, o + offsets@[i].num_bits / 8, mem, ok) by {
                                    assert(holds(fs@[i].1, vs[i], rd, o + fs@[i].0));
                                    assert(sh_right(*m, ts@[i], fs@[i].1));
                                }
                            }
                        }
                        s
                    },
                    None => Sh::No,
                },
                _ => Sh::No,
            },
            None => Sh::No,
        },
        Some(RigidTy::Array(e, c)) => {
            let z = match x_size(m, tb, *e, tf) { Some(z) => z, None => return Sh::No };
            let n = match t_const_usize(m, tb, c.id) { Some(n) => if n <= 0xffff_ffff { n as usize } else { return Sh::No }, None => return Sh::No };
            let b = Box::new(x_shape(m, tb, *e, tf, f - 1));
            let s = Sh::Arr { n, z, e: b };
            proof {
                assert forall|v: Val, rd: spec_fn(int) -> u8, o: int, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool|
                    #[trigger] holds(s, v, rd, o) implies #[trigger] repr(*m, t0, v, rd, o, mem, ok) by {
                    let vs = v->Arr_0;
                    assert forall|i: int| 0 <= i < vs.len() implies repr(*m, *e, #[trigger] vs[i], rd, o + i * z, mem, ok) by {
                        assert(holds(*b, vs[i], rd, o + i * z));
                    }
                }
            }
            s
        },
        Some(RigidTy::Adt(_, _)) => {
            let (row, l) = match (t_adt_row(m, tb, t), t_layout(m, tb, t)) { (Some(r), Some(l)) => (r, l), _ => return Sh::No };
            if t_vec_elem(m, tb, t).is_some() || row.is_box || matches!(row.kind, AdtKind::Union) { return Sh::No; }
            let mut ks: Vec<Vr> = Vec::new();
            let mut k: usize = 0;
            while k < row.variants.len()
                invariant
                    tabs_ok(*m, *tb), tf == tfuel(*m), k <= row.variants@.len(), ks@.len() == k, f > 0,
                    forall|j: int| 0 <= j < k ==> var_is(*m, *row, *l, j, #[trigger] ks@[j]),
                decreases row.variants@.len() - k,
            {
                let vr = x_var(m, tb, row, l, k, tf, f - 1);
                ks.push(vr);
                k += 1;
            }
            proof { lemma_adt_right(*m, t, *row, *l, ks); lemma_strip_right(*m, t0, Sh::Adt(ks)); }
            Sh::Adt(ks)
        },
        _ => Sh::No,
    }
}

} // verus!
