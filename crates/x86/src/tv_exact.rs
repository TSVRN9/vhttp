//! The other direction of `tv_layout` (docs/x86/design.md §8.5): a shape is **exact** when every representation of a value is one the
//! shape describes (`sh_exact`), so that a parameter's bytes determine its value. `x_exact` checks a shape against the type and
//! the dump's layout again; it says no whenever a part is not known (`Sh::No`).
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
use crate::tv_layout::*;
use crate::tv_mir_int::width;
use crate::tv_mode::{x_size, x_strip};
#[cfg(verus_keep_ghost)]
use ctcore::sem::{bits, Val};
use ctmir::eval_tab::{t_adt_row, t_const_usize, t_int_ty, t_layout, t_rigid, Tabs};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::lower_const::x_tag_bytes;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, pow2};
use vstd::prelude::*;

verus! {

/// Every representation of a `t` holds its value by `s`.
pub open spec fn sh_exact(m: MirCrate, t: Ty, s: Sh) -> bool {
    forall|v: Val, rd: spec_fn(int) -> u8, o: int, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool|
        #[trigger] repr(m, t, v, rd, o, mem, ok) ==> holds(s, v, rd, o)
}

/// Bytes whose tag selects variant `k` satisfy `tg`.
pub open spec fn tg_exact(row: Adt, enc: TagEncoding, off: usize, n: nat, k: nat, tg: Tg) -> bool {
    forall|rd: spec_fn(int) -> u8, o: int| tag_variant(row, enc, #[trigger] rd_le(rd, o + off, n), 8 * n) == Some(k) ==> tg_ok(tg, rd, o)
}

proof fn lemma_find_is<T>(s: Seq<T>, p: spec_fn(T) -> bool, k: nat, i: nat)
    requires find_from(s, p, k) == Some(i),
    ensures k <= i < s.len(), p(s[i as int]),
    decreases s.len() - k,
{
    if k < s.len() && !p(s[k as int]) { lemma_find_is(s, p, k + 1, i); }
}

/// `t` from its distance to `ns`.
proof fn lemma_back(t: int, ns: int, md: int, d: int)
    requires 0 <= t < md, 0 <= ns, (t - ns) % md == d,
    ensures t == (ns % md + d) % md,
{
    lemma_fundamental_div_mod(t - ns, md);
    lemma_fundamental_div_mod(ns, md);
    let (a, b) = ((t - ns) / md, ns / md);
    assert(t == md * (a + b) + (ns % md + d)) by (nonlinear_arith) requires t - ns == md * a + d, ns == md * b + ns % md;
    lemma_mod_multiples_vanish(a + b, ns % md + d, md);
    lemma_small_mod(t as nat, md as nat);
}

/// `t` in a range that does not wrap is as far from its start as it seems.
proof fn lemma_in(t: int, ns: int, md: int)
    requires 0 <= t < md, 0 <= ns, ns % md <= t,
    ensures (t - ns) % md == t - ns % md,
{
    lemma_fundamental_div_mod(ns, md);
    let b = ns / md;
    assert(t - ns == md * (-b) + (t - ns % md)) by (nonlinear_arith) requires ns == md * b + ns % md;
    lemma_mod_multiples_vanish(-b, t - ns % md, md);
    lemma_mod_bound(ns, md);
    lemma_small_mod((t - ns % md) as nat, md as nat);
}

fn x_tg_exact(row: &Adt, enc: &TagEncoding, off: usize, n: usize, k: usize, tg: &Tg) -> (r: bool)
    ensures r ==> tg_exact(*row, *enc, off, n as nat, k as nat, *tg),
{
    proof { lemma2_to64(); }
    let md: u128 = if n == 1 { 0x100 } else if n == 2 { 0x1_0000 } else if n == 4 { 0x1_0000_0000 } else if n == 8 { 0x1_0000_0000_0000_0000 } else { return false };
    assert(md == pow2(8 * n as nat));
    match (enc, tg) {
        (_, Tg::Any) => true,
        (TagEncoding::Direct, Tg::Is { off: f, n: c, v }) => {
            if *f != off || *c as usize != n || k >= row.variants.len() { return false; }
            let d = match row.variants[k].discr { Some(d) => d, None => return false };
            if d % md != *v as u128 { return false; }
            proof {
                assert forall|rd: spec_fn(int) -> u8, o: int| tag_variant(*row, *enc, #[trigger] rd_le(rd, o + off, n as nat), 8 * n as nat) == Some(k as nat) implies tg_ok(*tg, rd, o) by {
                    let t = rd_le(rd, o + off, n as nat);
                    let p = |v: AdtVariant| v.discr is Some && (v.discr->Some_0 as int) % (pow2(8 * n as nat) as int) == t as int;
                    lemma_find_is(row.variants@, p, 0, k as nat);
                }
            }
            true
        },
        (TagEncoding::Niche { untagged_variant, niche_variants, niche_start }, Tg::Is { off: f, n: c, v }) => {
            let (a, b) = (niche_variants.start, niche_variants.end);
            if *f != off || *c as usize != n || a > b || k < a || k > b || k == *untagged_variant { return false; }
            if (*niche_start % md + (k - a) as u128) % md != *v as u128 { return false; }
            proof {
                assert forall|rd: spec_fn(int) -> u8, o: int| tag_variant(*row, *enc, #[trigger] rd_le(rd, o + off, n as nat), 8 * n as nat) == Some(k as nat) implies tg_ok(*tg, rd, o) by {
                    lemma_rd_bound(rd, o + off, n as nat);
                    let t = rd_le(rd, o + off, n as nat) as int;
                    lemma_mod_bound(t - *niche_start as int, md as int);
                    lemma_back(t, *niche_start as int, md as int, k - a);
                }
            }
            true
        },
        (TagEncoding::Niche { untagged_variant, niche_variants, niche_start }, Tg::Not { off: f, n: c, lo, hi }) => {
            let (a, b) = (niche_variants.start, niche_variants.end);
            if *f != off || *c as usize != n || a > b || k != *untagged_variant || a <= k && k <= b { return false; }
            let ns = *niche_start % md;
            if ns != *lo as u128 || ns + (b - a) as u128 != *hi as u128 { return false; }
            proof {
                assert forall|rd: spec_fn(int) -> u8, o: int| tag_variant(*row, *enc, #[trigger] rd_le(rd, o + off, n as nat), 8 * n as nat) == Some(k as nat) implies tg_ok(*tg, rd, o) by {
                    lemma_rd_bound(rd, o + off, n as nat);
                    let t = rd_le(rd, o + off, n as nat) as int;
                    lemma_mod_bound(t - *niche_start as int, md as int);
                    if *lo <= t <= *hi { lemma_in(t, *niche_start as int, md as int); }
                }
            }
            true
        },
        _ => false,
    }
}

/// `fs` are the offsets of `o` with exact shapes of the types `ts`.
pub open spec fn fields_exact(m: MirCrate, ts: Seq<Ty>, o: Seq<MachineSize>, fs: Seq<(usize, Sh)>) -> bool {
    fs.len() == ts.len() && o.len() == ts.len()
        && forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).0 == o[i].num_bits / 8 && sh_exact(m, ts[i], fs[i].1)
}

fn x_fields_exact(m: &MirCrate, tb: &Tabs, ts: &Vec<Ty>, o: &Vec<MachineSize>, fs: &Vec<(usize, Sh)>, tf: usize) -> (r: bool)
    requires tabs_ok(*m, *tb), tf == tfuel(*m),
    ensures r ==> fields_exact(*m, ts@, o@, fs@),
    decreases fs, 0nat,
{
    if fs.len() != ts.len() || o.len() != ts.len() { return false; }
    let mut i: usize = 0;
    while i < fs.len()
        invariant
            tabs_ok(*m, *tb), tf == tfuel(*m), i <= fs@.len(), fs@.len() == ts@.len(), o@.len() == ts@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] fs@[j]).0 == o@[j].num_bits / 8 && sh_exact(*m, ts@[j], fs@[j].1),
        decreases fs@.len() - i,
    {
        proof { assert(fs@[i as int] == fs[i as int]); }
        if fs[i].0 != o[i].num_bits / 8 || !x_exact(m, tb, ts[i], &fs[i].1, tf) { return false; }
        i += 1;
    }
    true
}

/// Bytes with the tag of variant `k` satisfy `vr.tg`, and its fields are exact.
pub open spec fn var_exact(m: MirCrate, row: Adt, l: LayoutShape, k: int, vr: Vr) -> bool {
    forall|rd: spec_fn(int) -> u8, o: int| (#[trigger] variant_at(row, l, k as nat, rd, o)) matches Some(os)
        ==> tg_ok(vr.tg, rd, o) && fields_exact(m, row.variants@[k].fields@, os, vr.fs@)
}

fn x_var_exact(m: &MirCrate, tb: &Tabs, row: &Adt, l: &LayoutShape, k: usize, vr: &Vr, tf: usize) -> (r: bool)
    requires tabs_ok(*m, *tb), tf == tfuel(*m), k < row.variants@.len(),
    ensures r ==> var_exact(*m, *row, *l, k as int, *vr),
    decreases vr, 1nat,
{
    let ts = &row.variants[k].fields;
    match &l.variants {
        VariantsShape::Single { index } => match &l.fields {
            FieldsShape::Arbitrary { offsets } => *index != k || matches!(vr.tg, Tg::Any) && x_fields_exact(m, tb, ts, offsets, &vr.fs, tf),
            _ => false,
        },
        VariantsShape::Multiple { tag, tag_encoding, tag_field, variants } => match (tag, &l.fields) {
            (Scalar::Initialized { value, valid_range: _ }, FieldsShape::Arbitrary { offsets }) => {
                if *tag_field >= offsets.len() || k >= variants.len() { return false; }
                let n = match x_tag_bytes(value) { Some(n) => n, None => return false };
                let off = offsets[*tag_field].num_bits / 8;
                x_tg_exact(row, tag_encoding, off, n, k, &vr.tg) && x_fields_exact(m, tb, ts, &variants[k].offsets, &vr.fs, tf)
            },
            _ => false,
        },
        _ => false,
    }
}

fn x_vars_exact(m: &MirCrate, tb: &Tabs, row: &Adt, l: &LayoutShape, ks: &Vec<Vr>, tf: usize) -> (r: bool)
    requires tabs_ok(*m, *tb), tf == tfuel(*m),
    ensures r ==> ks@.len() == row.variants@.len() && forall|k: int| 0 <= k < ks@.len() ==> var_exact(*m, *row, *l, k, #[trigger] ks@[k]),
    decreases ks, 2nat,
{
    if ks.len() != row.variants.len() { return false; }
    let mut k: usize = 0;
    while k < ks.len()
        invariant
            tabs_ok(*m, *tb), tf == tfuel(*m), k <= ks@.len(), ks@.len() == row.variants@.len(),
            forall|j: int| 0 <= j < k ==> var_exact(*m, *row, *l, j, #[trigger] ks@[j]),
        decreases ks@.len() - k,
    {
        if !x_var_exact(m, tb, row, l, k, &ks[k], tf) { return false; }
        k += 1;
    }
    true
}

proof fn lemma_adt_exact(m: MirCrate, t: Ty, row: Adt, l: LayoutShape, ks: Vec<Vr>)
    requires
        size_of(m, t, tfuel(m)) != Some(0nat), rigid(m, t) is Some, rigid(m, t)->Some_0 is Adt, adt_row(m, t) == Some(row), layout(m, t) == Some(l),
        strip_pat(m, t) == t, ks@.len() == row.variants@.len(), forall|k: int| 0 <= k < ks@.len() ==> var_exact(m, row, l, k, #[trigger] ks@[k]),
    ensures sh_exact(m, t, Sh::Adt(ks)),
{
    let s = Sh::Adt(ks);
    assert forall|v: Val, rd: spec_fn(int) -> u8, o: int, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool|
        #[trigger] repr(m, t, v, rd, o, mem, ok) implies holds(s, v, rd, o) by {
        let (k, vs) = (v->Adt_0, v->Adt_1);
        assert(v is Adt);
        let vr = ks@[k as int];
        let os = variant_at(row, l, k, rd, o)->Some_0;
        assert(var_exact(m, row, l, k as int, vr));
        let ts = row.variants@[k as int].fields@;
        assert(fields_exact(m, ts, os, vr.fs@));
        assert forall|i: int| 0 <= i < vr.fs@.len() implies holds((#[trigger] vr.fs@[i]).1, vs[i], rd, o + vr.fs@[i].0) by {
            assert(repr(m, ts[i], vs[i], rd, o + os[i].num_bits / 8, mem, ok));
        }
    }
}

proof fn lemma_strip_exact(m: MirCrate, t0: Ty, s: Sh)
    requires sh_exact(m, strip_pat(m, t0), s), strip_pat(m, strip_pat(m, t0)) == strip_pat(m, t0),
    ensures sh_exact(m, t0, s),
{
    let t = strip_pat(m, t0);
    assert forall|v: Val, rd: spec_fn(int) -> u8, o: int, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool|
        #[trigger] repr(m, t0, v, rd, o, mem, ok) implies holds(s, v, rd, o) by {
        assert(repr(m, t, v, rd, o, mem, ok));
    }
}

/// `s` is an exact shape of `t`; `tf` is `tfuel(m)`.
pub fn x_exact(m: &MirCrate, tb: &Tabs, t: Ty, s: &Sh, tf: usize) -> (r: bool)
    requires tabs_ok(*m, *tb), tf == tfuel(*m),
    ensures r ==> sh_exact(*m, t, *s),
    decreases s, 3nat,
{
    let ghost t0 = t;
    let t = x_strip(m, tb, t);
    proof { lemma2_to64(); }
    if let Sh::Zst = s { return true; }
    let z = match x_size(m, tb, t, tf) { Some(z) => z, None => return false };
    if z == 0 { return false; }
    if let Some(it) = t_int_ty(m, tb, t) {
        let w = match width(&it) { Some(w) => w, None => return false };
        return match s {
            Sh::Int(n, max) => w == 1 && *n == 1 && *max == 1 || w == 8 && *n == 1 && *max == 0xff || w == 16 && *n == 2 && *max == 0xffff
                || w == 32 && *n == 4 && *max == 0xffff_ffff || w == 64 && *n == 8 && *max == u64::MAX,
            _ => false,
        };
    }
    if x_strip(m, tb, t) != t { return false; }
    let r = match (t_rigid(m, tb, t), s) {
        (Some(RigidTy::Tuple(ts)), Sh::Tup(fs)) => match t_layout(m, tb, t) {
            Some(l) => match &l.fields {
                FieldsShape::Arbitrary { offsets } => {
                    if !x_fields_exact(m, tb, ts, offsets, fs, tf) { return false; }
                    proof {
                        assert forall|v: Val, rd: spec_fn(int) -> u8, o: int, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool|
                            #[trigger] repr(*m, t, v, rd, o, mem, ok) implies holds(*s, v, rd, o) by {
                            let vs = v->Tup_0;
                            assert(v is Tup);
                            assert forall|i: int| 0 <= i < fs@.len() implies holds((#[trigger] fs@[i]).1, vs[i], rd, o + fs@[i].0) by {
                                assert(repr(*m, ts@[i], vs[i], rd, o + offsets@[i].num_bits / 8, mem, ok));
                            }
                        }
                    }
                    true
                },
                _ => false,
            },
            None => false,
        },
        (Some(RigidTy::Array(e, c)), Sh::Arr { n, z, e: b }) => {
            match x_size(m, tb, *e, tf) { Some(k) => if k != *z { return false; }, None => return false }
            match t_const_usize(m, tb, c.id) { Some(k) => if k != *n as u64 { return false; }, None => return false }
            if !x_exact(m, tb, *e, &**b, tf) { return false; }
            proof {
                assert forall|v: Val, rd: spec_fn(int) -> u8, o: int, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool|
                    #[trigger] repr(*m, t, v, rd, o, mem, ok) implies holds(*s, v, rd, o) by {
                    let vs = v->Arr_0;
                    assert(v is Arr);
                    assert forall|i: int| 0 <= i < vs.len() implies holds(**b, #[trigger] vs[i], rd, o + i * *z) by { assert(repr(*m, *e, vs[i], rd, o + i * *z, mem, ok)); }
                }
            }
            true
        },
        (Some(RigidTy::Adt(_, _)), Sh::Adt(ks)) => {
            let (row, l) = match (t_adt_row(m, tb, t), t_layout(m, tb, t)) { (Some(r), Some(l)) => (r, l), _ => return false };
            if !x_vars_exact(m, tb, row, l, ks, tf) { return false; }
            proof { lemma_adt_exact(*m, t, *row, *l, *ks); }
            true
        },
        _ => false,
    };
    proof { if r { lemma_strip_exact(*m, t0, *s); } }
    r
}

} // verus!
