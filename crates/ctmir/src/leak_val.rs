//! **Two runs' bytes, with labels** (the value layer of the secret-reach theorem over `sem_eff`). A byte has a class: `N`, the
//! same in both runs and no part of a pointer; `S`, a number that may differ; `D`, the same in both runs, pointer or not. This
//! file holds what evaluation does to two byte strings that agree up to their classes, without a word on how the classes
//! are found or on where pointers go.
//!
//! An evaluation may fail in one run alone only by being undefined there (`ub`): a secret `bool` may hold 2 in one run.
//! Every other way to fail depends on types, on classes `N` and `D` and on the shape of memory, so both runs fail alike.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, offs_of, rigid, tag_bytes, tag_variant, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

/// The class of a byte.
#[allow(inconsistent_fields)]
pub enum Cb { N, S, D }

/// `c` may be read as `d`.
pub open spec fn cle(c: Cb, d: Cb) -> bool { c == d || c is N || d is S }

/// A byte in the two runs.
pub open spec fn bg(c: Cb, x: AB, y: AB) -> bool {
    match c {
        Cb::D => x == y,
        Cb::N => x == y && (x is By ==> x->By_1 is None),
        Cb::S => x == y || x is By && y is By && x->By_1 is None && y->By_1 is None,
    }
}

pub open spec fn lo(l: Seq<Cb>, x: Seq<AB>, y: Seq<AB>) -> bool {
    x.len() == l.len() && y.len() == l.len() && forall|i: int| 0 <= i < l.len() ==> bg(#[trigger] l[i], x[i], y[i])
}

pub open spec fn lle(l: Seq<Cb>, k: Seq<Cb>) -> bool { l.len() == k.len() && forall|i: int| 0 <= i < l.len() ==> cle(#[trigger] l[i], k[i]) }

/// No secret among the classes; all secret; all the same and maybe a pointer's.
pub open spec fn pb(l: Seq<Cb>) -> bool { forall|i: int| 0 <= i < l.len() ==> !((#[trigger] l[i]) is S) }

pub open spec fn alls(l: Seq<Cb>) -> bool { forall|i: int| 0 <= i < l.len() ==> (#[trigger] l[i]) is S }

pub open spec fn alld(l: Seq<Cb>) -> bool { forall|i: int| 0 <= i < l.len() ==> (#[trigger] l[i]) is D }

pub open spec fn cpart(l: Seq<Cb>, o: nat, n: nat) -> Seq<Cb> { l.subrange(o as int, (o + n) as int) }

pub open spec fn ub<T>(r: Result<T, Er>) -> bool { r matches Err(Er::Ub(_)) }

/// Two evaluations to bytes of classes `l`.
pub open spec fn rb(l: Seq<Cb>, r: Result<Seq<AB>, Er>, s: Result<Seq<AB>, Er>) -> bool {
    ub(r) || ub(s) || match (r, s) { (Ok(x), Ok(y)) => lo(l, x, y), (Err(a), Err(b)) => a == b, _ => false }
}

/// Bytes of an integer: public ones may be read anywhere, a secret one only as a secret.
pub open spec fn int_to(l: Seq<Cb>, k: Seq<Cb>) -> bool { pb(l) || alls(k) }

pub open spec fn alln(l: Seq<Cb>) -> bool { forall|i: int| 0 <= i < l.len() ==> (#[trigger] l[i]) is N }

pub open spec fn non(l: Seq<Cb>) -> bool { forall|i: int| 0 <= i < l.len() ==> !((#[trigger] l[i]) is N) }

/// A word that may be a pointer's, copied: a number to anywhere, a public word to classes that allow a pointer, any to a secret.
pub open spec fn word_le(l: Seq<Cb>, k: Seq<Cb>) -> bool { alln(l) || pb(l) && non(k) || alls(k) }

pub open spec fn word_to(l: Seq<Cb>, k: Seq<Cb>, w: nat) -> bool { w + 8 <= k.len() && w + 8 <= l.len() ==> word_le(cpart(l, w, 8), cpart(k, w, 8)) }

// ------------------------------------------------------------------ strings of bytes

pub proof fn lemma_lo_le(l: Seq<Cb>, k: Seq<Cb>, x: Seq<AB>, y: Seq<AB>)
    requires
        lo(l, x, y),
        lle(l, k),
    ensures
        lo(k, x, y),
{
    assert forall|i: int| 0 <= i < k.len() implies bg(#[trigger] k[i], x[i], y[i]) by { assert(cle(l[i], k[i]) && bg(l[i], x[i], y[i])); }
}

/// Without a secret the two are one.
pub proof fn lemma_lo_pub(l: Seq<Cb>, x: Seq<AB>, y: Seq<AB>)
    requires
        lo(l, x, y),
        pb(l),
    ensures
        x == y,
{
    assert forall|i: int| 0 <= i < x.len() implies x[i] == y[i] by { assert(bg(l[i], x[i], y[i]) && !(l[i] is S)); }
    assert(x =~= y);
}

pub proof fn lemma_lo_part(l: Seq<Cb>, x: Seq<AB>, y: Seq<AB>, o: nat, n: nat)
    requires
        lo(l, x, y),
        o + n <= l.len(),
    ensures
        lo(cpart(l, o, n), part(x, o, n), part(y, o, n)),
{
    assert forall|i: int| 0 <= i < n implies bg(#[trigger] cpart(l, o, n)[i], part(x, o, n)[i], part(y, o, n)[i]) by { assert(bg(l[o + i], x[o + i], y[o + i])); }
}

/// Uninitialised bytes agree in any class.
pub proof fn lemma_lo_blank(l: Seq<Cb>, n: nat)
    requires
        l.len() == n,
    ensures
        lo(l, blank(n), blank(n)),
{
}

/// Writing a part: the result has the classes `l` if both the rest and the part do.
pub proof fn lemma_lo_over(l: Seq<Cb>, x: Seq<AB>, y: Seq<AB>, o: nat, n: nat, a: Seq<AB>, b: Seq<AB>)
    requires
        lo(l, x, y),
        o + n <= l.len(),
        lo(cpart(l, o, n), a, b),
    ensures
        lo(l, over(x, o, a), over(y, o, b)),
{
    assert forall|i: int| 0 <= i < l.len() implies bg(#[trigger] l[i], over(x, o, a)[i], over(y, o, b)[i]) by {
        assert(bg(l[i], x[i], y[i]));
        if o <= i < o + n { assert(cpart(l, o, n)[i - o] == l[i]); assert(bg(cpart(l, o, n)[i - o], a[i - o], b[i - o])); }
    }
}

/// Equal integers without provenance agree in any class but need none.
pub proof fn lemma_lo_enc(l: Seq<Cb>, u: nat, v: nat, n: nat)
    requires
        l.len() == n,
        u == v || alls(l),
    ensures
        lo(l, enc(u, n, None), enc(v, n, None)),
{
    lemma_enc(u, n, None);
    lemma_enc(v, n, None);
    assert forall|i: int| 0 <= i < n implies bg(#[trigger] l[i], enc(u, n, None)[i], enc(v, n, None)[i]) by { }
}

/// Whether bytes hold a number is the same in both runs.
pub proof fn lemma_lo_dec(l: Seq<Cb>, x: Seq<AB>, y: Seq<AB>)
    requires
        lo(l, x, y),
    ensures
        dec(x) is Some <==> dec(y) is Some,
        pb(l) ==> dec(x) == dec(y),
    decreases l.len(),
{
    if pb(l) { lemma_lo_pub(l, x, y); }
    if l.len() > 0 {
        assert(bg(l[0], x[0], y[0]));
        assert(lo(l.drop_first(), x.drop_first(), y.drop_first())) by {
            assert forall|i: int| 0 <= i < l.len() - 1 implies bg(#[trigger] l.drop_first()[i], x.drop_first()[i], y.drop_first()[i]) by { assert(bg(l[i + 1], x[i + 1], y[i + 1])); }
        }
        lemma_lo_dec(l.drop_first(), x.drop_first(), y.drop_first());
    }
}

// ------------------------------------------------------------------ a typed copy

/// The integer types and the ones that hold a pointer, as `norm` tells them apart.
pub open spec fn is_ptr(r: RigidTy) -> bool { r is Ref || r is RawPtr || r is FnPtr }

/// **A typed copy** of a `t` from classes `l` to classes `k`: an integer's or a pointer's bytes are public or go to secret ones,
/// an enum's tag is not secret, a union keeps its bytes, and an enum's payload is good at every variant.
pub open spec fn nl(m: MirCrate, t: Ty, l: Seq<Cb>, k: Seq<Cb>, fuel: nat) -> bool
    decreases fuel, 0nat, 0nat,
{
    l.len() == k.len() && (fuel == 0 || match (szal(m, t), rigid(m, t)) {
        (Some((n, _)), Some(r)) => n == l.len() ==> {
            let f = (fuel - 1) as nat;
            if prim(m, t) is Some { int_to(l, k) } else {
                match r {
                    RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) | RigidTy::FnPtr(_) => word_to(l, k, 0) && (n == 16 ==> word_to(l, k, 8)),
                    RigidTy::Pat(base, _) => nl(m, base, l, k, f),
                    RigidTy::Array(_, _) => match (elem(m, t), arr_len(m, t)) { (Some((e, z)), Some(c)) => nl_elems(m, e, z, l, k, f, c), _ => true },
                    RigidTy::Tuple(_) | RigidTy::Closure(_, _) => match (fld_tys(m, t, 0), offs_of(layout(m, t)->Some_0.fields)) {
                        (Some(ts), Some(os)) => ts.len() == os.len() ==> nl_flds(m, ts, os, l, k, f, ts.len()),
                        _ => true,
                    },
                    RigidTy::Adt(_, _) => match adt_row(m, t) {
                        Some(row) => if row.kind is Union { lle(l, k) } else {
                            &&& tag_pub(m, t, l)
                            &&& forall|v: nat| v < row.variants@.len() ==> match (#[trigger] fld_tys(m, t, v), var_offs(layout(m, t)->Some_0, v)) {
                                (Some(ts), Some(os)) => ts.len() == os.len() ==> nl_flds(m, ts, os, l, k, f, ts.len()),
                                _ => true,
                            }
                        },
                        None => true,
                    },
                    _ => true,
                }
            }
        },
        _ => true,
    })
}

/// The bytes of the tag of a `t`, if it has one, are not secret.
pub open spec fn tag_pub(m: MirCrate, t: Ty, l: Seq<Cb>) -> bool {
    layout(m, t) matches Some(y) ==> (tag_at(y) matches Some((off, n, _)) ==> (off + n <= l.len() ==> pb(cpart(l, off, n))))
}

pub open spec fn nl_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, l: Seq<Cb>, k: Seq<Cb>, fuel: nat, n: nat) -> bool
    decreases fuel, 1nat, n,
{
    n == 0 || n > ts.len() || nl_flds(m, ts, os, l, k, fuel, (n - 1) as nat) && match (off_at(os, (n - 1) as nat), szal(m, ts[n - 1])) {
        (Some(o), Some((z, _))) => o + z <= l.len() ==> nl(m, ts[n - 1], cpart(l, o, z), cpart(k, o, z), fuel),
        _ => true,
    }
}

pub open spec fn nl_elems(m: MirCrate, e: Ty, z: nat, l: Seq<Cb>, k: Seq<Cb>, fuel: nat, n: nat) -> bool
    decreases fuel, 1nat, n,
{
    n == 0 || nl_elems(m, e, z, l, k, fuel, (n - 1) as nat) && (n * z <= l.len() ==> nl(m, e, cpart(l, ((n - 1) * z) as nat, z), cpart(k, ((n - 1) * z) as nat, z), fuel))
}

/// The variant is the same in both runs.
pub proof fn lemma_active(m: MirCrate, t: Ty, l: Seq<Cb>, x: Seq<AB>, y: Seq<AB>)
    requires
        lo(l, x, y),
        tag_pub(m, t, l),
    ensures
        active(m, t, x) == active(m, t, y),
{
    if layout(m, t) is Some && tag_at(layout(m, t)->Some_0) is Some {
        let (off, n, _) = tag_at(layout(m, t)->Some_0)->Some_0;
        if off + n <= l.len() {
            lemma_lo_part(l, x, y, off, n);
            lemma_lo_pub(cpart(l, off, n), part(x, off, n), part(y, off, n));
        }
    }
}

/// A tag written: the same one in both runs. If the bytes then hold another variant in one run, that run is undefined.
pub proof fn lemma_set_tag(m: MirCrate, t: Ty, k: Seq<Cb>, v: nat, x: Seq<AB>, y: Seq<AB>)
    requires
        lo(k, x, y),
        layout(m, t) matches Some(l) && (tag_at(l) matches Some((off, n, _)) ==> off + n <= k.len()),
    ensures
        rb(k, set_tag(m, t, v, x), set_tag(m, t, v, y)),
{
    match tag_of(m, t, v) {
        Ok(Some((off, n, w))) => {
            assert(cpart(k, off, n).len() == n);
            lemma_lo_enc(cpart(k, off, n), w, w, n);
            lemma_lo_over(k, x, y, off, n, enc(w, n, None), enc(w, n, None));
        },
        _ => {},
    }
}

/// A word decoded and encoded again. If the two runs' words differ, no byte of either has provenance where they do, so none has one.
proof fn lemma_word(l: Seq<Cb>, k: Seq<Cb>, x: Seq<AB>, y: Seq<AB>)
    requires
        lo(l, x, y),
        l.len() == 8,
        k.len() == 8,
        word_le(l, k),
        dec_pv(x) is Some,
        dec_pv(y) is Some,
    ensures
        lo(k, enc_pv(dec_pv(x)->Some_0), enc_pv(dec_pv(y)->Some_0)),
{
    let (p, q) = (dec_pv(x)->Some_0, dec_pv(y)->Some_0);
    lemma_enc(p.addr, 8, p.prov);
    lemma_enc(q.addr, 8, q.prov);
    if x =~= y {
        if alln(l) { assert(bg(l[0], x[0], x[0])); assert(p.prov is None); }
    } else {
        if pb(l) { lemma_lo_pub(l, x, y); }
        let i = choose|i: int| 0 <= i < 8 && x[i] != y[i];
        assert(bg(l[i], x[i], y[i]));
        assert(p.prov is None && q.prov is None);
    }
}

/// A pointer's bytes, in each word a pointer's or a number's.
proof fn lemma_norm_ptr(m: MirCrate, t: Ty, l: Seq<Cb>, k: Seq<Cb>, x: Seq<AB>, y: Seq<AB>)
    requires
        lo(l, x, y),
        l.len() == k.len(),
        word_to(l, k, 0),
        l.len() == 16 ==> word_to(l, k, 8),
    ensures
        rb(k, norm_ptr(m, t, x), norm_ptr(m, t, y)),
{
    if l.len() == 8 || l.len() == 16 {
        lemma_lo_part(l, x, y, 0, 8);
        lemma_lo_dec(cpart(l, 0, 8), part(x, 0, 8), part(y, 0, 8));
        if l.len() == 16 {
            lemma_lo_part(l, x, y, 8, 8);
            lemma_lo_dec(cpart(l, 8, 8), part(x, 8, 8), part(y, 8, 8));
        }
    }
    if norm_ptr(m, t, x) is Ok && norm_ptr(m, t, y) is Ok {
        lemma_word(cpart(l, 0, 8), cpart(k, 0, 8), part(x, 0, 8), part(y, 0, 8));
        let (a, c) = (enc_pv(dec_pv(part(x, 0, 8))->Some_0), enc_pv(dec_pv(part(y, 0, 8))->Some_0));
        if x.len() == 16 {
            lemma_word(cpart(l, 8, 8), cpart(k, 8, 8), part(x, 8, 8), part(y, 8, 8));
            let (b, d) = (enc_pv(dec_pv(part(x, 8, 8))->Some_0), enc_pv(dec_pv(part(y, 8, 8))->Some_0));
            lemma_lo_cat(cpart(k, 0, 8), cpart(k, 8, 8), a, c, b, d);
            assert(cpart(k, 0, 8) + cpart(k, 8, 8) =~= k);
        } else { assert(cpart(k, 0, 8) =~= k); }
    }
}

pub proof fn lemma_lo_cat(l: Seq<Cb>, k: Seq<Cb>, x: Seq<AB>, y: Seq<AB>, a: Seq<AB>, b: Seq<AB>)
    requires
        lo(l, x, y),
        lo(k, a, b),
    ensures
        lo(l + k, x + a, y + b),
{
    assert forall|i: int| 0 <= i < l.len() + k.len() implies bg(#[trigger] (l + k)[i], (x + a)[i], (y + b)[i]) by {
        if i < l.len() { assert(bg(l[i], x[i], y[i])); } else { assert(bg(k[i - l.len()], a[i - l.len()], b[i - l.len()])); }
    }
}

/// **A typed copy keeps two strings alike**, up to an undefined one.
pub proof fn lemma_norm(m: MirCrate, t: Ty, l: Seq<Cb>, k: Seq<Cb>, x: Seq<AB>, y: Seq<AB>, fuel: nat)
    requires
        lo(l, x, y),
        nl(m, t, l, k, fuel),
    ensures
        rb(k, norm(m, t, x, fuel), norm(m, t, y, fuel)),
    decreases fuel, 0nat, 0nat,
{
    if fuel > 0 && szal(m, t) is Some && szal(m, t)->Some_0.0 == l.len() && rigid(m, t) is Some {
        let (n, r) = (szal(m, t)->Some_0.0, rigid(m, t)->Some_0);
        let f = (fuel - 1) as nat;
        lemma_lo_dec(l, x, y);
        if let Some(it) = prim(m, t) {
            if let (Some(u), Some(v)) = (dec(x), dec(y)) { lemma_lo_enc(k, u, v, n); }
        } else {
            match r {
                RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) | RigidTy::FnPtr(_) => {
                    if r is FnPtr {
                        if dec_pv(x) is Some && dec_pv(y) is Some {
                            assert(cpart(l, 0, 8) =~= l);
                            lemma_word(cpart(l, 0, 8), cpart(k, 0, 8), x, y);
                            assert(cpart(k, 0, 8) =~= k);
                        }
                    } else { lemma_norm_ptr(m, t, l, k, x, y); }
                },
                RigidTy::FnDef(_, _) => if n == 0 { lemma_lo_le(l, k, x, y); },
                RigidTy::Pat(base, _) => lemma_norm(m, base, l, k, x, y, f),
                RigidTy::Array(_, _) => if let (Some((e, z)), Some(c)) = (elem(m, t), arr_len(m, t)) { lemma_norm_elems(m, e, z, l, k, x, y, f, c) },
                RigidTy::Tuple(_) | RigidTy::Closure(_, _) => if let (Some(ts), Some(os)) = (fld_tys(m, t, 0), offs_of(layout(m, t)->Some_0.fields)) {
                    if ts.len() == os.len() { lemma_norm_flds(m, ts, os, l, k, x, y, f, ts.len()); }
                },
                RigidTy::Adt(_, _) => if let Some(row) = adt_row(m, t) {
                    if row.kind is Union { lemma_lo_le(l, k, x, y); } else {
                        lemma_nl_adt(m, t, l, k, fuel);
                        lemma_norm_adt(m, t, l, k, x, y, f);
                    }
                },
                _ => {},
            }
        }
    }
}

/// The payload of each variant.
spec fn nl_all(m: MirCrate, t: Ty, l: Seq<Cb>, k: Seq<Cb>, f: nat, n: nat) -> bool {
    forall|v: nat| v < n ==> match (#[trigger] fld_tys(m, t, v), var_offs(layout(m, t)->Some_0, v)) {
        (Some(ts), Some(os)) => ts.len() == os.len() ==> nl_flds(m, ts, os, l, k, f, ts.len()),
        _ => true,
    }
}

/// `nl` of a struct or enum, opened.
proof fn lemma_nl_adt(m: MirCrate, t: Ty, l: Seq<Cb>, k: Seq<Cb>, fuel: nat)
    requires
        nl(m, t, l, k, fuel),
        fuel > 0,
        szal(m, t) is Some && szal(m, t)->Some_0.0 == l.len(),
        rigid(m, t) is Some && rigid(m, t)->Some_0 is Adt,
        adt_row(m, t) is Some && !(adt_row(m, t)->Some_0.kind is Union),
        prim(m, t) is None,
    ensures
        tag_pub(m, t, l),
        nl_all(m, t, l, k, (fuel - 1) as nat, adt_row(m, t)->Some_0.variants@.len()),
{
}

proof fn lemma_norm_adt(m: MirCrate, t: Ty, l: Seq<Cb>, k: Seq<Cb>, x: Seq<AB>, y: Seq<AB>, f: nat)
    requires
        lo(l, x, y),
        l.len() == k.len(),
        tag_pub(m, t, l),
        adt_row(m, t) matches Some(row) && nl_all(m, t, l, k, f, row.variants@.len()),
    ensures
        active(m, t, x) == active(m, t, y),
        active(m, t, x) matches Ok(v) ==> (fld_tys(m, t, v) matches Some(ts) ==> (var_offs(layout(m, t)->Some_0, v) matches Some(os) ==> (ts.len() == os.len() ==> {
            let (a, b) = (norm_flds(m, ts, os, x, f, ts.len()), norm_flds(m, ts, os, y, f, ts.len()));
            &&& rb(k, a, b)
            &&& a matches Ok(a) ==> (b matches Ok(b) ==> rb(k, set_tag(m, t, v, a), set_tag(m, t, v, b)))
        }))),
    decreases f, 2nat, 0nat,
{
    lemma_active(m, t, l, x, y);
    if let Ok(v) = active(m, t, x) {
        if let (Some(ts), Some(os)) = (fld_tys(m, t, v), var_offs(layout(m, t)->Some_0, v)) {
            if ts.len() == os.len() {
                lemma_norm_flds(m, ts, os, l, k, x, y, f, ts.len());
                if let (Ok(a), Ok(b)) = (norm_flds(m, ts, os, x, f, ts.len()), norm_flds(m, ts, os, y, f, ts.len())) { lemma_set_tag(m, t, k, v, a, b); }
            }
        }
    }
}

proof fn lemma_norm_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, l: Seq<Cb>, k: Seq<Cb>, x: Seq<AB>, y: Seq<AB>, fuel: nat, n: nat)
    requires
        lo(l, x, y),
        l.len() == k.len(),
        nl_flds(m, ts, os, l, k, fuel, n),
    ensures
        rb(k, norm_flds(m, ts, os, x, fuel, n), norm_flds(m, ts, os, y, fuel, n)),
    decreases fuel, 1nat, n,
{
    if n == 0 { lemma_lo_blank(k, k.len()); } else if n <= ts.len() {
        lemma_norm_flds(m, ts, os, l, k, x, y, fuel, (n - 1) as nat);
        if let (Some(o), Some((z, _))) = (off_at(os, (n - 1) as nat), szal(m, ts[n - 1])) {
            if o + z <= l.len() {
                lemma_lo_part(l, x, y, o, z);
                lemma_norm(m, ts[n - 1], cpart(l, o, z), cpart(k, o, z), part(x, o, z), part(y, o, z), fuel);
                if let (Ok(a), Ok(b), Ok(u), Ok(v)) = (norm_flds(m, ts, os, x, fuel, (n - 1) as nat), norm_flds(m, ts, os, y, fuel, (n - 1) as nat),
                    norm(m, ts[n - 1], part(x, o, z), fuel), norm(m, ts[n - 1], part(y, o, z), fuel)) { lemma_lo_over(k, a, b, o, z, u, v); }
            }
        }
    }
}

proof fn lemma_norm_elems(m: MirCrate, e: Ty, z: nat, l: Seq<Cb>, k: Seq<Cb>, x: Seq<AB>, y: Seq<AB>, fuel: nat, n: nat)
    requires
        lo(l, x, y),
        l.len() == k.len(),
        nl_elems(m, e, z, l, k, fuel, n),
    ensures
        rb(k, norm_elems(m, e, z, x, fuel, n), norm_elems(m, e, z, y, fuel, n)),
    decreases fuel, 1nat, n,
{
    if n == 0 { lemma_lo_blank(k, k.len()); } else {
        lemma_norm_elems(m, e, z, l, k, x, y, fuel, (n - 1) as nat);
        if n * z <= l.len() {
            let o = ((n - 1) * z) as nat;
            assert(o + z == n * z) by (nonlinear_arith) requires n > 0, o == ((n - 1) * z) as nat;
            lemma_lo_part(l, x, y, o, z);
            lemma_norm(m, e, cpart(l, o, z), cpart(k, o, z), part(x, o, z), part(y, o, z), fuel);
            if let (Ok(a), Ok(b), Ok(u), Ok(v)) = (norm_elems(m, e, z, x, fuel, (n - 1) as nat), norm_elems(m, e, z, y, fuel, (n - 1) as nat),
                norm(m, e, part(x, o, z), fuel), norm(m, e, part(y, o, z), fuel)) { lemma_lo_over(k, a, b, o, z, u, v); }
        }
    }
}

} // verus!
