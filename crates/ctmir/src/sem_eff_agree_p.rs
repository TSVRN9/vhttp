//! Paths, for the proof of `sem_eff_agree`: the value at the end of one, and a value whose part at the end of one is replaced.
//! The bytes are an object's, all of them, and never change here: a mask says which are claimed, so a write is a change of
//! bytes under a mask that is false there, and then `lemma_fill`.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, rigid, strip_pat, vec_elem};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_n::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_r::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{get, nth, pad, put, read_at, write_at};
#[allow(unused_imports)]
use ctcore::sem::{Root, Val, PE};
use vstd::prelude::*;

verus! {

/// The region `r` of an object with bytes `bs` holds `v`, as far as `w` claims.
pub open spec fn regrep(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg, bs: Seq<AB>, w: Seq<bool>) -> bool {
    &&& r.var matches Some(k) ==> (v matches Val::Adt(j, _) ==> j == k) && is_enum(m, r.ty)
    &&& r.len matches Some(c) ==> meta_ok(m, r.ty, v, Some(word(c)))
    &&& rg_size(m, r.ty, r.len) matches Some(n) ==> r.off + n <= bs.len() && rep(m, mem, am, v, r.ty, part(bs, r.off, n), wpart(w, r.off, n))
}

/// Every root's object exists.
pub open spec fn am_ok(mem: Mem, am: AMap) -> bool { forall|r: Root| (#[trigger] root_at(am, r)) matches Some(q) ==> q.id < mem.objs.len() }

/// The guards of `r` from the `n`-th hold in the bytes of the object.
pub open spec fn gds(m: MirCrate, r: Rg, n: nat, bs: Seq<AB>) -> bool {
    forall|i: int| n <= i < r.gd.len() ==> gd_in(m, #[trigger] r.gd[i], bs)
}

pub open spec fn gd_in(m: MirCrate, g: Gd, bs: Seq<AB>) -> bool { szal(m, g.ty) matches Some((n, _)) && active(m, g.ty, part(bs, g.off, n)) == Ok::<nat, Er>(g.k) }

/// `v` has the variants `path` goes through.
pub open spec fn vpath(v: Val, path: Seq<PE>) -> bool
    decreases path.len(),
{
    path.len() == 0 || ((path[0] matches PE::Variant(k) ==> (v matches Val::Adt(j, _) ==> j == k)) && vpath(get(v, path[0]), path.drop_first()))
}

/// `rg_path` from the front.
pub proof fn lemma_path_front(m: MirCrate, r: Rg, path: Seq<PE>, n: nat)
    requires 0 < n <= path.len(),
    ensures rg_path(m, r, path, n) == match rg_step(m, r, path[0]) { Some(q) => rg_path(m, q, path.drop_first(), (n - 1) as nat), None => None },
    decreases n,
{
    reveal_with_fuel(rg_path, 2);
    if n > 1 { lemma_path_front(m, r, path, (n - 1) as nat); assert(path.drop_first()[n - 2] == path[n - 1]); }
}

/// `rg_path` through one more step.
pub proof fn lemma_path_push(m: MirCrate, r: Rg, path: Seq<PE>, p: PE)
    ensures rg_path(m, r, path.push(p), path.len() + 1) == match rg_path(m, r, path, path.len()) { Some(q) => rg_step(m, q, p), None => None },
{
    lemma_path_same(m, r, path, path.push(p), path.len());
}

pub proof fn lemma_path_same(m: MirCrate, r: Rg, a: Seq<PE>, c: Seq<PE>, n: nat)
    requires n <= a.len(), n <= c.len(), forall|i: int| 0 <= i < n ==> a[i] == c[i],
    ensures rg_path(m, r, a, n) == rg_path(m, r, c, n),
    decreases n,
{
    if n > 0 { lemma_path_same(m, r, a, c, (n - 1) as nat); }
}

/// Guards only grow along a path, and the region stays inside.
pub proof fn lemma_path_gd(m: MirCrate, r: Rg, path: Seq<PE>, n: nat)
    ensures rg_path(m, r, path, n) matches Some(q) ==> r.gd.len() <= q.gd.len() && q.gd.take(r.gd.len() as int) == r.gd && q.id == r.id && r.off <= q.off,
    decreases n,
{
    if n > 0 && n <= path.len() {
        lemma_path_gd(m, r, path, (n - 1) as nat);
        if let Some(q) = rg_path(m, r, path, (n - 1) as nat) {
            if let Some(q2) = rg_step(m, q, path[n - 1]) {
                if let PE::Index(i) = path[n - 1] { let z = elem(m, q.ty)->Some_0.1; assert(i * z >= 0) by (nonlinear_arith); }
                assert(q2.gd.take(r.gd.len() as int) =~= r.gd);
            }
        }
    } else { assert(r.gd.take(r.gd.len() as int) =~= r.gd); }
}

/// Where a step leads lies inside where it starts.
pub proof fn lemma_step_in(m: MirCrate, r: Rg, p: PE)
    requires lay_ok(m), rg_step(m, r, p) is Some, !(p is Variant), r.var is Some ==> is_enum(m, r.ty),
    ensures
        ({
            let c = rg_step(m, r, p)->Some_0;
            c.var is None && c.len is None && (szal(m, c.ty) matches Some((z, _)) ==> (rg_size(m, r.ty, r.len) matches Some(n) ==> r.off <= c.off && c.off + z <= r.off + n))
        }),
{
    let c = rg_step(m, r, p)->Some_0;
    if szal(m, c.ty) is Some && rg_size(m, r.ty, r.len) is Some {
        match p {
            PE::Field(i) => {
                if r.len is Some { assert(elem(m, r.ty) is Some); }
                let k = match r.var { Some(k) => k, None => 0 };
                let ts = fld_tys(m, r.ty, k)->Some_0;
                assert(ts[i as int] == c.ty);
                if r.len is Some { assert(false); }
                assert(szal(m, r.ty) is Some);
                if r.var is None && is_union(m, r.ty) {
                    assert(szal(m, fld_tys(m, r.ty, 0)->Some_0[i as int]) is Some);
                } else { assert(rg_offs(m, r.ty, r.var)->Some_0 == var_offs(layout(m, r.ty)->Some_0, k)->Some_0); }
            },
            PE::Index(i) => {
                let z = elem(m, r.ty)->Some_0.1;
                let c = rg_len(m, r)->Some_0;
                assert(i * z + z <= c * z && i * z >= 0) by (nonlinear_arith) requires i < c;
                assert(rigid(m, r.ty) is Some);
                if rigid(m, r.ty)->Some_0 is Array { assert(arr_ok(m, r.ty)); }
            },
            _ => {},
        }
    }
}

/// The bytes and the mask of the region one step in.
pub proof fn lemma_step_part(m: MirCrate, r: Rg, bs: Seq<AB>, w: Seq<bool>, p: PE)
    requires lay_ok(m), rg_step(m, r, p) is Some, !(p is Variant), r.var is Some ==> is_enum(m, r.ty), rg_size(m, r.ty, r.len) matches Some(n) && r.off + n <= bs.len(), w.len() == bs.len(),
    ensures
        ({
            let c = rg_step(m, r, p)->Some_0;
            let n = rg_size(m, r.ty, r.len)->Some_0;
            szal(m, c.ty) matches Some((z, _)) ==> r.off <= c.off && c.off + z <= r.off + n
                && part(part(bs, r.off, n), (c.off - r.off) as nat, z) == part(bs, c.off, z) && wpart(wpart(w, r.off, n), (c.off - r.off) as nat, z) == wpart(w, c.off, z)
        }),
{
    let c = rg_step(m, r, p)->Some_0;
    let n = rg_size(m, r.ty, r.len)->Some_0;
    lemma_step_in(m, r, p);
    if let Some((z, _)) = szal(m, c.ty) {
        let o = (c.off - r.off) as nat;
        lemma_part(bs, r.off, n, o, z);
        assert(wpart(wpart(w, r.off, n), o, z) =~= wpart(w, c.off, z));
    }
}

/// **One step into a value.**
pub proof fn lemma_down(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg, bs: Seq<AB>, w: Seq<bool>, p: PE)
    requires regrep(m, mem, am, v, r, bs, w), lay_ok(m), rg_step(m, r, p) is Some, w.len() == bs.len(),
        p matches PE::Variant(k) ==> (v matches Val::Adt(j, _) ==> j == k),
    ensures regrep(m, mem, am, get(v, p), rg_step(m, r, p)->Some_0, bs, w),
{
    let c = rg_step(m, r, p)->Some_0;
    let n = rg_size(m, r.ty, r.len)->Some_0;
    let (b2, w2) = (part(bs, r.off, n), wpart(w, r.off, n));
    match p {
        PE::Variant(_) => {},
        PE::Field(i) => {
            lemma_step_in(m, r, p);
            lemma_step_part(m, r, bs, w, p);
            lemma_down_fld(m, mem, am, v, r, b2, w2, i);
        },
        PE::Index(i) => {
            lemma_step_in(m, r, p);
            lemma_step_part(m, r, bs, w, p);
            if let Val::Arr(vs) = v {
                if i < vs.len() {
                    assert(vec_elem(m, r.ty) is None);
                    assert(rep_at(m, mem, am, vs[i as int], c.ty, Some((i * elem(m, r.ty)->Some_0.1) as nat), b2, w2));
                }
            }
        },
    }
}

/// Field `i` of a value.
pub proof fn lemma_down_fld(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg, b2: Seq<AB>, w2: Seq<bool>, i: nat)
    requires rep(m, mem, am, v, r.ty, b2, w2), rg_step(m, r, PE::Field(i)) is Some, r.var matches Some(k) ==> is_enum(m, r.ty) && (v matches Val::Adt(j, _) ==> j == k),
    ensures
        ({
            let c = rg_step(m, r, PE::Field(i))->Some_0;
            r.off <= c.off && rep_at(m, mem, am, get(v, PE::Field(i)), c.ty, Some((c.off - r.off) as nat), b2, w2)
        }),
{
    match v {
        Val::Tup(vs) => {
            if r.var is Some { assert(false); }
            if i < vs.len() { assert(rep_at(m, mem, am, vs[i as int], fld_tys(m, r.ty, 0)->Some_0[i as int], off_at(rg_offs(m, r.ty, None)->Some_0, i), b2, w2)); }
        },
        Val::Adt(k, vs) => {
            if i < vs.len() {
                if r.var is None { lemma_struct_k(m, r.ty, k, b2, w2); }
                assert(rep_at(m, mem, am, vs[i as int], fld_tys(m, r.ty, k)->Some_0[i as int], off_at(var_offs(layout(m, r.ty)->Some_0, k)->Some_0, i), b2, w2));
            }
        },
        _ => {},
    }
}

/// A struct's value is of variant 0.
pub proof fn lemma_struct_k(m: MirCrate, t: Ty, k: nat, bs: Seq<AB>, w: Seq<bool>)
    requires layout(m, t) matches Some(l) && tag_rep(m, t, l, k, bs, w), rg_offs(m, t, None) is Some, fld_tys(m, t, 0) is Some, rigid(m, t)->Some_0 is Adt, !is_union(m, t),
    ensures k == 0,
{
}

/// **The value at the end of a path.**
pub proof fn lemma_read(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg, bs: Seq<AB>, w: Seq<bool>, path: Seq<PE>)
    requires regrep(m, mem, am, v, r, bs, w), lay_ok(m), w.len() == bs.len(), vpath(v, path), rg_path(m, r, path, path.len()) is Some,
    ensures regrep(m, mem, am, read_at(v, path), rg_path(m, r, path, path.len())->Some_0, bs, w),
    decreases path.len(),
{
    if path.len() > 0 {
        lemma_path_front(m, r, path, path.len());
        let c = rg_step(m, r, path[0])->Some_0;
        lemma_down(m, mem, am, v, r, bs, w, path[0]);
        lemma_read(m, mem, am, get(v, path[0]), c, bs, w, path.drop_first());
    }
}

// ------------------------------------------------------------------ filling in a part

/// `w2` claims what `w1` does, and maybe the `n` bytes at `off`.
pub open spec fn more(w1: Seq<bool>, w2: Seq<bool>, off: nat, n: nat) -> bool {
    w1.len() == w2.len() && forall|i: int| 0 <= i < w1.len() ==> (#[trigger] w2[i] ==> w1[i] || off <= i < off + n)
}

/// The size of a region, 0 if it has none.
pub open spec fn size0(m: MirCrate, r: Rg) -> nat { match rg_size(m, r.ty, r.len) { Some(n) => n, None => 0 } }

/// A value beside the part that changes.
pub proof fn lemma_sib(m: MirCrate, mem: Mem, am: AMap, v: Val, t: Ty, o: Option<nat>, bs: Seq<AB>, w1: Seq<bool>, w2: Seq<bool>, co: nat, cz: nat)
    requires rep_at(m, mem, am, v, t, o, bs, w1), more(w1, w2, co, cz), sized_mem(mem), am_ok(mem, am), w1.len() == bs.len(),
        o is Some && szal(m, t) is Some ==> off_range(o->Some_0, szal(m, t)->Some_0.0, co, cz),
    ensures rep_at(m, mem, am, v, t, o, bs, w2),
{
    if let (Some(o), Some((z, _))) = (o, szal(m, t)) {
        if o + z <= bs.len() {
            let (p, a, c) = (part(bs, o, z), wpart(w1, o, z), wpart(w2, o, z));
            assert(cov(p, a, p, c)) by { assert forall|i: int| 0 <= i < z implies (#[trigger] c[i] ==> a[i]) by { assert(w2[o + i] ==> w1[o + i] || co <= o + i < co + cz); } }
            lemma_grows_refl(mem);
            lemma_rep_mono(m, mem, am, mem, am, v, t, p, a, p, c);
        }
    }
}

/// `w1` and `w2` seen from the region at `off`.
pub proof fn lemma_more_part(w1: Seq<bool>, w2: Seq<bool>, off: nat, n: nat, co: nat, cz: nat)
    requires more(w1, w2, co, cz), off <= co, off + n <= w1.len(),
    ensures more(wpart(w1, off, n), wpart(w2, off, n), (co - off) as nat, cz),
{
    assert forall|i: int| 0 <= i < n implies (#[trigger] wpart(w2, off, n)[i] ==> wpart(w1, off, n)[i] || co - off <= i < co - off + cz) by { assert(w2[off + i] ==> w1[off + i] || co <= off + i < co + cz); }
}

/// **One step out**: `v` with `y` put at `p`, once the bytes there hold `y`.
pub proof fn lemma_up(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg, bs: Seq<AB>, w1: Seq<bool>, w2: Seq<bool>, p: PE, y: Val)
    requires
        regrep(m, mem, am, v, r, bs, w1), rg_step(m, r, p) is Some, regrep(m, mem, am, y, rg_step(m, r, p)->Some_0, bs, w2), lay_ok(m),
        sized_mem(mem), am_ok(mem, am), w1.len() == bs.len(),
        more(w1, w2, rg_step(m, r, p)->Some_0.off, size0(m, rg_step(m, r, p)->Some_0)),
        p matches PE::Variant(k) ==> (v matches Val::Adt(j, _) ==> j == k && y is Adt),
        p is Field && r.var is Some ==> gd_in(m, Gd { off: r.off, ty: r.ty, k: r.var->Some_0 }, bs),
    ensures regrep(m, mem, am, put(v, p, y), r, bs, w2),
{
    let c = rg_step(m, r, p)->Some_0;
    let n = rg_size(m, r.ty, r.len)->Some_0;
    let (b2, v1, v2) = (part(bs, r.off, n), wpart(w1, r.off, n), wpart(w2, r.off, n));
    match p {
        PE::Variant(k) => {
            match v { Val::Adt(_, _) => {}, Val::Arr(_) => { assert(vec_elem(m, r.ty) is Some); }, _ => {} }
        },
        _ => {
            lemma_step_in(m, r, p);
            lemma_step_part(m, r, bs, w2, p);
            assert(r.off <= c.off) by {
                if let PE::Index(i) = p { let z = elem(m, r.ty)->Some_0.1; assert(i * z >= 0) by (nonlinear_arith); }
            }
            lemma_more_part(w1, w2, r.off, n, c.off, size0(m, c));
            if let PE::Field(i) = p { lemma_up_fld(m, mem, am, v, r, b2, v1, v2, i, y); } else { lemma_up_idx(m, mem, am, v, r, b2, v1, v2, p->Index_0, y); }
        },
    }
}

pub proof fn lemma_up_fld(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg, b2: Seq<AB>, v1: Seq<bool>, v2: Seq<bool>, i: nat, y: Val)
    requires
        rep(m, mem, am, v, r.ty, b2, v1), rg_step(m, r, PE::Field(i)) is Some, lay_ok(m), sized_mem(mem), am_ok(mem, am), v1.len() == b2.len(),
        r.var matches Some(k) ==> is_enum(m, r.ty) && (v matches Val::Adt(j, _) ==> j == k) && active(m, r.ty, b2) == Ok::<nat, Er>(k),
        rg_step(m, r, PE::Field(i))->Some_0.off >= r.off,
        more(v1, v2, (rg_step(m, r, PE::Field(i))->Some_0.off - r.off) as nat, size0(m, rg_step(m, r, PE::Field(i))->Some_0)),
        rep_at(m, mem, am, y, rg_step(m, r, PE::Field(i))->Some_0.ty, Some((rg_step(m, r, PE::Field(i))->Some_0.off - r.off) as nat), b2, v2),
    ensures rep(m, mem, am, put(v, PE::Field(i), y), r.ty, b2, v2), r.var is Some ==> (put(v, PE::Field(i), y) matches Val::Adt(j, _) ==> j == r.var->Some_0),
{
    let c = rg_step(m, r, PE::Field(i))->Some_0;
    let co = (c.off - r.off) as nat;
    if r.len is Some { assert(elem(m, r.ty) is Some); assert(false); }
    assert(szal(m, r.ty) is Some);
    match v {
        Val::Tup(vs) => {
            let ts = fld_tys(m, r.ty, 0)->Some_0;
            let os = rg_offs(m, r.ty, None)->Some_0;
            assert(var_offs(layout(m, r.ty)->Some_0, 0) == Some(os));
            let us = pad(vs, i + 1).update(i as int, y);
            assert forall|j: int| 0 <= j < us.len() && j < ts.len() implies rep_at(m, mem, am, #[trigger] us[j], ts[j], off_at(os, j as nat), b2, v2) by {
                lemma_up_sib(m, mem, am, vs, y, ts, os, b2, v1, v2, i, j, szal(m, r.ty)->Some_0.0);
            }
        },
        Val::Adt(k, vs) => {
            if r.var is None { lemma_struct_k(m, r.ty, k, b2, v1); }
            let l = layout(m, r.ty)->Some_0;
            let ts = fld_tys(m, r.ty, k)->Some_0;
            let os = var_offs(l, k)->Some_0;
            let us = pad(vs, i + 1).update(i as int, y);
            assert forall|j: int| 0 <= j < us.len() && j < ts.len() implies rep_at(m, mem, am, #[trigger] us[j], ts[j], off_at(os, j as nat), b2, v2) by {
                lemma_up_sib(m, mem, am, vs, y, ts, os, b2, v1, v2, i, j, szal(m, r.ty)->Some_0.0);
            }
            assert(tag_rep(m, r.ty, l, k, b2, v2));
        },
        Val::Arr(_) => { assert(vec_elem(m, r.ty) is Some); },
        _ => {},
    }
}

/// The fields after one of them changed.
pub proof fn lemma_up_sib(m: MirCrate, mem: Mem, am: AMap, vs: Seq<Val>, y: Val, ts: Seq<Ty>, os: Seq<MachineSize>, b2: Seq<AB>, v1: Seq<bool>, v2: Seq<bool>, i: nat, j: int, n: nat)
    requires
        i < ts.len(), off_at(os, i) is Some, flds_ok(m, ts, os, n), sized_mem(mem), am_ok(mem, am), v1.len() == b2.len(),
        0 <= j < pad(vs, i + 1).len(), j < ts.len(),
        forall|q: int| 0 <= q < vs.len() && q < ts.len() ==> rep_at(m, mem, am, #[trigger] vs[q], ts[q], off_at(os, q as nat), b2, v1),
        more(v1, v2, off_at(os, i)->Some_0, match szal(m, ts[i as int]) { Some((z, _)) => z, None => 0 }),
        rep_at(m, mem, am, y, ts[i as int], off_at(os, i), b2, v2),
    ensures rep_at(m, mem, am, pad(vs, i + 1).update(i as int, y)[j], ts[j], off_at(os, j as nat), b2, v2),
{
    if j != i && j < vs.len() {
        assert(rep_at(m, mem, am, vs[j], ts[j], off_at(os, j as nat), b2, v1));
        lemma_sib(m, mem, am, vs[j], ts[j], off_at(os, j as nat), b2, v1, v2, off_at(os, i)->Some_0, match szal(m, ts[i as int]) { Some((z, _)) => z, None => 0 });
    }
}

pub proof fn lemma_up_idx(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg, b2: Seq<AB>, v1: Seq<bool>, v2: Seq<bool>, i: nat, y: Val)
    requires
        rep(m, mem, am, v, r.ty, b2, v1), rg_step(m, r, PE::Index(i)) is Some, lay_ok(m), sized_mem(mem), am_ok(mem, am), v1.len() == b2.len(),
        rg_step(m, r, PE::Index(i))->Some_0.off >= r.off,
        more(v1, v2, (rg_step(m, r, PE::Index(i))->Some_0.off - r.off) as nat, size0(m, rg_step(m, r, PE::Index(i))->Some_0)),
        rep_at(m, mem, am, y, rg_step(m, r, PE::Index(i))->Some_0.ty, Some((rg_step(m, r, PE::Index(i))->Some_0.off - r.off) as nat), b2, v2),
    ensures rep(m, mem, am, put(v, PE::Index(i), y), r.ty, b2, v2),
        v matches Val::Arr(vs) ==> (put(v, PE::Index(i), y) matches Val::Arr(us) && us.len() == vs.len()),
{
    let c = rg_step(m, r, PE::Index(i))->Some_0;
    let (x, z) = elem(m, r.ty)->Some_0;
    assert(rigid(m, r.ty) is Some);
    if rigid(m, r.ty)->Some_0 is Array { assert(arr_ok(m, r.ty)); }
    if let Val::Arr(vs) = v {
        assert(vec_elem(m, r.ty) is None);
        let us = if i < vs.len() { vs.update(i as int, y) } else { vs };
        assert forall|j: int| 0 <= j < us.len() implies rep_at(m, mem, am, #[trigger] us[j], x, Some((j * z) as nat), b2, v2) by {
            if j != i {
                assert(rep_at(m, mem, am, vs[j], x, Some((j * z) as nat), b2, v1));
                assert(off_range((j * z) as nat, z, (i * z) as nat, z)) by {
                    if j < i { assert(j * z + z <= i * z) by (nonlinear_arith) requires j < i; } else { assert(i * z + z <= j * z) by (nonlinear_arith) requires i < j; }
                }
                lemma_sib(m, mem, am, vs[j], x, Some((j * z) as nat), b2, v1, v2, (i * z) as nat, size0(m, c));
            }
        }
    }
}

/// A path without a variant at its end leads into the region it starts from.
pub proof fn lemma_path_in(m: MirCrate, r: Rg, path: Seq<PE>)
    requires lay_ok(m), rg_path(m, r, path, path.len()) is Some, r.var is Some ==> is_enum(m, r.ty), rg_size(m, r.ty, r.len) is Some,
    ensures
        ({
            let q = rg_path(m, r, path, path.len())->Some_0;
            q.off >= r.off && (size0(m, q) > 0 ==> q.off + size0(m, q) <= r.off + size0(m, r)) && q.id == r.id && r.gd.len() <= q.gd.len()
        }),
    decreases path.len(),
{
    if path.len() > 0 {
        lemma_path_front(m, r, path, path.len());
        lemma_path_gd(m, r, path, path.len());
        let c = rg_step(m, r, path[0])->Some_0;
        if !(path[0] is Variant) { lemma_step_in(m, r, path[0]); }
        if rg_size(m, c.ty, c.len) is Some { lemma_path_in(m, c, path.drop_first()); } else if path.len() > 1 {
            lemma_path_front(m, c, path.drop_first(), (path.len() - 1) as nat);
            assert(false);
        }
    }
}

/// **`v` with `x` written at the end of `path`**, once the bytes there hold `x` and the enums on the way their variants.
pub proof fn lemma_fill(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg, bs: Seq<AB>, w1: Seq<bool>, w2: Seq<bool>, path: Seq<PE>, x: Val)
    requires
        regrep(m, mem, am, v, r, bs, w1), lay_ok(m), sized_mem(mem), am_ok(mem, am), w1.len() == bs.len(), vpath(v, path),
        rg_path(m, r, path, path.len()) matches Some(q) && regrep(m, mem, am, x, q, bs, w2) && more(w1, w2, q.off, size0(m, q)) && gds(m, q, r.gd.len(), bs) && q.var is None,
        rg_size(m, r.ty, r.len) is Some,
    ensures regrep(m, mem, am, write_at(v, path, x), r, bs, w2), r.var is Some && v is Adt ==> write_at(v, path, x) is Adt,
    decreases path.len(),
{
    if path.len() > 0 {
        let q = rg_path(m, r, path, path.len())->Some_0;
        let p = path[0];
        let rest = path.drop_first();
        lemma_path_front(m, r, path, path.len());
        let c = rg_step(m, r, p)->Some_0;
        lemma_down(m, mem, am, v, r, bs, w1, p);
        lemma_path_gd(m, c, rest, rest.len());
        assert(gds(m, q, c.gd.len(), bs));
        if p is Field && r.var is Some {
            let g = Gd { off: r.off, ty: r.ty, k: r.var->Some_0 };
            assert(c.gd[r.gd.len() as int] == g);
            assert(q.gd.take(c.gd.len() as int)[r.gd.len() as int] == g);
            assert(gd_in(m, q.gd[r.gd.len() as int], bs));
        }
        if rg_size(m, c.ty, c.len) is Some {
            lemma_fill(m, mem, am, get(v, p), c, bs, w1, w2, rest, x);
            lemma_path_in(m, c, rest);
        } else if rest.len() > 0 {
            lemma_path_front(m, c, rest, rest.len());
            assert(false);
        }
        let y = write_at(get(v, p), rest, x);
        assert(more(w1, w2, c.off, size0(m, c)));
        lemma_up(m, mem, am, v, r, bs, w1, w2, p, y);
    }
}

} // verus!
