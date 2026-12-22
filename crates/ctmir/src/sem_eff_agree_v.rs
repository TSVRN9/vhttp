//! Variants along a path, for the proof of `sem_eff_agree`: the guards of a region say that a value has them, and a
//! write elsewhere keeps them.
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_p::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{get, nth, pad, put, write_at};
#[allow(unused_imports)]
use ctcore::sem::{Val, PE};
use vstd::prelude::*;

verus! {

/// `w` claims the `n` bytes at `off`.
pub open spec fn claims(w: Seq<bool>, off: nat, n: nat) -> bool { (n > 0 ==> off + n <= w.len()) && forall|i: int| off <= i < off + n ==> #[trigger] w[i] }

pub proof fn lemma_vpath_unit(path: Seq<PE>)
    ensures vpath(Val::Unit, path),
    decreases path.len(),
{
    if path.len() > 0 { lemma_vpath_unit(path.drop_first()); }
}

/// A path that goes into a variant goes on to one of its fields, and the guard of that is among the end's.
pub proof fn lemma_variant_guard(m: MirCrate, r: Rg, path: Seq<PE>, bs: Seq<AB>)
    requires path.len() > 0, path[0] is Variant, rg_path(m, r, path, path.len()) matches Some(q) && q.var is None && gds(m, q, r.gd.len(), bs),
    ensures
        path.len() > 1, path[1] is Field, is_enum(m, r.ty), r.var is None, rg_size(m, r.ty, r.len) is Some,
        gd_in(m, Gd { off: r.off, ty: r.ty, k: path[0]->Variant_0 }, bs),
{
    let q = rg_path(m, r, path, path.len())->Some_0;
    lemma_path_front(m, r, path, path.len());
    let c = rg_step(m, r, path[0])->Some_0;
    let rest = path.drop_first();
    if rest.len() == 0 { assert(q == c); assert(false); }
    lemma_path_front(m, c, rest, rest.len());
    assert(rest[0] == path[1]);
    let d = rg_step(m, c, rest[0])->Some_0;
    lemma_path_gd(m, d, rest.drop_first(), rest.drop_first().len());
    let g = Gd { off: r.off, ty: r.ty, k: path[0]->Variant_0 };
    assert(d.gd[r.gd.len() as int] == g);
    assert(q.gd.take(d.gd.len() as int)[r.gd.len() as int] == g);
    assert(gd_in(m, q.gd[r.gd.len() as int], bs));
}

/// **The value in claimed bytes has the variants of a path whose guards hold.**
pub proof fn lemma_vpath_rep(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg, bs: Seq<AB>, w: Seq<bool>, path: Seq<PE>)
    requires
        regrep(m, mem, am, v, r, bs, w), w.len() == bs.len(), claims(w, r.off, size0(m, r)), lay_ok(m),
        rg_path(m, r, path, path.len()) matches Some(q) && q.var is None && gds(m, q, r.gd.len(), bs),
    ensures vpath(v, path),
    decreases path.len(),
{
    if path.len() > 0 {
        let p = path[0];
        let rest = path.drop_first();
        lemma_path_front(m, r, path, path.len());
        let c = rg_step(m, r, p)->Some_0;
        let n = rg_size(m, r.ty, r.len)->Some_0;
        if let PE::Variant(k) = p {
            lemma_variant_guard(m, r, path, bs);
            if let Val::Adt(j, _) = v {
                assert(rg_size(m, r.ty, r.len) == Some(n));
                let pw = wpart(w, r.off, n);
                assert(all(pw)) by { assert forall|i: int| 0 <= i < pw.len() implies #[trigger] pw[i] by { assert(w[r.off + i]); } }
                if r.len is Some { assert(elem(m, r.ty) is Some); assert(false); }
                assert(pw =~= yes(part(bs, r.off, n).len()));
                crate::sem_eff_agree_n::lemma_tag_yes(m, r.ty, j, part(bs, r.off, n));
            }
        }
        lemma_down(m, mem, am, v, r, bs, w, p);
        lemma_path_gd(m, c, rest, rest.len());
        if !(p is Variant) { lemma_step_in(m, r, p); }
        assert(claims(w, c.off, size0(m, c)));
        lemma_vpath_rep(m, mem, am, get(v, p), c, bs, w, rest);
    }
}

/// `get` after `put`, at another step.
pub proof fn lemma_get_put_other(v: Val, p: PE, y: Val, q: PE)
    requires p != q, p is Field && q is Field || p is Index && q is Index,
    ensures get(put(v, p, y), q) == get(v, q),
{
}

/// **A write at `p` keeps the variants along `q`**, once the bytes hold what was written.
pub proof fn lemma_vpath_put(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg, bs: Seq<AB>, w: Seq<bool>, p: Seq<PE>, x: Val, q: Seq<PE>)
    requires
        lay_ok(m), w.len() == bs.len(), vpath(v, q), vpath(v, p),
        rg_path(m, r, p, p.len()) matches Some(e) && e.var is None && gds(m, e, r.gd.len(), bs) && regrep(m, mem, am, x, e, bs, w) && claims(w, e.off, size0(m, e)),
        rg_path(m, r, q, q.len()) matches Some(e) && e.var is None && gds(m, e, r.gd.len(), bs),
    ensures vpath(write_at(v, p, x), q),
    decreases p.len(),
{
    if p.len() == 0 { lemma_vpath_rep(m, mem, am, x, r, bs, w, q); } else if q.len() > 0 {
        let (p0, q0) = (p[0], q[0]);
        let (pr, qr) = (p.drop_first(), q.drop_first());
        lemma_path_front(m, r, p, p.len());
        lemma_path_front(m, r, q, q.len());
        let y = write_at(get(v, p0), pr, x);
        if p0 is Variant { lemma_variant_guard(m, r, p, bs); assert(pr[0] == p[1]); }
        if q0 is Variant { lemma_variant_guard(m, r, q, bs); }
        if p0 == q0 {
            let c = rg_step(m, r, p0)->Some_0;
            lemma_path_gd(m, c, pr, pr.len());
            lemma_path_gd(m, c, qr, qr.len());
            lemma_vpath_put(m, mem, am, get(v, p0), c, bs, w, pr, x, qr);
            lemma_vpath_unit(qr);
            assert(get(put(v, p0, y), p0) == y || get(put(v, p0, y), p0) is Unit);
        } else {
            assert(p0 is Field && q0 is Field || p0 is Index && q0 is Index);
            lemma_get_put_other(v, p0, y, q0);
        }
    }
}

} // verus!
