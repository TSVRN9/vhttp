//! **Two runs' memories, with labels**: each object has a class per byte (`leak_val`), and everything but the bytes is the
//! same. So a pointer finds the same place in both runs, and a load or a store succeeds in both or in neither.
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

/// The classes of every object's bytes.
pub type Lm = Seq<Seq<Cb>>;

/// One object in the two runs.
pub open spec fn ob(l: Seq<Cb>, a: Obj, b: Obj) -> bool { b == (Obj { bytes: b.bytes, ..a }) && lo(l, a.bytes, b.bytes) }

pub open spec fn ml(lm: Lm, a: Mem, b: Mem) -> bool {
    a.log == b.log && a.maps == b.maps && a.objs.len() == lm.len() && b.objs.len() == lm.len() && forall|k: int| 0 <= k < lm.len() ==> ob(#[trigger] lm[k], a.objs[k], b.objs[k])
}

/// The classes of the `n` bytes at `p`.
pub open spec fn cl_at(lm: Lm, mem: Mem, p: PV, n: nat) -> Seq<Cb> { match target(mem, p, n) { Some((id, off)) => cpart(lm[id as int], off, n), None => seq![] } }

/// The `n` bytes at `p` have classes that go to `k`.
pub open spec fn at_le(lm: Lm, mem: Mem, p: PV, n: nat, k: Seq<Cb>) -> bool { n > 0 && target(mem, p, n) is Some ==> lle(cl_at(lm, mem, p, n), k) }

/// They are not secret.
pub open spec fn at_pub(lm: Lm, mem: Mem, p: PV, n: nat) -> bool { n > 0 && target(mem, p, n) is Some ==> pb(cl_at(lm, mem, p, n)) }

/// Two evaluations that must give the same, up to an undefined one.
pub open spec fn same2<T>(r: Result<T, Er>, s: Result<T, Er>) -> bool { ub(r) || ub(s) || r == s }

pub open spec fn rm(lm: Lm, r: Result<Mem, Er>, s: Result<Mem, Er>) -> bool {
    ub(r) || ub(s) || match (r, s) { (Ok(a), Ok(b)) => ml(lm, a, b), (Err(a), Err(b)) => a == b, _ => false }
}

pub proof fn lemma_target(lm: Lm, a: Mem, b: Mem, p: PV, n: nat)
    requires
        ml(lm, a, b),
    ensures
        target(a, p, n) == target(b, p, n),
        target(a, p, n) matches Some((id, off)) ==> id < lm.len() && off + n <= lm[id as int].len() && ob(lm[id as int], a.objs[id as int], b.objs[id as int]),
{
    if let Some(Prov::Obj { id, .. }) = p.prov { if id < lm.len() { assert(ob(lm[id as int], a.objs[id as int], b.objs[id as int])); } }
}

pub proof fn lemma_shift(lm: Lm, a: Mem, b: Mem, p: PV, d: int)
    requires
        ml(lm, a, b),
    ensures
        shift(a, p, d) == shift(b, p, d),
{
    lemma_target(lm, a, b, p, 0);
}

pub proof fn lemma_load(lm: Lm, a: Mem, b: Mem, p: PV, n: nat, al: nat)
    requires
        ml(lm, a, b),
    ensures
        load(false, a, p, n, al) is Ok <==> load(false, b, p, n, al) is Ok,
        load(false, a, p, n, al) is Err ==> load(false, a, p, n, al) == load(false, b, p, n, al) && ub(load(false, a, p, n, al)),
        n == 0 ==> load(false, a, p, n, al) == load(false, b, p, n, al),
        n > 0 && load(false, a, p, n, al) is Ok ==> target(a, p, n) is Some && lo(cl_at(lm, a, p, n), load(false, a, p, n, al)->Ok_0, load(false, b, p, n, al)->Ok_0),
{
    lemma_target(lm, a, b, p, n);
    if n > 0 {
        if let Some((id, off)) = target(a, p, n) { lemma_lo_part(lm[id as int], a.objs[id as int].bytes, b.objs[id as int].bytes, off, n); }
    }
}

/// A load whose bytes go to classes `k`.
pub proof fn lemma_load_to(lm: Lm, a: Mem, b: Mem, p: PV, n: nat, al: nat, k: Seq<Cb>)
    requires
        ml(lm, a, b),
        at_le(lm, a, p, n, k),
        k.len() == n,
    ensures
        rb(k, load(false, a, p, n, al), load(false, b, p, n, al)),
        load(false, a, p, n, al) is Ok <==> load(false, b, p, n, al) is Ok,
{
    lemma_load(lm, a, b, p, n, al);
    if n > 0 && load(false, a, p, n, al) is Ok { lemma_lo_le(cl_at(lm, a, p, n), k, load(false, a, p, n, al)->Ok_0, load(false, b, p, n, al)->Ok_0); }
}

/// A load of public bytes.
pub proof fn lemma_load_pub(lm: Lm, a: Mem, b: Mem, p: PV, n: nat, al: nat)
    requires
        ml(lm, a, b),
        at_pub(lm, a, p, n),
    ensures
        load(false, a, p, n, al) == load(false, b, p, n, al),
{
    lemma_load(lm, a, b, p, n, al);
    if n > 0 && load(false, a, p, n, al) is Ok { lemma_lo_pub(cl_at(lm, a, p, n), load(false, a, p, n, al)->Ok_0, load(false, b, p, n, al)->Ok_0); }
}

/// The bytes written agree at the classes of where they go.
pub open spec fn fits(lm: Lm, mem: Mem, p: PV, x: Seq<AB>, y: Seq<AB>) -> bool {
    x.len() == y.len() && (x.len() > 0 && target(mem, p, x.len()) is Some ==> lo(cl_at(lm, mem, p, x.len()), x, y))
}

pub proof fn lemma_store(lm: Lm, a: Mem, b: Mem, p: PV, x: Seq<AB>, y: Seq<AB>, al: nat)
    requires
        ml(lm, a, b),
        fits(lm, a, p, x, y),
    ensures
        rm(lm, store(false, a, p, x, al), store(false, b, p, y, al)),
        store(false, a, p, x, al) is Ok <==> store(false, b, p, y, al) is Ok,
{
    lemma_target(lm, a, b, p, x.len());
    if store(false, a, p, x, al) is Ok && x.len() > 0 {
        let (id, off) = target(a, p, x.len())->Some_0;
        let (o, q) = (a.objs[id as int], b.objs[id as int]);
        let l = lm[id as int];
        lemma_lo_over(l, o.bytes, q.bytes, off, x.len(), x, y);
        let (a1, b1) = (put_bytes(a, id, off, x), put_bytes(b, id, off, y));
        assert forall|k: int| 0 <= k < lm.len() implies ob(#[trigger] lm[k], a1.objs[k], b1.objs[k]) by { assert(ob(lm[k], a.objs[k], b.objs[k])); }
    }
}

pub proof fn lemma_kill(lm: Lm, a: Mem, b: Mem, id: nat)
    requires
        ml(lm, a, b),
    ensures
        ml(lm, kill(a, id), kill(b, id)),
{
    assert forall|k: int| 0 <= k < lm.len() implies ob(#[trigger] lm[k], kill(a, id).objs[k], kill(b, id).objs[k]) by { assert(ob(lm[k], a.objs[k], b.objs[k])); }
}

pub proof fn lemma_kill_all(lm: Lm, a: Mem, b: Mem, ids: Seq<nat>, n: nat)
    requires
        ml(lm, a, b),
    ensures
        ml(lm, kill_all(a, ids, n), kill_all(b, ids, n)),
    decreases n,
{
    if n > 0 && n <= ids.len() {
        lemma_kill_all(lm, a, b, ids, (n - 1) as nat);
        lemma_kill(lm, kill_all(a, ids, (n - 1) as nat), kill_all(b, ids, (n - 1) as nat), ids[n - 1]);
    }
}

pub proof fn lemma_mshape(lm: Lm, a: Mem, b: Mem)
    requires
        ml(lm, a, b),
    ensures
        mshape(a) == mshape(b),
{
    assert forall|k: int| 0 <= k < lm.len() implies mshape(a)[k] == mshape(b)[k] by { assert(ob(lm[k], a.objs[k], b.objs[k])); }
    assert(mshape(a) =~= mshape(b));
}

/// A new object: the same address in both runs, whose bytes have classes `l`.
pub proof fn lemma_new_obj(lm: Lm, a: Mem, b: Mem, at: Option<nat>, n: nat, al: nat, kind: OKind, l: Seq<Cb>, x: Seq<AB>, y: Seq<AB>)
    requires
        ml(lm, a, b),
        lo(l, x, y),
    ensures
        match (new_obj(a, at, n, al, kind, x), new_obj(b, at, n, al, kind, y)) {
            (Ok((i, a1)), Ok((j, b1))) => i == j && i == lm.len() && ml(lm.push(l), a1, b1),
            (Err(r), Err(s)) => r == s,
            _ => false,
        },
{
    if let Some(v) = at {
        assert(room(a, v, n, al) <==> room(b, v, n, al)) by {
            assert forall|q: int| 0 <= q < lm.len() implies oshape(#[trigger] a.objs[q]) == oshape(b.objs[q]) by { assert(ob(lm[q], a.objs[q], b.objs[q])); }
            if room(a, v, n, al) { assert forall|q: int| 0 <= q < b.objs.len() && (#[trigger] b.objs[q]).live && b.objs[q].size > 0 && n > 0 implies crate::sem_heap::apart(v, n, b.objs[q].addr, b.objs[q].size) by { assert(oshape(a.objs[q]) == oshape(b.objs[q])); } }
            if room(b, v, n, al) { assert forall|q: int| 0 <= q < a.objs.len() && (#[trigger] a.objs[q]).live && a.objs[q].size > 0 && n > 0 implies crate::sem_heap::apart(v, n, a.objs[q].addr, a.objs[q].size) by { assert(oshape(a.objs[q]) == oshape(b.objs[q])); } }
        }
        if new_obj(a, at, n, al, kind, x) is Ok {
            let (a1, b1) = (new_obj(a, at, n, al, kind, x)->Ok_0.1, new_obj(b, at, n, al, kind, y)->Ok_0.1);
            assert forall|k: int| 0 <= k < lm.len() + 1 implies ob(#[trigger] lm.push(l)[k], a1.objs[k], b1.objs[k]) by { if k < lm.len() { assert(ob(lm[k], a.objs[k], b.objs[k])); } }
        }
    }
}

// ------------------------------------------------------------------ typed access

/// **A typed load**: bytes of classes `l` go to classes `k` at type `t`.
pub proof fn lemma_get(m: MirCrate, e: EEnv, lm: Lm, a: Mem, b: Mem, pl: Pl, l: Seq<Cb>, k: Seq<Cb>)
    requires
        ml(lm, a, b),
        !e.strict,
        szal(m, pl.ty) matches Some((n, _)) ==> l.len() == n && at_le(lm, a, pl.p, n, l),
        nl(m, pl.ty, l, k, tfuel(m)),
    ensures
        ({
            let (r, s) = (get(m, e, a, pl), get(m, e, b, pl));
            ub(r) || ub(s) || match (r, s) { (Ok(u), Ok(v)) => u.ty == pl.ty && v.ty == pl.ty && lo(k, u.bs, v.bs), (Err(x), Err(y)) => x == y, _ => false }
        }),
{
    if let Some((n, al)) = szal(m, pl.ty) {
        lemma_load_to(lm, a, b, pl.p, n, al, l);
        if let (Ok(x), Ok(y)) = (load(false, a, pl.p, n, al), load(false, b, pl.p, n, al)) { lemma_norm(m, pl.ty, l, k, x, y, tfuel(m)); }
    }
}

pub proof fn lemma_get_pub(m: MirCrate, e: EEnv, lm: Lm, a: Mem, b: Mem, pl: Pl)
    requires
        ml(lm, a, b),
        !e.strict,
        szal(m, pl.ty) matches Some((n, _)) ==> at_pub(lm, a, pl.p, n),
    ensures
        get(m, e, a, pl) == get(m, e, b, pl),
{
    if let Some((n, al)) = szal(m, pl.ty) { lemma_load_pub(lm, a, b, pl.p, n, al); }
}

pub proof fn lemma_set(m: MirCrate, e: EEnv, lm: Lm, a: Mem, b: Mem, pl: Pl, x: Seq<AB>, y: Seq<AB>)
    requires
        ml(lm, a, b),
        !e.strict,
        fits(lm, a, pl.p, x, y),
    ensures
        rm(lm, set(m, e, a, pl, x), set(m, e, b, pl, y)),
{
    if let Some((n, al)) = szal(m, pl.ty) { lemma_store(lm, a, b, pl.p, x, y, al); }
}

/// The words of a vtable that a size, an alignment or a method is read from are public.
pub open spec fn vt_pub(lm: Lm, mem: Mem, d: PV, i: nat) -> bool { at_pub(lm, mem, PV { addr: d.addr + 8 * i, prov: d.prov }, 8) }

pub proof fn lemma_vt_word(lm: Lm, a: Mem, b: Mem, d: PV, i: nat)
    requires
        ml(lm, a, b),
        vt_pub(lm, a, d, i),
    ensures
        vt_word(a, d, i) == vt_word(b, d, i),
{
    lemma_load_pub(lm, a, b, PV { addr: d.addr + 8 * i, prov: d.prov }, 8, 8);
}

/// The size of what a pointer points to.
pub proof fn lemma_dsz(m: MirCrate, lm: Lm, a: Mem, b: Mem, t: Ty, meta: Option<PV>, fuel: nat)
    requires
        ml(lm, a, b),
        meta matches Some(d) ==> vt_pub(lm, a, d, 1) && vt_pub(lm, a, d, 2),
    ensures
        dsz(m, a, t, meta, fuel) == dsz(m, b, t, meta, fuel),
    decreases fuel,
{
    if let Some(d) = meta {
        lemma_vt_word(lm, a, b, d, 1);
        lemma_vt_word(lm, a, b, d, 2);
        if fuel > 0 {
            if let Some(ts) = fld_tys(m, t, 0) { if ts.len() > 0 { lemma_dsz(m, lm, a, b, ts.last(), meta, (fuel - 1) as nat); } }
        }
    }
}

} // verus!
