//! `rep` is kept by whatever a run does to memory, and by a typed copy (`norm`): for the proof of `sem_eff_agree`.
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
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use ctcore::sem::{Loc, Root, Val, PE};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ what may change

/// Each byte still claimed is the old one, or uninitialised.
pub open spec fn cov(bs: Seq<AB>, w: Seq<bool>, bs2: Seq<AB>, w2: Seq<bool>) -> bool {
    bs.len() == bs2.len() && w.len() == bs.len() && w2.len() == bs.len()
        && forall|i: int| 0 <= i < bs.len() ==> (#[trigger] w2[i] ==> w[i] && (bs2[i] is Un || bs2[i] == bs[i]))
}

/// Every object holds as many bytes as its size.
pub open spec fn sized_mem(mem: Mem) -> bool { forall|k: int| 0 <= k < mem.objs.len() ==> (#[trigger] mem.objs[k]).bytes.len() == mem.objs[k].size }

/// Object `id` in the later memory: where it was, dead if it was dead, each byte the same or written since time `t`.
pub open spec fn obj_grows(a: Obj, c: Obj, log: Seq<Wr>, t: nat, id: nat) -> bool {
    &&& c.addr == a.addr && c.size == a.size && c.bytes.len() == a.bytes.len()
    &&& c.live ==> a.live
    &&& forall|i: int| 0 <= i < a.bytes.len() ==> #[trigger] c.bytes[i] == a.bytes[i] || !unwritten(log, t, id, i as nat, 1)
}

/// `mem2` is `mem` after some steps.
pub open spec fn grows(mem: Mem, mem2: Mem) -> bool {
    &&& mem.objs.len() <= mem2.objs.len() && mem.log.len() <= mem2.log.len()
    &&& forall|k: int| 0 <= k < mem.log.len() ==> #[trigger] mem2.log[k] == mem.log[k]
    &&& forall|k: int| 0 <= k < mem.objs.len() ==> obj_grows(#[trigger] mem.objs[k], mem2.objs[k], mem2.log, mem.log.len(), k as nat)
}

/// `r2` is `r` but for the object.
pub open spec fn like(r: Rg, r2: Rg) -> bool { r2 == (Rg { id: r2.id, ..r }) }

/// Each root is a region as before, in the same object while that lives.
pub open spec fn am_grows(mem2: Mem, am: AMap, am2: AMap) -> bool {
    forall|r: Root| #![trigger root_at(am, r)] #![trigger root_at(am2, r)] root_at(am, r) matches Some(q) ==> (root_at(am2, r) matches Some(q2) && like(q, q2)
        && q.id < mem2.objs.len() && (mem2.objs[q.id as int].live ==> q2 == q))
}

pub proof fn lemma_unwritten_later(log: Seq<Wr>, t: nat, u: nat, id: nat, off: nat, n: nat)
    requires t <= u, unwritten(log, t, id, off, n),
    ensures unwritten(log, u, id, off, n),
{
}

pub proof fn lemma_grows_refl(mem: Mem)
    ensures grows(mem, mem),
{
}

pub proof fn lemma_grows_trans(a: Mem, b: Mem, c: Mem)
    requires grows(a, b), grows(b, c),
    ensures grows(a, c),
{
    assert forall|k: int| 0 <= k < a.log.len() implies #[trigger] c.log[k] == a.log[k] by { assert(b.log[k] == a.log[k]); }
    assert forall|k: int| 0 <= k < a.objs.len() implies obj_grows(#[trigger] a.objs[k], c.objs[k], c.log, a.log.len(), k as nat) by {
        let (x, y, z) = (a.objs[k], b.objs[k], c.objs[k]);
        assert(obj_grows(x, y, b.log, a.log.len(), k as nat));
        assert(obj_grows(y, z, c.log, b.log.len(), k as nat));
        assert forall|i: int| 0 <= i < x.bytes.len() implies #[trigger] z.bytes[i] == x.bytes[i] || !unwritten(c.log, a.log.len(), k as nat, i as nat, 1) by {
            if unwritten(c.log, a.log.len(), k as nat, i as nat, 1) {
                lemma_unwritten_later(c.log, a.log.len(), b.log.len(), k as nat, i as nat, 1);
                assert(z.bytes[i] == y.bytes[i]);
                assert(unwritten(b.log, a.log.len(), k as nat, i as nat, 1)) by {
                    assert forall|j: int| a.log.len() <= j < b.log.len() implies (#[trigger] b.log[j]).id != k as nat
                        || crate::sem_heap::apart(b.log[j].off, b.log[j].n, i as nat, 1) by { assert(c.log[j] == b.log[j]); }
                }
            }
        }
    }
}

/// `rg_path` stays in the root's object, and follows a root that is like another.
pub proof fn lemma_path_id(m: MirCrate, r: Rg, r2: Rg, path: Seq<PE>, n: nat)
    requires like(r, r2),
    ensures rg_path(m, r, path, n) matches Some(q) ==> q.id == r.id && rg_path(m, r2, path, n) == Some(Rg { id: r2.id, ..q }),
    decreases n,
{
    if n > 0 && n <= path.len() { lemma_path_id(m, r, r2, path, (n - 1) as nat); }
}

pub proof fn lemma_loc_grows(m: MirCrate, mem2: Mem, am: AMap, am2: AMap, l: Loc)
    requires am_grows(mem2, am, am2),
    ensures loc_at(m, am, l) matches Some(q) ==> (loc_at(m, am2, l) matches Some(q2) && like(q, q2) && q.id < mem2.objs.len()
        && (mem2.objs[q.id as int].live ==> q2 == q)),
{
    if let Some(r) = root_at(am, l.root) { lemma_path_id(m, r, root_at(am2, l.root)->Some_0, l.path, l.path.len()); }
}

// ------------------------------------------------------------------ rep is kept

pub proof fn lemma_cov_part(bs: Seq<AB>, w: Seq<bool>, bs2: Seq<AB>, w2: Seq<bool>, o: nat, n: nat)
    requires cov(bs, w, bs2, w2), o + n <= bs.len(),
    ensures cov(part(bs, o, n), wpart(w, o, n), part(bs2, o, n), wpart(w2, o, n)),
{
}

/// Claimed bytes that are all initialised are the old ones.
pub proof fn lemma_cov_by(bs: Seq<AB>, w: Seq<bool>, bs2: Seq<AB>, w2: Seq<bool>)
    requires cov(bs, w, bs2, w2), all(w2), forall|i: int| 0 <= i < bs2.len() ==> (#[trigger] bs2[i]) is By,
    ensures bs2 == bs, all(w),
{
    assert forall|i: int| 0 <= i < bs.len() implies bs2[i] == bs[i] by { assert(w2[i]); assert(bs2[i] is By); }
    assert(bs2 =~= bs);
    assert forall|i: int| 0 <= i < w.len() implies #[trigger] w[i] by { assert(w2[i]); }
}

pub proof fn lemma_tag_cov(m: MirCrate, t: Ty, l: LayoutShape, k: nat, bs: Seq<AB>, w: Seq<bool>, bs2: Seq<AB>, w2: Seq<bool>)
    requires cov(bs, w, bs2, w2), tag_rep(m, t, l, k, bs, w), layout(m, t) == Some(l),
    ensures tag_rep(m, t, l, k, bs2, w2),
{
    if let Some((o, n, _)) = tag_at(l) {
        if all(wpart(w2, o, n)) && active(m, t, bs2) is Ok && l.variants is Multiple {
            let (p, p2) = (part(bs, o, n), part(bs2, o, n));
            lemma_dec(p2);
            if o + n <= bs.len() {
                lemma_cov_part(bs, w, bs2, w2, o, n);
                lemma_cov_by(p, wpart(w, o, n), p2, wpart(w2, o, n));
            } else {
                assert(p =~= p2);
                assert(n > 0 ==> wpart(w2, o, n)[n - 1] == false);
                assert(all(wpart(w, o, n))) by { if n > 0 { assert(wpart(w2, o, n)[n - 1]); } }
            }
        }
    }
}

/// **`rep` is monotone**: in a later memory, for bytes that are the old ones where still claimed.
pub proof fn lemma_rep_mono(m: MirCrate, mem: Mem, am: AMap, mem2: Mem, am2: AMap, v: Val, t: Ty, bs: Seq<AB>, w: Seq<bool>, bs2: Seq<AB>, w2: Seq<bool>)
    requires rep(m, mem, am, v, t, bs, w), cov(bs, w, bs2, w2), grows(mem, mem2), am_grows(mem2, am, am2), sized_mem(mem),
    ensures rep(m, mem2, am2, v, t, bs2, w2),
    decreases v, 0nat,
{
    match v {
        Val::Unit => {},
        Val::Int(_) => {
            if all(w2) && dec(bs2) is Some { lemma_dec(bs2); lemma_cov_by(bs, w, bs2, w2); }
        },
        Val::Tup(vs) => {
            if fld_tys(m, t, 0) is None || rg_offs(m, t, None) is None { return; }
            let ts = fld_tys(m, t, 0)->Some_0;
            let os = rg_offs(m, t, None)->Some_0;
            assert forall|i: int| 0 <= i < vs.len() && i < ts.len() implies rep_at(m, mem2, am2, #[trigger] vs[i], ts[i], off_at(os, i as nat), bs2, w2) by {
                assert(rep_at(m, mem, am, vs[i], ts[i], off_at(os, i as nat), bs, w));
                lemma_rep_at_mono(m, mem, am, mem2, am2, vs[i], ts[i], off_at(os, i as nat), bs, w, bs2, w2);
            }
        },
        Val::Adt(k, vs) => {
            if layout(m, t) is None { return; }
            let l = layout(m, t)->Some_0;
            lemma_tag_cov(m, t, l, k, bs, w, bs2, w2);
            if fld_tys(m, t, k) is None || var_offs(l, k) is None { return; }
            let ts = fld_tys(m, t, k)->Some_0;
            let os = var_offs(l, k)->Some_0;
            assert forall|i: int| 0 <= i < vs.len() && i < ts.len() implies rep_at(m, mem2, am2, #[trigger] vs[i], ts[i], off_at(os, i as nat), bs2, w2) by {
                assert(rep_at(m, mem, am, vs[i], ts[i], off_at(os, i as nat), bs, w));
                lemma_rep_at_mono(m, mem, am, mem2, am2, vs[i], ts[i], off_at(os, i as nat), bs, w, bs2, w2);
            }
        },
        Val::Arr(vs) => {
            if vec_elem(m, t) is None && elem(m, t) is Some {
                let (x, z) = elem(m, t)->Some_0;
                assert forall|i: int| 0 <= i < vs.len() implies rep_at(m, mem2, am2, #[trigger] vs[i], x, Some((i * z) as nat), bs2, w2) by {
                    assert(rep_at(m, mem, am, vs[i], x, Some((i * z) as nat), bs, w));
                    lemma_rep_at_mono(m, mem, am, mem2, am2, vs[i], x, Some((i * z) as nat), bs, w, bs2, w2);
                }
            }
        },
        Val::Shr(b) => {
            if all(w2) && split_ptr(bs2) is Ok {
                lemma_split_by(bs2);
                lemma_cov_by(bs, w, bs2, w2);
                let q = rigid(m, t)->Some_0->Ref_1;
                let (p, d) = split_ptr(bs)->Ok_0;
                if let Some(n) = rg_size(m, q, match d { Some(c) => Some(c.addr), None => None }) {
                    if n == 0 {
                        lemma_rep_mono(m, mem, am, mem2, am2, *b, q, seq![], seq![], seq![], seq![]);
                    } else {
                        let id = p.prov->Some_0->Obj_id;
                        let t0 = p.prov->Some_0->Obj_since->Some_0;
                        let (a, c) = (mem.objs[id as int], mem2.objs[id as int]);
                        assert(obj_grows(a, c, mem2.log, mem.log.len(), id));
                        let off = (p.addr - a.addr) as nat;
                        if a.addr <= p.addr && off + n <= a.size {
                            lemma_region_cov(mem, mem2, id, off, n, t0);
                            lemma_rep_mono(m, mem, am, mem2, am2, *b, q, part(a.bytes, off, n), mask(mem, id, off, n, t0), part(c.bytes, off, n), mask(mem2, id, off, n, t0));
                        }
                    }
                }
            }
        },
        Val::Mut(l) => {
            if all(w2) && split_ptr(bs2) is Ok {
                lemma_split_by(bs2);
                lemma_cov_by(bs, w, bs2, w2);
                let (p, _) = split_ptr(bs)->Ok_0;
                let id = p.prov->Some_0->Obj_id;
                assert(obj_grows(mem.objs[id as int], mem2.objs[id as int], mem2.log, mem.log.len(), id));
                lemma_loc_grows(m, mem2, am, am2, l);
            }
        },
    }
}

pub proof fn lemma_rep_at_mono(m: MirCrate, mem: Mem, am: AMap, mem2: Mem, am2: AMap, v: Val, t: Ty, o: Option<nat>, bs: Seq<AB>, w: Seq<bool>, bs2: Seq<AB>, w2: Seq<bool>)
    requires rep_at(m, mem, am, v, t, o, bs, w), cov(bs, w, bs2, w2), grows(mem, mem2), am_grows(mem2, am, am2), sized_mem(mem),
    ensures rep_at(m, mem2, am2, v, t, o, bs2, w2),
    decreases v, 1nat,
{
    if let (Some(o), Some((n, _))) = (o, szal(m, t)) {
        if o + n <= bs.len() {
            lemma_cov_part(bs, w, bs2, w2, o, n);
            lemma_rep_mono(m, mem, am, mem2, am2, v, t, part(bs, o, n), wpart(w, o, n), part(bs2, o, n), wpart(w2, o, n));
        }
    }
}

/// What a frozen region may still be read of is what it was.
pub proof fn lemma_region_cov(mem: Mem, mem2: Mem, id: nat, off: nat, n: nat, t0: nat)
    requires grows(mem, mem2), sized_mem(mem), id < mem.objs.len(), off + n <= mem.objs[id as int].size, t0 <= mem.log.len(),
    ensures cov(part(mem.objs[id as int].bytes, off, n), mask(mem, id, off, n, t0), part(mem2.objs[id as int].bytes, off, n), mask(mem2, id, off, n, t0)),
{
    let (a, c) = (mem.objs[id as int], mem2.objs[id as int]);
    let (w, w2) = (mask(mem, id, off, n, t0), mask(mem2, id, off, n, t0));
    let (p, p2) = (part(a.bytes, off, n), part(c.bytes, off, n));
    assert forall|i: int| 0 <= i < n implies (#[trigger] w2[i] ==> w[i] && (p2[i] is Un || p2[i] == p[i])) by {
        if w2[i] {
            lemma_unwritten_later(mem2.log, t0, mem.log.len(), id, (off + i) as nat, 1);
            assert(c.bytes[off + i] == a.bytes[off + i]);
            assert forall|j: int| t0 <= j < mem.log.len() implies (#[trigger] mem.log[j]).id != id || crate::sem_heap::apart(mem.log[j].off, mem.log[j].n, (off + i) as nat, 1) by {
                assert(mem2.log[j] == mem.log[j]);
            }
        }
    }
}

} // verus!
