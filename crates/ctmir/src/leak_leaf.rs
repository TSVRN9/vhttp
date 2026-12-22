//! **Two runs' calls without a body**: the rule of each leaf of `sem_eff_leaf`, and its lemma. Pointers, counts and sizes are
//! public; bytes that a leaf moves keep their classes; what a comparison reads is public, as its result decides branches.
#[allow(unused_imports)]
use crate::leak_ev::*;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[allow(unused_imports)]
use crate::leak_rv::*;
#[allow(unused_imports)]
use crate::leak_rval::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::lemma_enc;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[allow(unused_imports)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ moves of bytes

/// `n` bytes at `p` go to where `q` points.
pub open spec fn move_to(lm: Lm, mem: Mem, p: PV, q: PV, n: nat) -> bool {
    n > 0 && target(mem, p, n) is Some && target(mem, q, n) is Some ==> lle(cl_at(lm, mem, p, n), cl_at(lm, mem, q, n))
}

pub proof fn lemma_copy_mem(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, t: Ty, p: PV, q: PV, n: nat, ap: bool)
    requires
        ml(lm, a, c),
        ee(e, f),
        szal(m, t) matches Some((z, _)) ==> move_to(lm, a, p, q, n * z),
    ensures
        rm(lm, copy_mem(m, e, a, t, p, q, n, ap), copy_mem(m, f, c, t, p, q, n, ap)),
{
    if let Some((z, al)) = szal(m, t) {
        let w = n * z;
        lemma_load(lm, a, c, p, w, al);
        if let (Ok(x), Ok(y)) = (load(false, a, p, w, al), load(false, c, p, w, al)) {
            lemma_target(lm, a, c, p, w);
            if w > 0 && target(a, q, w) is Some { lemma_lo_le(cl_at(lm, a, p, w), cl_at(lm, a, q, w), x, y); }
            assert(w == 0 ==> x == y);
            lemma_store(lm, a, c, q, x, y, al);
        }
    }
}

/// The value of type `t` at `p` goes to classes `k`, which are the ones at `q`.
pub open spec fn val_to(m: MirCrate, lm: Lm, mem: Mem, t: Ty, p: PV, q: PV, k: Seq<Cb>) -> bool {
    get_to(m, lm, mem, at_ty(p, t), k) && (szal(m, t) matches Some((n, _)) ==> (n > 0 && target(mem, q, n) is Some ==> k == cl_at(lm, mem, q, n)))
}

/// Every byte of `mem`'s objects stays in its object with its class: targets do not move under a store.
pub proof fn lemma_store_shape(mem: Mem, p: PV, x: Seq<AB>, al: nat, q: PV, n: nat)
    ensures
        store(false, mem, p, x, al) matches Ok(m1) ==> target(m1, q, n) == target(mem, q, n),
{
}

pub proof fn lemma_swap(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, t: Ty, p: PV, q: PV, kq: Seq<Cb>, kp: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        val_to(m, lm, a, t, p, q, kq),
        val_to(m, lm, a, t, q, p, kp),
    ensures
        rm(lm, swap(m, e, a, t, p, q), swap(m, f, c, t, p, q)),
{
    if let Some((n, al)) = szal(m, t) {
        lemma_target(lm, a, c, p, n);
        lemma_target(lm, a, c, q, n);
        lemma_get_to(m, e, f, lm, a, c, at_ty(p, t), kq);
        lemma_get_to(m, e, f, lm, a, c, at_ty(q, t), kp);
        if let (Ok(x), Ok(x2), Ok(y), Ok(y2)) = (get(m, e, a, at_ty(p, t)), get(m, f, c, at_ty(p, t)), get(m, e, a, at_ty(q, t)), get(m, f, c, at_ty(q, t))) {
            assert(x.bs.len() == n && y.bs.len() == n);
            lemma_set(m, e, lm, a, c, at_ty(p, t), y.bs, y2.bs);
            assert forall|w: Mem, pl: Pl, z: Seq<AB>| #[trigger] set(m, f, w, pl, z) == set(m, e, w, pl, z) by { }
            if let (Ok(a1), Ok(c1)) = (set(m, e, a, at_ty(p, t), y.bs), set(m, f, c, at_ty(p, t), y2.bs)) {
                lemma_store_shape(a, p, y.bs, al, q, n);
                lemma_set(m, e, lm, a1, c1, at_ty(q, t), x.bs, x2.bs);
            }
        }
    }
}

// ------------------------------------------------------------------ reads of public bytes

pub proof fn lemma_ptr_dist(m: MirCrate, lm: Lm, a: Mem, c: Mem, t: Ty, p: PV, q: PV)
    requires
        ml(lm, a, c),
    ensures
        ptr_dist(m, a, t, p, q) == ptr_dist(m, c, t, p, q),
{
    lemma_target(lm, a, c, p, 0);
    lemma_target(lm, a, c, q, 0);
}

pub proof fn lemma_cmp_mem(e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, p: EV, q: EV, n: EV)
    requires
        ml(lm, a, c),
        ee(e, f),
        num_arg(n) matches Ok(n) ==> (ptr_arg(p) matches Ok(p) ==> at_pub(lm, a, p, n)) && (ptr_arg(q) matches Ok(q) ==> at_pub(lm, a, q, n)),
    ensures
        cmp_mem(e, a, p, q, n) == cmp_mem(f, c, p, q, n),
{
    if let (Ok(p), Ok(q), Ok(n)) = (ptr_arg(p), ptr_arg(q), num_arg(n)) {
        lemma_load_pub(lm, a, c, p, n, 1);
        lemma_load_pub(lm, a, c, q, n, 1);
    }
}

// ------------------------------------------------------------------ the allocator

/// The classes of the object made last: `l`, or none for a request that was refused.
pub open spec fn born(l: Seq<Cb>, a: Mem) -> Seq<Cb> { if a.objs.last().bytes.len() == 0 { seq![] } else { l } }

/// What an allocation gives the two runs: one pointer, and memories where a new block, if there is one, has classes `l`.
pub open spec fn ra(lm: Lm, l: Seq<Cb>, r: Result<(Mem, PV), Er>, s: Result<(Mem, PV), Er>) -> bool {
    ub(r) || ub(s) || match (r, s) {
        (Ok((a, p)), Ok((c, q))) => p == q && a.objs.len() == lm.len() + 1 && ml(lm.push(born(l, a)), a, c) && (p == word(0) || p == obj_pv(p.addr, lm.len())),
        (Err(x), Err(y)) => x == y,
        _ => false,
    }
}

pub proof fn lemma_heap_alloc(e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, n: nat, al: nat, l: Seq<Cb>, x: Seq<AB>, y: Seq<AB>)
    requires
        ml(lm, a, c),
        ee(e, f),
        lo(l, x, y),
    ensures
        ra(lm, l, heap_alloc(e, a, n, al, x), heap_alloc(f, c, n, al, y)),
{
    lemma_mshape(lm, a, c);
    if n > 0 && al > 0 { lemma_new_obj(lm, a, c, (e.heap)(mshape(a), n, al), n, al, OKind::Heap, l, x, y); }
    lemma_refused(lm, a, c);
}

proof fn lemma_refused(lm: Lm, a: Mem, c: Mem)
    requires
        ml(lm, a, c),
    ensures
        ml(lm.push(seq![]), refused(a), refused(c)),
{
    let (l2, x, y) = (lm.push(seq![]), refused(a), refused(c));
    assert forall|k: int| 0 <= k < l2.len() implies ob(#[trigger] l2[k], x.objs[k], y.objs[k]) by { if k < lm.len() { assert(ob(lm[k], a.objs[k], c.objs[k])); } }
}

pub proof fn lemma_block_of(e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, p: PV, n: nat, al: nat)
    requires
        ml(lm, a, c),
        ee(e, f),
    ensures
        block_of(e, a, p, n, al) == block_of(f, c, p, n, al),
{
    lemma_target(lm, a, c, p, n);
}

pub proof fn lemma_dealloc(e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, p: PV, n: nat, al: nat)
    requires
        ml(lm, a, c),
        ee(e, f),
    ensures
        rm(lm, dealloc(e, a, p, n, al), dealloc(f, c, p, n, al)),
{
    lemma_block_of(e, f, lm, a, c, p, n, al);
    if let Ok(id) = block_of(e, a, p, n, al) { lemma_kill(lm, a, c, id); }
}

/// The new block of a `realloc`: the old one's classes, as far as they go.
pub open spec fn grown(old: Seq<Cb>, l: Seq<Cb>) -> bool { forall|i: int| 0 <= i < old.len() && i < l.len() ==> cle(#[trigger] old[i], l[i]) }

pub proof fn lemma_realloc(e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, p: PV, n: nat, al: nat, n2: nat, l: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        l.len() == n2,
        block_of(e, a, p, n, al) matches Ok(id) ==> grown(lm[id as int], l),
    ensures
        ra(lm, l, realloc(e, a, p, n, al, n2), realloc(f, c, p, n, al, n2)),
{
    lemma_block_of(e, f, lm, a, c, p, n, al);
    if let Ok(id) = block_of(e, a, p, n, al) {
        lemma_kill(lm, a, c, id);
        lemma_target(lm, a, c, p, n);
        let (o, q) = (a.objs[id as int].bytes, c.objs[id as int].bytes);
        let (x, y) = (Seq::new(n2, |i: int| if i < n { o[i] } else { AB::Un }), Seq::new(n2, |i: int| if i < n { q[i] } else { AB::Un }));
        assert(lo(l, x, y)) by {
            assert forall|i: int| 0 <= i < n2 implies bg(#[trigger] l[i], x[i], y[i]) by { if i < n { assert(cle(lm[id as int][i], l[i]) && bg(lm[id as int][i], o[i], q[i])); } }
        }
        lemma_heap_alloc(e, f, lm, kill(a, id), kill(c, id), n2, al, l, x, y);
        lemma_refused(lm, a, c);
    }
}

} // verus!
