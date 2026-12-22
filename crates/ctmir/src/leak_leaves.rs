//! **The rule of a leaf call** (`leaf_to`), all of them in one, and its lemma. The pieces are in `leak_leaf` and `leak_sys`.
#[allow(unused_imports)]
use crate::leak_ev::*;
#[allow(unused_imports)]
use crate::leak_leaf::*;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[allow(unused_imports)]
use crate::leak_rv::*;
#[allow(unused_imports)]
use crate::leak_rval::*;
#[allow(unused_imports)]
use crate::leak_sys::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::lemma_enc;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[allow(unused_imports)]
use crate::sem_eff_leaf::*;
#[allow(unused_imports)]
use crate::sem_eff_sys::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{ival, trunc};
#[allow(unused_imports)]
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

/// A leaf's result has classes `k`, as one run sees it.
pub open spec fn lout(k: Seq<Cb>, r: LRes) -> bool { r matches LRes::Val(_, _, x) ==> lo(k, x, x) }

pub open spec fn int_op(l: Leaf) -> bool { l is SatAdd || l is SatSub || l is Ctpop || l is Cttz || l is Ctlz || l is Bswap }

// ------------------------------------------------------------------ integers

/// Integer intrinsics on secret numbers give secret ones.
pub open spec fn int_to_s(ks: Seq<Seq<Cb>>, k: Seq<Cb>) -> bool { pbs(ks) || alls(k) }

pub proof fn lemma_int_leaf(m: MirCrate, l: Leaf, us: Seq<EV>, vs: Seq<EV>, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        vls(ks, us, vs),
        int_op(l),
        int_to_s(ks, k),
        out_to(k, int_leaf(m, l, us)),
    ensures
        rb(k, int_leaf(m, l, us), int_leaf(m, l, vs)),
{
    if pbs(ks) { lemma_vls_pub(ks, us, vs); } else if us.len() > 0 {
        assert(us[0].ty == vs[0].ty);
        lemma_int_val(ks[0], us[0].bs, vs[0].bs);
        if us.len() == 2 { assert(us[1].ty == vs[1].ty); lemma_int_val(ks[1], us[1].bs, vs[1].bs); }
        if int_leaf(m, l, us) is Ok && int_leaf(m, l, vs) is Ok { lemma_int_leaf_s(m, l, us, vs, ks, k); }
    }
}

proof fn lemma_int_leaf_s(m: MirCrate, l: Leaf, us: Seq<EV>, vs: Seq<EV>, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        vls(ks, us, vs),
        us.len() > 0,
        int_op(l),
        alls(k),
        us[0].ty == vs[0].ty,
        int_leaf(m, l, us) matches Ok(x) && lo(k, x, x),
        int_leaf(m, l, vs) is Ok,
    ensures
        lo(k, int_leaf(m, l, us)->Ok_0, int_leaf(m, l, vs)->Ok_0),
{
    let (x, y) = (int_leaf(m, l, us)->Ok_0, int_leaf(m, l, vs)->Ok_0);
    if l is Bswap {
        assert(lo(ks[0], us[0].bs, vs[0].bs));
        crate::sem_eff_agree_b::lemma_dec(vs[0].bs);
        crate::sem_eff_agree_b::lemma_dec(us[0].bs);
        assert forall|i: int| 0 <= i < k.len() implies bg(#[trigger] k[i], x[i], y[i]) by {
            let j = us[0].bs.len() - 1 - i;
            assert(bg(k[i], x[i], x[i]) && x[i] == us[0].bs[j] && y[i] == vs[0].bs[j]);
            assert(bg(ks[0][j], us[0].bs[j], vs[0].bs[j]));
        }
    } else {
        let it = prim(m, us[0].ty)->Some_0;
        let (a, c, a2, c2) = (int_val(us[0].bs)->Ok_0, if us.len() == 2 { int_val(us[1].bs)->Ok_0 } else { 0 }, int_val(vs[0].bs)->Ok_0, if vs.len() == 2 { int_val(vs[1].bs)->Ok_0 } else { 0 });
        let n = ctcore::sem::bits(it);
        match l {
            Leaf::SatAdd => lemma_enc_s(k, clamp(it, ival(it, a) + ival(it, c)) as nat, clamp(it, ival(it, a2) + ival(it, c2)) as nat, pbytes(it)),
            Leaf::SatSub => lemma_enc_s(k, clamp(it, ival(it, a) - ival(it, c)) as nat, clamp(it, ival(it, a2) - ival(it, c2)) as nat, pbytes(it)),
            Leaf::Ctpop => lemma_enc_s(k, ones(a as nat, n), ones(a2 as nat, n), 4),
            Leaf::Ctlz => lemma_enc_s(k, leads(a as nat, n), leads(a2 as nat, n), 4),
            Leaf::Cttz => lemma_enc_s(k, zeros(a as nat, n), zeros(a2 as nat, n), 4),
            _ => {},
        }
    }
}

/// `select_unpredictable`: public in what it decides, one of two values.
pub proof fn lemma_select(us: Seq<EV>, vs: Seq<EV>, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        vls(ks, us, vs),
        us.len() == 3,
        pb(ks[0]) && lle(ks[1], k) && lle(ks[2], k),
    ensures
        rb(k, select(us[0], us[1], us[2]), select(vs[0], vs[1], vs[2])),
{
    assert(us[0].ty == vs[0].ty && us[1].ty == vs[1].ty && us[2].ty == vs[2].ty);
    lemma_lo_pub(ks[0], us[0].bs, vs[0].bs);
    lemma_lo_le(ks[1], k, us[1].bs, vs[1].bs);
    lemma_lo_le(ks[2], k, us[2].bs, vs[2].bs);
}

// ------------------------------------------------------------------ memory

/// `write_bytes`: the byte goes to where `p` points.
pub open spec fn fill_to(lm: Lm, mem: Mem, p: PV, n: nat, l: Seq<Cb>) -> bool { n > 0 && target(mem, p, n) is Some ==> pb(l) || alls(cl_at(lm, mem, p, n)) }

pub open spec fn filled(b: u128, n: nat) -> Seq<AB> { Seq::new(n, |_i: int| AB::By(b as u8, None)) }

pub proof fn lemma_fill(lm: Lm, a: Mem, c: Mem, p: PV, n: nat, al: nat, l: Seq<Cb>, x: Seq<AB>, y: Seq<AB>)
    requires
        ml(lm, a, c),
        lo(l, x, y),
        int_val(x) is Ok,
        int_val(y) is Ok,
        fill_to(lm, a, p, n, l),
    ensures
        rm(lm, store(false, a, p, filled(int_val(x)->Ok_0, n), al), store(false, c, p, filled(int_val(y)->Ok_0, n), al)),
{
    lemma_int_val(l, x, y);
    let (u, v) = (filled(int_val(x)->Ok_0, n), filled(int_val(y)->Ok_0, n));
    if n > 0 && target(a, p, n) is Some {
        lemma_target(lm, a, c, p, n);
        let k = cl_at(lm, a, p, n);
        assert forall|i: int| 0 <= i < n implies bg(#[trigger] k[i], u[i], v[i]) by { }
    }
    lemma_store(lm, a, c, p, u, v, al);
}

/// A value of classes `l` may be stored at `p`.
pub open spec fn store_to(lm: Lm, mem: Mem, p: PV, l: Seq<Cb>) -> bool { l.len() > 0 && target(mem, p, l.len()) is Some ==> lle(l, cl_at(lm, mem, p, l.len())) }

pub proof fn lemma_store_to(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, pl: Pl, l: Seq<Cb>, x: Seq<AB>, y: Seq<AB>)
    requires
        ml(lm, a, c),
        ee(e, f),
        lo(l, x, y),
        store_to(lm, a, pl.p, l),
    ensures
        rm(lm, set(m, e, a, pl, x), set(m, f, c, pl, y)),
{
    lemma_target(lm, a, c, pl.p, x.len());
    if x.len() > 0 && target(a, pl.p, x.len()) is Some { lemma_lo_le(l, cl_at(lm, a, pl.p, x.len()), x, y); }
    lemma_set(m, e, lm, a, c, pl, x, y);
    assert(set(m, f, c, pl, y) == set(m, e, c, pl, y));
}

// ------------------------------------------------------------------ the rule

/// What two calls give, if the second is as the first.
pub open spec fn lnext(lm: Lm, l: Seq<Cb>, r: LRes) -> Lm { match r { LRes::Val(mem, _, _) => if mem.objs.len() == lm.len() { lm } else { lm.push(born(l, mem)) }, _ => lm } }

/// `swap`: both values go to where the other was.
pub open spec fn swap_to(m: MirCrate, lm: Lm, mem: Mem, t: Ty, p: PV, q: PV) -> bool {
    exists|kq: Seq<Cb>, kp: Seq<Cb>| #[trigger] val_to(m, lm, mem, t, p, q, kq) && #[trigger] val_to(m, lm, mem, t, q, p, kp)
}

pub open spec fn full_pub(m: MirCrate, lm: Lm, mem: Mem, t: Ty, p: PV) -> bool { szal(m, t) matches Some((n, _)) ==> at_pub(lm, mem, p, n) }

/// The leaves on a pointer to a `t`.
pub open spec fn ptr_to(m: MirCrate, lm: Lm, mem: Mem, l: Leaf, t: Ty, p: PV, ks: Seq<Seq<Cb>>, vs: Seq<EV>, k: Seq<Cb>) -> bool {
    match l {
        Leaf::Swap => pbs(ks) && (ptr_arg(vs[1]) matches Ok(q) ==> swap_to(m, lm, mem, t, p, q)),
        Leaf::WriteBytes => pb(ks[2]) && (num_arg(vs[2]) matches Ok(n) ==> (szal(m, t) matches Some((z, _)) ==> fill_to(lm, mem, p, n * z, ks[1]))),
        Leaf::Copy => pbs(ks) && (ptr_arg(vs[1]) matches Ok(q) ==> (num_arg(vs[2]) matches Ok(n) ==> (szal(m, t) matches Some((z, _)) ==> move_to(lm, mem, p, q, n * z)))),
        Leaf::RawEq => pbs(ks) && full_pub(m, lm, mem, t, p) && (ptr_arg(vs[1]) matches Ok(q) ==> full_pub(m, lm, mem, t, q)),
        Leaf::Load => get_to(m, lm, mem, at_ty(p, t), k),
        Leaf::Store => store_to(lm, mem, p, ks[1]),
        Leaf::Xchg => get_to(m, lm, mem, at_ty(p, t), k) && store_to(lm, mem, p, ks[1]),
        Leaf::Cxchg => pbs(ks) && full_pub(m, lm, mem, t, p) && store_to(lm, mem, p, ks[2]),
        Leaf::Xsub => pbs(ks) && full_pub(m, lm, mem, t, p),
        _ => pbs(ks),
    }
}

/// The bytes of a new block.
pub open spec fn block0(l: Leaf, n: nat) -> Seq<AB> { if l is Alloc { blank(n) } else { Seq::new(n, |_i: int| AB::By(0, None)) } }

/// The leaves of the allocator; `nw` are the classes of the new block.
pub open spec fn heap_to(e: EEnv, lm: Lm, mem: Mem, l: Leaf, vs: Seq<EV>, nw: Seq<Cb>) -> bool {
    match l {
        Leaf::Alloc | Leaf::AllocZ => num_arg(vs[0]) matches Ok(n) ==> nw.len() == n,
        Leaf::Realloc => match (ptr_arg(vs[0]), num_arg(vs[1]), num_arg(vs[2]), num_arg(vs[3])) {
            (Ok(p), Ok(n), Ok(al), Ok(n2)) => nw.len() == n2 && (block_of(e, mem, p, n, al) matches Ok(id) ==> grown(lm[id as int], nw)),
            _ => true,
        },
        _ => true,
    }
}

pub open spec fn is_heap(l: Leaf) -> bool { l is Alloc || l is AllocZ || l is Dealloc || l is Realloc }

/// The leaves with no type argument and those that only ask for a size.
pub open spec fn plain_to(se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, mem: Mem, io: Io, l: Leaf, ks: Seq<Seq<Cb>>, vs: Seq<EV>, k: Seq<Cb>, nw: Seq<Cb>) -> bool {
    if int_op(l) { int_to_s(ks, k) }
    else if l is Select { pb(ks[0]) && lle(ks[1], k) && lle(ks[2], k) }
    else if l is Known { true }
    else {
        &&& pbs(ks)
        &&& l is Syscall ==> sys_to(se, lm, mem, io, vs) && k.len() == 8
        &&& l is Cmp ==> (num_arg(vs[2]) matches Ok(n) ==> (ptr_arg(vs[0]) matches Ok(p) ==> at_pub(lm, mem, p, n)) && (ptr_arg(vs[1]) matches Ok(q) ==> at_pub(lm, mem, q, n)))
        &&& is_heap(l) ==> heap_to(e, lm, mem, l, vs, nw)
    }
}

pub open spec fn on_ty(l: Leaf) -> bool { !(l is Nop || l is Syscall || l is Exit || l is Cmp || is_heap(l) || int_op(l) || l is ExactDiv || l is Select || l is Known) }

/// **The rule of a leaf call** with operands of classes `ks`, a result of classes `k`, and a new block, if any, of classes `nw`.
pub open spec fn leaf_to(se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, ks: Seq<Seq<Cb>>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>, nw: Seq<Cb>) -> bool {
    lout(k, leaf(m, e, mem, io, l, g, vs, rt)) && (l is Nop || vs.len() != nargs_of(l) || if !on_ty(l) { plain_to(se, m, e, lm, mem, io, l, ks, vs, k, nw) } else {
        ty_arg(g) matches Some(t) ==> match l {
            Leaf::Inhabited | Leaf::ZeroValid => true,
            Leaf::SizeOf | Leaf::AlignOf => pbs(ks) && (split_ptr(vs[0].bs) matches Ok((_, d)) ==> meta_pub(lm, mem, d)),
            _ => pb(ks[0]) && (ptr_arg(vs[0]) matches Ok(p) ==> ptr_to(m, lm, mem, l, t, p, ks, vs, k)),
        }
    })
}

// ------------------------------------------------------------------ its lemma

proof fn lemma_heap(se: Set<nat>, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, l: Leaf, vs: Seq<EV>, k: Seq<Cb>, nw: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        is_heap(l),
        heap_to(e, lm, a, l, vs, nw),
        lout(k, heap_leaf(e, a, io, l, vs)),
    ensures
        rl(se, lnext(lm, nw, heap_leaf(e, a, io, l, vs)), k, heap_leaf(e, a, io, l, vs), heap_leaf(f, c, jo, l, vs)),
{
    hide(heap_alloc);
    hide(dealloc);
    hide(realloc);
    hide(block_of);
    if l is Dealloc {
        if let (Ok(p), Ok(n), Ok(al)) = (ptr_arg(vs[0]), num_arg(vs[1]), num_arg(vs[2])) { lemma_dealloc(e, f, lm, a, c, p, n, al); }
    } else if l is Realloc {
        if let (Ok(p), Ok(n), Ok(al), Ok(n2)) = (ptr_arg(vs[0]), num_arg(vs[1]), num_arg(vs[2]), num_arg(vs[3])) { lemma_realloc(e, f, lm, a, c, p, n, al, n2, nw); }
    } else if let (Ok(n), Ok(al)) = (num_arg(vs[0]), num_arg(vs[1])) {
        let x = block0(l, n);
        assert(lo(nw, x, x));
        lemma_heap_alloc(e, f, lm, a, c, n, al, nw, x, x);
    }
}

proof fn lemma_plain(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, l: Leaf, g: Option<GenericArgs>, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>, nw: Seq<Cb>)
    requires
        ml(lm, a, c),
        ef(se, e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        !on_ty(l),
        !(l is Nop),
        us.len() == nargs_of(l),
        lout(k, leaf(m, e, a, io, l, g, us, rt)),
        plain_to(se, m, e, lm, a, io, l, ks, us, k, nw),
    ensures
        rl(se, lnext(lm, nw, leaf(m, e, a, io, l, g, us, rt)), k, leaf(m, e, a, io, l, g, us, rt), leaf(m, f, c, jo, l, g, vs, rt)),
{
    hide(heap_leaf);
    hide(int_leaf);
    hide(cmp_mem);
    hide(select);
    hide(sys_leaf);
    hide(exit_leaf);
    hide(ptr_leaf);
    hide(heap_to);
    hide(sys_to);
    hide(int_to_s);
    if int_op(l) { lemma_int_leaf(m, l, us, vs, ks, k); }
    else if l is Select { lemma_select(us, vs, ks, k); }
    else if l is Known { }
    else {
        lemma_vls_pub(ks, us, vs);
        if l is Syscall { lemma_sys(se, e, f, lm, a, c, io, jo, us, k); lemma_sys_len(e, a, io, us); }
        else if l is Exit { lemma_exit(se, e, f, lm, io, jo, us[0], k); }
        else if l is Cmp { lemma_cmp_mem(e, f, lm, a, c, us[0], us[1], us[2]); }
        else if is_heap(l) { lemma_heap(se, e, f, lm, a, c, io, jo, l, us, k, nw); }
    }
}

proof fn lemma_write_len(mem: Mem, outs: Seq<(nat, nat)>, ns: Seq<nat>, x: Seq<u8>, k: nat)
    ensures
        write_outs(mem, outs, ns, x, k).objs.len() == mem.objs.len(),
    decreases k,
{
    if k > 0 { lemma_write_len(mem, outs, ns, x, (k - 1) as nat); }
}

proof fn lemma_sys_len(e: EEnv, mem: Mem, io: Io, vs: Seq<EV>)
    ensures
        sys_leaf(e, mem, io, vs) matches LRes::Val(m1, _, _) ==> m1.objs.len() == mem.objs.len(),
{
    let (nr, v) = (num_arg(vs[0])->Ok_0, args_of(vs));
    if let Some(q0) = scall(mem, nr, v) {
        let r = (e.io)(io, IoCall { nr: nr as u64, args: q0.args, sent: q0.sent });
        if let Some(ns) = delivered(nr, q0.outs, r) { lemma_write_len(mem, q0.outs, ns, r.got, ns.len()); }
    }
}

// ------------------------------------------------------------------ the leaves on a pointer

proof fn lemma_swap_to(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, t: Ty, p: PV, q: PV)
    requires
        ml(lm, a, c),
        ee(e, f),
        swap_to(m, lm, a, t, p, q),
    ensures
        rm(lm, swap(m, e, a, t, p, q), swap(m, f, c, t, p, q)),
{
    let (kq, kp) = choose|kq: Seq<Cb>, kp: Seq<Cb>| #[trigger] val_to(m, lm, a, t, p, q, kq) && #[trigger] val_to(m, lm, a, t, q, p, kp);
    lemma_swap(m, e, f, lm, a, c, t, p, q, kq, kp);
}

proof fn lemma_get_same(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, pl: Pl)
    requires
        ml(lm, a, c),
        ee(e, f),
        full_pub(m, lm, a, pl.ty, pl.p),
    ensures
        get(m, e, a, pl) == get(m, f, c, pl),
{
    lemma_get_pub(m, e, lm, a, c, pl);
}

/// A number may be stored anywhere if both runs store the same one.
proof fn lemma_set_num(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, pl: Pl, it: CTy, x: u128)
    requires
        ml(lm, a, c),
        ee(e, f),
    ensures
        rm(lm, set(m, e, a, pl, enc_int(it, x)), set(m, f, c, pl, enc_int(it, x))),
{
    let z = enc_int(it, x);
    lemma_enc(x as nat, pbytes(it), None);
    lemma_target(lm, a, c, pl.p, z.len());
    if z.len() > 0 && target(a, pl.p, z.len()) is Some {
        let l = cl_at(lm, a, pl.p, z.len());
        assert forall|i: int| 0 <= i < z.len() implies bg(#[trigger] l[i], z[i], z[i]) by { }
    }
    lemma_set(m, e, lm, a, c, pl, z, z);
}

proof fn lemma_cxchg(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, t: Ty, p: PV, old: EV, new: EV, rt: Ty, l: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        full_pub(m, lm, a, t, p),
        lo(l, new.bs, new.bs),
        store_to(lm, a, p, l),
    ensures
        match (cxchg(m, e, a, t, p, old, new, rt), cxchg(m, f, c, t, p, old, new, rt)) {
            (Ok((a1, x)), Ok((c1, y))) => ml(lm, a1, c1) && x == y,
            (r, s) => ub(r) || ub(s) || (r is Err && s is Err && r->Err_0 == s->Err_0),
        },
{
    hide(set);
    hide(get);
    hide(build);
    hide(szal);
    lemma_get_same(m, e, f, lm, a, c, at_ty(p, t));
    lemma_store_to(m, e, f, lm, a, c, at_ty(p, t), l, new.bs, new.bs);
}

// what `ptr_leaf` is at each leaf

proof fn lemma_o_swap(m: MirCrate, e: EEnv, a: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures
        ptr_leaf(m, e, a, io, Leaf::Swap, t, p, vs, rt) == (match ptr_arg(vs[1]) { Ok(q) => mem_res(swap(m, e, a, t, p, q), io), Err(r) => LRes::Err(r) }),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(val_res); hide(mem_res);
}

proof fn lemma_o_writebytes(m: MirCrate, e: EEnv, a: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures
        ptr_leaf(m, e, a, io, Leaf::WriteBytes, t, p, vs, rt) == (match (int_val(vs[1].bs), num_arg(vs[2]), szal(m, t)) {
            (Ok(b), Ok(n), Some((z, al))) => mem_res(store(e.strict, a, p, filled(b, n * z), al), io),
            (Err(r), _, _) => LRes::Err(r),
            (_, Err(r), _) => LRes::Err(r),
            _ => LRes::Err(Er::Unsup),
        }),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(val_res); hide(mem_res);
    if let (Ok(b), Ok(n), Some((z, al))) = (int_val(vs[1].bs), num_arg(vs[2]), szal(m, t)) { assert(filled(b, n * z) =~= Seq::new(n * z, |_i: int| AB::By(b as u8, None))); }
}

proof fn lemma_o_copy(m: MirCrate, e: EEnv, a: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures
        ptr_leaf(m, e, a, io, Leaf::Copy, t, p, vs, rt) == (match (ptr_arg(vs[1]), num_arg(vs[2])) {
            (Ok(q), Ok(n)) => mem_res(copy_mem(m, e, a, t, p, q, n, false), io),
            (Err(r), _) => LRes::Err(r),
            (_, Err(r)) => LRes::Err(r),
        }),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(val_res); hide(mem_res);
}

proof fn lemma_o_ptrdist(m: MirCrate, e: EEnv, a: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures
        ptr_leaf(m, e, a, io, Leaf::PtrDist, t, p, vs, rt) == (match ptr_arg(vs[1]) { Ok(q) => val_res(a, ptr_dist(m, a, t, p, q), io), Err(r) => LRes::Err(r) }),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(val_res); hide(mem_res);
}

proof fn lemma_o_arithoffset(m: MirCrate, e: EEnv, a: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures
        ptr_leaf(m, e, a, io, Leaf::ArithOffset, t, p, vs, rt) == (match int_val(vs[1].bs) { Ok(q) => val_res(a, arith_offset(m, t, p, q), io), Err(r) => LRes::Err(r) }),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(val_res); hide(mem_res);
}

proof fn lemma_o_raweq(m: MirCrate, e: EEnv, a: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures
        ptr_leaf(m, e, a, io, Leaf::RawEq, t, p, vs, rt) == (match (ptr_arg(vs[1]), szal(m, t)) {
            (Ok(q), Some((z, al))) => match (load(e.strict, a, p, z, al), load(e.strict, a, q, z, al)) {
                (Ok(x), Ok(y)) => val_res(a, raw_eq(x, y), io),
                (Err(r), _) => LRes::Err(r),
                (_, Err(r)) => LRes::Err(r),
            },
            (Err(r), _) => LRes::Err(r),
            _ => LRes::Err(Er::Unsup),
        }),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(val_res); hide(mem_res);
}

proof fn lemma_o_load(m: MirCrate, e: EEnv, a: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures
        ptr_leaf(m, e, a, io, Leaf::Load, t, p, vs, rt) == (match get(m, e, a, at_ty(p, t)) { Ok(v) => LRes::Val(a, io, v.bs), Err(r) => LRes::Err(r) }),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(val_res); hide(mem_res);
}

proof fn lemma_o_store(m: MirCrate, e: EEnv, a: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures
        ptr_leaf(m, e, a, io, Leaf::Store, t, p, vs, rt) == (mem_res(set(m, e, a, at_ty(p, t), vs[1].bs), io)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(val_res); hide(mem_res);
}

proof fn lemma_o_xchg(m: MirCrate, e: EEnv, a: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures
        ptr_leaf(m, e, a, io, Leaf::Xchg, t, p, vs, rt) == (match (get(m, e, a, at_ty(p, t)), set(m, e, a, at_ty(p, t), vs[1].bs)) {
            (Ok(v), Ok(m1)) => LRes::Val(m1, io, v.bs),
            (Err(r), _) => LRes::Err(r),
            (_, Err(r)) => LRes::Err(r),
        }),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(val_res); hide(mem_res);
}

proof fn lemma_o_cxchg(m: MirCrate, e: EEnv, a: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures
        ptr_leaf(m, e, a, io, Leaf::Cxchg, t, p, vs, rt) == (match cxchg(m, e, a, t, p, vs[1], vs[2], rt) { Ok((m1, bs)) => LRes::Val(m1, io, bs), Err(r) => LRes::Err(r) }),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(val_res); hide(mem_res);
}

proof fn lemma_o_xsub(m: MirCrate, e: EEnv, a: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures
        ptr_leaf(m, e, a, io, Leaf::Xsub, t, p, vs, rt) == (match (prim(m, t), get(m, e, a, at_ty(p, t))) {
            (Some(it), Ok(v)) => match (int_val(v.bs), int_val(vs[1].bs)) {
                (Ok(x), Ok(y)) => match set(m, e, a, at_ty(p, t), enc_int(it, trunc(it, x - y))) { Ok(m1) => LRes::Val(m1, io, v.bs), Err(r) => LRes::Err(r) },
                (Err(r), _) => LRes::Err(r),
                (_, Err(r)) => LRes::Err(r),
            },
            (_, Err(r)) => LRes::Err(r),
            _ => LRes::Err(Er::Unsup),
        }),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(val_res); hide(mem_res);
}

// each in two runs

proof fn lemma_p_swap(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, t: Ty, p: PV, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        us.len() == nargs_of(Leaf::Swap),
        ptr_to(m, lm, a, Leaf::Swap, t, p, ks, us, k),
        lout(k, ptr_leaf(m, e, a, io, Leaf::Swap, t, p, us, rt)),
    ensures
        rl(se, lm, k, ptr_leaf(m, e, a, io, Leaf::Swap, t, p, us, rt), ptr_leaf(m, f, c, jo, Leaf::Swap, t, p, vs, rt)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(ptr_leaf); hide(move_to);
    hide(fill_to); hide(swap_to); hide(get_to); hide(store_to); hide(full_pub);
    lemma_o_swap(m, e, a, io, t, p, us, rt);
    lemma_o_swap(m, f, c, jo, t, p, vs, rt);
    lemma_vls_pub(ks, us, vs);
    if let Ok(q) = ptr_arg(us[1]) { lemma_swap_to(m, e, f, lm, a, c, t, p, q); }
}

proof fn lemma_p_writebytes(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, t: Ty, p: PV, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        us.len() == nargs_of(Leaf::WriteBytes),
        ptr_to(m, lm, a, Leaf::WriteBytes, t, p, ks, us, k),
        lout(k, ptr_leaf(m, e, a, io, Leaf::WriteBytes, t, p, us, rt)),
    ensures
        rl(se, lm, k, ptr_leaf(m, e, a, io, Leaf::WriteBytes, t, p, us, rt), ptr_leaf(m, f, c, jo, Leaf::WriteBytes, t, p, vs, rt)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(ptr_leaf); hide(move_to);
    hide(fill_to); hide(swap_to); hide(get_to); hide(store_to); hide(full_pub);
    lemma_o_writebytes(m, e, a, io, t, p, us, rt);
    lemma_o_writebytes(m, f, c, jo, t, p, vs, rt);
    assert(us[1].ty == vs[1].ty && us[2].ty == vs[2].ty);
    lemma_lo_pub(ks[2], us[2].bs, vs[2].bs);
    lemma_int_val(ks[1], us[1].bs, vs[1].bs);
    if let (Ok(x), Ok(y), Ok(n), Some((z, al))) = (int_val(us[1].bs), int_val(vs[1].bs), num_arg(us[2]), szal(m, t)) { lemma_fill(lm, a, c, p, n * z, al, ks[1], us[1].bs, vs[1].bs); }
}

proof fn lemma_p_copy(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, t: Ty, p: PV, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        us.len() == nargs_of(Leaf::Copy),
        ptr_to(m, lm, a, Leaf::Copy, t, p, ks, us, k),
        lout(k, ptr_leaf(m, e, a, io, Leaf::Copy, t, p, us, rt)),
    ensures
        rl(se, lm, k, ptr_leaf(m, e, a, io, Leaf::Copy, t, p, us, rt), ptr_leaf(m, f, c, jo, Leaf::Copy, t, p, vs, rt)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(ptr_leaf); hide(move_to);
    hide(fill_to); hide(swap_to); hide(get_to); hide(store_to); hide(full_pub);
    lemma_o_copy(m, e, a, io, t, p, us, rt);
    lemma_o_copy(m, f, c, jo, t, p, vs, rt);
    lemma_vls_pub(ks, us, vs);
    if let (Ok(q), Ok(n)) = (ptr_arg(us[1]), num_arg(us[2])) { lemma_copy_mem(m, e, f, lm, a, c, t, p, q, n, false); }
}

proof fn lemma_p_ptrdist(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, t: Ty, p: PV, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        us.len() == nargs_of(Leaf::PtrDist),
        ptr_to(m, lm, a, Leaf::PtrDist, t, p, ks, us, k),
        lout(k, ptr_leaf(m, e, a, io, Leaf::PtrDist, t, p, us, rt)),
    ensures
        rl(se, lm, k, ptr_leaf(m, e, a, io, Leaf::PtrDist, t, p, us, rt), ptr_leaf(m, f, c, jo, Leaf::PtrDist, t, p, vs, rt)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(ptr_leaf); hide(move_to);
    hide(fill_to); hide(swap_to); hide(get_to); hide(store_to); hide(full_pub);
    lemma_o_ptrdist(m, e, a, io, t, p, us, rt);
    lemma_o_ptrdist(m, f, c, jo, t, p, vs, rt);
    lemma_vls_pub(ks, us, vs);
    if let Ok(q) = ptr_arg(us[1]) { lemma_ptr_dist(m, lm, a, c, t, p, q); }
}

proof fn lemma_p_arithoffset(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, t: Ty, p: PV, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        us.len() == nargs_of(Leaf::ArithOffset),
        ptr_to(m, lm, a, Leaf::ArithOffset, t, p, ks, us, k),
        lout(k, ptr_leaf(m, e, a, io, Leaf::ArithOffset, t, p, us, rt)),
    ensures
        rl(se, lm, k, ptr_leaf(m, e, a, io, Leaf::ArithOffset, t, p, us, rt), ptr_leaf(m, f, c, jo, Leaf::ArithOffset, t, p, vs, rt)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(ptr_leaf); hide(move_to);
    hide(fill_to); hide(swap_to); hide(get_to); hide(store_to); hide(full_pub);
    lemma_o_arithoffset(m, e, a, io, t, p, us, rt);
    lemma_o_arithoffset(m, f, c, jo, t, p, vs, rt);
    lemma_vls_pub(ks, us, vs);
}

proof fn lemma_p_raweq(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, t: Ty, p: PV, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        us.len() == nargs_of(Leaf::RawEq),
        ptr_to(m, lm, a, Leaf::RawEq, t, p, ks, us, k),
        lout(k, ptr_leaf(m, e, a, io, Leaf::RawEq, t, p, us, rt)),
    ensures
        rl(se, lm, k, ptr_leaf(m, e, a, io, Leaf::RawEq, t, p, us, rt), ptr_leaf(m, f, c, jo, Leaf::RawEq, t, p, vs, rt)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(ptr_leaf); hide(move_to);
    hide(fill_to); hide(swap_to); hide(get_to); hide(store_to); hide(full_pub);
    lemma_o_raweq(m, e, a, io, t, p, us, rt);
    lemma_o_raweq(m, f, c, jo, t, p, vs, rt);
    lemma_vls_pub(ks, us, vs);
    reveal(full_pub);
    if let (Ok(q), Some((z, al))) = (ptr_arg(us[1]), szal(m, t)) { lemma_load_pub(lm, a, c, p, z, al); lemma_load_pub(lm, a, c, q, z, al); }
}

proof fn lemma_p_load(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, t: Ty, p: PV, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        us.len() == nargs_of(Leaf::Load),
        ptr_to(m, lm, a, Leaf::Load, t, p, ks, us, k),
        lout(k, ptr_leaf(m, e, a, io, Leaf::Load, t, p, us, rt)),
    ensures
        rl(se, lm, k, ptr_leaf(m, e, a, io, Leaf::Load, t, p, us, rt), ptr_leaf(m, f, c, jo, Leaf::Load, t, p, vs, rt)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(ptr_leaf); hide(move_to);
    hide(fill_to); hide(swap_to); hide(get_to); hide(store_to); hide(full_pub);
    lemma_o_load(m, e, a, io, t, p, us, rt);
    lemma_o_load(m, f, c, jo, t, p, vs, rt);
    lemma_get_to(m, e, f, lm, a, c, at_ty(p, t), k);
}

proof fn lemma_p_store(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, t: Ty, p: PV, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        us.len() == nargs_of(Leaf::Store),
        ptr_to(m, lm, a, Leaf::Store, t, p, ks, us, k),
        lout(k, ptr_leaf(m, e, a, io, Leaf::Store, t, p, us, rt)),
    ensures
        rl(se, lm, k, ptr_leaf(m, e, a, io, Leaf::Store, t, p, us, rt), ptr_leaf(m, f, c, jo, Leaf::Store, t, p, vs, rt)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(ptr_leaf); hide(move_to);
    hide(fill_to); hide(swap_to); hide(get_to); hide(store_to); hide(full_pub);
    lemma_o_store(m, e, a, io, t, p, us, rt);
    lemma_o_store(m, f, c, jo, t, p, vs, rt);
    assert(us[1].ty == vs[1].ty);
    lemma_store_to(m, e, f, lm, a, c, at_ty(p, t), ks[1], us[1].bs, vs[1].bs);
}

proof fn lemma_p_xchg(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, t: Ty, p: PV, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        us.len() == nargs_of(Leaf::Xchg),
        ptr_to(m, lm, a, Leaf::Xchg, t, p, ks, us, k),
        lout(k, ptr_leaf(m, e, a, io, Leaf::Xchg, t, p, us, rt)),
    ensures
        rl(se, lm, k, ptr_leaf(m, e, a, io, Leaf::Xchg, t, p, us, rt), ptr_leaf(m, f, c, jo, Leaf::Xchg, t, p, vs, rt)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(ptr_leaf); hide(move_to);
    hide(fill_to); hide(swap_to); hide(get_to); hide(store_to); hide(full_pub);
    lemma_o_xchg(m, e, a, io, t, p, us, rt);
    lemma_o_xchg(m, f, c, jo, t, p, vs, rt);
    assert(us[1].ty == vs[1].ty);
    lemma_get_to(m, e, f, lm, a, c, at_ty(p, t), k);
    lemma_store_to(m, e, f, lm, a, c, at_ty(p, t), ks[1], us[1].bs, vs[1].bs);
}

proof fn lemma_p_cxchg(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, t: Ty, p: PV, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        us.len() == nargs_of(Leaf::Cxchg),
        ptr_to(m, lm, a, Leaf::Cxchg, t, p, ks, us, k),
        lout(k, ptr_leaf(m, e, a, io, Leaf::Cxchg, t, p, us, rt)),
    ensures
        rl(se, lm, k, ptr_leaf(m, e, a, io, Leaf::Cxchg, t, p, us, rt), ptr_leaf(m, f, c, jo, Leaf::Cxchg, t, p, vs, rt)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(ptr_leaf); hide(move_to);
    hide(fill_to); hide(swap_to); hide(get_to); hide(store_to); hide(full_pub);
    lemma_o_cxchg(m, e, a, io, t, p, us, rt);
    lemma_o_cxchg(m, f, c, jo, t, p, vs, rt);
    lemma_vls_pub(ks, us, vs);
    assert(us[2].ty == vs[2].ty);
    lemma_cxchg(m, e, f, lm, a, c, t, p, us[1], us[2], rt, ks[2]);
}

proof fn lemma_p_xsub(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, t: Ty, p: PV, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        us.len() == nargs_of(Leaf::Xsub),
        ptr_to(m, lm, a, Leaf::Xsub, t, p, ks, us, k),
        lout(k, ptr_leaf(m, e, a, io, Leaf::Xsub, t, p, us, rt)),
    ensures
        rl(se, lm, k, ptr_leaf(m, e, a, io, Leaf::Xsub, t, p, us, rt), ptr_leaf(m, f, c, jo, Leaf::Xsub, t, p, vs, rt)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(ptr_leaf); hide(move_to);
    hide(fill_to); hide(swap_to); hide(get_to); hide(store_to); hide(full_pub);
    lemma_o_xsub(m, e, a, io, t, p, us, rt);
    lemma_o_xsub(m, f, c, jo, t, p, vs, rt);
    lemma_vls_pub(ks, us, vs);
    lemma_get_same(m, e, f, lm, a, c, at_ty(p, t));
    if let (Some(it), Ok(v)) = (prim(m, t), get(m, e, a, at_ty(p, t))) {
        if let (Ok(x), Ok(y)) = (int_val(v.bs), int_val(us[1].bs)) { lemma_set_num(m, e, f, lm, a, c, at_ty(p, t), it, trunc(it, x - y)); }
    }
}

proof fn lemma_p_none(m: MirCrate, e: EEnv, a: Mem, io: Io, l: Leaf, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    requires
        !(l is Swap || l is WriteBytes || l is Copy || l is PtrDist || l is ArithOffset || l is RawEq || l is Load || l is Store || l is Xchg || l is Cxchg || l is Xsub),
    ensures
        ptr_leaf(m, e, a, io, l, t, p, vs, rt) == LRes::Err(Er::Unsup),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    hide(int_val); hide(num_arg); hide(split_ptr); hide(szal); hide(prim); hide(enc_int); hide(trunc); hide(val_res); hide(mem_res);
}

proof fn lemma_ptr_leaf(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, l: Leaf, t: Ty, p: PV, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        us.len() == nargs_of(l),
        ptr_to(m, lm, a, l, t, p, ks, us, k),
        lout(k, ptr_leaf(m, e, a, io, l, t, p, us, rt)),
    ensures
        rl(se, lm, k, ptr_leaf(m, e, a, io, l, t, p, us, rt), ptr_leaf(m, f, c, jo, l, t, p, vs, rt)),
{
    hide(ptr_leaf);
    hide(ptr_to);
    hide(lout);
    hide(vls);
    hide(ml);
    match l {
        Leaf::Swap => lemma_p_swap(se, m, e, f, lm, a, c, io, jo, t, p, ks, us, vs, rt, k),
        Leaf::WriteBytes => lemma_p_writebytes(se, m, e, f, lm, a, c, io, jo, t, p, ks, us, vs, rt, k),
        Leaf::Copy => lemma_p_copy(se, m, e, f, lm, a, c, io, jo, t, p, ks, us, vs, rt, k),
        Leaf::PtrDist => lemma_p_ptrdist(se, m, e, f, lm, a, c, io, jo, t, p, ks, us, vs, rt, k),
        Leaf::ArithOffset => lemma_p_arithoffset(se, m, e, f, lm, a, c, io, jo, t, p, ks, us, vs, rt, k),
        Leaf::RawEq => lemma_p_raweq(se, m, e, f, lm, a, c, io, jo, t, p, ks, us, vs, rt, k),
        Leaf::Load => lemma_p_load(se, m, e, f, lm, a, c, io, jo, t, p, ks, us, vs, rt, k),
        Leaf::Store => lemma_p_store(se, m, e, f, lm, a, c, io, jo, t, p, ks, us, vs, rt, k),
        Leaf::Xchg => lemma_p_xchg(se, m, e, f, lm, a, c, io, jo, t, p, ks, us, vs, rt, k),
        Leaf::Cxchg => lemma_p_cxchg(se, m, e, f, lm, a, c, io, jo, t, p, ks, us, vs, rt, k),
        Leaf::Xsub => lemma_p_xsub(se, m, e, f, lm, a, c, io, jo, t, p, ks, us, vs, rt, k),
        _ => { lemma_p_none(m, e, a, io, l, t, p, us, rt); lemma_p_none(m, f, c, jo, l, t, p, vs, rt); },
    }
}

// ------------------------------------------------------------------ the leaves that ask about a type

pub open spec fn zvalid(m: MirCrate, a: Mem, io: Io, t: Ty) -> LRes {
    match szal(m, t) {
        Some((n, _)) => match tnorm(m, t, Seq::new(n, |_i: int| AB::By(0, None))) { Ok(_) => unit_ok(a, io), Err(Er::Ub(_)) => LRes::Err(Er::Panic), Err(r) => LRes::Err(r) },
        None => LRes::Err(Er::Unsup),
    }
}

pub open spec fn size_leaf(m: MirCrate, a: Mem, io: Io, t: Ty, v: EV, size: bool) -> LRes {
    match split_ptr(v.bs) {
        Ok((_, d)) => match dsz(m, a, t, d, tfuel(m)) { Ok((n, al)) => LRes::Val(a, io, enc(if size { n } else { al }, 8, None)), Err(r) => LRes::Err(r) },
        Err(r) => LRes::Err(r),
    }
}

pub proof fn lemma_o_inhabited(m: MirCrate, e: EEnv, a: Mem, io: Io, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty)
    requires
        vs.len() == 0,
    ensures
        leaf(m, e, a, io, Leaf::Inhabited, g, vs, rt) == (match ty_arg(g) { None => LRes::Err(Er::Unsup), Some(t) => if inhabited(m, t, tfuel(m)) { unit_ok(a, io) } else { LRes::Err(Er::Panic) } }),
{
    hide(ptr_leaf); hide(heap_leaf); hide(int_leaf); hide(cmp_mem); hide(select); hide(sys_leaf); hide(exit_leaf); hide(inhabited);
    hide(tnorm); hide(szal); hide(dsz); hide(split_ptr);
}

pub proof fn lemma_o_zerovalid(m: MirCrate, e: EEnv, a: Mem, io: Io, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty)
    requires
        vs.len() == 0,
    ensures
        leaf(m, e, a, io, Leaf::ZeroValid, g, vs, rt) == (match ty_arg(g) { None => LRes::Err(Er::Unsup), Some(t) => zvalid(m, a, io, t) }),
{
    hide(ptr_leaf); hide(heap_leaf); hide(int_leaf); hide(cmp_mem); hide(select); hide(sys_leaf); hide(exit_leaf); hide(inhabited);
    hide(tnorm); hide(szal); hide(dsz); hide(split_ptr);
}

pub proof fn lemma_o_sizeof(m: MirCrate, e: EEnv, a: Mem, io: Io, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty)
    requires
        vs.len() == 1,
    ensures
        leaf(m, e, a, io, Leaf::SizeOf, g, vs, rt) == (match ty_arg(g) { None => LRes::Err(Er::Unsup), Some(t) => size_leaf(m, a, io, t, vs[0], true) }),
{
    hide(ptr_leaf); hide(heap_leaf); hide(int_leaf); hide(cmp_mem); hide(select); hide(sys_leaf); hide(exit_leaf); hide(inhabited);
    hide(tnorm); hide(szal); hide(dsz); hide(split_ptr);
}

pub proof fn lemma_o_alignof(m: MirCrate, e: EEnv, a: Mem, io: Io, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty)
    requires
        vs.len() == 1,
    ensures
        leaf(m, e, a, io, Leaf::AlignOf, g, vs, rt) == (match ty_arg(g) { None => LRes::Err(Er::Unsup), Some(t) => size_leaf(m, a, io, t, vs[0], false) }),
{
    hide(ptr_leaf); hide(heap_leaf); hide(int_leaf); hide(cmp_mem); hide(select); hide(sys_leaf); hide(exit_leaf); hide(inhabited);
    hide(tnorm); hide(szal); hide(dsz); hide(split_ptr);
}

proof fn lemma_size(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, t: Ty, k: Seq<Cb>, v: EV, size: bool)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        split_ptr(v.bs) matches Ok((_, d)) ==> meta_pub(lm, a, d),
        lout(k, size_leaf(m, a, io, t, v, size)),
    ensures
        rl(se, lm, k, size_leaf(m, a, io, t, v, size), size_leaf(m, c, jo, t, v, size)),
{
    hide(dsz);
    hide(split_ptr);
    if let Ok((_, d)) = split_ptr(v.bs) { lemma_dsz(m, lm, a, c, t, d, tfuel(m)); }
}

proof fn lemma_ty_leaf(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, l: Leaf, g: Option<GenericArgs>, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>, nw: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        l is Inhabited || l is ZeroValid || l is SizeOf || l is AlignOf,
        us.len() == nargs_of(l),
        leaf_to(se, m, e, lm, a, io, l, g, ks, us, rt, k, nw),
    ensures
        rl(se, lm, k, leaf(m, e, a, io, l, g, us, rt), leaf(m, f, c, jo, l, g, vs, rt)),
{
    hide(leaf); hide(plain_to); hide(ptr_to); hide(size_leaf); hide(inhabited); hide(tnorm); hide(szal);
    match l {
        Leaf::Inhabited => {
            lemma_o_inhabited(m, e, a, io, g, us, rt);
            lemma_o_inhabited(m, f, c, jo, g, vs, rt);
        },
        Leaf::ZeroValid => {
            lemma_o_zerovalid(m, e, a, io, g, us, rt);
            lemma_o_zerovalid(m, f, c, jo, g, vs, rt);
        },
        Leaf::SizeOf => {
            lemma_o_sizeof(m, e, a, io, g, us, rt);
            lemma_o_sizeof(m, f, c, jo, g, vs, rt);
            if let Some(t) = ty_arg(g) { lemma_vls_pub(ks, us, vs); lemma_size(se, m, e, f, lm, a, c, io, jo, t, k, us[0], true); }
        },
        Leaf::AlignOf => {
            lemma_o_alignof(m, e, a, io, g, us, rt);
            lemma_o_alignof(m, f, c, jo, g, vs, rt);
            if let Some(t) = ty_arg(g) { lemma_vls_pub(ks, us, vs); lemma_size(se, m, e, f, lm, a, c, io, jo, t, k, us[0], false); }
        },
        _ => {},
    }
}

/// `leaf` at a leaf on a pointer.
pub proof fn lemma_open_leaf(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty)
    requires
        on_ty(l),
        !(l is Inhabited || l is ZeroValid || l is SizeOf || l is AlignOf),
        vs.len() == nargs_of(l),
    ensures
        leaf(m, e, mem, io, l, g, vs, rt) == match ty_arg(g) {
            None => LRes::Err(Er::Unsup),
            Some(t) => match ptr_arg(vs[0]) { Ok(p) => ptr_leaf(m, e, mem, io, l, t, p, vs, rt), Err(r) => LRes::Err(r) },
        },
{
    hide(ptr_leaf); hide(heap_leaf); hide(int_leaf); hide(cmp_mem); hide(select); hide(sys_leaf); hide(exit_leaf); hide(inhabited);
    hide(tnorm); hide(szal); hide(dsz); hide(split_ptr);
}

proof fn lemma_leaf_p(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, l: Leaf, g: Option<GenericArgs>, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>, nw: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        on_ty(l),
        !(l is Inhabited || l is ZeroValid || l is SizeOf || l is AlignOf),
        us.len() == nargs_of(l),
        leaf_to(se, m, e, lm, a, io, l, g, ks, us, rt, k, nw),
    ensures
        rl(se, lm, k, leaf(m, e, a, io, l, g, us, rt), leaf(m, f, c, jo, l, g, vs, rt)),
{
    hide(leaf); hide(ptr_leaf); hide(ptr_to); hide(plain_to); hide(split_ptr);
    lemma_open_leaf(m, e, a, io, l, g, us, rt);
    lemma_open_leaf(m, f, c, jo, l, g, vs, rt);
    if let Some(t) = ty_arg(g) {
        assert(us[0].ty == vs[0].ty);
        lemma_lo_pub(ks[0], us[0].bs, vs[0].bs);
        if let Ok(p) = ptr_arg(us[0]) { lemma_ptr_leaf(se, m, e, f, lm, a, c, io, jo, l, t, p, ks, us, vs, rt, k); }
    }
}

/// **A leaf call in two runs.**
pub proof fn lemma_leaf(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, l: Leaf, g: Option<GenericArgs>, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>, nw: Seq<Cb>)
    requires
        ml(lm, a, c),
        ef(se, e, f),
        ioq(se, io, jo),
        vls(ks, us, vs),
        leaf_to(se, m, e, lm, a, io, l, g, ks, us, rt, k, nw),
    ensures
        rl(se, lnext(lm, nw, leaf(m, e, a, io, l, g, us, rt)), k, leaf(m, e, a, io, l, g, us, rt), leaf(m, f, c, jo, l, g, vs, rt)),
{
    hide(leaf); hide(plain_to); hide(ptr_to);
    if l is Nop || us.len() != nargs_of(l) { lemma_o_nop(m, e, a, io, l, g, us, rt); lemma_o_nop(m, f, c, jo, l, g, vs, rt); }
    else if !on_ty(l) { lemma_plain(se, m, e, f, lm, a, c, io, jo, l, g, ks, us, vs, rt, k, nw); }
    else if l is Inhabited || l is ZeroValid || l is SizeOf || l is AlignOf { lemma_ty_leaf(se, m, e, f, lm, a, c, io, jo, l, g, ks, us, vs, rt, k, nw); }
    else { lemma_leaf_p(se, m, e, f, lm, a, c, io, jo, l, g, ks, us, vs, rt, k, nw); }
}

pub proof fn lemma_o_nop(m: MirCrate, e: EEnv, a: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty)
    requires
        l is Nop || vs.len() != nargs_of(l),
    ensures
        leaf(m, e, a, io, l, g, vs, rt) == if l is Nop { unit_ok(a, io) } else { LRes::Err(Er::Unsup) },
{
    hide(ptr_leaf); hide(heap_leaf); hide(int_leaf); hide(cmp_mem); hide(select); hide(sys_leaf); hide(exit_leaf); hide(inhabited);
    hide(tnorm); hide(szal); hide(dsz); hide(split_ptr);
}

} // verus!
