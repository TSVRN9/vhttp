//! **What is only read stays as it is**: no step of a run changes the bytes of an object that may not be written, its place or its size. (`sem_eff_keep` has it of
//! statements; here it is of calls, returns and the leaves too.)
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_keep::*;
#[allow(unused_imports)]
use crate::sem_eff_leaf::*;
#[allow(unused_imports)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_sys::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

pub open spec fn kept_l(a: Mem, r: LRes) -> bool { r matches LRes::Val(c, _, _) ==> kept(0, a, c) }

pub open spec fn kept_s(a: Mem, s: St) -> bool { s matches St::Go(c) ==> kept(0, a, c.mem) }

// ---- the leaves ----

proof fn lemma_swap(m: MirCrate, e: EEnv, mem: Mem, t: Ty, p: PV, q: PV)
    ensures kept_r(0, mem, swap(m, e, mem, t, p, q)),
{
    if let (Ok(x), Ok(y)) = (get(m, e, mem, at_ty(p, t)), get(m, e, mem, at_ty(q, t))) {
        lemma_set(0, m, e, mem, at_ty(p, t), y.bs);
        if let Ok(m1) = set(m, e, mem, at_ty(p, t), y.bs) {
            lemma_set(0, m, e, m1, at_ty(q, t), x.bs);
            if let Ok(m2) = set(m, e, m1, at_ty(q, t), x.bs) { lemma_kept_trans(0, mem, m1, m2); }
        }
    }
}

proof fn lemma_cxchg(m: MirCrate, e: EEnv, mem: Mem, t: Ty, p: PV, old: EV, new: EV, rt: Ty)
    ensures kept_2(0, mem, cxchg(m, e, mem, t, p, old, new, rt)),
{
    hide(set);
    lemma_refl(0, mem);
    lemma_set(0, m, e, mem, at_ty(p, t), new.bs);
}

#[verifier::spinoff_prover]
proof fn lemma_ptr_leaf(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures kept_l(mem, ptr_leaf(m, e, mem, io, l, t, p, vs, rt)),
{
    hide(set); hide(get); hide(swap); hide(cxchg); hide(copy_mem); hide(store); hide(load); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    lemma_refl(0, mem);
    match l {
        Leaf::Swap => { if let Ok(q) = ptr_arg(vs[1]) { lemma_swap(m, e, mem, t, p, q); } },
        Leaf::WriteBytes => {
            if let (Ok(b), Ok(n), Some((z, al))) = (int_val(vs[1].bs), num_arg(vs[2]), szal(m, t)) { lemma_store(0, e.strict, mem, p, Seq::new(n * z, |_i: int| AB::By(b as u8, None)), al); }
        },
        Leaf::Copy => { if let (Ok(q), Ok(n)) = (ptr_arg(vs[1]), num_arg(vs[2])) { lemma_copy(0, m, e, mem, t, p, q, n, false); } },
        Leaf::Store | Leaf::Xchg => lemma_set(0, m, e, mem, at_ty(p, t), vs[1].bs),
        Leaf::Cxchg => lemma_cxchg(m, e, mem, t, p, vs[1], vs[2], rt),
        Leaf::Xsub => {
            assert forall|bs: Seq<AB>| kept_r(0, mem, #[trigger] set(m, e, mem, at_ty(p, t), bs)) by { lemma_set(0, m, e, mem, at_ty(p, t), bs); }
        },
        _ => {},
    }
}

proof fn lemma_heap_alloc(e: EEnv, mem: Mem, n: nat, al: nat, fill: Seq<AB>)
    ensures kept_2(0, mem, heap_alloc(e, mem, n, al, fill)),
{
    if n > 0 && al > 0 {
        match (e.heap)(mshape(mem), n, al) {
            Some(a) => lemma_new(0, mem, Some(a), n, al, OKind::Heap, fill),
            None => lemma_push(0, mem, Obj { addr: 0, size: 0, align: 1, live: false, kind: OKind::Heap, wr: false, bytes: seq![] }),
        }
    }
}

proof fn lemma_realloc(e: EEnv, mem: Mem, p: PV, n: nat, al: nat, n2: nat)
    ensures kept_2(0, mem, realloc(e, mem, p, n, al, n2)),
{
    hide(block_of);
    if let Ok(id) = block_of(e, mem, p, n, al) {
        let old = mem.objs[id as int].bytes;
        let fill = Seq::new(n2, |i: int| if i < n { old[i] } else { AB::Un });
        lemma_kill(0, mem, id);
        lemma_heap_alloc(e, kill(mem, id), n2, al, fill);
        lemma_push(0, mem, Obj { addr: 0, size: 0, align: 1, live: false, kind: OKind::Heap, wr: false, bytes: seq![] });
        if let Ok((m1, _)) = heap_alloc(e, kill(mem, id), n2, al, fill) { lemma_kept_trans(0, mem, kill(mem, id), m1); }
    }
}

proof fn lemma_heap_leaf(e: EEnv, mem: Mem, io: Io, l: Leaf, vs: Seq<EV>)
    ensures kept_l(mem, heap_leaf(e, mem, io, l, vs)),
{
    hide(heap_alloc); hide(realloc); hide(block_of);
    match l {
        Leaf::Alloc | Leaf::AllocZ => {
            if let (Ok(n), Ok(al)) = (num_arg(vs[0]), num_arg(vs[1])) { lemma_heap_alloc(e, mem, n, al, if l is Alloc { blank(n) } else { Seq::new(n, |_i: int| AB::By(0, None)) }); }
        },
        Leaf::Dealloc => {
            if let (Ok(p), Ok(n), Ok(al)) = (ptr_arg(vs[0]), num_arg(vs[1]), num_arg(vs[2])) { if let Ok(id) = block_of(e, mem, p, n, al) { lemma_kill(0, mem, id); } }
        },
        Leaf::Realloc => {
            if let (Ok(p), Ok(n), Ok(al), Ok(n2)) = (ptr_arg(vs[0]), num_arg(vs[1]), num_arg(vs[2]), num_arg(vs[3])) { lemma_realloc(e, mem, p, n, al, n2); }
        },
        _ => {},
    }
}

proof fn lemma_kwrite(mem: Mem, a: nat, n: nat, bs: Seq<u8>)
    ensures kept(0, mem, kwrite(mem, a, n, bs)),
{
    lemma_refl(0, mem);
    if n > 0 {
        if let Some(k) = obj_at(mem, a, n, true) { crate::sem_subset::lemma_find(mem.objs, |o: Obj| holds(o, a, n, true), 0); lemma_put(0, mem, k, (a - mem.objs[k as int].addr) as nat, Seq::new(n, |i: int| if i < bs.len() { AB::By(bs[i], None) } else { AB::Un })); }
    }
}

proof fn lemma_write_outs(mem: Mem, outs: Seq<(nat, nat)>, ns: Seq<nat>, got: Seq<u8>, k: nat)
    ensures kept(0, mem, write_outs(mem, outs, ns, got, k)),
    decreases k,
{
    if k == 0 || k > outs.len() || k > ns.len() { lemma_refl(0, mem); } else {
        let m1 = write_outs(mem, outs, ns, got, (k - 1) as nat);
        let at = total(ns, (k - 1) as nat);
        let bs = got.subrange(at as int, (at + ns[k - 1]) as int);
        lemma_write_outs(mem, outs, ns, got, (k - 1) as nat);
        lemma_kwrite(m1, outs[k - 1].0, outs[k - 1].1, bs);
        lemma_kept_trans(0, mem, m1, kwrite(m1, outs[k - 1].0, outs[k - 1].1, bs));
    }
}

/// The list of areas is no object.
proof fn lemma_maps(mem: Mem, c: Mem)
    requires c.objs == mem.objs,
    ensures kept(0, mem, c),
{
    reveal(kept);
    if well(mem) {
        assert forall|k: int| 0 <= k < c.objs.len() && (#[trigger] c.objs[k]).live implies
            room(Mem { objs: c.objs.update(k, Obj { live: false, ..c.objs[k] }), ..c }, c.objs[k].addr, c.objs[k].size, c.objs[k].align) by {
            assert(mem.objs[k].live);
            assert(room(Mem { objs: mem.objs.update(k, Obj { live: false, ..mem.objs[k] }), ..mem }, mem.objs[k].addr, mem.objs[k].size, mem.objs[k].align));
        }
    }
}

proof fn lemma_sys_leaf(e: EEnv, mem: Mem, io: Io, vs: Seq<EV>)
    ensures kept_l(mem, sys_leaf(e, mem, io, vs)),
{
    hide(scall); hide(named); hide(write_outs); hide(delivered); hide(map_ok); hide(ret_ok);
    let a = Seq::new(6, |i: int| num_arg(vs[i + 1])->Ok_0);
    lemma_maps(mem, Mem { maps: mem.maps.push((a[1], (e.map)(mem.maps, a[1]))), ..mem });
    assert forall|o: Seq<(nat, nat)>, ns: Seq<nat>, g: Seq<u8>, k: nat| kept(0, mem, #[trigger] write_outs(mem, o, ns, g, k)) by { lemma_write_outs(mem, o, ns, g, k); }
}

#[verifier::spinoff_prover]
proof fn lemma_leaf(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty)
    ensures kept_l(mem, leaf(m, e, mem, io, l, g, vs, rt)),
{
    hide(ptr_leaf); hide(heap_leaf); hide(sys_leaf); hide(cmp_mem); hide(int_leaf); hide(select); hide(inhabited); hide(dsz); hide(tnorm);
    hide(ty_arg); hide(ptr_arg);
    lemma_refl(0, mem);
    lemma_sys_leaf(e, mem, io, vs);
    lemma_heap_leaf(e, mem, io, l, vs);
    if vs.len() == nargs_of(l) && !(l is Nop) {
        let r = leaf(m, e, mem, io, l, g, vs, rt);
        if l is Inhabited || l is ZeroValid || l is SizeOf || l is AlignOf { assert(kept_l(mem, r)); }
        else if l is Syscall || l is Exit || l is Cmp || l is Alloc || l is AllocZ || l is Dealloc || l is Realloc { assert(kept_l(mem, r)); }
        else if l is SatAdd || l is SatSub || l is Ctpop || l is Cttz || l is Ctlz || l is Bswap || l is ExactDiv || l is Select || l is Known { assert(kept_l(mem, r)); }
        else {
            if let Some(t) = ty_arg(g) {
                if let Ok(p) = ptr_arg(vs[0]) { lemma_ptr_leaf(m, e, mem, io, l, t, p, vs, rt); assert(r == ptr_leaf(m, e, mem, io, l, t, p, vs, rt)); }
            }
        }
    }
}

// ---- calls and returns ----

proof fn lemma_locals(m: MirCrate, e: EEnv, mem: Mem, b: Body, args: Seq<Seq<AB>>, n: nat)
    ensures kept_2(0, mem, new_locals(m, e, mem, b, args, n)),
    decreases n,
{
    lemma_refl(0, mem);
    if 0 < n <= b.locals@.len() {
        lemma_locals(m, e, mem, b, args, (n - 1) as nat);
        if let (Ok((m1, _)), Some((z, al))) = (new_locals(m, e, mem, b, args, (n - 1) as nat), szal(m, b.locals@[n - 1].ty)) {
            let (a, bs) = ((e.stack)(mshape(m1), z, al), init_bytes(args, (n - 1) as nat, z));
            lemma_new(0, m1, a, z, al, OKind::Stack, bs);
            if let Ok((_, m2)) = new_obj(m1, a, z, al, OKind::Stack, bs) { lemma_kept_trans(0, mem, m1, m2); }
        }
    }
}

pub proof fn lemma_enter(m: MirCrate, e: EEnv, mem: Mem, j: nat, b: Body, vs: Seq<EV>, dest: Option<Pl>, next: Option<nat>)
    ensures kept_2(0, mem, enter(m, e, mem, j, b, vs, dest, next)),
{
    hide(params); hide(param_bytes); hide(new_locals); hide(args_apart); hide(muts_ok); hide(args_cover);
    assert forall|a: Seq<Seq<AB>>, n: nat| kept_2(0, mem, #[trigger] new_locals(m, e, mem, b, a, n)) by { lemma_locals(m, e, mem, b, a, n); }
}

proof fn lemma_kill_all(mem: Mem, ids: Seq<nat>, k: nat)
    ensures kept(0, mem, kill_all(mem, ids, k)),
    decreases k,
{
    if k == 0 || k > ids.len() { lemma_refl(0, mem); } else {
        let m1 = kill_all(mem, ids, (k - 1) as nat);
        lemma_kill_all(mem, ids, (k - 1) as nat);
        lemma_kill(0, m1, ids[k - 1]);
        lemma_kept_trans(0, mem, m1, kill(m1, ids[k - 1]));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_call(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>)
    ensures kept_s(mem, call(m, e, c, mem, fr, t, dest, next)),
{
    hide(leaf); hide(enter); hide(set); hide(leaf_of); hide(panics);
    if t.j < m.insts@.len() {
        let x = m.insts@[t.j as int];
        if let Some(b) = x.body { lemma_enter(m, e, mem, t.j, b, t.vs, dest, next); }
        if let (Some(l), Some(d)) = (leaf_of(x), dest) {
            lemma_leaf(m, e, mem, c.io, l, t.g, t.vs, d.ty);
            if let LRes::Val(m1, io, bs) = leaf(m, e, mem, c.io, l, t.g, t.vs, d.ty) {
                lemma_set(0, m, e, m1, d, bs);
                if let Ok(m2) = set(m, e, m1, d, bs) { lemma_kept_trans(0, mem, m1, m2); }
            }
        }
    }
}

proof fn lemma_ret(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr)
    ensures kept_s(mem, ret(m, e, c, b, mem, fr)),
{
    hide(set); hide(get); hide(loc_pl); hide(muts_ok); hide(kill_all);
    let m1 = kill_all(mem, fr.locs, fr.locs.len());
    lemma_kill_all(mem, fr.locs, fr.locs.len());
    if let (Ok(p0), Some(d)) = (loc_pl(b, mem, fr, 0), fr.dest) {
        if let Ok(v) = get(m, e, mem, p0) {
            lemma_set(0, m, e, m1, d, v.bs);
            if let Ok(m2) = set(m, e, m1, d, v.bs) { lemma_kept_trans(0, mem, m1, m2); }
        }
    }
}

proof fn lemma_drop(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, pl: Pl, k: nat)
    ensures kept_s(mem, drop(m, e, c, mem, fr, pl, k)),
{
    hide(call); hide(vt_word); hide(fun_at);
    lemma_refl(0, mem);
    assert forall|t: Tgt| kept_s(mem, #[trigger] call(m, e, c, mem, fr, t, None, Some(k))) by { lemma_call(m, e, c, mem, fr, t, None, Some(k)); }
}

proof fn lemma_term(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind)
    ensures kept_s(mem, term(m, e, c, b, mem, fr, t)),
{
    hide(call); hide(ret); hide(drop); hide(oper); hide(opers); hide(place); hide(target_of); hide(pick);
    lemma_refl(0, mem);
    match t {
        TerminatorKind::Return => lemma_ret(m, e, c, b, mem, fr),
        TerminatorKind::Drop { place: p, target, .. } => { if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_drop(m, e, c, mem, fr, pl, target as nat); } },
        TerminatorKind::Call { .. } => {
            assert forall|g: Tgt, d: Option<Pl>, k: Option<nat>| kept_s(mem, #[trigger] call(m, e, c, mem, fr, g, d, k)) by { lemma_call(m, e, c, mem, fr, g, d, k); }
        },
        _ => {},
    }
}

// ---- steps ----

proof fn lemma_stmts(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ss: Seq<Statement>, n: nat)
    ensures kept_2(0, mem, stmts(m, e, b, mem, fr, ss, n)),
    decreases n,
{
    hide(stmt);
    lemma_refl(0, mem);
    if 0 < n <= ss.len() {
        lemma_stmts(m, e, b, mem, fr, ss, (n - 1) as nat);
        if let Ok((m1, f1)) = stmts(m, e, b, mem, fr, ss, (n - 1) as nat) {
            assert(own_locs(0, f1.locs)) by { reveal(own_locs); }
            lemma_stmt(0, m, e, b, m1, f1, ss[n - 1].kind);
            if let Ok((m2, _)) = stmt(m, e, b, m1, f1, ss[n - 1].kind) { lemma_kept_trans(0, mem, m1, m2); }
        }
    }
}

/// **A step** keeps what may not be written.
pub proof fn thm_rom(m: MirCrate, e: EEnv, c: Cfg)
    ensures kept_s(c.mem, step(m, e, c)),
{
    hide(stmts); hide(term);
    if c.stk.len() > 0 {
        let fr = c.stk.last();
        if fr.inst < m.insts@.len() {
            if let Some(b) = m.insts@[fr.inst as int].body {
                if fr.bb < b.blocks@.len() {
                    let k = b.blocks@[fr.bb as int];
                    lemma_stmts(m, e, b, c.mem, fr, k.statements@, k.statements@.len());
                    if let Ok((m1, f1)) = stmts(m, e, b, c.mem, fr, k.statements@, k.statements@.len()) {
                        lemma_term(m, e, c, b, m1, f1, k.terminator.kind);
                        if let St::Go(c1) = term(m, e, c, b, m1, f1, k.terminator.kind) { lemma_kept_trans(0, c.mem, m1, c1.mem); }
                    }
                }
            }
        }
    }
}

} // verus!
