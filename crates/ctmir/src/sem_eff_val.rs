//! `sem_eff` at the interface of `ctmir::sem`: arguments and results as `ctcore::sem::Val`s, and the heap as
//! `sem_heap::Block`s (`x86::eff` states its refinement on these). A value with a raw pointer, a `Box`, a `Vec` or a
//! capturing closure has no `Val`: such a run is `Er::Unsup`. The whole program (`main` takes and returns nothing) needs
//! none of it; a claim about other functions is better stated on `sem_eff::Mem` (docs/x86/mir.md).
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{is_mut_ref, layout, offs_of, rigid, tfuel, ul_val};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use crate::sem_heap::Block;
#[cfg(verus_keep_ghost)]
use ctcore::sem::mk_frame;
#[allow(unused_imports)]
use ctcore::sem::{Frame, Val};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ values in

/// The bytes of `v` at type `t`; a shared reference's pointee gets a new object.
pub open spec fn val_in(m: MirCrate, e: EEnv, mem: Mem, t: Ty, v: Val) -> Result<(Mem, Seq<AB>), Er>
    decreases v, 0nat,
{
    match v {
        Val::Unit => match szal(m, t) { Some((n, _)) => if n == 0 { Ok((mem, seq![])) } else { Err(Er::Unsup) }, None => Err(Er::Unsup) },
        Val::Int(x) => match (prim(m, t), szal(m, t)) { (Some(_), Some((n, _))) => Ok((mem, enc(x as nat, n, None))), _ => Err(Er::Unsup) },
        Val::Tup(vs) => match (fld_tys(m, t, 0), layout(m, t), szal(m, t)) {
            (Some(ts), Some(l), Some((n, _))) => match offs_of(l.fields) {
                Some(os) => if ts.len() == vs.len() && os.len() == vs.len() { vals_in(m, e, mem, ts, os, n, vs, vs.len()) } else { Err(Er::Unsup) },
                None => Err(Er::Unsup),
            },
            _ => Err(Er::Unsup),
        },
        Val::Adt(k, vs) => match (fld_tys(m, t, k), layout(m, t), szal(m, t)) {
            (Some(ts), Some(l), Some((n, _))) => match var_offs(l, k) {
                Some(os) => if ts.len() == vs.len() && os.len() == vs.len() {
                    match vals_in(m, e, mem, ts, os, n, vs, vs.len()) {
                        Ok((m1, bs)) => match set_tag(m, t, k, bs) { Ok(x) => Ok((m1, x)), Err(r) => Err(r) },
                        Err(r) => Err(r),
                    }
                } else { Err(Er::Unsup) },
                None => Err(Er::Unsup),
            },
            _ => Err(Er::Unsup),
        },
        Val::Arr(vs) => match (elem(m, t), arr_len(m, t)) {
            (Some((x, z)), Some(c)) => if c == vs.len() { elems_in(m, e, mem, x, z, vs, vs.len()) } else { Err(Er::Unsup) },
            _ => Err(Er::Unsup),
        },
        Val::Shr(b) => match rigid(m, t) {
            Some(RigidTy::Ref(_, q, Mutability::Not)) => match box_in(m, e, mem, q, *b) { Ok((m1, p, d)) => Ok((m1, enc_pv(p) + d)), Err(r) => Err(r) },
            _ => Err(Er::Unsup),
        },
        Val::Mut(_) => Err(Er::Unsup),
    }
}

/// A new object holding `v` at type `q`, and the pointer to it with a slice's length.
pub open spec fn box_in(m: MirCrate, e: EEnv, mem: Mem, q: Ty, v: Val) -> Result<(Mem, PV, Seq<AB>), Er>
    decreases v, 1nat,
{
    let r: Result<(Mem, Seq<AB>, nat, Seq<AB>), Er> = match (rigid(m, q), elem(m, q), al_of(m, q), v) {
        (Some(RigidTy::Slice(_)), Some((x, z)), Some(al), Val::Arr(vs)) => match elems_in(m, e, mem, x, z, vs, vs.len()) {
            Ok((m1, bs)) => Ok((m1, bs, al, enc(vs.len(), 8, None))),
            Err(r) => Err(r),
        },
        (Some(RigidTy::Slice(_)), _, _, _) => Err(Er::Unsup),
        _ => match (val_in(m, e, mem, q, v), szal(m, q)) { (Ok((m1, bs)), Some((_, al))) => Ok((m1, bs, al, seq![])), (Err(r), _) => Err(r), _ => Err(Er::Unsup) },
    };
    match r {
        Ok((m1, bs, al, d)) => match new_obj(m1, (e.stack)(mshape(m1), bs.len(), al), bs.len(), al, OKind::Stack, bs) {
            Ok((id, m2)) => Ok((m2, obj_pv(m2.objs[id as int].addr, id), d)),
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

/// The first `k` fields.
pub open spec fn vals_in(m: MirCrate, e: EEnv, mem: Mem, ts: Seq<Ty>, os: Seq<MachineSize>, n: nat, vs: Seq<Val>, k: nat) -> Result<(Mem, Seq<AB>), Er>
    decreases vs, k,
{
    if k == 0 { Ok((mem, blank(n))) } else if k > vs.len() || k > ts.len() { Err(Er::Unsup) } else {
        match vals_in(m, e, mem, ts, os, n, vs, (k - 1) as nat) {
            Ok((m1, acc)) => match (val_in(m, e, m1, ts[k - 1], vs[k - 1]), off_at(os, (k - 1) as nat)) {
                (Ok((m2, bs)), Some(o)) => Ok((m2, over(acc, o, bs))),
                (Err(r), _) => Err(r),
                _ => Err(Er::Unsup),
            },
            Err(r) => Err(r),
        }
    }
}

/// The first `k` elements.
pub open spec fn elems_in(m: MirCrate, e: EEnv, mem: Mem, t: Ty, z: nat, vs: Seq<Val>, k: nat) -> Result<(Mem, Seq<AB>), Er>
    decreases vs, k,
{
    if k == 0 { Ok((mem, seq![])) } else if k > vs.len() { Err(Er::Unsup) } else {
        match elems_in(m, e, mem, t, z, vs, (k - 1) as nat) {
            Ok((m1, acc)) => match val_in(m, e, m1, t, vs[k - 1]) { Ok((m2, bs)) => if bs.len() == z { Ok((m2, acc + bs)) } else { Err(Er::Unsup) }, Err(r) => Err(r) },
            Err(r) => Err(r),
        }
    }
}

/// The first `k` arguments: a `&mut` parameter points to a new object holding its slot (`sem::mir_entry`).
pub open spec fn args_in(m: MirCrate, e: EEnv, mem: Mem, b: Body, args: Seq<Val>, slots: Seq<Val>, k: nat) -> Result<(Mem, Seq<EV>), Er>
    decreases k,
{
    if k == 0 { Ok((mem, seq![])) } else if k > args.len() || k > slots.len() || k >= b.locals@.len() { Err(Er::Unsup) } else {
        let t = b.locals@[k as int].ty;
        match args_in(m, e, mem, b, args, slots, (k - 1) as nat) {
            Ok((m1, vs)) => {
                let r = if is_mut_ref(m, t) {
                    match (rigid(m, t), true) {
                        (Some(RigidTy::Ref(_, q, _)), _) => match box_in(m, e, m1, q, slots[k - 1]) { Ok((m2, p, d)) => Ok((m2, enc_pv(p) + d)), Err(r) => Err(r) },
                        _ => Err(Er::Unsup),
                    }
                } else { val_in(m, e, m1, t, args[k - 1]) };
                match r { Ok((m2, bs)) => Ok((m2, vs.push(EV { ty: t, bs }))), Err(r) => Err(r) }
            },
            Err(r) => Err(r),
        }
    }
}

// ------------------------------------------------------------------ values out

/// The `Val` in `bs` at type `t`; a shared reference as its pointee's value in `mem`.
pub open spec fn val_out(m: MirCrate, mem: Mem, t: Ty, bs: Seq<AB>, fuel: nat) -> Option<Val>
    decreases fuel, 0nat,
{
    if fuel == 0 { None } else {
        let f = (fuel - 1) as nat;
        match (szal(m, t), rigid(m, t), layout(m, t)) {
            (Some((n, _)), Some(r), Some(l)) => if n == 0 { Some(ul_val(m, t)) } else if prim(m, t) is Some {
                match dec(bs) { Some(v) => Some(Val::Int(v as u128)), None => None }
            } else {
                match r {
                    RigidTy::Pat(base, _) => val_out(m, mem, base, bs, f),
                    RigidTy::Tuple(ts) => match offs_of(l.fields) {
                        Some(os) => match vals_out(m, mem, ts@, os, bs, f, ts@.len()) { Some(vs) => Some(Val::Tup(vs)), None => None },
                        None => None,
                    },
                    RigidTy::Array(_, _) => match (elem(m, t), arr_len(m, t)) {
                        (Some((x, z)), Some(c)) => match elems_out(m, mem, x, z, bs, f, c) { Some(vs) => Some(Val::Arr(vs)), None => None },
                        _ => None,
                    },
                    RigidTy::Adt(_, _) => match active(m, t, bs) {
                        Ok(k) => match (fld_tys(m, t, k), var_offs(l, k)) {
                            (Some(ts), Some(os)) => match vals_out(m, mem, ts, os, bs, f, ts.len()) { Some(vs) => Some(Val::Adt(k, vs)), None => None },
                            _ => None,
                        },
                        Err(_) => None,
                    },
                    RigidTy::Ref(_, q, Mutability::Not) => match split_ptr(bs) {
                        Ok((p, d)) => match box_out(m, mem, q, p, d, f) { Some(v) => Some(Val::Shr(Box::new(v))), None => None },
                        Err(_) => None,
                    },
                    _ => None,
                }
            },
            _ => None,
        }
    }
}

/// The value of type `q` that `p` points to, with a slice's length `d`.
pub open spec fn box_out(m: MirCrate, mem: Mem, q: Ty, p: PV, d: Option<PV>, fuel: nat) -> Option<Val>
    decreases fuel, 2nat,
{
    match dsz(m, mem, q, d, tfuel(m)) {
        Ok((n, al)) => match load(false, mem, p, n, al) {
            Ok(bs) => match (d, elem(m, q)) {
                (Some(c), Some((x, z))) => match elems_out(m, mem, x, z, bs, fuel, c.addr) { Some(vs) => Some(Val::Arr(vs)), None => None },
                (None, _) => val_out(m, mem, q, bs, fuel),
                _ => None,
            },
            Err(_) => None,
        },
        Err(_) => None,
    }
}

pub open spec fn vals_out(m: MirCrate, mem: Mem, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, fuel: nat, k: nat) -> Option<Seq<Val>>
    decreases fuel, 1nat, k,
{
    if k == 0 { Some(seq![]) } else if k > ts.len() { None } else {
        match (vals_out(m, mem, ts, os, bs, fuel, (k - 1) as nat), off_at(os, (k - 1) as nat), szal(m, ts[k - 1])) {
            (Some(vs), Some(o), Some((z, _))) => match val_out(m, mem, ts[k - 1], part(bs, o, z), fuel) { Some(v) => Some(vs.push(v)), None => None },
            _ => None,
        }
    }
}

pub open spec fn elems_out(m: MirCrate, mem: Mem, t: Ty, z: nat, bs: Seq<AB>, fuel: nat, k: nat) -> Option<Seq<Val>>
    decreases fuel, 1nat, k,
{
    if k == 0 { Some(seq![]) } else {
        match (elems_out(m, mem, t, z, bs, fuel, (k - 1) as nat), val_out(m, mem, t, part(bs, ((k - 1) * z) as nat, z), fuel)) {
            (Some(vs), Some(v)) => Some(vs.push(v)),
            _ => None,
        }
    }
}

/// The pointees of the `&mut` arguments at the end (`sem`'s final slots); `Unit` for the others.
pub open spec fn slots_out(m: MirCrate, mem: Mem, b: Body, vs: Seq<EV>, k: nat) -> Option<Seq<Val>>
    decreases k,
{
    if k == 0 { Some(seq![]) } else if k > vs.len() { None } else {
        match (slots_out(m, mem, b, vs, (k - 1) as nat), rigid(m, vs[k - 1].ty)) {
            (Some(acc), Some(RigidTy::Ref(_, q, Mutability::Mut))) => match split_ptr(vs[k - 1].bs) {
                Ok((p, d)) => match box_out(m, mem, q, p, d, tfuel(m)) { Some(v) => Some(acc.push(v)), None => None },
                Err(_) => None,
            },
            (Some(acc), Some(_)) => Some(acc.push(Val::Unit)),
            _ => None,
        }
    }
}

// ------------------------------------------------------------------ the heap

/// A block as an object. Its bytes carry no provenance: the entry's values hold no pointer into it.
pub open spec fn obj_of(b: Block) -> Obj {
    Obj { addr: b.addr, size: b.size, align: b.align, live: b.live, kind: OKind::Heap, wr: true,
        bytes: Seq::new(b.bytes.len(), |i: int| match b.bytes[i] { Some(x) => AB::By(x, None), None => AB::Un }) }
}

pub open spec fn block_of_obj(o: Obj) -> Block {
    Block { addr: o.addr, size: o.size, align: o.align, live: o.live, bytes: Seq::new(o.bytes.len(), |i: int| match o.bytes[i] { AB::By(x, _) => Some(x), AB::Un => None }) }
}

/// The heap's blocks, oldest first.
pub open spec fn heap_out(os: Seq<Obj>) -> Seq<Block> { os.filter(|o: Obj| o.kind is Heap).map_values(|o: Obj| block_of_obj(o)) }

// ------------------------------------------------------------------ the run

/// A run's end at `sem`'s interface: the frame holds the result (local 0) and the final slots.
pub enum VOut { Done(Frame, Seq<Block>, Io), Exit(Io), Stop(Er, Io), Fuel(Io) }

pub open spec fn val_run(m: MirCrate, e: EEnv, i: nat, args: Seq<Val>, slots: Seq<Val>, h: Seq<Block>, n: nat) -> VOut {
    let g = glob_mem(m, e);
    let m0 = Mem { objs: g.objs + h.map_values(|b: Block| obj_of(b)), log: seq![], maps: seq![] };
    if i >= m.insts@.len() { VOut::Stop(Er::Unsup, seq![]) } else {
        match m.insts@[i as int].body {
            None => VOut::Stop(Er::Unsup, seq![]),
            Some(b) => match args_in(m, e, m0, b, args, slots, b.arg_count as nat) {
                Err(r) => VOut::Stop(r, seq![]),
                Ok((m1, vs)) => match eff_run(m, e, i, vs, m1, seq![], n) {
                    EOut::Ret(bs, m2, io) => match (val_out(m, m2, b.locals@[0].ty, bs, tfuel(m)), slots_out(m, m2, b, vs, vs.len())) {
                        (Some(v), Some(sl)) => VOut::Done(mk_frame(seq![v], sl), heap_out(m2.objs), io),
                        _ => VOut::Stop(Er::Unsup, io),
                    },
                    EOut::Exit(io) => VOut::Exit(io),
                    EOut::Stop(r, io) => VOut::Stop(r, io),
                    EOut::Fuel(io) => VOut::Fuel(io),
                },
            },
        }
    }
}

} // verus!
