//! **The step relation and the run** of `sem_eff`: one step is one basic block, its statements and its terminator, of the
//! last frame. A call pushes a frame, a return pops one; nothing recurses, so a run of any length is an iteration.
#[cfg(verus_keep_ghost)]
use crate::json::Json;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{drop_row, find, find_from, inst_idx, layout, offs_of, rigid};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ frames

/// The bytes the locals start with: the arguments in `1..=arg_count`, the rest uninitialised.
pub open spec fn init_bytes(args: Seq<Seq<AB>>, x: nat, n: nat) -> Seq<AB> { if 1 <= x <= args.len() { args[x - 1] } else { blank(n) } }

/// Objects for the first `n` locals of `b`.
pub open spec fn new_locals(m: MirCrate, e: EEnv, mem: Mem, b: Body, args: Seq<Seq<AB>>, n: nat) -> Result<(Mem, Seq<nat>), Er>
    decreases n,
{
    if n == 0 { Ok((mem, seq![])) } else if n > b.locals@.len() { Err(Er::Unsup) } else {
        match (new_locals(m, e, mem, b, args, (n - 1) as nat), szal(m, b.locals@[n - 1].ty)) {
            (Ok((m1, ls)), Some((z, al))) => {
                let bs = init_bytes(args, (n - 1) as nat, z);
                if bs.len() != z { Err(Er::Ub(Uk::Abi)) } else {
                    match new_obj(m1, (e.stack)(mshape(m1), z, al), z, al, OKind::Stack, bs) { Ok((id, m2)) => Ok((m2, ls.push(id))), Err(r) => Err(r) }
                }
            },
            (Err(r), _) => Err(r),
            _ => Err(Er::Unsup),
        }
    }
}

/// The values of the parameters of `b`, typed at their declarations. A body with a `spread_arg` takes the arguments from
/// there on as one tuple. Arguments that do not fit that tuple are a call at another signature, which is undefined (Reference,
/// "Behavior considered undefined": calling a function with the wrong call ABI).
pub open spec fn params(m: MirCrate, b: Body, vs: Seq<EV>) -> Result<Seq<EV>, Er> {
    match b.spread_arg {
        None => Ok(vs),
        Some(l) => if l == 0 || l >= b.locals@.len() || l != b.arg_count { Err(Er::Unsup) } else if l > vs.len() + 1 { Err(Er::Ub(Uk::Abi)) } else {
            let t = b.locals@[l as int].ty;
            let rest = vs.subrange(l - 1, vs.len() as int);
            match (szal(m, t), layout(m, t)) {
                (Some((n, _)), Some(y)) => match offs_of(y.fields) {
                    Some(os) => if os.len() == rest.len() {
                        match build(os, rest, n, rest.len()) { Ok(bs) => Ok(vs.take(l - 1).push(EV { ty: t, bs })),
                            Err(r) => if forall|k: nat| k < os.len() ==> (#[trigger] off_at(os, k)) is Some { Err(Er::Ub(Uk::Abi)) } else { Err(r) } }
                    } else { Err(Er::Ub(Uk::Abi)) },
                    None => Err(Er::Unsup),
                },
                _ => Err(Er::Unsup),
            }
        },
    }
}

/// The first `n` parameters, copied at the types the body declares.
pub open spec fn param_bytes(m: MirCrate, b: Body, vs: Seq<EV>, n: nat) -> Result<Seq<Seq<AB>>, Er>
    decreases n,
{
    if n == 0 { Ok(seq![]) } else if n > vs.len() || n >= b.locals@.len() { Err(Er::Unsup) } else {
        match param_bytes(m, b, vs, (n - 1) as nat) {
            Ok(acc) => if szal(m, b.locals@[n as int].ty) matches Some((z, _)) && z != vs[n - 1].bs.len() { Err(Er::Ub(Uk::Abi)) } else {
                match tnorm(m, b.locals@[n as int].ty, vs[n - 1].bs) { Ok(x) => Ok(acc.push(x)), Err(r) => Err(r) }
            },
            Err(r) => Err(r),
        }
    }
}

/// The memory the `&mut` arguments cover does not meet (checked under `strict`).
pub open spec fn args_apart(m: MirCrate, mem: Mem, vs: Seq<EV>) -> bool {
    forall|i: int, j: int| 0 <= i < vs.len() && 0 <= j < vs.len() && i != j ==> match (mut_range(m, mem, #[trigger] vs[i]), mut_range(m, mem, #[trigger] vs[j])) {
        (Some((a, n)), Some((c, k))) => n == 0 || k == 0 || crate::sem_heap::apart(a, n, c, k),
        _ => true,
    }
}

/// The memory a `&mut` argument covers.
pub open spec fn mut_range(m: MirCrate, mem: Mem, v: EV) -> Option<(nat, nat)> {
    match rigid(m, v.ty) {
        Some(RigidTy::Ref(_, q, Mutability::Mut)) => match split_ptr(v.bs) {
                Ok((p, d)) => match dsz(m, mem, q, d, crate::sem::tfuel(m)) { Ok((n, _)) => Some((p.addr, n)), Err(_) => None },
                Err(_) => None,
        },
        _ => None,
    }
}

/// The pointers in the `&mut` parameters.
pub open spec fn muts_of(m: MirCrate, b: Body, ps: Seq<EV>) -> Seq<Option<PV>> {
    Seq::new(ps.len(), |i: int| if crate::sem::is_mut_ref(m, b.locals@[i + 1].ty) { match split_ptr(ps[i].bs) { Ok((p, _)) => Some(p), Err(_) => None } } else { None })
}

/// The enums that `&mut` arguments were projected through hold the variants they did (checked under `strict`).
pub open spec fn muts_ok(m: MirCrate, mem: Mem, ps: Seq<Option<PV>>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> ((#[trigger] ps[i]) matches Some(p) ==> gd_ok(m, mem, p))
}

/// What a `&mut` parameter points to is there (checked under `strict`; Reference, "Behavior considered undefined": a
/// dangling reference).
pub open spec fn args_cover(m: MirCrate, mem: Mem, b: Body, ps: Seq<EV>) -> bool {
    forall|i: int| 0 <= i < ps.len() && crate::sem::is_mut_ref(m, #[trigger] b.locals@[i + 1].ty) ==> (split_ptr(ps[i].bs) matches Ok((p, d))
        ==> covers(m, mem, pointee(m, b.locals@[i + 1].ty)->Some_0, p, d))
}

/// A frame for `insts[j]` on the arguments `vs`.
pub open spec fn enter(m: MirCrate, e: EEnv, mem: Mem, j: nat, b: Body, vs: Seq<EV>, dest: Option<Pl>, next: Option<nat>) -> Result<(Mem, EFr), Er> {
    match params(m, b, vs) {
        Ok(ps) => if ps.len() != b.arg_count || b.arg_count >= b.locals@.len() { Err(Er::Ub(Uk::Abi)) }
            else if e.strict && !args_apart(m, mem, ps) { Err(Er::Ub(Uk::Alias)) }
            else if e.strict && !muts_ok(m, mem, muts_of(m, b, ps)) { Err(Er::Ub(Uk::Inactive)) }
            else if e.strict && !args_cover(m, mem, b, ps) { Err(Er::Ub(Uk::Pointer)) }
            else {
                match param_bytes(m, b, ps, ps.len()) {
                    Ok(args) => match new_locals(m, e, mem, b, args, b.locals@.len()) {
                        Ok((m1, locs)) => Ok((m1, EFr { inst: j, bb: 0, locs, muts: muts_of(m, b, ps), dest, next })),
                        Err(r) => Err(r),
                    },
                    Err(r) => Err(r),
                }
            },
        Err(r) => Err(r),
    }
}

// ------------------------------------------------------------------ statements

/// `StorageLive`: a new object for the local, and `StorageDead`: none.
pub open spec fn live(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, x: nat) -> Result<(Mem, EFr), Er> {
    if x < fr.locs.len() && x < b.locals@.len() {
        match szal(m, b.locals@[x as int].ty) {
            Some((z, al)) => {
                let m0 = kill(mem, fr.locs[x as int]);
                match new_obj(m0, (e.stack)(mshape(m0), z, al), z, al, OKind::Stack, blank(z)) {
                    Ok((id, m1)) => Ok((m1, EFr { locs: fr.locs.update(x as int, id), ..fr })),
                    Err(r) => Err(r),
                }
            },
            None => Err(Er::Unsup),
        }
    } else { Err(Er::Unsup) }
}

pub open spec fn assign(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, p: Place, rv: Rvalue) -> Result<Mem, Er> {
    match place(m, e, b, mem, fr, p) {
        Ok(pl) => match rval(m, e, b, mem, fr, rv, pl.ty) { Ok(bs) => set(m, e, mem, pl, bs), Err(r) => Err(r) },
        Err(r) => Err(r),
    }
}

pub open spec fn set_discr(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, p: Place, k: nat) -> Result<Mem, Er> {
    match place(m, e, b, mem, fr, p) {
        Ok(pl) => match szal(m, pl.ty) {
            Some((n, al)) => match load(e.strict, mem, pl.p, n, al) {
                Ok(bs) => match set_tag(m, pl.ty, k, bs) { Ok(x) => set(m, e, mem, pl, x), Err(r) => Err(r) },
                Err(r) => Err(r),
            },
            None => Err(Er::Unsup),
        },
        Err(r) => Err(r),
    }
}

pub open spec fn copy_no(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, c: CopyNonOverlapping) -> Result<Mem, Er> {
    match (oper(m, e, b, mem, fr, c.src), oper(m, e, b, mem, fr, c.dst), oper(m, e, b, mem, fr, c.count)) {
        (Ok(s), Ok(d), Ok(n)) => match (ptr_arg(s), ptr_arg(d), num_arg(n), pointee(m, s.ty)) {
            (Ok(p), Ok(q), Ok(k), Some(t)) => copy_mem(m, e, mem, t, p, q, k, true),
            (Err(r), _, _, _) => Err(r),
            (_, Err(r), _, _) => Err(r),
            (_, _, Err(r), _) => Err(r),
            _ => Err(Er::Unsup),
        },
        (Err(r), _, _) => Err(r),
        (_, Err(r), _) => Err(r),
        (_, _, Err(r)) => Err(r),
    }
}

pub open spec fn keep(r: Result<Mem, Er>, fr: EFr) -> Result<(Mem, EFr), Er> { match r { Ok(m1) => Ok((m1, fr)), Err(x) => Err(x) } }

pub open spec fn stmt(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, s: StatementKind) -> Result<(Mem, EFr), Er> {
    match s {
        StatementKind::Assign(p, rv) => keep(assign(m, e, b, mem, fr, p, rv), fr),
        StatementKind::SetDiscriminant { place, variant_index } => keep(set_discr(m, e, b, mem, fr, place, variant_index as nat), fr),
        StatementKind::StorageLive(x) => live(m, e, b, mem, fr, x as nat),
        StatementKind::StorageDead(x) => if x < fr.locs.len() { Ok((kill(mem, fr.locs[x as int]), fr)) } else { Err(Er::Unsup) },
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => match oper(m, e, b, mem, fr, x) {
            Ok(v) => if int_val(v.bs) == Ok::<u128, Er>(1) { Ok((mem, fr)) } else { Err(Er::Ub(Uk::Unreachable)) },
            Err(r) => Err(r),
        },
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => keep(copy_no(m, e, b, mem, fr, c), fr),
        StatementKind::FakeRead(_, _) | StatementKind::PlaceMention(_) | StatementKind::AscribeUserType { .. } | StatementKind::Coverage(_)
        | StatementKind::ConstEvalCounter | StatementKind::Nop => Ok((mem, fr)),
        _ => Err(Er::Unsup),
    }
}

/// The first `n` statements.
pub open spec fn stmts(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ss: Seq<Statement>, n: nat) -> Result<(Mem, EFr), Er>
    decreases n,
{
    if n == 0 { Ok((mem, fr)) } else if n > ss.len() { Err(Er::Unsup) } else {
        match stmts(m, e, b, mem, fr, ss, (n - 1) as nat) { Ok((m1, f1)) => stmt(m, e, b, m1, f1, ss[n - 1].kind), Err(r) => Err(r) }
    }
}

// ------------------------------------------------------------------ calls

/// `s` starts with `p`.
pub open spec fn starts(s: Seq<u8>, p: Seq<u8>) -> bool { p.len() <= s.len() && s.take(p.len() as int) == p }

/// The functions a panic goes through: `core`'s panic entry points, and the diverging helpers that only format a message
/// for one. A call of one that does not return ends the run in `Er::Panic`; what a panic does afterwards is the panic handler's, not `main`'s.
pub open spec fn panics(x: Inst) -> bool {
    let p = x.path@;
    ||| x.krate@ == b"core"@ && (starts(p, b"::panicking::"@) || p == b"::option::unwrap_failed"@ || p == b"::option::expect_failed"@
        || p == b"::result::unwrap_failed"@ || p == b"::slice::index::slice_index_fail"@ || p == b"::str::slice_error_fail"@
        || p == b"::cell::panic_already_borrowed"@ || p == b"::cell::panic_already_mutably_borrowed"@
        || p == b"::slice::copy_from_slice_impl::len_mismatch_fail"@)
    ||| x.krate@ == b"alloc"@ && (p == b"::raw_vec::handle_error"@ || p == b"::raw_vec::capacity_overflow"@ || p == b"::alloc::handle_alloc_error"@)
    ||| x.krate@ == b"std"@ && (starts(p, b"::panicking::"@) || p == b"::process::abort"@)
}

/// The `extern "rust-call"` convention: the last argument is a tuple, passed as its fields.
pub open spec fn rust_call(x: Inst) -> bool { x.fn_sig matches Some(s) && s.abi matches Json::Str(a) && a@ == b"RustCall"@ }

/// The fields of the tuple `v`.
pub open spec fn untuple(m: MirCrate, v: EV) -> Result<Seq<EV>, Er> {
    match (rigid(m, v.ty), layout(m, v.ty)) {
        (Some(RigidTy::Tuple(ts)), Some(l)) => match offs_of(l.fields) {
            Some(os) => if os.len() == ts@.len() && forall|k: int| 0 <= k < ts@.len() ==> szal(m, #[trigger] ts@[k]) is Some && off_at(os, k as nat) is Some {
                Ok(Seq::new(ts@.len(), |k: int| EV { ty: ts@[k], bs: part(v.bs, off_at(os, k as nat)->Some_0, szal(m, ts@[k])->Some_0.0) }))
            } else { Err(Er::Unsup) },
            None => Err(Er::Unsup),
        },
        _ => Err(Er::Unsup),
    }
}

/// What a call names: an instance, the arguments as it takes them, and the type arguments of the call.
pub struct Tgt { pub j: nat, pub vs: Seq<EV>, pub g: Option<GenericArgs> }

/// The instance a code pointer points to: provenance and address must agree.
pub open spec fn fun_at(m: MirCrate, e: EEnv, p: PV) -> Result<nat, Er> {
    match p.prov {
        Some(Prov::Fun(i)) => if p.addr != (e.func)(i) { Err(Er::Ub(Uk::Pointer)) } else {
            match inst_idx(m, i) { Some(j) => Ok(j), None => Err(Er::Unsup) }
        },
        _ => Err(Er::Ub(Uk::Pointer)),
    }
}

/// A virtual call: the method in slot `idx` of the vtable in the first argument, on its data pointer.
pub open spec fn devirt(m: MirCrate, e: EEnv, mem: Mem, idx: nat, vs: Seq<EV>) -> Result<(nat, Seq<EV>), Er> {
    if vs.len() == 0 { Err(Er::Unsup) } else {
        match split_ptr(vs[0].bs) {
            Ok((_, Some(vt))) => match vt_word(mem, vt, idx) {
                Ok(f) => match fun_at(m, e, f) { Ok(j) => Ok((j, vs.update(0, EV { ty: vs[0].ty, bs: part(vs[0].bs, 0, 8) }))), Err(r) => Err(r) },
                Err(r) => Err(r),
            },
            Ok(_) => Err(Er::Unsup),
            Err(r) => Err(r),
        }
    }
}

/// The callee of `func` on `vs`: a named function through the `calls` table, or a fn pointer. A pointer made of a closure
/// or of a `rust-call` shim takes a zero-sized `self` its caller does not pass.
pub open spec fn target_of(m: MirCrate, e: EEnv, mem: Mem, func: EV, vs: Seq<EV>) -> Result<Tgt, Er> {
    match rigid(m, func.ty) {
        Some(RigidTy::FnDef(_, _)) => match find(m.calls@, |r: Call| r.fn_ty == func.ty) {
            Some(k) => match m.calls@[k as int].resolved {
                Some(id) => match inst_idx(m, id) {
                    Some(j) => {
                        let x = m.insts@[j as int];
                        let g = m.calls@[k as int].args;
                        let flat: Result<Seq<EV>, Er> = if !rust_call(x) { Ok(vs) } else if vs.len() == 0 { Err(Er::Unsup) } else {
                            match untuple(m, vs.last()) { Ok(r) => Ok(vs.drop_last() + r), Err(r) => Err(r) }
                        };
                        match (flat, x.kind) {
                            (Ok(f), InstanceKind::Virtual { idx }) => match devirt(m, e, mem, idx as nat, f) { Ok((i, f1)) => Ok(Tgt { j: i, vs: f1, g: Some(g) }), Err(r) => Err(r) },
                            (Ok(f), _) => Ok(Tgt { j, vs: f, g: Some(g) }),
                            (Err(r), _) => Err(r),
                        }
                    },
                    None => Err(Er::Unsup),
                },
                None => Err(Er::Unsup),
            },
            None => Err(Er::Unsup),
        },
        Some(RigidTy::FnPtr(_)) => match dec_pv(func.bs) {
            // a type with a `calls` row is an item's, not a pointer's
            Some(p) => if find(m.calls@, |r: Call| r.fn_ty == func.ty) is Some { Err(Er::Unsup) } else { match fun_at(m, e, p) {
                Ok(j) => Ok(Tgt { j, vs: if rust_call(m.insts@[j as int]) { seq![EV { ty: func.ty, bs: seq![] }] + vs } else { vs }, g: None }),
                Err(r) => Err(r),
            } },
            None => Err(Er::Ub(Uk::Invalid)),
        },
        _ => Err(Er::Unsup),
    }
}

/// The configuration with memory `mem` and the last frame at block `k`.
pub open spec fn at(c: Cfg, mem: Mem, fr: EFr, k: nat) -> St { St::Go(Cfg { mem, stk: c.stk.update(c.stk.len() - 1, EFr { bb: k, ..fr }), io: c.io }) }

pub open spec fn stop(c: Cfg, r: Er) -> St { St::Halt(EOut::Stop(r, c.io)) }

/// The last frame `fr` calls `t`; the result goes to `dest` and the run on to block `next`.
pub open spec fn call(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>) -> St {
    if t.j >= m.insts@.len() { stop(c, Er::Unsup) } else {
        let x = m.insts@[t.j as int];
        if panics(x) && next is None { stop(c, Er::Panic) } else {
            match leaf_of(x) {
                Some(l) => match (dest, leaf(m, e, mem, c.io, l, t.g, t.vs, match dest { Some(d) => d.ty, None => 0 })) {
                    (_, LRes::Exit(io)) => St::Halt(EOut::Exit(io)),
                    (_, LRes::Err(r)) => stop(c, r),
                    (Some(d), LRes::Val(m1, io, bs)) => match next {
                        Some(k) => match set(m, e, m1, d, bs) { Ok(m2) => at(Cfg { io, ..c }, m2, fr, k), Err(r) => stop(c, r) },
                        None => stop(c, Er::Ub(Uk::Unreachable)),
                    },
                    (None, _) => stop(c, Er::Unsup),
                },
                None => match (x.kind, x.body) {
                    (InstanceKind::Item | InstanceKind::Shim, Some(b)) => match enter(m, e, mem, t.j, b, t.vs, dest, next) {
                        Ok((m1, f1)) => St::Go(Cfg { mem: m1, stk: c.stk.update(c.stk.len() - 1, fr).push(f1), io: c.io }),
                        Err(r) => stop(c, r),
                    },
                    _ => stop(c, Er::Unsup),
                },
            }
        }
    }
}

/// A `Return`: the locals die, the result is copied to where the call wanted it, and the caller goes on. The entry's result
/// is the run's.
pub open spec fn ret(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr) -> St {
    match loc_pl(b, mem, fr, 0) {
        Ok(p0) => match get(m, e, mem, p0) {
            Ok(v) => {
                let m1 = kill_all(mem, fr.locs, fr.locs.len());
                if e.strict && !muts_ok(m, m1, fr.muts) {
                    stop(c, Er::Ub(Uk::Inactive))
                } else if c.stk.len() == 1 { St::Halt(EOut::Ret(v.bs, m1, c.io)) } else {
                    let m2 = match fr.dest {
                        Some(d) => if d.ty != b.locals@[0].ty { Err(Er::Ub(Uk::Abi)) } else { set(m, e, m1, d, v.bs) },
                        None => Ok(m1),
                    };
                    match (m2, fr.next) {
                        (Ok(m2), Some(k)) => {
                            let stk = c.stk.drop_last();
                            St::Go(Cfg { mem: m2, stk: stk.update(stk.len() - 1, EFr { bb: k, ..stk.last() }), io: c.io })
                        },
                        (Err(r), _) => stop(c, r),
                        (_, None) => stop(c, Er::Ub(Uk::Unreachable)),
                    }
                }
            },
            Err(r) => stop(c, r),
        },
        Err(r) => stop(c, r),
    }
}

/// `Drop`: nothing for a type without glue; the vtable's glue for a trait object; else the type's.
pub open spec fn drop(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, pl: Pl, k: nat) -> St {
    let arg = EV { ty: pl.ty, bs: match pl.meta { Some(d) => enc_pv(pl.p) + enc_pv(d), None => enc_pv(pl.p) } };
    if rigid(m, pl.ty) matches Some(RigidTy::Dynamic(_, _)) {
        match pl.meta {
            Some(vt) => match vt_word(mem, vt, 0) {
                Ok(f) => if f.addr == 0 { at(c, mem, fr, k) } else {
                    match fun_at(m, e, f) { Ok(j) => call(m, e, c, mem, fr, Tgt { j, vs: seq![EV { ty: pl.ty, bs: enc_pv(pl.p) }], g: None }, None, Some(k)), Err(r) => stop(c, r) }
                },
                Err(r) => stop(c, r),
            },
            None => stop(c, Er::Unsup),
        }
    } else {
        match drop_row(m, pl.ty) {
            Some(d) => if d.empty { at(c, mem, fr, k) } else {
                match inst_idx(m, d.glue) { Some(j) => call(m, e, c, mem, fr, Tgt { j, vs: seq![arg], g: None }, None, Some(k)), None => stop(c, Er::Unsup) }
            },
            None => stop(c, Er::Unsup),
        }
    }
}

// ------------------------------------------------------------------ terminators

/// The block `SwitchInt` picks for `v`.
pub open spec fn pick(t: SwitchTargets, v: u128) -> nat {
    match find(t.branches@, |r: (u128, BasicBlockIdx)| r.0 == v) { Some(k) => t.branches@[k as int].1 as nat, None => t.otherwise as nat }
}

pub open spec fn term(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind) -> St {
    match t {
        TerminatorKind::Goto { target } => at(c, mem, fr, target as nat),
        TerminatorKind::SwitchInt { discr, targets } => match oper(m, e, b, mem, fr, discr) {
            Ok(v) => match int_val(v.bs) { Ok(x) => at(c, mem, fr, pick(targets, x)), Err(r) => stop(c, r) },
            Err(r) => stop(c, r),
        },
        TerminatorKind::Return => ret(m, e, c, b, mem, fr),
        TerminatorKind::Unreachable => stop(c, Er::Ub(Uk::Unreachable)),
        TerminatorKind::Drop { place: p, target, .. } => match place(m, e, b, mem, fr, p) {
            Ok(pl) => drop(m, e, c, mem, fr, pl, target as nat),
            Err(r) => stop(c, r),
        },
        TerminatorKind::Call { func, args, destination, target, .. } =>
            match (oper(m, e, b, mem, fr, func), opers(m, e, b, mem, fr, args@, args@.len()), place(m, e, b, mem, fr, destination)) {
                (Ok(f), Ok(vs), Ok(d)) => match target_of(m, e, mem, f, vs) {
                    Ok(g) => call(m, e, c, mem, fr, g, Some(d), match target { Some(k) => Some(k as nat), None => None }),
                    Err(r) => stop(c, r),
                },
                (Err(r), _, _) => stop(c, r),
                (_, Err(r), _) => stop(c, r),
                (_, _, Err(r)) => stop(c, r),
            },
        TerminatorKind::Assert { cond, expected, target, .. } => match oper(m, e, b, mem, fr, cond) {
            Ok(v) => match int_val(v.bs) { Ok(x) => if (x != 0) == expected { at(c, mem, fr, target as nat) } else { stop(c, Er::Panic) }, Err(r) => stop(c, r) },
            Err(r) => stop(c, r),
        },
        // the shipped build aborts on a panic: no unwinding edge is taken
        TerminatorKind::Abort => stop(c, Er::Panic),
        TerminatorKind::Resume | TerminatorKind::InlineAsm { .. } | TerminatorKind::Unknown(_) => stop(c, Er::Unsup),
    }
}

// ------------------------------------------------------------------ steps and runs

/// **One step**: the block the last frame is at.
pub open spec fn step(m: MirCrate, e: EEnv, c: Cfg) -> St {
    if c.stk.len() == 0 { stop(c, Er::Unsup) } else {
        let fr = c.stk.last();
        if fr.inst >= m.insts@.len() { stop(c, Er::Unsup) } else {
            match m.insts@[fr.inst as int].body {
                Some(b) => if fr.bb >= b.blocks@.len() { stop(c, Er::Unsup) } else {
                    let k = b.blocks@[fr.bb as int];
                    match stmts(m, e, b, c.mem, fr, k.statements@, k.statements@.len()) {
                        Ok((m1, f1)) => term(m, e, c, b, m1, f1, k.terminator.kind),
                        Err(r) => stop(c, r),
                    }
                },
                None => stop(c, Er::Unsup),
            }
        }
    }
}

/// `n` steps.
pub open spec fn run(m: MirCrate, e: EEnv, c: Cfg, n: nat) -> EOut
    decreases n,
{
    if n == 0 { EOut::Fuel(c.io) } else { match step(m, e, c) { St::Go(c1) => run(m, e, c1, (n - 1) as nat), St::Halt(o) => o } }
}

/// The run of `insts[i]` on `vs` from memory `mem`, whose first objects are the globals.
pub open spec fn eff_run(m: MirCrate, e: EEnv, i: nat, vs: Seq<EV>, mem: Mem, io: Io, n: nat) -> EOut {
    if i >= m.insts@.len() { EOut::Stop(Er::Unsup, io) } else {
        match (m.insts@[i as int].kind, m.insts@[i as int].body) {
            (InstanceKind::Item | InstanceKind::Shim, Some(b)) => match enter(m, e, mem, i, b, vs, None, None) {
                Ok((m1, f)) => run(m, e, Cfg { mem: m1, stk: seq![f], io }, n),
                Err(r) => EOut::Stop(r, io),
            },
            _ => EOut::Stop(Er::Unsup, io),
        }
    }
}

/// The addresses of the globals are ones they can be loaded at: aligned, apart, not null.
pub open spec fn glob_ok(m: MirCrate, e: EEnv) -> bool {
    let g = glob_mem(m, e).objs;
    &&& forall|k: int| 0 <= k < g.len() ==> (#[trigger] g[k]).live ==> room(Mem { objs: g.update(k, Obj { live: false, ..g[k] }), log: seq![], maps: seq![] }, g[k].addr, g[k].size, g[k].align)
}

/// **The whole program**: `insts[i]`, without arguments, from the globals.
pub open spec fn prog_run(m: MirCrate, e: EEnv, i: nat, n: nat) -> EOut { eff_run(m, e, i, seq![], glob_mem(m, e), seq![], n) }

} // verus!
