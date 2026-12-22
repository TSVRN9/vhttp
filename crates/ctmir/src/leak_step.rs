//! **Two runs' steps and runs**: calls, returns, drops, terminators, a step.
#[allow(unused_imports)]
use crate::leak_call::*;
#[allow(unused_imports)]
use crate::leak_ev::*;
#[allow(unused_imports)]
use crate::leak_leaves::*;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[allow(unused_imports)]
use crate::leak_rval::*;
#[allow(unused_imports)]
use crate::leak_stm::*;
#[allow(unused_imports)]
use crate::leak_sys::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{drop_row, find, inst_idx, layout, offs_of, rigid};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[allow(unused_imports)]
use crate::sem_eff_leaf::*;
#[allow(unused_imports)]
use crate::sem_eff_run::*;
#[allow(unused_imports)]
use crate::sem_leak::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use crate::leak_term::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ calls

/// A leaf's result of classes `k` goes to `dest`.
pub open spec fn leaf_by(se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, mem: Mem, io: Io, l: Leaf, t: Tgt, d: Pl, ks: Seq<Seq<Cb>>, k: Seq<Cb>, nw: Seq<Cb>, l2: Lm) -> bool {
    let r = leaf(m, e, mem, io, l, t.g, t.vs, d.ty);
    leaf_to(se, m, e, lm, mem, io, l, t.g, ks, t.vs, d.ty, k, nw) && l2 == lnext(lm, nw, r) && (r matches LRes::Val(m1, _, _) ==> store_to(l2, m1, d.p, k))
}

/// **The rule of a call** of `t` with arguments of classes `ks`, from classes `lm` to `l2`.
pub open spec fn call_to(se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, mem: Mem, io: Io, t: Tgt, dest: Option<Pl>, next: Option<nat>, ks: Seq<Seq<Cb>>, l2: Lm) -> bool {
    t.j < m.insts@.len() ==> {
        let x = m.insts@[t.j as int];
        panics(x) && next is None || match leaf_of(x) {
            Some(l) => dest matches Some(d) && exists|k: Seq<Cb>, nw: Seq<Cb>| #[trigger] leaf_by(se, m, e, lm, mem, io, l, t, d, ks, k, nw, l2),
            None => (x.kind is Item || x.kind is Shim) ==> (x.body matches Some(b) ==> exists|ls: Seq<Seq<Cb>>| #[trigger] enter_to(m, b, ks, ls) && l2 == lm + ls),
        }
    }
}

/// `call` at a leaf.
pub open spec fn after(m: MirCrate, e: EEnv, c: Cfg, fr: EFr, d: Pl, next: Option<nat>, r: LRes) -> St {
    match r {
        LRes::Exit(io) => St::Halt(EOut::Exit(io)),
        LRes::Err(r) => stop(c, r),
        LRes::Val(m1, io, bs) => match next {
            Some(k) => match set(m, e, m1, d, bs) { Ok(m2) => at(Cfg { io, ..c }, m2, fr, k), Err(r) => stop(c, r) },
            None => stop(c, Er::Ub(Uk::Unreachable)),
        },
    }
}

pub open spec fn entered(c: Cfg, fr: EFr, r: Result<(Mem, EFr), Er>) -> St {
    match r { Ok((m1, f1)) => St::Go(Cfg { mem: m1, stk: c.stk.update(c.stk.len() - 1, fr).push(f1), io: c.io }), Err(r) => stop(c, r) }
}

pub proof fn lemma_open_call(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>)
    requires
        t.j < m.insts@.len(),
        leaf_of(m.insts@[t.j as int]) is Some ==> dest is Some,
    ensures
        call(m, e, c, mem, fr, t, dest, next) == {
            let x = m.insts@[t.j as int];
            if panics(x) && next is None { stop(c, Er::Panic) } else {
                match leaf_of(x) {
                    Some(l) => after(m, e, c, fr, dest->Some_0, next, leaf(m, e, mem, c.io, l, t.g, t.vs, dest->Some_0.ty)),
                    None => if (x.kind is Item || x.kind is Shim) && x.body is Some { entered(c, fr, enter(m, e, mem, t.j, x.body->Some_0, t.vs, dest, next)) } else { stop(c, Er::Unsup) },
                }
            }
        },
{
    hide(panics);
    hide(leaf_of);
    hide(leaf);
    hide(enter);
    hide(set);
}

proof fn lemma_after(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, c: Cfg, d: Cfg, fr: EFr, p: Pl, next: Option<nat>, k: Seq<Cb>, r: LRes, s: LRes)
    requires
        ee(e, f),
        c.stk == d.stk,
        ioq(se, c.io, d.io),
        rl(se, lm, k, r, s),
        r matches LRes::Val(m1, _, _) ==> store_to(lm, m1, p.p, k),
    ensures
        sr(se, lm, after(m, e, c, fr, p, next, r), after(m, f, d, fr, p, next, s)),
{
    hide(set);
    hide(ml);
    hide(ioq);
    hide(store_to);
    if let (LRes::Val(a, _, x), LRes::Val(b, _, y)) = (r, s) { if ml(lm, a, b) && lo(k, x, y) { lemma_store_to(m, e, f, lm, a, b, p, k, x, y); } }
}

/// **A call in two runs.**
pub proof fn lemma_call(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, l2: Lm, c: Cfg, d: Cfg, a: Mem, b: Mem, fr: EFr, t: Tgt, u: Tgt, dest: Option<Pl>, next: Option<nat>, ks: Seq<Seq<Cb>>)
    requires
        ef(se, e, f),
        c.stk == d.stk,
        ioq(se, c.io, d.io),
        ml(lm, a, b),
        t.j == u.j,
        t.g == u.g,
        vls(ks, t.vs, u.vs),
        call_to(se, m, e, lm, a, c.io, t, dest, next, ks, l2),
    ensures
        sr(se, l2, call(m, e, c, a, fr, t, dest, next), call(m, f, d, b, fr, u, dest, next)),
{
    hide(call);
    hide(panics);
    hide(leaf_of);
    hide(leaf);
    hide(leaf_to);
    hide(enter);
    hide(enter_to);
    hide(ml);
    hide(vls);
    hide(ioq);
    hide(after);
    hide(store_to);
    if t.j < m.insts@.len() {
        let x = m.insts@[t.j as int];
        if panics(x) && next is None { reveal(call); } else {
            lemma_open_call(m, e, c, a, fr, t, dest, next);
            lemma_open_call(m, f, d, b, fr, u, dest, next);
            if let Some(l) = leaf_of(x) {
                let p = dest->Some_0;
                let (k, nw) = choose|k: Seq<Cb>, nw: Seq<Cb>| #[trigger] leaf_by(se, m, e, lm, a, c.io, l, t, p, ks, k, nw, l2);
                lemma_leaf(se, m, e, f, lm, a, b, c.io, d.io, l, t.g, ks, t.vs, u.vs, p.ty, k, nw);
                lemma_after(se, m, e, f, l2, c, d, fr, p, next, k, leaf(m, e, a, c.io, l, t.g, t.vs, p.ty), leaf(m, f, b, d.io, l, u.g, u.vs, p.ty));
            } else if (x.kind is Item || x.kind is Shim) && x.body is Some {
                let cb = x.body->Some_0;
                let ls = choose|ls: Seq<Seq<Cb>>| #[trigger] enter_to(m, cb, ks, ls) && l2 == lm + ls;
                lemma_enter(m, e, f, lm, a, b, t.j, cb, t.vs, u.vs, dest, next, ks, ls);
            }
        }
    } else { reveal(call); }
}

// ------------------------------------------------------------------ returns

/// The result, of classes `k`, goes where the caller wants it with classes `k2`: the same, or in a declassifier any its bytes have.
pub open spec fn ret_by(dc: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, k: Seq<Cb>, k2: Seq<Cb>) -> bool {
    loc_pl(b, mem, fr, 0) matches Ok(p0) ==> {
        &&& get_to(m, lm, mem, p0, k)
        &&& k2 == k || dc.contains(fr.inst) && (get(m, e, mem, p0) matches Ok(v) ==> lo(k2, v.bs, v.bs))
        &&& fr.dest matches Some(d) ==> d.ty == b.locals@[0].ty ==> store_to(lm, kill_all(mem, fr.locs, fr.locs.len()), d.p, k2)
    }
}

/// `ret` once the result is read.
pub open spec fn back(m: MirCrate, e: EEnv, c: Cfg, b: Body, m1: Mem, fr: EFr, x: Seq<AB>) -> St {
    if c.stk.len() == 1 { St::Halt(EOut::Ret(x, m1, c.io)) } else {
        let m2 = match fr.dest { Some(d) => if d.ty != b.locals@[0].ty { Err(Er::Ub(Uk::Abi)) } else { set(m, e, m1, d, x) }, None => Ok(m1) };
        match (m2, fr.next) {
            (Ok(m2), Some(k)) => {
                let stk = c.stk.drop_last();
                St::Go(Cfg { mem: m2, stk: stk.update(stk.len() - 1, EFr { bb: k, ..stk.last() }), io: c.io })
            },
            (Err(r), _) => stop(c, r),
            (_, None) => stop(c, Er::Ub(Uk::Unreachable)),
        }
    }
}

pub proof fn lemma_open_ret(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr)
    requires
        !e.strict,
    ensures
        ret(m, e, c, b, mem, fr) == match loc_pl(b, mem, fr, 0) {
            Ok(p0) => match get(m, e, mem, p0) { Ok(v) => back(m, e, c, b, kill_all(mem, fr.locs, fr.locs.len()), fr, v.bs), Err(r) => stop(c, r) },
            Err(r) => stop(c, r),
        },
{
    hide(get);
    hide(set);
    hide(loc_pl);
    hide(kill_all);
    hide(muts_ok);
}

pub proof fn lemma_ret(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, c: Cfg, d: Cfg, b: Body, a: Mem, a2: Mem, fr: EFr)
    requires
        ee(e, f),
        c.stk == d.stk,
        ioq(se, c.io, d.io),
        ml(lm, a, a2),
        exists|k: Seq<Cb>, k2: Seq<Cb>| #[trigger] ret_by(dc, m, e, lm, b, a, fr, k, k2),
        freed(dc, m, e, b, a, fr, TerminatorKind::Return) == freed(dc, m, f, b, a2, fr, TerminatorKind::Return),
    ensures
        sr(se, lm, ret(m, e, c, b, a, fr), ret(m, f, d, b, a2, fr)),
{
    hide(ret);
    hide(get);
    hide(set);
    hide(get_to);
    hide(store_to);
    hide(kill_all);
    hide(ml);
    hide(ioq);
    hide(loc_pl);
    let (k, k2) = choose|k: Seq<Cb>, k2: Seq<Cb>| #[trigger] ret_by(dc, m, e, lm, b, a, fr, k, k2);
    lemma_open_ret(m, e, c, b, a, fr);
    lemma_open_ret(m, f, d, b, a2, fr);
    lemma_loc_pl(lm, a, a2, b, fr, 0);
    if let Ok(p0) = loc_pl(b, a, fr, 0) {
        lemma_get_to(m, e, f, lm, a, a2, p0, k);
        lemma_kill_all(lm, a, a2, fr.locs, fr.locs.len());
        let (m1, n1) = (kill_all(a, fr.locs, fr.locs.len()), kill_all(a2, fr.locs, fr.locs.len()));
        if let (Ok(u), Ok(v)) = (get(m, e, a, p0), get(m, f, a2, p0)) { if let Some(q) = fr.dest { if q.ty == b.locals@[0].ty { lemma_store_to(m, e, f, lm, m1, n1, q, k2, u.bs, v.bs); } } }
    }
}

// ------------------------------------------------------------------ drops

/// A call on arguments that are the same in both runs.
pub open spec fn call_pub_to(se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, mem: Mem, io: Io, t: Tgt, k: nat, l2: Lm) -> bool {
    exists|ks: Seq<Seq<Cb>>| #[trigger] vls(ks, t.vs, t.vs) && call_to(se, m, e, lm, mem, io, t, None, Some(k), ks, l2)
}

/// What a drop calls, if anything.
pub open spec fn glue(m: MirCrate, e: EEnv, mem: Mem, pl: Pl) -> Result<Option<Tgt>, Er> {
    if rigid(m, pl.ty) matches Some(RigidTy::Dynamic(_, _)) {
        match pl.meta {
            Some(vt) => match vt_word(mem, vt, 0) {
                Ok(f) => if f.addr == 0 { Ok(None) } else { match fun_at(m, e, f) { Ok(j) => Ok(Some(Tgt { j, vs: seq![EV { ty: pl.ty, bs: enc_pv(pl.p) }], g: None })), Err(r) => Err(r) } },
                Err(r) => Err(r),
            },
            None => Err(Er::Unsup),
        }
    } else {
        match drop_row(m, pl.ty) {
            Some(d) => if d.empty { Ok(None) } else {
                match inst_idx(m, d.glue) {
                    Some(j) => Ok(Some(Tgt { j, vs: seq![EV { ty: pl.ty, bs: match pl.meta { Some(d) => enc_pv(pl.p) + enc_pv(d), None => enc_pv(pl.p) } }], g: None })),
                    None => Err(Er::Unsup),
                }
            },
            None => Err(Er::Unsup),
        }
    }
}

pub proof fn lemma_open_drop(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, pl: Pl, k: nat)
    ensures
        drop(m, e, c, mem, fr, pl, k) == match glue(m, e, mem, pl) { Ok(None) => at(c, mem, fr, k), Ok(Some(t)) => call(m, e, c, mem, fr, t, None, Some(k)), Err(r) => stop(c, r) },
{
    hide(call);
    hide(vt_word);
    hide(fun_at);
}

/// **The rule of a drop**: a trait object's vtable is public.
pub open spec fn drop_to(se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, mem: Mem, io: Io, pl: Pl, k: nat, l2: Lm) -> bool {
    &&& rigid(m, pl.ty) matches Some(RigidTy::Dynamic(_, _)) ==> (pl.meta matches Some(vt) ==> vt_pub(lm, mem, vt, 0))
    &&& match glue(m, e, mem, pl) { Ok(Some(t)) => call_pub_to(se, m, e, lm, mem, io, t, k, l2), _ => l2 == lm }
}

pub proof fn lemma_drop(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, l2: Lm, c: Cfg, d: Cfg, a: Mem, b: Mem, fr: EFr, pl: Pl, k: nat)
    requires
        ef(se, e, f),
        c.stk == d.stk,
        ioq(se, c.io, d.io),
        ml(lm, a, b),
        drop_to(se, m, e, lm, a, c.io, pl, k, l2),
    ensures
        sr(se, l2, drop(m, e, c, a, fr, pl, k), drop(m, f, d, b, fr, pl, k)),
{
    hide(drop);
    hide(call);
    hide(call_to);
    hide(vls);
    hide(ml);
    hide(ioq);
    hide(vt_word);
    lemma_open_drop(m, e, c, a, fr, pl, k);
    lemma_open_drop(m, f, d, b, fr, pl, k);
    if rigid(m, pl.ty) matches Some(RigidTy::Dynamic(_, _)) { if let Some(vt) = pl.meta { lemma_vt_word(lm, a, b, vt, 0); } }
    if let Ok(Some(t)) = glue(m, e, a, pl) {
        let ks = choose|ks: Seq<Seq<Cb>>| #[trigger] vls(ks, t.vs, t.vs) && call_to(se, m, e, lm, a, c.io, t, None, Some(k), ks, l2);
        lemma_call(se, m, e, f, lm, l2, c, d, a, b, fr, t, t, None, Some(k), ks);
    }
}

// ------------------------------------------------------------------ terminators

pub open spec fn next_of(t: Option<BasicBlockIdx>) -> Option<nat> { match t { Some(k) => Some(k as nat), None => None } }

/// What a call evaluates: the callee, its arguments, where the result goes.
pub open spec fn callee(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, func: Operand, args: Seq<Operand>, dest: Place) -> Result<(Tgt, Pl), Er> {
    match (oper(m, e, b, mem, fr, func), opers(m, e, b, mem, fr, args, args.len()), place(m, e, b, mem, fr, dest)) {
        (Ok(f), Ok(vs), Ok(d)) => match target_of(m, e, mem, f, vs) { Ok(g) => Ok((g, d)), Err(r) => Err(r) },
        (Err(r), _, _) => Err(r),
        (_, Err(r), _) => Err(r),
        (_, _, Err(r)) => Err(r),
    }
}

/// `callee`'s rule, with the classes of the callee, the arguments, and the arguments as the callee takes them.
pub open spec fn callee_by(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, func: Operand, args: Seq<Operand>, dest: Place, kf: Seq<Cb>, ks: Seq<Seq<Cb>>, kt: Seq<Seq<Cb>>) -> bool {
    &&& oper_to(m, e, lm, b, mem, fr, func, kf)
    &&& opers_to(m, e, lm, b, mem, fr, args, ks)
    &&& place_pub(m, e, lm, b, mem, fr, dest)
    &&& match (oper(m, e, b, mem, fr, func), opers(m, e, b, mem, fr, args, args.len()), place(m, e, b, mem, fr, dest)) {
        (Ok(f), Ok(vs), Ok(_)) => target_to(m, lm, mem, f, vs, kf, ks, target_of(m, e, mem, f, vs), kt),
        _ => true,
    }
}

pub proof fn lemma_callee(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, func: Operand, args: Seq<Operand>, dest: Place, kf: Seq<Cb>, ks: Seq<Seq<Cb>>, kt: Seq<Seq<Cb>>)
    requires
        ml(lm, a, c),
        ee(e, f),
        callee_by(m, e, lm, b, a, fr, func, args, dest, kf, ks, kt),
    ensures
        match (callee(m, e, b, a, fr, func, args, dest), callee(m, f, b, c, fr, func, args, dest)) {
            (Ok((g, p)), Ok((h, q))) => p == q && g.j == h.j && g.g == h.g && vls(kt, g.vs, h.vs),
            (r, s) => ub(r) || ub(s) || (r is Err && s is Err && r->Err_0 == s->Err_0),
        },
{
    hide(oper);
    hide(oper_to);
    hide(opers);
    hide(place);
    hide(place_pub);
    hide(target_of);
    hide(target_to);
    hide(vls);
    hide(ml);
    hide(lo);
    lemma_oper(m, e, f, lm, b, a, c, fr, func, kf);
    lemma_opers(m, e, f, lm, b, a, c, fr, args, ks, args.len());
    assert(ks.take(args.len() as int) =~= ks);
    lemma_place(m, e, f, lm, b, a, c, fr, dest);
    if let (Ok(u), Ok(v), Ok(us), Ok(vs)) = (oper(m, e, b, a, fr, func), oper(m, f, b, c, fr, func), opers(m, e, b, a, fr, args, args.len()), opers(m, f, b, c, fr, args, args.len())) {
        if place(m, e, b, a, fr, dest) is Ok { lemma_target_of(m, e, f, lm, a, c, u, v, us, vs, kf, ks, kt); }
    }
}

/// **The rule of a call terminator.**
pub open spec fn tcall_to(se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, io: Io, b: Body, mem: Mem, fr: EFr, func: Operand, args: Seq<Operand>, dest: Place, next: Option<nat>, l2: Lm) -> bool {
    exists|kf: Seq<Cb>, ks: Seq<Seq<Cb>>, kt: Seq<Seq<Cb>>| {
        &&& #[trigger] callee_by(m, e, lm, b, mem, fr, func, args, dest, kf, ks, kt)
        &&& callee(m, e, b, mem, fr, func, args, dest) matches Ok((g, d)) ==> call_to(se, m, e, lm, mem, io, g, Some(d), next, kt, l2)
    }
}

/// `term` at a call.
pub open spec fn tcall(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, func: Operand, args: Seq<Operand>, dest: Place, next: Option<nat>) -> St {
    match callee(m, e, b, mem, fr, func, args, dest) { Ok((g, d)) => call(m, e, c, mem, fr, g, Some(d), next), Err(r) => stop(c, r) }
}

proof fn lemma_tcall(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, l2: Lm, c: Cfg, d: Cfg, b: Body, a: Mem, a2: Mem, fr: EFr, func: Operand, args: Seq<Operand>, dest: Place, next: Option<nat>)
    requires
        ef(se, e, f),
        c.stk == d.stk,
        ioq(se, c.io, d.io),
        ml(lm, a, a2),
        tcall_to(se, m, e, lm, c.io, b, a, fr, func, args, dest, next, l2),
    ensures
        sr(se, l2, tcall(m, e, c, b, a, fr, func, args, dest, next), tcall(m, f, d, b, a2, fr, func, args, dest, next)),
{
    hide(callee);
    hide(callee_by);
    hide(call);
    hide(call_to);
    hide(vls);
    hide(ml);
    hide(ioq);
    let (kf, ks, kt) = choose|kf: Seq<Cb>, ks: Seq<Seq<Cb>>, kt: Seq<Seq<Cb>>| {
        &&& #[trigger] callee_by(m, e, lm, b, a, fr, func, args, dest, kf, ks, kt)
        &&& callee(m, e, b, a, fr, func, args, dest) matches Ok((g, d)) ==> call_to(se, m, e, lm, a, c.io, g, Some(d), next, kt, l2)
    };
    lemma_callee(m, e, f, lm, b, a, a2, fr, func, args, dest, kf, ks, kt);
    if let (Ok((g, p)), Ok((h, _))) = (callee(m, e, b, a, fr, func, args, dest), callee(m, f, b, a2, fr, func, args, dest)) {
        lemma_call(se, m, e, f, lm, l2, c, d, a, a2, fr, g, h, Some(p), next, kt);
    }
}

/// **The rule of a terminator**, from classes `lm` to `l2`: what decides a branch is public.
pub open spec fn term_to(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, io: Io, b: Body, mem: Mem, fr: EFr, t: TerminatorKind, l2: Lm) -> bool {
    match t {
        TerminatorKind::SwitchInt { discr, .. } => l2 == lm && op_pub(m, e, lm, b, mem, fr, discr),
        TerminatorKind::Assert { cond, .. } => l2 == lm && op_pub(m, e, lm, b, mem, fr, cond),
        TerminatorKind::Return => l2 == lm && exists|k: Seq<Cb>, k2: Seq<Cb>| #[trigger] ret_by(dc, m, e, lm, b, mem, fr, k, k2),
        TerminatorKind::Drop { place: p, target, .. } => place_pub(m, e, lm, b, mem, fr, p) && match place(m, e, b, mem, fr, p) { Ok(pl) => drop_to(se, m, e, lm, mem, io, pl, target as nat, l2), Err(_) => l2 == lm },
        TerminatorKind::Call { func, args, destination, target, .. } => tcall_to(se, m, e, lm, io, b, mem, fr, func, args@, destination, next_of(target), l2),
        _ => l2 == lm,
    }
}

/// `term` at a drop.
pub proof fn lemma_open_dr(m: MirCrate, e: EEnv, cf: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind)
    ensures
        t matches TerminatorKind::Drop { place: p, target, .. } ==> term(m, e, cf, b, mem, fr, t) == match place(m, e, b, mem, fr, p) { Ok(pl) => drop(m, e, cf, mem, fr, pl, target as nat), Err(r) => stop(cf, r) },
{
    hide(oper);
    hide(opers);
    hide(place);
    hide(target_of);
    hide(call);
    hide(ret);
    hide(drop);
}

pub proof fn lemma_open_tcall(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind)
    requires
        t is Call,
    ensures
        t matches TerminatorKind::Call { func, args, destination, target, .. } ==> term(m, e, c, b, mem, fr, t) == tcall(m, e, c, b, mem, fr, func, args@, destination, next_of(target)),
{
    hide(oper);
    hide(opers);
    hide(place);
    hide(target_of);
    hide(call);
    hide(ret);
    hide(drop);
}

proof fn lemma_term_rest(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, l2: Lm, c: Cfg, d: Cfg, b: Body, a: Mem, a2: Mem, fr: EFr, t: TerminatorKind)
    requires
        ef(se, e, f),
        c.stk == d.stk,
        ioq(se, c.io, d.io),
        ml(lm, a, a2),
        term_to(dc, se, m, e, lm, c.io, b, a, fr, t, l2),
        freed(dc, m, e, b, a, fr, t) == freed(dc, m, f, b, a2, fr, t),
        !(t is Call),
    ensures
        sr(se, l2, term(m, e, c, b, a, fr, t), term(m, f, d, b, a2, fr, t)),
{
    hide(oper);
    hide(op_pub);
    hide(opers);
    hide(place);
    hide(place_pub);
    hide(target_of);
    hide(call);
    hide(ret);
    hide(ret_by);
    hide(freed);
    hide(drop);
    hide(drop_to);
    hide(tcall_to);
    hide(ml);
    hide(ioq);
    match t {
        TerminatorKind::SwitchInt { discr, .. } => lemma_op_pub(m, e, f, lm, b, a, a2, fr, discr),
        TerminatorKind::Assert { cond, .. } => lemma_op_pub(m, e, f, lm, b, a, a2, fr, cond),
        TerminatorKind::Return => lemma_ret(dc, se, m, e, f, lm, c, d, b, a, a2, fr),
        TerminatorKind::Drop { place: p, target, .. } => {
            lemma_place(m, e, f, lm, b, a, a2, fr, p);
            if let Ok(pl) = place(m, e, b, a, fr, p) { lemma_drop(se, m, e, f, lm, l2, c, d, a, a2, fr, pl, target as nat); }
        },
        _ => {},
    }
}

pub proof fn lemma_term(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, l2: Lm, c: Cfg, d: Cfg, b: Body, a: Mem, a2: Mem, fr: EFr, t: TerminatorKind)
    requires
        ef(se, e, f),
        c.stk == d.stk,
        ioq(se, c.io, d.io),
        ml(lm, a, a2),
        term_to(dc, se, m, e, lm, c.io, b, a, fr, t, l2),
        freed(dc, m, e, b, a, fr, t) == freed(dc, m, f, b, a2, fr, t),
    ensures
        sr(se, l2, term(m, e, c, b, a, fr, t), term(m, f, d, b, a2, fr, t)),
{
    hide(term);
    hide(tcall);
    if let TerminatorKind::Call { func, args, destination, target, .. } = t {
        lemma_open_tcall(m, e, c, b, a, fr, t);
        lemma_open_tcall(m, f, d, b, a2, fr, t);
        lemma_tcall(se, m, e, f, lm, l2, c, d, b, a, a2, fr, func, args@, destination, next_of(target));
    } else { lemma_term_rest(dc, se, m, e, f, lm, l2, c, d, b, a, a2, fr, t); }
}

// ------------------------------------------------------------------ steps and runs

/// The rule of block `k` of `b`: classes `ls` around its statements, `l2` after its terminator.
pub open spec fn block_by(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, c: Cfg, b: Body, k: BasicBlock, lm: Lm, ls: Seq<Lm>, l2: Lm) -> bool {
    let (ss, fr) = (k.statements@, c.stk.last());
    &&& ls.len() == ss.len() + 1 && ls[0] == lm && stmts_to(m, e, b, c.mem, fr, ss, ls, ss.len())
    &&& stmts(m, e, b, c.mem, fr, ss, ss.len()) matches Ok((m1, f1)) ==> term_to(dc, se, m, e, ls.last(), c.io, b, m1, f1, k.terminator.kind, l2)
}

/// **The rule of a step**, from classes `lm` to `l2`: a predicate on one run.
pub open spec fn step_to(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, c: Cfg, lm: Lm, l2: Lm) -> bool {
    c.stk.len() > 0 && c.stk.last().inst < m.insts@.len() ==> (m.insts@[c.stk.last().inst as int].body matches Some(b)
        ==> (c.stk.last().bb < b.blocks@.len() ==> exists|ls: Seq<Lm>| #[trigger] block_by(dc, se, m, e, c, b, b.blocks@[c.stk.last().bb as int], lm, ls, l2)))
}

/// **A step in two runs.**
pub proof fn lemma_step(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, l2: Lm, c: Cfg, d: Cfg)
    requires
        ef(se, e, f),
        cr(se, lm, c, d),
        step_to(dc, se, m, e, c, lm, l2),
        step_sh(dc, m, e, c).free == step_sh(dc, m, f, d).free,
    ensures
        sr(se, l2, step(m, e, c), step(m, f, d)),
{
    hide(stmts);
    hide(stmts_to);
    hide(term);
    hide(term_to);
    hide(freed);
    hide(stmts_ob);
    hide(term_ob);
    hide(ml);
    hide(ioq);
    if c.stk.len() > 0 && c.stk.last().inst < m.insts@.len() {
        let fr = c.stk.last();
        if let Some(b) = m.insts@[fr.inst as int].body {
            if fr.bb < b.blocks@.len() {
                let k = b.blocks@[fr.bb as int];
                let ss = k.statements@;
                let ls = choose|ls: Seq<Lm>| #[trigger] block_by(dc, se, m, e, c, b, k, lm, ls, l2);
                lemma_stmts(m, e, f, b, c.mem, d.mem, fr, ss, ls, ss.len());
                if let (Ok((a, f1)), Ok((a2, _))) = (stmts(m, e, b, c.mem, fr, ss, ss.len()), stmts(m, f, b, d.mem, fr, ss, ss.len())) {
                    lemma_term(dc, se, m, e, f, ls.last(), l2, c, d, b, a, a2, f1, k.terminator.kind);
                }
            }
        }
    }
}

/// `n` steps from `c` meet the rules, from classes `lm`.
pub open spec fn run_to(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, c: Cfg, lm: Lm, n: nat) -> bool
    decreases n,
{
    n > 0 ==> exists|l2: Lm| #[trigger] step_to(dc, se, m, e, c, lm, l2) && (step(m, e, c) matches St::Go(c1) ==> run_to(dc, se, m, e, c1, l2, (n - 1) as nat))
}

} // verus!
