//! **Two runs' calls, returns and drops.**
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
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ configurations

/// Two configurations: the same frames, memories alike at `lm`, histories alike but for what `se` delivered.
pub open spec fn cr(se: Set<nat>, lm: Lm, c: Cfg, d: Cfg) -> bool { c.stk == d.stk && ml(lm, c.mem, d.mem) && ioq(se, c.io, d.io) }

pub open spec fn undef(s: St) -> bool { s matches St::Halt(EOut::Stop(Er::Ub(_), _)) }

/// Two ends of a run.
pub open spec fn er(se: Set<nat>, o: EOut, p: EOut) -> bool {
    match (o, p) {
        (EOut::Exit(i), EOut::Exit(j)) => ioq(se, i, j),
        (EOut::Fuel(i), EOut::Fuel(j)) => ioq(se, i, j),
        (EOut::Ret(_, _, i), EOut::Ret(_, _, j)) => ioq(se, i, j),
        (EOut::Stop(r, i), EOut::Stop(q, j)) => r == q && ioq(se, i, j),
        _ => false,
    }
}

/// Two results of a step, unless one run is undefined.
pub open spec fn sr(se: Set<nat>, lm: Lm, s: St, t: St) -> bool {
    undef(s) || undef(t) || match (s, t) { (St::Go(c), St::Go(d)) => cr(se, lm, c, d), (St::Halt(o), St::Halt(p)) => er(se, o, p), _ => false }
}

// ------------------------------------------------------------------ what a call names

/// The classes of the fields of the tuple `v`, of classes `k`.
pub open spec fn fields_cl(m: MirCrate, v: EV, k: Seq<Cb>) -> Seq<Seq<Cb>> {
    match (rigid(m, v.ty), layout(m, v.ty)) {
        (Some(RigidTy::Tuple(ts)), Some(l)) => match offs_of(l.fields) {
            Some(os) => Seq::new(ts@.len(), |i: int| cpart(k, off_at(os, i as nat)->Some_0, szal(m, ts@[i])->Some_0.0)),
            None => seq![],
        },
        _ => seq![],
    }
}

/// Every field of the tuple `v` is inside its bytes.
pub open spec fn fields_in(m: MirCrate, v: EV) -> bool {
    match (rigid(m, v.ty), layout(m, v.ty)) {
        (Some(RigidTy::Tuple(ts)), Some(l)) => offs_of(l.fields) matches Some(os) ==> forall|i: int| 0 <= i < ts@.len() ==> (szal(m, #[trigger] ts@[i]) matches Some((z, _)) ==> (off_at(os, i as nat) matches Some(o) ==> o + z <= v.bs.len())),
        _ => true,
    }
}

pub proof fn lemma_untuple(m: MirCrate, u: EV, v: EV, k: Seq<Cb>)
    requires
        u.ty == v.ty,
        lo(k, u.bs, v.bs),
        fields_in(m, u),
    ensures
        rvs(fields_cl(m, u, k), untuple(m, u), untuple(m, v)),
{
    if let (Some(RigidTy::Tuple(ts)), Some(l)) = (rigid(m, u.ty), layout(m, u.ty)) {
        if let Some(os) = offs_of(l.fields) {
            if let (Ok(x), Ok(y)) = (untuple(m, u), untuple(m, v)) {
                assert forall|i: int| 0 <= i < x.len() implies (#[trigger] x[i]).ty == y[i].ty && lo(fields_cl(m, u, k)[i], x[i].bs, y[i].bs) by {
                    assert(szal(m, ts@[i]) is Some && off_at(os, i as nat) is Some);
                    lemma_lo_part(k, u.bs, v.bs, off_at(os, i as nat)->Some_0, szal(m, ts@[i])->Some_0.0);
                }
            }
        }
    }
}

/// The arguments as `x` takes them, before the vtable is read.
pub open spec fn flat_of(m: MirCrate, x: Inst, vs: Seq<EV>) -> Result<Seq<EV>, Er> {
    if !rust_call(x) { Ok(vs) } else if vs.len() == 0 { Err(Er::Unsup) } else { match untuple(m, vs.last()) { Ok(r) => Ok(vs.drop_last() + r), Err(r) => Err(r) } }
}

pub open spec fn flat_cl(m: MirCrate, x: Inst, vs: Seq<EV>, ks: Seq<Seq<Cb>>) -> Seq<Seq<Cb>> { if !rust_call(x) { ks } else { ks.drop_last() + fields_cl(m, vs.last(), ks.last()) } }

pub proof fn lemma_flat(m: MirCrate, x: Inst, us: Seq<EV>, vs: Seq<EV>, ks: Seq<Seq<Cb>>)
    requires
        vls(ks, us, vs),
        rust_call(x) && us.len() > 0 ==> fields_in(m, us.last()),
    ensures
        rvs(flat_cl(m, x, us, ks), flat_of(m, x, us), flat_of(m, x, vs)),
{
    hide(untuple);
    hide(fields_cl);
    hide(fields_in);
    if rust_call(x) && us.len() > 0 {
        let n = us.len() - 1;
        assert(us[n].ty == vs[n].ty && lo(ks[n], us[n].bs, vs[n].bs));
        lemma_untuple(m, us.last(), vs.last(), ks.last());
        if let (Ok(a), Ok(c)) = (untuple(m, us.last()), untuple(m, vs.last())) {
            let (p, q, k) = (us.drop_last() + a, vs.drop_last() + c, flat_cl(m, x, us, ks));
            assert forall|i: int| 0 <= i < k.len() implies (#[trigger] p[i]).ty == q[i].ty && lo(k[i], p[i].bs, q[i].bs) by {
                if i < n { assert(us[i].ty == vs[i].ty); } else { assert(a[i - n].ty == c[i - n].ty); }
            }
        }
    }
}

/// The method slot of a virtual call is read from a public vtable, through a public pointer.
pub open spec fn virt_pub(lm: Lm, mem: Mem, idx: nat, vs: Seq<EV>, ks: Seq<Seq<Cb>>) -> bool {
    vs.len() > 0 ==> pb(ks[0]) && (split_ptr(vs[0].bs) matches Ok((_, Some(vt))) ==> vt_pub(lm, mem, vt, idx))
}

/// The classes of the arguments a virtual call passes on.
pub open spec fn virt_cl(ks: Seq<Seq<Cb>>) -> Seq<Seq<Cb>> { ks.update(0, cpart(ks[0], 0, 8)) }

pub proof fn lemma_devirt(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, idx: nat, us: Seq<EV>, vs: Seq<EV>, ks: Seq<Seq<Cb>>)
    requires
        ml(lm, a, c),
        ee(e, f),
        vls(ks, us, vs),
        virt_pub(lm, a, idx, us, ks),
    ensures
        match (devirt(m, e, a, idx, us), devirt(m, f, c, idx, vs)) {
            (Ok((i, x)), Ok((j, y))) => i == j && vls(virt_cl(ks), x, y),
            (r, s) => ub(r) || ub(s) || (r is Err && s is Err && r->Err_0 == s->Err_0),
        },
{
    hide(vt_word);
    if us.len() > 0 {
        assert(us[0].ty == vs[0].ty);
        lemma_lo_pub(ks[0], us[0].bs, vs[0].bs);
        if let Ok((_, Some(vt))) = split_ptr(us[0].bs) { lemma_vt_word(lm, a, c, vt, idx); }
        if let (Ok((_, x)), Ok((_, y))) = (devirt(m, e, a, idx, us), devirt(m, f, c, idx, vs)) {
            assert(us[0].bs.len() >= 8);
            lemma_lo_part(ks[0], us[0].bs, vs[0].bs, 0, 8);
            assert forall|i: int| 0 <= i < ks.len() implies (#[trigger] x[i]).ty == y[i].ty && lo(virt_cl(ks)[i], x[i].bs, y[i].bs) by { if i > 0 { assert(us[i].ty == vs[i].ty); } }
        }
    }
}

/// The callee of an item's type.
pub open spec fn item_of(m: MirCrate, t: Ty) -> Option<(nat, GenericArgs)> {
    match find(m.calls@, |r: Call| r.fn_ty == t) {
        Some(k) => match m.calls@[k as int].resolved {
            Some(id) => match inst_idx(m, id) { Some(j) => Some((j, m.calls@[k as int].args)), None => None },
            None => None,
        },
        None => None,
    }
}

pub open spec fn target_item(m: MirCrate, e: EEnv, mem: Mem, j: nat, g: GenericArgs, vs: Seq<EV>) -> Result<Tgt, Er> {
    let x = m.insts@[j as int];
    match (flat_of(m, x, vs), x.kind) {
        (Ok(f), InstanceKind::Virtual { idx }) => match devirt(m, e, mem, idx as nat, f) { Ok((i, f1)) => Ok(Tgt { j: i, vs: f1, g: Some(g) }), Err(r) => Err(r) },
        (Ok(f), _) => Ok(Tgt { j, vs: f, g: Some(g) }),
        (Err(r), _) => Err(r),
    }
}

pub open spec fn target_ptr(m: MirCrate, e: EEnv, func: EV, vs: Seq<EV>) -> Result<Tgt, Er> {
    match dec_pv(func.bs) {
        Some(p) => if find(m.calls@, |r: Call| r.fn_ty == func.ty) is Some { Err(Er::Unsup) } else { match fun_at(m, e, p) {
            Ok(j) => Ok(Tgt { j, vs: if rust_call(m.insts@[j as int]) { seq![EV { ty: func.ty, bs: seq![] }] + vs } else { vs }, g: None }),
            Err(r) => Err(r),
        } },
        None => Err(Er::Ub(Uk::Invalid)),
    }
}

pub proof fn lemma_open_target(m: MirCrate, e: EEnv, mem: Mem, func: EV, vs: Seq<EV>)
    ensures
        target_of(m, e, mem, func, vs) == match rigid(m, func.ty) {
            Some(RigidTy::FnDef(_, _)) => match item_of(m, func.ty) { Some((j, g)) => target_item(m, e, mem, j, g, vs), None => Err(Er::Unsup) },
            Some(RigidTy::FnPtr(_)) => target_ptr(m, e, func, vs),
            _ => Err(Er::Unsup),
        },
{
    hide(devirt);
    hide(untuple);
    hide(rust_call);
    hide(fun_at);
    hide(dec_pv);
}

/// **The rule of a callee**: a fn pointer and a vtable are public; `kt` are the classes of the arguments as the callee takes them.
pub open spec fn target_to(m: MirCrate, lm: Lm, mem: Mem, func: EV, vs: Seq<EV>, kf: Seq<Cb>, ks: Seq<Seq<Cb>>, r: Result<Tgt, Er>, kt: Seq<Seq<Cb>>) -> bool {
    match rigid(m, func.ty) {
        Some(RigidTy::FnDef(_, _)) => item_of(m, func.ty) matches Some((j, _)) ==> {
            let x = m.insts@[j as int];
            &&& rust_call(x) && vs.len() > 0 ==> fields_in(m, vs.last())
            &&& match x.kind {
                InstanceKind::Virtual { idx } => (flat_of(m, x, vs) matches Ok(f) ==> virt_pub(lm, mem, idx as nat, f, flat_cl(m, x, vs, ks))) && kt == virt_cl(flat_cl(m, x, vs, ks)),
                _ => kt == flat_cl(m, x, vs, ks),
            }
        },
        Some(RigidTy::FnPtr(_)) => pb(kf) && (r matches Ok(g) ==> kt == if rust_call(m.insts@[g.j as int]) { seq![Seq::<Cb>::empty()] + ks } else { ks }),
        _ => true,
    }
}

/// Two callees: one instance, and arguments of classes `kt`.
pub open spec fn tr(kt: Seq<Seq<Cb>>, r: Result<Tgt, Er>, s: Result<Tgt, Er>) -> bool {
    ub(r) || ub(s) || match (r, s) { (Ok(g), Ok(h)) => g.j == h.j && g.g == h.g && vls(kt, g.vs, h.vs), (Err(x), Err(y)) => x == y, _ => false }
}

proof fn lemma_target_item(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, j: nat, g: GenericArgs, us: Seq<EV>, vs: Seq<EV>, ks: Seq<Seq<Cb>>)
    requires
        ml(lm, a, c),
        ee(e, f),
        vls(ks, us, vs),
        rust_call(m.insts@[j as int]) && us.len() > 0 ==> fields_in(m, us.last()),
        m.insts@[j as int].kind matches InstanceKind::Virtual { idx } ==> (flat_of(m, m.insts@[j as int], us) matches Ok(x) ==> virt_pub(lm, a, idx as nat, x, flat_cl(m, m.insts@[j as int], us, ks))),
    ensures
        tr(match m.insts@[j as int].kind { InstanceKind::Virtual { .. } => virt_cl(flat_cl(m, m.insts@[j as int], us, ks)), _ => flat_cl(m, m.insts@[j as int], us, ks) },
            target_item(m, e, a, j, g, us), target_item(m, f, c, j, g, vs)),
{
    hide(devirt);
    hide(flat_of);
    hide(flat_cl);
    hide(virt_pub);
    hide(virt_cl);
    hide(rust_call);
    hide(vls);
    hide(ml);
    let x = m.insts@[j as int];
    lemma_flat(m, x, us, vs, ks);
    if let InstanceKind::Virtual { idx } = x.kind {
        if let (Ok(p), Ok(q)) = (flat_of(m, x, us), flat_of(m, x, vs)) { lemma_devirt(m, e, f, lm, a, c, idx as nat, p, q, flat_cl(m, x, us, ks)); }
    }
}

pub proof fn lemma_target_of(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, fu: EV, fv: EV, us: Seq<EV>, vs: Seq<EV>, kf: Seq<Cb>, ks: Seq<Seq<Cb>>, kt: Seq<Seq<Cb>>)
    requires
        ml(lm, a, c),
        ee(e, f),
        vls(ks, us, vs),
        fu.ty == fv.ty,
        lo(kf, fu.bs, fv.bs),
        target_to(m, lm, a, fu, us, kf, ks, target_of(m, e, a, fu, us), kt),
    ensures
        tr(kt, target_of(m, e, a, fu, us), target_of(m, f, c, fv, vs)),
{
    hide(target_of);
    hide(target_item);
    hide(item_of);
    hide(flat_of);
    hide(flat_cl);
    hide(virt_pub);
    hide(virt_cl);
    hide(rust_call);
    hide(fields_in);
    hide(ml);
    lemma_open_target(m, e, a, fu, us);
    lemma_open_target(m, f, c, fv, vs);
    match rigid(m, fu.ty) {
        Some(RigidTy::FnDef(_, _)) => { if let Some((j, g)) = item_of(m, fu.ty) { lemma_target_item(m, e, f, lm, a, c, j, g, us, vs, ks); } },
        Some(RigidTy::FnPtr(_)) => {
            lemma_lo_pub(kf, fu.bs, fv.bs);
            if let Ok(g) = target_ptr(m, e, fu, us) {
                if rust_call(m.insts@[g.j as int]) {
                    let z = EV { ty: fu.ty, bs: seq![] };
                    let (p, q) = (seq![z] + us, seq![z] + vs);
                    assert forall|i: int| 0 <= i < kt.len() implies (#[trigger] p[i]).ty == q[i].ty && lo(kt[i], p[i].bs, q[i].bs) by { if i > 0 { assert(us[i - 1].ty == vs[i - 1].ty); } }
                }
            }
        },
        _ => {},
    }
}

} // verus!
