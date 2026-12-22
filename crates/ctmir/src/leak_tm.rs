//! Labels of one run: the ends of blocks.
#[allow(unused_imports)]
use crate::leak_ca::*;
#[allow(unused_imports)]
use crate::leak_cm::*;
#[allow(unused_imports)]
use crate::leak_cp::*;
#[allow(unused_imports)]
use crate::leak_cr::*;
#[allow(unused_imports)]
use crate::leak_ct::*;
#[allow(unused_imports)]
use crate::leak_cv::*;
#[allow(unused_imports)]
use crate::leak_cw::*;
#[allow(unused_imports)]
use crate::leak_ev::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaves::store_to;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rval::*;
#[cfg(verus_keep_ghost)]
use crate::leak_stm::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{layout, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::leak_cc::*;
#[allow(unused_imports)]
use crate::leak_cs::*;
#[cfg(verus_keep_ghost)]
use crate::leak_call::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rv::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{is_mut_ref, offs_of};

#[cfg(verus_keep_ghost)]
use crate::leak_call::*;
#[allow(unused_imports)]
use crate::leak_cl::*;
#[allow(unused_imports)]
use crate::leak_cn::*;
#[allow(unused_imports)]
use crate::leak_wd::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rv::*;

#[cfg(verus_keep_ghost)]
use crate::leak_ck::*;
#[cfg(verus_keep_ghost)]
use crate::leak_step::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaves::*;
#[cfg(verus_keep_ghost)]
use crate::sem::inst_idx;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_keep::well;
#[allow(unused_imports)]
use crate::leak_we::*;

#[allow(unused_imports)]
use crate::leak_ci::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_sys::sys_leaf;

#[allow(unused_imports)]
use crate::leak_cj::*;
#[cfg(verus_keep_ghost)]
use crate::leak_term::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{closed, fn_ok, on, Wit, fp_ok, leaf_st, nd_ok, sig_st};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::{cl, minv, pok};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okr::vgs;
#[allow(unused_imports)]
use crate::leak_cu::*;
#[cfg(verus_keep_ghost)]
use crate::leak_ch::*;

#[allow(unused_imports)]
use crate::leak_cg::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{call_st, callee_st, flat_st};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_oks::cls as cls_w;

#[allow(unused_imports)]
use crate::leak_ce::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{oper_st, opers_st, place_st, rb, term_st};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::{lg, pg};
#[cfg(verus_keep_ghost)]
use crate::sem::drop_row;

#[allow(unused_imports)]
use crate::leak_rt::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{block_st, stmt_st};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_oks::{body_at, ci, fok, sk};

verus! {

// ------------------------------------------------------------------ call terminators

/// The arguments' types.
proof fn lemma_opers_ty(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, xs: Seq<Operand>, n: nat)
    requires
        here(c, rm, m, e, mem, fr, ls),
        atys(c, m, b, ls, xs) is Some,
        n <= xs.len(),
    ensures
        opers(m, e, b, mem, fr, xs, n) matches Ok(vs) ==> vs.len() == n && forall|i: int| 0 <= i < n ==> (#[trigger] vs[i]).ty == atys(c, m, b, ls, xs)->Some_0[i],
    decreases n,
{
    if n > 0 {
        lemma_opers_ty(c, rm, m, e, b, mem, fr, ls, xs, (n - 1) as nat);
        assert(aty(c, m, b, ls, xs[n - 1]) is Some);
        lemma_aty(c, rm, m, e, b, mem, fr, ls, xs[n - 1]);
    }
}

pub open spec fn qq(c: Cert, qs: Seq<nat>) -> Qi { qof(c, qs.last()) }

proof fn lemma_here(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr)
    requires
        mid(c, rm, m, w, src, dc, e, cf, mem, qs, fr),
    ensures
        here(c, rm, m, e, mem, fr, qq(c, qs).ls@),
        qq(c, qs).j == fr.inst,
        qs.last() < c.qs@.len(),
{
    let s = tp(cf, fr);
    assert(fq(c, rm, qs[qs.len() - 1], s[s.len() - 1]));
}

/// The callee of a call terminator, evaluated.
proof fn lemma_acallee(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, se: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, b: Body, s: Site, func: Operand, args: Seq<Operand>, dest: Place, next: Option<nat>, a: Ap, kf: Cs, ks: Seq<Cs>, ts: Seq<Ty>, f: EV, vs: Seq<EV>, d: Pl) -> (r: (Seq<Seq<Cb>>, Lm))
    requires
        mid(c, rm, m, w, src, dc, e, cf, mem, qs, fr),
        lg(m, b, mem, fr.locs),
        aop(c, m, b, qq(c, qs).ls@, func) == Some(kf),
        aops(c, m, b, qq(c, qs).ls@, args) == Some(ks),
        atys(c, m, b, qq(c, qs).ls@, args) == Some(ts),
        aplace(c, m, b, qq(c, qs).ls@, dest) == Some(a),
        aty(c, m, b, qq(c, qs).ls@, func) matches Some(t) && match rigid(m, t) {
            Some(RigidTy::FnDef(_, _)) => aitem(c, m, dc, qq(c, qs).hot, s, t, ts, ks, a.d, a.ty, next is Some),
            Some(RigidTy::FnPtr(_)) => pubw(kf) && aind(c, m, qq(c, qs).hot, ks, Some((a.d, a.ty))),
            _ => false,
        },
        match (oper_st(m, w, b, func), opers_st(m, w, b, args, args.len()), place_st(m, w, b, dest)) {
            (Some(f), Some(ts), Some(q)) => !q.meta && call_st(m, w, f, ts, q.ty, next is Some),
            _ => false,
        },
        oper(m, e, b, mem, fr, func) == Ok::<EV, Er>(f),
        opers(m, e, b, mem, fr, args, args.len()) == Ok::<Seq<EV>, Er>(vs),
        place(m, e, b, mem, fr, dest) == Ok::<Pl, Er>(d),
        sfct(se, cf.io, qq(c, qs).hot, tst(m, e, cf, mem, fr, f, vs, d, next)),
    ensures
        tboth(c, rm, m, dc, e, se, cf, mem, fr, f, vs, clss(kf), clsss(ks), d, next, r.0, r.1),
{
    let ls = qq(c, qs).ls@;
    lemma_here(c, rm, m, w, src, dc, e, cf, mem, qs, fr);
    lemma_aops(c, rm, m, e, b, mem, fr, ls, args);
    lemma_aplace(c, rm, m, e, b, mem, fr, ls, dest);
    lemma_aty(c, rm, m, e, b, mem, fr, ls, func);
    lemma_opers_ty(c, rm, m, e, b, mem, fr, ls, args, args.len());
    crate::sem_eff_oks::lemma_operands(m, w, e, b, mem, fr, func, args, dest);
    let t0 = opers_st(m, w, b, args, args.len())->Some_0;
    assert(ks.len() == args.len());
    assert(t0 =~= ts) by { assert forall|i: int| 0 <= i < vs.len() implies t0[i] == ts[i] by { assert(crate::sem_eff_okp::vg(m, w, vs[i], t0[i])); assert(vs[i].ty == ts[i]); } }
    assert(avs(c, rm, mem, ks, vs)) by { assert forall|i: int| 0 <= i < ks.len() implies pds_ok(c, #[trigger] ks[i]) by {} }
    if rigid(m, f.ty)->Some_0 is FnDef {
        lemma_aitem(c, rm, m, w, src, dc, e, se, cf, mem, qs, fr, s, f, clss(kf), ts, ks, vs, d, a.d, next)
    } else { lemma_aptrc(c, rm, m, w, src, dc, e, se, cf, mem, qs, fr, f, kf, ks, vs, d, a.d, next) }
}

/// The rule of a call terminator from its parts.
proof fn lemma_tcall_by(c: Cert, rm: Rm, m: MirCrate, dc: Set<nat>, e: EEnv, se: Set<nat>, cf: Cfg, mem: Mem, fr: EFr, b: Body, func: Operand, args: Seq<Operand>, dest: Place, next: Option<nat>, kf: Seq<Cb>, ks: Seq<Seq<Cb>>, kt: Seq<Seq<Cb>>, l2: Lm)
    requires
        oper_to(m, e, labs(c, rm, mem), b, mem, fr, func, kf),
        opers_to(m, e, labs(c, rm, mem), b, mem, fr, args, ks),
        place_pub(m, e, labs(c, rm, mem), b, mem, fr, dest),
        forall|x: Er| cgood(c, m, e, dc, #[trigger] stop(cf, x), labs(c, rm, mem)),
        match (oper(m, e, b, mem, fr, func), opers(m, e, b, mem, fr, args, args.len()), place(m, e, b, mem, fr, dest)) {
            (Ok(f), Ok(vs), Ok(d)) => tboth(c, rm, m, dc, e, se, cf, mem, fr, f, vs, kf, ks, d, next, kt, l2) && (target_of(m, e, mem, f, vs) is Err ==> l2 == labs(c, rm, mem)),
            _ => l2 == labs(c, rm, mem),
        },
    ensures
        tcall_to(se, m, e, labs(c, rm, mem), cf.io, b, mem, fr, func, args, dest, next, l2),
        cgood(c, m, e, dc, tcall(m, e, cf, b, mem, fr, func, args, dest, next), l2),
{
    assert(callee_by(m, e, labs(c, rm, mem), b, mem, fr, func, args, dest, kf, ks, kt));
}

/// What the closed set says of a call terminator.
pub open spec fn cst(m: MirCrate, w: Wit, b: Body, func: Operand, args: Seq<Operand>, dest: Place, some: bool) -> bool {
    match (oper_st(m, w, b, func), opers_st(m, w, b, args, args.len()), place_st(m, w, b, dest)) {
        (Some(f), Some(ts), Some(q)) => !q.meta && call_st(m, w, f, ts, q.ty, some),
        _ => false,
    }
}

/// What the certificate says of it.
pub open spec fn cce(c: Cert, m: MirCrate, dc: Set<nat>, q: Qi, b: Body, s: Site, func: Operand, args: Seq<Operand>, dest: Place, some: bool) -> bool {
    match (aop(c, m, b, q.ls@, func), aty(c, m, b, q.ls@, func), aops(c, m, b, q.ls@, args), atys(c, m, b, q.ls@, args), aplace(c, m, b, q.ls@, dest)) {
        (Some(kf), Some(f), Some(ks), Some(ts), Some(a)) => match rigid(m, f) {
            Some(RigidTy::FnDef(_, _)) => aitem(c, m, dc, q.hot, s, f, ts, ks, a.d, a.ty, some),
            Some(RigidTy::FnPtr(_)) => pubw(kf) && aind(c, m, q.hot, ks, Some((a.d, a.ty))),
            _ => false,
        },
        _ => false,
    }
}

/// **A call terminator.**
proof fn lemma_atcall(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, se: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, b: Body, s: Site, func: Operand, args: Seq<Operand>, dest: Place, next: Option<nat>) -> (l2: Lm)
    requires
        mid(c, rm, m, w, src, dc, e, cf, mem, qs, fr),
        lg(m, b, mem, fr.locs),
        cce(c, m, dc, qq(c, qs), b, s, func, args, dest, next is Some),
        cst(m, w, b, func, args, dest, next is Some),
        sfct(se, cf.io, qq(c, qs).hot, tcall(m, e, cf, b, mem, fr, func, args, dest, next)),
    ensures
        tcall_to(se, m, e, labs(c, rm, mem), cf.io, b, mem, fr, func, args, dest, next, l2),
        cgood(c, m, e, dc, tcall(m, e, cf, b, mem, fr, func, args, dest, next), l2),
{
    let (lm, ls) = (labs(c, rm, mem), qq(c, qs).ls@);
    lemma_stopped(c, m, e, dc, cf, lm);
    lemma_here(c, rm, m, w, src, dc, e, cf, mem, qs, fr);
    let (kf, ks, ts, a) = (aop(c, m, b, ls, func)->Some_0, aops(c, m, b, ls, args)->Some_0, atys(c, m, b, ls, args)->Some_0, aplace(c, m, b, ls, dest)->Some_0);
    lemma_aop(c, rm, m, e, b, mem, fr, ls, func);
    lemma_aops(c, rm, m, e, b, mem, fr, ls, args);
    lemma_aplace(c, rm, m, e, b, mem, fr, ls, dest);
    let (rf, rs, rd) = (oper(m, e, b, mem, fr, func), opers(m, e, b, mem, fr, args, args.len()), place(m, e, b, mem, fr, dest));
    let (kt, l2) = if rf is Ok && rs is Ok && rd is Ok {
        let r = lemma_acallee(c, rm, m, w, src, dc, e, se, cf, mem, qs, fr, b, s, func, args, dest, next, a, kf, ks, ts, rf->Ok_0, rs->Ok_0, rd->Ok_0);
        if target_of(m, e, mem, rf->Ok_0, rs->Ok_0) is Err { (r.0, lm) } else { r }
    } else { (clsss(ks), lm) };
    lemma_tcall_by(c, rm, m, dc, e, se, cf, mem, fr, b, func, args, dest, next, clss(kf), clsss(ks), kt, l2);
    l2
}

/// The next state is in this frame, or the run stops.
pub open spec fn stays(cf: Cfg, mem: Mem, fr: EFr, s: St) -> bool { (exists|k: nat| s == #[trigger] at(cf, mem, fr, k)) || exists|r: Er| s == #[trigger] stop(cf, r) }

proof fn lemma_stays(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, s: St)
    requires
        mid(c, rm, m, w, src, dc, e, cf, mem, qs, fr),
        stays(cf, mem, fr, s),
    ensures
        cgood(c, m, e, dc, s, labs(c, rm, mem)),
{
    lemma_stopped(c, m, e, dc, cf, labs(c, rm, mem));
    lemma_kpt_refl(c, rm, mem);
    if exists|k: nat| s == #[trigger] at(cf, mem, fr, k) {
        let k = choose|k: nat| s == #[trigger] at(cf, mem, fr, k);
        lemma_cat_ok(c, rm, m, e, dc, cf, mem, mem, cf.io, qs, fr, k);
        assert(cgo(c, rm, qs, m, e, dc, at(Cfg { io: cf.io, ..cf }, mem, fr, k), labs(c, rm, mem)));
    }
}

pub open spec fn plain_t(t: TerminatorKind) -> bool { !(t is Call || t is Drop || t is Return) }

/// A jump stays in its frame.
pub proof fn lemma_term_stays(m: MirCrate, e: EEnv, cf: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind)
    requires
        plain_t(t),
    ensures
        stays(cf, mem, fr, term(m, e, cf, b, mem, fr, t)),
{
    match t {
        TerminatorKind::Goto { target } => { assert(term(m, e, cf, b, mem, fr, t) == at(cf, mem, fr, target as nat)); },
        TerminatorKind::SwitchInt { discr, targets } => {
            match oper(m, e, b, mem, fr, discr) {
                Ok(v) => match int_val(v.bs) { Ok(x) => { assert(term(m, e, cf, b, mem, fr, t) == at(cf, mem, fr, pick(targets, x))); }, Err(r) => { assert(term(m, e, cf, b, mem, fr, t) == stop(cf, r)); } },
                Err(r) => { assert(term(m, e, cf, b, mem, fr, t) == stop(cf, r)); },
            }
        },
        TerminatorKind::Assert { cond, target, .. } => {
            match oper(m, e, b, mem, fr, cond) {
                Ok(v) => match int_val(v.bs) { Ok(x) => { assert(term(m, e, cf, b, mem, fr, t) == at(cf, mem, fr, target as nat) || term(m, e, cf, b, mem, fr, t) == stop(cf, Er::Panic)); }, Err(r) => { assert(term(m, e, cf, b, mem, fr, t) == stop(cf, r)); } },
                Err(r) => { assert(term(m, e, cf, b, mem, fr, t) == stop(cf, r)); },
            }
        },
        TerminatorKind::Unreachable => { assert(term(m, e, cf, b, mem, fr, t) == stop(cf, Er::Ub(Uk::Unreachable))); },
        TerminatorKind::Abort => { assert(term(m, e, cf, b, mem, fr, t) == stop(cf, Er::Panic)); },
        _ => { assert(term(m, e, cf, b, mem, fr, t) == stop(cf, Er::Unsup)); },
    }
}

/// The rule of a jump: what it branches on is public.
proof fn lemma_jump_to(c: Cert, rm: Rm, m: MirCrate, dc: Set<nat>, e: EEnv, se: Set<nat>, io: Io, mem: Mem, fr: EFr, b: Body, q: Qi, s: Site, t: TerminatorKind)
    requires
        plain_t(t),
        here(c, rm, m, e, mem, fr, q.ls@),
        aterm(c, m, dc, q, b, s, t),
    ensures
        term_to(dc, se, m, e, labs(c, rm, mem), io, b, mem, fr, t, labs(c, rm, mem)),
{
    match t {
        TerminatorKind::SwitchInt { discr, .. } => lemma_apub(c, rm, m, e, b, mem, fr, q.ls@, discr),
        TerminatorKind::Assert { cond, .. } => lemma_apub(c, rm, m, e, b, mem, fr, q.ls@, cond),
        _ => {},
    }
}

/// **A drop terminator.**
proof fn lemma_atdrop(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, se: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, b: Body, s: Site, p: Place, k: nat) -> (l2: Lm)
    requires
        mid(c, rm, m, w, src, dc, e, cf, mem, qs, fr),
        lg(m, b, mem, fr.locs),
        aplace(c, m, b, qq(c, qs).ls@, p) matches Some(a) && adrop(c, m, dc, qq(c, qs).hot, s, a),
        place_st(m, w, b, p) is Some,
    ensures
        place_pub(m, e, labs(c, rm, mem), b, mem, fr, p),
        match place(m, e, b, mem, fr, p) {
            Ok(pl) => drop_to(se, m, e, labs(c, rm, mem), mem, cf.io, pl, k, l2) && cgood(c, m, e, dc, drop(m, e, cf, mem, fr, pl, k), l2),
            Err(r) => l2 == labs(c, rm, mem),
        },
{
    let ls = qq(c, qs).ls@;
    lemma_here(c, rm, m, w, src, dc, e, cf, mem, qs, fr);
    lemma_aplace(c, rm, m, e, b, mem, fr, ls, p);
    if let Ok(pl) = place(m, e, b, mem, fr, p) {
        crate::sem_eff_okp::lemma_place(m, w, e, b, mem, fr, p);
        lemma_adrop(c, rm, m, w, src, dc, e, se, cf, mem, qs, fr, s, aplace(c, m, b, ls, p)->Some_0, pl, k)
    } else { labs(c, rm, mem) }
}

/// The rule of a drop terminator.
proof fn lemma_open_dt(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, io: Io, b: Body, mem: Mem, fr: EFr, t: TerminatorKind, l2: Lm)
    ensures
        t matches TerminatorKind::Drop { place: p, target, .. } ==> (place_pub(m, e, lm, b, mem, fr, p) && match place(m, e, b, mem, fr, p) { Ok(pl) => drop_to(se, m, e, lm, mem, io, pl, target as nat, l2), Err(_) => l2 == lm }) ==> term_to(dc, se, m, e, lm, io, b, mem, fr, t, l2),
{
}

/// At a return.
proof fn lemma_open_rt(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, cf: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind, l2: Lm)
    requires
        t is Return,
    ensures
        term(m, e, cf, b, mem, fr, t) == ret(m, e, cf, b, mem, fr),
        (l2 == lm && exists|k: Seq<Cb>, k2: Seq<Cb>| #[trigger] ret_by(dc, m, e, lm, b, mem, fr, k, k2)) ==> term_to(dc, se, m, e, lm, cf.io, b, mem, fr, t, l2),
{
}

/// At a call.
proof fn lemma_open_cl(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, cf: Cfg, b: Body, mem: Mem, fr: EFr, t: TerminatorKind, l2: Lm)
    ensures
        t matches TerminatorKind::Call { func, args, destination, target, .. } ==>
            term_to(dc, se, m, e, lm, cf.io, b, mem, fr, t, l2) == tcall_to(se, m, e, lm, cf.io, b, mem, fr, func, args@, destination, next_of(target), l2),
{
}

/// The two checks of a terminator, by kind.
proof fn lemma_kinds(c: Cert, m: MirCrate, w: Wit, dc: Set<nat>, q: Qi, b: Body, j: nat, s: Site, t: TerminatorKind)
    requires
        aterm(c, m, dc, q, b, s, t),
        term_st(m, w, b, j, t),
    ensures
        t matches TerminatorKind::Drop { place: p, .. } ==> place_st(m, w, b, p) is Some && (aplace(c, m, b, q.ls@, p) matches Some(a) && adrop(c, m, dc, q.hot, s, a)),
        t is Return ==> aret(c, m, dc, q) is Some,
        t matches TerminatorKind::Call { func, args, destination, target, .. } ==> cce(c, m, dc, q, b, s, func, args@, destination, next_of(target) is Some) && cst(m, w, b, func, args@, destination, next_of(target) is Some),
{

}

/// **A terminator.**
pub proof fn lemma_aterm(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, se: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, b: Body, s: Site, t: TerminatorKind) -> (l2: Lm)
    requires
        mid(c, rm, m, w, src, dc, e, cf, mem, qs, fr),
        lg(m, b, mem, fr.locs),
        m.insts@[fr.inst as int].body == Some(b),
        aterm(c, m, dc, qq(c, qs), b, s, t),
        term_st(m, w, b, fr.inst, t),
        sfct(se, cf.io, qq(c, qs).hot, term(m, e, cf, b, mem, fr, t)),
    ensures
        term_to(dc, se, m, e, labs(c, rm, mem), cf.io, b, mem, fr, t, l2),
        cgood(c, m, e, dc, term(m, e, cf, b, mem, fr, t), l2),
{
    let lm = labs(c, rm, mem);
    if plain_t(t) {
        lemma_here(c, rm, m, w, src, dc, e, cf, mem, qs, fr);
        lemma_jump_to(c, rm, m, dc, e, se, cf.io, mem, fr, b, qq(c, qs), s, t);
        lemma_term_stays(m, e, cf, b, mem, fr, t);
        lemma_stays(c, rm, m, w, src, dc, e, cf, mem, qs, fr, term(m, e, cf, b, mem, fr, t));
        lm
    } else {
        lemma_kinds(c, m, w, dc, qq(c, qs), b, fr.inst, s, t);
        lemma_stopped(c, m, e, dc, cf, lm);
        let l2 = match t {
            TerminatorKind::Return => { lemma_aret(c, rm, m, w, src, dc, e, cf, mem, qs, fr, b); lm },
            TerminatorKind::Drop { place: p, target, .. } => lemma_atdrop(c, rm, m, w, src, dc, e, se, cf, mem, qs, fr, b, s, p, target as nat),
            TerminatorKind::Call { func, args, destination, target, .. } => {
                lemma_open_tcall(m, e, cf, b, mem, fr, t);
                lemma_atcall(c, rm, m, w, src, dc, e, se, cf, mem, qs, fr, b, s, func, args@, destination, next_of(target))
            },
            _ => lm,
        };
        if t is Drop { lemma_open_dr(m, e, cf, b, mem, fr, t); lemma_open_dt(dc, se, m, e, lm, cf.io, b, mem, fr, t, l2); } else if t is Return { lemma_open_rt(dc, se, m, e, lm, cf, b, mem, fr, t, l2); } else { lemma_open_cl(dc, se, m, e, lm, cf, b, mem, fr, t, l2); }
        l2
    }
}

// ------------------------------------------------------------------ blocks

proof fn lemma_aft_trans(c: Cert, rm: Rm, rn: Rm, r2: Rm, m: MirCrate, e: EEnv, a: Mem, a1: Mem, a2: Mem, f1: EFr, f2: EFr, ls: Seq<usize>)
    requires
        aft(c, rm, rn, m, e, a, a1, f1, ls),
        aft(c, rn, r2, m, e, a1, a2, f2, ls),
    ensures
        aft(c, rm, r2, m, e, a, a2, f2, ls),
{
    assert(rm.is_prefix_of(r2)) by {
        assert forall|i: int| 0 <= i < rm.len() implies rm[i] == #[trigger] r2.subrange(0, rm.len() as int)[i] by {
            assert(rn.subrange(0, rm.len() as int)[i] == rm[i]);
            assert(r2.subrange(0, rn.len() as int)[i] == rn[i]);
        }
        assert(r2.subrange(0, rm.len() as int) =~= rm);
    }
}

proof fn lemma_aft_refl(c: Cert, rm: Rm, m: MirCrate, e: EEnv, a: Mem, fr: EFr, ls: Seq<usize>)
    requires
        here(c, rm, m, e, a, fr, ls),
    ensures
        aft(c, rm, rm, m, e, a, a, fr, ls),
{
    assert(rm.is_prefix_of(rm)) by { assert(rm.subrange(0, rm.len() as int) =~= rm); }
}

/// The rules of the first `n` statements and of one more.
proof fn lemma_sto_push(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ss: Seq<Statement>, l: Seq<Lm>, x: Lm, j: nat)
    requires
        stmts_to(m, e, b, mem, fr, ss, l, j),
        l.len() == j + 1,
        j < ss.len(),
        stmts(m, e, b, mem, fr, ss, j) matches Ok((a, g)) ==> stmt_to(m, e, l[j as int], b, a, g, ss[j as int].kind, x),
    ensures
        stmts_to(m, e, b, mem, fr, ss, l.push(x), j + 1),
{
    let out = l.push(x);
    assert forall|i: int| 0 <= i < j + 1 implies (stmts(m, e, b, mem, fr, ss, i as nat) matches Ok((a, g)) ==> stmt_to(m, e, out[i], b, a, g, (#[trigger] ss[i]).kind, out[i + 1])) by {
        if i < j { assert(out[i] == l[i] && out[i + 1] == l[i + 1]); }
    }
}

proof fn lemma_stmts1(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ss: Seq<Statement>, j: nat)
    ensures
        stmts(m, e, b, mem, fr, ss, 0) == Ok::<(Mem, EFr), Er>((mem, fr)),
        stmts(m, e, b, mem, fr, ss, j + 1) matches Ok(r) ==> (stmts(m, e, b, mem, fr, ss, j) matches Ok((a, g)) && stmt(m, e, b, a, g, ss[j as int].kind) == Ok::<(Mem, EFr), Er>(r)),
{
    hide(stmt);
}

/// The first `n` statements.
proof fn lemma_aseq(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, ss: Seq<Statement>, n: nat) -> (r: (Rm, Seq<Lm>))
    requires
        here(c, rm, m, e, mem, fr, ls),
        ls_ok(c, m, b, ls),
        forall|i: int| 0 <= i < ss.len() ==> astmt(c, m, b, ls, (#[trigger] ss[i]).kind),
        n <= ss.len(),
    ensures
        r.1.len() == n + 1,
        r.1[0] == labs(c, rm, mem),
        stmts_to(m, e, b, mem, fr, ss, r.1, n),
        stmts(m, e, b, mem, fr, ss, n) matches Ok((m1, f1)) ==> aft(c, rm, r.0, m, e, mem, m1, f1, ls) && r.1[n as int] == labs(c, r.0, m1) && samef(fr, f1),
    decreases n,
{
    if n == 0 {
        lemma_aft_refl(c, rm, m, e, mem, fr, ls);
        lemma_stmts1(m, e, b, mem, fr, ss, 0);
        assert(stmts_to(m, e, b, mem, fr, ss, seq![labs(c, rm, mem)], 0)) by { reveal(stmts_to); }
        (rm, seq![labs(c, rm, mem)])
    } else {
        let j = (n - 1) as nat;
        lemma_stmts1(m, e, b, mem, fr, ss, j);
        let (rn, l) = lemma_aseq(c, rm, m, e, b, mem, fr, ls, ss, j);
        if let Ok((m1, f1)) = stmts(m, e, b, mem, fr, ss, j) {
            let s = ss[j as int].kind;
            assert(astmt(c, m, b, ls, s));
            assert(here(c, rn, m, e, m1, f1, ls)) by { reveal(aft); }
            let l2 = lemma_astmt(c, rn, m, e, b, m1, f1, ls, s);
            let r2 = srm(b, ls, s, rn);
            lemma_sto_push(m, e, b, mem, fr, ss, l, l2, j);
            if let Ok((m2, f2)) = stmts(m, e, b, mem, fr, ss, n) { lemma_aft_trans(c, rm, rn, r2, m, e, mem, m1, m2, f1, f2, ls); }
            (r2, l.push(l2))
        } else {
            lemma_sto_push(m, e, b, mem, fr, ss, l, labs(c, rm, mem), j);
            (rn, l.push(labs(c, rm, mem)))
        }
    }
}

/// The same frame but for its locals' objects.
pub open spec fn samef(a: EFr, b: EFr) -> bool { b == (EFr { locs: b.locs, ..a }) }

// ------------------------------------------------------------------ steps

/// A run of the closed set.
pub open spec fn live_ok(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, qs: Seq<nat>, cf: Cfg) -> bool {
    rio(c, rm, m, e, dc, cf.mem, qs, cf.stk) && good(c, m, w, src, dc) && ci(m, w, cf.mem, cf.stk) && well(cf.mem)
}

/// Where a block's statements end, the run is still as the certificate says.
proof fn lemma_amid(c: Cert, rm: Rm, rn: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, qs: Seq<nat>, cf: Cfg, m1: Mem, f1: EFr)
    requires
        live_ok(c, rm, m, w, src, dc, e, qs, cf),
        aft(c, rm, rn, m, e, cf.mem, m1, f1, qq(c, qs).ls@),
        f1 == (EFr { locs: f1.locs, ..cf.stk.last() }),
        minv(m, w, m1),
        well(m1),
    ensures
        mid(c, rn, m, w, src, dc, e, cf, m1, qs, f1),
{
    let s = cf.stk;
    assert(fq(c, rm, qs[qs.len() - 1], s[s.len() - 1]));
    lemma_stko(c, rm, rn, m, dc, cf.mem, m1, qs, s, f1);
}

/// What both checks say of the block a run is at.
pub open spec fn at_blk(c: Cert, rm: Rm, m: MirCrate, w: Wit, dc: Set<nat>, e: EEnv, q: Qi, b: Body, k: BasicBlock, s: Site, mem: Mem, fr: EFr) -> bool {
    &&& fr.inst < m.insts@.len() && m.insts@[fr.inst as int].body == Some(b) && fr.bb < b.blocks@.len() && b.blocks@[fr.bb as int] == k
    &&& block_st(m, w, b, fr.inst, k) && sig_st(m, w, b)
    &&& ls_ok(c, m, b, q.ls@) && ablock(c, m, dc, q, b, s, k)
    &&& here(c, rm, m, e, mem, fr, q.ls@)
    &&& nd_ok(m, w) && minv(m, w, mem) && lg(m, b, mem, fr.locs)
}

proof fn lemma_at_blk(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, qs: Seq<nat>, cf: Cfg) -> (r: (Body, BasicBlock, Site))
    requires
        live_ok(c, rm, m, w, src, dc, e, qs, cf),
    ensures
        at_blk(c, rm, m, w, dc, e, qq(c, qs), r.0, r.1, r.2, cf.mem, cf.stk.last()),
{
    let (fr, q) = (cf.stk.last(), qq(c, qs));
    assert(fq(c, rm, qs[qs.len() - 1], cf.stk[cf.stk.len() - 1]));
    assert(fok(m, w, cf.mem, cf.stk[cf.stk.len() - 1]));
    assert(fn_ok(m, w, fr.inst));
    let b = body_at(m, fr.inst);
    assert(rb(w, fr.inst, fr.bb));
    assert(block_st(m, w, b, fr.inst, b.blocks@[fr.bb as int]));
    lemma_qls(c, m, w, src, dc, qs.last());
    assert(qi_ok(c, m, w, src, dc, c.qs@[qs.last() as int]));
    assert(ablock(c, m, dc, q, b, q.at@[fr.bb as int], b.blocks@[fr.bb as int]));
    (b, b.blocks@[fr.bb as int], q.at@[fr.bb as int])
}

/// `step` and its rule at a block.
proof fn lemma_open_step(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, cf: Cfg, b: Body, k: BasicBlock, lm: Lm, ls: Seq<Lm>, l2: Lm)
    requires
        cf.stk.len() > 0,
        cf.stk.last().inst < m.insts@.len(),
        m.insts@[cf.stk.last().inst as int].body == Some(b),
        cf.stk.last().bb < b.blocks@.len(),
        b.blocks@[cf.stk.last().bb as int] == k,
    ensures
        step(m, e, cf) == match stmts(m, e, b, cf.mem, cf.stk.last(), k.statements@, k.statements@.len()) { Ok((m1, f1)) => term(m, e, cf, b, m1, f1, k.terminator.kind), Err(r) => stop(cf, r) },
        block_by(dc, se, m, e, cf, b, k, lm, ls, l2) ==> step_to(dc, se, m, e, cf, lm, l2),
{
    hide(stmts);
    hide(term);
    hide(block_by);
}

/// Where the statements end: what holds of the memory and the frame.
proof fn lemma_send(c: Cert, rm: Rm, m: MirCrate, w: Wit, dc: Set<nat>, e: EEnv, q: Qi, b: Body, k: BasicBlock, s: Site, mem: Mem, fr: EFr) -> (r: (Rm, Seq<Lm>))
    requires
        at_blk(c, rm, m, w, dc, e, q, b, k, s, mem, fr),
        well(mem),
    ensures
        r.1.len() == k.statements@.len() + 1,
        r.1[0] == labs(c, rm, mem),
        stmts_to(m, e, b, mem, fr, k.statements@, r.1, k.statements@.len()),
        stmts(m, e, b, mem, fr, k.statements@, k.statements@.len()) matches Ok((m1, f1)) ==> {
            &&& aft(c, rm, r.0, m, e, mem, m1, f1, q.ls@) && r.1.last() == labs(c, r.0, m1) && samef(fr, f1)
            &&& minv(m, w, m1) && well(m1) && lg(m, b, m1, f1.locs)
        },
{
    let ss = k.statements@;
    let r = lemma_aseq(c, rm, m, e, b, mem, fr, q.ls@, ss, ss.len());
    lemma_send_m(m, w, e, b, mem, fr, ss);
    r
}

/// **A step.**
pub proof fn lemma_astep(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, se: Set<nat>, qs: Seq<nat>, cf: Cfg) -> (l2: Lm)
    requires
        live_ok(c, rm, m, w, src, dc, e, qs, cf),
        sfct(se, cf.io, qq(c, qs).hot, step(m, e, cf)),
    ensures
        step_to(dc, se, m, e, cf, labs(c, rm, cf.mem), l2),
        cgood(c, m, e, dc, step(m, e, cf), l2),
{
    let lm = labs(c, rm, cf.mem);
    let (b, k, s) = lemma_at_blk(c, rm, m, w, src, dc, e, qs, cf);
    let (rn, ls) = lemma_send(c, rm, m, w, dc, e, qq(c, qs), b, k, s, cf.mem, cf.stk.last());
    lemma_open_step(dc, se, m, e, cf, b, k, lm, ls, lm);
    let l2 = if let Ok((m1, f1)) = stmts(m, e, b, cf.mem, cf.stk.last(), k.statements@, k.statements@.len()) {
        lemma_amid(c, rm, rn, m, w, src, dc, e, qs, cf, m1, f1);
        lemma_aterm(c, rn, m, w, src, dc, e, se, cf, m1, qs, f1, b, s, k.terminator.kind)
    } else { lemma_stopped(c, m, e, dc, cf, lm); lm };
    assert(block_by(dc, se, m, e, cf, b, k, lm, ls, l2));
    lemma_open_step(dc, se, m, e, cf, b, k, lm, ls, l2);
    l2
}

} // verus!
