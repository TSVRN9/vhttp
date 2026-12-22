//! Labels of one run: the frames, and a call of a fn by name.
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
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{on, Wit};
#[allow(unused_imports)]
use crate::leak_we::*;

verus! {

// ------------------------------------------------------------------ frames

pub open spec fn qof(c: Cert, q: nat) -> Qi { c.qs@[q as int] }

/// Frame `f` runs instance `q`.
pub open spec fn fq(c: Cert, rm: Rm, q: nat, f: EFr) -> bool { q < c.qs@.len() && qof(c, q).j == f.inst && locs_ok(c, rm, f.locs, qof(c, q).ls@) }

/// What instance `q` returns may go to `d`, which goes where `dd` says.
pub open spec fn lto(c: Cert, rm: Rm, m: MirCrate, dc: Set<nat>, mem: Mem, q: nat, d: Pl, dd: Pd) -> bool {
    &&& ptok(c, rm, mem, dd, d.p)
    &&& m.insts@[qof(c, q).j as int].body matches Some(b) ==> (d.ty == b.locals@[0].ty ==> (aret(c, m, dc, qof(c, q)) matches Some(v) ==> wr(c, dd, v)))
}

/// Instance `p` called instance `q`, whose frame is `f`.
pub open spec fn lnk(c: Cert, rm: Rm, m: MirCrate, dc: Set<nat>, mem: Mem, p: nat, q: nat, f: EFr) -> bool {
    (qof(c, p).hot ==> qof(c, q).hot) && (f.dest matches Some(d) ==> exists|dd: Pd| #[trigger] lto(c, rm, m, dc, mem, q, d, dd))
}

pub open spec fn stko(c: Cert, rm: Rm, m: MirCrate, dc: Set<nat>, mem: Mem, qs: Seq<nat>, stk: Seq<EFr>) -> bool {
    &&& stk.len() > 0 && qs.len() == stk.len()
    &&& forall|i: int| 0 <= i < stk.len() ==> fq(c, rm, #[trigger] qs[i], stk[i])
    &&& forall|i: int| 1 <= i < stk.len() ==> lnk(c, rm, m, dc, mem, qs[i - 1], #[trigger] qs[i], stk[i])
}

pub open spec fn memo(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem) -> bool { regs_ok(c) && mok(c, rm, mem) && glob_w(m, rm) && !e.strict }

/// **A run is as the certificate says**: object `k` in region `rm[k]`, frame `i` an instance `qs[i]`.
pub open spec fn rio(c: Cert, rm: Rm, m: MirCrate, e: EEnv, dc: Set<nat>, mem: Mem, qs: Seq<nat>, stk: Seq<EFr>) -> bool { memo(c, rm, m, e, mem) && stko(c, rm, m, dc, mem, qs, stk) }

/// A run that goes on is as the certificate says, at classes `l2`.
pub open spec fn cgo(c: Cert, rn: Rm, qn: Seq<nat>, m: MirCrate, e: EEnv, dc: Set<nat>, s: St, l2: Lm) -> bool { s matches St::Go(c1) ==> rio(c, rn, m, e, dc, c1.mem, qn, c1.stk) && l2 == labs(c, rn, c1.mem) }

pub open spec fn cgood(c: Cert, m: MirCrate, e: EEnv, dc: Set<nat>, s: St, l2: Lm) -> bool { exists|rn: Rm, qn: Seq<nat>| #[trigger] cgo(c, rn, qn, m, e, dc, s, l2) }

/// The stack with `fr` as its last frame.
pub open spec fn tp(c: Cfg, fr: EFr) -> Seq<EFr> { c.stk.update(c.stk.len() - 1, fr) }

pub proof fn lemma_fq_later(c: Cert, rm: Rm, rn: Rm, q: nat, f: EFr)
    requires
        fq(c, rm, q, f),
        rm.is_prefix_of(rn),
    ensures
        fq(c, rn, q, f),
{
    let ls = qof(c, q).ls@;
    assert forall|x: int| 0 <= x < f.locs.len() implies (#[trigger] f.locs[x]) < rn.len() && rn[f.locs[x] as int] == ls[x] && ls[x] < c.regs@.len() by { assert(f.locs[x] < rm.len() && rm[f.locs[x] as int] == ls[x]); assert(rn[f.locs[x] as int] == rm[f.locs[x] as int]); }
}

/// Later memory, and a last frame that only its block and its objects may differ in.
pub proof fn lemma_stko(c: Cert, rm: Rm, rn: Rm, m: MirCrate, dc: Set<nat>, a: Mem, b: Mem, qs: Seq<nat>, stk: Seq<EFr>, f: EFr)
    requires
        stko(c, rm, m, dc, a, qs, stk),
        rm.len() == a.objs.len(),
        rm.is_prefix_of(rn),
        placed(a, b),
        f.dest == stk.last().dest,
        fq(c, rn, qs.last(), f),
    ensures
        stko(c, rn, m, dc, b, qs, stk.update(stk.len() - 1, f)),
{
    hide(ptok); hide(aret); hide(wr); hide(placed); hide(fq);
    let s2 = stk.update(stk.len() - 1, f);
    assert forall|i: int| 0 <= i < s2.len() implies fq(c, rn, #[trigger] qs[i], s2[i]) by { if i < stk.len() - 1 { assert(fq(c, rm, qs[i], stk[i])); lemma_fq_later(c, rm, rn, qs[i], stk[i]); } }
    assert forall|i: int| 1 <= i < s2.len() implies lnk(c, rn, m, dc, b, qs[i - 1], #[trigger] qs[i], s2[i]) by {
        assert(lnk(c, rm, m, dc, a, qs[i - 1], qs[i], stk[i]));
        assert(s2[i].dest == stk[i].dest);
        if let Some(d) = stk[i].dest {
            let dd = choose|dd: Pd| #[trigger] lto(c, rm, m, dc, a, qs[i], d, dd);
            lemma_ptok_later(c, rm, rn, a, b, dd, d.p);
            assert(lto(c, rn, m, dc, b, qs[i], d, dd));
        }
    }
}

/// The frame goes on at block `k`.
pub proof fn lemma_cat_ok(c: Cert, rm: Rm, m: MirCrate, e: EEnv, dc: Set<nat>, cf: Cfg, mem: Mem, m2: Mem, io: Io, qs: Seq<nat>, fr: EFr, k: nat)
    requires
        cf.stk.len() > 0,
        rio(c, rm, m, e, dc, mem, qs, tp(cf, fr)),
        kpt(c, rm, mem, m2),
    ensures
        cgo(c, rm, qs, m, e, dc, at(Cfg { io, ..cf }, m2, fr, k), labs(c, rm, mem)),
{
    hide(mok); hide(labs); hide(regs_ok); hide(placed); hide(lnk);
    let s = tp(cf, fr);
    let f = EFr { bb: k, ..fr };
    assert(rm.len() == mem.objs.len()) by { reveal(mok); }
    assert(rm.is_prefix_of(rm)) by { assert(rm.subrange(0, rm.len() as int) =~= rm); }
    assert(s.last() == fr);
    assert(fq(c, rm, qs[qs.len() - 1], s[s.len() - 1]));
    lemma_stko(c, rm, rm, m, dc, mem, m2, qs, s, f);
    assert(s.update(s.len() - 1, f) =~= cf.stk.update(cf.stk.len() - 1, f));
}

// ------------------------------------------------------------------ a call into a fn

/// A new frame `f1` of instance `q`, on top.
proof fn lemma_pushed(c: Cert, rm: Rm, rn: Rm, m: MirCrate, e: EEnv, dc: Set<nat>, a: Mem, b: Mem, qs: Seq<nat>, stk: Seq<EFr>, q: nat, f1: EFr, dd: Option<Pd>)
    requires
        rio(c, rm, m, e, dc, a, qs, stk),
        rm.is_prefix_of(rn),
        placed(a, b),
        memo(c, rn, m, e, b),
        fq(c, rn, q, f1),
        qof(c, qs.last()).hot ==> qof(c, q).hot,
        f1.dest matches Some(d) ==> dd matches Some(x) && lto(c, rm, m, dc, a, q, d, x),
    ensures
        rio(c, rn, m, e, dc, b, qs.push(q), stk.push(f1)),
{
    hide(mok); hide(regs_ok); hide(fq); hide(aret); hide(wr); hide(ptok); hide(placed); hide(glob_w);
    assert(rm.len() == a.objs.len()) by { reveal(mok); }
    assert(fq(c, rm, qs[qs.len() - 1], stk[stk.len() - 1]));
    lemma_fq_later(c, rm, rn, qs.last(), stk.last());
    lemma_stko(c, rm, rn, m, dc, a, b, qs, stk, stk.last());
    assert(stk.update(stk.len() - 1, stk.last()) =~= stk);
    let (q2, s2) = (qs.push(q), stk.push(f1));
    assert forall|i: int| 0 <= i < s2.len() implies fq(c, rn, #[trigger] q2[i], s2[i]) by { if i < stk.len() { assert(q2[i] == qs[i]); } }
    assert forall|i: int| 1 <= i < s2.len() implies lnk(c, rn, m, dc, b, q2[i - 1], #[trigger] q2[i], s2[i]) by {
        if i < stk.len() { assert(q2[i] == qs[i]); assert(lnk(c, rn, m, dc, b, qs[i - 1], qs[i], stk[i])); } else {
            if let Some(d) = f1.dest {
                let x = dd->Some_0;
                lemma_ptok_later(c, rm, rn, a, b, x, d.p);
                assert(lto(c, rn, m, dc, b, q, d, x));
            }
        }
    }
}

/// Where the result goes.
pub open spec fn dto(c: Cert, rm: Rm, mem: Mem, dest: Option<Pl>, to: Option<Pd>) -> bool { dest matches Some(d) ==> to matches Some(dd) && ptok(c, rm, mem, dd, d.p) }

/// `call` once the callee's frame is made.
pub proof fn lemma_entered(c: Cert, rm: Rm, m: MirCrate, e: EEnv, dc: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, t: Tgt, dest: Option<Pl>, to: Option<Pd>, next: Option<nat>, b: Body, q: nat)
    requires
        cf.stk.len() > 0,
        rio(c, rm, m, e, dc, mem, qs, tp(cf, fr)),
        dto(c, rm, mem, dest, to),
        q < c.qs@.len(),
        qof(c, q).j == t.j,
        qof(c, qs.last()).hot ==> qof(c, q).hot,
        m.insts@[t.j as int].body == Some(b),
        dest matches Some(d) ==> lto(c, rm, m, dc, mem, q, d, to->Some_0),
        inok(c, rm, m, e, mem, b, qof(c, q).ls@, t.j, dest, next, enter(m, e, mem, t.j, b, t.vs, dest, next)),
    ensures
        cgood(c, m, e, dc, entered(cf, fr, enter(m, e, mem, t.j, b, t.vs, dest, next)), labs(c, rm, mem) + lcl(c, m, b, qof(c, q).ls@)),
{
    hide(mok); hide(regs_ok); hide(aret); hide(wr); hide(ptok); hide(placed); hide(glob_w); hide(enter); hide(labs); hide(lcl); hide(locs_ok); hide(stko); hide(lto);
    let (r, rn) = (enter(m, e, mem, t.j, b, t.vs, dest, next), rm + nats(qof(c, q).ls@));
    let l2 = labs(c, rm, mem) + lcl(c, m, b, qof(c, q).ls@);
    if let Ok((m1, f1)) = r { lemma_pushed(c, rm, rn, m, e, dc, mem, m1, qs, tp(cf, fr), q, f1, to); }
    assert(cgo(c, rn, qs.push(q), m, e, dc, entered(cf, fr, r), l2));
}

/// The rule of a call of a fn, met by the rule of entering it.
pub proof fn lemma_fn_to(se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, mem: Mem, io: Io, t: Tgt, dest: Option<Pl>, next: Option<nat>, ks: Seq<Seq<Cb>>, ls: Seq<Seq<Cb>>)
    requires
        t.j < m.insts@.len(),
        leaf_of(m.insts@[t.j as int]) is None,
        m.insts@[t.j as int].body matches Some(b) ==> enter_to(m, b, ks, ls),
    ensures
        call_to(se, m, e, lm, mem, io, t, dest, next, ks, lm + ls),
{
    hide(panics); hide(leaf_of); hide(enter_to); hide(leaf_by);
}

/// **A call of a fn** whose locals are as instance `q` says.
pub proof fn lemma_called(c: Cert, rm: Rm, m: MirCrate, e: EEnv, dc: Set<nat>, se: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, t: Tgt, dest: Option<Pl>, to: Option<Pd>, next: Option<nat>, q: nat, ks: Seq<Seq<Cb>>)
    requires
        cf.stk.len() > 0,
        rio(c, rm, m, e, dc, mem, qs, tp(cf, fr)),
        dto(c, rm, mem, dest, to),
        q < c.qs@.len(),
        qof(c, q).j == t.j,
        qof(c, qs.last()).hot ==> qof(c, q).hot,
        t.j < m.insts@.len(),
        leaf_of(m.insts@[t.j as int]) is None,
        m.insts@[t.j as int].body matches Some(b) ==> {
            &&& dest matches Some(d) ==> lto(c, rm, m, dc, mem, q, d, to->Some_0)
            &&& enter_to(m, b, ks, lcl(c, m, b, qof(c, q).ls@))
            &&& inok(c, rm, m, e, mem, b, qof(c, q).ls@, t.j, dest, next, enter(m, e, mem, t.j, b, t.vs, dest, next))
        },
    ensures
        ({
            let l2 = labs(c, rm, mem) + lcl(c, m, m.insts@[t.j as int].body->Some_0, qof(c, q).ls@);
            call_to(se, m, e, labs(c, rm, mem), mem, cf.io, t, dest, next, ks, l2) && cgood(c, m, e, dc, call(m, e, cf, mem, fr, t, dest, next), l2)
        }),
{
    hide(rio); hide(enter); hide(labs); hide(lcl); hide(enter_to); hide(inok); hide(panics); hide(leaf_of); hide(call); hide(call_to); hide(entered); hide(cgood); hide(lto); hide(dto); hide(after); hide(tp); hide(stop);
    let ls = lcl(c, m, m.insts@[t.j as int].body->Some_0, qof(c, q).ls@);
    lemma_fn_to(se, m, e, labs(c, rm, mem), mem, cf.io, t, dest, next, ks, ls);
    lemma_open_call(m, e, cf, mem, fr, t, dest, next);
    lemma_stopped(c, m, e, dc, cf, labs(c, rm, mem) + ls);
    if let Some(b) = m.insts@[t.j as int].body { lemma_entered(c, rm, m, e, dc, cf, mem, qs, fr, t, dest, to, next, b, q); }
}

/// **A call of a fn**, as an instance made for this call.
pub proof fn lemma_acall(c: Cert, rm: Rm, m: MirCrate, e: EEnv, dc: Set<nat>, se: Set<nat>, cf: Cfg, mem: Mem, qs: Seq<nat>, fr: EFr, t: Tgt, dest: Option<Pl>, to: Option<Pd>, next: Option<nat>, q: usize, ks: Seq<Cs>)
    requires
        cf.stk.len() > 0,
        rio(c, rm, m, e, dc, mem, qs, tp(cf, fr)),
        dto(c, rm, mem, dest, to),
        acall(c, m, dc, qof(c, qs.last()).hot, q, t.j, ks, to),
        m.insts@[t.j as int].body matches Some(b) ==> ls_ok(c, m, b, qof(c, q as nat).ls@),
        vsok(c, rm, mem, ks, t.vs),
    ensures
        ({
            let l2 = labs(c, rm, mem) + lcl(c, m, m.insts@[t.j as int].body->Some_0, qof(c, q as nat).ls@);
            call_to(se, m, e, labs(c, rm, mem), mem, cf.io, t, dest, next, clsss(ks), l2) && cgood(c, m, e, dc, call(m, e, cf, mem, fr, t, dest, next), l2)
        }),
{
    hide(stko); hide(aret); hide(wr); hide(ptok); hide(enter); hide(labs); hide(lcl); hide(aenter); hide(enter_to); hide(inok); hide(ls_ok); hide(vsok); hide(leaf_of); hide(call); hide(call_to); hide(clsss); hide(cgood); hide(regs_ok); hide(mok); hide(glob_w);
    let b = m.insts@[t.j as int].body->Some_0;
    lemma_aenter(c, rm, m, e, mem, b, qof(c, q as nat).ls@, ks, t.vs, t.j, dest, next);
    if let Some(d) = dest { assert(lto(c, rm, m, dc, mem, q as nat, d, to->Some_0)); }
    lemma_called(c, rm, m, e, dc, se, cf, mem, qs, fr, t, dest, to, next, q as nat, clsss(ks));
}

pub proof fn lemma_stopped(c: Cert, m: MirCrate, e: EEnv, dc: Set<nat>, cf: Cfg, l2: Lm)
    ensures
        forall|r: Er| cgood(c, m, e, dc, #[trigger] stop(cf, r), l2),
        forall|o: EOut| #[trigger] cgood(c, m, e, dc, St::Halt(o), l2),
{
    assert forall|o: EOut| #[trigger] cgood(c, m, e, dc, St::Halt(o), l2) by { assert(cgo(c, seq![], seq![], m, e, dc, St::Halt(o), l2)); }
    assert forall|r: Er| cgood(c, m, e, dc, #[trigger] stop(cf, r), l2) by { assert(cgo(c, seq![], seq![], m, e, dc, stop(cf, r), l2)); }
}

} // verus!
