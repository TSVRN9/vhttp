//! Labels of one run: a call enters a fn.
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

verus! {

// ------------------------------------------------------------------ parameters

/// `aparam`, where a parameter of another size is a call that is undefined.
pub open spec fn aparam1(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, i: int, p: Cs) -> bool {
    let t = b.locals@[i + 1].ty;
    &&& szal(m, t) matches Some((n, _)) ==> (n == p.len() ==> (tc(m, t, p, tfuel(m)) matches Some(v) && cto(v, cut(reg_of(c, ls[i + 1] as nat), 0, n))))
    &&& is_mut_ref(m, t) ==> nos(p)
}

/// The parameters `vs` of a run have the cells `ps`, and may go to the locals.
pub open spec fn psok(c: Cert, rm: Rm, m: MirCrate, mem: Mem, b: Body, ls: Seq<usize>, ks: Seq<Cs>, us: Seq<EV>, ps: Seq<Cs>) -> bool {
    &&& params_to(m, b, clsss(ks), clsss(ps))
    &&& params(m, b, us) matches Ok(vs) ==> vsok(c, rm, mem, ps, vs)
    &&& ps.len() == b.arg_count && b.arg_count < b.locals@.len() ==> forall|i: int| 0 <= i < ps.len() ==> aparam1(c, m, b, ls, i, #[trigger] ps[i])
}

/// The classes of the locals.
pub open spec fn lcl(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>) -> Lm {
    Seq::new(ls.len(), |x: int| clss(cut(reg_of(c, ls[x] as nat), 0, match szal(m, b.locals@[x].ty) { Some((z, _)) => z, None => 0 })))
}

pub open spec fn nats(ls: Seq<usize>) -> Rm { Seq::new(ls.len(), |x: int| ls[x] as nat) }

/// The bytes `xs` of the parameters fit the regions of their locals.
pub open spec fn argok(c: Cert, rm: Rm, mem: Mem, ls: Seq<usize>, xs: Seq<Seq<AB>>) -> bool {
    xs.len() < ls.len() && forall|i: int| 0 <= i < xs.len() ==> raw(c, rm, mem, cut(reg_of(c, ls[i + 1] as nat), 0, xs[i].len()), #[trigger] xs[i])
}

proof fn lemma_cparam_bytes(c: Cert, rm: Rm, m: MirCrate, mem: Mem, b: Body, ls: Seq<usize>, ps: Seq<Cs>, vs: Seq<EV>, n: nat)
    requires
        vsok(c, rm, mem, ps, vs),
        ps.len() < b.locals@.len(),
        ls.len() == b.locals@.len(),
        forall|i: int| 0 <= i < ps.len() ==> aparam1(c, m, b, ls, i, #[trigger] ps[i]),
        n <= vs.len(),
    ensures
        param_bytes(m, b, vs, n) matches Ok(xs) ==> xs.len() == n && argok(c, rm, mem, ls, xs),
    decreases n,
{
    hide(tc); hide(norm); hide(raw); hide(cut); hide(wf); hide(nos);
    if n > 0 {
        let i = n - 1;
        lemma_cparam_bytes(c, rm, m, mem, b, ls, ps, vs, i as nat);
        if let Ok(xs) = param_bytes(m, b, vs, n) {
            let t = b.locals@[i + 1].ty;
            assert(aparam1(c, m, b, ls, i, ps[i]));
            assert(vok(c, rm, mem, ps[i], vs[i].bs));
            assert(vs[i].bs.len() == ps[i].len()) by { reveal(raw); }
            lemma_tc(c, rm, mem, m, t, ps[i], vs[i].bs, tfuel(m));
            if szal(m, t) is None { assert(norm(m, t, vs[i].bs, tfuel(m)) is Err) by { reveal(norm); } } else {
                let v = tc(m, t, ps[i], tfuel(m))->Some_0;
                lemma_up(c, rm, mem, v, cut(reg_of(c, ls[i + 1] as nat), 0, ps[i].len()), xs[i]);
                assert(xs[i].len() == ps[i].len()) by { reveal(raw); }
            }
        }
    }
}

// ------------------------------------------------------------------ locals

proof fn lemma_argok_later(c: Cert, rm: Rm, rn: Rm, a: Mem, b: Mem, ls: Seq<usize>, xs: Seq<Seq<AB>>)
    requires
        argok(c, rm, a, ls, xs),
        placed(a, b),
        rm.len() == a.objs.len(),
        rm.is_prefix_of(rn),
    ensures
        argok(c, rn, b, ls, xs),
{
    hide(raw); hide(cut);
    assert forall|i: int| 0 <= i < xs.len() implies raw(c, rn, b, cut(reg_of(c, ls[i + 1] as nat), 0, xs[i].len()), #[trigger] xs[i]) by {
        lemma_raw_later(c, rm, rn, a, b, cut(reg_of(c, ls[i + 1] as nat), 0, xs[i].len()), xs[i]);
    }
}

/// Memory with the first `n` locals.
pub open spec fn lcs(c: Cert, rm: Rm, m: MirCrate, mem: Mem, b: Body, ls: Seq<usize>, n: nat, m1: Mem, locs: Seq<nat>) -> bool {
    let rn = rm + nats(ls).take(n as int);
    &&& mok(c, rn, m1) && placed(mem, m1) && locs.len() == n && (forall|x: int| 0 <= x < n ==> #[trigger] locs[x] == rm.len() + x)
    &&& labs(c, rn, m1) == labs(c, rm, mem) + lcl(c, m, b, ls).take(n as int)
}

pub proof fn lemma_cnew_locals(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, b: Body, ls: Seq<usize>, xs: Seq<Seq<AB>>, n: nat)
    requires
        mok(c, rm, mem),
        ls_ok(c, m, b, ls),
        argok(c, rm, mem, ls, xs),
        n <= ls.len(),
    ensures
        new_locals(m, e, mem, b, xs, n) matches Ok((m1, locs)) ==> lcs(c, rm, m, mem, b, ls, n, m1, locs),
    decreases n,
{
    hide(raw); hide(cut); hide(clss); hide(mok); hide(labs); hide(argok); hide(szal); hide(mshape); hide(new_obj);
    let (ns, k) = (nats(ls), lcl(c, m, b, ls));
    if n == 0 {
        assert(rm + ns.take(0) =~= rm);
        assert(labs(c, rm, mem) + k.take(0) =~= labs(c, rm, mem));
    } else {
        let j = (n - 1) as nat;
        lemma_cnew_locals(c, rm, m, e, mem, b, ls, xs, j);
        if let Ok((m2, l2)) = new_locals(m, e, mem, b, xs, n) {
            let (m1, l1) = new_locals(m, e, mem, b, xs, j)->Ok_0;
            let rj = rm + ns.take(j as int);
            let (z, al) = szal(m, b.locals@[j as int].ty)->Some_0;
            let bs = init_bytes(xs, j, z);
            let g = ls[j as int];
            assert(rm.len() == mem.objs.len() && rj.len() == m1.objs.len()) by { reveal(mok); }
            assert(rm.is_prefix_of(rj)) by { assert(rj.subrange(0, rm.len() as int) =~= rm); }
            lemma_argok_later(c, rm, rj, mem, m1, ls, xs);
            assert(raw(c, rj, m1, cut(reg_of(c, g as nat), 0, z), bs)) by {
                reveal(argok);
                if 1 <= j <= xs.len() { assert(xs[j - 1].len() == z); } else { assert(cut(reg_of(c, g as nat), 0, z).len() == z) by { reveal(cut); } lemma_raw_blank(c, rj, m1, cut(reg_of(c, g as nat), 0, z)); }
            }
            lemma_made(c, rj, m1, (e.stack)(mshape(m1), z, al), z, al, OKind::Stack, bs, g as nat);
            assert(rj.push(g as nat) =~= rm + ns.take(n as int));
            assert(labs(c, rm, mem) + k.take(n as int) =~= (labs(c, rm, mem) + k.take(j as int)).push(k[j as int]));
        }
    }
}

// ------------------------------------------------------------------ a frame

/// The outcome of a call into `b`.
pub open spec fn inok(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, b: Body, ls: Seq<usize>, j: nat, dest: Option<Pl>, next: Option<nat>, r: Result<(Mem, EFr), Er>) -> bool {
    r matches Ok((m1, f)) ==> {
        let rn = rm + nats(ls);
        &&& aft(c, rm, rn, m, e, mem, m1, f, ls) && labs(c, rn, m1) == labs(c, rm, mem) + lcl(c, m, b, ls)
        &&& f.inst == j && f.dest == dest && f.next == next
    }
}

proof fn lemma_copy_cls(c: Cert, rm: Rm, m: MirCrate, mem: Mem, b: Body, ls: Seq<usize>, ps: Seq<Cs>)
    requires
        ls_ok(c, m, b, ls),
        ps.len() < b.locals@.len(),
        forall|i: int| 0 <= i < ps.len() ==> aparam1(c, m, b, ls, i, #[trigger] ps[i]),
    ensures
        copies_to(m, b, clsss(ps), lcl(c, m, b, ls)),
        muts_pub(m, b, clsss(ps)),
        sized(m, b, lcl(c, m, b, ls)),
{
    hide(tc); hide(nl); hide(wf); hide(cut); hide(szal); hide(clss);
    let (l, k) = (lcl(c, m, b, ls), clsss(ps));
    assert(forall|x: Cs| (#[trigger] clss(x)).len() == x.len()) by { reveal(clss); }
    assert(forall|r: Reg, n: nat| (#[trigger] cut(r, 0, n)).len() == n) by { reveal(cut); }
    assert forall|i: int| 0 <= i < k.len() implies copy_to(m, b.locals@[i + 1].ty, #[trigger] k[i], l[i + 1]) by {
        let (t, p) = (b.locals@[i + 1].ty, ps[i]);
        assert(aparam1(c, m, b, ls, i, ps[i]));
        if let Some((z, _)) = szal(m, t) {
            if z == p.len() {
                let (v, q) = (tc(m, t, p, tfuel(m))->Some_0, cut(reg_of(c, ls[i + 1] as nat), 0, z));
                lemma_raw_blank(c, rm, mem, p);
                lemma_tc(c, rm, mem, m, t, p, blank(p.len()), tfuel(m));
                lemma_cto_cls(v, q);
                lemma_nl_up(m, t, clss(p), clss(v), clss(q), tfuel(m));
            }
        }
    }
    assert forall|i: int| 0 <= i < k.len() && is_mut_ref(m, #[trigger] b.locals@[i + 1].ty) implies pb(k[i]) by { assert(aparam1(c, m, b, ls, i, ps[i])); lemma_nos_pb(ps[i]); }
}

pub proof fn lemma_glob_later(m: MirCrate, rm: Rm, rn: Rm)
    requires
        glob_w(m, rm),
        rm.is_prefix_of(rn),
    ensures
        glob_w(m, rn),
{
    let n = m.allocs@.len();
    // the bound by itself: Z3 does not look at `rn[k]` once it has picked `k >= rn.len()`
    if n > 0 { let z = rm[n - 1]; assert(z == 0 && n <= rm.len()); }
    assert(n <= rn.len());
    assert forall|k: int| 0 <= k < n implies #[trigger] rn[k] == 0 by { let z = rm[k]; assert(z == 0); assert(rn[k] == rm[k]); }
}

/// The classes of the locals, and what the callee's parameters owe them.
proof fn lemma_center_to(c: Cert, rm: Rm, m: MirCrate, mem: Mem, b: Body, ls: Seq<usize>, ks: Seq<Cs>, us: Seq<EV>, ps: Seq<Cs>)
    requires
        ls_ok(c, m, b, ls),
        psok(c, rm, m, mem, b, ls, ks, us, ps),
    ensures
        enter_to(m, b, clsss(ks), lcl(c, m, b, ls)),
{
    hide(params); hide(params_to); hide(copies_to); hide(muts_pub); hide(sized); hide(ls_ok); hide(vsok); hide(aparam1); hide(lcl);
    assert(clsss(ps).len() == ps.len());
    if ps.len() == b.arg_count && b.arg_count < b.locals@.len() { lemma_copy_cls(c, rm, m, mem, b, ls, ps); }
    assert(enter_by(m, b, clsss(ks), clsss(ps), lcl(c, m, b, ls)));
}

/// With all locals, the memory is as the certificate says.
pub proof fn lemma_framed(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, b: Body, ls: Seq<usize>, m1: Mem, f: EFr)
    requires
        regs_ok(c),
        rm.len() == mem.objs.len(),
        glob_w(m, rm),
        !e.strict,
        ls_ok(c, m, b, ls),
        lcs(c, rm, m, mem, b, ls, ls.len(), m1, f.locs),
    ensures
        aft(c, rm, rm + nats(ls), m, e, mem, m1, f, ls),
        labs(c, rm + nats(ls), m1) == labs(c, rm, mem) + lcl(c, m, b, ls),
{
    hide(mok); hide(labs); hide(regs_ok); hide(clss); hide(cut);
    let (rn, l) = (rm + nats(ls), lcl(c, m, b, ls));
    assert(nats(ls).take(ls.len() as int) =~= nats(ls));
    assert(l.take(ls.len() as int) =~= l);
    assert(rm.is_prefix_of(rn)) by { assert(rn.subrange(0, rm.len() as int) =~= rm); }
    assert(locs_ok(c, rn, f.locs, ls)) by {
        assert forall|x: int| 0 <= x < f.locs.len() implies (#[trigger] f.locs[x]) < rn.len() && rn[f.locs[x] as int] == ls[x] && ls[x] < c.regs@.len() by { assert(rn[rm.len() + x] == nats(ls)[x]); }
    }
    lemma_glob_later(m, rm, rn);
}

/// **A call into `b`** on arguments `us` of cells `ks`: the rule for two runs, and memory with the locals as the certificate says.
pub proof fn lemma_center(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, b: Body, ls: Seq<usize>, ks: Seq<Cs>, us: Seq<EV>, ps: Seq<Cs>, j: nat, dest: Option<Pl>, next: Option<nat>)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        glob_w(m, rm),
        !e.strict,
        ls_ok(c, m, b, ls),
        psok(c, rm, m, mem, b, ls, ks, us, ps),
    ensures
        enter_to(m, b, clsss(ks), lcl(c, m, b, ls)),
        inok(c, rm, m, e, mem, b, ls, j, dest, next, enter(m, e, mem, j, b, us, dest, next)),
{
    hide(glob_w); hide(lcs); hide(params); hide(params_to); hide(param_bytes); hide(new_locals); hide(muts_of); hide(enter_to); hide(args_apart); hide(args_cover);
    hide(muts_ok); hide(mok); hide(labs); hide(regs_ok); hide(argok); hide(vsok); hide(aparam1); hide(lcl); hide(clsss); hide(aft);
    lemma_center_to(c, rm, m, mem, b, ls, ks, us, ps);
    if let Ok((m1, f)) = enter(m, e, mem, j, b, us, dest, next) {
        let vs = params(m, b, us)->Ok_0;
        assert(vs.len() == ps.len()) by { reveal(vsok); }
        lemma_cparam_bytes(c, rm, m, mem, b, ls, ps, vs, vs.len());
        let xs = param_bytes(m, b, vs, vs.len())->Ok_0;
        lemma_cnew_locals(c, rm, m, e, mem, b, ls, xs, ls.len());
        assert(rm.len() == mem.objs.len()) by { reveal(mok); }
        lemma_framed(c, rm, m, e, mem, b, ls, m1, f);
    }
}

// ------------------------------------------------------------------ parameters of a call by name

proof fn lemma_aparams(c: Cert, rm: Rm, m: MirCrate, mem: Mem, b: Body, ks: Seq<Cs>, us: Seq<EV>)
    requires
        vsok(c, rm, mem, ks, us),
        aparams(m, b, ks) is Some,
    ensures
        params_to(m, b, clsss(ks), clsss(aparams(m, b, ks)->Some_0)),
        params(m, b, us) matches Ok(vs) ==> vsok(c, rm, mem, aparams(m, b, ks)->Some_0, vs),
{
    hide(raw); hide(wf); hide(clss);
    let ps = aparams(m, b, ks)->Some_0;
    if let Some(l) = b.spread_arg {
        let t = b.locals@[l as int].ty;
        let (n, _) = szal(m, t)->Some_0;
        let os = offs_of(layout(m, t)->Some_0.fields)->Some_0;
        let (rk, ru, cs) = (ks.subrange(l - 1, ks.len() as int), us.subrange(l - 1, us.len() as int), clsss(ks));
        let r = rk.len();
        let of = Seq::new(r, |i: int| off_at(os, i as nat));
        let a = abuild(of, rk, n, r)->Some_0;
        let k = mend(a);
        assert(vsok(c, rm, mem, rk, ru)) by { assert forall|i: int| 0 <= i < rk.len() implies vok(c, rm, mem, #[trigger] rk[i], ru[i].bs) by { assert(vok(c, rm, mem, ks[i + l - 1], us[i + l - 1].bs)); } }
        assert(cs.subrange(l - 1, cs.len() as int) =~= clsss(rk));
        lemma_mend(a);
        lemma_abuild(c, rm, mem, of, rk, ru, n, r);
        assert(offs(os, r) =~= of);
        lemma_abuild_parts(of, rk, n);
        lemma_abuild_len(of, rk, n, r);
        let qs = clsss(ps);
        assert(clss(k).len() == n) by { reveal(clss); }
        assert(offs(os, clsss(rk).len()) =~= of);
        assert(parts_to(of, clsss(rk), clss(k)));
        assert(qs.drop_last() =~= cs.take(l - 1));
        assert(qs.last() == clss(k));
        if let Ok(vs) = params(m, b, us) {
            lemma_lay_build(os, ru, n, r);
            lemma_mended(c, rm, mem, a, vs.last().bs);
            assert forall|i: int| 0 <= i < ps.len() implies vok(c, rm, mem, #[trigger] ps[i], vs[i].bs) by { if i < l - 1 { assert(vok(c, rm, mem, ks[i], us[i].bs)); assert(ps[i] == ks[i] && vs[i] == us[i]); } }
        }
    }
}

/// A call into an instance the certificate names.
pub proof fn lemma_aenter(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, b: Body, ls: Seq<usize>, ks: Seq<Cs>, us: Seq<EV>, j: nat, dest: Option<Pl>, next: Option<nat>)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        glob_w(m, rm),
        !e.strict,
        ls_ok(c, m, b, ls),
        vsok(c, rm, mem, ks, us),
        aenter(c, m, b, ls, ks),
    ensures
        enter_to(m, b, clsss(ks), lcl(c, m, b, ls)),
        inok(c, rm, m, e, mem, b, ls, j, dest, next, enter(m, e, mem, j, b, us, dest, next)),
{
    hide(params); hide(params_to); hide(aparams); hide(enter); hide(vsok); hide(mok); hide(clsss); hide(lcl); hide(glob_w); hide(szal); hide(nos); hide(aparam1); hide(regs_ok); hide(ls_ok); hide(inok); hide(enter_to); hide(tc); hide(cto); hide(cut);
    let ps = aparams(m, b, ks)->Some_0;
    lemma_aparams(c, rm, m, mem, b, ks, us);
    assert forall|i: int| 0 <= i < ps.len() implies aparam1(c, m, b, ls, i, #[trigger] ps[i]) by { reveal(aparam1); assert(aparam(c, m, b, ls, i, ps[i])); }
    lemma_center(c, rm, m, e, mem, b, ls, ks, us, ps, j, dest, next);
}

} // verus!
