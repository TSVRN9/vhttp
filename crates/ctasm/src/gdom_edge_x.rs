//! CT-ASM GDOM (docs/design/ct-asm.md §16.8, fill G3): the exec premise builders of the entry's facts, the edge and
//! the windows (`p_pre`, `p_edge`, `ne_lin`, `p_bound`), exact. `None` rejects the edge: a state with other than 16
//! registers, or a window end whose negation leaves i128.
use crate::decode_core::gpr_of_x;
use crate::gdom::*;
use crate::isa::*;
use crate::judge_ctl::Rel;
use crate::post_xv::{gpr_ix, wmod_x};
use crate::refine_ctl_x::rel_of_x;
use crate::rel::Var;
use crate::rel_alu::{narrow_x, uv_x};
use crate::rel_ref::{cmp_vars_x, uvl_x};
use crate::rel_x::{eq_var, var_av_x};
use crate::taint::*;
use crate::taint_ops::eq_gpr;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::rel_of;
#[cfg(verus_keep_ghost)]
use crate::rel::var_av;
#[cfg(verus_keep_ghost)]
use crate::rel_alu::{gi, narrow};
#[cfg(verus_keep_ghost)]
use crate::rel_ref::{cmov_pair, cmp_vars, uv, uvl, weak};
#[cfg(verus_keep_ghost)]
use crate::taint_ops::two64;
#[cfg(verus_keep_ghost)]
use crate::sem_core::wmod;

verus! {

// ---- building facts ----

pub open spec fn vlf(s: Seq<LFX>) -> Seq<LF<EV>> { s.map_values(|f: LFX| f@) }

pub open spec fn vlc(s: Seq<LCX>) -> Seq<LC<EV>> { s.map_values(|c: LCX| c@) }

/// `tpost()` or `tpre()`.
pub open spec fn tgf(post: bool) -> spec_fn(Var) -> EV { if post { tpost() } else { tpre() } }

fn ev_x(post: bool, v: Var) -> (r: EV)
    ensures r == tgf(post)(v),
{
    if post { EV::Post(v) } else { EV::Pre(v) }
}

fn push_lf(out: &mut Vec<LFX>, ts: Vec<(EV, i128)>, c: i128)
    ensures vlf(final(out)@) == vlf(old(out)@).push(LF { ts: etsv(ts@), c: c as int }),
{
    let ghost o = vlf(old(out)@);
    let ghost g = LF { ts: etsv(ts@), c: c as int };
    out.push(LFX { ts, c });
    proof { assert(vlf(out@) =~= o.push(g)); }
}

fn t1(x: EV, k: i128) -> (r: Vec<(EV, i128)>)
    ensures etsv(r@) == seq![(x, k as int)],
{
    let mut v = Vec::new();
    v.push((x, k));
    proof { assert(etsv(v@) =~= seq![(x, k as int)]); }
    v
}

fn t2(x: EV, a: i128, y: EV, b: i128) -> (r: Vec<(EV, i128)>)
    ensures etsv(r@) == seq![(x, a as int), (y, b as int)],
{
    let mut v = Vec::new();
    v.push((x, a));
    v.push((y, b));
    proof { assert(etsv(v@) =~= seq![(x, a as int), (y, b as int)]); }
    v
}

/// `win2` of one variable.
fn win1_x(out: &mut Vec<LFX>, x: EV, lo: i128, hi: i128) -> (ok: bool)
    ensures ok ==> vlf(final(out)@) == vlf(old(out)@) + win2(seq![(x, 1int)], lo as int, hi as int),
{
    if hi == i128::MIN {
        return false;
    }
    let ghost o = vlf(out@);
    push_lf(out, t1(x, 1), -hi);
    push_lf(out, t1(x, -1), lo);
    proof {
        assert(sc(seq![(x, 1int)], -1) =~= seq![(x, -1int)]);
        assert(vlf(out@) =~= o + win2(seq![(x, 1int)], lo as int, hi as int));
    }
    true
}

/// `win2` of `x - y`.
fn win_len_x(out: &mut Vec<LFX>, x: EV, y: EV, lo: i128, hi: i128) -> (ok: bool)
    ensures ok ==> vlf(final(out)@) == vlf(old(out)@) + win2(seq![(x, 1int), (y, -1int)], lo as int, hi as int),
{
    if hi == i128::MIN {
        return false;
    }
    let ghost o = vlf(out@);
    push_lf(out, t2(x, 1, y, -1), -hi);
    push_lf(out, t2(x, -1, y, 1), lo);
    proof {
        assert(sc(seq![(x, 1int), (y, -1int)], -1) =~= seq![(x, -1int), (y, 1int)]);
        assert(vlf(out@) =~= o + win2(seq![(x, 1int), (y, -1int)], lo as int, hi as int));
    }
    true
}

fn lt_lf_x(out: &mut Vec<LFX>, lt: Option<(Sym, i64)>, x: EV, post: bool)
    ensures vlf(final(out)@) == vlf(old(out)@) + lt_lf(lt, x, tgf(post)),
{
    let ghost o = vlf(out@);
    match lt {
        Some((Sym::ViewLen(k), c)) => {
            push_lf(out, t2(x, 1, ev_x(post, Var::L(k)), -1), 1 - c as i128);
            proof { assert(vlf(out@) =~= o + lt_lf(lt, x, tgf(post))); }
        },
        None => {
            proof { assert(vlf(out@) =~= o + lt_lf(lt, x, tgf(post))); }
        },
    }
}

// ---- L8: the windows ----

/// A register's window (`bnd`'s `G` arm).
fn bnd_g_x(a: &AbsState, v: Var, post: bool, out: &mut Vec<LFX>) -> (ok: bool)
    requires a@.gpr.len() == 16, v is G,
    ensures ok ==> vlf(final(out)@) == vlf(old(out)@) + bnd(a@, v, tgf(post)),
{
    let ghost o = vlf(out@);
    let av = var_av_x(&a.gpr, &a.stk, v);
    let x = ev_x(post, v);
    if av.range.lo > av.range.hi && (matches!(av.kind, Kind::Ptr(_)) || (matches!(av.kind, Kind::Num) && av.range.lo >= 0)) {
        push_lf(out, Vec::new(), 1);
        proof { assert(etsv(Seq::<(EV, i128)>::empty()) =~= seq![]); assert(vlf(out@) =~= o + bnd(a@, v, tgf(post))); }
        return true;
    }
    if !narrow_x(av) {
        proof { assert(vlf(out@) =~= o + bnd(a@, v, tgf(post))); }
        return true;
    }
    let (lo, hi) = (av.range.lo, av.range.hi);
    match av.kind {
        Kind::Num => if lo >= 0 {
            if !win1_x(out, x, lo, hi) {
                return false;
            }
            lt_lf_x(out, av.range.lt, x, post);
        },
        Kind::Ptr(Region::Len(k)) => {
            if !win_len_x(out, x, ev_x(post, Var::L(k)), lo, hi) {
                return false;
            }
        },
        Kind::Ptr(_) => {
            if !win1_x(out, x, lo, hi) {
                return false;
            }
            lt_lf_x(out, av.range.lt, x, post);
        },
        _ => {},
    }
    proof { assert(vlf(out@) =~= o + bnd(a@, v, tgf(post))); }
    true
}

/// `bnd`, exactly (a window end at `i128::MIN` rejects).
fn bnd_x(a: &AbsState, v: Var, post: bool, out: &mut Vec<LFX>) -> (ok: bool)
    requires a@.gpr.len() == 16,
    ensures ok ==> vlf(final(out)@) == vlf(old(out)@) + bnd(a@, v, tgf(post)),
{
    let ghost o = vlf(out@);
    match v {
        Var::G(_) => bnd_g_x(a, v, post, out),
        Var::S(_) => {
            let av = var_av_x(&a.gpr, &a.stk, v);
            let (lo, hi) = (av.range.lo, av.range.hi);
            let kind_ok = match av.kind { Kind::Num => lo >= 0, Kind::Ptr(Region::Len(_)) => false, Kind::Ptr(_) => true, _ => false };
            if narrow_x(av) && kind_ok {
                win1_x(out, ev_x(post, v), if lo < 0 { lo } else { 0 }, if hi > 0 { hi } else { 0 })
            } else {
                proof { assert(vlf(out@) =~= o + bnd(a@, v, tgf(post))); }
                true
            }
        },
        Var::L(k) => if k < a.lens.len() as u64 {
            win1_x(out, ev_x(post, v), a.lens[k as usize].0, a.lens[k as usize].1)
        } else {
            proof { assert(vlf(out@) =~= o + bnd(a@, v, tgf(post))); }
            true
        },
    }
}

proof fn lemma_bnds_take(a: AbsSt, vs: Seq<Var>, i: int, tg: spec_fn(Var) -> EV)
    requires 0 <= i < vs.len(),
    ensures bnds(a, vs.take(i + 1), tg) == bnds(a, vs.take(i), tg) + bnd(a, vs[i], tg),
{
    assert(vs.take(i + 1).drop_last() =~= vs.take(i));
}

/// `bnds` over `gvars`.
fn bnds_x(a: &AbsState, post: bool, out: &mut Vec<LFX>) -> (ok: bool)
    requires a@.gpr.len() == 16,
    ensures ok ==> vlf(final(out)@) == vlf(old(out)@) + bnds(a@, gvars(a@), tgf(post)),
{
    let ghost o = vlf(out@);
    let ghost vs = gvars(a@);
    let ns = a.stk.len();
    let nl = a.lens.len();
    if ns > usize::MAX - 16 || nl > usize::MAX - 16 - ns {
        return false;
    }
    let len = 16 + ns + nl;
    assert(vs.len() == len);
    assert(vs.take(0) =~= Seq::<Var>::empty());
    assert(o + bnds(a@, vs.take(0), tgf(post)) =~= o);
    let mut idx: usize = 0;
    while idx < len
        invariant
            0 <= idx <= len, len == 16 + ns + nl, ns == a.stk@.len(), nl == a.lens@.len(), vs == gvars(a@),
            vs.len() == len, a@.gpr.len() == 16,
            vlf(out@) == o + bnds(a@, vs.take(idx as int), tgf(post)),
        decreases len - idx,
    {
        let v = if idx < 16 {
            Var::G(gpr_of_x(idx as u8))
        } else if idx < 16 + ns {
            Var::S(a.stk[idx - 16].0)
        } else {
            Var::L((idx - 16 - ns) as u64)
        };
        assert(v == vs[idx as int]);
        let ghost before = vlf(out@);
        if !bnd_x(a, v, post, out) {
            return false;
        }
        proof {
            lemma_bnds_take(a@, vs, idx as int, tgf(post));
            assert(vlf(out@) =~= o + bnds(a@, vs.take(idx + 1), tgf(post)));
        }
        idx += 1;
    }
    assert(vs.take(len as int) =~= vs);
    true
}

/// `beq`.
fn beq_x(a: &AbsState, r: Gpr, post: bool, out: &mut Vec<LFX>) -> (ok: bool)
    requires a@.gpr.len() == 16,
    ensures ok ==> vlf(final(out)@) == vlf(old(out)@) + beq(a@, r, tgf(post)),
{
    let ghost o = vlf(out@);
    let av = var_av_x(&a.gpr, &a.stk, Var::G(r));
    if let Kind::Ptr(Region::Len(k)) = av.kind {
        if narrow_x(av) && av.range.lo == av.range.hi {
            if av.range.lo == i128::MIN {
                return false;
            }
            push_lf(out, t2(ev_x(post, Var::G(r)), 1, ev_x(post, Var::L(k)), -1), -av.range.lo);
            proof { assert(vlf(out@) =~= o + beq(a@, r, tgf(post))); }
            return true;
        }
    }
    proof { assert(vlf(out@) =~= o + beq(a@, r, tgf(post))); }
    true
}

/// `beqs(_, 16, _)`.
fn beqs_x(a: &AbsState, post: bool, out: &mut Vec<LFX>) -> (ok: bool)
    requires a@.gpr.len() == 16,
    ensures ok ==> vlf(final(out)@) == vlf(old(out)@) + beqs(a@, 16, tgf(post)),
{
    let ghost o = vlf(out@);
    assert(o + beqs(a@, 0, tgf(post)) =~= o);
    let mut idx: u8 = 0;
    while idx < 16
        invariant idx <= 16, a@.gpr.len() == 16, vlf(out@) == o + beqs(a@, idx as nat, tgf(post)),
        decreases 16 - idx,
    {
        if !beq_x(a, gpr_of_x(idx), post, out) {
            return false;
        }
        proof { assert(vlf(out@) =~= o + beqs(a@, (idx + 1) as nat, tgf(post))); }
        idx += 1;
    }
    true
}

pub fn p_bound_x(a: &AbsState, b: &AbsState) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == p_bound(a@, b@),
{
    if a.gpr.len() != 16 || b.gpr.len() != 16 {
        return None;
    }
    let mut pi: Vec<LFX> = Vec::new();
    assert(vlf(pi@) =~= Seq::<LF<EV>>::empty());
    if !bnds_x(a, false, &mut pi) {
        return None;
    }
    if !bnds_x(b, true, &mut pi) {
        return None;
    }
    let mut pe: Vec<LFX> = Vec::new();
    assert(vlf(pe@) =~= Seq::<LF<EV>>::empty());
    if !beqs_x(a, false, &mut pe) {
        return None;
    }
    if !beqs_x(b, true, &mut pe) {
        return None;
    }
    let r = PremX { pi, pe, pc: Vec::new() };
    proof {
        assert(r@.pi =~= p_bound(a@, b@).pi);
        assert(r@.pe =~= p_bound(a@, b@).pe);
        assert(r@.pc =~= p_bound(a@, b@).pc);
    }
    Some(r)
}

// ---- L4: the entry's facts ----

/// `ts` over `Pre`.
fn pre_ts_x(ts: &Vec<(Var, i128)>) -> (r: Vec<(EV, i128)>)
    ensures etsv(r@) == pre_ts(tsv(ts@)),
{
    let mut r: Vec<(EV, i128)> = Vec::new();
    let mut q: usize = 0;
    while q < ts.len()
        invariant 0 <= q <= ts@.len(), r@.len() == q,
            forall|k: int| 0 <= k < q ==> #[trigger] r@[k] == (EV::Pre(ts@[k].0), ts@[k].1),
        decreases ts@.len() - q,
    {
        r.push((EV::Pre(ts[q].0), ts[q].1));
        q += 1;
    }
    assert(etsv(r@) =~= pre_ts(tsv(ts@)));
    r
}

pub fn p_pre_x(g: &GRel) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == p_pre(g@),
{
    let mut pi: Vec<LFX> = Vec::new();
    let mut k: usize = 0;
    while k < g.fs.len()
        invariant 0 <= k <= g.fs@.len(), pi@.len() == k,
            forall|q: int| 0 <= q < k ==> #[trigger] pi@[q]@ == lpre(g.fs@[q]@),
        decreases g.fs@.len() - k,
    {
        let ts = pre_ts_x(&g.fs[k].ts);
        pi.push(LFX { ts, c: g.fs[k].c });
        k += 1;
    }
    let mut pc: Vec<LCX> = Vec::new();
    let mut k: usize = 0;
    while k < g.cs.len()
        invariant 0 <= k <= g.cs@.len(), pc@.len() == k,
            forall|q: int| 0 <= q < k ==> #[trigger] pc@[q]@ == cpre(g.cs@[q]@),
        decreases g.cs@.len() - k,
    {
        let ts = pre_ts_x(&g.cs[k].ts);
        pc.push(LCX { ts, t: g.cs[k].t, r: g.cs[k].r });
        k += 1;
    }
    let r = PremX { pi, pe: Vec::new(), pc };
    proof {
        assert(r@.pi =~= p_pre(g@).pi);
        assert(r@.pe =~= p_pre(g@).pe);
        assert(r@.pc =~= p_pre(g@).pc);
    }
    Some(r)
}

// ---- L7: the edge ----

fn jrel_x(i: Instr, pc: u64, n: u64, j: usize) -> (r: Option<Rel>)
    ensures r == jrel(i, pc, n as nat, j as int),
{
    match i {
        Instr::Jcc { c, t } => match pc.checked_add(n) {
            None => None,
            Some(nx) => if t == nx { None } else { Some(rel_of_x(c, j == 0)) },
        },
        _ => None,
    }
}

fn zvar_x(c: Option<CmpFact>) -> (r: Option<Gpr>)
    ensures r == zvar(c),
{
    match c {
        Some(CmpFact::Test { w: Width::W8, a: x }) => Some(x),
        Some(CmpFact::Res { w: Width::W8, a: x }) => Some(x),
        Some(CmpFact::Car { a: x, .. }) => Some(x),
        _ => None,
    }
}

fn weak_x(r: Rel) -> (s: Rel)
    ensures s == weak(r),
{
    match r {
        Rel::Lt | Rel::Le => Rel::Le,
        Rel::Gt | Rel::Ge => Rel::Ge,
        Rel::Eq => Rel::Eq,
        _ => Rel::No,
    }
}

fn cmov_pair_x(cv: Option<(Var, Var)>, dst: Gpr, y: Gpr) -> (r: bool)
    ensures r == cmov_pair(cv, dst, y),
{
    !eq_gpr(dst, y) && match cv {
        Some((p, q)) => (eq_var(p, Var::G(dst)) && eq_var(q, Var::G(y))) || (eq_var(p, Var::G(y)) && eq_var(q, Var::G(dst))),
        None => false,
    }
}

fn rel_lf_x(r: &Rel, p: Var, q: Var, out: &mut Vec<LFX>)
    ensures vlf(final(out)@) == vlf(old(out)@) + rel_lf(*r, p, q),
{
    let ghost o = vlf(out@);
    let (pp, qq) = (EV::Post(p), EV::Post(q));
    match r {
        Rel::Lt => push_lf(out, t2(pp, 1, qq, -1), 1),
        Rel::Le => push_lf(out, t2(pp, 1, qq, -1), 0),
        Rel::Gt => push_lf(out, t2(qq, 1, pp, -1), 1),
        Rel::Ge => push_lf(out, t2(qq, 1, pp, -1), 0),
        Rel::Eq => {
            push_lf(out, t2(pp, 1, qq, -1), 0);
            push_lf(out, t2(qq, 1, pp, -1), 0);
        },
        _ => {},
    }
    proof { assert(vlf(out@) =~= o + rel_lf(*r, p, q)); }
}

/// `p_link`.
pub fn p_link_x(ss: &AbsState, vs: &Vec<crate::seed::ArgView>, sa: u64) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == p_link(ss@, vs@, sa as nat),
{
    if ss.gpr.len() != 16 {
        return None;
    }
    let mut pe: Vec<LFX> = Vec::new();
    let mut k: usize = 0;
    proof { assert(vlf(pe@) =~= links(ss@, vs@.subrange(0, 0), sa as nat)); }
    while k < vs.len()
        invariant ss.gpr@.len() == 16, k <= vs@.len(), vlf(pe@) == links(ss@, vs@.subrange(0, k as int), sa as nat),
        decreases vs@.len() - k,
    {
        let ghost o = vlf(pe@);
        if let crate::seed::ViewLen::At(crate::seed::Loc::Reg(r), z) = vs[k].len {
            if uv_x(ss.gpr[gpr_ix(r)]) && z <= i64::MAX as u64 {
                push_lf(&mut pe, t2(EV::Post(Var::G(r)), z as i128, EV::Post(Var::L(k as u64)), -1), 0);
            } else if uv_x(ss.gpr[gpr_ix(r)]) {
                return None;
            }
        }
        if let crate::seed::ViewLen::At(crate::seed::Loc::Stack(so), z) = vs[k].len {
            let u = match crate::taint_ops::slot_at_x(&ss.stk, so as i128) { Some(v) => uv_x(v), None => true };
            proof { assert(crate::rel_ref::uv(crate::rel::rep_top())); }
            if (so as u128) <= 8 * (sa as u128) && u {
                if z <= i64::MAX as u64 {
                    push_lf(&mut pe, t2(EV::Post(Var::S(so as i128)), z as i128, EV::Post(Var::L(k as u64)), -1), 0);
                } else {
                    return None;
                }
            }
        }
        proof {
            let s2 = vs@.subrange(0, k + 1);
            assert(s2.drop_last() =~= vs@.subrange(0, k as int));
            assert(vlf(pe@) =~= o + link_k(ss@, vs@[k as int], k as int, sa as nat));
        }
        k += 1;
    }
    proof { assert(vs@.subrange(0, vs@.len() as int) =~= vs@); }
    let r = PremX { pi: Vec::new(), pe, pc: Vec::new() };
    proof {
        let e = p_link(ss@, vs@, sa as nat);
        assert(r@.pi =~= e.pi);
        assert(r@.pe =~= e.pe);
        assert(r@.pc =~= e.pc);
    }
    Some(r)
}

/// An immediate's 64-bit value.
fn u64v_x(k: i64) -> (r: i128)
    ensures r as int == k as int % two64(), 0 <= r < two64(),
{
    proof {
        if k < 0 {
            vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(k as int, two64());
            vstd::arithmetic::div_mod::lemma_small_mod((k as int + two64()) as nat, two64() as nat);
        } else {
            vstd::arithmetic::div_mod::lemma_small_mod(k as nat, two64() as nat);
        }
    }
    if k >= 0 { k as i128 } else { k as i128 + 0x1_0000_0000_0000_0000 }
}

/// `car_lf`.
fn car_x(r: Rel, x: Gpr, o: Opnd, sub: bool, out: &mut Vec<LFX>)
    ensures vlf(final(out)@) == vlf(old(out)@) + car_lf(r, x, o, sub),
{
    let ghost o0 = vlf(out@);
    let lt = matches!(r, Rel::Lt);
    if lt || matches!(r, Rel::Ge) {
        let ax: i128 = if lt != sub { 1 } else { -1 };
        let ay: i128 = if sub { ax } else { -ax };
        let c: i128 = if sub { if lt { 0x1_0000_0000_0000_0000 } else { 1 - 0x1_0000_0000_0000_0000 } } else { if lt { 1 } else { 0 } };
        match o {
            Opnd::Reg(y) => push_lf(out, t2(EV::Post(Var::G(x)), ax, EV::Post(Var::G(y)), ay), c),
            Opnd::Imm(k) => push_lf(out, t1(EV::Post(Var::G(x)), ax), if ay == 1 { c + u64v_x(k) } else { c - u64v_x(k) }),
            _ => {},
        }
    }
    proof { assert(vlf(out@) =~= o0 + car_lf(r, x, o, sub)); }
}

/// `fits_w`.
fn fits_w_x(v: AbsVal, w: Width) -> (r: bool)
    ensures r == fits_w(v, w),
{
    if matches!(w, Width::W16) { false } else if matches!(w, Width::W8) { uvl_x(v) } else { uv_x(v) && v.range.hi < wmod_x(w) }
}

/// `imm_lf` (`k` below `2^64`).
fn imm_x(r: Rel, x: Gpr, k: i128, out: &mut Vec<LFX>)
    requires 0 <= k <= two64(),
    ensures vlf(final(out)@) == vlf(old(out)@) + imm_lf(r, x, k as int),
{
    let ghost o0 = vlf(out@);
    let v = EV::Pre(Var::G(x));
    match r {
        Rel::Lt => push_lf(out, t1(v, 1), 1 - k),
        Rel::Le => push_lf(out, t1(v, 1), -k),
        Rel::Gt => push_lf(out, t1(v, -1), k + 1),
        Rel::Ge => push_lf(out, t1(v, -1), k),
        Rel::Eq => { push_lf(out, t1(v, 1), -k); push_lf(out, t1(v, -1), k); },
        _ => {},
    }
    proof { assert(vlf(out@) =~= o0 + imm_lf(r, x, k as int)); }
}

/// `k` at its `w`-wide unsigned value.
fn kmod_x(k: i64, w: Width) -> (kk: i128)
    requires w != Width::W16,
    ensures kk as int == k as int % crate::sem_core::wmod(w) as int, 0 <= kk <= two64(),
{
    let m = wmod_x(w);
    let ku = u64v_x(k);
    let kk = ((ku as u128) % (m as u128)) as i128;
    proof {
        let q: int = if m == 0x100 { 0x100_0000_0000_0000 } else if m == 0x1_0000 { 0x1_0000_0000_0000 } else if m == 0x1_0000_0000 { 0x1_0000_0000 } else { 1 };
        assert(m as int * q == two64()) by {
            if m == 0x100 { assert(0x100 * 0x100_0000_0000_0000 == 0x1_0000_0000_0000_0000int); }
            else if m == 0x1_0000 { assert(0x1_0000 * 0x1_0000_0000_0000 == 0x1_0000_0000_0000_0000int); }
            else if m == 0x1_0000_0000 { assert(0x1_0000_0000 * 0x1_0000_0000 == 0x1_0000_0000_0000_0000int); }
        }
        vstd::arithmetic::div_mod::lemma_mod_mod(k as int, m as int, q);
        assert(kk as int == (k as int % two64()) % (m as int));
    }
    kk
}

/// `p_imm`.
fn p_imm_x(i: Instr, pc: u64, n: u64, a: &AbsState, j: usize, b: &AbsState, out: &mut Vec<LFX>)
    requires a@.gpr.len() == 16,
    ensures vlf(final(out)@) == vlf(old(out)@) + p_imm(i, pc, n as nat, a@, j as int, b@),
{
    let ghost o0 = vlf(out@);
    match (jrel_x(i, pc, n, j), a.cmp) {
        (Some(r), Some(CmpFact::Cmp { w, a: x, b: Opnd::Imm(k) })) => if fits_w_x(a.gpr[gpr_ix(x)], w) {
            let kk = kmod_x(k, w);
            imm_x(r, x, kk, out);
        },
        (Some(r), Some(CmpFact::Test { w, a: x })) | (Some(r), Some(CmpFact::Res { w, a: x })) =>
            if !matches!(w, Width::W8) && matches!(r, Rel::Eq) && fits_w_x(a.gpr[gpr_ix(x)], w) { imm_x(Rel::Eq, x, 0, out); },
        _ => {},
    }
    proof { assert(vlf(out@) =~= o0 + p_imm(i, pc, n as nat, a@, j as int, b@)); }
}

/// `tst_t`.
fn tst_t_x(w: Width, km: u64) -> (t: u8)
    requires w != Width::W16,
    ensures t as nat == tst_t(w, km), t <= 64,
{
    let (t, _) = crate::gdom_eff_x::tzc_x(!km);
    let b: u8 = match w { Width::W1 => 8, Width::W2 => 16, Width::W4 => 32, _ => 64 };
    if t <= b { t } else { b }
}

/// `p_tst`.
fn p_tst_x(i: Instr, pc: u64, n: u64, a: &AbsState, j: usize) -> (r: Vec<LCX>)
    requires a@.gpr.len() == 16,
    ensures vlc(r@) == p_tst(i, pc, n as nat, a@, j as int),
{
    let mut out: Vec<LCX> = Vec::new();
    match (jrel_x(i, pc, n, j), a.cmp) {
        (Some(r), Some(CmpFact::TestK { w, a: x, k })) => if !matches!(w, Width::W16) && uvl_x(a.gpr[gpr_ix(x)]) {
            let kk = kmod_x(k, w);
            proof { assert(kk < wmod(w)); }
            let km = kk as u64;
            let t = tst_t_x(w, km);
            if matches!(r, Rel::Eq) && t >= 1 {
                out.push(LCX { ts: t1(EV::Pre(Var::G(x)), 1), t, r: 0 });
            } else if matches!(r, Rel::Ne) && km == 1 {
                out.push(LCX { ts: t1(EV::Pre(Var::G(x)), 1), t: 1, r: 1 });
            }
        },
        _ => {},
    }
    proof { assert(vlc(out@) =~= p_tst(i, pc, n as nat, a@, j as int)); }
    out
}

/// `rel_ev`.
fn rel_ev_x(r: &Rel, x: EV, y: EV, out: &mut Vec<LFX>)
    ensures vlf(final(out)@) == vlf(old(out)@) + rel_ev(*r, x, y),
{
    let ghost o = vlf(out@);
    match r {
        Rel::Lt => push_lf(out, t2(x, 1, y, -1), 1),
        Rel::Le => push_lf(out, t2(x, 1, y, -1), 0),
        Rel::Gt => push_lf(out, t2(y, 1, x, -1), 1),
        Rel::Ge => push_lf(out, t2(y, 1, x, -1), 0),
        Rel::Eq => {
            push_lf(out, t2(x, 1, y, -1), 0);
            push_lf(out, t2(y, 1, x, -1), 0);
        },
        _ => {},
    }
    proof { assert(vlf(out@) =~= o + rel_ev(*r, x, y)); }
}

/// `cmov_mm`.
fn cmov_mm_x(c: Cond, p: Var, q: Var, d: Gpr, y: Gpr, out: &mut Vec<LFX>)
    ensures vlf(final(out)@) == vlf(old(out)@) + cmov_mm(c, p, q, d, y),
{
    let ghost o = vlf(out@);
    let (pd, ad, ay) = (EV::Post(Var::G(d)), EV::Pre(Var::G(d)), EV::Pre(Var::G(y)));
    let x1 = if eq_var(p, Var::G(y)) { pd } else { ad };
    let y1 = if eq_var(q, Var::G(y)) { pd } else { ad };
    let x2 = if eq_var(p, Var::G(d)) { pd } else { ay };
    let y2 = if eq_var(q, Var::G(d)) { pd } else { ay };
    rel_ev_x(&weak_x(rel_of_x(c, true)), x1, y1, out);
    rel_ev_x(&weak_x(rel_of_x(c, false)), x2, y2, out);
    proof { assert(vlf(out@) =~= o + cmov_mm(c, p, q, d, y)); }
}

/// Both variables of a compare read their unsigned values after the edge (`uvl`).
fn both_uvl(b: &AbsState, p: Var, q: Var) -> (r: bool)
    requires b@.gpr.len() == 16,
    ensures r == (uvl(var_av(b@.gpr, b@.stk, p)) && uvl(var_av(b@.gpr, b@.stk, q))),
{
    uvl_x(var_av_x(&b.gpr, &b.stk, p)) && uvl_x(var_av_x(&b.gpr, &b.stk, q))
}

pub fn p_edge_x(i: Instr, pc: u64, n: u64, a: &AbsState, j: usize, b: &AbsState) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == p_edge(i, pc, n as nat, a@, j as int, b@),
{
    if b.gpr.len() != 16 || a.gpr.len() != 16 {
        return None;
    }
    let mut pi: Vec<LFX> = Vec::new();
    assert(vlf(pi@) =~= Seq::<LF<EV>>::empty());
    match jrel_x(i, pc, n, j) {
        Some(r) => match cmp_vars_x(a.cmp) {
            Some((p, q)) => if both_uvl(b, p, q) {
                rel_lf_x(&r, p, q, &mut pi);
            },
            None => match zvar_x(a.cmp) {
                Some(x) => if matches!(r, Rel::Eq) && uv_x(b.gpr[gpr_ix(x)]) {
                    push_lf(&mut pi, t1(EV::Post(Var::G(x)), 1), 0);
                },
                None => {},
            },
        },
        None => match i {
            Instr::Cmov { c, w: Width::W8, dst, src: Opnd::Reg(y) } => match cmp_vars_x(a.cmp) {
                Some((p, q)) => if cmov_pair_x(cmp_vars_x(a.cmp), dst, y) && both_uvl(b, p, q) {
                    rel_lf_x(&weak_x(rel_of_x(c, false)), p, q, &mut pi);
                    if a.gpr.len() == 16 && both_uvl(a, p, q) {
                        cmov_mm_x(c, p, q, dst, y, &mut pi);
                    }
                },
                None => {},
            },
            _ => {},
        },
    }
    proof { assert(vlf(pi@) =~= edge_pi(i, pc, n as nat, a@, j as int, b@)); }
    match (jrel_x(i, pc, n, j), a.cmp) {
        (Some(r), Some(CmpFact::Car { a: x, b: o, sub })) => {
            let ok = match o { Opnd::Reg(y) => uvl_x(b.gpr[gpr_ix(y)]), _ => true };
            if uvl_x(b.gpr[gpr_ix(x)]) && ok { car_x(r, x, o, sub, &mut pi); }
        },
        _ => {},
    }
    p_imm_x(i, pc, n, a, j, b, &mut pi);
    let r = PremX { pi, pe: Vec::new(), pc: p_tst_x(i, pc, n, a, j) };
    proof {
        let e = p_edge(i, pc, n as nat, a@, j as int, b@);
        assert(r@.pi =~= e.pi);
        assert(r@.pe =~= e.pe);
        assert(r@.pc =~= e.pc);
    }
    Some(r)
}

pub fn ne_lin_x(i: Instr, pc: u64, n: u64, a: &AbsState, j: usize, b: &AbsState) -> (r: Option<Option<LFX>>)
    ensures r matches Some(d) ==> ne_view(d) == ne_lin(i, pc, n as nat, a@, j as int, b@),
{
    if b.gpr.len() != 16 {
        return None;
    }
    match jrel_x(i, pc, n, j) {
        Some(Rel::Ne) => match cmp_vars_x(a.cmp) {
            Some((p, q)) => if both_uvl(b, p, q) { Some(Some(LFX { ts: t2(EV::Post(p), 1, EV::Post(q), -1), c: 0 })) } else { Some(None) },
            None => match zvar_x(a.cmp) {
                Some(x) => if uv_x(b.gpr[gpr_ix(x)]) { Some(Some(LFX { ts: t1(EV::Post(Var::G(x)), 1), c: 0 })) } else { Some(None) },
                None => match a.cmp {
                    Some(CmpFact::Cmp { w, a: x, b: Opnd::Imm(k) }) => if fits_w_x(b.gpr[gpr_ix(x)], w) {
                        let kk = kmod_x(k, w);
                        Some(Some(LFX { ts: t1(EV::Post(Var::G(x)), 1), c: -kk }))
                    } else { Some(None) },
                    _ => Some(None),
                },
            },
        },
        _ => Some(None),
    }
}

} // verus!
