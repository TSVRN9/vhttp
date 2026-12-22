//! CT-ASM GDOM (docs/design/ct-asm.md §16.5, fill G4): the composition, proved from the lemma statements
//! (`st_gdom()`): the obligation `g_steps`, one covered edge (`st_gedge`) and the seed (`st_gseed`).
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_cert::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_sound::*;
#[cfg(verus_keep_ghost)]
use crate::isa::Instr;
#[cfg(verus_keep_ghost)]
use crate::judge::insn_at;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::rel::nu;
#[cfg(verus_keep_ghost)]
use crate::sem::{step, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sound::{agree, at_pc, at_succ, desc, val_ok, Frame};
#[cfg(verus_keep_ghost)]
use crate::gdom_arith::lemma_jprem_at;
#[cfg(verus_keep_ghost)]
use crate::isa::gpr_index;
#[cfg(verus_keep_ghost)]
use crate::rel::Var;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::pub_at;
#[cfg(verus_keep_ghost)]
use crate::sound::lanes_eq;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::ctx_of;

verus! {

/// Successor `j`'s premises hold, and its `ne_lin` is nonzero (L4 to L9, L1's `pcat`).
pub proof fn lemma_gprem_holds(e: Env, f: Frame, pc: u64, a: AbsSt, ga: GRelS, s: MState, i: Instr, n: nat,
    succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires st_gdom(), gctx(e, f, pc, a, s, i, n, succ, t, j), grel_ok(e, f, a, ga, s),
    ensures
        prem_holds(nu2(e, f, a, s, succ[j].1, t), gprem(e, i, pc, n, a, ga, j, succ[j].1)),
        ne_ok(nu2(e, f, a, s, succ[j].1, t), ne_lin(i, pc, n, a, j, succ[j].1)),
{
    let b = succ[j].1;
    let n2 = nu2(e, f, a, s, b, t);
    assert(desc(e, f, b, t));
    assert(prem_holds(n2, p_pre(ga)));
    assert(prem_holds(n2, p_frame(e, i, pc, n, a, b)));
    assert(prem_holds(n2, p_xfer(e, i, pc, n, a, b)));
    assert(prem_holds(n2, p_edge(i, pc, n, a, j, b)));
    crate::gdom_bor::lemma_p_bor(e, f, pc, a, ga, s, i, n, succ, t, j);
    let o = crate::gdom_bor::p_bor(i, pc, n, a, ga, j);
    assert(prem_holds(n2, p_bound(a, b)));
    assert(prem_holds(n2, p_rem(i, a, b)));
    let p1 = pcat(p_bound(a, b), p_rem(i, a, b));
    assert(prem_holds(n2, p1));
    let p2 = pcat(o, p1);
    assert(prem_holds(n2, p2));
    let p3 = pcat(p_edge(i, pc, n, a, j, b), p2);
    assert(prem_holds(n2, p3));
    let p4 = pcat(p_xfer(e, i, pc, n, a, b), p3);
    assert(prem_holds(n2, p4));
    let p5 = pcat(p_frame(e, i, pc, n, a, b), p4);
    assert(prem_holds(n2, p5));
    assert(prem_holds(n2, gprem(e, i, pc, n, a, ga, j, b)));
}

/// The obligation (§16.5).
pub proof fn lemma_g_steps(e: Env)
    requires st_gdom(),
    ensures g_steps(e),
{
    assert forall|f: Frame, pc: u64, a: AbsSt, ga: GRelS, s: MState| #[trigger] g_one(e, f, pc, a, ga, s) by {
        if let Some((i, n)) = insn_at(e.img, pc) {
            if let Some(succ) = post(e, i, pc, n, a) {
                if at_pc(e, f, pc, s) && desc(e, f, a, s) && crate::rel::rel_ok(e, f, a, s) && grel_ok(e, f, a, ga, s) {
                    if let StepOut::Next(t, ev) = step(ctx_of(e.img, e.seed, f.b), s) {
                        assert forall|j: int| #[trigger] at_succ(e, f, succ, j, t) implies
                            prem_holds(nu2(e, f, a, s, succ[j].1, t), gprem(e, i, pc, n, a, ga, j, succ[j].1))
                            && ne_ok(nu2(e, f, a, s, succ[j].1, t), ne_lin(i, pc, n, a, j, succ[j].1)) by {
                            lemma_gprem_holds(e, f, pc, a, ga, s, i, n, succ, t, j);
                        }
                    }
                }
            }
        }
    }
}

/// A target entry's facts and congruences hold after the step: each follows from the premises `q` (which hold
/// under `nu2`) by its witness, and means in `c` what it means in `b` (L2, L3, L4).
pub proof fn lemma_tgt(e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, c: AbsSt, t: MState, q: Prem, gt: GRelS,
    fw: Seq<FWit>, cw: Seq<CWit>)
    requires st_gdom(), desc(e, f, b, t), prem_holds(nu2(e, f, a, s, b, t), q), tgt_cov(q, b, c, gt, fw, cw),
    ensures grel_ok(e, f, c, gt, t),
{
    let n2 = nu2(e, f, a, s, b, t);
    let nc = nu(e, f, c, t);
    assert forall|q2: int| 0 <= q2 < gt.fs.len() implies gholds(nc, #[trigger] gt.fs[q2]) by {
        assert(tgt_ok(b, c, gt.fs[q2].ts) && farkas_ok(q, fw[q2], lpost(gt.fs[q2])));
        assert(gholds(n2, lpost(gt.fs[q2])));
        assert(glin(n2, post_ts(gt.fs[q2].ts)) == glin(nc, gt.fs[q2].ts));
    }
    assert forall|q2: int| 0 <= q2 < gt.cs.len() implies gcong(nc, #[trigger] gt.cs[q2]) by {
        assert(ctgt_ok(b, c, gt.cs[q2].ts) && cwit_ok(q, cw[q2], cpost(gt.cs[q2])));
        assert(gcong(n2, cpost(gt.cs[q2])));
        crate::gdom_edge::lemma_cong_mean(e, f, a, s, b, c, t, gt.cs[q2]);
    }
}

/// `lemma_nar1_ok`'s pointer case: the premise reads `v`'s representative `n` of `y`, and `[w.lo, w.hi]` (no lower
/// than `v`'s window) holds it, so the narrowed window names `y` at the same offset.
proof fn lemma_nar1_ptr(f: Frame, n: int, v: AbsVal, r: Region, y: u64, w: Narrow)
    requires
        v.kind == Kind::Ptr(r), !(r is Len), val_ok(f, v, y), n == crate::rel::rep(f, v, y),
        v.range.lo <= w.lo <= n, v.range.hi <= w.hi || n <= w.hi,
    ensures
        val_ok(f, AbsVal { range: Range { lo: w.lo, hi: w.hi, lt: v.range.lt }, ..v }, y),
        n == crate::rel::rep(f, AbsVal { range: Range { lo: w.lo, hi: w.hi, lt: v.range.lt }, ..v }, y),
{
    // The representative is the least offset in the window naming `y`: at most `val_ok`'s, so `lt` holds.
    let m = crate::elf::two64();
    let o = choose|o: int| #[trigger] crate::sound::ptr_off(f, r, o, y) && v.range.lo <= o <= v.range.hi
        && crate::sound::lt_ok(f, v.range.lt, o);
    let bs = crate::sound::base(f, r);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(bs + o, m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(o - v.range.lo, m);
    let (qq, k) = ((bs + o) / m, (o - v.range.lo) / m);
    assert(y as int == (bs + o) % m);
    assert(y as int - bs - v.range.lo == m * (-qq) + (o - v.range.lo));
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-qq, o - v.range.lo, m);
    vstd::arithmetic::div_mod::lemma_mod_bound(o - v.range.lo, m);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(o - v.range.lo, m);
    let o2 = v.range.lo + (o - v.range.lo) % m;
    assert(n == o2);
    assert(o2 == o - m * k);
    assert(o2 <= o) by (nonlinear_arith) requires k >= 0, m > 0, o2 == o - m * k;
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-k, bs + o, m);
    assert(bs + o2 == m * (-k) + (bs + o));
    assert(crate::sound::ptr_off(f, r, o2, y));
    assert(crate::sound::lt_ok(f, v.range.lt, o2));
    assert(w.lo <= o2 <= w.hi);
    // the narrowed window's representative: `v.range.lo <= w.lo <= o2 < v.range.lo + 2^64`
    assert(y as int - bs - w.lo == m * (k - qq) + (o2 - w.lo));
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(k - qq, o2 - w.lo, m);
    vstd::arithmetic::div_mod::lemma_small_mod((o2 - w.lo) as nat, m as nat);
    assert(crate::rel::rep(f, AbsVal { range: Range { lo: w.lo, hi: w.hi, lt: v.range.lt }, ..v }, y) == o2);
}

/// `nar1`'s signed window (NUMB5): it starts no lower than `v`'s, so `y`'s representative `r` stays the one in it.
#[verifier::spinoff_prover]
proof fn lemma_nar1_neg(f: Frame, r: int, v: AbsVal, y: u64, w: Narrow)
    requires v.kind is Num, val_ok(f, v, y), r == crate::rel::rep(f, v, y), w.lo < 0, v.range.lo <= w.lo,
        v.range.hi < v.range.lo + crate::taint_ops::two64(), w.lo <= r, v.range.hi <= w.hi || r <= w.hi,
    ensures ({ let z = AbsVal { range: Range { lo: w.lo, hi: w.hi, lt: v.range.lt }, ..v }; val_ok(f, z, y) && r == crate::rel::rep(f, z, y) }),
{
    let m = crate::taint_ops::two64();
    let z = AbsVal { range: Range { lo: w.lo, hi: w.hi, lt: v.range.lt }, ..v };
    crate::sound_rel::lemma_rep_num(f, v, v, y);
    crate::sound_val::lemma_win_val(f, v, y);
    assert(crate::sound::win_at(f, z.range, r));
    reveal(crate::sound::num_win);
    if r == y as int {
        vstd::arithmetic::div_mod::lemma_small_mod((y as int - w.lo) as nat, m as nat);
    } else {
        assert(y as int - w.lo == m * 1 + (r - w.lo));
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(1, r - w.lo, m);
        vstd::arithmetic::div_mod::lemma_small_mod((r - w.lo) as nat, m as nat);
    }
}

/// One narrowed window: `nar_ok` bounds `w.r`'s value `y` (`n2` reads it), so its new window holds it.
proof fn lemma_nar1_ok(f: Frame, n2: spec_fn(EV) -> int, b: AbsSt, y: u64, q: Prem, w: Narrow)
    requires
        prem_holds(n2, q), nar_ok(q, b, w), val_ok(f, b.gpr[gpr_index(w.r) as int], y),
        n2(EV::Post(Var::G(w.r))) == crate::rel::rep(f, b.gpr[gpr_index(w.r) as int], y),
    ensures val_ok(f, nar1(b, w), y), n2(EV::Post(Var::G(w.r))) == crate::rel::rep(f, nar1(b, w), y),
{
    let x = EV::Post(Var::G(w.r));
    let (gh, gl) = (LF { ts: seq![(x, 1int)], c: -(w.hi as int) }, LF { ts: seq![(x, -1int)], c: w.lo as int });
    let v = b.gpr[gpr_index(w.r) as int];
    reveal(nar_ok);
    if !(v.range.hi <= w.hi) { crate::gdom_arith::lemma_farkas_at(n2, q, w.fh, gh); }
    crate::gdom_arith::lemma_farkas_at(n2, q, w.fl, gl);
    crate::gdom_edge::lemma_glin1(n2, x, 1);
    crate::gdom_edge::lemma_glin1(n2, x, -1);
    match v.kind {
        Kind::Ptr(r) => lemma_nar1_ptr(f, n2(x), v, r, y, w),
        _ => if w.lo < 0 {
            lemma_nar1_neg(f, n2(x), v, y, w);
            assert(nar1(b, w) == (AbsVal { range: Range { lo: w.lo, hi: w.hi, lt: v.range.lt }, ..v }));
        } else {
            if v.range.lo < 0 {
                // A signed window: the premises read `num_rep`, which `w.lo >= 0` makes `y` itself.
                crate::sound_rel::lemma_rep_num(f, v, v, y);
                crate::sound_val::lemma_win_val(f, v, y);
            }
            assert(n2(x) == y as int);
            if v.range.lo >= 0 { assert(y <= v.range.hi); } else { assert(n2(x) <= v.range.hi); }
            assert(w.lo <= y <= w.hi);
            assert(crate::sound::lt_ok(f, v.range.lt, y as int));
            assert(nar1(b, w).kind is Num && nar1(b, w).range.lo >= 0);
            assert(0 <= y as int - w.lo < crate::taint_ops::two64());
            vstd::arithmetic::div_mod::lemma_small_mod((y as int - w.lo) as nat, crate::taint_ops::two64() as nat);
            assert(crate::rel::rep(f, nar1(b, w), y) == y as int);
        },
    }
}

/// J's window use: a successor described by `b` is described by `b` with each `nar_ok` window of `ws` narrowed.
pub proof fn lemma_wnar_desc(e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, t: MState, q: Prem, ws: Seq<Narrow>)
    requires
        st_gdom(), desc(e, f, b, t), prem_holds(nu2(e, f, a, s, b, t), q),
        forall|x: int| 0 <= x < ws.len() ==> nar_ok(q, b, #[trigger] ws[x]),
    ensures desc(e, f, wnar(b, ws), t),
    decreases ws.len(),
{
    if ws.len() > 0 {
        assert(nar_ok(q, b, ws[ws.len() - 1]));
        assert forall|x: int| 0 <= x < ws.drop_last().len() implies nar_ok(q, b, #[trigger] ws.drop_last()[x]) by {
            assert(ws.drop_last()[x] == ws[x]);
        }
        lemma_wnar_desc(e, f, a, s, b, t, q, ws.drop_last());
        let w = ws.last();
        crate::seed_wit::lemma_gpr_of(w.r);
        let ix = gpr_index(w.r) as int;
        assert(val_ok(f, b.gpr[ix], t.gpr[ix]));
        lemma_nar1_ok(f, nu2(e, f, a, s, b, t), b, t.gpr[ix], q, w);
        crate::sound_fact::lemma_desc_set(e, f, wnar(b, ws.drop_last()), ws.last().r, nar1(b, ws.last()), t);
    }
}

/// A narrowed window reads each variable as `b` does (NUMB3): a narrowed register's representative is the same
/// under both (`lemma_nar1_ok`), so the target's facts may be compared with `wnar(b, ws)` (`gedge_ok`).
pub proof fn lemma_wnar_val(e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, t: MState, q: Prem, ws: Seq<Narrow>, v: Var)
    requires
        desc(e, f, b, t), prem_holds(nu2(e, f, a, s, b, t), q),
        forall|x: int| 0 <= x < ws.len() ==> nar_ok(q, b, #[trigger] ws[x]),
    ensures crate::rel::val(e, f, wnar(b, ws), t, v) == crate::rel::val(e, f, b, t, v),
    decreases ws.len(),
{
    if ws.len() > 0 {
        assert forall|x: int| 0 <= x < ws.drop_last().len() implies nar_ok(q, b, #[trigger] ws.drop_last()[x]) by {
            assert(ws.drop_last()[x] == ws[x]);
        }
        lemma_wnar_val(e, f, a, s, b, t, q, ws.drop_last(), v);
        lemma_wnar_len(b, ws.drop_last());
        let w = ws.last();
        assert(nar_ok(q, b, ws[ws.len() - 1]));
        crate::seed_wit::lemma_gpr_of(w.r);
        let ix = gpr_index(w.r) as int;
        if let Var::G(r) = v {
            crate::seed_wit::lemma_gpr_of(r);
            if gpr_index(r) as int == ix {
                let y = t.gpr[ix];
                lemma_nar1_ok(f, nu2(e, f, a, s, b, t), b, y, q, w);
            }
        }
    }
}

/// `wnar` reads every variable as `b` does (`lemma_wnar_val`).
pub proof fn lemma_wnar_nu2(e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, t: MState, q: Prem, ws: Seq<Narrow>)
    requires
        desc(e, f, b, t), prem_holds(nu2(e, f, a, s, b, t), q),
        forall|x: int| 0 <= x < ws.len() ==> nar_ok(q, b, #[trigger] ws[x]),
    ensures nu2(e, f, a, s, wnar(b, ws), t) == nu2(e, f, a, s, b, t),
{
    assert forall|x: EV| #[trigger] nu2(e, f, a, s, wnar(b, ws), t)(x) == nu2(e, f, a, s, b, t)(x) by {
        if let EV::Post(v) = x { lemma_wnar_val(e, f, a, s, b, t, q, ws, v); }
    }
    assert(nu2(e, f, a, s, wnar(b, ws), t) =~= nu2(e, f, a, s, b, t));
}

/// `wnar` keeps the register count.
pub proof fn lemma_wnar_len(b: AbsSt, ws: Seq<Narrow>)
    requires b.gpr.len() == 16,
    ensures wnar(b, ws).gpr.len() == 16,
    decreases ws.len(),
{
    if ws.len() > 0 { lemma_wnar_len(b, ws.drop_last()); crate::seed_wit::lemma_gpr_of(ws.last().r); }
}

/// A pair agreeing at `b` agrees at `b` with windows narrowed (`nar1` keeps the lanes).
pub proof fn lemma_wnar_agree(e: Env, f: Frame, b: AbsSt, ws: Seq<Narrow>, t1: MState, t2: MState)
    requires agree(e, f, b, t1, t2), b.gpr.len() == 16,
    ensures agree(e, f, wnar(b, ws), t1, t2),
    decreases ws.len(),
{
    if ws.len() > 0 {
        lemma_wnar_agree(e, f, b, ws.drop_last(), t1, t2);
        lemma_wnar_len(b, ws.drop_last());
        let c = wnar(b, ws.drop_last());
        let d = wnar(b, ws);
        crate::seed_wit::lemma_gpr_of(ws.last().r);
        assert forall|k: int| 0 <= k < 16 implies lanes_eq((#[trigger] d.gpr[k]).sec, t1.gpr[k], t2.gpr[k]) by {
            if k != gpr_index(ws.last().r) as int {
                assert(d.gpr[k] == c.gpr[k]);
            } else {
                assert(d.gpr[k].sec == b.gpr[k].sec);
            }
            assert(lanes_eq(b.gpr[k].sec, t1.gpr[k], t2.gpr[k]));
        }
        assert forall|r: Region, o: int| #[trigger] pub_at(d, r, o) ==> pub_at(c, r, o) by {}
    }
}

/// One covered edge (`st_gedge`'s body).
pub proof fn lemma_gedge1(e: Env, f: Frame, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, k: int, s: MState, i: Instr, n: nat,
    succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires
        st_gdom(), 0 <= k < at.len(), g.len() == at.len(), gok_at(e, at, g, k),
        gctx(e, f, at[k].0, at[k].1@, s, i, n, succ, t, j), grel_ok(e, f, at[k].1@, g[k].rel@, s),
    ensures
        match g[k].wit@[j] {
            EdgeWit::Dead { .. } => false,
            EdgeWit::To { k: k2, ws, .. } => (k2 as int) < at.len() && at[k2 as int].0 == succ[j].0
                && grel_ok(e, f, at[k2 as int].1@, g[k2 as int].rel@, t) && desc(e, f, wnar(succ[j].1, ws@), t),
        },
{
    let (pc, a, b) = (at[k].0, at[k].1@, succ[j].1);
    let n2 = nu2(e, f, a, s, b, t);
    let p = gprem(e, i, pc, n, a, g[k].rel@, j, b);
    lemma_gprem_holds(e, f, pc, a, g[k].rel@, s, i, n, succ, t, j);
    assert(gedge_ok(e, at, g, k, i, n, succ, j));
    match g[k].wit@[j] {
        EdgeWit::Dead { w, js, j2 } => {
            lemma_jprem_at(n2, p, js@);
            let q = j2_prem(jprem(p, js@), ne_lin(i, pc, n, a, j, b), j2);
            assert(prem_holds(n2, q));
            assert(farkas_dead(q, w));
        },
        EdgeWit::To { k: k2, j2, js, ws, fw, cw } => {
            lemma_jprem_at(n2, p, js@);
            let q = j2_prem(jprem(p, js@), ne_lin(i, pc, n, a, j, b), j2);
            assert(prem_holds(n2, q));
            lemma_wnar_desc(e, f, a, s, b, t, q, ws@);
            lemma_wnar_nu2(e, f, a, s, b, t, q, ws@);
            lemma_tgt(e, f, a, s, wnar(b, ws@), at[k2 as int].1@, t, q, g[k2 as int].rel@, fw@, cw@);
        },
    }
}

/// `st_gedge`.
pub proof fn lemma_gedge(e: Env)
    requires st_gdom(),
    ensures st_gedge(e),
{
    assert forall|f: Frame, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, k: int, s: MState, i: Instr, n: nat,
        succ: Seq<(u64, AbsSt)>, t: MState, j: int|
        #![trigger gok_at(e, at, g, k), gctx(e, f, at[k].0, at[k].1@, s, i, n, succ, t, j)]
        (0 <= k < at.len() && g.len() == at.len() && gok_at(e, at, g, k) && gctx(e, f, at[k].0, at[k].1@, s, i, n, succ, t, j)
            && grel_ok(e, f, at[k].1@, g[k].rel@, s)) implies match g[k].wit@[j] {
                EdgeWit::Dead { .. } => false,
                EdgeWit::To { k: k2, ws, .. } => (k2 as int) < at.len() && at[k2 as int].0 == succ[j].0
                    && grel_ok(e, f, at[k2 as int].1@, g[k2 as int].rel@, t) && desc(e, f, wnar(succ[j].1, ws@), t),
            } by {
        lemma_gedge1(e, f, at, g, k, s, i, n, succ, t, j);
    }
}

/// `st_gseed`.
pub proof fn lemma_gseed(e: Env)
    requires st_gdom(),
    ensures st_gseed(e),
{
    assert forall|f: Frame, sym: u64, seed: crate::seed::Seed, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, w: Option<EdgeWit>, s: MState|
        #![trigger gseed_ok(sym, seed, at, g, w), desc(e, f, crate::judge::seed_state(seed), s)]
        (gseed_ok(sym, seed, at, g, w) && desc(e, f, crate::judge::seed_state(seed), s) && e.seed == seed
            && crate::seed::entry_ok(e.img, f.b, sym, f.ret, seed, e.depth, s) && f == crate::sound::frame_of(seed, f.b, f.ret, s)) implies match w {
            Some(EdgeWit::To { k, .. }) => (k as int) < at.len() && grel_ok(e, f, at[k as int].1@, g[k as int].rel@, s),
            _ => false,
        } by {
        let s0 = crate::judge::seed_state(seed);
        if let Some(EdgeWit::To { k, j2, fw, cw, .. }) = w {
            let n2 = nu2(e, f, s0, s, s0, s);
            assert(prem_holds(n2, p_bound(s0, s0)));
            lemma_seed_links(e, f, sym, seed, s);
            assert(prem_holds(n2, p_link(s0, seed.views@, seed.stack_args as nat)));
            lemma_tgt(e, f, s0, s, s0, at[k as int].1@, s, seed_prem(seed), g[k as int].rel@, fw@, cw@);
        }
    }
}

/// C5: a root's entry state holds the seed's links (`seed::view_at`: an `At(l, z)` view's length is the count at `l`
/// times `z`; `frame_of` takes the views at entry).
proof fn lemma_seed_links(e: Env, f: Frame, sym: u64, seed: crate::seed::Seed, s: MState)
    requires
        desc(e, f, crate::judge::seed_state(seed), s), e.seed == seed,
        crate::seed::entry_ok(e.img, f.b, sym, f.ret, seed, e.depth, s), f == crate::sound::frame_of(seed, f.b, f.ret, s),
    ensures prem_holds(nu2(e, f, crate::judge::seed_state(seed), s, crate::judge::seed_state(seed), s),
        p_link(crate::judge::seed_state(seed), seed.views@, seed.stack_args as nat)),
{
    let vs = seed.views@;
    let sa = seed.stack_args as nat;
    crate::sound::lemma_frame_of(seed, f.b, f.ret, s);
    crate::sound_entry::lemma_views_len(seed);
    assert forall|k: int| 0 <= k < vs.len() implies #[trigger] crate::gdom_edge::link_pre(e, f, s, vs[k], k, sa) by {
        reveal(crate::sound::va);
        assert(crate::seed::view_at(s, vs[k]) is Some);
        if let crate::seed::ViewLen::At(crate::seed::Loc::Stack(o), z) = vs[k].len {
            // the slot `o` the seed reads the count from is the frame's stack slot `o` (`rsp0 == rsp(s)`)
            assert(crate::sound::addr(f, crate::taint::Region::Stack, o as int) == crate::seed::wrap(crate::seed::rsp(s) + o));
        }
    }
    crate::gdom_edge::lemma_links(e, f, crate::judge::seed_state(seed), s, vs, sa);
}

/// The domain's three results from L1 to L9: what the cutover's soundness proof uses (integration calls it after
/// `lemma_st_gdom`).
pub proof fn lemma_gdom(e: Env)
    requires st_gdom(),
    ensures g_steps(e), st_gedge(e), st_gseed(e),
{
    lemma_g_steps(e);
    lemma_gedge(e);
    lemma_gseed(e);
}

/// L1 to L9, from the fills (G1: `gdom_arith`; G2: `gdom_eff`; G3: `gdom_edge`).
pub proof fn lemma_st_gdom()
    ensures st_gdom(),
{
    crate::gdom_arith::lemma_g1();
    crate::gdom_edge::lemma_p_pre();
    crate::gdom_edge::lemma_gmean();
    crate::gdom_eff::lemma_p_xfer();
    crate::gdom_eff::lemma_p_frame();
    crate::gdom_edge::lemma_p_edge();
    crate::gdom_edge::lemma_p_bound();
    crate::gdom_eff::lemma_p_rem();
}

} // verus!
