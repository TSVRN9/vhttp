//! CT-ASM GDOM, BORROW (docs/design/ct-asm.md §17): the sign of a difference on the `jb`/`jae` after its `sub`.
//! `sub y, x; jb` is LLVM's `n - k` with the compare `n < k` folded in. The old `x` is gone, so L7 has no compare to
//! read, and the result may be negative (`len - k`), so C1's unsigned form does not apply either. The borrow alone
//! does not give the sign: the entry's facts must say `x + y >= 0` (the old `x` was not negative), read here as a fact
//! `-x - y + c <= 0`, `c >= 0`. CF is `x + y >= 2^64` on the raw values (SDM SUB), `x`'s representative `r` is its raw
//! value mod 2^64, so: no borrow gives `r >= 0`; a borrow gives `r <= -1`, when `r + y` stays below 2^64.
use crate::gdom::*;
use crate::isa::*;
use crate::judge_ctl::Rel;
use crate::rel::Var;
use crate::rel_alu::{narrow_x, uv_x};
use crate::rel_x::eq_var;
use crate::taint::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_edge_x::vlf;
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_sound::*;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::rel_of;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::rel_alu::{gi, narrow};
#[cfg(verus_keep_ghost)]
use crate::rel_ref::uv;
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::two64;

verus! {

/// `f` says `x + y >= c >= 0`.
pub open spec fn sum_nn(f: LF<Var>, x: Gpr, y: Gpr) -> bool {
    f.c >= 0 && (f.ts == seq![(Var::G(x), -1int), (Var::G(y), -1int)] || f.ts == seq![(Var::G(y), -1int), (Var::G(x), -1int)])
}

/// A window end below `2^62`: a length plus one such number and another stay below 2^64.
pub open spec fn small_hi(v: AbsVal) -> bool { v.range.hi < 0x4000_0000_0000_0000 }

/// BORROW's fact on edge `j`.
pub open spec fn bor(i: Instr, pc: u64, n: nat, a: AbsSt, ga: GRelS, j: int) -> Seq<LF<EV>> {
    match (jrel(i, pc, n, j), a.cmp) {
        (Some(r), Some(CmpFact::Car { a: x, b: Opnd::Reg(y), sub: true })) =>
            if mrep(a.gpr[gi(x)]) && uv(a.gpr[gi(y)]) && (exists|k: int| 0 <= k < ga.fs.len() && sum_nn(#[trigger] ga.fs[k], x, y)) {
                match r {
                    Rel::Ge => seq![LF { ts: seq![(EV::Pre(Var::G(x)), -1int)], c: 0 }],
                    Rel::Lt => if narrow(a.gpr[gi(x)]) && small_hi(a.gpr[gi(x)]) && small_hi(a.gpr[gi(y)]) {
                        seq![LF { ts: seq![(EV::Pre(Var::G(x)), 1int)], c: 1 }]
                    } else {
                        seq![]
                    },
                    _ => seq![],
                }
            } else {
                seq![]
            },
        _ => seq![],
    }
}

pub open spec fn p_bor(i: Instr, pc: u64, n: nat, a: AbsSt, ga: GRelS, j: int) -> Prem {
    Prem { pi: bor(i, pc, n, a, ga, j), pe: seq![], pc: seq![] }
}

/// The sign from the borrow: `r = xv + 2^64·k`, `r + yv >= 0`.
proof fn lemma_sign(r: int, xv: int, yv: int, k: int)
    requires 0 <= xv < two64(), 0 <= yv < two64(), r == xv + two64() * k, r + yv >= 0,
    ensures
        xv + yv < two64() ==> r >= 0,
        xv + yv >= two64() && r + yv < two64() ==> r <= -1,
{
    if k >= 0 {
        assert(two64() * k >= 0) by (nonlinear_arith) requires k >= 0;
    } else {
        assert(two64() * k <= -two64()) by (nonlinear_arith) requires k <= -1;
    }
}

/// The entry fact's meaning.
proof fn lemma_sum(e: Env, f: Frame, a: AbsSt, ga: GRelS, s: MState, x: Gpr, y: Gpr)
    requires grel_ok(e, f, a, ga, s), exists|k: int| 0 <= k < ga.fs.len() && sum_nn(#[trigger] ga.fs[k], x, y),
    ensures val(e, f, a, s, Var::G(x)) + val(e, f, a, s, Var::G(y)) >= 0,
{
    let k = choose|k: int| 0 <= k < ga.fs.len() && sum_nn(#[trigger] ga.fs[k], x, y);
    let nn = nu(e, f, a, s);
    assert(gholds(nn, ga.fs[k]));
    let (p, q) = (ga.fs[k].ts[0], ga.fs[k].ts[1]);
    assert(ga.fs[k].ts.drop_last() =~= seq![p]);
    assert(seq![p].drop_last() =~= Seq::<(Var, int)>::empty());
    reveal_with_fuel(glin, 3);
}

/// BORROW holds over the step.
#[verifier::spinoff_prover]
pub proof fn lemma_p_bor(e: Env, f: Frame, pc: u64, a: AbsSt, ga: GRelS, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j), grel_ok(e, f, a, ga, s),
    ensures prem_holds(nu2(e, f, a, s, succ[j].1, t), p_bor(i, pc, n, a, ga, j)),
{
    let l = bor(i, pc, n, a, ga, j);
    let n2 = nu2(e, f, a, s, succ[j].1, t);
    if l.len() > 0 {
        let r = jrel(i, pc, n, j)->Some_0;
        let (x, y) = (a.cmp->Some_0->Car_a, a.cmp->Some_0->Car_b->Reg_0);
        let (c, tg) = (i->Jcc_c, i->Jcc_t);
        lemma_flag(e, f, pc, a, s, c, tg, n, succ, t, j, x, y);
        lemma_sum(e, f, a, ga, s, x, y);
        lemma_gpr_of(x);
        lemma_gpr_of(y);
        crate::sound_rel_ref::lemma_val_g(e, f, a, s, y);
        let av = a.gpr[gi(x)];
        let xv = s.gpr[gi(x)];
        let yv = s.gpr[gi(y)];
        let k = crate::gdom_eff::lemma_rep_k(f, av, xv);
        let rx = rep(f, av, xv);
        assert(rx == val(e, f, a, s, Var::G(x)));
        lemma_sign(rx, xv as int, yv as int, k);
        if r is Lt {
            lemma_top(e, f, a, s, x, y);
        }
        crate::gdom_edge::lemma_glin1(n2, EV::Pre(Var::G(x)), 1);
        crate::gdom_edge::lemma_glin1(n2, EV::Pre(Var::G(x)), -1);
        assert(n2(EV::Pre(Var::G(x))) == rx);
        assert(gholds(n2, l[0]));
    }
}

/// Small windows keep the sum below 2^64.
proof fn lemma_top(e: Env, f: Frame, a: AbsSt, s: MState, x: Gpr, y: Gpr)
    requires desc(e, f, a, s), mrep(a.gpr[gi(x)]), narrow(a.gpr[gi(x)]), small_hi(a.gpr[gi(x)]), uv(a.gpr[gi(y)]), small_hi(a.gpr[gi(y)]),
    ensures rep(f, a.gpr[gi(x)], s.gpr[gi(x)]) + s.gpr[gi(y)] < two64(),
{
    lemma_gpr_of(x);
    lemma_gpr_of(y);
    assert(val_ok(f, a.gpr[gi(x)], s.gpr[gi(x)]));
    assert(val_ok(f, a.gpr[gi(y)], s.gpr[gi(y)]));
    crate::gdom_edge::lemma_rep_win(f, a.gpr[gi(x)], s.gpr[gi(x)]);
    crate::gdom_edge::lemma_rep_win(f, a.gpr[gi(y)], s.gpr[gi(y)]);
    if let Kind::Ptr(Region::Len(k)) = a.gpr[gi(x)].kind {
        if k < f.views.len() {
            assert(f.views[k as int].1 <= crate::seed::user_top());
        }
        assert(0 <= base(f, Region::Len(k)) <= crate::seed::user_top());
    }
}

/// CF on the edge is the borrow of the two values.
#[verifier::spinoff_prover]
proof fn lemma_flag(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, c: Cond, tg: u64, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int, x: Gpr, y: Gpr)
    requires
        gctx(e, f, pc, a, s, Instr::Jcc { c, t: tg }, n, succ, t, j), jrel(Instr::Jcc { c, t: tg }, pc, n, j) is Some,
        a.cmp == Some(CmpFact::Car { a: x, b: Opnd::Reg(y), sub: true }),
    ensures ({
        let r = rel_of(c, j == 0);
        (r is Lt || r is Ge) ==> (r is Lt <==> s.gpr[gi(x)] + s.gpr[gi(y)] >= two64())
    }),
{
    hide(crate::judge_post::post);
    hide(crate::sem::step);
    hide(at_pc);
    hide(desc);
    let r = rel_of(c, j == 0);
    crate::gdom_edge::lemma_car_desc(e, f, a, s);
    crate::sound_rel_ref::lemma_jcc_t(e, f, pc, a, s, c, tg, n, succ, t, j);
    lemma_gpr_of(x);
    lemma_gpr_of(y);
    if r is Lt || r is Ge {
        assert(s.flags.cf == Some(r is Lt));
        assert(crate::sound::opv(Opnd::Reg(y), s.gpr) == Some(s.gpr[gi(y)] as int));
        assert(s.flags.cf == Some(crate::sound::car_cf(true, s.gpr[gi(x)] as int, s.gpr[gi(y)] as int))) by { reveal(crate::sound::car_ok); }
    }
}

/// `sum_nn`.
fn sum_nn_x(f: &GF, x: Gpr, y: Gpr) -> (r: bool)
    ensures r == sum_nn(f@, x, y),
{
    if f.c < 0 || f.ts.len() != 2 {
        proof {
            if f@.ts.len() == 2 { assert(f.ts@.len() == 2); }
        }
        return false;
    }
    let ((p, m), (q, k)) = (f.ts[0], f.ts[1]);
    let (vx, vy) = (Var::G(x), Var::G(y));
    let r = m == -1 && k == -1 && ((eq_var(p, vx) && eq_var(q, vy)) || (eq_var(p, vy) && eq_var(q, vx)));
    proof {
        let ts = f@.ts;
        assert(ts.len() == 2 && ts[0] == (p, m as int) && ts[1] == (q, k as int));
        let (u, w) = (seq![(vx, -1int), (vy, -1int)], seq![(vy, -1int), (vx, -1int)]);
        if r {
            assert(ts =~= u || ts =~= w);
        } else {
            assert(ts != u) by { if ts == u { assert(u[0] == (vx, -1int) && u[1] == (vy, -1int)); } }
            assert(ts != w) by { if ts == w { assert(w[0] == (vy, -1int) && w[1] == (vx, -1int)); } }
        }
    }
    r
}

/// Some fact of `g` is `sum_nn`.
fn has_sum(g: &GRel, x: Gpr, y: Gpr) -> (r: bool)
    ensures r == exists|k: int| 0 <= k < g@.fs.len() && sum_nn(#[trigger] g@.fs[k], x, y),
{
    let mut k: usize = 0;
    while k < g.fs.len()
        invariant k <= g.fs.len(), forall|q: int| 0 <= q < k ==> !sum_nn(#[trigger] g@.fs[q], x, y),
        decreases g.fs.len() - k,
    {
        assert(g@.fs[k as int] == g.fs@[k as int]@);
        if sum_nn_x(&g.fs[k], x, y) { return true; }
        k += 1;
    }
    false
}

/// `p_bor`.
pub fn p_bor_x(i: Instr, pc: u64, n: u64, a: &AbsState, g: &GRel, j: usize) -> (r: PremX)
    requires a.gpr@.len() == 16,
    ensures r@ == p_bor(i, pc, n as nat, a@, g@, j as int),
{
    let mut pi: Vec<LFX> = Vec::new();
    match (crate::gdom_edge_x::jrel_x(i, pc, n, j), a.cmp) {
        (Some(r), Some(CmpFact::Car { a: x, b: Opnd::Reg(y), sub: true })) => {
            let (vx, vy) = (a.gpr[crate::post_xv::gpr_ix(x)], a.gpr[crate::post_xv::gpr_ix(y)]);
            if crate::gdom_eff_x::mrep_x(vx) && uv_x(vy) && has_sum(g, x, y) {
                match r {
                    Rel::Ge => crate::gdom_edge_x::push_lf(&mut pi, crate::gdom_edge_x::t1(EV::Pre(Var::G(x)), -1), 0),
                    Rel::Lt => if narrow_x(vx) && vx.range.hi < 0x4000_0000_0000_0000 && vy.range.hi < 0x4000_0000_0000_0000 {
                        crate::gdom_edge_x::push_lf(&mut pi, crate::gdom_edge_x::t1(EV::Pre(Var::G(x)), 1), 1);
                    },
                    _ => {},
                }
            }
        },
        _ => {},
    }
    let r = PremX { pi, pe: Vec::new(), pc: Vec::new() };
    proof {
        let q = p_bor(i, pc, n as nat, a@, g@, j as int);
        assert(r@.pi =~= q.pi);
        assert(r@.pe =~= q.pe);
        assert(r@.pc =~= q.pc);
    }
    r
}

} // verus!
