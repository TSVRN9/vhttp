//! CT-ASM GDOM (docs/design/ct-asm.md §16.5, fill G3): L4 (meaning), L7 (the edge) and L8 (the windows).
//! - L4 `lemma_p_pre`: the entry's facts over `Pre` are its facts in the state before (`nu2` reads `Pre` with `val`
//!   under the entry). `lemma_gmean`: a target fact over variables `compat` from the successor to the target entry
//!   (`tgt_ok`) has one value under both (`sound_rel::lemma_val_eq`, R-A1); a variable that is not `tgt_ok` carries
//!   no target fact (`le_opaque`).
//! - L7 `lemma_p_edge`: a `jcc` edge's compare outcome (`sound_rel_ref::lemma_cmp_vals` with `lemma_jcc_t`), a
//!   `test` or `Res` ZF (`lemma_rel_test_ctl`; a shift's `Res` is Sh-as-Res, `sound_fact::lemma_res_sh`), `cmovcc`'s
//!   weak relation (`lemma_cmov_gen`), an `add`'s or `sub`'s carry (C1, `lemma_edge_car`) and `ne_lin`'s `!=`.
//! - L8 `lemma_p_bound`: each variable's window from `desc` (`val_ok`, `lens_ok`): under a window less than 2^64
//!   wide the representative is the value the window holds (as in `sound_rel::lemma_rep_eq`).
#[cfg(verus_keep_ghost)]
use crate::gdom::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_cert::tgt_ok;
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_sound::*;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::{rel_of, Rel};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::rel_alu::{gi, narrow};
#[cfg(verus_keep_ghost)]
use crate::rel_ref::{cmov_pair, cmp_vars, uv, uvl, weak};
#[cfg(verus_keep_ghost)]
use crate::seed::{read64, ArgView, Loc, ViewLen};
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sem_core::cond;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_ctl::lemma_desc_parts_ctl;
#[cfg(verus_keep_ghost)]
use crate::sound_ctl_ref::{holds_ctl, lemma_rel_cmp_ctl, lemma_rel_test_ctl};
#[cfg(verus_keep_ghost)]
use crate::sound_rd::lemma_slot_at;
#[cfg(verus_keep_ghost)]
use crate::sound_rel::lemma_val_eq;
#[cfg(verus_keep_ghost)]
use crate::sound_rel_ref::{lemma_cmov_exec, lemma_cmov_gen, lemma_cmp_vals, lemma_jcc_t, lemma_val_g};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{slot_at, two64};
#[cfg(verus_keep_ghost)]
use crate::theorem::ctx_of;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_vanish, lemma_small_mod};
use vstd::prelude::*;

verus! {

// ---- linear forms of one and two terms ----

pub proof fn lemma_glin1(n: spec_fn(EV) -> int, x: EV, k: int)
    ensures glin(n, seq![(x, k)]) == k * n(x),
{
    assert(seq![(x, k)].drop_last() =~= Seq::<(EV, int)>::empty());
    reveal_with_fuel(glin, 2);
}

proof fn lemma_glin2(n: spec_fn(EV) -> int, x: EV, a: int, y: EV, b: int)
    ensures glin(n, seq![(x, a), (y, b)]) == a * n(x) + b * n(y),
{
    assert(seq![(x, a), (y, b)].drop_last() =~= seq![(x, a)]);
    lemma_glin1(n, x, a);
}

proof fn lemma_glin_neg(n: spec_fn(EV) -> int, x: Seq<(EV, int)>)
    ensures glin(n, sc(x, -1)) == -glin(n, x),
    decreases x.len(),
{
    let y = sc(x, -1);
    if x.len() > 0 {
        assert(y.drop_last() =~= sc(x.drop_last(), -1));
        lemma_glin_neg(n, x.drop_last());
        let (v, k) = x.last();
        assert(y.last() == (v, -1 * k));
        assert((-1 * k) * n(v) == -(k * n(v))) by (nonlinear_arith);
    } else {
        assert(y.len() == 0);
    }
}

/// `win2(x, lo, hi)` holds when `x`'s value lies in `[lo, hi]`.
proof fn lemma_win2(n: spec_fn(EV) -> int, x: Seq<(EV, int)>, lo: int, hi: int)
    requires lo <= glin(n, x) <= hi,
    ensures forall|k: int| 0 <= k < win2(x, lo, hi).len() ==> gholds(n, #[trigger] win2(x, lo, hi)[k]),
{
    lemma_glin_neg(n, x);
}

// ---- L4: meaning ----

/// `v` over `Post` (`post`) or `Pre`.
pub open spec fn ev(post: bool, v: Var) -> EV { if post { EV::Post(v) } else { EV::Pre(v) } }

pub open spec fn ets(ts: Seq<(Var, int)>, post: bool) -> Seq<(EV, int)> { if post { post_ts(ts) } else { pre_ts(ts) } }

/// A form over `Pre` or `Post` has the value of the form over `Var` when each of its variables does.
proof fn lemma_glin_ev(n2: spec_fn(EV) -> int, n: spec_fn(Var) -> int, ts: Seq<(Var, int)>, post: bool)
    requires forall|q: int| 0 <= q < ts.len() ==> n2(ev(post, (#[trigger] ts[q]).0)) == n(ts[q].0),
    ensures glin(n2, ets(ts, post)) == glin(n, ts),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let d = ts.drop_last();
        assert(ets(ts, post).drop_last() =~= ets(d, post));
        assert forall|q: int| 0 <= q < d.len() implies n2(ev(post, (#[trigger] d[q]).0)) == n(d[q].0) by {
            assert(d[q] == ts[q]);
        }
        lemma_glin_ev(n2, n, d, post);
        assert(n2(ev(post, ts[ts.len() - 1].0)) == n(ts[ts.len() - 1].0));
    }
}

proof fn lemma_p_pre1(e: Env, f: Frame, a: AbsSt, ga: GRelS, s: MState, b: AbsSt, t: MState)
    requires grel_ok(e, f, a, ga, s),
    ensures prem_holds(nu2(e, f, a, s, b, t), p_pre(ga)),
{
    let n2 = nu2(e, f, a, s, b, t);
    let n = nu(e, f, a, s);
    let p = p_pre(ga);
    assert forall|j: int| 0 <= j < p.pi.len() implies gholds(n2, #[trigger] p.pi[j]) by {
        let ts = ga.fs[j].ts;
        assert forall|q: int| 0 <= q < ts.len() implies n2(ev(false, (#[trigger] ts[q]).0)) == n(ts[q].0) by {}
        lemma_glin_ev(n2, n, ts, false);
        assert(gholds(n, ga.fs[j]));
    }
    assert forall|j: int| 0 <= j < p.pc.len() implies gcong(n2, #[trigger] p.pc[j]) by {
        let ts = ga.cs[j].ts;
        assert forall|q: int| 0 <= q < ts.len() implies n2(ev(false, (#[trigger] ts[q]).0)) == n(ts[q].0) by {}
        lemma_glin_ev(n2, n, ts, false);
        assert(gcong(n, ga.cs[j]));
    }
}

/// L4: the entry's facts over `Pre`.
pub proof fn lemma_p_pre()
    ensures st_p_pre(),
{
    assert forall|e: Env, f: Frame, a: AbsSt, ga: GRelS, s: MState, b: AbsSt, t: MState|
        grel_ok(e, f, a, ga, s) implies #[trigger] prem_holds(nu2(e, f, a, s, b, t), p_pre(ga)) by {
        lemma_p_pre1(e, f, a, ga, s, b, t);
    }
}

/// L4: a target fact's `Post` value is its value in the target entry's state (R-A1, `le_opaque`).
pub proof fn lemma_gmean()
    ensures st_gmean(),
{
    assert forall|e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, c: AbsSt, t: MState, ts: Seq<(Var, int)>|
        #![trigger glin(nu2(e, f, a, s, b, t), post_ts(ts)), tgt_ok(b, c, ts)]
        desc(e, f, b, t) && tgt_ok(b, c, ts) implies glin(nu2(e, f, a, s, b, t), post_ts(ts)) == glin(nu(e, f, c, t), ts) by {
        let n2 = nu2(e, f, a, s, b, t);
        assert forall|q: int| 0 <= q < ts.len() implies n2(ev(true, (#[trigger] ts[q]).0)) == nu(e, f, c, t)(ts[q].0) by {
            lemma_val_eq(e, f, b, b, c, t, ts[q].0);
        }
        lemma_glin_ev(n2, nu(e, f, c, t), ts, true);
    }
}

/// Two readings of one value `x` under `same_mod` claims differ by a multiple of 2^64.
proof fn lemma_same_mod(f: Frame, p: AbsVal, q: AbsVal, x: u64) -> (k: int)
    requires crate::gdom_cert::same_mod(p, q),
    ensures crate::rel::rep(f, p, x) - crate::rel::rep(f, q, x) == two64() * k,
{
    let m = two64();
    let bs: int = match p.kind { Kind::Ptr(r) => base(f, r), _ => 0 };
    let (zp, zq) = (x as int - bs - p.range.lo, x as int - bs - q.range.lo);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(zp, m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(zq, m);
    let k = zq / m - zp / m;
    assert(m * k == m * (zq / m) - m * (zp / m)) by (nonlinear_arith) requires k == zq / m - zp / m;
    k
}

spec fn m64(u: int, v: int) -> bool { exists|z: int| u - v == #[trigger] (two64() * z) }

/// A form over `Post` and over `Var` whose variables agree mod 2^64 agree mod 2^64.
proof fn lemma_glin_mod(n2: spec_fn(EV) -> int, n: spec_fn(Var) -> int, ts: Seq<(Var, int)>) -> (k: int)
    requires forall|q: int| 0 <= q < ts.len() ==> m64(n2(EV::Post((#[trigger] ts[q]).0)), n(ts[q].0)),
    ensures glin(n2, post_ts(ts)) - glin(n, ts) == two64() * k,
    decreases ts.len(),
{
    if ts.len() == 0 {
        0
    } else {
        let d = ts.drop_last();
        assert(post_ts(ts).drop_last() =~= post_ts(d));
        assert forall|q: int| 0 <= q < d.len() implies m64(n2(EV::Post((#[trigger] d[q]).0)), n(d[q].0)) by {
            assert(d[q] == ts[q]);
        }
        let k0 = lemma_glin_mod(n2, n, d);
        let l = ts[ts.len() - 1];
        assert(m64(n2(EV::Post(l.0)), n(l.0)));
        let z = choose|z: int| n2(EV::Post(l.0)) - n(l.0) == #[trigger] (two64() * z);
        let (u, v, w) = (n2(EV::Post(l.0)), n(l.0), l.1);
        assert(post_ts(ts).last() == (EV::Post(l.0), w));
        let m = two64();
        assert(w * u - w * v + m * k0 == m * (k0 + w * z)) by (nonlinear_arith) requires u - v == m * z;
        k0 + w * z
    }
}

/// CONG-MOD: a congruence over `Post` means the same of the target entry's variables when they are `ctgt_ok`.
#[verifier::spinoff_prover]
pub proof fn lemma_cong_mean(e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, c: AbsSt, t: MState, g: LC<Var>)
    requires desc(e, f, b, t), crate::gdom_cert::ctgt_ok(b, c, g.ts), gcong(nu2(e, f, a, s, b, t), cpost(g)),
    ensures gcong(nu(e, f, c, t), g),
{
    let n2 = nu2(e, f, a, s, b, t);
    let n = nu(e, f, c, t);
    assert forall|q: int| 0 <= q < g.ts.len() implies m64(n2(EV::Post((#[trigger] g.ts[q]).0)), n(g.ts[q].0)) by {
        let v = g.ts[q].0;
        assert(crate::gdom_cert::cmp_mod(b, c, v));
        if crate::rel::compat(b.gpr, b.stk, c.gpr, c.stk, v) {
            lemma_val_eq(e, f, b, b, c, t, v);
            assert(n2(EV::Post(v)) - n(v) == two64() * 0);
        } else {
            lemma_var_mod(e, f, b, c, t, v);
        }
    }
    let k = lemma_glin_mod(n2, n, g.ts);
    let p = vstd::arithmetic::power2::pow2(g.t) as int;
    vstd::arithmetic::power2::lemma_pow2_pos(g.t);
    vstd::arithmetic::power2::lemma_pow2_adds(g.t, (64 - g.t) as nat);
    vstd::arithmetic::power2::lemma2_to64();
    let h = vstd::arithmetic::power2::pow2((64 - g.t) as nat) as int;
    let (x, y) = (glin(n2, post_ts(g.ts)) - g.r, glin(n, g.ts) - g.r);
    assert(x == p * (h * k) + y) by (nonlinear_arith) requires x - y == two64() * k, two64() == p * h;
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(h * k, y, p);
}

/// `val` of a variable under `same_mod` claims.
proof fn lemma_var_mod(e: Env, f: Frame, b: AbsSt, c: AbsSt, t: MState, v: Var)
    requires crate::gdom_cert::same_mod(crate::rel::var_av(b.gpr, b.stk, v), crate::rel::var_av(c.gpr, c.stk, v)),
    ensures m64(val(e, f, b, t, v), val(e, f, c, t, v)),
{
    let (p, q) = (crate::rel::var_av(b.gpr, b.stk, v), crate::rel::var_av(c.gpr, c.stk, v));
    match v {
        Var::G(r) => {
            let k = lemma_same_mod(f, p, q, t.gpr[gpr_index(r) as int]);
            assert(val(e, f, b, t, v) - val(e, f, c, t, v) == two64() * k);
        },
        Var::S(o) => {
            let k = lemma_same_mod(f, p, q, read64(t, addr(f, Region::Stack, o as int))->Some_0);
            if crate::rel::in_slot(e, f, o as int) {
                assert(val(e, f, b, t, v) - val(e, f, c, t, v) == two64() * k);
            } else {
                assert(val(e, f, b, t, v) - val(e, f, c, t, v) == two64() * 0);
            }
        },
        Var::L(k) => assert(val(e, f, b, t, v) - val(e, f, c, t, v) == two64() * 0),
    }
}

// ---- L7: the edge ----

/// `p r q` over `Post` holds when the relation holds of the two values.
proof fn lemma_rel_lf(n: spec_fn(EV) -> int, r: Rel, p: Var, q: Var)
    requires holds_ctl(r, n(EV::Post(p)), n(EV::Post(q))),
    ensures
        forall|k: int| 0 <= k < rel_lf(r, p, q).len() ==> gholds(n, #[trigger] rel_lf(r, p, q)[k]),
        glin(n, d2(EV::Post(p), EV::Post(q))) == n(EV::Post(p)) - n(EV::Post(q)),
{
    lemma_glin2(n, EV::Post(p), 1, EV::Post(q), -1);
    lemma_glin2(n, EV::Post(q), 1, EV::Post(p), -1);
}

/// A `jcc` edge: the compare's relation, `test`/`Res`'s ZF, and the `!=` of `ne_lin`.
#[verifier::spinoff_prover]
proof fn lemma_edge_jcc(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, c: Cond, tg: u64, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, Instr::Jcc { c, t: tg }, n, succ, t, j),
    ensures ({
        let (i, b) = (Instr::Jcc { c, t: tg }, succ[j].1);
        &&& prem_holds(nu2(e, f, a, s, b, t), Prem { pi: edge_pi(i, pc, n, a, j, b), pe: seq![], pc: seq![] })
        &&& ne_ok(nu2(e, f, a, s, b, t), ne_lin(i, pc, n, a, j, b))
    }),
{
    hide(crate::judge_post::post);
    hide(crate::sem::step);
    hide(at_pc);
    let i = Instr::Jcc { c, t: tg };
    let b = succ[j].1;
    let n2 = nu2(e, f, a, s, b, t);
    lemma_jcc_t(e, f, pc, a, s, c, tg, n, succ, t, j);
    let tk = j == 0;
    if let Some(r) = jrel(i, pc, n, j) {
        assert(cond(c, s.flags) == Some(tk) && r == rel_of(c, tk));
        match cmp_vars(a.cmp) {
            Some((p, q)) => if uvl(var_av(b.gpr, b.stk, p)) && uvl(var_av(b.gpr, b.stk, q)) {
                lemma_cmp_vals(e, f, a, b, s, t, c, tk, p, q);
                lemma_rel_lf(n2, r, p, q);
            },
            None => lemma_edge_jz(e, f, pc, a, s, c, tg, n, succ, t, j),
        }
    }
}

/// `lemma_edge_jcc` with no compared pair: `test`/`Res`'s ZF, or L7-IMM's `!=` (split for rlimit).
#[verifier::spinoff_prover]
proof fn lemma_edge_jz(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, c: Cond, tg: u64, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, Instr::Jcc { c, t: tg }, n, succ, t, j), cmp_vars(a.cmp) is None,
    ensures ({
        let (i, b) = (Instr::Jcc { c, t: tg }, succ[j].1);
        &&& prem_holds(nu2(e, f, a, s, b, t), Prem { pi: edge_pi(i, pc, n, a, j, b), pe: seq![], pc: seq![] })
        &&& ne_ok(nu2(e, f, a, s, b, t), ne_lin(i, pc, n, a, j, b))
    }),
{
    hide(crate::judge_post::post);
    hide(crate::sem::step);
    hide(at_pc);
    let i = Instr::Jcc { c, t: tg };
    let b = succ[j].1;
    let n2 = nu2(e, f, a, s, b, t);
    lemma_jcc_t(e, f, pc, a, s, c, tg, n, succ, t, j);
    let tk = j == 0;
    if let Some(r) = jrel(i, pc, n, j) {
        assert(cond(c, s.flags) == Some(tk) && r == rel_of(c, tk));
        if let Some(x) = zvar(a.cmp) {
            if uv(b.gpr[gi(x)]) {
                lemma_gpr_of(x);
                let k = gi(x);
                lemma_val_g(e, f, b, t, x);
                lemma_small_mod(s.gpr[k] as nat, two64() as nat);
                assert(s.flags.zf == Some(s.gpr[k] as int % two64() == 0)) by { reveal(crate::sound::car_ok); }
                assert(s.flags.zf == Some(s.gpr[k] as int == 0));
                lemma_rel_test_ctl(s.flags, c, tk, s.gpr[k] as int);
                lemma_glin1(n2, EV::Post(Var::G(x)), 1);
            }
        } else if r is Ne {
            lemma_ne_imm(e, f, pc, a, s, c, tg, n, succ, t, j);
        }
    }
}

/// L7-IMM's `!=`: `ne_lin`'s `x - k` after `cmp x, k` on the `!=` edge.
#[verifier::spinoff_prover]
proof fn lemma_ne_imm(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, c: Cond, tg: u64, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires
        gctx(e, f, pc, a, s, Instr::Jcc { c, t: tg }, n, succ, t, j), jrel(Instr::Jcc { c, t: tg }, pc, n, j) == Some(Rel::Ne),
        cmp_vars(a.cmp) is None, zvar(a.cmp) is None,
    ensures ne_ok(nu2(e, f, a, s, succ[j].1, t), ne_lin(Instr::Jcc { c, t: tg }, pc, n, a, j, succ[j].1)),
{
    hide(crate::judge_post::post);
    hide(crate::sem::step);
    hide(at_pc);
    let b = succ[j].1;
    let n2 = nu2(e, f, a, s, b, t);
    lemma_jcc_t(e, f, pc, a, s, c, tg, n, succ, t, j);
    let tk = j == 0;
    assert(cond(c, s.flags) == Some(tk) && Rel::Ne == rel_of(c, tk));
    if let Some(CmpFact::Cmp { w, a: x, b: Opnd::Imm(k) }) = a.cmp {
        if fits_w(b.gpr[gi(x)], w) {
            lemma_gpr_of(x);
            let xs = s.gpr[gi(x)] as int;
            let m = crate::sem_core::wmod(w) as int;
            assert(val_ok(f, b.gpr[gi(x)], t.gpr[gi(x)]));
            lemma_val_g(e, f, b, t, x);
            assert(xs < m);
            lemma_small_mod(xs as nat, m as nat);
            assert(crate::sound::cmp_ok(e, f, a.cmp, s));
            lemma_rel_cmp_ctl(s.flags, c, tk, xs, k as int % m);
            lemma_glin1(n2, EV::Post(Var::G(x)), 1);
        }
    }
}

/// `rel_ev`'s facts hold of values in relation `r`.
proof fn lemma_rel_ev(n: spec_fn(EV) -> int, r: Rel, x: EV, y: EV)
    requires holds_ctl(r, n(x), n(y)),
    ensures forall|k: int| 0 <= k < rel_ev(r, x, y).len() ==> gholds(n, #[trigger] rel_ev(r, x, y)[k]),
{
    lemma_glin2(n, x, 1, y, -1);
    lemma_glin2(n, y, 1, x, -1);
}

/// `weak(r)` holds of `x r y`, and of equal values.
proof fn lemma_weak_ctl(r: Rel, x: int, y: int)
    requires holds_ctl(r, x, y) || x == y,
    ensures holds_ctl(weak(r), x, y),
{
}

/// CMOV-MIN's facts hold: the compare's relation of the old values on the taken side, and the moved result.
proof fn lemma_cmov_mm(n: spec_fn(EV) -> int, c: Cond, tk: bool, p: Var, q: Var, d: Gpr, y: Gpr)
    requires
        d != y, (p, q) == (Var::G(d), Var::G(y)) || (p, q) == (Var::G(y), Var::G(d)),
        holds_ctl(rel_of(c, tk), n(EV::Pre(p)), n(EV::Pre(q))),
        n(EV::Post(Var::G(d))) == if tk { n(EV::Pre(Var::G(y))) } else { n(EV::Pre(Var::G(d))) },
    ensures forall|k: int| 0 <= k < cmov_mm(c, p, q, d, y).len() ==> gholds(n, #[trigger] cmov_mm(c, p, q, d, y)[k]),
{
    let (pd, ad, ay) = (EV::Post(Var::G(d)), EV::Pre(Var::G(d)), EV::Pre(Var::G(y)));
    let (x1, y1) = (if p == Var::G(y) { pd } else { ad }, if q == Var::G(y) { pd } else { ad });
    let (x2, y2) = (if p == Var::G(d) { pd } else { ay }, if q == Var::G(d) { pd } else { ay });
    assert(Var::G(d) != Var::G(y));
    lemma_weak_ctl(rel_of(c, true), n(x1), n(y1));
    lemma_weak_ctl(rel_of(c, false), n(x2), n(y2));
    lemma_rel_ev(n, weak(rel_of(c, true)), x1, y1);
    lemma_rel_ev(n, weak(rel_of(c, false)), x2, y2);
    let (l1, l2) = (rel_ev(weak(rel_of(c, true)), x1, y1), rel_ev(weak(rel_of(c, false)), x2, y2));
    assert(cmov_mm(c, p, q, d, y) == l1 + l2);
    assert forall|k: int| 0 <= k < (l1 + l2).len() implies gholds(n, #[trigger] (l1 + l2)[k]) by {
        if k >= l1.len() { assert((l1 + l2)[k] == l2[k - l1.len()]); }
    }
}

/// A `cmovcc`: `weak` of the not-taken relation of the result and the source.
#[verifier::spinoff_prover]
proof fn lemma_edge_cmov(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires i is Cmov, gctx(e, f, pc, a, s, i, n, succ, t, j),
    ensures prem_holds(nu2(e, f, a, s, succ[j].1, t), Prem { pi: edge_pi(i, pc, n, a, j, succ[j].1), pe: seq![], pc: seq![] }),
{
    hide(crate::judge_post::post);
    hide(desc);
    hide(ctx_of);
    let (c, w, dst, src) = (i->Cmov_c, i->Cmov_w, i->Cmov_dst, i->Cmov_src);
    let b = succ[j].1;
    let n2 = nu2(e, f, a, s, b, t);
    if let (Width::W8, Opnd::Reg(y), Some((p, q))) = (w, src, cmp_vars(a.cmp)) {
        if cmov_pair(cmp_vars(a.cmp), dst, y) && uvl(var_av(b.gpr, b.stk, p)) && uvl(var_av(b.gpr, b.stk, q)) {
            lemma_desc_parts_ctl(e, f, a, s);
            lemma_cmov_exec(ctx_of(e.img, e.seed, f.b), s, c, w, dst, src, n, t);
            lemma_gpr_of(dst);
            lemma_gpr_of(y);
            assert(gpr_index(y) != gpr_index(dst));
            lemma_cmov_gen(e, f, a, b, b, s, t, c, dst, y);
            lemma_rel_lf(n2, weak(rel_of(c, false)), p, q);
            let l1 = rel_lf(weak(rel_of(c, false)), p, q);
            if a.gpr.len() == 16 && uvl(var_av(a.gpr, a.stk, p)) && uvl(var_av(a.gpr, a.stk, q)) {
                let tk = cond(c, s.flags)->Some_0;
                lemma_cmp_vals(e, f, a, a, s, s, c, tk, p, q);
                lemma_val_g(e, f, a, s, dst);
                lemma_val_g(e, f, a, s, y);
                lemma_val_g(e, f, b, t, dst);
                lemma_cmov_mm(n2, c, tk, p, q, dst, y);
                let l2 = cmov_mm(c, p, q, dst, y);
                assert forall|k: int| 0 <= k < (l1 + l2).len() implies gholds(n2, #[trigger] (l1 + l2)[k]) by {
                    if k >= l1.len() { assert((l1 + l2)[k] == l2[k - l1.len()]); }
                }
            }
        }
    }
}

proof fn lemma_p_edge1(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j),
    ensures
        prem_holds(nu2(e, f, a, s, succ[j].1, t), p_edge(i, pc, n, a, j, succ[j].1)),
        ne_ok(nu2(e, f, a, s, succ[j].1, t), ne_lin(i, pc, n, a, j, succ[j].1)),
{
    hide(gctx);
    let (b, n2) = (succ[j].1, nu2(e, f, a, s, succ[j].1, t));
    match i {
        Instr::Jcc { c, t: tg } => {
            lemma_edge_jcc(e, f, pc, a, s, c, tg, n, succ, t, j);
            lemma_imm_jcc(e, f, pc, a, s, c, tg, n, succ, t, j);
        },
        Instr::Cmov { .. } => lemma_edge_cmov(e, f, pc, a, s, i, n, succ, t, j),
        _ => {},
    }
    lemma_edge_car(e, f, pc, a, s, i, n, succ, t, j);
    lemma_p_edge_cat(n2, i, pc, n, a, j, b);
}

/// C1's facts hold of the values `xv` (the result) and `yv` (the second operand) whose carry is the edge's.
proof fn lemma_car_lf(n2: spec_fn(EV) -> int, r: Rel, x: Gpr, o: Opnd, sub: bool, xv: int, yv: int)
    requires
        n2(EV::Post(Var::G(x))) == xv, 0 <= xv < two64(), 0 <= yv < two64(),
        o matches Opnd::Reg(y) ==> n2(EV::Post(Var::G(y))) == yv,
        o matches Opnd::Imm(k) ==> yv == k as int % two64(),
        (r is Lt || r is Ge) && (o is Reg || o is Imm) ==> crate::sound::car_cf(sub, xv, yv) == r is Lt,
    ensures forall|k: int| 0 <= k < car_lf(r, x, o, sub).len() ==> gholds(n2, #[trigger] car_lf(r, x, o, sub)[k]),
{
    let lt = r is Lt;
    let ax: int = if lt != sub { 1 } else { -1 };
    let ay: int = if sub { ax } else { -ax };
    let l = car_lf(r, x, o, sub);
    if r is Lt || r is Ge {
        assert(ax * xv == if ax == 1 { xv } else { -xv }) by (nonlinear_arith) requires ax == 1 || ax == -1;
        assert(ay * yv == if ay == 1 { yv } else { -yv }) by (nonlinear_arith) requires ay == 1 || ay == -1;
        match o {
            Opnd::Reg(y) => {
                lemma_glin2(n2, EV::Post(Var::G(x)), ax, EV::Post(Var::G(y)), ay);
                assert(gholds(n2, l[0]));
            },
            Opnd::Imm(_) => {
                lemma_glin1(n2, EV::Post(Var::G(x)), ax);
                assert(gholds(n2, l[0]));
            },
            _ => {},
        }
    }
}

/// C1: a carry fact's CF on a `jb`/`jae` edge (`car_cf`, SDM ADD, SUB), over the values after the edge.
proof fn lemma_edge_car(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j),
    ensures ({
        let b = succ[j].1;
        forall|k: int| 0 <= k < p_car(i, pc, n, a, j, b).len() ==> gholds(nu2(e, f, a, s, b, t), #[trigger] p_car(i, pc, n, a, j, b)[k])
    }),
{
    let b = succ[j].1;
    if let (Some(r), Some(CmpFact::Car { a: x, b: o, sub }), Instr::Jcc { c, t: tg }) = (jrel(i, pc, n, j), a.cmp, i) {
        let ok = match o { Opnd::Reg(y) => uvl(b.gpr[gi(y)]), _ => true };
        if uvl(b.gpr[gi(x)]) && ok {
            lemma_car_jcc(e, f, pc, a, s, c, tg, n, succ, t, j);
        } else if len_less(b.gpr[gi(x)], o, sub) {
            lemma_car_len_jcc(e, f, pc, a, s, c, tg, n, succ, t, j);
        }
    }
}

/// `lemma_edge_car` on a `jcc` whose edge relation is `rel_of(c, j == 0)` after a carry fact.
#[verifier::spinoff_prover]
proof fn lemma_car_jcc(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, c: Cond, tg: u64, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires
        gctx(e, f, pc, a, s, Instr::Jcc { c, t: tg }, n, succ, t, j), pc + n < two64(), tg != (pc + n) as u64,
        a.cmp is Some, a.cmp->Some_0 is Car,
        uvl(succ[j].1.gpr[gi(a.cmp->Some_0->Car_a)]),
        a.cmp->Some_0->Car_b matches Opnd::Reg(y) ==> uvl(succ[j].1.gpr[gi(y)]),
    ensures ({
        let cf = a.cmp->Some_0;
        let l = car_lf(rel_of(c, j == 0), cf->Car_a, cf->Car_b, cf->Car_sub);
        forall|k: int| 0 <= k < l.len() ==> gholds(nu2(e, f, a, s, succ[j].1, t), #[trigger] l[k])
    }),
{
    hide(crate::judge_post::post);
    hide(crate::sem::step);
    hide(at_pc);
    hide(desc);
    let b = succ[j].1;
    let n2 = nu2(e, f, a, s, b, t);
    let (x, o, sub) = (a.cmp->Some_0->Car_a, a.cmp->Some_0->Car_b, a.cmp->Some_0->Car_sub);
    let r = rel_of(c, j == 0);
    lemma_car_desc(e, f, a, s);
    lemma_jcc_t(e, f, pc, a, s, c, tg, n, succ, t, j);
    lemma_gpr_of(x);
    lemma_val_g(e, f, b, t, x);
    let xv = s.gpr[gi(x)] as int;
    let yv: int = match o { Opnd::Reg(y) => s.gpr[gi(y)] as int, Opnd::Imm(k) => k as int % two64(), _ => 0 };
    match o {
        Opnd::Reg(y) => {
            lemma_gpr_of(y);
            lemma_val_g(e, f, b, t, y);
            assert(crate::sound::opv(o, s.gpr) == Some(yv));
        },
        Opnd::Imm(k) => assert(crate::sound::opv(o, s.gpr) == Some(yv)),
        _ => {},
    }
    if (r is Lt || r is Ge) && (o is Reg || o is Imm) {
        assert(s.flags.cf == Some(r is Lt));
        assert(s.flags.cf == Some(crate::sound::car_cf(sub, xv, yv))) by { reveal(crate::sound::car_ok); }
    }
    lemma_car_lf(n2, r, x, o, sub, xv, yv);
}

/// The representative of a length less `k`: the unsigned value `x` when `x + k` does not reach `2^64`, else `x - 2^64`.
proof fn lemma_len_less_rep(f: Frame, v: AbsVal, x: u64, k: int)
    requires v.kind is Ptr, v.kind->Ptr_0 is Len, val_ok(f, v, x), v.range.lo == -k, v.range.hi == -k, 0 <= k < two64(),
    ensures rep(f, v, x) == if x + k >= two64() { x - two64() } else { x as int },
{
    let l = base(f, v.kind->Ptr_0);
    assert(0 <= l < two64());
    assert(ptr_off(f, v.kind->Ptr_0, -k, x));
    assert(x as int == (l - k) % two64());
    if l >= k {
        vstd::arithmetic::div_mod::lemma_small_mod((l - k) as nat, two64() as nat);
        assert((x as int - l + k) % two64() == 0);
    } else {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(l - k, two64());
        vstd::arithmetic::div_mod::lemma_small_mod((l - k + two64()) as nat, two64() as nat);
        assert(x as int - l + k == two64());
        vstd::arithmetic::div_mod::lemma_mod_self_0(two64());
    }
}

/// CAR-LEN on a `jcc` (`lemma_car_jcc`'s other case).
#[verifier::spinoff_prover]
proof fn lemma_car_len_jcc(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, c: Cond, tg: u64, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires
        gctx(e, f, pc, a, s, Instr::Jcc { c, t: tg }, n, succ, t, j), pc + n < two64(), tg != (pc + n) as u64,
        a.cmp is Some, a.cmp->Some_0 is Car,
        len_less(succ[j].1.gpr[gi(a.cmp->Some_0->Car_a)], a.cmp->Some_0->Car_b, a.cmp->Some_0->Car_sub),
    ensures ({
        let l = car_len_lf(rel_of(c, j == 0), a.cmp->Some_0->Car_a);
        forall|k: int| 0 <= k < l.len() ==> gholds(nu2(e, f, a, s, succ[j].1, t), #[trigger] l[k])
    }),
{
    hide(crate::judge_post::post);
    hide(crate::sem::step);
    hide(at_pc);
    let b = succ[j].1;
    let n2 = nu2(e, f, a, s, b, t);
    let (x, o) = (a.cmp->Some_0->Car_a, a.cmp->Some_0->Car_b);
    let k = o->Imm_0 as int;
    let r = rel_of(c, j == 0);
    lemma_car_desc(e, f, a, s);
    lemma_jcc_t(e, f, pc, a, s, c, tg, n, succ, t, j);
    lemma_gpr_of(x);
    let xv = s.gpr[gi(x)];
    vstd::arithmetic::div_mod::lemma_small_mod(k as nat, two64() as nat);
    assert(crate::sound::opv(o, s.gpr) == Some(k));
    assert(val_ok(f, b.gpr[gi(x)], xv));
    lemma_len_less_rep(f, b.gpr[gi(x)], xv, k);
    assert(n2(EV::Post(Var::G(x))) == rep(f, b.gpr[gi(x)], xv));
    if r is Lt || r is Ge {
        assert(s.flags.cf == Some(r is Lt));
        assert(s.flags.cf == Some(crate::sound::car_cf(true, xv as int, k))) by { reveal(crate::sound::car_ok); }
    }
    lemma_glin1(n2, EV::Post(Var::G(x)), 1);
    lemma_glin1(n2, EV::Post(Var::G(x)), -1);
}

/// A carry fact's flags in a state `a` describes.
pub proof fn lemma_car_desc(e: Env, f: Frame, a: AbsSt, s: MState)
    requires desc(e, f, a, s), a.cmp is Some, a.cmp->Some_0 is Car,
    ensures ({
        let c = a.cmp->Some_0;
        crate::sound::car_ok(c->Car_sub, s.gpr[gi(c->Car_a)], crate::sound::opv(c->Car_b, s.gpr), s.flags)
    }),
{
}

/// `p_edge`'s facts from its three parts'.
proof fn lemma_p_edge_cat(n2: spec_fn(EV) -> int, i: Instr, pc: u64, n: nat, a: AbsSt, j: int, b: AbsSt)
    requires
        prem_holds(n2, Prem { pi: edge_pi(i, pc, n, a, j, b), pe: seq![], pc: seq![] }),
        forall|k: int| 0 <= k < p_car(i, pc, n, a, j, b).len() ==> gholds(n2, #[trigger] p_car(i, pc, n, a, j, b)[k]),
        forall|k: int| 0 <= k < p_imm(i, pc, n, a, j, b).len() ==> gholds(n2, #[trigger] p_imm(i, pc, n, a, j, b)[k]),
    ensures prem_holds(n2, p_edge(i, pc, n, a, j, b)),
{
    hide(edge_pi);
    hide(p_car);
    hide(p_imm);
    let (x, y, z) = (edge_pi(i, pc, n, a, j, b), p_car(i, pc, n, a, j, b), p_imm(i, pc, n, a, j, b));
    let pp = Prem { pi: x, pe: seq![], pc: seq![] };
    assert forall|k: int| 0 <= k < x.len() implies gholds(n2, #[trigger] x[k]) by { assert(gholds(n2, pp.pi[k])); }
    lemma_cat_holds(n2, x, y);
    assert forall|k: int| 0 <= k < z.len() implies gholds(n2, #[trigger] z[k]) by { assert(gholds(n2, p_imm(i, pc, n, a, j, b)[k])); }
    lemma_cat_holds(n2, x + y, z);
    let q = p_edge(i, pc, n, a, j, b);
    assert(q.pi == x + y + z && q.pe.len() == 0 && q.pc.len() == 0);
}

/// `imm_lf(r, x, k)` holds when `x r k` does of `x`'s value after the edge.
proof fn lemma_imm_lf(n2: spec_fn(EV) -> int, r: Rel, x: Gpr, k: int)
    requires holds_ctl(r, n2(EV::Pre(Var::G(x))), k),
    ensures forall|q: int| 0 <= q < imm_lf(r, x, k).len() ==> gholds(n2, #[trigger] imm_lf(r, x, k)[q]),
{
    lemma_glin1(n2, EV::Pre(Var::G(x)), 1);
    lemma_glin1(n2, EV::Pre(Var::G(x)), -1);
}

/// L7-IMM: a `jcc` edge after a compare with an immediate, or a narrower `test`/result (`p_imm`). The flags are the
/// compare's on the registers' current values (`cmp_ok`), and `jcc` changes no register.
#[verifier::spinoff_prover]
proof fn lemma_imm_jcc(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, c: Cond, tg: u64, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, Instr::Jcc { c, t: tg }, n, succ, t, j),
    ensures ({
        let l = p_imm(Instr::Jcc { c, t: tg }, pc, n, a, j, succ[j].1);
        forall|q: int| 0 <= q < l.len() ==> gholds(nu2(e, f, a, s, succ[j].1, t), #[trigger] l[q])
    }),
{
    hide(crate::judge_post::post);
    hide(crate::sem::step);
    hide(at_pc);
    let i = Instr::Jcc { c, t: tg };
    let b = succ[j].1;
    let n2 = nu2(e, f, a, s, b, t);
    lemma_jcc_t(e, f, pc, a, s, c, tg, n, succ, t, j);
    let tk = j == 0;
    if let Some(r) = jrel(i, pc, n, j) {
        assert(cond(c, s.flags) == Some(tk) && r == rel_of(c, tk));
        match a.cmp {
            Some(CmpFact::Cmp { w, a: x, b: Opnd::Imm(k) }) => if fits_w(a.gpr[gi(x)], w) {
                lemma_gpr_of(x);
                let xs = s.gpr[gi(x)] as int;
                let m = crate::sem_core::wmod(w) as int;
                assert(val_ok(f, a.gpr[gi(x)], s.gpr[gi(x)]));
                lemma_val_g(e, f, a, s, x);
                assert(xs < m);
                lemma_small_mod(xs as nat, m as nat);
                assert(crate::sound::cmp_ok(e, f, a.cmp, s));
                lemma_rel_cmp_ctl(s.flags, c, tk, xs, k as int % m);
                lemma_imm_lf(n2, r, x, k as int % m);
            },
            Some(CmpFact::Test { w, a: x }) | Some(CmpFact::Res { w, a: x }) => if w != Width::W8 && r is Eq && fits_w(a.gpr[gi(x)], w) {
                lemma_gpr_of(x);
                let xs = s.gpr[gi(x)] as int;
                let m = crate::sem_core::wmod(w) as int;
                assert(val_ok(f, a.gpr[gi(x)], s.gpr[gi(x)]));
                lemma_val_g(e, f, a, s, x);
                lemma_small_mod(xs as nat, m as nat);
                assert(crate::sound::cmp_ok(e, f, a.cmp, s));
                lemma_rel_test_ctl(s.flags, c, tk, xs);
                lemma_imm_lf(n2, Rel::Eq, x, 0);
            },
            _ => {},
        }
    }
}

/// L7: a step's edge premises and `ne_lin`'s `!=`.
pub proof fn lemma_p_edge()
    ensures st_p_edge(),
{
    assert forall|e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int|
        #[trigger] gctx(e, f, pc, a, s, i, n, succ, t, j) implies {
            &&& prem_holds(nu2(e, f, a, s, succ[j].1, t), p_edge(i, pc, n, a, j, succ[j].1))
            &&& ne_ok(nu2(e, f, a, s, succ[j].1, t), ne_lin(i, pc, n, a, j, succ[j].1))
        } by {
        lemma_p_edge1(e, f, pc, a, s, i, n, succ, t, j);
    }
}

// ---- L8: the windows ----

/// A view length the frame holds is below 2^64, so a `Len(k)` pointer's base is `L(k)`'s value.
proof fn lemma_len_base(e: Env, f: Frame, a: AbsSt, s: MState, k: u64)
    requires desc(e, f, a, s),
    ensures base(f, Region::Len(k)) == val(e, f, a, s, Var::L(k)),
{
    if k < f.views.len() {
        assert(f.views[k as int].0 + f.views[k as int].1 <= 0x1_0000_0000_0000_0000int);
        assert(crate::seed::user_top() < 0x1_0000_0000_0000_0000int);
    }
}

/// Under a window less than 2^64 wide, the representative of a value it describes is the value (a number's) or the
/// offset (a pointer's, `Len`'s plus its base) the window holds.
pub proof fn lemma_rep_win(f: Frame, v: AbsVal, x: u64)
    requires val_ok(f, v, x), narrow(v),
    ensures
        v.kind is Num && v.range.lo >= 0 ==> rep(f, v, x) == x as int && v.range.lo <= x as int <= v.range.hi
            && lt_ok(f, v.range.lt, x as int),
        v.kind is Num ==> v.range.lo <= rep(f, v, x) <= v.range.hi,
        v.kind matches Kind::Ptr(r) ==> ({
            let o = rep(f, v, x) - if r is Len { base(f, r) } else { 0 };
            v.range.lo <= o <= v.range.hi && lt_ok(f, v.range.lt, o)
        }),
{
    let m = two64();
    match v.kind {
        Kind::Num => if v.range.lo >= 0 {
            lemma_small_mod((x as int - v.range.lo) as nat, m as nat);
        } else {
            reveal(crate::sound::num_win);
            let d = if crate::sound::win_at(f, v.range, x as int) { 0int } else { -1int };
            assert(x as int - v.range.lo == m * (-d) + (x as int + d * m - v.range.lo)) by (nonlinear_arith);
            lemma_mod_multiples_vanish(-d, x as int + d * m - v.range.lo, m);
            lemma_small_mod((x as int + d * m - v.range.lo) as nat, m as nat);
        },
        Kind::Ptr(r) => {
            let o = choose|o: int| #[trigger] ptr_off(f, r, o, x) && v.range.lo <= o <= v.range.hi && lt_ok(f, v.range.lt, o);
            let p = base(f, r) + o;
            lemma_fundamental_div_mod(p, m);
            let q = p / m;
            assert(x as int == p % m);
            assert(x as int - base(f, r) - v.range.lo == m * (-q) + (o - v.range.lo));
            lemma_mod_multiples_vanish(-q, o - v.range.lo, m);
            lemma_small_mod((o - v.range.lo) as nat, m as nat);
        },
        _ => {},
    }
}

/// A register's or an in-stack slot's value is its representative of a 64-bit value its `AbsVal` describes.
proof fn lemma_val_of(e: Env, f: Frame, a: AbsSt, s: MState, v: Var) -> (x: u64)
    requires desc(e, f, a, s), v is G || (v matches Var::S(o) && in_slot(e, f, o as int)),
    ensures val_ok(f, var_av(a.gpr, a.stk, v), x), val(e, f, a, s, v) == rep(f, var_av(a.gpr, a.stk, v), x),
{
    match v {
        Var::G(r) => {
            lemma_gpr_of(r);
            assert(val_ok(f, a.gpr[gpr_index(r) as int], s.gpr[gpr_index(r) as int]));
            s.gpr[gpr_index(r) as int]
        },
        Var::S(o) => {
            let x = read64(s, addr(f, Region::Stack, o as int))->Some_0;
            if slot_at(a.stk, o as int) is Some {
                let k = lemma_slot_at(a.stk, o as int);
                assert(slot_ok(e, f, a.stk[k], s));
            } else {
                assert(val_ok(f, rep_top(), x));
            }
            x
        },
        Var::L(_) => 0,
    }
}

/// `lt_lf`'s fact holds of a value `lt` bounds.
proof fn lemma_lt_lf(e: Env, f: Frame, a: AbsSt, s: MState, n: spec_fn(EV) -> int, lt: Option<(Sym, i64)>, x: EV, tg: spec_fn(Var) -> EV)
    requires lt_ok(f, lt, n(x)), forall|w: Var| #[trigger] n(tg(w)) == val(e, f, a, s, w),
    ensures forall|k: int| 0 <= k < lt_lf(lt, x, tg).len() ==> gholds(n, #[trigger] lt_lf(lt, x, tg)[k]),
{
    if let Some((Sym::ViewLen(k), c)) = lt {
        lemma_glin2(n, x, 1, tg(Var::L(k)), -1);
        assert(n(tg(Var::L(k))) == val(e, f, a, s, Var::L(k)));
    }
}

/// Every fact of `x + y` holds when every fact of each does.
proof fn lemma_cat_holds(n: spec_fn(EV) -> int, x: Seq<LF<EV>>, y: Seq<LF<EV>>)
    requires
        forall|k: int| 0 <= k < x.len() ==> gholds(n, #[trigger] x[k]),
        forall|k: int| 0 <= k < y.len() ==> gholds(n, #[trigger] y[k]),
    ensures forall|k: int| 0 <= k < (x + y).len() ==> gholds(n, #[trigger] (x + y)[k]),
{
    assert forall|k: int| 0 <= k < (x + y).len() implies gholds(n, #[trigger] (x + y)[k]) by {
        if k < x.len() { assert((x + y)[k] == x[k]); } else { assert((x + y)[k] == y[k - x.len()]); }
    }
}

/// A register's window.
#[verifier::spinoff_prover]
proof fn lemma_bnd_g(e: Env, f: Frame, a: AbsSt, s: MState, r: Gpr, tg: spec_fn(Var) -> EV, n: spec_fn(EV) -> int)
    requires desc(e, f, a, s), forall|w: Var| #[trigger] n(tg(w)) == val(e, f, a, s, w),
    ensures forall|k: int| 0 <= k < bnd(a, Var::G(r), tg).len() ==> gholds(n, #[trigger] bnd(a, Var::G(r), tg)[k]),
{
    let v = Var::G(r);
    let av = var_av(a.gpr, a.stk, v);
    if crate::gdom_prem::empty_w(av) {
        let x = lemma_val_of(e, f, a, s, v);
        assert(false);
    } else if narrow(av) {
        let x = lemma_val_of(e, f, a, s, v);
        lemma_rep_win(f, av, x);
        assert(n(tg(v)) == val(e, f, a, s, v));
        let x1 = seq![(tg(v), 1int)];
        lemma_glin1(n, tg(v), 1);
        match av.kind {
            Kind::Num => if av.range.lo >= 0 {
                lemma_win2(n, x1, av.range.lo as int, av.range.hi as int);
                lemma_lt_lf(e, f, a, s, n, av.range.lt, tg(v), tg);
                lemma_cat_holds(n, win2(x1, av.range.lo as int, av.range.hi as int), lt_lf(av.range.lt, tg(v), tg));
            } else {
                lemma_win2(n, x1, av.range.lo as int, av.range.hi as int);
            },
            Kind::Ptr(Region::Len(k)) => {
                lemma_len_base(e, f, a, s, k);
                assert(n(tg(Var::L(k))) == val(e, f, a, s, Var::L(k)));
                lemma_glin2(n, tg(v), 1, tg(Var::L(k)), -1);
                lemma_win2(n, seq![(tg(v), 1int), (tg(Var::L(k)), -1int)], av.range.lo as int, av.range.hi as int);
            },
            Kind::Ptr(_) => {
                lemma_win2(n, x1, av.range.lo as int, av.range.hi as int);
                lemma_lt_lf(e, f, a, s, n, av.range.lt, tg(v), tg);
                lemma_cat_holds(n, win2(x1, av.range.lo as int, av.range.hi as int), lt_lf(av.range.lt, tg(v), tg));
            },
            _ => {},
        }
    }
}

/// A slot's window, widened to hold 0 (a slot outside the stack reads as 0).
#[verifier::spinoff_prover]
proof fn lemma_bnd_s(e: Env, f: Frame, a: AbsSt, s: MState, o: i128, tg: spec_fn(Var) -> EV, n: spec_fn(EV) -> int)
    requires desc(e, f, a, s), forall|w: Var| #[trigger] n(tg(w)) == val(e, f, a, s, w),
    ensures forall|k: int| 0 <= k < bnd(a, Var::S(o), tg).len() ==> gholds(n, #[trigger] bnd(a, Var::S(o), tg)[k]),
{
    let v = Var::S(o);
    let av = var_av(a.gpr, a.stk, v);
    let (lo, hi) = (av.range.lo as int, av.range.hi as int);
    if narrow(av) && (av.kind is Num || (av.kind matches Kind::Ptr(r) && !(r is Len))) {
        assert(n(tg(v)) == val(e, f, a, s, v));
        if in_slot(e, f, o as int) {
            let x = lemma_val_of(e, f, a, s, v);
            lemma_rep_win(f, av, x);
        }
        lemma_glin1(n, tg(v), 1);
        lemma_win2(n, seq![(tg(v), 1int)], if lo < 0 { lo } else { 0 }, if hi > 0 { hi } else { 0 });
    }
}

proof fn lemma_bnd(e: Env, f: Frame, a: AbsSt, s: MState, v: Var, tg: spec_fn(Var) -> EV, n: spec_fn(EV) -> int)
    requires desc(e, f, a, s), forall|w: Var| #[trigger] n(tg(w)) == val(e, f, a, s, w),
    ensures forall|k: int| 0 <= k < bnd(a, v, tg).len() ==> gholds(n, #[trigger] bnd(a, v, tg)[k]),
{
    match v {
        Var::G(r) => lemma_bnd_g(e, f, a, s, r, tg, n),
        Var::S(o) => lemma_bnd_s(e, f, a, s, o, tg, n),
        Var::L(k) => if k < a.lens.len() {
            reveal(lens_ok);
            assert(n(tg(v)) == val(e, f, a, s, v));
            lemma_glin1(n, tg(v), 1);
            lemma_win2(n, seq![(tg(v), 1int)], a.lens[k as int].0 as int, a.lens[k as int].1 as int);
        },
    }
}

proof fn lemma_bnds(e: Env, f: Frame, a: AbsSt, s: MState, vs: Seq<Var>, tg: spec_fn(Var) -> EV, n: spec_fn(EV) -> int)
    requires desc(e, f, a, s), forall|w: Var| #[trigger] n(tg(w)) == val(e, f, a, s, w),
    ensures forall|k: int| 0 <= k < bnds(a, vs, tg).len() ==> gholds(n, #[trigger] bnds(a, vs, tg)[k]),
    decreases vs.len(),
{
    if vs.len() > 0 {
        lemma_bnds(e, f, a, s, vs.drop_last(), tg, n);
        lemma_bnd(e, f, a, s, vs.last(), tg, n);
        lemma_cat_holds(n, bnds(a, vs.drop_last(), tg), bnd(a, vs.last(), tg));
    }
}

/// A `Len` register's point window as an equality: its two `bnd` facts.
proof fn lemma_beq(e: Env, f: Frame, a: AbsSt, s: MState, r: Gpr, tg: spec_fn(Var) -> EV, n: spec_fn(EV) -> int)
    requires desc(e, f, a, s), forall|w: Var| #[trigger] n(tg(w)) == val(e, f, a, s, w),
    ensures forall|k: int| 0 <= k < beq(a, r, tg).len() ==> gzero(n, #[trigger] beq(a, r, tg)[k]),
{
    let av = var_av(a.gpr, a.stk, Var::G(r));
    if let Kind::Ptr(Region::Len(k)) = av.kind {
        if narrow(av) && av.range.lo == av.range.hi {
            lemma_bnd_g(e, f, a, s, r, tg, n);
            let x = seq![(tg(Var::G(r)), 1int), (tg(Var::L(k)), -1int)];
            let w = bnd(a, Var::G(r), tg);
            assert(w == win2(x, av.range.lo as int, av.range.hi as int));
            assert(gholds(n, w[0]) && gholds(n, w[1]));
            lemma_glin_neg(n, x);
            assert(gzero(n, beq(a, r, tg)[0]));
        }
    }
}

proof fn lemma_beqs(e: Env, f: Frame, a: AbsSt, s: MState, m: nat, tg: spec_fn(Var) -> EV, n: spec_fn(EV) -> int)
    requires desc(e, f, a, s), forall|w: Var| #[trigger] n(tg(w)) == val(e, f, a, s, w),
    ensures forall|k: int| 0 <= k < beqs(a, m, tg).len() ==> gzero(n, #[trigger] beqs(a, m, tg)[k]),
    decreases m,
{
    if m > 0 {
        let (x, y) = (beqs(a, (m - 1) as nat, tg), beq(a, crate::decode_core::gpr_of((m - 1) as u8), tg));
        lemma_beqs(e, f, a, s, (m - 1) as nat, tg, n);
        lemma_beq(e, f, a, s, crate::decode_core::gpr_of((m - 1) as u8), tg, n);
        assert forall|k: int| 0 <= k < (x + y).len() implies gzero(n, #[trigger] (x + y)[k]) by {
            if k < x.len() { assert((x + y)[k] == x[k]); } else { assert((x + y)[k] == y[k - x.len()]); }
        }
    }
}

proof fn lemma_p_bound1(e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, t: MState)
    requires desc(e, f, a, s), desc(e, f, b, t),
    ensures prem_holds(nu2(e, f, a, s, b, t), p_bound(a, b)),
{
    let n2 = nu2(e, f, a, s, b, t);
    assert forall|w: Var| #[trigger] n2(tpre()(w)) == val(e, f, a, s, w) by {}
    assert forall|w: Var| #[trigger] n2(tpost()(w)) == val(e, f, b, t, w) by {}
    lemma_bnds(e, f, a, s, gvars(a), tpre(), n2);
    lemma_bnds(e, f, b, t, gvars(b), tpost(), n2);
    lemma_cat_holds(n2, bnds(a, gvars(a), tpre()), bnds(b, gvars(b), tpost()));
    let (x, y) = (beqs(a, 16, tpre()), beqs(b, 16, tpost()));
    lemma_beqs(e, f, a, s, 16, tpre(), n2);
    lemma_beqs(e, f, b, t, 16, tpost(), n2);
    assert forall|k: int| 0 <= k < (x + y).len() implies gzero(n2, #[trigger] (x + y)[k]) by {
        if k < x.len() { assert((x + y)[k] == x[k]); } else { assert((x + y)[k] == y[k - x.len()]); }
    }
}

/// What `lemma_links` needs of view `vs[k]` at the root's entry: its length is its count times `z`, the count read
/// from its register or (inside the argument words) its stack slot.
pub open spec fn link_pre(e: Env, f: Frame, s: MState, v: ArgView, k: int, sa: nat) -> bool {
    match v.len {
        ViewLen::At(Loc::Reg(r), z) => k < f.views.len() && s.gpr[gi(r)] as int * z as int == f.views[k].1,
        ViewLen::At(Loc::Stack(o), z) => o <= 8 * sa ==> (k < f.views.len() && in_slot(e, f, o as int)
            && read64(s, addr(f, Region::Stack, o as int)) is Some
            && read64(s, addr(f, Region::Stack, o as int))->Some_0 as int * z as int == f.views[k].1),
        _ => true,
    }
}

/// C5 (L8's seed link): a view `At(Reg(r), z)` whose count `r` the state reads as its unsigned value and whose length
/// is that count times `z` (the root's entry) has `z·r - L(k) == 0`; so has a view `At(Stack(o), z)` whose count is
/// the slot at `o` (NUMB5), inside the stack (`o <= 8·sa`, `sa` its argument words).
pub proof fn lemma_links(e: Env, f: Frame, ss: AbsSt, s: MState, vs: Seq<ArgView>, sa: nat)
    requires
        desc(e, f, ss, s), vs.len() <= u64::MAX,
        forall|k: int| 0 <= k < vs.len() ==> #[trigger] link_pre(e, f, s, vs[k], k, sa),
    ensures forall|q: int| 0 <= q < links(ss, vs, sa).len() ==> gzero(nu2(e, f, ss, s, ss, s), #[trigger] links(ss, vs, sa)[q]),
    decreases vs.len(),
{
    hide(desc);
    if vs.len() > 0 {
        let p = vs.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies #[trigger] link_pre(e, f, s, p[k], k, sa) by {
            assert(p[k] == vs[k]);
            assert(link_pre(e, f, s, vs[k], k, sa));
        }
        lemma_links(e, f, ss, s, p, sa);
        let k = vs.len() - 1;
        let n2 = nu2(e, f, ss, s, ss, s);
        let lk = link_k(ss, vs.last(), k, sa);
        assert(link_pre(e, f, s, vs[k], k, sa));
        if let ViewLen::At(Loc::Reg(r), z) = vs.last().len {
            if uv(ss.gpr[gi(r)]) {
                assert(vs[k] == vs.last());
                lemma_gpr_of(r);
                lemma_val_g(e, f, ss, s, r);
                let xr = s.gpr[gi(r)] as int;
                assert(match vs[k].len {
                    ViewLen::At(Loc::Reg(r), z) => k < f.views.len() && s.gpr[gi(r)] as int * z as int == f.views[k].1,
                    _ => true,
                });
                assert(xr * z as int == f.views[k].1);
                assert(n2(EV::Post(Var::G(r))) == xr);
                assert(n2(EV::Post(Var::L(k as u64))) == f.views[k].1);
                assert(z as int * xr == xr * z as int) by (nonlinear_arith);
                lemma_glin2(n2, EV::Post(Var::G(r)), z as int, EV::Post(Var::L(k as u64)), -1);
                assert(gzero(n2, lk[0]));
            }
        }
        if let ViewLen::At(Loc::Stack(o), z) = vs.last().len {
            if o <= 8 * sa && uv(slot_av(ss.stk, o as int)) {
                assert(vs[k] == vs.last());
                reveal(desc);
                crate::sound_rel_ref::lemma_val_s(e, f, ss, s, o as i128);
                let xr = read64(s, addr(f, Region::Stack, o as int))->Some_0 as int;
                assert(n2(EV::Post(Var::S(o as i128))) == xr);
                assert(n2(EV::Post(Var::L(k as u64))) == f.views[k].1);
                assert(z as int * xr == xr * z as int) by (nonlinear_arith);
                lemma_glin2(n2, EV::Post(Var::S(o as i128)), z as int, EV::Post(Var::L(k as u64)), -1);
                assert(gzero(n2, lk[0]));
            }
        }
        let ls = links(ss, p, sa);
        assert forall|q: int| 0 <= q < (ls + lk).len() implies gzero(n2, #[trigger] (ls + lk)[q]) by {
            if q < ls.len() { assert((ls + lk)[q] == ls[q]); } else { assert((ls + lk)[q] == lk[q - ls.len()]); }
        }
    }
}

/// L8: the windows before and after a step as facts.
pub proof fn lemma_p_bound()
    ensures st_p_bound(),
{
    assert forall|e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, t: MState|
        desc(e, f, a, s) && desc(e, f, b, t) implies #[trigger] prem_holds(nu2(e, f, a, s, b, t), p_bound(a, b)) by {
        lemma_p_bound1(e, f, a, s, b, t);
    }
}

} // verus!
