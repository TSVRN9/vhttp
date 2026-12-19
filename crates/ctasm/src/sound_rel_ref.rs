//! CT-ASM NUM-R3 (docs/design/ct-asm.md §15.4 `lemma_rel_refine`): the facts `rel_ref::rel_ref` gives a `jcc` edge or
//! a `cmovcc` hold of the state the run lands in. With `sound_rel.rs`, a place `rel::rel_ok` is revealed (R-A3).
//! - Kept facts: each variable has one value in both states (`sound_rel::lemma_val_eq`, R-A1), and the step changes
//!   no variable they read (`lemma_val_frame`).
//! - `jcc`: the flags' comparison (`cmp_ok`) and the edge give `p rel q` of the unsigned values, which are the
//!   variables' values (`uv`); a target equal to the fall-through adds nothing, otherwise the edge index is the
//!   branch's outcome (`lemma_wrap_inj`). `!=`: `lemma_gap` (N3).
//! - `cmovcc`: the result is the source, or the old destination when the not-taken relation holds (`lemma_cmov_exec`).
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::{insn_at, succ_at};
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::rel_ops::cong_at;
#[cfg(verus_keep_ghost)]
use crate::rel_ref::*;
#[cfg(verus_keep_ghost)]
use crate::seed::{read64, wrap};
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::{decoded, step, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{cond, merge_gpr};
#[cfg(verus_keep_ghost)]
use crate::sem_ctl::{rsp_of, with_rsp_rip};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_ctl::{lemma_cond_some_ctl, lemma_desc_parts_ctl, lemma_jcc_step_ctl, lemma_post_jcc_ctl, lemma_pre0_ctl, s1_ctl};
#[cfg(verus_keep_ghost)]
use crate::sound_ctl_ref::{holds_ctl, lemma_rel_cmp_ctl};
#[cfg(verus_keep_ghost)]
use crate::sound_rd::lemma_slot_at;
#[cfg(verus_keep_ghost)]
use crate::sound_rel::{lemma_cong_at, lemma_val_eq};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{slot_at, two64};
#[cfg(verus_keep_ghost)]
use crate::theorem::ctx_of;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_small_mod};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_pos, lemma_pow2_strictly_increases, pow2};
use vstd::prelude::*;

verus! {

// ---- sequences ----

/// An element of a filter is one of the sequence's, and passes.
proof fn lemma_filter_src<A>(s: Seq<A>, p: spec_fn(A) -> bool, i: int) -> (k: int)
    requires 0 <= i < s.filter(p).len(),
    ensures 0 <= k < s.len(), s[k] == s.filter(p)[i], p(s[k]),
    decreases s.len(),
{
    reveal(Seq::filter);
    let d = s.drop_last();
    if s.len() == 0 {
        0
    } else if p(s.last()) && i == d.filter(p).len() {
        s.len() - 1
    } else {
        let k = lemma_filter_src(d, p, i);
        k
    }
}

// ---- values ----

/// A value `uvl` describes is its representative (a slice length is at most `user_top`, `frame_ok`).
proof fn lemma_uv_rep(e: Env, f: Frame, s: MState, v: AbsVal, x: u64)
    requires uvl(v), val_ok(f, v, x), frame_ok(e, f, s),
    ensures rep(f, v, x) == x as int,
{
    if let Kind::Ptr(Region::Len(k)) = v.kind {
        let o = choose|o: int| #[trigger] ptr_off(f, Region::Len(k), o, x) && v.range.lo <= o <= v.range.hi
            && lt_ok(f, v.range.lt, o);
        let b = base(f, Region::Len(k));
        if k < f.views.len() {
            assert(f.views[k as int].1 <= crate::seed::user_top());
        }
        assert(0 <= b <= crate::seed::user_top());
        lemma_small_mod((b + o) as nat, two64() as nat);
        assert(x as int == b + o);
        lemma_small_mod((x as int - b - v.range.lo) as nat, two64() as nat);
    } else {
        lemma_small_mod((x as int - v.range.lo) as nat, two64() as nat);
    }
}

/// A register `uv` describes has its value.
pub proof fn lemma_val_g(e: Env, f: Frame, b: AbsSt, t: MState, r: Gpr)
    requires desc(e, f, b, t), uvl(b.gpr[gpr_index(r) as int]),
    ensures val(e, f, b, t, Var::G(r)) == t.gpr[gpr_index(r) as int] as int,
{
    lemma_gpr_of(r);
    lemma_uv_rep(e, f, t, b.gpr[gpr_index(r) as int], t.gpr[gpr_index(r) as int]);
}

/// A stack slot `uv` describes, inside the stack and readable, has its value.
pub proof fn lemma_val_s(e: Env, f: Frame, b: AbsSt, t: MState, o: i128)
    requires desc(e, f, b, t), uvl(slot_av(b.stk, o as int)), in_slot(e, f, o as int), read64(t, addr(f, Region::Stack, o as int)) is Some,
    ensures val(e, f, b, t, Var::S(o)) == read64(t, addr(f, Region::Stack, o as int))->Some_0 as int,
{
    let x = read64(t, addr(f, Region::Stack, o as int))->Some_0;
    if slot_at(b.stk, o as int) is Some {
        let k = lemma_slot_at(b.stk, o as int);
        assert(slot_ok(e, f, b.stk[k], t));
    }
    lemma_uv_rep(e, f, t, slot_av(b.stk, o as int), x);
}

/// A variable the step leaves alone has the same value after it.
proof fn lemma_val_frame(e: Env, f: Frame, a: AbsSt, s: MState, t: MState, v: Var)
    requires t.mem == s.mem, v matches Var::G(r) ==> t.gpr[gpr_index(r) as int] == s.gpr[gpr_index(r) as int],
    ensures val(e, f, a, t, v) == val(e, f, a, s, v),
{
    if let Var::S(o) = v {
        assert(read64(t, addr(f, Region::Stack, o as int)) == read64(s, addr(f, Region::Stack, o as int)));
    }
}

/// `x - y <= 0`, `x != y` and the same remainder mod `m` give `x - y + m <= 0`.
proof fn lemma_gap(x: int, y: int, m: int, r: int)
    requires m > 0, x % m == r, y % m == r, x - y <= 0, x != y,
    ensures x - y + m <= 0,
{
    lemma_fundamental_div_mod(x, m);
    lemma_fundamental_div_mod(y, m);
    let k = x / m - y / m;
    assert(x - y == m * k) by (nonlinear_arith) requires x == m * (x / m) + r, y == m * (y / m) + r, k == x / m - y / m;
    assert(m * k <= -m) by (nonlinear_arith) requires m > 0, m * k <= 0, m * k != 0;
}

/// Two image offsets at the same address are equal.
pub proof fn lemma_wrap_inj(b: int, x: u64, y: u64)
    requires wrap(b + x) == wrap(b + y),
    ensures x == y,
{
    let m = two64();
    lemma_fundamental_div_mod(b + x, m);
    lemma_fundamental_div_mod(b + y, m);
    let (q1, q2) = ((b + x) / m, (b + y) / m);
    assert((b + x) % m == (b + y) % m);
    assert(x - y == m * (q1 - q2)) by (nonlinear_arith)
        requires b + x == m * q1 + (b + x) % m, b + y == m * q2 + (b + y) % m, (b + x) % m == (b + y) % m;
    assert(q1 == q2) by (nonlinear_arith) requires x - y == m * (q1 - q2), m == 0x1_0000_0000_0000_0000int, 0 <= x < m, 0 <= y < m;
}

// ---- facts ----

/// A fact whose variables have the same values under `na` and `nb` holds under both or neither.
proof fn lemma_fact_eq(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, g: Fact)
    requires
        g.t0.a == 0 || na(g.t0.v) == nb(g.t0.v), g.t1.a == 0 || na(g.t1.v) == nb(g.t1.v), g.t2.a == 0 || na(g.t2.v) == nb(g.t2.v),
    ensures lin(na, g) == lin(nb, g),
{
    assert(g.t0.a as int * na(g.t0.v) == g.t0.a as int * nb(g.t0.v)) by (nonlinear_arith)
        requires g.t0.a == 0 || na(g.t0.v) == nb(g.t0.v);
    assert(g.t1.a as int * na(g.t1.v) == g.t1.a as int * nb(g.t1.v)) by (nonlinear_arith)
        requires g.t1.a == 0 || na(g.t1.v) == nb(g.t1.v);
    assert(g.t2.a as int * na(g.t2.v) == g.t2.a as int * nb(g.t2.v)) by (nonlinear_arith)
        requires g.t2.a == 0 || na(g.t2.v) == nb(g.t2.v);
}

/// The step keeps every variable but `kill`.
pub open spec fn frame_but(s: MState, t: MState, kill: Option<Var>) -> bool {
    &&& t.mem == s.mem
    &&& forall|r: Gpr| kill != Some(Var::G(r)) ==> #[trigger] t.gpr[gpr_index(r) as int] == s.gpr[gpr_index(r) as int]
}

/// The kept facts and congruences hold after the step, under the successor `b1` (`b`'s registers and slots).
#[verifier::spinoff_prover]
proof fn lemma_keep_holds(e: Env, f: Frame, a: AbsSt, b: AbsSt, b1: AbsSt, s: MState, t: MState, kill: Option<Var>)
    requires desc(e, f, a, s), desc(e, f, b, t), rel_ok(e, f, a, s), b1.gpr == b.gpr, b1.stk == b.stk, frame_but(s, t, kill),
    ensures
        forall|i: int| 0 <= i < keep_ref(a, b, kill).facts.len() ==> holds(nu(e, f, b1, t), #[trigger] keep_ref(a, b, kill).facts[i]),
        forall|i: int| 0 <= i < keep_ref(a, b, kill).cong.len() ==> cong_holds(nu(e, f, b1, t), #[trigger] keep_ref(a, b, kill).cong[i]),
{
    reveal(rel_ok);
    let (na, nb) = (nu(e, f, a, s), nu(e, f, b1, t));
    let k = keep_ref(a, b, kill);
    assert forall|v: Var| kill != Some(v) && compat(b.gpr, b.stk, a.gpr, a.stk, v) implies #[trigger] nb(v) == na(v) by {
        lemma_val_eq(e, f, b, b1, a, t, v);
        lemma_val_frame(e, f, a, s, t, v);
    }
    assert forall|i: int| 0 <= i < k.facts.len() implies holds(nb, #[trigger] k.facts[i]) by {
        let j = lemma_filter_src(a.rel.facts, |g: Fact| keep_fact_ref(a, b, kill, g), i);
        let g = a.rel.facts[j];
        assert(holds(na, g));
        lemma_fact_eq(nb, na, g);
    }
    assert forall|i: int| 0 <= i < k.cong.len() implies cong_holds(nb, #[trigger] k.cong[i]) by {
        let j = lemma_filter_src(a.rel.cong, |c: Cong| keep_cong_ref(a, b, kill, c), i);
        assert(cong_holds(na, a.rel.cong[j]));
        assert(nb(a.rel.cong[j].v) == na(a.rel.cong[j].v));
    }
}

/// `p r q` gives `rel_facts`.
proof fn lemma_rel_facts(n: spec_fn(Var) -> int, r: Rel, p: Var, q: Var)
    requires holds_ctl(r, n(p), n(q)),
    ensures forall|i: int| 0 <= i < rel_facts(r, p, q).len() ==> holds(n, #[trigger] rel_facts(r, p, q)[i]),
{
    assert forall|i: int| 0 <= i < rel_facts(r, p, q).len() implies holds(n, #[trigger] rel_facts(r, p, q)[i]) by {
        let g = rel_facts(r, p, q)[i];
        lemma_lin2(n, g);
    }
}

/// `x - y`'s value.
proof fn lemma_lin2(n: spec_fn(Var) -> int, g: Fact)
    requires g.t0.a == 1, g.t1.a == -1, g.t2.a == 0,
    ensures lin(n, g) == n(g.t0.v) - n(g.t1.v),
{
    assert(lin(n, g) == n(g.t0.v) - n(g.t1.v)) by (nonlinear_arith)
        requires g.t0.a == 1, g.t1.a == -1, g.t2.a == 0,
            lin(n, g) == g.t0.a as int * n(g.t0.v) + g.t1.a as int * n(g.t1.v) + g.t2.a as int * n(g.t2.v);
}

/// `p != q` gives `ne_facts` from facts and congruences that hold.
proof fn lemma_ne_facts(n: spec_fn(Var) -> int, k: NumRelS, p: Var, q: Var)
    requires
        n(p) != n(q),
        forall|i: int| 0 <= i < k.facts.len() ==> holds(n, #[trigger] k.facts[i]),
        forall|i: int| 0 <= i < k.cong.len() ==> cong_holds(n, #[trigger] k.cong[i]),
    ensures forall|i: int| 0 <= i < ne_facts(k, p, q).len() ==> holds(n, #[trigger] ne_facts(k, p, q)[i]),
{
    let pr = |g: Fact| le0(g, p, q);
    let d = ne_gap(k.cong, p, q);
    assert forall|i: int| 0 <= i < ne_facts(k, p, q).len() implies holds(n, #[trigger] ne_facts(k, p, q)[i]) by {
        let j = lemma_filter_src(k.facts, pr, i);
        let g = k.facts[j];
        assert(holds(n, g));
        let (x0, x1) = (n(g.t0.v), n(g.t1.v));
        lemma_lin2(n, g);
        lemma_lin2(n, with_c(g, d));
        assert(x0 != x1);
        if d != 1 {
            let (x, y) = (cong_at(k.cong, p)->Some_0, cong_at(k.cong, q)->Some_0);
            let ix = lemma_cong_at(k.cong, p);
            let iy = lemma_cong_at(k.cong, q);
            assert(cong_holds(n, k.cong[ix]) && cong_holds(n, k.cong[iy]));
            lemma_pow2_pos(x.t as nat);
            lemma2_to64();
            if x.t < 6 { lemma_pow2_strictly_increases(x.t as nat, 6); }
            assert(d as int == pow2(x.t as nat));
            lemma_gap(x0, x1, pow2(x.t as nat) as int, x.r as int);
        }
        assert(lin(n, with_c(g, d)) == lin(n, g));
    }
}

/// `weak(r)` holds of `x r y`, and of `x == y`.
proof fn lemma_weak(r: Rel, x: int, y: int)
    requires holds_ctl(r, x, y) || x == y,
    ensures holds_ctl(weak(r), x, y),
{
}

// ---- jcc ----

/// The values `cmp_vars` names, compared by the flags, stand in `rel_of(c, taken)` on the edge `taken`.
#[verifier::spinoff_prover]
pub proof fn lemma_cmp_vals(e: Env, f: Frame, a: AbsSt, b: AbsSt, s: MState, t: MState, c: Cond, taken: bool, p: Var, q: Var)
    requires
        desc(e, f, a, s), desc(e, f, b, t), t.gpr == s.gpr, t.mem == s.mem, cond(c, s.flags) == Some(taken),
        cmp_vars(a.cmp) == Some((p, q)), uvl(var_av(b.gpr, b.stk, p)), uvl(var_av(b.gpr, b.stk, q)),
    ensures holds_ctl(rel_of(c, taken), val(e, f, b, t, p), val(e, f, b, t, q)),
{
    match a.cmp->Some_0 {
        CmpFact::Cmp { w, a: x, b: o } => {
            let y = o->Reg_0;
            lemma_gpr_of(x);
            lemma_gpr_of(y);
            lemma_small_mod(s.gpr[gpr_index(x) as int] as nat, two64() as nat);
            lemma_small_mod(s.gpr[gpr_index(y) as int] as nat, two64() as nat);
            lemma_val_g(e, f, b, t, x);
            lemma_val_g(e, f, b, t, y);
            lemma_rel_cmp_ctl(s.flags, c, taken, s.gpr[gpr_index(x) as int] as int, s.gpr[gpr_index(y) as int] as int);
        },
        CmpFact::Slot { a: x, o, swap } => {
            reveal(slot_cmp);
            let ad = addr(f, Region::Stack, o as int);
            assert(read64(t, ad) == read64(mem_st(s.mem), ad));
            lemma_gpr_of(x);
            lemma_val_g(e, f, b, t, x);
            lemma_val_s(e, f, b, t, o);
            let (xv, yv) = (s.gpr[gpr_index(x) as int] as int, read64(t, ad)->Some_0 as int);
            if swap { lemma_rel_cmp_ctl(s.flags, c, taken, yv, xv); } else { lemma_rel_cmp_ctl(s.flags, c, taken, xv, yv); }
        },
        _ => {},
    }
}

/// What a `jcc` step does: nothing but `rip`, which is the target when the condition holds, else the fall-through.
#[verifier::spinoff_prover]
pub proof fn lemma_jcc_w(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, c: Cond, tg: u64, n: nat, succ: Seq<(u64, AbsSt)>, t: MState)
    requires
        insn_at(e.img, pc) == Some((Instr::Jcc { c, t: tg }, n)), post(e, Instr::Jcc { c, t: tg }, pc, n, a) == Some(succ),
        at_pc(e, f, pc, s), desc(e, f, a, s),
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t,
    ensures
        t.gpr == s.gpr, t.mem == s.mem, succ.len() == 2, succ[0].0 == tg, succ[1].0 == (pc + n) as u64, cond(c, s.flags) is Some,
        t.rip == if cond(c, s.flags)->Some_0 { wrap(f.b + tg) } else { wrap(f.b + ((pc + n) as u64)) },
{
    hide(crate::decode::encodes);
    hide(desc);
    hide(refine);
    hide(post);
    hide(decoded);
    hide(step);
    let i = Instr::Jcc { c, t: tg };
    lemma_pre0_ctl(e, f, pc, a, s, i, n, succ);
    lemma_post_jcc_ctl(e, c, tg, pc, n, a, succ);
    let u = s1_ctl(s, n);
    lemma_cond_some_ctl(e, f, a, u, c);
    let bb = cond(c, u.flags)->Some_0;
    lemma_jcc_step_ctl(ctx_of(e.img, e.seed, f.b), s, c, wrap(f.b + tg), n, bb);
    assert(t.gpr =~= s.gpr);
}

/// The edge index is the branch's outcome unless the target is the fall-through.
#[verifier::spinoff_prover]
pub proof fn lemma_jcc_t(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, c: Cond, tg: u64, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires
        insn_at(e.img, pc) == Some((Instr::Jcc { c, t: tg }, n)), post(e, Instr::Jcc { c, t: tg }, pc, n, a) == Some(succ),
        at_pc(e, f, pc, s), desc(e, f, a, s),
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t, at_succ(e, f, succ, j, t),
    ensures
        t.gpr == s.gpr, t.mem == s.mem, succ.len() == 2, 0 <= j < succ.len(), desc(e, f, succ[j].1, t),
        (pc + n < two64() && tg != (pc + n) as u64) ==> cond(c, s.flags) == Some(j == 0),
{
    hide(desc);
    hide(post);
    hide(step);
    hide(at_pc);
    lemma_jcc_w(e, f, pc, a, s, c, tg, n, succ, t);
    let next = (pc + n) as u64;
    if tg != next {
        lemma_jcc_edge(f.b as int, tg, next, cond(c, s.flags)->Some_0, t.rip, j, succ[0].0, succ[1].0);
    }
}

/// The edge a `jcc` lands on (its `rip`) is the target exactly when the condition held, the target not being the
/// fall-through.
proof fn lemma_jcc_edge(fb: int, tg: u64, next: u64, cnd: bool, rip: u64, j: int, s0: u64, s1: u64)
    requires
        s0 == tg, s1 == next, tg != next, j == 0 || j == 1, rip == wrap(fb + if j == 0 { s0 } else { s1 }),
        rip == if cnd { wrap(fb + tg) } else { wrap(fb + next) },
    ensures cnd == (j == 0),
{
    if j == 0 { if !cnd { lemma_wrap_inj(fb, next, tg); } } else if cnd { lemma_wrap_inj(fb, next, tg); }
}

/// A taken or fallen-through `jcc` after a `cmp`: the facts `gen` adds hold, standalone.
proof fn lemma_jcc_gen(e: Env, f: Frame, a: AbsSt, b: AbsSt, b1: AbsSt, s: MState, t: MState, c: Cond, bb: bool, k: NumRelS)
    requires desc(e, f, a, s), desc(e, f, b, t), t.gpr == s.gpr, t.mem == s.mem, cond(c, s.flags) == Some(bb),
        b1.gpr == b.gpr, b1.stk == b.stk,
        forall|i: int| 0 <= i < k.facts.len() ==> holds(nu(e, f, b1, t), #[trigger] k.facts[i]),
        forall|i: int| 0 <= i < k.cong.len() ==> cong_holds(nu(e, f, b1, t), #[trigger] k.cong[i]),
    ensures forall|x: int| 0 <= x < gen(b, cmp_vars(a.cmp), rel_of(c, bb), k).len()
        ==> holds(nu(e, f, b1, t), #[trigger] gen(b, cmp_vars(a.cmp), rel_of(c, bb), k)[x]),
{
    let nb = nu(e, f, b1, t);
    if let Some((p, q)) = cmp_vars(a.cmp) {
        if uvl(var_av(b.gpr, b.stk, p)) && uvl(var_av(b.gpr, b.stk, q)) {
            lemma_cmp_vals(e, f, a, b, s, t, c, bb, p, q);
            assert(nb(p) == val(e, f, b, t, p) && nb(q) == val(e, f, b, t, q));
            if rel_of(c, bb) is Ne { lemma_ne_facts(nb, k, p, q); } else { lemma_rel_facts(nb, rel_of(c, bb), p, q); }
        }
    }
}

/// `add_facts` keeps what holds: the kept facts and congruences and the added facts.
proof fn lemma_cat_holds(n: spec_fn(Var) -> int, k: NumRelS, g: Seq<Fact>)
    requires
        forall|i: int| 0 <= i < k.facts.len() ==> holds(n, #[trigger] k.facts[i]),
        forall|i: int| 0 <= i < k.cong.len() ==> cong_holds(n, #[trigger] k.cong[i]),
        forall|i: int| 0 <= i < g.len() ==> holds(n, #[trigger] g[i]),
    ensures
        forall|x: int| 0 <= x < add_facts(k, g).facts.len() ==> holds(n, #[trigger] add_facts(k, g).facts[x]),
        forall|x: int| 0 <= x < add_facts(k, g).cong.len() ==> cong_holds(n, #[trigger] add_facts(k, g).cong[x]),
{
    let r = add_facts(k, g);
    assert forall|x: int| 0 <= x < r.facts.len() implies holds(n, #[trigger] r.facts[x]) by {
        if x >= k.facts.len() { assert(r.facts[x] == g[x - k.facts.len()]); } else { assert(r.facts[x] == k.facts[x]); }
    }
    assert forall|x: int| 0 <= x < r.cong.len() implies cong_holds(n, #[trigger] r.cong[x]) by {
        assert(r.cong[x] == k.cong[x]);
    }
}

/// The facts kept and added make the successor's `rel_ok`: standalone, so `rel_ok` is revealed only here.
proof fn lemma_jcc_fin(e: Env, f: Frame, b1: AbsSt, t: MState, k: NumRelS, g: Seq<Fact>)
    requires b1.rel == add_facts(k, g),
        forall|i: int| 0 <= i < k.facts.len() ==> holds(nu(e, f, b1, t), #[trigger] k.facts[i]),
        forall|i: int| 0 <= i < k.cong.len() ==> cong_holds(nu(e, f, b1, t), #[trigger] k.cong[i]),
        forall|i: int| 0 <= i < g.len() ==> holds(nu(e, f, b1, t), #[trigger] g[i]),
    ensures rel_ok(e, f, b1, t),
{
    reveal(rel_ok);
    lemma_cat_holds(nu(e, f, b1, t), k, g);
}

/// `lemma_rel_jcc` once the step is known: the facts kept and added make the successor's `rel_ok`.
#[verifier::spinoff_prover]
proof fn lemma_rel_jcc_core(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, c: Cond, tg: u64, n: nat,
    succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires
        post(e, Instr::Jcc { c, t: tg }, pc, n, a) == Some(succ), 0 <= j < succ.len(), desc(e, f, a, s),
        rel_ok(e, f, a, s), desc(e, f, succ[j].1, t), t.gpr == s.gpr, t.mem == s.mem,
        (pc + n < two64() && tg != (pc + n) as u64) ==> cond(c, s.flags) == Some(j == 0),
    ensures rel_ok(e, f, succ_at(e, Instr::Jcc { c, t: tg }, pc, n, a, succ, j), t),
{
    hide(desc);
    let i = Instr::Jcc { c, t: tg };
    let next = (pc + n) as u64;
    let b = succ[j].1;
    let r = rel_post(e, i, pc, n, a, j, b);
    let b1 = succ_at(e, i, pc, n, a, succ, j);
    lemma_desc_parts_ctl(e, f, a, s);
    lemma_desc_parts_ctl(e, f, b, t);
    let k = keep_ref(a, b, None);
    let nb = nu(e, f, b1, t);
    lemma_keep_holds(e, f, a, b, b1, s, t, None);
    let g = if pc + n >= two64() || tg == next { seq![] } else { gen(b, cmp_vars(a.cmp), rel_of(c, j == 0), k) };
    assert(r == add_facts(k, g));
    if !(pc + n >= two64() || tg == next) {
        lemma_jcc_gen(e, f, a, b, b1, s, t, c, j == 0, k);
    }
    assert forall|x: int| 0 <= x < g.len() implies holds(nb, #[trigger] g[x]) by {
        if !(pc + n >= two64() || tg == next) { assert(g == gen(b, cmp_vars(a.cmp), rel_of(c, j == 0), k)); }
    }
    lemma_jcc_fin(e, f, b1, t, k, g);
}
/// A `jcc` edge's facts.
#[verifier::spinoff_prover]
proof fn lemma_rel_jcc(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, c: Cond, tg: u64, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires
        insn_at(e.img, pc) == Some((Instr::Jcc { c, t: tg }, n)), post(e, Instr::Jcc { c, t: tg }, pc, n, a) == Some(succ),
        at_pc(e, f, pc, s), desc(e, f, a, s), rel_ok(e, f, a, s),
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t, at_succ(e, f, succ, j, t),
    ensures rel_ok(e, f, succ_at(e, Instr::Jcc { c, t: tg }, pc, n, a, succ, j), t),
{
    hide(desc);
    hide(post);
    hide(step);
    hide(at_pc);
    lemma_jcc_t(e, f, pc, a, s, c, tg, n, succ, t, j);
    let i = Instr::Jcc { c, t: tg };
    let next = (pc + n) as u64;
    let b = succ[j].1;
    let r = rel_post(e, i, pc, n, a, j, b);
    let b1 = succ_at(e, i, pc, n, a, succ, j);
    lemma_rel_jcc_core(e, f, pc, a, s, c, tg, n, succ, t, j);
}

// ---- cmovcc ----

/// What `cmovcc dst, src` does: only `dst` changes; at 64 bits with a register source it is the source when the
/// condition holds, else the old value.
#[verifier::spinoff_prover]
pub proof fn lemma_cmov_exec(ctx: crate::sem::Ctx, s: MState, c: Cond, w: Width, dst: Gpr, src: Opnd, n: nat, t: MState)
    requires decoded(s) == Some((Instr::Cmov { c, w, dst, src }, n)), step(ctx, s) matches StepOut::Next(t1, _) && t1 == t,
        s.gpr.len() == 16,
    ensures
        t.mem == s.mem, cond(c, s.flags) is Some, t.gpr.len() == 16,
        forall|k: int| 0 <= k < 16 && k != gpr_index(dst) ==> #[trigger] t.gpr[k] == s.gpr[k],
        w == Width::W8 ==> (src matches Opnd::Reg(y) ==>
            t.gpr[gpr_index(dst) as int] == if cond(c, s.flags)->Some_0 { s.gpr[gpr_index(y) as int] } else { s.gpr[gpr_index(dst) as int] }),
{
    hide(crate::sem::exec_alu);
    hide(crate::sem::exec_mov);
    hide(crate::sem::exec_ctl);
    hide(crate::sem::exec_shift);
    hide(crate::sem::exec_arith);
    hide(crate::sem::exec_sse);
    hide(crate::sem::exec_str);
    lemma_gpr_of(dst);
    if let Opnd::Reg(y) = src {
        lemma_gpr_of(y);
        lemma_small_mod(s.gpr[gpr_index(y) as int] as nat, two64() as nat);
        lemma_small_mod(s.gpr[gpr_index(dst) as int] as nat, two64() as nat);
    }
}

/// `cmovcc dst, y` after `cmp` of `dst` and `y`: `weak` of the not-taken relation holds of the result and `y`.
#[verifier::spinoff_prover]
pub proof fn lemma_cmov_gen(e: Env, f: Frame, a: AbsSt, b: AbsSt, b1: AbsSt, s: MState, t: MState, c: Cond, dst: Gpr, y: Gpr)
    requires
        desc(e, f, a, s), desc(e, f, b, t), b1.gpr == b.gpr, b1.stk == b.stk, cmov_pair(cmp_vars(a.cmp), dst, y),
        uvl(b.gpr[gpr_index(dst) as int]), uvl(b.gpr[gpr_index(y) as int]), cond(c, s.flags) is Some,
        t.gpr[gpr_index(y) as int] == s.gpr[gpr_index(y) as int],
        t.gpr[gpr_index(dst) as int] == if cond(c, s.flags)->Some_0 { s.gpr[gpr_index(y) as int] } else { s.gpr[gpr_index(dst) as int] },
    ensures ({
        let (p, q) = cmp_vars(a.cmp)->Some_0;
        &&& holds_ctl(weak(rel_of(c, false)), val(e, f, b1, t, p), val(e, f, b1, t, q))
        &&& forall|i: int| 0 <= i < rel_facts(weak(rel_of(c, false)), p, q).len()
            ==> holds(nu(e, f, b1, t), #[trigger] rel_facts(weak(rel_of(c, false)), p, q)[i])
    }),
{
    let nb = nu(e, f, b1, t);
    let (p, q) = cmp_vars(a.cmp)->Some_0;
    lemma_gpr_of(dst);
    lemma_gpr_of(y);
    let (id, iy) = (gpr_index(dst) as int, gpr_index(y) as int);
    lemma_val_g(e, f, b, t, dst);
    lemma_val_g(e, f, b, t, y);
    assert(nb(Var::G(dst)) == t.gpr[id] as int && nb(Var::G(y)) == t.gpr[iy] as int);
    assert(a.cmp->Some_0 is Cmp);
    let (x, x2) = (a.cmp->Some_0->Cmp_a, a.cmp->Some_0->Cmp_b->Reg_0);
    lemma_gpr_of(x);
    lemma_gpr_of(x2);
    let (ix, ix2) = (gpr_index(x) as int, gpr_index(x2) as int);
    lemma_small_mod(s.gpr[ix] as nat, two64() as nat);
    lemma_small_mod(s.gpr[ix2] as nat, two64() as nat);
    if !cond(c, s.flags)->Some_0 {
        lemma_rel_cmp_ctl(s.flags, c, false, s.gpr[ix] as int, s.gpr[ix2] as int);
    }
    lemma_weak(rel_of(c, false), nb(p), nb(q));
    lemma_rel_facts(nb, weak(rel_of(c, false)), p, q);
}

/// A `cmovcc`'s facts.
#[verifier::spinoff_prover]
proof fn lemma_rel_cmov(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires
        i is Cmov, insn_at(e.img, pc) == Some((i, n)), post(e, i, pc, n, a) == Some(succ),
        at_pc(e, f, pc, s), desc(e, f, a, s), rel_ok(e, f, a, s),
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t, at_succ(e, f, succ, j, t),
    ensures rel_ok(e, f, succ_at(e, i, pc, n, a, succ, j), t),
{
    hide(desc);
    hide(post);
    hide(step);
    let (c, w, dst, src) = (i->Cmov_c, i->Cmov_w, i->Cmov_dst, i->Cmov_src);
    lemma_desc_parts_ctl(e, f, a, s);
    lemma_cmov_exec(ctx_of(e.img, e.seed, f.b), s, c, w, dst, src, n, t);
    let kill = Some(Var::G(dst));
    lemma_gpr_of(dst);
    assert forall|r: Gpr| kill != Some(Var::G(r)) implies #[trigger] t.gpr[gpr_index(r) as int] == s.gpr[gpr_index(r) as int] by {
        lemma_gpr_of(r);
    }
    let b = succ[j].1;
    let r = rel_post(e, i, pc, n, a, j, b);
    let b1 = succ_at(e, i, pc, n, a, succ, j);
    lemma_desc_parts_ctl(e, f, b, t);
    let k = keep_ref(a, b, kill);
    let nb = nu(e, f, b1, t);
    lemma_keep_holds(e, f, a, b, b1, s, t, kill);
    let cv = cmp_vars(a.cmp);
    let rw = weak(rel_of(c, false));
    let g = cmov_g(b, cv, rw, k, w, dst, src);
    assert(r == add_facts(k, g));
    lemma_cmov_gs(e, f, a, b, b1, s, t, c, w, dst, src, k);
    lemma_add_ok(e, f, b1, t, k, g);
}

/// The facts a `cmovcc` generates.
pub open spec fn cmov_g(b: AbsSt, cv: Option<(Var, Var)>, rw: Rel, k: NumRelS, w: Width, dst: Gpr, src: Opnd) -> Seq<Fact> {
    match src { Opnd::Reg(y) => if w == Width::W8 && cmov_pair(cv, dst, y) { gen(b, cv, rw, k) } else { seq![] }, _ => seq![] }
}

/// `cmov_g`'s facts hold after the `cmovcc`.
#[verifier::spinoff_prover]
proof fn lemma_cmov_gs(e: Env, f: Frame, a: AbsSt, b: AbsSt, b1: AbsSt, s: MState, t: MState, c: Cond, w: Width, dst: Gpr, src: Opnd, k: NumRelS)
    requires
        desc(e, f, a, s), desc(e, f, b, t), b1.gpr == b.gpr, b1.stk == b.stk, cond(c, s.flags) is Some,
        forall|r: Gpr| Some(Var::G(dst)) != Some(Var::G(r)) ==> #[trigger] t.gpr[gpr_index(r) as int] == s.gpr[gpr_index(r) as int],
        w == Width::W8 ==> (src matches Opnd::Reg(y) ==>
            t.gpr[gpr_index(dst) as int] == if cond(c, s.flags)->Some_0 { s.gpr[gpr_index(y) as int] } else { s.gpr[gpr_index(dst) as int] }),
    ensures ({
        let g = cmov_g(b, cmp_vars(a.cmp), weak(rel_of(c, false)), k, w, dst, src);
        forall|x: int| 0 <= x < g.len() ==> holds(nu(e, f, b1, t), #[trigger] g[x])
    }),
{
    hide(desc);
    let (cv, rw, nb) = (cmp_vars(a.cmp), weak(rel_of(c, false)), nu(e, f, b1, t));
    let g = cmov_g(b, cv, rw, k, w, dst, src);
    lemma_gpr_of(dst);
    assert forall|x: int| 0 <= x < g.len() implies holds(nb, #[trigger] g[x]) by {
        if let Opnd::Reg(y) = src {
            if w == Width::W8 && cmov_pair(cv, dst, y) && uvl(var_av(b.gpr, b.stk, Var::G(dst))) && uvl(var_av(b.gpr, b.stk, Var::G(y))) {
                lemma_gpr_of(y);
                lemma_cmov_gen(e, f, a, b, b1, s, t, c, dst, y);
            }
        }
    }
}

/// `add_facts(k, g)` holds where `k`'s facts and congruences and `g`'s facts do.
#[verifier::spinoff_prover]
proof fn lemma_add_ok(e: Env, f: Frame, b1: AbsSt, t: MState, k: NumRelS, g: Seq<Fact>)
    requires
        b1.rel == add_facts(k, g),
        forall|x: int| 0 <= x < k.facts.len() ==> holds(nu(e, f, b1, t), #[trigger] k.facts[x]),
        forall|x: int| 0 <= x < k.cong.len() ==> cong_holds(nu(e, f, b1, t), #[trigger] k.cong[x]),
        forall|x: int| 0 <= x < g.len() ==> holds(nu(e, f, b1, t), #[trigger] g[x]),
    ensures rel_ok(e, f, b1, t),
{
    reveal(rel_ok);
    let (r, nb) = (b1.rel, nu(e, f, b1, t));
    assert forall|x: int| 0 <= x < r.facts.len() implies holds(nb, #[trigger] r.facts[x]) by {
        if x >= k.facts.len() { assert(r.facts[x] == g[x - k.facts.len()]); } else { assert(r.facts[x] == k.facts[x]); }
    }
    assert forall|x: int| 0 <= x < r.cong.len() implies cong_holds(nb, #[trigger] r.cong[x]) by {
        assert(r.cong[x] == k.cong[x]);
    }
}

/// §15.4 `lemma_rel_refine`: a `jcc` edge's or a `cmovcc`'s facts (`rel_ref`) hold of the state the run lands in.
pub proof fn lemma_rel_refine(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires
        i is Jcc || i is Cmov, insn_at(e.img, pc) == Some((i, n)), post(e, i, pc, n, a) == Some(succ),
        at_pc(e, f, pc, s), desc(e, f, a, s), rel_ok(e, f, a, s),
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t, at_succ(e, f, succ, j, t),
    ensures rel_ok(e, f, succ_at(e, i, pc, n, a, succ, j), t),
{
    if let Instr::Jcc { c, t: tg } = i {
        lemma_rel_jcc(e, f, pc, a, s, c, tg, n, succ, t, j);
    } else {
        lemma_rel_cmov(e, f, pc, a, s, i, n, succ, t, j);
    }
}

} // verus!
