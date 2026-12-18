//! CT-ASM NUM-R3 (docs/design/ct-asm.md §15.2 N4, §15.4 `lemma_rel_refine`): the facts a `jcc` edge or a `cmovcc`
//! adds from the flags' origin (`CmpFact`, NUM-F), as `rel::rel_post`'s arm for those two instructions.
//! - Kept: `a`'s facts and congruences whose variables mean in the successor what they mean in `a` (`compat` from the
//!   successor to `a`: a refined window lies inside the old one, R-A1), minus those on the register a `cmovcc`
//!   writes.
//! - `jcc`: a 64-bit `cmp p, q` (two registers, or a register and a stack slot) gives `p rel q` on each edge as a
//!   linear fact when both read as unsigned values in the successor (`uvl`: a number, or a slice length, NUM-B). On a `!=` edge a kept `p - q <= 0`
//!   becomes `p - q + 1 <= 0`, or `+ 2^t` when `p` and `q` have the same congruence mod `2^t` (N3). A `jcc` whose
//!   target is its fall-through refines neither edge (the run's successor index is not determined by its pc).
//! - `cmovcc dst, y` (64-bit) after `cmp` of `dst` and `y`: the result is `y`, or `dst` when the not-taken relation
//!   holds, so `dst' rel y` with `rel` that relation widened to include equality (`weak`).
//! Unary comparisons (`cmp x, k`, `test`, `Res`) add no fact: the interval refinement already carries them.
use crate::isa::{Instr, Opnd, Width};
use crate::judge_ctl::Rel;
use crate::refine_ctl_x::rel_of_x;
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::isa::Gpr;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::rel_of;
#[cfg(verus_keep_ghost)]
use crate::rel_ops::cong_at;
use crate::rel_x::{compat_x, cong_at_x, eq_var, fact_compat_x, p2_x, var_av_x};
use crate::taint::*;
use crate::taint_ops::{eq_kind, eq_width};
#[cfg(verus_keep_ghost)]
use crate::taint_ops::two64;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

// ---- spec ----

/// The two 64-bit values the flags compared, as variables: `cmp x, y` of two registers, or of a register and a stack
/// slot (`swap`: the slot first).
pub open spec fn cmp_vars(c: Option<CmpFact>) -> Option<(Var, Var)> {
    match c {
        Some(CmpFact::Cmp { w: Width::W8, a: x, b: Opnd::Reg(y) }) => Some((Var::G(x), Var::G(y))),
        Some(CmpFact::Slot { a: x, o, swap }) => Some(if swap { (Var::S(o), Var::G(x)) } else { (Var::G(x), Var::S(o)) }),
        _ => None,
    }
}

/// `v`'s representative is the unsigned value it describes: a number in `[0, 2^64)`.
pub open spec fn uv(v: AbsVal) -> bool { v.kind is Num && 0 <= v.range.lo && v.range.hi < two64() }

/// `uv`, or a view's length plus an offset in `[0, 2^63)` (NUM-B): a length is at most `user_top` (`frame_ok`), so the
/// representative `len + o` is the unsigned value too. A `cmp` of an index against a slice length reads it.
pub open spec fn uvl(v: AbsVal) -> bool {
    uv(v) || (v.kind matches Kind::Ptr(Region::Len(_)) && 0 <= v.range.lo && v.range.hi < 0x8000_0000_0000_0000)
}

/// `ap*p + aq*q + c <= 0`.
pub open spec fn fact2(p: Var, ap: i64, q: Var, aq: i64, c: i128) -> Fact {
    Fact { t0: Term { v: p, a: ap }, t1: Term { v: q, a: aq }, t2: Term { v: p, a: 0 }, c }
}

/// The facts `p r q` states.
pub open spec fn rel_facts(r: Rel, p: Var, q: Var) -> Seq<Fact> {
    match r {
        Rel::Lt => seq![fact2(p, 1, q, -1i64, 1)],
        Rel::Le => seq![fact2(p, 1, q, -1i64, 0)],
        Rel::Gt => seq![fact2(q, 1, p, -1i64, 1)],
        Rel::Ge => seq![fact2(q, 1, p, -1i64, 0)],
        Rel::Eq => seq![fact2(p, 1, q, -1i64, 0), fact2(q, 1, p, -1i64, 0)],
        _ => seq![],
    }
}

/// `g` is `p - q <= 0` or `q - p <= 0`.
pub open spec fn le0(g: Fact, p: Var, q: Var) -> bool {
    g.t2.a == 0 && g.c == 0 && g.t0.a == 1 && g.t1.a == -1 && ((g.t0.v == p && g.t1.v == q) || (g.t0.v == q && g.t1.v == p))
}

/// The least gap `p != q` leaves: `2^t` when `cs` gives both the same remainder mod `2^t` (N3), else 1.
pub open spec fn ne_gap(cs: Seq<Cong>, p: Var, q: Var) -> i128 {
    match (cong_at(cs, p), cong_at(cs, q)) {
        (Some(x), Some(y)) => if x.t == y.t && x.r == y.r && x.t <= 6 { pow2(x.t as nat) as i128 } else { 1 },
        _ => 1,
    }
}

/// `g` with the constant `c`.
pub open spec fn with_c(g: Fact, c: i128) -> Fact { Fact { c, ..g } }

/// `p != q` tightens each kept `p - q <= 0` by the gap (§15.2 N4).
pub open spec fn ne_facts(k: NumRelS, p: Var, q: Var) -> Seq<Fact> {
    k.facts.filter(|g: Fact| le0(g, p, q)).map_values(|g: Fact| with_c(g, ne_gap(k.cong, p, q)))
}

/// What `p r q` adds to the kept facts `k`, when both read as unsigned values in the successor `b`.
pub open spec fn gen(b: AbsSt, cv: Option<(Var, Var)>, r: Rel, k: NumRelS) -> Seq<Fact> {
    match cv {
        Some((p, q)) => if uvl(var_av(b.gpr, b.stk, p)) && uvl(var_av(b.gpr, b.stk, q)) {
            if r is Ne { ne_facts(k, p, q) } else { rel_facts(r, p, q) }
        } else {
            seq![]
        },
        None => seq![],
    }
}

/// `g` reads `v`.
pub open spec fn uses(g: Fact, v: Var) -> bool {
    (g.t0.a != 0 && g.t0.v == v) || (g.t1.a != 0 && g.t1.v == v) || (g.t2.a != 0 && g.t2.v == v)
}

pub open spec fn keep_fact_ref(a: AbsSt, b: AbsSt, kill: Option<Var>, g: Fact) -> bool {
    fact_compat(b.gpr, b.stk, a.gpr, a.stk, g) && !(kill matches Some(v) && uses(g, v))
}

pub open spec fn keep_cong_ref(a: AbsSt, b: AbsSt, kill: Option<Var>, c: Cong) -> bool {
    compat(b.gpr, b.stk, a.gpr, a.stk, c.v) && kill != Some(c.v)
}

/// `a`'s facts and congruences that still hold in the successor `b`: none on `kill` (the register written), and each
/// variable meaning in `b` what it means in `a` (R-A1).
pub open spec fn keep_ref(a: AbsSt, b: AbsSt, kill: Option<Var>) -> NumRelS {
    NumRelS {
        facts: a.rel.facts.filter(|g: Fact| keep_fact_ref(a, b, kill, g)),
        cong: a.rel.cong.filter(|c: Cong| keep_cong_ref(a, b, kill, c)),
    }
}

/// The relation `cmovcc`'s result has with its source: the not-taken edge's, or equality.
pub open spec fn weak(r: Rel) -> Rel {
    match r {
        Rel::Lt | Rel::Le => Rel::Le,
        Rel::Gt | Rel::Ge => Rel::Ge,
        Rel::Eq => Rel::Eq,
        _ => Rel::No,
    }
}

/// `k` plus the facts `g`.
pub open spec fn add_facts(k: NumRelS, g: Seq<Fact>) -> NumRelS { NumRelS { facts: k.facts + g, cong: k.cong } }

/// `cmovcc dst, y` after `cmp` of `dst` and `y` (either order).
pub open spec fn cmov_pair(cv: Option<(Var, Var)>, dst: Gpr, y: Gpr) -> bool {
    dst != y && (cv == Some((Var::G(dst), Var::G(y))) || cv == Some((Var::G(y), Var::G(dst))))
}

/// `rel_post`'s arm for `jcc` and `cmovcc` (successor `j`, state `b`, of `i` at `pc` from `a`).
pub open spec fn rel_ref(i: Instr, pc: u64, n: nat, a: AbsSt, j: int, b: AbsSt) -> NumRelS {
    if a.gpr.len() != 16 || b.gpr.len() != 16 {
        rel_none()
    } else {
        match i {
            Instr::Jcc { c, t } => {
                let k = keep_ref(a, b, None);
                if pc + n >= two64() || t == (pc + n) as u64 { k } else { add_facts(k, gen(b, cmp_vars(a.cmp), rel_of(c, j == 0), k)) }
            },
            Instr::Cmov { c, w, dst, src } => {
                let k = keep_ref(a, b, Some(Var::G(dst)));
                match src {
                    Opnd::Reg(y) => if w == Width::W8 && cmov_pair(cmp_vars(a.cmp), dst, y) {
                        add_facts(k, gen(b, cmp_vars(a.cmp), weak(rel_of(c, false)), k))
                    } else {
                        k
                    },
                    _ => k,
                }
            },
            _ => rel_none(),
        }
    }
}

// ---- exec ----

pub fn cmp_vars_x(c: Option<CmpFact>) -> (r: Option<(Var, Var)>)
    ensures r == cmp_vars(c),
{
    match c {
        Some(CmpFact::Cmp { w, a: x, b: Opnd::Reg(y) }) => if eq_width(w, Width::W8) { Some((Var::G(x), Var::G(y))) } else { None },
        Some(CmpFact::Slot { a: x, o, swap }) => Some(if swap { (Var::S(o), Var::G(x)) } else { (Var::G(x), Var::S(o)) }),
        _ => None,
    }
}

pub fn uvl_x(v: AbsVal) -> (r: bool)
    ensures r == uvl(v),
{
    match v.kind {
        Kind::Ptr(Region::Len(_)) => 0 <= v.range.lo && v.range.hi < 0x8000_0000_0000_0000,
        _ => eq_kind(v.kind, Kind::Num) && 0 <= v.range.lo && v.range.hi <= 0xffff_ffff_ffff_ffff,
    }
}

fn fact2_x(p: Var, ap: i64, q: Var, aq: i64, c: i128) -> (r: Fact)
    ensures r == fact2(p, ap, q, aq, c),
{
    Fact { t0: Term { v: p, a: ap }, t1: Term { v: q, a: aq }, t2: Term { v: p, a: 0 }, c }
}

/// Appends `rel_facts(r, p, q)` to `out`.
fn rel_facts_x(r: &Rel, p: Var, q: Var, out: &mut Vec<Fact>)
    ensures final(out)@ == old(out)@ + rel_facts(*r, p, q),
{
    let ghost o = out@;
    match r {
        Rel::Lt => { out.push(fact2_x(p, 1, q, -1, 1)); },
        Rel::Le => { out.push(fact2_x(p, 1, q, -1, 0)); },
        Rel::Gt => { out.push(fact2_x(q, 1, p, -1, 1)); },
        Rel::Ge => { out.push(fact2_x(q, 1, p, -1, 0)); },
        Rel::Eq => { out.push(fact2_x(p, 1, q, -1, 0)); out.push(fact2_x(q, 1, p, -1, 0)); },
        _ => {},
    }
    proof { assert(out@ =~= o + rel_facts(*r, p, q)); }
}

fn le0_x(g: Fact, p: Var, q: Var) -> (r: bool)
    ensures r == le0(g, p, q),
{
    g.t2.a == 0 && g.c == 0 && g.t0.a == 1 && g.t1.a == -1
        && ((eq_var(g.t0.v, p) && eq_var(g.t1.v, q)) || (eq_var(g.t0.v, q) && eq_var(g.t1.v, p)))
}

fn ne_gap_x(cs: &Vec<Cong>, p: Var, q: Var) -> (r: i128)
    ensures r == ne_gap(cs@, p, q),
{
    match (cong_at_x(cs, p), cong_at_x(cs, q)) {
        (Some(x), Some(y)) => if x.t == y.t && x.r == y.r && x.t <= 6 { p2_x(x.t) as i128 } else { 1 },
        _ => 1,
    }
}

/// Appends `ne_facts(k, p, q)` to `out`.
fn ne_facts_x(k: &NumRel, p: Var, q: Var, out: &mut Vec<Fact>)
    ensures final(out)@ == old(out)@ + ne_facts(k@, p, q),
{
    let d = ne_gap_x(&k.cong, p, q);
    let ghost o = out@;
    let mut i = 0;
    while i < k.facts.len()
        invariant i <= k.facts@.len(), d == ne_gap(k@.cong, p, q), out@ == o + k@.facts.take(i as int).filter(|g: Fact| le0(g, p, q)).map_values(|g: Fact| with_c(g, ne_gap(k@.cong, p, q))),
        decreases k.facts.len() - i,
    {
        let g = k.facts[i];
        let ghost before = k@.facts.take(i as int).filter(|g: Fact| le0(g, p, q));
        if le0_x(g, p, q) {
            out.push(Fact { c: d, ..g });
            proof { assert(before.push(g).map_values(|g: Fact| with_c(g, ne_gap(k@.cong, p, q))) =~= before.map_values(|g: Fact| with_c(g, ne_gap(k@.cong, p, q))).push(with_c(g, d))); }
        }
        proof {
            reveal(Seq::filter);
            assert(k@.facts.take(i as int + 1).drop_last() =~= k@.facts.take(i as int));
            assert(k@.facts.take(i as int + 1).last() == g);
            assert(out@ =~= o + k@.facts.take(i as int + 1).filter(|g: Fact| le0(g, p, q)).map_values(|g: Fact| with_c(g, ne_gap(k@.cong, p, q))));
        }
        i += 1;
    }
    proof { assert(k@.facts.take(k.facts@.len() as int) =~= k@.facts); }
}

/// Appends `gen(b, cv, r, k)` to `out`.
fn gen_x(b: &AbsState, cv: Option<(Var, Var)>, r: &Rel, k: &NumRel, out: &mut Vec<Fact>)
    requires b.gpr@.len() == 16,
    ensures final(out)@ == old(out)@ + gen(b@, cv, *r, k@),
{
    let ghost o = out@;
    if let Some((p, q)) = cv {
        if uvl_x(var_av_x(&b.gpr, &b.stk, p)) && uvl_x(var_av_x(&b.gpr, &b.stk, q)) {
            match r {
                Rel::Ne => { ne_facts_x(k, p, q, out); },
                _ => { rel_facts_x(r, p, q, out); },
            }
            return;
        }
    }
    proof { assert(out@ =~= o + gen(b@, cv, *r, k@)); }
}

fn keep_ref_x(a: &AbsState, b: &AbsState, kill: Option<Var>) -> (r: NumRel)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r@ == keep_ref(a@, b@, kill),
{
    let mut facts: Vec<Fact> = Vec::new();
    let mut i = 0;
    while i < a.rel.facts.len()
        invariant i <= a.rel.facts@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16, facts@ == a@.rel.facts.take(i as int).filter(|g: Fact| keep_fact_ref(a@, b@, kill, g)),
        decreases a.rel.facts.len() - i,
    {
        let g = a.rel.facts[i];
        let used = match kill {
            Some(v) => (g.t0.a != 0 && eq_var(g.t0.v, v)) || (g.t1.a != 0 && eq_var(g.t1.v, v)) || (g.t2.a != 0 && eq_var(g.t2.v, v)),
            None => false,
        };
        if fact_compat_x(&b.gpr, &b.stk, &a.gpr, &a.stk, g) && !used {
            facts.push(g);
        }
        proof {
            reveal(Seq::filter);
            assert(a@.rel.facts.take(i as int + 1).drop_last() =~= a@.rel.facts.take(i as int));
            assert(a@.rel.facts.take(i as int + 1).last() == g);
        }
        i += 1;
    }
    proof { assert(a@.rel.facts.take(a.rel.facts@.len() as int) =~= a@.rel.facts); }
    let mut cong: Vec<Cong> = Vec::new();
    let mut i = 0;
    while i < a.rel.cong.len()
        invariant i <= a.rel.cong@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16, cong@ == a@.rel.cong.take(i as int).filter(|c: Cong| keep_cong_ref(a@, b@, kill, c)),
        decreases a.rel.cong.len() - i,
    {
        let c = a.rel.cong[i];
        let killed = match kill { Some(v) => eq_var(c.v, v), None => false };
        if compat_x(&b.gpr, &b.stk, &a.gpr, &a.stk, c.v) && !killed {
            cong.push(c);
        }
        proof {
            reveal(Seq::filter);
            assert(a@.rel.cong.take(i as int + 1).drop_last() =~= a@.rel.cong.take(i as int));
            assert(a@.rel.cong.take(i as int + 1).last() == c);
        }
        i += 1;
    }
    proof { assert(a@.rel.cong.take(a.rel.cong@.len() as int) =~= a@.rel.cong); }
    NumRel { facts, cong }
}

/// `rel_ref`.
pub fn rel_ref_x(i: Instr, pc: u64, n: u64, a: &AbsState, j: usize, b: &AbsState) -> (r: NumRel)
    ensures r@ == rel_ref(i, pc, n as nat, a@, j as int, b@),
{
    if a.gpr.len() != 16 || b.gpr.len() != 16 {
        let r = NumRel { facts: Vec::new(), cong: Vec::new() };
        proof { assert(r@.facts =~= rel_none().facts); assert(r@.cong =~= rel_none().cong); }
        return r;
    }
    match i {
        Instr::Jcc { c, t } => {
            let mut k = keep_ref_x(a, b, None);
            if n > u64::MAX - pc || t == pc + n {
                return k;
            }
            let mut g: Vec<Fact> = Vec::new();
            gen_x(b, cmp_vars_x(a.cmp), &rel_of_x(c, j == 0), &k, &mut g);
            k.facts.append(&mut g);
            k
        },
        Instr::Cmov { c, w, dst, src } => {
            let mut k = keep_ref_x(a, b, Some(Var::G(dst)));
            if let Opnd::Reg(y) = src {
                let cv = cmp_vars_x(a.cmp);
                let pair = match cv {
                    Some((p, q)) => !crate::taint_ops::eq_gpr(dst, y)
                        && ((eq_var(p, Var::G(dst)) && eq_var(q, Var::G(y))) || (eq_var(p, Var::G(y)) && eq_var(q, Var::G(dst)))),
                    None => false,
                };
                if eq_width(w, Width::W8) && pair {
                    let wr = match rel_of_x(c, false) {
                        Rel::Lt | Rel::Le => Rel::Le,
                        Rel::Gt | Rel::Ge => Rel::Ge,
                        Rel::Eq => Rel::Eq,
                        _ => Rel::No,
                    };
                    let mut g: Vec<Fact> = Vec::new();
                    gen_x(b, cv, &wr, &k, &mut g);
                    k.facts.append(&mut g);
                }
            }
            k
        },
        _ => {
            let r = NumRel { facts: Vec::new(), cong: Vec::new() };
            proof { assert(r@.facts =~= rel_none().facts); assert(r@.cong =~= rel_none().cong); }
            r
        },
    }
}

} // verus!
