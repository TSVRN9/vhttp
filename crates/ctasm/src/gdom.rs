//! CT-ASM GDOM (docs/design/ct-asm.md §16): the general linear domain's representation and its certificate's
//! arithmetic.
//! - A fact is `Σ a·v + c <= 0` over any number of variables, a congruence `Σ a·v ≡ r (mod 2^t)` (`t <= 64`).
//! - An edge's premises (`Prem`) are inequalities, equalities and congruences over `EV`: a variable before the
//!   instruction (`Pre`) or after it (`Post`). `gdom_prem::gprem` lists them.
//! - A fact of the target entry follows from them by a Farkas witness (`farkas_ok`: `λ >= 0` on the inequalities,
//!   `ν` of any sign on the equalities, `μ >= 1`, the coefficients cancel, the constant rounded up, Chvátal-Gomory); a
//!   congruence by an integer combination (`cwit_ok`); a dead edge by a combination giving `0 < 0` (`farkas_dead`).
//!   The checker sums, it never projects: `Pre` variables only have to cancel.
use crate::rel::Var;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

// ---- the representation ----

/// A variable of an edge's premises: its value before the instruction or after it.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum EV { Pre(Var), Post(Var) }

/// `Σ a·v + c <= 0` (exec form; `GF@` is `LF<Var>`).
pub struct GF { pub ts: Vec<(Var, i128)>, pub c: i128 }

/// `Σ a·v ≡ r (mod 2^t)`, `t <= 64` (exec form).
pub struct GC { pub ts: Vec<(Var, i128)>, pub t: u8, pub r: i128 }

/// An entry's facts and congruences.
pub struct GRel { pub fs: Vec<GF>, pub cs: Vec<GC> }

/// `Σ a·v + c <= 0` over `V` (in `Prem::pe`: `== 0`).
pub struct LF<V> { pub ts: Seq<(V, int)>, pub c: int }

/// `Σ a·v ≡ r (mod 2^t)` over `V`.
pub struct LC<V> { pub ts: Seq<(V, int)>, pub t: nat, pub r: int }

/// `GRel`'s view.
pub struct GRelS { pub fs: Seq<LF<Var>>, pub cs: Seq<LC<Var>> }

pub open spec fn tsv(ts: Seq<(Var, i128)>) -> Seq<(Var, int)> { ts.map_values(|p: (Var, i128)| (p.0, p.1 as int)) }

impl View for GF {
    type V = LF<Var>;

    open spec fn view(&self) -> LF<Var> { LF { ts: tsv(self.ts@), c: self.c as int } }
}

impl View for GC {
    type V = LC<Var>;

    open spec fn view(&self) -> LC<Var> { LC { ts: tsv(self.ts@), t: self.t as nat, r: self.r as int } }
}

impl View for GRel {
    type V = GRelS;

    open spec fn view(&self) -> GRelS { GRelS { fs: self.fs@.map_values(|f: GF| f@), cs: self.cs@.map_values(|c: GC| c@) } }
}

// ---- what a fact means ----

/// `Σ a·n(v)`.
pub open spec fn glin<V>(n: spec_fn(V) -> int, ts: Seq<(V, int)>) -> int
    decreases ts.len(),
{
    if ts.len() == 0 { 0 } else { glin(n, ts.drop_last()) + ts.last().1 * n(ts.last().0) }
}

pub open spec fn gholds<V>(n: spec_fn(V) -> int, f: LF<V>) -> bool { glin(n, f.ts) + f.c <= 0 }

pub open spec fn gzero<V>(n: spec_fn(V) -> int, f: LF<V>) -> bool { glin(n, f.ts) + f.c == 0 }

pub open spec fn gcong<V>(n: spec_fn(V) -> int, c: LC<V>) -> bool {
    c.t <= 64 && (glin(n, c.ts) - c.r) % (pow2(c.t) as int) == 0
}

/// Every fact and congruence of `g` holds under `n`.
pub open spec fn grel_holds(n: spec_fn(Var) -> int, g: GRelS) -> bool {
    &&& forall|j: int| 0 <= j < g.fs.len() ==> gholds(n, #[trigger] g.fs[j])
    &&& forall|j: int| 0 <= j < g.cs.len() ==> gcong(n, #[trigger] g.cs[j])
}

// ---- the two vocabularies ----

pub open spec fn pre_ts(ts: Seq<(Var, int)>) -> Seq<(EV, int)> { ts.map_values(|p: (Var, int)| (EV::Pre(p.0), p.1)) }

pub open spec fn post_ts(ts: Seq<(Var, int)>) -> Seq<(EV, int)> { ts.map_values(|p: (Var, int)| (EV::Post(p.0), p.1)) }

pub open spec fn lpre(f: LF<Var>) -> LF<EV> { LF { ts: pre_ts(f.ts), c: f.c } }

pub open spec fn lpost(f: LF<Var>) -> LF<EV> { LF { ts: post_ts(f.ts), c: f.c } }

pub open spec fn cpre(c: LC<Var>) -> LC<EV> { LC { ts: pre_ts(c.ts), t: c.t, r: c.r } }

pub open spec fn cpost(c: LC<Var>) -> LC<EV> { LC { ts: post_ts(c.ts), t: c.t, r: c.r } }

// ---- an edge's premises ----

/// Inequalities (`<= 0`), equalities (`== 0`) and congruences.
pub struct Prem { pub pi: Seq<LF<EV>>, pub pe: Seq<LF<EV>>, pub pc: Seq<LC<EV>> }

pub open spec fn pnone() -> Prem { Prem { pi: seq![], pe: seq![], pc: seq![] } }

pub open spec fn pcat(x: Prem, y: Prem) -> Prem { Prem { pi: x.pi + y.pi, pe: x.pe + y.pe, pc: x.pc + y.pc } }

/// Every premise holds under `n`.
pub open spec fn prem_holds(n: spec_fn(EV) -> int, p: Prem) -> bool {
    &&& forall|j: int| 0 <= j < p.pi.len() ==> gholds(n, #[trigger] p.pi[j])
    &&& forall|j: int| 0 <= j < p.pe.len() ==> gzero(n, #[trigger] p.pe[j])
    &&& forall|j: int| 0 <= j < p.pc.len() ==> gcong(n, #[trigger] p.pc[j])
}

/// `LF<EV>`'s and `LC<EV>`'s and `Prem`'s exec forms (the premise builders' output).
pub struct LFX { pub ts: Vec<(EV, i128)>, pub c: i128 }

pub struct LCX { pub ts: Vec<(EV, i128)>, pub t: u8, pub r: i128 }

pub struct PremX { pub pi: Vec<LFX>, pub pe: Vec<LFX>, pub pc: Vec<LCX> }

pub open spec fn etsv(ts: Seq<(EV, i128)>) -> Seq<(EV, int)> { ts.map_values(|p: (EV, i128)| (p.0, p.1 as int)) }

impl View for LFX {
    type V = LF<EV>;

    open spec fn view(&self) -> LF<EV> { LF { ts: etsv(self.ts@), c: self.c as int } }
}

impl View for LCX {
    type V = LC<EV>;

    open spec fn view(&self) -> LC<EV> { LC { ts: etsv(self.ts@), t: self.t as nat, r: self.r as int } }
}

impl View for PremX {
    type V = Prem;

    open spec fn view(&self) -> Prem {
        Prem { pi: self.pi@.map_values(|f: LFX| f@), pe: self.pe@.map_values(|f: LFX| f@), pc: self.pc@.map_values(|c: LCX| c@) }
    }
}

/// `ne_lin`'s exec form.
pub open spec fn ne_view(d: Option<LFX>) -> Option<LF<EV>> {
    match d { Some(v) => Some(v@), None => None }
}

// ---- the witnesses ----

/// A Farkas witness: `(index, λ)` on `pi`, `(index, ν)` on `pe`, and `μ`.
pub struct FWit { pub li: Vec<(u64, u64)>, pub le: Vec<(u64, i64)>, pub mu: u64 }

/// A congruence witness: `(index, κ)` on `pc` and on `pe`.
pub struct CWit { pub kc: Vec<(u64, i64)>, pub ke: Vec<(u64, i64)> }

/// j2 (§16.4): on an edge whose `ne_lin` is `d` (`d != 0`), a witness of `±d <= 0` and of `d ≡ 0 (mod 2^t)` adds the
/// premise `±d + 2^t <= 0` (`-d` when `swap`). With `wr`, WRAP-NE instead (`Wr`).
pub struct J2 { pub t: u8, pub swap: bool, pub le: FWit, pub cg: CWit, pub wr: Option<Wr> }

/// WRAP-NE (COORD-CT65, j2's family): `E = Σ e + ec`, with `E <= 0` (j2's `le`), `E > -2^t` (`lo`), `|d| < 2^t` (`dh`,
/// `dl`) and `d ≡ E (mod 2^t)` (j2's `cg`): `d != 0` excludes `E = 0`, so `E + 1 <= 0`. LLVM's strength-reduced bounds
/// check `neg len; add i; cmp $1; je` (`d = (i - len) mod 2^64 - 1`, `E = i - len - 1`).
pub struct Wr { pub e: Vec<(EV, i128)>, pub ec: i128, pub lo: FWit, pub dh: FWit, pub dl: FWit }

/// J (COORD-CT57): the form `L = Σ ts`, with `lo <= L <= hi` (Farkas `fl`, `fh`) and `L ≡ r (mod 2^t)` (`cw`), lies
/// in `[lo2, hi2]`: each end moved in to a value `≡ r` less than `2^t` away (`jprem`). One point is an equality, an
/// empty window a contradiction.
pub struct Snap { pub ts: Vec<(EV, i128)>, pub t: u8, pub r: i128, pub lo: i128, pub hi: i128, pub lo2: i128, pub hi2: i128, pub fl: FWit, pub fh: FWit, pub cw: CWit }

/// A successor's window of `r` narrowed to `[lo, hi]` by the edge's premises (`gdom_cert::wnar`, J's window use).
pub struct Narrow { pub r: crate::isa::Gpr, pub lo: i128, pub hi: i128, pub fl: FWit, pub fh: FWit }

/// Successor `j`'s witness: dead, or covered by entry `k` with one witness per fact and congruence of `k`'s. `js`
/// add J's premises (`jprem`) before j2's; `ws` narrow the successor's windows for the window order.
pub enum EdgeWit { Dead { w: FWit, js: Vec<Snap>, j2: Option<J2> }, To { k: u64, j2: Option<J2>, js: Vec<Snap>, ws: Vec<Narrow>, fw: Vec<FWit>, cw: Vec<CWit> } }

/// The certificate's gdom part of one entry: its facts and one witness per successor of its instruction.
pub struct GEnt { pub rel: GRel, pub wit: Vec<EdgeWit> }

/// `ts` scaled by `l`.
pub open spec fn sc<V>(ts: Seq<(V, int)>, l: int) -> Seq<(V, int)> { ts.map_values(|q: (V, int)| (q.0, l * q.1)) }

/// `Σ l·ps[i].ts` over the `(i, l)` of `ls`.
pub open spec fn cts(ps: Seq<LF<EV>>, ls: Seq<(u64, int)>) -> Seq<(EV, int)>
    decreases ls.len(),
{
    if ls.len() == 0 { seq![] } else { cts(ps, ls.drop_last()) + sc(ps[ls.last().0 as int].ts, ls.last().1) }
}

/// `Σ l·ps[i].c`.
pub open spec fn ccs(ps: Seq<LF<EV>>, ls: Seq<(u64, int)>) -> int
    decreases ls.len(),
{
    if ls.len() == 0 { 0 } else { ccs(ps, ls.drop_last()) + ls.last().1 * ps[ls.last().0 as int].c }
}

/// The congruences' terms `Σ κ·pc[i].ts`.
pub open spec fn kts(ps: Seq<LC<EV>>, ls: Seq<(u64, int)>) -> Seq<(EV, int)>
    decreases ls.len(),
{
    if ls.len() == 0 { seq![] } else { kts(ps, ls.drop_last()) + sc(ps[ls.last().0 as int].ts, ls.last().1) }
}

/// `Σ κ·pc[i].r`.
pub open spec fn krs(ps: Seq<LC<EV>>, ls: Seq<(u64, int)>) -> int
    decreases ls.len(),
{
    if ls.len() == 0 { 0 } else { krs(ps, ls.drop_last()) + ls.last().1 * ps[ls.last().0 as int].r }
}

pub open spec fn li_of(w: FWit) -> Seq<(u64, int)> { w.li@.map_values(|q: (u64, u64)| (q.0, q.1 as int)) }

pub open spec fn le_of(w: FWit) -> Seq<(u64, int)> { w.le@.map_values(|q: (u64, i64)| (q.0, q.1 as int)) }

pub open spec fn kc_of(w: CWit) -> Seq<(u64, int)> { w.kc@.map_values(|q: (u64, i64)| (q.0, q.1 as int)) }

pub open spec fn ke_of(w: CWit) -> Seq<(u64, int)> { w.ke@.map_values(|q: (u64, i64)| (q.0, q.1 as int)) }

/// Every index of `ls` is below `n`.
pub open spec fn idx_ok(ls: Seq<(u64, int)>, n: nat) -> bool { forall|q: int| 0 <= q < ls.len() ==> (#[trigger] ls[q]).0 < n }

/// The sum of `v`'s coefficients in `ts`.
pub open spec fn ecsum(ts: Seq<(EV, int)>, v: EV) -> int
    decreases ts.len(),
{
    if ts.len() == 0 { 0 } else { ecsum(ts.drop_last(), v) + if ts.last().0 == v { ts.last().1 } else { 0 } }
}

/// Every variable's coefficients in `ts` sum to a multiple of `m` (`m == 0`: to 0).
pub open spec fn emod(ts: Seq<(EV, int)>, m: int) -> bool {
    forall|q: int| 0 <= q < ts.len() ==> if m == 0 { ecsum(ts, (#[trigger] ts[q]).0) == 0 } else { ecsum(ts, ts[q].0) % m == 0 }
}

/// The combination `w` of `p`'s premises minus `μ·g` has no variable left.
pub open spec fn fts(p: Prem, w: FWit) -> Seq<(EV, int)> { cts(p.pi, li_of(w)) + cts(p.pe, le_of(w)) }

pub open spec fn fc(p: Prem, w: FWit) -> int { ccs(p.pi, li_of(w)) + ccs(p.pe, le_of(w)) }

pub open spec fn fidx(p: Prem, w: FWit) -> bool { idx_ok(li_of(w), p.pi.len()) && idx_ok(le_of(w), p.pe.len()) }

/// `g` follows from `p` by `w` (L2): `Σλ·pi + Σν·pe = μ·g` coefficient-wise and `μ·g.c <= C + μ - 1`, `C` the
/// combination's constant (an integer `x` with `μ·x + C <= 0` has `x + g.c <= 0`).
pub open spec fn farkas_ok(p: Prem, w: FWit, g: LF<EV>) -> bool {
    &&& w.mu >= 1 && fidx(p, w)
    &&& emod(fts(p, w) + sc(g.ts, -(w.mu as int)), 0)
    &&& (w.mu as int) * g.c <= fc(p, w) + (w.mu as int) - 1
}

/// `p` is contradictory by `w` (L2): the combination has no variable left and a positive constant.
pub open spec fn farkas_dead(p: Prem, w: FWit) -> bool { fidx(p, w) && emod(fts(p, w), 0) && fc(p, w) > 0 }

/// `c` follows from `p` by `w` (L3): every congruence used has a modulus `2^t'` with `t' >= c.t`, the combination
/// minus `c`'s terms has every coefficient a multiple of `2^c.t`, and the constants agree mod `2^c.t`.
pub open spec fn cwit_ok(p: Prem, w: CWit, c: LC<EV>) -> bool {
    let m = pow2(c.t) as int;
    &&& c.t <= 64 && idx_ok(kc_of(w), p.pc.len()) && idx_ok(ke_of(w), p.pe.len())
    &&& forall|q: int| 0 <= q < w.kc@.len() ==> c.t <= p.pc[(#[trigger] w.kc@[q]).0 as int].t
    &&& emod(kts(p.pc, kc_of(w)) + cts(p.pe, ke_of(w)) + sc(c.ts, -1), m)
    &&& (krs(p.pc, kc_of(w)) - ccs(p.pe, ke_of(w)) - c.r) % m == 0
}

/// `p` with j2's premise when `w` proves its two antecedents for `d` (else `p`).
pub open spec fn j2_prem(p: Prem, d: Option<LF<EV>>, w: Option<J2>) -> Prem {
    match (d, w) {
        (Some(d), Some(x)) => match x.wr {
            None => {
                let s: int = if x.swap { -1 } else { 1 };
                let dd = LF { ts: sc(d.ts, s), c: if x.swap { -d.c } else { d.c } };
                if x.t <= 64 && farkas_ok(p, x.le, dd) && cwit_ok(p, x.cg, LC { ts: d.ts, t: x.t as nat, r: -d.c }) {
                    Prem { pi: p.pi.push(LF { ts: dd.ts, c: dd.c + pow2(x.t as nat) as int }), ..p }
                } else {
                    p
                }
            },
            Some(r) => if x.t <= 64 && wr_ok(p, d, x, r) { Prem { pi: p.pi.push(LF { ts: etsv(r.e@), c: r.ec + 1 }), ..p } } else { p },
        },
        _ => p,
    }
}

/// WRAP-NE's antecedents over `p` (`Wr`).
#[verifier::opaque]
pub open spec fn wr_ok(p: Prem, d: LF<EV>, x: J2, r: Wr) -> bool {
    let (e, m) = (etsv(r.e@), pow2(x.t as nat) as int);
    &&& farkas_ok(p, x.le, LF { ts: e, c: r.ec as int }) && farkas_ok(p, r.lo, LF { ts: sc(e, -1), c: 1 - m - r.ec })
    &&& farkas_ok(p, r.dh, LF { ts: d.ts, c: d.c + 1 - m }) && farkas_ok(p, r.dl, LF { ts: sc(d.ts, -1), c: 1 - m - d.c })
    &&& cwit_ok(p, x.cg, LC { ts: d.ts + sc(e, -1), t: x.t as nat, r: r.ec - d.c })
}

/// The fact `0 <= 0` (a J premise whose witness fails).
pub open spec fn ftriv() -> LF<EV> { LF { ts: seq![], c: 0 } }

/// J's witness holds over `p`: `L <= hi`, `-L + lo <= 0`, `L ≡ r (mod 2^t)`, and `lo2`, `hi2` are `≡ r` with
/// `lo <= lo2 < lo + 2^t` and `hi2 <= hi < hi2 + 2^t`.
pub open spec fn snap_ok(p: Prem, j: Snap) -> bool {
    let (ts, m) = (etsv(j.ts@), pow2(j.t as nat) as int);
    &&& j.t <= 64
    &&& farkas_ok(p, j.fh, LF { ts, c: -(j.hi as int) }) && farkas_ok(p, j.fl, LF { ts: sc(ts, -1), c: j.lo as int })
    &&& cwit_ok(p, j.cw, LC { ts, t: j.t as nat, r: j.r as int })
    &&& (j.hi2 as int - j.r as int) % m == 0 && j.hi2 <= j.hi && (j.hi as int) < j.hi2 as int + m
    &&& (j.lo2 as int - j.r as int) % m == 0 && j.lo <= j.lo2 && (j.lo2 as int) < j.lo as int + m
}

/// J's premises: `L - hi2 <= 0`, `-L + lo2 <= 0`, and `L - lo2 = 0` when `lo2 == hi2` (each `ftriv` unless `snap_ok`).
pub open spec fn snap_hi(p: Prem, j: Snap) -> LF<EV> {
    if snap_ok(p, j) { LF { ts: etsv(j.ts@), c: -(j.hi2 as int) } } else { ftriv() }
}

pub open spec fn snap_lo(p: Prem, j: Snap) -> LF<EV> {
    if snap_ok(p, j) { LF { ts: sc(etsv(j.ts@), -1), c: j.lo2 as int } } else { ftriv() }
}

pub open spec fn snap_eq(p: Prem, j: Snap) -> LF<EV> {
    if snap_ok(p, j) && j.lo2 == j.hi2 { LF { ts: etsv(j.ts@), c: -(j.lo2 as int) } } else { ftriv() }
}

/// `q` with J's premises for `j` (checked against `q`): `snap_hi`, `snap_lo` after `q.pi`, `snap_eq` after `q.pe`.
pub open spec fn jadd(q: Prem, j: Snap) -> Prem {
    Prem { pi: q.pi.push(snap_hi(q, j)).push(snap_lo(q, j)), pe: q.pe.push(snap_eq(q, j)), pc: q.pc }
}

/// `p` with J's premises of each of `js` in turn, each checked against `p` and the earlier ones' (so a J may use one
/// before it): J `k` adds `pi` entries `2k`, `2k + 1` and `pe` entry `k` past `p`'s.
pub open spec fn jprem(p: Prem, js: Seq<Snap>) -> Prem
    decreases js.len(),
{
    if js.len() == 0 { p } else { jadd(jprem(p, js.drop_last()), js.last()) }
}

} // verus!
