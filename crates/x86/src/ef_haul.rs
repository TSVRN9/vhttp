//! **MIR's step with a copy in it** (docs/x86/calls.md §3): a block whose last statement is `CopyNonOverlapping`. Its step is cut in three: what is before the copy, the copy, and the terminator, which is
//! looked at from the state after the copy. What the copy does is said by its operands' values alone (`hauls`).
//!
//! `torn_at`: the copy may cut a pointer in two (`ef_bulk::torn`). That no run of MIR comes to such a state is a hypothesis of the simulation, as for `ef_act::sunk`; it is a statement on MIR alone.
#[cfg(verus_keep_ghost)]
use crate::ef_bulk::torn;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_sim::{Ch, Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::ef_way::{amid, under};
#[cfg(verus_keep_ghost)]
use ctmir::mir::StatementKind;
use ctmir::mir::{BasicBlock, Body, CopyNonOverlapping, MirCrate, NonDivergingIntrinsic, Operand, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
use ctmir::sem_eff::{Cfg, EEnv, EFr, EOut, Er, Mem, St, EV, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{oper, opers};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{copy_mem, num_arg, ptr_arg};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{copy_no, step, stmt, stmts, term};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{pointee, szal};
use vstd::prelude::*;

verus! {

/// The block and its copy: `z`, `al`: the size and alignment of the type `t` that is copied.
pub ghost struct Haul { pub bd: Body, pub k: BasicBlock, pub cp: CopyNonOverlapping, pub t: Ty, pub z: nat, pub al: nat }

pub open spec fn three(c: CopyNonOverlapping) -> Seq<Operand> { seq![c.src, c.dst, c.count] }

pub open spec fn copy_of(s: StatementKind) -> Option<CopyNonOverlapping> { match s { StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => Some(c), _ => None } }

/// The block ends with a copy, before its terminator.
pub open spec fn copies_last(h: Haul) -> bool { h.k.statements@.len() > 0 && copy_of(h.k.statements@.last().kind) == Some(h.cp) }

/// The last activation of `c` is at the block.
pub open spec fn at_haul(m: MirCrate, c: Cfg, h: Haul) -> bool {
    c.stk.len() > 0 && ({ let f = c.stk.last(); f.inst < m.insts@.len() && m.insts@[f.inst as int].body == Some(h.bd) && f.bb < h.bd.blocks@.len() && h.bd.blocks@[f.bb as int] == h.k }) && copies_last(h)
}

pub open spec fn pointed(m: MirCrate, h: Haul, t: Ty) -> bool { pointee(m, t) == Some(h.t) && szal(m, h.t) == Some((h.z, h.al)) }

/// What the copy of `n` bytes does.
pub open spec fn haul(mem: Mem, p: PV, q: PV, n: nat, al: nat) -> Result<Mem, Er> {
    if n > 0 && !ctmir::sem_heap::apart(p.addr, n, q.addr, n) { Err(Er::Ub(Uk::Alias)) } else { match load(false, mem, p, n, al) { Ok(bs) => store(false, mem, q, bs, al), Err(r) => Err(r) } }
}

/// The same from the operands' values.
pub open spec fn hauls(h: Haul, mem: Mem, xs: Seq<EV>) -> Result<Mem, Er> {
    match (ptr_arg(xs[0]), ptr_arg(xs[1]), num_arg(xs[2])) {
        (Ok(p), Ok(q), Ok(k)) => haul(mem, p, q, k * h.z, h.al),
        (Err(r), _, _) => Err(r),
        (_, Err(r), _) => Err(r),
        (_, _, Err(r)) => Err(r),
    }
}

/// The three operands, one by one.
proof fn lemma_three(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, c: CopyNonOverlapping)
    ensures
        opers(m, e, b, mem, fr, three(c), 3) == match oper(m, e, b, mem, fr, c.src) {
            Ok(x) => match oper(m, e, b, mem, fr, c.dst) { Ok(y) => match oper(m, e, b, mem, fr, c.count) { Ok(k) => Ok(seq![x, y, k]), Err(r) => Err(r) }, Err(r) => Err(r) },
            Err(r) => Err(r),
        },
{
    hide(oper);
    let ds = three(c);
    reveal_with_fuel(opers, 4);
    assert(ds[0] == c.src && ds[1] == c.dst && ds[2] == c.count);
    if let (Ok(x), Ok(y), Ok(k)) = (oper(m, e, b, mem, fr, c.src), oper(m, e, b, mem, fr, c.dst), oper(m, e, b, mem, fr, c.count)) { assert(Seq::<EV>::empty().push(x).push(y).push(k) =~= seq![x, y, k]); }
}

proof fn lemma_copy_mem(m: MirCrate, e: EEnv, h: Haul, mem: Mem, p: PV, q: PV, k: nat)
    requires !e.strict, szal(m, h.t) == Some((h.z, h.al)),
    ensures copy_mem(m, e, mem, h.t, p, q, k, true) == haul(mem, p, q, k * h.z, h.al),
{
}

/// The copy whose operands have values.
proof fn lemma_copy_vals(m: MirCrate, e: EEnv, h: Haul, mem: Mem, fr: EFr, x: EV, y: EV, k: EV)
    requires
        !e.strict, pointed(m, h, x.ty), oper(m, e, h.bd, mem, fr, h.cp.src) == Ok::<EV, Er>(x), oper(m, e, h.bd, mem, fr, h.cp.dst) == Ok::<EV, Er>(y),
        oper(m, e, h.bd, mem, fr, h.cp.count) == Ok::<EV, Er>(k),
    ensures copy_no(m, e, h.bd, mem, fr, h.cp) == hauls(h, mem, seq![x, y, k]),
{
    hide(oper);
    hide(copy_mem);
    let xs = seq![x, y, k];
    assert(xs[0] == x && xs[1] == y && xs[2] == k);
    if let (Ok(p), Ok(q), Ok(k)) = (ptr_arg(x), ptr_arg(y), num_arg(k)) { lemma_copy_mem(m, e, h, mem, p, q, k); }
}

/// The copy, from the operands' values.
proof fn lemma_copy_no(m: MirCrate, e: EEnv, h: Haul, mem: Mem, fr: EFr, o: Result<Seq<EV>, Er>)
    requires !e.strict, opers(m, e, h.bd, mem, fr, three(h.cp), 3) == o, o matches Ok(xs) ==> pointed(m, h, xs[0].ty),
    ensures copy_no(m, e, h.bd, mem, fr, h.cp) == match o { Ok(xs) => hauls(h, mem, xs), Err(r) => Err(r) },
{
    hide(oper);
    hide(opers);
    hide(hauls);
    let c = h.cp;
    lemma_three(m, e, h.bd, mem, fr, c);
    if let (Ok(x), Ok(y), Ok(k)) = (oper(m, e, h.bd, mem, fr, c.src), oper(m, e, h.bd, mem, fr, c.dst), oper(m, e, h.bd, mem, fr, c.count)) {
        assert(seq![x, y, k][0] == x);
        lemma_copy_vals(m, e, h, mem, fr, x, y, k);
    }
}

/// The statement is its copy.
proof fn lemma_as_stmt(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, c: CopyNonOverlapping)
    ensures stmt(m, e, b, mem, fr, StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c))) == match copy_no(m, e, b, mem, fr, c) { Ok(m2) => Ok((m2, fr)), Err(r) => Err(r) },
{
    hide(copy_no);
}

/// The copy as a statement.
proof fn lemma_haul_stmt(m: MirCrate, e: EEnv, h: Haul, mem: Mem, fr: EFr, o: Result<Seq<EV>, Er>)
    requires copies_last(h), !e.strict, opers(m, e, h.bd, mem, fr, three(h.cp), 3) == o, o matches Ok(xs) ==> pointed(m, h, xs[0].ty),
    ensures
        stmt(m, e, h.bd, mem, fr, h.k.statements@.last().kind) == match o { Ok(xs) => match hauls(h, mem, xs) { Ok(m2) => Ok((m2, fr)), Err(r) => Err(r) }, Err(r) => Err(r) },
{
    hide(stmt);
    let s = h.k.statements@.last().kind;
    assert(s == StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(h.cp)));
    lemma_as_stmt(m, e, h.bd, mem, fr, h.cp);
    lemma_copy_no(m, e, h, mem, fr, o);
}

/// The block's step under `e`: what is before the copy comes to `mem` and `fr` (`o1`), its operands to `o2`, and the terminator, from the memory after it, to `o3`.
pub open spec fn cut_up(w: Side, h: Haul, p: Pt, e: EEnv, o1: Result<(Mem, EFr), Er>, o2: Result<Seq<EV>, Er>, o3: St) -> bool {
    let ss = h.k.statements@;
    &&& stmts(w.m, e, h.bd, p.c.mem, p.c.stk.last(), ss, (ss.len() - 1) as nat) == o1
    &&& o1 matches Ok((mem, fr)) ==> opers(w.m, e, h.bd, mem, fr, three(h.cp), 3) == o2 && (o2 matches Ok(xs) ==> pointed(w.m, h, xs[0].ty) && (hauls(h, mem, xs) matches Ok(m2) ==> term(w.m, e, p.c, h.bd, m2, fr, h.k.terminator.kind) == o3))
}

/// What the whole step then is.
pub open spec fn put_up(h: Haul, io: ctmir::sem_eff::Io, o1: Result<(Mem, EFr), Er>, o2: Result<Seq<EV>, Er>, o3: St) -> St {
    match o1 {
        Ok((mem, _)) => match o2 { Ok(xs) => match hauls(h, mem, xs) { Ok(_) => o3, Err(r) => St::Halt(EOut::Stop(r, io)) }, Err(r) => St::Halt(EOut::Stop(r, io)) },
        Err(r) => St::Halt(EOut::Stop(r, io)),
    }
}

/// **The step, put together.**
pub proof fn lemma_haul_step(w: Side, h: Haul, p: Pt, e: EEnv, o1: Result<(Mem, EFr), Er>, o2: Result<Seq<EV>, Er>, o3: St)
    requires at_haul(w.m, p.c, h), !e.strict, cut_up(w, h, p, e, o1, o2, o3),
    ensures step(w.m, e, p.c) == put_up(h, p.c.io, o1, o2, o3),
{
    let ss = h.k.statements@;
    ctmir::sem_eff_jump::lemma_step(w.m, e, p.c, h.bd);
    assert(ss[ss.len() - 1] == ss.last());
    reveal_with_fuel(stmts, 2);
    if let Ok((mem, fr)) = o1 { lemma_haul_stmt(w.m, e, h, mem, fr, o2); }
}

/// **The copy may cut a pointer in two.**
pub open spec fn torn_by(w: Side, h: Haul, p: Pt, e: EEnv, mem: Mem, fr: EFr, xs: Seq<EV>) -> bool {
    let ss = h.k.statements@;
    &&& at_haul(w.m, p.c, h) && stmts(w.m, e, h.bd, p.c.mem, p.c.stk.last(), ss, (ss.len() - 1) as nat) == Ok::<(Mem, EFr), Er>((mem, fr))
    &&& opers(w.m, e, h.bd, mem, fr, three(h.cp), 3) == Ok::<Seq<EV>, Er>(xs) && pointed(w.m, h, xs[0].ty)
    &&& (ptr_arg(xs[0]), ptr_arg(xs[1]), num_arg(xs[2])) matches (Ok(a), Ok(b), Ok(k)) && (load(false, mem, a, k * h.z, h.al) matches Ok(bs) && torn(bs, a, b))
}

/// The same under every environment that goes on from some choices of `p`.
#[verifier::opaque]
pub open spec fn torn_at(w: Side, p: Pt) -> bool {
    exists|ch1: Ch, h: Haul, mem: Mem, fr: EFr, xs: Seq<EV>| ch_le(p.ch, ch1) && #[trigger] torn_all(w, h, p, ch1, mem, fr, xs)
}

pub open spec fn torn_all(w: Side, h: Haul, p: Pt, ch1: Ch, mem: Mem, fr: EFr, xs: Seq<EV>) -> bool { forall|e: EEnv| #[trigger] under(w, e, ch1) ==> torn_by(w, h, p, e, mem, fr, xs) }

// ---- the step from a pair ----

pub proof fn lemma_plainly(w: Side, e: EEnv, ch: Ch)
    requires under(w, e, ch),
    ensures !e.strict,
{
}

/// A step that is `r` under every environment that goes on from `ch` ends in `r`.
pub proof fn lemma_ends(w: Side, ch: Ch, c: Cfg, r: St)
    requires forall|e: EEnv| #[trigger] under(w, e, ch) ==> step(w.m, e, c) == r,
    ensures ends(w, ch, c, r),
{
    hide(step);
    lemma_ch_refl(ch);
    assert forall|f: Nums| #[trigger] agrees(f, ch) implies step(w.m, spot(w.fx, ch, f), c) == r by { assert(under(w, spot(w.fx, ch, f), ch)); }
}

/// **The step is undefined.**
pub proof fn lemma_haul_ub(w: Side, inv: spec_fn(Pt) -> bool, h: Haul, p: Pt, ch: Ch, o1: Result<(Mem, EFr), Er>, o2: Result<Seq<EV>, Er>, o3: St, g: Went)
    requires
        ch_le(p.ch, ch), at_haul(w.m, p.c, h), forall|e: EEnv| #[trigger] under(w, e, ch) ==> cut_up(w, h, p, e, o1, o2, o3),
        put_up(h, p.c.io, o1, o2, o3) matches St::Halt(EOut::Stop(r, x)) && x == p.c.io && r is Ub,
    ensures goal(w, inv, p, g),
{
    let r = put_up(h, p.c.io, o1, o2, o3);
    assert forall|e: EEnv| #[trigger] under(w, e, ch) implies step(w.m, e, p.c) == r by { lemma_haul_step(w, h, p, e, o1, o2, o3); }
    lemma_ends(w, ch, p.c, r);
    lemma_mir_stop(w, inv, p, ch, r->Halt_0->Stop_0, g);
}

/// **The step goes on to `c1`**, and from there the goal is met.
pub proof fn lemma_haul_go(w: Side, inv: spec_fn(Pt) -> bool, h: Haul, p: Pt, ch: Ch, o1: Result<(Mem, EFr), Er>, o2: Result<Seq<EV>, Er>, c1: Cfg, g: Went)
    requires
        ch_le(p.ch, ch), at_haul(w.m, p.c, h), forall|e: EEnv| #[trigger] under(w, e, ch) ==> cut_up(w, h, p, e, o1, o2, St::Go(c1)),
        put_up(h, p.c.io, o1, o2, St::Go(c1)) == St::Go(c1), c1.io == p.c.io, goal(w, inv, Pt { ch, c: c1, ..p }, Went { mir: true, ..g }),
    ensures goal(w, inv, p, g),
{
    assert forall|e: EEnv| #[trigger] under(w, e, ch) implies step(w.m, e, p.c) == St::Go(c1) by { lemma_haul_step(w, h, p, e, o1, o2, St::Go(c1)); }
    lemma_ends(w, ch, p.c, St::Go(c1));
    lemma_mir_step(w, inv, p, ch, c1, g);
}

} // verus!
