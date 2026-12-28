//! **MIR's step with a copy in it** (docs/x86/calls.md §3): a block whose last statement is `CopyNonOverlapping`. Its step is cut in three: what is before the copy, the copy, and the terminator, which is
//! looked at from the state after the copy. What the copy does is said by its operands' values alone (`hauls`).
//!
//! `ptr::copy` is a call of a function without a body, and its result has no bytes: such a block is cut the same way, after all its statements, and what is left of its terminator is a jump (`Called`).
//! The two ranges may overlap there. Its elements have to be whole words, so that it never cuts a pointer in two.
//!
//! `torn_at`: the copy may cut a pointer in two (`ef_bulk::torn`). That no run of MIR comes to such a state is a hypothesis of the simulation, as for `ef_act::sunk`; it is a statement on MIR alone.
#[cfg(verus_keep_ghost)]
use crate::ef_bulk::torn;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_callee::given;
#[cfg(verus_keep_ghost)]
use crate::ef_site::{site, goes_to, is_call, lemma_call_is, names};
#[cfg(verus_keep_ghost)]
use crate::ef_term::mid;
#[cfg(verus_keep_ghost)]
use crate::ef_way::lemma_term_mid;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_sim::{Ch, Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::ef_way::{amid, under};
#[cfg(verus_keep_ghost)]
use ctmir::mir::StatementKind;
use ctmir::mir::{BasicBlock, Body, CopyNonOverlapping, GenericArgs, MirCrate, NonDivergingIntrinsic, Operand, Place, TerminatorKind, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
use ctmir::sem_eff::{Cfg, EEnv, EFr, EOut, Er, Io, Mem, Pl, St, EV, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{oper, opers, place, set};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{copy_mem, leaf, leaf_of, mem_res, num_arg, ptr_arg, ptr_leaf, ty_arg, LRes, Leaf};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{call, copy_no, rust_call, step, stmt, stmts, target_of, term, Tgt};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{pointee, szal};
use vstd::prelude::*;

verus! {

/// The call of `ptr::copy`, `f` of the type `ft`, which is `insts[j]` with the arguments `g`; the result goes to `d` and MIR to the block `to`.
pub ghost struct Called { pub f: Operand, pub ft: Ty, pub j: nat, pub g: Option<GenericArgs>, pub d: Place, pub to: usize }

/// The block and its copy: `z`, `al`: the size and alignment of the type `t` that is copied; `n`: the statements before it; `rest`: what is left of the terminator after it. `call`: the copy is the
/// terminator itself.
pub ghost struct Haul { pub bd: Body, pub k: BasicBlock, pub cp: CopyNonOverlapping, pub t: Ty, pub z: nat, pub al: nat, pub n: nat, pub rest: TerminatorKind, pub call: Option<Called> }

pub open spec fn three(c: CopyNonOverlapping) -> Seq<Operand> { seq![c.src, c.dst, c.count] }

pub open spec fn copy_of(s: StatementKind) -> Option<CopyNonOverlapping> { match s { StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => Some(c), _ => None } }

/// The block's last statement is the copy.
pub open spec fn copies_last(h: Haul) -> bool {
    h.call is None && h.k.statements@.len() > 0 && copy_of(h.k.statements@.last().kind) == Some(h.cp) && h.n == h.k.statements@.len() - 1 && h.rest == h.k.terminator.kind
}

/// The block's terminator is the copy.
pub open spec fn copies_by(m: MirCrate, h: Haul, c: Called) -> bool {
    &&& h.n == h.k.statements@.len() && h.rest == (TerminatorKind::Goto { target: c.to }) && is_call(h.k.terminator.kind, c.f, three(h.cp), c.d, Some(c.to))
    &&& names(m, c.f, c.ft) && goes_to(m, c.ft, c.j, c.g) && c.j < m.insts@.len() && leaf_of(m.insts@[c.j as int]) == Some(Leaf::Copy) && !rust_call(m.insts@[c.j as int])
    &&& ty_arg(c.g) == Some(h.t) && szal(m, h.t) == Some((h.z, h.al)) && h.z % 8 == 0 && h.al % 8 == 0
    &&& c.d.projection@.len() == 0 && c.d.local < h.bd.locals@.len() && szal(m, h.bd.locals@[c.d.local as int].ty) == Some((0nat, 1nat))
}

pub open spec fn copies(m: MirCrate, h: Haul) -> bool { match h.call { Some(c) => copies_by(m, h, c), None => copies_last(h) } }

/// The place of the result is there.
pub open spec fn taken(h: Haul, mem: Mem, fr: EFr) -> bool { h.call matches Some(c) ==> c.d.local < fr.locs.len() && fr.locs[c.d.local as int] < mem.objs.len() }

/// The last activation of `c` is at the block.
pub open spec fn at_haul(m: MirCrate, c: Cfg, h: Haul) -> bool {
    c.stk.len() > 0 && ({ let f = c.stk.last(); f.inst < m.insts@.len() && m.insts@[f.inst as int].body == Some(h.bd) && f.bb < h.bd.blocks@.len() && h.bd.blocks@[f.bb as int] == h.k }) && copies(m, h)
}

pub open spec fn pointed(m: MirCrate, h: Haul, t: Ty) -> bool { pointee(m, t) == Some(h.t) && szal(m, h.t) == Some((h.z, h.al)) }

/// What the copy of `n` bytes does; `over`: the ranges may overlap.
pub open spec fn haul(over: bool, mem: Mem, p: PV, q: PV, n: nat, al: nat) -> Result<Mem, Er> {
    if !over && n > 0 && !ctmir::sem_heap::apart(p.addr, n, q.addr, n) { Err(Er::Ub(Uk::Alias)) } else { match load(false, mem, p, n, al) { Ok(bs) => store(false, mem, q, bs, al), Err(r) => Err(r) } }
}

/// The same from the operands' values.
pub open spec fn hauls(h: Haul, mem: Mem, xs: Seq<EV>) -> Result<Mem, Er> {
    match (ptr_arg(xs[0]), ptr_arg(xs[1]), num_arg(xs[2])) {
        (Ok(p), Ok(q), Ok(k)) => haul(h.call is Some, mem, p, q, k * h.z, h.al),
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
    ensures copy_mem(m, e, mem, h.t, p, q, k, h.call is None) == haul(h.call is Some, mem, p, q, k * h.z, h.al),
{
}

/// The copy whose operands have values.
proof fn lemma_copy_vals(m: MirCrate, e: EEnv, h: Haul, mem: Mem, fr: EFr, x: EV, y: EV, k: EV)
    requires
        !e.strict, h.call is None, pointed(m, h, x.ty), oper(m, e, h.bd, mem, fr, h.cp.src) == Ok::<EV, Er>(x), oper(m, e, h.bd, mem, fr, h.cp.dst) == Ok::<EV, Er>(y),
        oper(m, e, h.bd, mem, fr, h.cp.count) == Ok::<EV, Er>(k),
    ensures copy_no(m, e, h.bd, mem, fr, h.cp) == hauls(h, mem, seq![x, y, k]),
{
    hide(oper);
    let xs = seq![x, y, k];
    assert(xs[0] == x && xs[1] == y && xs[2] == k);
    if let (Ok(p), Ok(q), Ok(k)) = (ptr_arg(x), ptr_arg(y), num_arg(k)) { lemma_copy_mem(m, e, h, mem, p, q, k); }
}

/// The copy, from the operands' values.
proof fn lemma_copy_no(m: MirCrate, e: EEnv, h: Haul, mem: Mem, fr: EFr, o: Result<Seq<EV>, Er>)
    requires !e.strict, h.call is None, opers(m, e, h.bd, mem, fr, three(h.cp), 3) == o, o matches Ok(xs) ==> pointed(m, h, xs[0].ty),
    ensures copy_no(m, e, h.bd, mem, fr, h.cp) == match o { Ok(xs) => hauls(h, mem, xs), Err(r) => Err(r) },
{
    hide(oper);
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
pub proof fn lemma_haul_stmt(m: MirCrate, e: EEnv, h: Haul, mem: Mem, fr: EFr, o: Result<Seq<EV>, Er>)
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
    &&& stmts(w.m, e, h.bd, p.c.mem, p.c.stk.last(), h.k.statements@, h.n) == o1
    &&& o1 matches Ok((mem, fr)) ==> opers(w.m, e, h.bd, mem, fr, three(h.cp), 3) == o2 && (o2 matches Ok(xs) ==> xs.len() == 3 && taken(h, mem, fr) && pointed(w.m, h, xs[0].ty) && (hauls(h, mem, xs) matches Ok(m2) ==> term(w.m, e, p.c, h.bd, m2, fr, h.rest) == o3))
}

/// What the whole step then is.
pub open spec fn put_up(h: Haul, io: ctmir::sem_eff::Io, o1: Result<(Mem, EFr), Er>, o2: Result<Seq<EV>, Er>, o3: St) -> St {
    match o1 {
        Ok((mem, _)) => match o2 { Ok(xs) => match hauls(h, mem, xs) { Ok(_) => o3, Err(r) => St::Halt(EOut::Stop(r, io)) }, Err(r) => St::Halt(EOut::Stop(r, io)) },
        Err(r) => St::Halt(EOut::Stop(r, io)),
    }
}

/// `term` under a name of its own: the proofs that pass it on need not look into it.
#[verifier::opaque]
pub open spec fn tm(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr, k: TerminatorKind) -> St { term(m, e, c, b, mem, fr, k) }

/// The function on three values, whatever the copy comes to.
proof fn lemma_leaf_is(m: MirCrate, e: EEnv, mem: Mem, io: Io, t: Ty, g: Option<GenericArgs>, xs: Seq<EV>, rt: Ty)
    requires xs.len() == 3, ty_arg(g) == Some(t),
    ensures leaf(m, e, mem, io, Leaf::Copy, g, xs, rt) == match ptr_arg(xs[0]) { Ok(p) => ptr_leaf(m, e, mem, io, Leaf::Copy, t, p, xs, rt), Err(r) => LRes::Err(r) },
{
    hide(ty_arg);
}

proof fn lemma_leaf_copy(m: MirCrate, e: EEnv, mem: Mem, io: Io, h: Haul, g: Option<GenericArgs>, xs: Seq<EV>, rt: Ty)
    requires xs.len() == 3, ty_arg(g) == Some(h.t), szal(m, h.t) == Some((h.z, h.al)), !e.strict, h.call is Some,
    ensures leaf(m, e, mem, io, Leaf::Copy, g, xs, rt) == mem_res(hauls(h, mem, xs), io),
{
    lemma_leaf_is(m, e, mem, io, h.t, g, xs, rt);
    if let (Ok(p), Ok(q), Ok(k)) = (ptr_arg(xs[0]), ptr_arg(xs[1]), num_arg(xs[2])) { lemma_copy_mem(m, e, h, mem, p, q, k); }
}

/// The result of no bytes, in a local, is no write.
proof fn lemma_no_result(m: MirCrate, e: EEnv, h: Haul, c: Called, mem: Mem, m2: Mem, fr: EFr)
    requires copies_by(m, h, c), h.call == Some(c), taken(h, mem, fr), !e.strict,
    ensures place(m, e, h.bd, mem, fr, c.d) matches Ok(d) && set(m, e, m2, d, seq![]) == Ok::<Mem, Er>(m2),
{
    reveal_with_fuel(ctmir::sem_eff_ev::projs, 1);
}

/// The call on the values `xs`, the result going to `d`.
proof fn lemma_called(m: MirCrate, h: Haul, c: Called, c0: Cfg, e: EEnv, mem: Mem, fr: EFr, xs: Seq<EV>, d: Pl)
    requires copies_by(m, h, c), h.call == Some(c), !e.strict, xs.len() == 3, hauls(h, mem, xs) matches Ok(m2) ==> set(m, e, m2, d, seq![]) == Ok::<Mem, Er>(m2),
    ensures
        call(m, e, c0, mem, fr, Tgt { j: c.j, vs: xs, g: c.g }, Some(d), Some(c.to as nat)) == match hauls(h, mem, xs) {
            Ok(m2) => St::Go(Cfg { mem: m2, stk: c0.stk.update(c0.stk.len() - 1, EFr { bb: c.to as nat, ..fr }), io: c0.io }), Err(r) => St::Halt(EOut::Stop(r, c0.io)) },
{
    lemma_leaf_copy(m, e, mem, c0.io, h, c.g, xs, d.ty);
}

/// What the call reads.
proof fn lemma_site(w: Side, e: EEnv, q: Pt, b: Body, c: Called, ds: Seq<Operand>, o: Result<Seq<EV>, Er>, d: Pl)
    requires opers(w.m, e, b, q.c.mem, q.c.stk.last(), ds, ds.len()) == o, o is Ok ==> place(w.m, e, b, q.c.mem, q.c.stk.last(), c.d) == Ok::<Pl, Er>(d),
    ensures site(w, b, ds, c.d, q, e) == match o { Ok(xs) => Ok((xs, d)), Err(r) => Err(r) },
{
    hide(place);
}

proof fn lemma_given(m: MirCrate, j: nat, xs: Seq<EV>)
    requires !rust_call(m.insts@[j as int]),
    ensures given(m, j, xs) == Ok::<Seq<EV>, Er>(xs),
{
}

/// A call from `q` whose parts have a value or not.
proof fn lemma_term_call(w: Side, e: EEnv, q: Pt, b: Body, k: TerminatorKind, c: Called, ds: Seq<Operand>, o: Result<Seq<EV>, Er>, d: Pl)
    requires
        is_call(k, c.f, ds, c.d, Some(c.to)), names(w.m, c.f, c.ft), goes_to(w.m, c.ft, c.j, c.g), !rust_call(w.m.insts@[c.j as int]), opers(w.m, e, b, q.c.mem, q.c.stk.last(), ds, ds.len()) == o,
        o is Ok ==> place(w.m, e, b, q.c.mem, q.c.stk.last(), c.d) == Ok::<Pl, Er>(d),
    ensures
        tm(w.m, e, q.c, b, q.c.mem, q.c.stk.last(), k) == match o {
            Ok(xs) => call(w.m, e, q.c, q.c.mem, q.c.stk.last(), Tgt { j: c.j, vs: xs, g: c.g }, Some(d), Some(c.to as nat)), Err(r) => St::Halt(EOut::Stop(r, q.c.io)) },
{
    hide(term);
    reveal(tm);
    let (m, mem, fr, f) = (w.m, q.c.mem, q.c.stk.last(), EV { ty: c.ft, bs: seq![] });
    assert(oper(m, e, b, mem, fr, c.f) == Ok::<EV, Er>(f));
    assert(o matches Ok(xs) ==> target_of(m, e, mem, f, xs) == Ok::<Tgt, Er>(Tgt { j: c.j, vs: xs, g: c.g }));
    lemma_term_vals(m, e, q.c, b, k, c, ds, o, f, d);
}

/// The same from the values of all the parts.
proof fn lemma_term_vals(m: MirCrate, e: EEnv, c0: Cfg, b: Body, k: TerminatorKind, c: Called, ds: Seq<Operand>, o: Result<Seq<EV>, Er>, f: EV, d: Pl)
    requires
        is_call(k, c.f, ds, c.d, Some(c.to)), oper(m, e, b, c0.mem, c0.stk.last(), c.f) == Ok::<EV, Er>(f), opers(m, e, b, c0.mem, c0.stk.last(), ds, ds.len()) == o,
        o matches Ok(xs) ==> place(m, e, b, c0.mem, c0.stk.last(), c.d) == Ok::<Pl, Er>(d) && target_of(m, e, c0.mem, f, xs) == Ok::<Tgt, Er>(Tgt { j: c.j, vs: xs, g: c.g }),
    ensures
        term(m, e, c0, b, c0.mem, c0.stk.last(), k) == match o {
            Ok(xs) => call(m, e, c0, c0.mem, c0.stk.last(), Tgt { j: c.j, vs: xs, g: c.g }, Some(d), Some(c.to as nat)), Err(r) => St::Halt(EOut::Stop(r, c0.io)) },
{
    hide(oper);
    ctmir::sem_eff_jump::lemma_call_term(m, e, c0, b, c0.mem, c0.stk.last(), k);
}

/// The call from `c0`, the result going to its place, does the copy and jumps.
proof fn lemma_runs(m: MirCrate, h: Haul, c: Called, c0: Cfg, e: EEnv, mem: Mem, fr: EFr, xs: Seq<EV>) -> (d: Pl)
    requires copies_by(m, h, c), h.call == Some(c), !e.strict, xs.len() == 3, taken(h, mem, fr),
    ensures
        place(m, e, h.bd, mem, fr, c.d) == Ok::<Pl, Er>(d),
        call(m, e, c0, mem, fr, Tgt { j: c.j, vs: xs, g: c.g }, Some(d), Some(c.to as nat)) == match hauls(h, mem, xs) { Ok(m2) => tm(m, e, c0, h.bd, m2, fr, h.rest), Err(r) => St::Halt(EOut::Stop(r, c0.io)) },
{
    reveal(tm);
    lemma_no_result(m, e, h, c, mem, mem, fr);
    let d = place(m, e, h.bd, mem, fr, c.d)->Ok_0;
    if let Ok(m2) = hauls(h, mem, xs) {
        lemma_no_result(m, e, h, c, mem, m2, fr);
        lemma_goto(m, e, c0, h.bd, m2, fr, c.to);
    }
    lemma_called(m, h, c, c0, e, mem, fr, xs, d);
    d
}

/// What such a call comes to where the operands have values.
proof fn lemma_values(w: Side, h: Haul, c: Called, q: Pt, e: EEnv, xs: Seq<EV>, o3: St)
    requires
        q.c.stk.len() > 0, copies_by(w.m, h, c), h.call == Some(c), !e.strict, xs.len() == 3, taken(h, q.c.mem, q.c.stk.last()), opers(w.m, e, h.bd, q.c.mem, q.c.stk.last(), three(h.cp), 3) == Ok::<Seq<EV>, Er>(xs),
        hauls(h, q.c.mem, xs) matches Ok(m2) ==> tm(w.m, e, q.c, h.bd, m2, q.c.stk.last(), h.rest) == o3,
    ensures tm(w.m, e, q.c, h.bd, q.c.mem, q.c.stk.last(), h.k.terminator.kind) == match hauls(h, q.c.mem, xs) { Ok(_) => o3, Err(r) => St::Halt(EOut::Stop(r, q.c.io)) },
{
    hide(oper);
    let (mem, fr, ds) = (q.c.mem, q.c.stk.last(), three(h.cp));
    assert(ds.len() == 3);
    let d = lemma_runs(w.m, h, c, q.c, e, mem, fr, xs);
    lemma_term_call(w, e, q, h.bd, h.k.terminator.kind, c, ds, Ok(xs), d);
}

/// The jump from `p` and from the state in its midst.
proof fn lemma_goto_mid(m: MirCrate, e: EEnv, c0: Cfg, b: Body, mem: Mem, m2: Mem, fr: EFr, to: usize)
    requires c0.stk.len() > 0,
    ensures tm(m, e, mid(c0, mem, fr), b, m2, fr, TerminatorKind::Goto { target: to }) == tm(m, e, c0, b, m2, fr, TerminatorKind::Goto { target: to }),
{
    reveal(tm);
    let (c1, f1) = (mid(c0, mem, fr), EFr { bb: to as nat, ..fr });
    lemma_goto(m, e, c0, b, m2, fr, to);
    lemma_goto(m, e, c1, b, m2, fr, to);
    assert(c1.stk.update(c1.stk.len() - 1, f1) =~= c0.stk.update(c0.stk.len() - 1, f1));
}

proof fn lemma_tm_mid(m: MirCrate, e: EEnv, c: Cfg, bd: Body, mem: Mem, fr: EFr, t: TerminatorKind)
    requires c.stk.len() > 0,
    ensures tm(m, e, mid(c, mem, fr), bd, mem, fr, t) == tm(m, e, c, bd, mem, fr, t),
{
    reveal(tm);
    lemma_term_mid(m, e, c, bd, mem, fr, t);
}

/// **The copy as a call.**
proof fn lemma_haul_call(w: Side, h: Haul, c: Called, p: Pt, e: EEnv, mem: Mem, fr: EFr, o: Result<Seq<EV>, Er>, o3: St)
    requires
        p.c.stk.len() > 0, copies_by(w.m, h, c), h.call == Some(c), !e.strict, opers(w.m, e, h.bd, mem, fr, three(h.cp), 3) == o,
        o matches Ok(xs) ==> xs.len() == 3 && taken(h, mem, fr) && (hauls(h, mem, xs) matches Ok(m2) ==> tm(w.m, e, p.c, h.bd, m2, fr, h.rest) == o3),
    ensures tm(w.m, e, p.c, h.bd, mem, fr, h.k.terminator.kind) == put_up(h, p.c.io, Ok((mem, fr)), o, o3),
{
    hide(oper);
    let (q, kk) = (Pt { c: mid(p.c, mem, fr), ..p }, h.k.terminator.kind);
    let ds = three(h.cp);
    assert(ds.len() == 3);
    assert(q.c.stk.last() == fr && q.c.stk.len() > 0);
    lemma_tm_mid(w.m, e, p.c, h.bd, mem, fr, kk);
    match o {
        Ok(xs) => {
            if let Ok(m2) = hauls(h, mem, xs) { lemma_goto_mid(w.m, e, p.c, h.bd, mem, m2, fr, c.to); }
            lemma_values(w, h, c, q, e, xs, o3);
        },
        Err(_) => { lemma_term_call(w, e, q, h.bd, kk, c, ds, o, arbitrary()); },
    }
}

proof fn lemma_goto(m: MirCrate, e: EEnv, c0: Cfg, b: Body, mem: Mem, fr: EFr, to: usize)
    ensures term(m, e, c0, b, mem, fr, TerminatorKind::Goto { target: to }) == St::Go(Cfg { mem, stk: c0.stk.update(c0.stk.len() - 1, EFr { bb: to as nat, ..fr }), io: c0.io }),
{
}

/// **The step, put together.**
pub proof fn lemma_haul_step(w: Side, h: Haul, p: Pt, e: EEnv, o1: Result<(Mem, EFr), Er>, o2: Result<Seq<EV>, Er>, o3: St)
    requires at_haul(w.m, p.c, h), !e.strict, cut_up(w, h, p, e, o1, o2, o3),
    ensures step(w.m, e, p.c) == put_up(h, p.c.io, o1, o2, o3),
{
    let ss = h.k.statements@;
    ctmir::sem_eff_jump::lemma_step(w.m, e, p.c, h.bd);
    match h.call {
        Some(c) => { reveal(tm); if let Ok((mem, fr)) = o1 { lemma_haul_call(w, h, c, p, e, mem, fr, o2, o3); } },
        None => {
            assert(ss[ss.len() - 1] == ss.last());
            reveal_with_fuel(stmts, 2);
            if let Ok((mem, fr)) = o1 { lemma_haul_stmt(w.m, e, h, mem, fr, o2); }
        },
    }
}

/// **The copy may cut a pointer in two.**
pub open spec fn torn_by(m: MirCrate, h: Haul, c: Cfg, e: EEnv, mem: Mem, fr: EFr, xs: Seq<EV>) -> bool {
    &&& at_haul(m, c, h) && h.call is None && stmts(m, e, h.bd, c.mem, c.stk.last(), h.k.statements@, h.n) == Ok::<(Mem, EFr), Er>((mem, fr))
    &&& opers(m, e, h.bd, mem, fr, three(h.cp), 3) == Ok::<Seq<EV>, Er>(xs) && pointed(m, h, xs[0].ty)
    &&& (ptr_arg(xs[0]), ptr_arg(xs[1]), num_arg(xs[2])) matches (Ok(a), Ok(b), Ok(k)) && (load(false, mem, a, k * h.z, h.al) matches Ok(bs) && torn(bs, a, b))
}

/// The same under every environment that goes on from some choices of `p`.
#[verifier::opaque]
pub open spec fn torn_at(w: Side, p: Pt) -> bool {
    exists|ch1: Ch, h: Haul, mem: Mem, fr: EFr, xs: Seq<EV>| ch_le(p.ch, ch1) && #[trigger] torn_all(w, h, p, ch1, mem, fr, xs)
}

pub open spec fn torn_all(w: Side, h: Haul, p: Pt, ch1: Ch, mem: Mem, fr: EFr, xs: Seq<EV>) -> bool { forall|e: EEnv| #[trigger] under(w, e, ch1) ==> torn_by(w.m, h, p.c, e, mem, fr, xs) }

proof fn lemma_by_eight(x: nat, al: nat)
    requires al > 0, al % 8 == 0, x % al == 0,
    ensures x % 8 == 0,
{
    let (i, j) = (x / al, al / 8);
    assert(x == al * i && al == 8 * j) by (nonlinear_arith) requires al > 0, al % 8 == 0, x % al == 0, i == x / al, j == al / 8;
    assert(x == 8 * (j * i)) by (nonlinear_arith) requires x == al * i, al == 8 * j;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic((j * i) as int, 8);
}

/// A copy of whole words cuts nothing.
pub proof fn lemma_never_torn(m: MirCrate, h: Haul, mem: Mem, p: PV, q: PV, k: nat)
    requires h.call matches Some(c) && copies_by(m, h, c), haul(true, mem, p, q, k * h.z, h.al) is Ok,
    ensures load(false, mem, p, k * h.z, h.al) matches Ok(bs) && !torn(bs, p, q),
{
    let n = k * h.z;
    let i = h.z / 8;
    assert(n == 8 * (k * i)) by (nonlinear_arith) requires n == k * h.z, h.z == 8 * i;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic((k * i) as int, 8);
    if let Ok(bs) = load(false, mem, p, n, h.al) {
        lemma_by_eight(p.addr, h.al);
        lemma_by_eight(q.addr, h.al);
        assert(bs.len() == n);
    }
}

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
