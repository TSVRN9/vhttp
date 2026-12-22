//! **What a run of `sem_eff` shows** to one who shares the machine, in the leakage model of the constant-time checks: at each step
//! the stack (which fn and block runs, where its locals are), every address formed, the operands of a division, a shift's count,
//! and the arguments of the operations without a body, but for the bytes they only move. And **what it releases**: the bytes a
//! declassifier returns.
//!
//! Trusted, as `sem_eff` is: a leak that is missing here is missing from the theorem `leak_ni::theorem_quiet`.
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[allow(unused_imports)]
use crate::sem_eff_leaf::*;
#[allow(unused_imports)]
use crate::sem_eff_run::*;
use vstd::prelude::*;

verus! {

/// One observation: a place's address (and metadata), a value whose bits an operation's time or address depends on, or the
/// operation without a body that ran.
pub enum Ob { At(Result<Pl, Er>), Val(Seq<AB>), Op(nat) }

/// Evaluating a place loads through each of its prefixes.
pub open spec fn place_ob(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, p: Place) -> Seq<Ob> {
    match loc_pl(b, mem, fr, p.local as nat) {
        Ok(base) => Seq::new(p.projection@.len() + 1, |n: int| Ob::At(projs(m, e, b, mem, fr, base, p.projection@, n as nat))),
        Err(_) => seq![],
    }
}

pub open spec fn oper_ob(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, x: Operand) -> Seq<Ob> {
    match x { Operand::Copy(p) => place_ob(m, e, b, mem, fr, p), Operand::Move(p) => place_ob(m, e, b, mem, fr, p), _ => seq![] }
}

pub open spec fn opers_ob(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, xs: Seq<Operand>, n: nat) -> Seq<Ob>
    decreases n,
{
    if n == 0 || n > xs.len() { seq![] } else { opers_ob(m, e, b, mem, fr, xs, (n - 1) as nat) + oper_ob(m, e, b, mem, fr, xs[n - 1]) }
}

/// A division's time depends on both operands (x86 `div`, `idiv`), a shift's may on its count.
pub open spec fn arith_ob(op: BinOp, u: EV, v: EV) -> Seq<Ob> {
    if op is Div || op is Rem { seq![Ob::Val(u.bs), Ob::Val(v.bs)] }
    else if op is Shl || op is ShlUnchecked || op is Shr || op is ShrUnchecked { seq![Ob::Val(v.bs)] }
    else { seq![] }
}

pub open spec fn rval_ob(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, rv: Rvalue) -> Seq<Ob> {
    match rv {
        Rvalue::Use(x, _) | Rvalue::UnaryOp(_, x) | Rvalue::Cast(_, x, _) | Rvalue::Repeat(x, _) => oper_ob(m, e, b, mem, fr, x),
        Rvalue::BinaryOp(op, x, y) => oper_ob(m, e, b, mem, fr, x) + oper_ob(m, e, b, mem, fr, y)
            + match (oper(m, e, b, mem, fr, x), oper(m, e, b, mem, fr, y)) { (Ok(u), Ok(v)) => arith_ob(op, u, v), _ => seq![] },
        Rvalue::CheckedBinaryOp(_, x, y) => oper_ob(m, e, b, mem, fr, x) + oper_ob(m, e, b, mem, fr, y),
        Rvalue::Aggregate(_, xs) => opers_ob(m, e, b, mem, fr, xs@, xs@.len()),
        Rvalue::Ref(_, _, p) | Rvalue::Reborrow(_, _, p) | Rvalue::AddressOf(_, p) | Rvalue::Len(p) | Rvalue::Discriminant(p) | Rvalue::CopyForDeref(p) => place_ob(m, e, b, mem, fr, p),
        Rvalue::ThreadLocalRef(_) | Rvalue::Unknown(_) => seq![],
    }
}

/// A copy shows both addresses and its length.
pub open spec fn cno_ob(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, c: CopyNonOverlapping) -> Seq<Ob> {
    oper_ob(m, e, b, mem, fr, c.src) + oper_ob(m, e, b, mem, fr, c.dst) + oper_ob(m, e, b, mem, fr, c.count)
        + match (oper(m, e, b, mem, fr, c.src), oper(m, e, b, mem, fr, c.dst), oper(m, e, b, mem, fr, c.count)) {
            (Ok(s), Ok(d), Ok(n)) => seq![Ob::Val(s.bs), Ob::Val(d.bs), Ob::Val(n.bs)],
            _ => seq![],
        }
}

pub open spec fn stmt_ob(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, s: StatementKind) -> Seq<Ob> {
    match s {
        StatementKind::Assign(p, rv) => place_ob(m, e, b, mem, fr, p) + if place(m, e, b, mem, fr, p) is Ok { rval_ob(m, e, b, mem, fr, rv) } else { seq![] },
        StatementKind::SetDiscriminant { place, .. } => place_ob(m, e, b, mem, fr, place),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => oper_ob(m, e, b, mem, fr, x),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => cno_ob(m, e, b, mem, fr, c),
        _ => seq![],
    }
}

pub open spec fn stmts_ob(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ss: Seq<Statement>, n: nat) -> Seq<Ob>
    decreases n,
{
    if n == 0 || n > ss.len() { seq![] } else {
        stmts_ob(m, e, b, mem, fr, ss, (n - 1) as nat)
            + match stmts(m, e, b, mem, fr, ss, (n - 1) as nat) { Ok((m1, f1)) => stmt_ob(m, e, b, m1, f1, ss[n - 1].kind), Err(_) => seq![] }
    }
}

/// Argument `i` of `l` is only moved, or computed on in constant time: the byte `write_bytes` writes, a value stored, the two
/// values `select_unpredictable` picks from, an integer of an operation without a branch, and what `is_val_statically_known` or a no-op ignores.
pub open spec fn hidden(l: Leaf, i: int) -> bool {
    match l {
        Leaf::WriteBytes | Leaf::Store | Leaf::Xchg => i == 1,
        Leaf::Select => i == 1 || i == 2,
        Leaf::SatAdd | Leaf::SatSub | Leaf::Ctpop | Leaf::Cttz | Leaf::Ctlz | Leaf::Bswap | Leaf::Known | Leaf::Nop => true,
        _ => false,
    }
}

pub open spec fn args_ob(l: Leaf, vs: Seq<EV>) -> Seq<Ob> { Seq::new(vs.len(), |i: int| Ob::Val(if hidden(l, i) { seq![] } else { vs[i].bs })) }

/// The arguments of a call without a body. One that has no result ends the run and shows nothing, as a panic does.
pub open spec fn call_ob(m: MirCrate, e: EEnv, mem: Mem, io: Io, t: Tgt, rt: Ty, next: Option<nat>) -> Seq<Ob> {
    if t.j >= m.insts@.len() || panics(m.insts@[t.j as int]) && next is None { seq![] } else {
        match leaf_of(m.insts@[t.j as int]) {
            Some(l) => if leaf(m, e, mem, io, l, t.g, t.vs, rt) is Err { seq![] } else { seq![Ob::Op(t.j)] + args_ob(l, t.vs) },
            None => seq![],
        }
    }
}

pub open spec fn tcall_ob(m: MirCrate, e: EEnv, io: Io, b: Body, mem: Mem, fr: EFr, func: Operand, args: Seq<Operand>, dest: Place, next: Option<nat>) -> Seq<Ob> {
    oper_ob(m, e, b, mem, fr, func) + opers_ob(m, e, b, mem, fr, args, args.len()) + place_ob(m, e, b, mem, fr, dest)
        + match (oper(m, e, b, mem, fr, func), opers(m, e, b, mem, fr, args, args.len()), place(m, e, b, mem, fr, dest)) {
            (Ok(f), Ok(vs), Ok(d)) => match target_of(m, e, mem, f, vs) { Ok(g) => call_ob(m, e, mem, io, g, d.ty, next), Err(_) => seq![] },
            _ => seq![],
        }
}

/// A branch shows in the next step's stack.
pub open spec fn term_ob(m: MirCrate, e: EEnv, io: Io, b: Body, mem: Mem, fr: EFr, t: TerminatorKind) -> Seq<Ob> {
    match t {
        TerminatorKind::SwitchInt { discr, .. } => oper_ob(m, e, b, mem, fr, discr),
        TerminatorKind::Assert { cond, .. } => oper_ob(m, e, b, mem, fr, cond),
        TerminatorKind::Drop { place: p, .. } => place_ob(m, e, b, mem, fr, p),
        TerminatorKind::Call { func, args, destination, target, .. } => tcall_ob(m, e, io, b, mem, fr, func, args@, destination, match target { Some(k) => Some(k as nat), None => None }),
        _ => seq![],
    }
}

/// The bytes that frame `fr` returns, if it runs one of the fns `dc`.
pub open spec fn freed(dc: Set<nat>, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, t: TerminatorKind) -> Option<Seq<AB>> {
    if t is Return && dc.contains(fr.inst) { match loc_pl(b, mem, fr, 0) { Ok(p0) => match get(m, e, mem, p0) { Ok(v) => Some(v.bs), Err(_) => None }, Err(_) => None } } else { None }
}

/// What a step shows, and what it releases.
pub struct Sh { pub stk: Seq<EFr>, pub ob: Seq<Ob>, pub free: Option<Seq<AB>> }

pub open spec fn step_sh(dc: Set<nat>, m: MirCrate, e: EEnv, c: Cfg) -> Sh {
    let none = Sh { stk: c.stk, ob: seq![], free: None };
    if c.stk.len() == 0 || c.stk.last().inst >= m.insts@.len() { none } else {
        let fr = c.stk.last();
        match m.insts@[fr.inst as int].body {
            Some(b) => if fr.bb >= b.blocks@.len() { none } else {
                let k = b.blocks@[fr.bb as int];
                let ob = stmts_ob(m, e, b, c.mem, fr, k.statements@, k.statements@.len());
                match stmts(m, e, b, c.mem, fr, k.statements@, k.statements@.len()) {
                    Ok((m1, f1)) => Sh { stk: c.stk, ob: ob + term_ob(m, e, c.io, b, m1, f1, k.terminator.kind), free: freed(dc, m, e, b, m1, f1, k.terminator.kind) },
                    Err(_) => Sh { stk: c.stk, ob, free: None },
                }
            },
            None => none,
        }
    }
}

/// **What `n` steps from `c` show**; `dc` are the declassifiers.
pub open spec fn run_sh(dc: Set<nat>, m: MirCrate, e: EEnv, c: Cfg, n: nat) -> Seq<Sh>
    decreases n,
{
    if n == 0 { seq![] } else { seq![step_sh(dc, m, e, c)] + match step(m, e, c) { St::Go(c1) => run_sh(dc, m, e, c1, (n - 1) as nat), St::Halt(_) => seq![] } }
}

/// Two traces first differ at a release: up to it they are one, and that step differs in nothing but the bytes released.
pub open spec fn parted(s: Seq<Sh>, t: Seq<Sh>) -> bool {
    exists|k: int| 0 <= k < s.len() && k < t.len() && s.take(k) == t.take(k) && #[trigger] s[k].stk == t[k].stk && s[k].ob == t[k].ob && s[k].free != t[k].free
}

} // verus!
