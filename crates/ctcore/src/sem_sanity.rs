//! Sanity lemmas pinning the semantics on tiny literal programs. Spec code cannot build a
//! `Vec`, so each lemma takes the program through premises on its views.
//!
//! Proof pattern: every lemma hides the run/statement/call/intrinsic definitions at the top and
//! reveals each one only inside the `assert .. by` step that unfolds it, so each step is checked
//! in a small context and a wrong semantics fails on that step's assertion, not on rlimit.
#[allow(unused_imports)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::syntax::*;
use vstd::prelude::*;

verus! {

pub open spec fn local(pl: Place, x: usize) -> bool { pl.local == x && pl.proj@.len() == 0 }

pub open spec fn slot0() -> Loc { Loc { root: Root::Slot(0), path: seq![] } }

pub open spec fn fr1(v: Val) -> Frame { mk_frame(seq![v], seq![]) }

/// `_0 = const n_u8; return`
pub open spec fn ret_const(blk: Block, n: u128) -> bool {
    &&& blk.stmts@.len() == 1
    &&& blk.stmts@[0] matches Stmt::Assign(d, Rvalue::Use(Operand::Const(IntTy::U8, m))) && m == n && local(d, 0)
    &&& blk.term == Term::Return
}

/// `switchInt(const c_u8) -> [ts.., otherwise: o]` in bb0 (no statements); bb1 and bb2 store
/// 10 and 20 in `_0` and return.
pub open spec fn switch_prog(p: Program, c: u128, ts: Seq<(u128, usize)>, o: usize) -> bool {
    &&& p.fns@.len() == 1
    &&& p.fns@[0].blocks@.len() == 3
    &&& p.fns@[0].blocks@[0].stmts@.len() == 0
    &&& p.fns@[0].blocks@[0].term matches Term::Switch(c2, ts2, o2) && c2 == Operand::Const(IntTy::U8, c)
            && ts2@ == ts && o2 == o
    &&& ret_const(p.fns@[0].blocks@[1], 10)
    &&& ret_const(p.fns@[0].blocks@[2], 20)
}

/// `switchInt(const 1) -> [0: bb2, 1: bb1, 1: bb2, otherwise: bb2]` takes the first match, bb1.
pub proof fn sanity_switch_matching_target(p: Program)
    requires switch_prog(p, 1, seq![(0u128, 2usize), (1u128, 1usize), (1u128, 2usize)], 2),
    ensures run_fn(p, 0, fr1(Val::Unit), 3) == Some((fr1(Val::Int(10)), seq![Event::Cond(1)], 3nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    let b1 = p.fns@[0].blocks@[1].stmts@;
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr1(Val::Unit)) == (fr1(Val::Unit), e)) by { reveal(exec_stmts); }
    assert(exec_stmts(b1, 0, fr1(Val::Unit)) == (fr1(Val::Int(10)), e)) by {
        reveal_with_fuel(exec_stmts, 2);
        assert(exec_stmt(fr1(Val::Unit), b1[0]).0.locals =~= seq![Val::Int(10)]);
    }
    assert(run_from(p, 0, 1, fr1(Val::Unit), 2) == Some((fr1(Val::Int(10)), e, 2nat))) by { reveal(run_from); }
    if let Term::Switch(_, ts, _) = p.fns@[0].blocks@[0].term {
        assert(switch_target(ts@, 0, 1, 2) == 1) by { reveal_with_fuel(switch_target, 2); }
    }
    assert(seq![Event::Cond(1)] + e =~= seq![Event::Cond(1)]);
    assert(run_from(p, 0, 0, fr1(Val::Unit), 3) == Some((fr1(Val::Int(10)), seq![Event::Cond(1)], 3nat))) by { reveal(run_from); }
}

/// `switchInt(const 5) -> [0: bb1, 1: bb1, otherwise: bb2]` takes `otherwise`, bb2.
pub proof fn sanity_switch_otherwise(p: Program)
    requires switch_prog(p, 5, seq![(0u128, 1usize), (1u128, 1usize)], 2),
    ensures run_fn(p, 0, fr1(Val::Unit), 3) == Some((fr1(Val::Int(20)), seq![Event::Cond(5)], 3nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    let b2 = p.fns@[0].blocks@[2].stmts@;
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr1(Val::Unit)) == (fr1(Val::Unit), e)) by { reveal(exec_stmts); }
    assert(exec_stmts(b2, 0, fr1(Val::Unit)) == (fr1(Val::Int(20)), e)) by {
        reveal_with_fuel(exec_stmts, 2);
        assert(exec_stmt(fr1(Val::Unit), b2[0]).0.locals =~= seq![Val::Int(20)]);
    }
    assert(run_from(p, 0, 2, fr1(Val::Unit), 2) == Some((fr1(Val::Int(20)), e, 2nat))) by { reveal(run_from); }
    if let Term::Switch(_, ts, _) = p.fns@[0].blocks@[0].term {
        assert(switch_target(ts@, 0, 5, 2) == 2) by { reveal_with_fuel(switch_target, 3); }
    }
    assert(seq![Event::Cond(5)] + e =~= seq![Event::Cond(5)]);
    assert(run_from(p, 0, 0, fr1(Val::Unit), 3) == Some((fr1(Val::Int(20)), seq![Event::Cond(5)], 3nat))) by { reveal(run_from); }
}

/// `assert(const 1_bool == false) -> bb1` fails although the condition is nonzero.
pub proof fn sanity_assert_failure_is_none(p: Program)
    requires
        p.fns@.len() == 1,
        p.fns@[0].blocks@.len() == 2,
        p.fns@[0].blocks@[0].stmts@.len() == 0,
        p.fns@[0].blocks@[0].term matches Term::Assert(c, exp, b) && c == Operand::Const(IntTy::Bool, 1) && !exp && b == 1,
        p.fns@[0].blocks@[1].stmts@.len() == 0,
        p.fns@[0].blocks@[1].term == Term::Return,
    ensures run_fn(p, 0, fr1(Val::Unit), 3) is None,
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr1(Val::Unit)) == (fr1(Val::Unit), e)) by { reveal(exec_stmts); }
    assert(exec_stmts(p.fns@[0].blocks@[1].stmts@, 0, fr1(Val::Unit)) == (fr1(Val::Unit), e)) by { reveal(exec_stmts); }
    assert(run_from(p, 0, 1, fr1(Val::Unit), 2) == Some((fr1(Val::Unit), e, 1nat))) by { reveal(run_from); }
    assert(run_from(p, 0, 0, fr1(Val::Unit), 3) is None) by { reveal(run_from); }
}

/// `_0 = _1[_2]` with `_2 = 1` reads 20 and emits `Idx(1)`.
pub proof fn sanity_index_emits_idx(p: Program)
    requires
        p.fns@.len() == 1,
        p.fns@[0].blocks@.len() == 1,
        p.fns@[0].blocks@[0].stmts@.len() == 1,
        p.fns@[0].blocks@[0].stmts@[0] matches Stmt::Assign(d, Rvalue::Use(Operand::Copy(src)))
            && local(d, 0) && src.local == 1 && src.proj@ == seq![Proj::Index(2)],
        p.fns@[0].blocks@[0].term == Term::Return,
    ensures ({
        let a = Val::Arr(seq![Val::Int(10), Val::Int(20), Val::Int(30)]);
        run_fn(p, 0, mk_frame(seq![Val::Unit, a, Val::Int(1)], seq![]), 1)
            == Some((mk_frame(seq![Val::Int(20), a, Val::Int(1)], seq![]), seq![Event::Idx(1)], 2nat))
    }),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    let a = Val::Arr(seq![Val::Int(10), Val::Int(20), Val::Int(30)]);
    let fr = mk_frame(seq![Val::Unit, a, Val::Int(1)], seq![]);
    let f1 = mk_frame(seq![Val::Int(20), a, Val::Int(1)], seq![]);
    let ss = p.fns@[0].blocks@[0].stmts@;
    assert(exec_stmts(ss, 0, fr) == (f1, seq![Event::Idx(1)])) by {
        reveal_with_fuel(exec_stmts, 2);
        lemma_index_stmt(ss[0]);
        assert(seq![Event::Idx(1)] + e =~= seq![Event::Idx(1)]);
    }
    assert(run_from(p, 0, 0, fr, 1) == Some((f1, seq![Event::Idx(1)], 2nat))) by { reveal(run_from); }
}

/// `sanity_index_emits_idx`'s statement: `_1[_2]` reads 20 into `_0` and emits `Idx(1)`.
proof fn lemma_index_stmt(s: Stmt)
    requires
        s matches Stmt::Assign(d, Rvalue::Use(Operand::Copy(src))) && local(d, 0) && src.local == 1 && src.proj@ == seq![Proj::Index(2)],
    ensures ({
        let a = Val::Arr(seq![Val::Int(10), Val::Int(20), Val::Int(30)]);
        exec_stmt(mk_frame(seq![Val::Unit, a, Val::Int(1)], seq![]), s) == (mk_frame(seq![Val::Int(20), a, Val::Int(1)], seq![]), seq![Event::Idx(1)])
    }),
{
    let e = Seq::<Event>::empty();
    let a = Val::Arr(seq![Val::Int(10), Val::Int(20), Val::Int(30)]);
    let fr = mk_frame(seq![Val::Unit, a, Val::Int(1)], seq![]);
    let f1 = mk_frame(seq![Val::Int(20), a, Val::Int(1)], seq![]);
    if let Stmt::Assign(d, Rvalue::Use(Operand::Copy(src))) = s {
        let ps = src.proj@;
        let l1 = Loc { root: Root::Local(1), path: seq![PE::Index(1)] };
        assert(step(fr, Cur::L(local_loc(1)), ps[0]) == (Cur::L(l1), seq![Event::Idx(1)]));
        assert(walk(fr, ps, 1, Cur::L(l1)) == (Cur::L(l1), e));
        assert(walk(fr, ps, 0, Cur::L(local_loc(1))) == (Cur::L(l1), seq![Event::Idx(1)]));
        assert(read_at(get(a, PE::Index(1)), l1.path.drop_first()) == Val::Int(20));
        assert(read_place(fr, src) == (Val::Int(20), seq![Event::Idx(1)]));
        assert(walk(fr, d.proj@, 0, Cur::L(local_loc(0))) == (Cur::L(local_loc(0)), e));
    }
    assert(exec_stmt(fr, s).0.locals =~= f1.locals);
    assert(exec_stmt(fr, s).1 =~= seq![Event::Idx(1)]);
}

/// `_0 = Bin(op, U32, _1, _2); return`
pub open spec fn bin_prog(p: Program, op: BinOp) -> bool {
    &&& p.fns@.len() == 1
    &&& p.fns@[0].blocks@.len() == 1
    &&& p.fns@[0].blocks@[0].stmts@.len() == 1
    &&& p.fns@[0].blocks@[0].stmts@[0] matches Stmt::Assign(d, Rvalue::Bin(o, IntTy::U32, Operand::Copy(a), Operand::Copy(b)))
            && o == op && local(d, 0) && local(a, 1) && local(b, 2)
    &&& p.fns@[0].blocks@[0].term == Term::Return
}

pub open spec fn fr3(a: Val, b: Val, c: Val) -> Frame { mk_frame(seq![a, b, c], seq![]) }

/// `_0 = _1 / _2` with 7 and 2 emits `DivOps(7, 2)`; the quotient stays symbolic.
pub proof fn sanity_div_emits_operands(p: Program)
    requires bin_prog(p, BinOp::Div),
    ensures
        run_fn(p, 0, fr3(Val::Unit, Val::Int(7), Val::Int(2)), 1)
            == Some((fr3(Val::Int(binop(BinOp::Div, IntTy::U32, 7, 2)), Val::Int(7), Val::Int(2)), seq![Event::DivOps(7, 2)], 2nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let fr = fr3(Val::Unit, Val::Int(7), Val::Int(2));
    let f1 = fr3(Val::Int(binop(BinOp::Div, IntTy::U32, 7, 2)), Val::Int(7), Val::Int(2));
    let ss = p.fns@[0].blocks@[0].stmts@;
    div_stmt(ss[0]);
    assert(exec_stmts(ss, 0, fr) == (f1, seq![Event::DivOps(7, 2)])) by {
        reveal_with_fuel(exec_stmts, 2);
        assert(seq![Event::DivOps(7, 2)] + Seq::<Event>::empty() =~= seq![Event::DivOps(7, 2)]);
    }
    assert(run_from(p, 0, 0, fr, 1) == Some((f1, seq![Event::DivOps(7, 2)], 2nat))) by { reveal(run_from); }
}

/// `sanity_div_emits_operands`'s statement.
proof fn div_stmt(s: Stmt)
    requires s matches Stmt::Assign(d, Rvalue::Bin(o, IntTy::U32, Operand::Copy(a), Operand::Copy(b)))
        && o == BinOp::Div && local(d, 0) && local(a, 1) && local(b, 2),
    ensures exec_stmt(fr3(Val::Unit, Val::Int(7), Val::Int(2)), s)
        == (fr3(Val::Int(binop(BinOp::Div, IntTy::U32, 7, 2)), Val::Int(7), Val::Int(2)), seq![Event::DivOps(7, 2)]),
{
    let fr = fr3(Val::Unit, Val::Int(7), Val::Int(2));
    let f1 = fr3(Val::Int(binop(BinOp::Div, IntTy::U32, 7, 2)), Val::Int(7), Val::Int(2));
    assert(exec_stmt(fr, s).0.locals =~= f1.locals);
    assert(exec_stmt(fr, s).1 =~= seq![Event::DivOps(7, 2)]);
}

/// `_0 = _1 << _2` with 1 and 3 emits `Shamt(3)`; the result stays symbolic.
pub proof fn sanity_shift_emits_amount(p: Program)
    requires bin_prog(p, BinOp::Shl),
    ensures
        run_fn(p, 0, fr3(Val::Unit, Val::Int(1), Val::Int(3)), 1)
            == Some((fr3(Val::Int(binop(BinOp::Shl, IntTy::U32, 1, 3)), Val::Int(1), Val::Int(3)), seq![Event::Shamt(3)], 2nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let fr = fr3(Val::Unit, Val::Int(1), Val::Int(3));
    let f1 = fr3(Val::Int(binop(BinOp::Shl, IntTy::U32, 1, 3)), Val::Int(1), Val::Int(3));
    let ss = p.fns@[0].blocks@[0].stmts@;
    shift_stmt(ss[0]);
    assert(exec_stmts(ss, 0, fr) == (f1, seq![Event::Shamt(3)])) by {
        reveal_with_fuel(exec_stmts, 2);
        assert(seq![Event::Shamt(3)] + Seq::<Event>::empty() =~= seq![Event::Shamt(3)]);
    }
    assert(run_from(p, 0, 0, fr, 1) == Some((f1, seq![Event::Shamt(3)], 2nat))) by { reveal(run_from); }
}

/// `sanity_shift_emits_amount`'s statement.
proof fn shift_stmt(s: Stmt)
    requires s matches Stmt::Assign(d, Rvalue::Bin(o, IntTy::U32, Operand::Copy(a), Operand::Copy(b)))
        && o == BinOp::Shl && local(d, 0) && local(a, 1) && local(b, 2),
    ensures exec_stmt(fr3(Val::Unit, Val::Int(1), Val::Int(3)), s)
        == (fr3(Val::Int(binop(BinOp::Shl, IntTy::U32, 1, 3)), Val::Int(1), Val::Int(3)), seq![Event::Shamt(3)]),
{
    let fr = fr3(Val::Unit, Val::Int(1), Val::Int(3));
    let f1 = fr3(Val::Int(binop(BinOp::Shl, IntTy::U32, 1, 3)), Val::Int(1), Val::Int(3));
    assert(exec_stmt(fr, s).0.locals =~= f1.locals);
    assert(exec_stmt(fr, s).1 =~= seq![Event::Shamt(3)]);
}

/// 2 blocks, 3 statements: 3 statements + 2 terminators = 5 steps.
pub proof fn sanity_steps_count(p: Program)
    requires
        p.fns@.len() == 1,
        p.fns@[0].blocks@.len() == 2,
        p.fns@[0].blocks@[0].stmts@.len() == 2,
        p.fns@[0].blocks@[0].stmts@[0] matches Stmt::Assign(d, Rvalue::Use(Operand::Const(IntTy::U8, 1))) && local(d, 0),
        p.fns@[0].blocks@[0].stmts@[1] matches Stmt::Assign(d, Rvalue::Use(Operand::Const(IntTy::U8, 2))) && local(d, 0),
        p.fns@[0].blocks@[0].term == Term::Goto(1),
        ret_const(p.fns@[0].blocks@[1], 3),
    ensures run_fn(p, 0, fr1(Val::Unit), 2) == Some((fr1(Val::Int(3)), Seq::<Event>::empty(), 5nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    let s0 = p.fns@[0].blocks@[0].stmts@;
    let s1 = p.fns@[0].blocks@[1].stmts@;
    assert(exec_stmts(s0, 0, fr1(Val::Unit)) == (fr1(Val::Int(2)), e)) by {
        reveal_with_fuel(exec_stmts, 3);
        assert(exec_stmt(fr1(Val::Unit), s0[0]).0.locals =~= seq![Val::Int(1)]);
        assert(exec_stmt(fr1(Val::Int(1)), s0[1]).0.locals =~= seq![Val::Int(2)]);
    }
    assert(exec_stmts(s1, 0, fr1(Val::Int(2))) == (fr1(Val::Int(3)), e)) by {
        reveal_with_fuel(exec_stmts, 2);
        assert(exec_stmt(fr1(Val::Int(2)), s1[0]).0.locals =~= seq![Val::Int(3)]);
    }
    assert(run_from(p, 0, 1, fr1(Val::Int(2)), 1) == Some((fr1(Val::Int(3)), e, 2nat))) by { reveal(run_from); }
    assert(e + e =~= e);
    assert(run_from(p, 0, 0, fr1(Val::Unit), 2) == Some((fr1(Val::Int(3)), e, 5nat))) by { reveal(run_from); }
}

pub open spec fn fr4(a: Val, b: Val, c: Val) -> Frame { mk_frame(seq![a, b, c, Val::Unit], seq![]) }

pub open spec fn wb_cf(x: u128) -> Frame { mk_frame(seq![Val::Unit, Val::Mut(slot0())], seq![Val::Int(x)]) }

/// `_2 = &mut _1`
proof fn wb_refmut(st: Stmt)
    requires st matches Stmt::Assign(d, Rvalue::RefMut(s)) && local(d, 2) && local(s, 1),
    ensures exec_stmt(fr4(Val::Unit, Val::Int(0), Val::Unit), st) == (fr4(Val::Unit, Val::Int(0), Val::Mut(local_loc(1))), Seq::<Event>::empty()),
{
    let e = Seq::<Event>::empty();
    let (fa, fb) = (fr4(Val::Unit, Val::Int(0), Val::Unit), fr4(Val::Unit, Val::Int(0), Val::Mut(local_loc(1))));
    if let Stmt::Assign(d, Rvalue::RefMut(s)) = st {
        assert(place_loc(fa, s) == Some((local_loc(1), e)));
        assert(place_loc(fa, d) == Some((local_loc(2), e)));
    }
    assert(exec_stmt(fa, st).0.locals =~= fb.locals);
    assert(e + e =~= e);
}

/// Caller bb0's statements `_1 = 0; _2 = &mut _1`.
proof fn wb_bb0(s0: Seq<Stmt>)
    requires
        s0.len() == 2,
        s0[0] matches Stmt::Assign(d, Rvalue::Use(Operand::Const(IntTy::U8, 0))) && local(d, 1),
        s0[1] matches Stmt::Assign(d, Rvalue::RefMut(s)) && local(d, 2) && local(s, 1),
    ensures exec_stmts(s0, 0, fr4(Val::Unit, Val::Unit, Val::Unit)) == (fr4(Val::Unit, Val::Int(0), Val::Mut(local_loc(1))), Seq::<Event>::empty()),
{
    let e = Seq::<Event>::empty();
    let (fr, fa, fb) = (fr4(Val::Unit, Val::Unit, Val::Unit), fr4(Val::Unit, Val::Int(0), Val::Unit), fr4(Val::Unit, Val::Int(0), Val::Mut(local_loc(1))));
    assert(exec_stmt(fr, s0[0]).0.locals =~= fa.locals);
    wb_refmut(s0[1]);
    assert(exec_stmts(s0, 2, fb) == (fb, e));
    assert(exec_stmts(s0, 1, fa) == (fb, e));
}

/// Entering the callee with `_2 = Mut(Local(1), [])`, local 1 holding 0.
proof fn wb_enter(p: Program, args: Seq<Operand>)
    requires p.fns@.len() == 2, p.fns@[1].locals@.len() == 2, args.len() == 1, args[0] matches Operand::Copy(a) && local(a, 2),
    ensures call_enter(p, 1, fr4(Val::Unit, Val::Int(0), Val::Mut(local_loc(1))), args) == (wb_cf(0), seq![Some(local_loc(1))], Seq::<Event>::empty()),
{
    let fb = fr4(Val::Unit, Val::Int(0), Val::Mut(local_loc(1)));
    assert(op_vals(fb, args) =~= seq![Val::Mut(local_loc(1))]);
    assert(ops_ev(fb, args.drop_last()) == Seq::<Event>::empty());
    let (c, wb, ae) = call_enter(p, 1, fb, args);
    assert(c.locals =~= wb_cf(0).locals);
    assert(c.slots =~= wb_cf(0).slots);
    assert(wb =~= seq![Some(local_loc(1))]);
    assert(ae =~= Seq::<Event>::empty());
}

/// The callee `*_1 = 7; return` run from `wb_cf(0)`.
proof fn wb_callee(p: Program)
    requires
        p.fns@.len() == 2,
        p.fns@[1].blocks@.len() == 1,
        p.fns@[1].blocks@[0].stmts@.len() == 1,
        p.fns@[1].blocks@[0].stmts@[0] matches Stmt::Assign(d, Rvalue::Use(Operand::Const(IntTy::U8, 7)))
            && d.local == 1 && d.proj@ == seq![Proj::Deref],
        p.fns@[1].blocks@[0].term == Term::Return,
    ensures run_from(p, 1, 0, wb_cf(0), 1) == Some((wb_cf(7), Seq::<Event>::empty(), 2nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_stmt);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    let cs = p.fns@[1].blocks@[0].stmts@;
    assert(exec_stmt(wb_cf(0), cs[0]) == (wb_cf(7), e)) by {
        reveal(exec_stmt);
        if let Stmt::Assign(d, _) = cs[0] {
            assert(walk(wb_cf(0), d.proj@, 1, Cur::L(slot0())) == (Cur::L(slot0()), e));
            assert(place_loc(wb_cf(0), d) == Some((slot0(), e)));
        }
        assert(exec_stmt(wb_cf(0), cs[0]).0.slots =~= wb_cf(7).slots);
        assert(e + e =~= e);
    }
    assert(exec_stmts(cs, 0, wb_cf(0)) == (wb_cf(7), e)) by {
        reveal_with_fuel(exec_stmts, 2);
        assert(e + e =~= e);
    }
    assert(run_from(p, 1, 0, wb_cf(0), 1) == Some((wb_cf(7), e, 2nat))) by { reveal(run_from); }
}

/// Caller bb1's `_0 = _1` after the write-back.
proof fn wb_bb1_stmt(st: Stmt)
    requires st matches Stmt::Assign(d, Rvalue::Use(Operand::Copy(s))) && local(d, 0) && local(s, 1),
    ensures exec_stmt(fr4(Val::Unit, Val::Int(7), Val::Mut(local_loc(1))), st)
        == (fr4(Val::Int(7), Val::Int(7), Val::Mut(local_loc(1))), Seq::<Event>::empty()),
{
    let e = Seq::<Event>::empty();
    let (fc, fd) = (fr4(Val::Unit, Val::Int(7), Val::Mut(local_loc(1))), fr4(Val::Int(7), Val::Int(7), Val::Mut(local_loc(1))));
    assert(exec_stmt(fc, st).0.locals =~= fd.locals);
    assert(e + e =~= e);
}

/// Caller bb1 `_0 = _1; return` after the write-back.
proof fn wb_bb1(p: Program)
    requires
        p.fns@.len() == 2,
        p.fns@[0].blocks@.len() == 2,
        p.fns@[0].blocks@[1].stmts@.len() == 1,
        p.fns@[0].blocks@[1].stmts@[0] matches Stmt::Assign(d, Rvalue::Use(Operand::Copy(s))) && local(d, 0) && local(s, 1),
        p.fns@[0].blocks@[1].term == Term::Return,
    ensures run_from(p, 0, 1, fr4(Val::Unit, Val::Int(7), Val::Mut(local_loc(1))), 1)
        == Some((fr4(Val::Int(7), Val::Int(7), Val::Mut(local_loc(1))), Seq::<Event>::empty(), 2nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_stmt);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    let (fc, fd) = (fr4(Val::Unit, Val::Int(7), Val::Mut(local_loc(1))), fr4(Val::Int(7), Val::Int(7), Val::Mut(local_loc(1))));
    let s1 = p.fns@[0].blocks@[1].stmts@;
    wb_bb1_stmt(s1[0]);
    assert(exec_stmts(s1, 0, fc) == (fd, e)) by {
        reveal_with_fuel(exec_stmts, 2);
        assert(e + e =~= e);
    }
    assert(run_from(p, 0, 1, fc, 1) == Some((fd, e, 2nat))) by { reveal(run_from); }
}

/// Leaving the callee: slot 0 (7) written back to `_1`, `_3 := ()`.
proof fn wb_leave(dst: Place)
    requires local(dst, 3),
    ensures call_leave(fr4(Val::Unit, Val::Int(0), Val::Mut(local_loc(1))), wb_cf(7), seq![Some(local_loc(1))], dst)
        == (fr4(Val::Unit, Val::Int(7), Val::Mut(local_loc(1))), Seq::<Event>::empty()),
{
    let (fb, fc) = (fr4(Val::Unit, Val::Int(0), Val::Mut(local_loc(1))), fr4(Val::Unit, Val::Int(7), Val::Mut(local_loc(1))));
    let wb = seq![Some(local_loc(1))];
    assert(write_back(fb, wb_cf(7).slots, wb.drop_last()) == fb);
    assert(write_back(fb, wb_cf(7).slots, wb).locals =~= fc.locals);
    assert(call_leave(fb, wb_cf(7), wb, dst).0.locals =~= fc.locals);
}

/// Caller fn 0: `_1 = 0; _2 = &mut _1; _3 = f1(_2) -> bb1`, `bb1: _0 = _1; return`.
/// Callee fn 1 (one `&mut u8` parameter): `*_1 = 7; return`. The caller sees 7.
pub proof fn sanity_mut_arg_written_back(p: Program)
    requires
        p.fns@.len() == 2,
        p.fns@[0].blocks@.len() == 2,
        p.fns@[0].blocks@[0].stmts@.len() == 2,
        p.fns@[0].blocks@[0].stmts@[0] matches Stmt::Assign(d, Rvalue::Use(Operand::Const(IntTy::U8, 0))) && local(d, 1),
        p.fns@[0].blocks@[0].stmts@[1] matches Stmt::Assign(d, Rvalue::RefMut(s)) && local(d, 2) && local(s, 1),
        p.fns@[0].blocks@[0].term matches Term::Call(Callee::Fn(1), args, d, 1)
            && args@.len() == 1 && local(d, 3) && (args@[0] matches Operand::Copy(a) && local(a, 2)),
        p.fns@[0].blocks@[1].stmts@.len() == 1,
        p.fns@[0].blocks@[1].stmts@[0] matches Stmt::Assign(d, Rvalue::Use(Operand::Copy(s))) && local(d, 0) && local(s, 1),
        p.fns@[0].blocks@[1].term == Term::Return,
        p.fns@[1].locals@.len() == 2,
        p.fns@[1].blocks@.len() == 1,
        p.fns@[1].blocks@[0].stmts@.len() == 1,
        p.fns@[1].blocks@[0].stmts@[0] matches Stmt::Assign(d, Rvalue::Use(Operand::Const(IntTy::U8, 7)))
            && d.local == 1 && d.proj@ == seq![Proj::Deref],
        p.fns@[1].blocks@[0].term == Term::Return,
        p.fns@[1].mark is Plain,
    ensures
        run_fn(p, 0, fr4(Val::Unit, Val::Unit, Val::Unit), 2)
            == Some((fr4(Val::Int(7), Val::Int(7), Val::Mut(local_loc(1))), Seq::<Event>::empty(), 7nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_stmt);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    hide(call_ev);
    let e = Seq::<Event>::empty();
    let m1 = Val::Mut(local_loc(1));
    let (fr, fb, fc) = (fr4(Val::Unit, Val::Unit, Val::Unit), fr4(Val::Unit, Val::Int(0), m1), fr4(Val::Unit, Val::Int(7), m1));
    wb_bb0(p.fns@[0].blocks@[0].stmts@);
    wb_callee(p);
    wb_bb1(p);
    if let Term::Call(_, args, dst, _) = p.fns@[0].blocks@[0].term {
        assert(call_ev(p, 1, fb, args@) == e) by { lemma_call_ev(p, 1, fb, args@); }
        wb_enter(p, args@);
        wb_leave(dst);
    }
    assert(e + e + e + e + e + e =~= e);
    assert(run_from(p, 0, 0, fr, 2) == Some((fr4(Val::Int(7), Val::Int(7), m1), e, 7nat))) by { reveal(run_from); }
}

pub open spec fn arr3() -> Val { Val::Arr(seq![Val::Int(1), Val::Int(2), Val::Int(3)]) }

/// `_2 = &_1`
proof fn shr_ref(st: Stmt)
    requires st matches Stmt::Assign(d, Rvalue::RefShr(s)) && local(d, 2) && local(s, 1),
    ensures exec_stmt(fr3(Val::Unit, arr3(), Val::Unit), st) == (fr3(Val::Unit, arr3(), Val::Shr(Box::new(arr3()))), Seq::<Event>::empty()),
{
    let e = Seq::<Event>::empty();
    let a = arr3();
    let fr = fr3(Val::Unit, a, Val::Unit);
    if let Stmt::Assign(d, Rvalue::RefShr(s)) = st {
        assert(read_place(fr, s) == (a, e));
        assert(place_loc(fr, d) == Some((local_loc(2), e)));
    }
    assert(exec_stmt(fr, st).0.locals =~= fr3(Val::Unit, a, Val::Shr(Box::new(a))).locals);
    assert(e + e =~= e);
}

/// `_0 = Len(*_2)` with `_2 = Shr(arr3)`.
proof fn shr_len(st: Stmt)
    requires st matches Stmt::Assign(d, Rvalue::Len(s)) && local(d, 0) && s.local == 2 && s.proj@ == seq![Proj::Deref],
    ensures exec_stmt(fr3(Val::Unit, arr3(), Val::Shr(Box::new(arr3()))), st)
        == (fr3(Val::Int(3), arr3(), Val::Shr(Box::new(arr3()))), Seq::<Event>::empty()),
{
    let e = Seq::<Event>::empty();
    let a = arr3();
    let fb = fr3(Val::Unit, a, Val::Shr(Box::new(a)));
    if let Stmt::Assign(d, Rvalue::Len(s)) = st {
        assert(walk(fb, s.proj@, 1, Cur::V(a)) == (Cur::V(a), e));
        assert(read_place(fb, s) == (a, e));
        assert(place_loc(fb, d) == Some((local_loc(0), e)));
    }
    assert(exec_stmt(fb, st).0.locals =~= fr3(Val::Int(3), a, Val::Shr(Box::new(a))).locals);
    assert(e + e =~= e);
}

/// `_2 = &_1; _0 = Len(*_2); return`: the snapshot has the array's length.
pub proof fn sanity_shr_snapshot(p: Program)
    requires
        p.fns@.len() == 1,
        p.fns@[0].blocks@.len() == 1,
        p.fns@[0].blocks@[0].stmts@.len() == 2,
        p.fns@[0].blocks@[0].stmts@[0] matches Stmt::Assign(d, Rvalue::RefShr(s)) && local(d, 2) && local(s, 1),
        p.fns@[0].blocks@[0].stmts@[1] matches Stmt::Assign(d, Rvalue::Len(s)) && local(d, 0) && s.local == 2
            && s.proj@ == seq![Proj::Deref],
        p.fns@[0].blocks@[0].term == Term::Return,
    ensures ({
        let a = arr3();
        run_fn(p, 0, fr3(Val::Unit, a, Val::Unit), 1)
            == Some((fr3(Val::Int(3), a, Val::Shr(Box::new(a))), Seq::<Event>::empty(), 3nat))
    }),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_stmt);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    let a = arr3();
    let (fr, fb, fc) = (fr3(Val::Unit, a, Val::Unit), fr3(Val::Unit, a, Val::Shr(Box::new(a))), fr3(Val::Int(3), a, Val::Shr(Box::new(a))));
    let ss = p.fns@[0].blocks@[0].stmts@;
    shr_ref(ss[0]);
    shr_len(ss[1]);
    assert(exec_stmts(ss, 0, fr) == (fc, e)) by {
        reveal_with_fuel(exec_stmts, 3);
        assert(e + e =~= e);
    }
    assert(run_from(p, 0, 0, fr, 1) == Some((fc, e, 3nat))) by { reveal(run_from); }
}

/// Operands whose own events are all empty have empty `ops_ev`.
proof fn ops_ev_empty(fr: Frame, ops: Seq<Operand>)
    requires forall|j: int| 0 <= j < ops.len() ==> (#[trigger] eval_op(fr, ops[j])).1 == Seq::<Event>::empty(),
    ensures ops_ev(fr, ops) == Seq::<Event>::empty(),
    decreases ops.len(),
{
    if ops.len() > 0 {
        let d = ops.drop_last();
        assert forall|j: int| 0 <= j < d.len() implies (#[trigger] eval_op(fr, d[j])).1 == Seq::<Event>::empty() by {
            assert(d[j] == ops[j]);
        }
        ops_ev_empty(fr, d);
        assert(eval_op(fr, ops[ops.len() - 1]).1 == Seq::<Event>::empty());
        assert(Seq::<Event>::empty() + Seq::<Event>::empty() =~= Seq::<Event>::empty());
    }
}

/// `bb0: _0 = k(args) -> bb1`, `bb1: return`.
pub open spec fn intr_prog(p: Program, k: Intrinsic) -> bool {
    &&& p.fns@.len() == 1
    &&& p.fns@[0].blocks@.len() == 2
    &&& p.fns@[0].blocks@[0].stmts@.len() == 0
    &&& p.fns@[0].blocks@[0].term matches Term::Call(Callee::Intr(k2), _, d, 1) && k2 == k && local(d, 0)
    &&& p.fns@[0].blocks@[1].stmts@.len() == 0
    &&& p.fns@[0].blocks@[1].term == Term::Return
}

pub open spec fn intr_args(p: Program) -> Seq<Operand> { p.fns@[0].blocks@[0].term->Call_1@ }

pub open spec fn fr2(a: Val, b: Val, slots: Seq<Val>) -> Frame { mk_frame(seq![a, b], slots) }

/// `run_fn` of an `intr_prog` whose intrinsic step gives `(f2, ev, 0)`: both blocks are statement-free.
proof fn intr_run(p: Program, k: Intrinsic, fr: Frame, f2: Frame, ev: Seq<Event>)
    requires
        intr_prog(p, k),
        exec_intr(k, fr, intr_args(p), p.fns@[0].blocks@[0].term->Call_2) == Some((f2, ev, 0nat)),
    ensures run_fn(p, 0, fr, 2) == Some((f2, ev, 2nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr) == (fr, e)) by { reveal(exec_stmts); }
    assert(exec_stmts(p.fns@[0].blocks@[1].stmts@, 0, f2) == (f2, e)) by { reveal(exec_stmts); }
    assert(run_from(p, 0, 1, f2, 1) == Some((f2, e, 1nat))) by { reveal(run_from); }
    assert(e + ev + e =~= ev);
    assert(run_from(p, 0, 0, fr, 2) == Some((f2, ev, 2nat))) by { reveal(run_from); }
}

/// The intrinsic step of `sanity_push_appends`.
proof fn push_intr(fr: Frame, args: Seq<Operand>, dst: Place)
    requires
        fr == fr2(Val::Unit, Val::Mut(slot0()), seq![Val::Arr(seq![Val::Int(1)])]),
        local(dst, 0),
        args.len() == 2,
        args[0] matches Operand::Copy(a) && local(a, 1),
        args[1] == Operand::Const(IntTy::U8, 9),
    ensures
        exec_intr(Intrinsic::VecPush, fr, args, dst)
            == Some((fr2(Val::Unit, Val::Mut(slot0()), seq![Val::Arr(seq![Val::Int(1), Val::Int(9)])]), Seq::<Event>::empty(), 0nat)),
{
    lemma_eff_push(fr, op_vals(fr, args));
    let e = Seq::<Event>::empty();
    let f2 = fr2(Val::Unit, Val::Mut(slot0()), seq![Val::Arr(seq![Val::Int(1), Val::Int(9)])]);
    if let Operand::Copy(a) = args[0] { assert(read_place(fr, a).1 == e); }
    assert(eval_op(fr, args[0]).1 == e);
    assert(eval_op(fr, args[1]).1 == e);
    ops_ev_empty(fr, args);
    assert(op_vals(fr, args) =~= seq![Val::Mut(slot0()), Val::Int(9)]);
    assert(seq![Val::Int(1)] + seq![Val::Int(9)] =~= seq![Val::Int(1), Val::Int(9)]);
    assert(write_loc(fr, slot0(), Val::Arr(seq![Val::Int(1), Val::Int(9)])).slots =~= f2.slots);
    assert(grow(fr, Val::Mut(slot0()), seq![Val::Int(9)]) == Some(f2));
    assert(assign(f2, dst, Val::Unit).0.locals =~= f2.locals);
    assert(e + e + e =~= e);
}

/// `_0 = Vec::push(_1, const 9_u8)` with `_1 = Mut(Slot(0), [])` and slot 0 = `[1]`.
pub proof fn sanity_push_appends(p: Program)
    requires
        intr_prog(p, Intrinsic::VecPush),
        intr_args(p).len() == 2,
        intr_args(p)[0] matches Operand::Copy(a) && local(a, 1),
        intr_args(p)[1] == Operand::Const(IntTy::U8, 9),
    ensures
        run_fn(p, 0, fr2(Val::Unit, Val::Mut(slot0()), seq![Val::Arr(seq![Val::Int(1)])]), 2)
            == Some((fr2(Val::Unit, Val::Mut(slot0()), seq![Val::Arr(seq![Val::Int(1), Val::Int(9)])]), Seq::<Event>::empty(), 2nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let fr = fr2(Val::Unit, Val::Mut(slot0()), seq![Val::Arr(seq![Val::Int(1)])]);
    let f2 = fr2(Val::Unit, Val::Mut(slot0()), seq![Val::Arr(seq![Val::Int(1), Val::Int(9)])]);
    push_intr(fr, intr_args(p), p.fns@[0].blocks@[0].term->Call_2);
    intr_run(p, Intrinsic::VecPush, fr, f2, Seq::<Event>::empty());
}

/// A push onto an `Arr` of length usize::MAX gives `None` (Rust: capacity overflow).
pub proof fn sanity_push_overflow_is_none(p: Program)
    requires
        intr_prog(p, Intrinsic::VecPush),
        intr_args(p).len() == 2,
        intr_args(p)[0] matches Operand::Copy(a) && local(a, 1),
        intr_args(p)[1] == Operand::Const(IntTy::U8, 9),
    ensures run_fn(p, 0, fr2(Val::Unit, Val::Mut(slot0()), seq![Val::Arr(Seq::new(USIZE_MAX, |i: int| Val::Unit))]), 2) is None,
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let fr = fr2(Val::Unit, Val::Mut(slot0()), seq![Val::Arr(Seq::new(USIZE_MAX, |i: int| Val::Unit))]);
    let args = intr_args(p);
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr) == (fr, Seq::<Event>::empty())) by { reveal(exec_stmts); }
    if let Term::Call(_, _, dst, _) = p.fns@[0].blocks@[0].term {
        assert(exec_intr(Intrinsic::VecPush, fr, args, dst) is None) by {
            reveal(exec_intr); lemma_eff_push(fr, op_vals(fr, args));
            assert(op_vals(fr, args) =~= seq![Val::Mut(slot0()), Val::Int(9)]);
            assert(grow(fr, Val::Mut(slot0()), seq![Val::Int(9)]) is None);
        }
    }
    assert(run_from(p, 0, 0, fr, 2) is None) by { reveal(run_from); }
}

/// The intrinsic step of `sanity_declassify_event`.
#[verifier::spinoff_prover]
proof fn declassify_intr(fr: Frame, args: Seq<Operand>, dst: Place)
    requires
        fr == fr2(Val::Unit, Val::Int(42), seq![]),
        local(dst, 0),
        args.len() == 1,
        args[0] matches Operand::Copy(a) && local(a, 1),
    ensures
        exec_intr(Intrinsic::Declassify, fr, args, dst)
            == Some((fr2(Val::Int(42), Val::Int(42), seq![]), seq![Event::Declass(Val::Int(42))], 0nat)),
{
    lemma_eff_declassify(fr, op_vals(fr, args));
    let e = Seq::<Event>::empty();
    let ev = seq![Event::Declass(Val::Int(42))];
    let f2 = fr2(Val::Int(42), Val::Int(42), seq![]);
    if let Operand::Copy(a) = args[0] { assert(read_place(fr, a) == (Val::Int(42), e)); }
    assert(eval_op(fr, args[0]).1 == e);
    ops_ev_empty(fr, args);
    assert(op_vals(fr, args) =~= seq![Val::Int(42)]);
    assert(assign(fr, dst, Val::Int(42)).0.locals =~= f2.locals);
    assert(e + ev + e =~= ev);
}

/// `_0 = declassify(_1)` with 42 emits `Declass(42)`.
pub proof fn sanity_declassify_event(p: Program)
    requires
        intr_prog(p, Intrinsic::Declassify),
        intr_args(p).len() == 1,
        intr_args(p)[0] matches Operand::Copy(a) && local(a, 1),
    ensures
        run_fn(p, 0, fr2(Val::Unit, Val::Int(42), seq![]), 2)
            == Some((fr2(Val::Int(42), Val::Int(42), seq![]), seq![Event::Declass(Val::Int(42))], 2nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let fr = fr2(Val::Unit, Val::Int(42), seq![]);
    let f2 = fr2(Val::Int(42), Val::Int(42), seq![]);
    declassify_intr(fr, intr_args(p), p.fns@[0].blocks@[0].term->Call_2);
    intr_run(p, Intrinsic::Declassify, fr, f2, seq![Event::Declass(Val::Int(42))]);
}

/// The intrinsic step of `sanity_subrange_clamps`.
proof fn subrange_intr(fr: Frame, args: Seq<Operand>, dst: Place)
    requires
        fr == fr2(Val::Unit, Val::Shr(Box::new(Val::Arr(seq![Val::Int(1), Val::Int(2), Val::Int(3)]))), seq![]),
        local(dst, 0),
        args.len() == 3,
        args[0] matches Operand::Copy(a) && local(a, 1),
        args[1] == Operand::Const(IntTy::Usize, 1),
        args[2] == Operand::Const(IntTy::Usize, 10),
    ensures ({
        let r = Val::Shr(Box::new(Val::Arr(seq![Val::Int(1), Val::Int(2), Val::Int(3)])));
        let d = Val::Shr(Box::new(Val::Arr(seq![Val::Int(2), Val::Int(3)])));
        exec_intr(Intrinsic::SliceSubrange, fr, args, dst) == Some((fr2(d, r, seq![]), seq![Event::Range(1, 10)], 0nat))
    }),
{
    lemma_eff_subrange(fr, op_vals(fr, args));
    let e = Seq::<Event>::empty();
    let ev = seq![Event::Range(1, 10)];
    let r = Val::Shr(Box::new(Val::Arr(seq![Val::Int(1), Val::Int(2), Val::Int(3)])));
    let d = Val::Shr(Box::new(Val::Arr(seq![Val::Int(2), Val::Int(3)])));
    let f2 = fr2(d, r, seq![]);
    if let Operand::Copy(a) = args[0] { assert(read_place(fr, a) == (r, e)); }
    assert(eval_op(fr, args[0]).1 == e);
    assert(eval_op(fr, args[1]).1 == e);
    assert(eval_op(fr, args[2]).1 == e);
    ops_ev_empty(fr, args);
    assert(op_vals(fr, args) =~= seq![r, Val::Int(1), Val::Int(10)]);
    assert(seq![Val::Int(1), Val::Int(2), Val::Int(3)].subrange(1, 3) =~= seq![Val::Int(2), Val::Int(3)]);
    assert(assign(fr, dst, d).0.locals =~= f2.locals);
    assert(e + ev + e =~= ev);
}

/// `_0 = slice_subrange(_1, 1, 10)` on a 3-element slice clamps `hi` to 3: `dst = &[2, 3]`,
/// so `len(dst) <= len(r)`; the event keeps the raw bounds.
#[verifier::spinoff_prover]
pub proof fn sanity_subrange_clamps(p: Program)
    requires
        intr_prog(p, Intrinsic::SliceSubrange),
        intr_args(p).len() == 3,
        intr_args(p)[0] matches Operand::Copy(a) && local(a, 1),
        intr_args(p)[1] == Operand::Const(IntTy::Usize, 1),
        intr_args(p)[2] == Operand::Const(IntTy::Usize, 10),
    ensures ({
        let r = Val::Shr(Box::new(Val::Arr(seq![Val::Int(1), Val::Int(2), Val::Int(3)])));
        let d = Val::Shr(Box::new(Val::Arr(seq![Val::Int(2), Val::Int(3)])));
        run_fn(p, 0, fr2(Val::Unit, r, seq![]), 2) == Some((fr2(d, r, seq![]), seq![Event::Range(1, 10)], 2nat))
    }),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let r = Val::Shr(Box::new(Val::Arr(seq![Val::Int(1), Val::Int(2), Val::Int(3)])));
    let d = Val::Shr(Box::new(Val::Arr(seq![Val::Int(2), Val::Int(3)])));
    let fr = fr2(Val::Unit, r, seq![]);
    subrange_intr(fr, intr_args(p), p.fns@[0].blocks@[0].term->Call_2);
    intr_run(p, Intrinsic::SliceSubrange, fr, fr2(d, r, seq![]), seq![Event::Range(1, 10)]);
}

/// `ops_ev` of one operand.
proof fn ops_ev_1(fr: Frame, ops: Seq<Operand>)
    requires ops.len() == 1,
    ensures ops_ev(fr, ops) == eval_op(fr, ops[0]).1,
{
    assert(ops.drop_last().len() == 0);
    assert(ops_ev(fr, ops.drop_last()) == Seq::<Event>::empty());
    assert(Seq::<Event>::empty() + eval_op(fr, ops[0]).1 =~= eval_op(fr, ops[0]).1);
}

/// `ops_ev` of three operands, left to right.
proof fn ops_ev_3(fr: Frame, ops: Seq<Operand>)
    requires ops.len() == 3,
    ensures ops_ev(fr, ops) == eval_op(fr, ops[0]).1 + eval_op(fr, ops[1]).1 + eval_op(fr, ops[2]).1,
{
    let d1 = ops.drop_last();
    let d2 = d1.drop_last();
    ops_ev_1(fr, d2);
    assert(d2[0] == ops[0]);
    assert(d1[1] == ops[1]);
    assert(ops_ev(fr, d1) == ops_ev(fr, d2) + eval_op(fr, ops[1]).1);
}

/// `_x[_y]` with `_x = Arr(s)` and `_y = i < len(s)` reads `s[i]` and emits `Idx(i)`.
proof fn idx_read(fr: Frame, pl: Place, x: usize, y: usize, s: Seq<Val>, i: u128)
    requires
        pl.local == x, pl.proj@ == seq![Proj::Index(y)],
        x < fr.locals.len(), y < fr.locals.len(),
        fr.locals[x as int] == Val::Arr(s), fr.locals[y as int] == Val::Int(i), i < s.len(),
    ensures read_place(fr, pl) == (s[i as int], seq![Event::Idx(i)]),
{
    let e = Seq::<Event>::empty();
    let ps = pl.proj@;
    let l1 = Loc { root: Root::Local(x as nat), path: seq![PE::Index(i as nat)] };
    assert(local_loc(x as nat).path.push(PE::Index(i as nat)) =~= l1.path);
    assert(step(fr, Cur::L(local_loc(x as nat)), ps[0]) == (Cur::L(l1), seq![Event::Idx(i)]));
    assert(walk(fr, ps, 1, Cur::L(l1)) == (Cur::L(l1), e));
    assert(seq![Event::Idx(i)] + e =~= seq![Event::Idx(i)]);
    assert(walk(fr, ps, 0, Cur::L(local_loc(x as nat))) == (Cur::L(l1), seq![Event::Idx(i)]));
    assert(l1.path.drop_first() =~= seq![]);
    assert(l1.path[0] == PE::Index(i as nat));
    assert(get(Val::Arr(s), PE::Index(i as nat)) == s[i as int]);
    assert(read_at(s[i as int], l1.path.drop_first()) == s[i as int]);
    assert(read_loc(fr, l1) == s[i as int]);
}

pub open spec fn arr_10_20_30() -> Val { Val::Arr(seq![Val::Int(10), Val::Int(20), Val::Int(30)]) }

pub open spec fn callee_fr() -> Frame { mk_frame(seq![Val::Unit, Val::Int(20)], seq![Val::Unit]) }

/// Caller: `_3 = f1(_1[_2]) -> bb1`, `bb1: return`, with `_1 = [10, 20, 30]`, `_2 = 1`.
/// Callee: `assert(const 1_bool == true) -> bb1`, `bb1: return`. The caller's trace is the
/// arg's `Idx(1)`, then the callee's `Cond(1)`; steps 1 + 2 + 1.
pub proof fn sanity_call_trace_includes_callee(p: Program)
    requires
        p.fns@.len() == 2,
        p.fns@[0].blocks@.len() == 2,
        p.fns@[0].blocks@[0].stmts@.len() == 0,
        p.fns@[0].blocks@[0].term matches Term::Call(Callee::Fn(1), args, d, 1) && args@.len() == 1 && local(d, 3)
            && (args@[0] matches Operand::Copy(a) && a.local == 1 && a.proj@ == seq![Proj::Index(2)]),
        p.fns@[0].blocks@[1].stmts@.len() == 0,
        p.fns@[0].blocks@[1].term == Term::Return,
        p.fns@[1].locals@.len() == 2,
        p.fns@[1].blocks@.len() == 2,
        p.fns@[1].blocks@[0].stmts@.len() == 0,
        p.fns@[1].blocks@[0].term matches Term::Assert(c, exp, b) && c == Operand::Const(IntTy::Bool, 1) && exp && b == 1,
        p.fns@[1].blocks@[1].stmts@.len() == 0,
        p.fns@[1].blocks@[1].term == Term::Return,
        p.fns@[1].mark is Plain,
    ensures
        run_fn(p, 0, fr4(Val::Unit, arr_10_20_30(), Val::Int(1)), 3)
            == Some((fr4(Val::Unit, arr_10_20_30(), Val::Int(1)), seq![Event::Idx(1), Event::Cond(1)], 4nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    let fr = fr4(Val::Unit, arr_10_20_30(), Val::Int(1));
    let cf = callee_fr();
    let none = seq![Option::<Loc>::None];
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr) == (fr, e)) by { reveal(exec_stmts); }
    assert(exec_stmts(p.fns@[0].blocks@[1].stmts@, 0, fr) == (fr, e)) by { reveal(exec_stmts); }
    assert(exec_stmts(p.fns@[1].blocks@[0].stmts@, 0, cf) == (cf, e)) by { reveal(exec_stmts); }
    assert(exec_stmts(p.fns@[1].blocks@[1].stmts@, 0, cf) == (cf, e)) by { reveal(exec_stmts); }
    assert(run_from(p, 1, 1, cf, 1) == Some((cf, e, 1nat))) by { reveal(run_from); }
    assert(e + e + seq![Event::Cond(1)] + e =~= seq![Event::Cond(1)]);
    assert(run_from(p, 1, 0, cf, 2) == Some((cf, seq![Event::Cond(1)], 2nat))) by { reveal(run_from); }
    assert(run_from(p, 0, 1, fr, 2) == Some((fr, e, 1nat))) by { reveal(run_from); }
    if let Term::Call(_, args, dst, _) = p.fns@[0].blocks@[0].term {
        lemma_call_ev(p, 1, fr, args@);
        assert(call_enter(p, 1, fr, args@) == (cf, none, seq![Event::Idx(1)])) by {
            reveal(call_enter);
            if let Operand::Copy(a) = args@[0] {
                idx_read(fr, a, 1, 2, seq![Val::Int(10), Val::Int(20), Val::Int(30)], 1);
            }
            ops_ev_1(fr, args@);
            assert(op_vals(fr, args@) =~= seq![Val::Int(20)]);
            let (c, wb, ae) = call_enter(p, 1, fr, args@);
            assert(c.locals =~= cf.locals);
            assert(c.slots =~= cf.slots);
            assert(wb =~= none);
        }
        assert(call_leave(fr, cf, none, dst) == (fr, e)) by {
            reveal(call_leave);
            assert(none.drop_last().len() == 0);
            assert(write_back(fr, cf.slots, none.drop_last()) == fr);
            assert(write_back(fr, cf.slots, none) == fr);
            assert(assign(fr, dst, Val::Unit).0.locals =~= fr.locals);
        }
    }
    assert(e + seq![Event::Idx(1)] + e + seq![Event::Cond(1)] + e + e =~= seq![Event::Idx(1), Event::Cond(1)]);
    assert(run_from(p, 0, 0, fr, 3) == Some((fr, seq![Event::Idx(1), Event::Cond(1)], 4nat))) by { reveal(run_from); }
}

/// Caller: `_1 = f1(const (), const 5_u64) -> bb1`, `bb1: return`; callee fn 1, tick-marked: `return`. The call emits
/// `Tick(5)` before the callee's (empty) part; steps 1 + 1 + 1 (Task 16 F1: the tick body runs like any fn's).
pub proof fn sanity_tick_call_emits(p: Program)
    requires
        p.fns@.len() == 2,
        p.fns@[0].blocks@.len() == 2,
        p.fns@[0].blocks@[0].stmts@.len() == 0,
        p.fns@[0].blocks@[0].term matches Term::Call(Callee::Fn(1), args, d, 1)
            && args@ == seq![Operand::Lit(ConstVal::Unit), Operand::Const(IntTy::U64, 5)] && local(d, 1),
        p.fns@[0].blocks@[1].stmts@.len() == 0,
        p.fns@[0].blocks@[1].term == Term::Return,
        p.fns@[1].mark is Tick,
        p.fns@[1].blocks@.len() == 1,
        p.fns@[1].blocks@[0].stmts@.len() == 0,
        p.fns@[1].blocks@[0].term == Term::Return,
    ensures run_fn(p, 0, fr2(Val::Unit, Val::Unit, seq![]), 2) matches Some((_, t, n)) && t == seq![Event::Tick(5)] && n == 3,
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    let fr = fr2(Val::Unit, Val::Unit, seq![]);
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr) == (fr, e)) by { reveal(exec_stmts); }
    if let Term::Call(_, args, dst, _) = p.fns@[0].blocks@[0].term {
        let (cf, wb, ae) = call_enter(p, 1, fr, args@);
        assert(ae == e) by {
            reveal(call_enter);
            reveal_with_fuel(ops_ev, 3);
            assert(args@.drop_last().drop_last() =~= Seq::<Operand>::empty());
            assert(e + e + e =~= e);
        }
        assert(op_vals(fr, args@)[1] == Val::Int(5));
        lemma_call_ev(p, 1, fr, args@);
        assert(call_ev(p, 1, fr, args@) == seq![Event::Tick(5)]);
        assert(exec_stmts(p.fns@[1].blocks@[0].stmts@, 0, cf) == (cf, e)) by { reveal(exec_stmts); }
        assert(run_from(p, 1, 0, cf, 1) == Some((cf, e, 1nat))) by { reveal(run_from); }
        let (f2, de) = call_leave(fr, cf, wb, dst);
        assert(de == e) by { reveal(call_leave); }
        assert(exec_stmts(p.fns@[0].blocks@[1].stmts@, 0, f2) == (f2, e)) by { reveal(exec_stmts); }
        assert(run_from(p, 0, 1, f2, 1) == Some((f2, e, 1nat))) by { reveal(run_from); }
        assert(e + e + seq![Event::Tick(5)] + e + e + e =~= seq![Event::Tick(5)]);
        assert(run_from(p, 0, 0, fr, 2) == Some((f2, seq![Event::Tick(5)], 3nat))) by { reveal(run_from); }
    }
}

pub open spec fn set_fr(x: Val) -> Frame {
    mk_frame(seq![Val::Unit, Val::Mut(slot0()), Val::Arr(seq![Val::Int(1), Val::Int(7)]), Val::Int(0)], seq![Val::Arr(seq![Val::Int(5), x])])
}

/// The arg values, arg events, target write and dst write of `sanity_vec_set_events`.
proof fn vec_set_parts(fr: Frame, args: Seq<Operand>, dst: Place)
    requires
        fr == set_fr(Val::Int(6)),
        local(dst, 0),
        args.len() == 3,
        args[0] matches Operand::Copy(a) && local(a, 1),
        args[1] matches Operand::Copy(a) && a.local == 2 && a.proj@ == seq![Proj::Index(3)],
        args[2] == Operand::Const(IntTy::U8, 9),
    ensures
        op_vals(fr, args) == seq![Val::Mut(slot0()), Val::Int(1), Val::Int(9)],
        ops_ev(fr, args) == seq![Event::Idx(0)],
        write_loc(fr, Loc { root: Root::Slot(0), path: slot0().path.push(PE::Index(1)) }, Val::Int(9)) == set_fr(Val::Int(9)),
        assign(set_fr(Val::Int(9)), dst, Val::Unit) == (set_fr(Val::Int(9)), Seq::<Event>::empty()),
{
    let e = Seq::<Event>::empty();
    let f2 = set_fr(Val::Int(9));
    if let Operand::Copy(a) = args[0] { assert(read_place(fr, a) == (Val::Mut(slot0()), e)); }
    if let Operand::Copy(a) = args[1] { idx_read(fr, a, 2, 3, seq![Val::Int(1), Val::Int(7)], 0); }
    ops_ev_3(fr, args);
    assert(e + seq![Event::Idx(0)] + e =~= seq![Event::Idx(0)]);
    assert(op_vals(fr, args) =~= seq![Val::Mut(slot0()), Val::Int(1), Val::Int(9)]);
    let l = Loc { root: Root::Slot(0), path: seq![PE::Index(1)] };
    assert(slot0().path.push(PE::Index(1)) =~= l.path);
    assert(l.path.drop_first() =~= seq![]);
    assert(seq![Val::Int(5), Val::Int(6)].update(1, Val::Int(9)) =~= seq![Val::Int(5), Val::Int(9)]);
    let t = Val::Arr(seq![Val::Int(5), Val::Int(6)]);
    assert(l.path[0] == PE::Index(1));
    assert(get(t, PE::Index(1)) == Val::Int(6));
    assert(write_at(Val::Int(6), l.path.drop_first(), Val::Int(9)) == Val::Int(9));
    assert(write_at(t, l.path, Val::Int(9)) == Val::Arr(seq![Val::Int(5), Val::Int(9)]));
    assert(write_loc(fr, l, Val::Int(9)).slots =~= f2.slots);
    assert(assign(f2, dst, Val::Unit).0.locals =~= f2.locals);
}

/// `_0 = VecSet(_1, _2[_3], const 9_u8)` with `_1 = Mut(Slot(0), [])`, `_2 = [1, 7]`, `_3 = 0`:
/// sets index 1 of slot 0; the trace is the arg's `Idx(0)`, then the set's `Idx(1)`.
pub proof fn sanity_vec_set_events(p: Program)
    requires
        intr_prog(p, Intrinsic::VecSet),
        intr_args(p).len() == 3,
        intr_args(p)[0] matches Operand::Copy(a) && local(a, 1),
        intr_args(p)[1] matches Operand::Copy(a) && a.local == 2 && a.proj@ == seq![Proj::Index(3)],
        intr_args(p)[2] == Operand::Const(IntTy::U8, 9),
    ensures run_fn(p, 0, set_fr(Val::Int(6)), 2) == Some((set_fr(Val::Int(9)), seq![Event::Idx(0), Event::Idx(1)], 2nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    hide(eval_op);
    hide(op_vals);
    hide(ops_ev);
    let e = Seq::<Event>::empty();
    let ev = seq![Event::Idx(0), Event::Idx(1)];
    let (fr, f2) = (set_fr(Val::Int(6)), set_fr(Val::Int(9)));
    let args = intr_args(p);
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr) == (fr, e)) by { reveal(exec_stmts); }
    assert(exec_stmts(p.fns@[0].blocks@[1].stmts@, 0, f2) == (f2, e)) by { reveal(exec_stmts); }
    if let Term::Call(_, _, dst, _) = p.fns@[0].blocks@[0].term {
        assert(exec_intr(Intrinsic::VecSet, fr, args, dst) == Some((f2, ev, 0nat))) by {
            reveal(exec_intr); lemma_eff_vec_set(fr, op_vals(fr, args));
            vec_set_parts(fr, args, dst);
            assert(seq![Event::Idx(0)] + seq![Event::Idx(1)] + e =~= ev);
        }
    }
    assert(run_from(p, 0, 1, f2, 1) == Some((f2, e, 1nat))) by { reveal(run_from); }
    assert(e + ev + e =~= ev);
    assert(run_from(p, 0, 0, fr, 2) == Some((f2, ev, 2nat))) by { reveal(run_from); }
}

/// `_0 = Vec::with_capacity(const 16_usize)` emits `Alloc(16)`.
pub proof fn sanity_with_capacity_alloc(p: Program)
    requires intr_prog(p, Intrinsic::VecWithCapacity), intr_args(p) == seq![Operand::Const(IntTy::Usize, 16)],
    ensures run_fn(p, 0, fr1(Val::Unit), 2) == Some((fr1(Val::Arr(seq![])), seq![Event::Alloc(16)], 2nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    let ev = seq![Event::Alloc(16)];
    let (fr, f2) = (fr1(Val::Unit), fr1(Val::Arr(seq![])));
    let args = intr_args(p);
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr) == (fr, e)) by { reveal(exec_stmts); }
    assert(exec_stmts(p.fns@[0].blocks@[1].stmts@, 0, f2) == (f2, e)) by { reveal(exec_stmts); }
    if let Term::Call(_, _, dst, _) = p.fns@[0].blocks@[0].term {
        assert(exec_intr(Intrinsic::VecWithCapacity, fr, args, dst) == Some((f2, ev, 0nat))) by {
            reveal(exec_intr); lemma_eff_with_capacity(fr, op_vals(fr, args));
            ops_ev_1(fr, args);
            assert(op_vals(fr, args) =~= seq![Val::Int(16)]);
            assert(assign(fr, dst, Val::Arr(seq![])).0.locals =~= f2.locals);
            assert(e + ev + e =~= ev);
        }
    }
    assert(run_from(p, 0, 1, f2, 1) == Some((f2, e, 1nat))) by { reveal(run_from); }
    assert(e + ev + e =~= ev);
    assert(run_from(p, 0, 0, fr, 2) == Some((f2, ev, 2nat))) by { reveal(run_from); }
}

/// The arg values and events, the value and the dst write of `sanity_from_elem_events`.
proof fn from_elem_parts(fr: Frame, args: Seq<Operand>, dst: Place)
    requires
        fr == fr1(Val::Unit),
        local(dst, 0),
        args == seq![Operand::Const(IntTy::U8, 0), Operand::Const(IntTy::Usize, 3)],
    ensures
        op_vals(fr, args) == seq![Val::Int(0), Val::Int(3)],
        ops_ev(fr, args) == Seq::<Event>::empty(),
        fill(Val::Int(0), 3) == seq![Val::Int(0), Val::Int(0), Val::Int(0)],
        assign(fr, dst, Val::Arr(seq![Val::Int(0), Val::Int(0), Val::Int(0)]))
            == (fr1(Val::Arr(seq![Val::Int(0), Val::Int(0), Val::Int(0)])), Seq::<Event>::empty()),
{
    let e = Seq::<Event>::empty();
    assert(eval_op(fr, args[0]).1 == e);
    assert(eval_op(fr, args[1]).1 == e);
    ops_ev_empty(fr, args);
    assert(op_vals(fr, args) =~= seq![Val::Int(0), Val::Int(3)]);
    assert(fill(Val::Int(0), 3) =~= seq![Val::Int(0), Val::Int(0), Val::Int(0)]);
    let a = Val::Arr(seq![Val::Int(0), Val::Int(0), Val::Int(0)]);
    assert(assign(fr, dst, a).0.locals =~= seq![a]);
}

/// `_0 = vec::from_elem(const 0_u8, const 3_usize)` makes `[0, 0, 0]`, emits `Cond(0)` (the zero test) then
/// `Alloc(3)`, and costs 83 + 3 beyond its terminator.
pub proof fn sanity_from_elem_events(p: Program)
    requires intr_prog(p, Intrinsic::VecFromElem), intr_args(p) == seq![Operand::Const(IntTy::U8, 0), Operand::Const(IntTy::Usize, 3)],
    ensures run_fn(p, 0, fr1(Val::Unit), 2)
        == Some((fr1(Val::Arr(seq![Val::Int(0), Val::Int(0), Val::Int(0)])), seq![Event::Cond(0), Event::Alloc(3)], 88nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    let ev = seq![Event::Cond(0), Event::Alloc(3)];
    let a = Val::Arr(seq![Val::Int(0), Val::Int(0), Val::Int(0)]);
    let (fr, f2) = (fr1(Val::Unit), fr1(a));
    let args = intr_args(p);
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr) == (fr, e)) by { reveal(exec_stmts); }
    assert(exec_stmts(p.fns@[0].blocks@[1].stmts@, 0, f2) == (f2, e)) by { reveal(exec_stmts); }
    if let Term::Call(_, _, dst, _) = p.fns@[0].blocks@[0].term {
        assert(exec_intr(Intrinsic::VecFromElem, fr, args, dst) == Some((f2, ev, 86nat))) by {
            reveal(exec_intr);
            from_elem_parts(fr, args, dst);
            lemma_eff_from_elem(fr, op_vals(fr, args));
            lemma_cost_from_elem(fr, op_vals(fr, args));
            assert(e + ev + e =~= ev);
        }
    }
    assert(run_from(p, 0, 1, f2, 1) == Some((f2, e, 1nat))) by { reveal(run_from); }
    assert(e + ev + e =~= ev);
    assert(run_from(p, 0, 0, fr, 2) == Some((f2, ev, 88nat))) by { reveal(run_from); }
}

pub open spec fn cut_fr(s: Seq<Val>) -> Frame { mk_frame(seq![Val::Unit, Val::Mut(slot0())], seq![Val::Arr(s)]) }

/// The arg values and events, the cut and the dst write of `sanity_truncate_cuts`.
proof fn truncate_parts(fr: Frame, args: Seq<Operand>, dst: Place)
    requires
        fr == cut_fr(seq![Val::Int(5), Val::Int(6)]),
        local(dst, 0),
        args.len() == 2,
        args[0] matches Operand::Copy(a) && local(a, 1),
        args[1] == Operand::Const(IntTy::Usize, 1),
    ensures
        op_vals(fr, args) == seq![Val::Mut(slot0()), Val::Int(1)],
        ops_ev(fr, args) == Seq::<Event>::empty(),
        cut(fr, Val::Mut(slot0()), 1) == cut_fr(seq![Val::Int(5)]),
        elems(fr, Val::Mut(slot0())).len() == 2,
        assign(cut_fr(seq![Val::Int(5)]), dst, Val::Unit) == (cut_fr(seq![Val::Int(5)]), Seq::<Event>::empty()),
{
    let e = Seq::<Event>::empty();
    if let Operand::Copy(a) = args[0] { assert(read_place(fr, a) == (Val::Mut(slot0()), e)); }
    assert(eval_op(fr, args[0]).1 == e);
    assert(eval_op(fr, args[1]).1 == e);
    ops_ev_empty(fr, args);
    assert(op_vals(fr, args) =~= seq![Val::Mut(slot0()), Val::Int(1)]);
    assert(seq![Val::Int(5), Val::Int(6)].take(1) =~= seq![Val::Int(5)]);
    let f2 = cut_fr(seq![Val::Int(5)]);
    assert(write_loc(fr, slot0(), Val::Arr(seq![Val::Int(5)])).slots =~= f2.slots);
    assert(assign(f2, dst, Val::Unit).0.locals =~= f2.locals);
}

/// `_0 = Vec::truncate(_1, const 1_usize)` with `_1 = Mut(Slot(0), [])` and slot 0 `[5, 6]`: slot 0 becomes `[5]`, no
/// event, and the cut costs 15 beyond its terminator.
pub proof fn sanity_truncate_cuts(p: Program)
    requires
        intr_prog(p, Intrinsic::VecTruncate),
        intr_args(p).len() == 2,
        intr_args(p)[0] matches Operand::Copy(a) && local(a, 1),
        intr_args(p)[1] == Operand::Const(IntTy::Usize, 1),
    ensures run_fn(p, 0, cut_fr(seq![Val::Int(5), Val::Int(6)]), 2) == Some((cut_fr(seq![Val::Int(5)]), Seq::<Event>::empty(), 17nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    let (fr, f2) = (cut_fr(seq![Val::Int(5), Val::Int(6)]), cut_fr(seq![Val::Int(5)]));
    let args = intr_args(p);
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr) == (fr, e)) by { reveal(exec_stmts); }
    assert(exec_stmts(p.fns@[0].blocks@[1].stmts@, 0, f2) == (f2, e)) by { reveal(exec_stmts); }
    if let Term::Call(_, _, dst, _) = p.fns@[0].blocks@[0].term {
        assert(exec_intr(Intrinsic::VecTruncate, fr, args, dst) == Some((f2, e, 15nat))) by {
            reveal(exec_intr);
            truncate_parts(fr, args, dst);
            lemma_eff_truncate(fr, op_vals(fr, args));
            lemma_cost_truncate(fr, op_vals(fr, args));
            assert(e + e + e =~= e);
        }
    }
    assert(run_from(p, 0, 1, f2, 1) == Some((f2, e, 1nat))) by { reveal(run_from); }
    assert(e + e + e =~= e);
    assert(run_from(p, 0, 0, fr, 2) == Some((f2, e, 17nat))) by { reveal(run_from); }
}

pub open spec fn r_10_20() -> Val { Val::Shr(Box::new(Val::Arr(seq![Val::Int(10), Val::Int(20)]))) }

/// The arg values and events and the dst write of `sanity_vec_index_idx`.
proof fn vec_index_parts(fr: Frame, args: Seq<Operand>, dst: Place)
    requires
        fr == fr2(Val::Unit, r_10_20(), seq![]),
        local(dst, 0),
        args.len() == 2,
        args[0] matches Operand::Copy(a) && local(a, 1),
        args[1] == Operand::Const(IntTy::Usize, 1),
    ensures
        op_vals(fr, args) == seq![r_10_20(), Val::Int(1)],
        ops_ev(fr, args) == Seq::<Event>::empty(),
        nth(elems(fr, r_10_20()), 1) == Val::Int(20),
        assign(fr, dst, Val::Shr(Box::new(Val::Int(20)))) == (fr2(Val::Shr(Box::new(Val::Int(20))), r_10_20(), seq![]), Seq::<Event>::empty()),
{
    let e = Seq::<Event>::empty();
    if let Operand::Copy(a) = args[0] { assert(read_place(fr, a) == (r_10_20(), e)); }
    assert(eval_op(fr, args[0]).1 == e);
    assert(eval_op(fr, args[1]).1 == e);
    ops_ev_empty(fr, args);
    assert(op_vals(fr, args) =~= seq![r_10_20(), Val::Int(1)]);
    assert(assign(fr, dst, Val::Shr(Box::new(Val::Int(20)))).0.locals =~= fr2(Val::Shr(Box::new(Val::Int(20))), r_10_20(), seq![]).locals);
}

/// `_0 = Index::index(_1, const 1_usize)` on `&[10, 20]` gives `&20` and emits `Idx(1)`.
pub proof fn sanity_vec_index_idx(p: Program)
    requires
        intr_prog(p, Intrinsic::VecIndex),
        intr_args(p).len() == 2,
        intr_args(p)[0] matches Operand::Copy(a) && local(a, 1),
        intr_args(p)[1] == Operand::Const(IntTy::Usize, 1),
    ensures ({
        let r = r_10_20();
        run_fn(p, 0, fr2(Val::Unit, r, seq![]), 2)
            == Some((fr2(Val::Shr(Box::new(Val::Int(20))), r, seq![]), seq![Event::Idx(1)], 2nat))
    }),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    hide(eval_op);
    hide(op_vals);
    hide(ops_ev);
    let e = Seq::<Event>::empty();
    let ev = seq![Event::Idx(1)];
    let r = r_10_20();
    let (fr, f2) = (fr2(Val::Unit, r, seq![]), fr2(Val::Shr(Box::new(Val::Int(20))), r, seq![]));
    let args = intr_args(p);
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr) == (fr, e)) by { reveal(exec_stmts); }
    assert(exec_stmts(p.fns@[0].blocks@[1].stmts@, 0, f2) == (f2, e)) by { reveal(exec_stmts); }
    if let Term::Call(_, _, dst, _) = p.fns@[0].blocks@[0].term {
        assert(exec_intr(Intrinsic::VecIndex, fr, args, dst) == Some((f2, ev, 0nat))) by {
            reveal(exec_intr); lemma_eff_vec_index(fr, op_vals(fr, args));
            vec_index_parts(fr, args, dst);
            assert(e + ev + e =~= ev);
        }
    }
    assert(run_from(p, 0, 1, f2, 1) == Some((f2, e, 1nat))) by { reveal(run_from); }
    assert(e + ev + e =~= ev);
    assert(run_from(p, 0, 0, fr, 2) == Some((f2, ev, 2nat))) by { reveal(run_from); }
}

/// The arg values and events and the dst write of `sanity_wrapping_events`.
proof fn wrapping_parts(fr: Frame, args: Seq<Operand>, dst: Place)
    requires
        fr == fr1(Val::Unit),
        local(dst, 0),
        args == seq![Operand::Const(IntTy::U32, 7), Operand::Const(IntTy::U32, 2)],
    ensures
        op_vals(fr, args) == seq![Val::Int(7), Val::Int(2)],
        ops_ev(fr, args) == Seq::<Event>::empty(),
        assign(fr, dst, Val::Int(binop(BinOp::Div, IntTy::U32, 7, 2)))
            == (fr1(Val::Int(binop(BinOp::Div, IntTy::U32, 7, 2))), Seq::<Event>::empty()),
{
    let e = Seq::<Event>::empty();
    assert(eval_op(fr, args[0]).1 == e);
    assert(eval_op(fr, args[1]).1 == e);
    ops_ev_empty(fr, args);
    assert(op_vals(fr, args) =~= seq![Val::Int(7), Val::Int(2)]);
    assert(assign(fr, dst, Val::Int(binop(BinOp::Div, IntTy::U32, 7, 2))).0.locals =~= seq![Val::Int(binop(BinOp::Div, IntTy::U32, 7, 2))]);
}

/// `_0 = wrapping_div::<u32>(const 7, const 2)` emits `DivOps(7, 2)`; the result stays symbolic.
pub proof fn sanity_wrapping_events(p: Program)
    requires
        intr_prog(p, Intrinsic::Wrapping(BinOp::Div, IntTy::U32)),
        intr_args(p) == seq![Operand::Const(IntTy::U32, 7), Operand::Const(IntTy::U32, 2)],
    ensures
        run_fn(p, 0, fr1(Val::Unit), 2)
            == Some((fr1(Val::Int(binop(BinOp::Div, IntTy::U32, 7, 2))), seq![Event::DivOps(7, 2)], 2nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    hide(eval_op);
    hide(op_vals);
    hide(ops_ev);
    let e = Seq::<Event>::empty();
    let ev = seq![Event::DivOps(7, 2)];
    let (fr, f2) = (fr1(Val::Unit), fr1(Val::Int(binop(BinOp::Div, IntTy::U32, 7, 2))));
    let args = intr_args(p);
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr) == (fr, e)) by { reveal(exec_stmts); }
    assert(exec_stmts(p.fns@[0].blocks@[1].stmts@, 0, f2) == (f2, e)) by { reveal(exec_stmts); }
    if let Term::Call(_, _, dst, _) = p.fns@[0].blocks@[0].term {
        assert(exec_intr(Intrinsic::Wrapping(BinOp::Div, IntTy::U32), fr, args, dst) == Some((f2, ev, 0nat))) by {
            reveal(exec_intr); lemma_eff_wrapping(BinOp::Div, IntTy::U32, fr, op_vals(fr, args));
            wrapping_parts(fr, args, dst);
            assert(e + ev + e =~= ev);
        }
    }
    assert(run_from(p, 0, 1, f2, 1) == Some((f2, e, 1nat))) by { reveal(run_from); }
    assert(e + ev + e =~= ev);
    assert(run_from(p, 0, 0, fr, 2) == Some((f2, ev, 2nat))) by { reveal(run_from); }
}

pub open spec fn ext_fr(v: Seq<Val>) -> Frame {
    mk_frame(seq![Val::Unit, Val::Mut(slot0()), Val::Shr(Box::new(Val::Arr(seq![Val::Int(3), Val::Int(4)])))], seq![Val::Arr(v)])
}

/// The arg values and events, the append and the dst write of `sanity_extend_cost`.
proof fn extend_parts(fr: Frame, args: Seq<Operand>, dst: Place)
    requires
        fr == ext_fr(seq![Val::Int(1)]),
        local(dst, 0),
        args.len() == 2,
        args[0] matches Operand::Copy(a) && local(a, 1),
        args[1] matches Operand::Copy(a) && local(a, 2),
    ensures
        op_vals(fr, args) == seq![Val::Mut(slot0()), Val::Shr(Box::new(Val::Arr(seq![Val::Int(3), Val::Int(4)])))],
        ops_ev(fr, args) == Seq::<Event>::empty(),
        elems(fr, Val::Shr(Box::new(Val::Arr(seq![Val::Int(3), Val::Int(4)])))) == seq![Val::Int(3), Val::Int(4)],
        grow(fr, Val::Mut(slot0()), seq![Val::Int(3), Val::Int(4)]) == Some(ext_fr(seq![Val::Int(1), Val::Int(3), Val::Int(4)])),
        assign(ext_fr(seq![Val::Int(1), Val::Int(3), Val::Int(4)]), dst, Val::Unit)
            == (ext_fr(seq![Val::Int(1), Val::Int(3), Val::Int(4)]), Seq::<Event>::empty()),
{
    let e = Seq::<Event>::empty();
    let f2 = ext_fr(seq![Val::Int(1), Val::Int(3), Val::Int(4)]);
    let s = Val::Shr(Box::new(Val::Arr(seq![Val::Int(3), Val::Int(4)])));
    if let Operand::Copy(a) = args[0] { assert(read_place(fr, a) == (Val::Mut(slot0()), e)); }
    if let Operand::Copy(a) = args[1] { assert(read_place(fr, a) == (s, e)); }
    assert(eval_op(fr, args[0]).1 == e);
    assert(eval_op(fr, args[1]).1 == e);
    ops_ev_empty(fr, args);
    assert(op_vals(fr, args) =~= seq![Val::Mut(slot0()), s]);
    assert(seq![Val::Int(1)] + seq![Val::Int(3), Val::Int(4)] =~= seq![Val::Int(1), Val::Int(3), Val::Int(4)]);
    assert(write_loc(fr, slot0(), Val::Arr(seq![Val::Int(1), Val::Int(3), Val::Int(4)])).slots =~= f2.slots);
    assert(assign(f2, dst, Val::Unit).0.locals =~= f2.locals);
}

/// `_0 = Vec::extend_from_slice(_1, _2)` with slot 0 = `[1]` and `_2 = &[3, 4]` gives `[1, 3, 4]`
/// and costs `len(_2) = 2` extra steps: 1 + 2 + 1.
pub proof fn sanity_extend_cost(p: Program)
    requires
        intr_prog(p, Intrinsic::VecExtendFromSlice),
        intr_args(p).len() == 2,
        intr_args(p)[0] matches Operand::Copy(a) && local(a, 1),
        intr_args(p)[1] matches Operand::Copy(a) && local(a, 2),
    ensures
        run_fn(p, 0, ext_fr(seq![Val::Int(1)]), 2)
            == Some((ext_fr(seq![Val::Int(1), Val::Int(3), Val::Int(4)]), Seq::<Event>::empty(), 4nat)),
{
    hide(run_from);
    hide(exec_stmts);
    hide(exec_intr);
    hide(call_enter);
    hide(call_leave);
    hide(eval_op);
    hide(op_vals);
    hide(ops_ev);
    let e = Seq::<Event>::empty();
    let (fr, f2) = (ext_fr(seq![Val::Int(1)]), ext_fr(seq![Val::Int(1), Val::Int(3), Val::Int(4)]));
    let args = intr_args(p);
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr) == (fr, e)) by { reveal(exec_stmts); }
    assert(exec_stmts(p.fns@[0].blocks@[1].stmts@, 0, f2) == (f2, e)) by { reveal(exec_stmts); }
    if let Term::Call(_, _, dst, _) = p.fns@[0].blocks@[0].term {
        assert(exec_intr(Intrinsic::VecExtendFromSlice, fr, args, dst) == Some((f2, e, 2nat))) by {
            reveal(exec_intr); lemma_eff_extend(fr, op_vals(fr, args)); lemma_cost_extend(fr, op_vals(fr, args));
            extend_parts(fr, args, dst);
            assert(e + e + e =~= e);
        }
    }
    assert(run_from(p, 0, 1, f2, 1) == Some((f2, e, 1nat))) by { reveal(run_from); }
    assert(e + e + e =~= e);
    assert(run_from(p, 0, 0, fr, 2) == Some((f2, e, 4nat))) by { reveal(run_from); }
}

pub proof fn sanity_fuel_zero_is_none(p: Program)
    requires
        p.fns@.len() == 1,
        p.fns@[0].blocks@.len() == 1,
        p.fns@[0].blocks@[0].stmts@.len() == 0,
        p.fns@[0].blocks@[0].term == Term::Return,
    ensures run_fn(p, 0, fr1(Val::Unit), 0) is None,
{
}

/// One `&mut u8` parameter: local 1 holds `Mut(Slot(0), [])`, whatever `args[0]` is.
pub proof fn sanity_entry_mut_param(p: Program)
    requires
        p.fns@.len() == 1,
        p.fns@[0].nargs == 1,
        p.fns@[0].locals@ == seq![Ty::Unit, Ty::Mut(Box::new(Ty::Int(IntTy::U8)))],
    ensures
        init_entry(p, 0, seq![Val::Int(5)], seq![Val::Int(6)])
            == (mk_frame(seq![Val::Unit, Val::Mut(slot0())], seq![Val::Int(6)])),
{
    assert(init_entry(p, 0, seq![Val::Int(5)], seq![Val::Int(6)]).locals =~= seq![Val::Unit, Val::Mut(slot0())]);
}

} // verus!
