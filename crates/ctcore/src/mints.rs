//! F4's conjunct "at most one `Mint` per completed run". Only a call of a mint-marked fn emits one (`call_ev`); every
//! other event comes from statements, places, operands, intrinsics and branches, none of which is a `Mint`.
//! - `theorem_no_mint`: a program with no mint-marked fn emits none.
//! - `theorem_mint_once`: a mint potential (`mint_ok`): fn `r`'s blocks carry a flag in {0, 1} that never rises along
//!   an edge and drops by 1 across a mint call, no other fn calls a mint-marked fn or `r`; then a run of `r` from
//!   block `b` emits at most `mp[b]` mints. No cycle can spend the flag, so a mint on a cycle has no certificate.
#[allow(unused_imports)]
use crate::cost_rel::*;
#[allow(unused_imports)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::syntax::*;
use vstd::prelude::*;

verus! {

pub open spec fn no_mint(t: Seq<Event>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> !(#[trigger] t[i] is Mint)
}

/// No fn of `p` is mint-marked, so no call emits `Mint`.
pub open spec fn no_mint_fns(p: Program) -> bool {
    forall|g: int| 0 <= g < p.fns@.len() ==> !(#[trigger] p.fns@[g].mark is Mint)
}

pub proof fn lemma_nm_add(a: Seq<Event>, b: Seq<Event>)
    requires no_mint(a), no_mint(b),
    ensures no_mint(a + b),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies !(#[trigger] (a + b)[i] is Mint) by {
        if i < a.len() { assert((a + b)[i] == a[i]); } else { assert((a + b)[i] == b[i - a.len()]); }
    }
}

pub proof fn lemma_nm_mints(t: Seq<Event>)
    requires no_mint(t),
    ensures mints(t) == 0,
    decreases t.len(),
{
    if t.len() > 0 {
        let d = t.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies !(#[trigger] d[i] is Mint) by { assert(d[i] == t[i]); }
        lemma_nm_mints(d);
        assert(!(t[t.len() - 1] is Mint));
    }
}

proof fn lemma_nm_walk(fr: Frame, ps: Seq<Proj>, k: nat, c: Cur)
    requires k <= ps.len(),
    ensures no_mint(walk(fr, ps, k, c).1),
    decreases ps.len() - k,
{
    if k < ps.len() {
        let (c1, e1) = step(fr, c, ps[k as int]);
        lemma_nm_walk(fr, ps, k + 1, c1);
        assert(no_mint(e1));
        lemma_nm_add(e1, walk(fr, ps, k + 1, c1).1);
    }
}

proof fn lemma_nm_place(fr: Frame, pl: Place)
    ensures
        no_mint(place_walk(fr, pl).1), no_mint(read_place(fr, pl).1),
        place_loc(fr, pl) matches Some((_, e)) ==> no_mint(e),
{
    lemma_nm_walk(fr, pl.proj@, 0, Cur::L(local_loc(pl.local as nat)));
}

proof fn lemma_nm_op(fr: Frame, op: Operand)
    ensures no_mint(eval_op(fr, op).1),
{
    if let Operand::Copy(pl) = op { lemma_nm_place(fr, pl); }
}

proof fn lemma_nm_ops(fr: Frame, ops: Seq<Operand>)
    ensures no_mint(ops_ev(fr, ops)),
    decreases ops.len(),
{
    if ops.len() > 0 {
        lemma_nm_ops(fr, ops.drop_last());
        lemma_nm_op(fr, ops.last());
        lemma_nm_add(ops_ev(fr, ops.drop_last()), eval_op(fr, ops.last()).1);
    }
}

proof fn lemma_nm_assign(fr: Frame, pl: Place, v: Val)
    ensures no_mint(assign(fr, pl, v).1),
{
    lemma_nm_place(fr, pl);
}

proof fn lemma_nm_rv(fr: Frame, rv: Rvalue)
    ensures no_mint(eval_rv(fr, rv).1),
{
    match rv {
        Rvalue::Use(op) => lemma_nm_op(fr, op),
        Rvalue::Bin(op, ty, a, b) => {
            lemma_nm_op(fr, a);
            lemma_nm_op(fr, b);
            let (va, ea) = eval_op(fr, a);
            let (vb, eb) = eval_op(fr, b);
            let oe = op_ev(op, as_int(va), as_int(vb));
            assert(no_mint(oe));
            lemma_nm_add(ea, eb);
            lemma_nm_add(ea + eb, oe);
        },
        Rvalue::Un(_, _, a) => lemma_nm_op(fr, a),
        Rvalue::Cast(_, _, a) => lemma_nm_op(fr, a),
        Rvalue::Len(pl) => lemma_nm_place(fr, pl),
        Rvalue::Discr(pl) => lemma_nm_place(fr, pl),
        Rvalue::Aggregate(_, ops) => lemma_nm_ops(fr, ops@),
        Rvalue::Repeat(op, _) => lemma_nm_op(fr, op),
        Rvalue::RefShr(pl) => lemma_nm_place(fr, pl),
        Rvalue::RefMut(pl) => lemma_nm_place(fr, pl),
    }
}

proof fn lemma_nm_stmt(fr: Frame, s: Stmt)
    ensures no_mint(exec_stmt(fr, s).1),
{
    match s {
        Stmt::Assign(pl, rv) => {
            lemma_nm_rv(fr, rv);
            let (v, e1) = eval_rv(fr, rv);
            lemma_nm_assign(fr, pl, v);
            lemma_nm_add(e1, assign(fr, pl, v).1);
        },
        Stmt::SetDiscr(pl, _) => lemma_nm_place(fr, pl),
    }
}

pub proof fn lemma_nm_stmts(ss: Seq<Stmt>, k: nat, fr: Frame)
    requires k <= ss.len(),
    ensures no_mint(exec_stmts(ss, k, fr).1),
    decreases ss.len() - k,
{
    if k < ss.len() {
        let (f1, e1) = exec_stmt(fr, ss[k as int]);
        lemma_nm_stmt(fr, ss[k as int]);
        lemma_nm_stmts(ss, k + 1, f1);
        lemma_nm_add(e1, exec_stmts(ss, k + 1, f1).1);
    }
}

proof fn lemma_nm_eff(k: Intrinsic, fr: Frame, vs: Seq<Val>)
    ensures intr_eff(k, fr, vs) matches Some((_, _, ie)) ==> no_mint(ie),
{
    match k {
        Intrinsic::Declassify => lemma_eff_declassify(fr, vs),
        Intrinsic::GhostUnit | Intrinsic::BoxDrop => lemma_eff_ghost_unit(fr, vs),
        Intrinsic::BoxNew => lemma_eff_box_new(fr, vs),
        Intrinsic::VecNew => lemma_eff_vec_new(fr, vs),
        Intrinsic::VecWithCapacity => lemma_eff_with_capacity(fr, vs),
        Intrinsic::VecFromElem => lemma_eff_from_elem(fr, vs),
        Intrinsic::VecTruncate => lemma_eff_truncate(fr, vs),
        Intrinsic::VecPush => lemma_eff_push(fr, vs),
        Intrinsic::VecExtendFromSlice => lemma_eff_extend(fr, vs),
        Intrinsic::VecAsSlice | Intrinsic::ArrayAsSlice => lemma_eff_as_slice(fr, vs),
        Intrinsic::VecLen => lemma_eff_vec_len(fr, vs),
        Intrinsic::VecSet => lemma_eff_vec_set(fr, vs),
        Intrinsic::VecIndex => lemma_eff_vec_index(fr, vs),
        Intrinsic::SliceSubrange => lemma_eff_subrange(fr, vs),
        Intrinsic::SliceToVec => lemma_eff_to_vec(fr, vs),
        Intrinsic::Wrapping(op, ty) => lemma_eff_wrapping(op, ty, fr, vs),
    }
}

proof fn lemma_nm_intr(k: Intrinsic, fr: Frame, args: Seq<Operand>, dst: Place)
    ensures exec_intr(k, fr, args, dst) matches Some((_, e, _)) ==> no_mint(e),
{
    let vs = op_vals(fr, args);
    lemma_nm_eff(k, fr, vs);
    if let Some((f1, r, ie)) = intr_eff(k, fr, vs) {
        lemma_nm_ops(fr, args);
        lemma_nm_assign(f1, dst, r);
        lemma_nm_add(ops_ev(fr, args), ie);
        lemma_nm_add(ops_ev(fr, args) + ie, assign(f1, dst, r).1);
    }
}

/// A branch's own events: the operand's, then `Cond`.
proof fn lemma_nm_cond(t1: Seq<Event>, fr: Frame, op: Operand)
    requires no_mint(t1),
    ensures no_mint(t1 + eval_op(fr, op).1 + seq![Event::Cond(as_int(eval_op(fr, op).0))]),
{
    lemma_nm_op(fr, op);
    lemma_nm_add(t1, eval_op(fr, op).1);
    lemma_nm_add(t1 + eval_op(fr, op).1, seq![Event::Cond(as_int(eval_op(fr, op).0))]);
}

proof fn lemma_nm_call(p: Program, t1: Seq<Event>, f1: Frame, g: nat, args: Seq<Operand>, ct: Seq<Event>, de: Seq<Event>)
    requires no_mint_fns(p), no_mint(t1), no_mint(ct), no_mint(de),
    ensures no_mint(t1 + call_enter(p, g, f1, args).2 + call_ev(p, g, f1, args) + ct + de),
{
    lemma_nm_ops(f1, args);
    let ae = call_enter(p, g, f1, args).2;
    let ce = call_ev(p, g, f1, args);
    lemma_call_ev(p, g, f1, args);
    if g < p.fns@.len() { assert(!(p.fns@[g as int].mark is Mint)); }
    assert(no_mint(ce));
    lemma_nm_add(t1, ae);
    lemma_nm_add(t1 + ae, ce);
    lemma_nm_add(t1 + ae + ce, ct);
    lemma_nm_add(t1 + ae + ce + ct, de);
}

/// **No mint**: with no mint-marked fn, no completed run's trace holds a `Mint`.
pub proof fn theorem_no_mint(p: Program, f: nat, b: nat, fr: Frame, fuel: nat)
    requires no_mint_fns(p),
    ensures run_from(p, f, b, fr, fuel) matches Some((_, t, _)) ==> no_mint(t) && mints(t) == 0,
    decreases fuel,
{
    if fuel > 0 && f < p.fns@.len() && b < p.fns@[f as int].blocks@.len() {
        let blk = p.fns@[f as int].blocks@[b as int];
        let (f1, t1) = exec_stmts(blk.stmts@, 0, fr);
        let fuel1 = (fuel - 1) as nat;
        lemma_nm_stmts(blk.stmts@, 0, fr);
        match blk.term {
            Term::Goto(b2) => {
                theorem_no_mint(p, f, b2 as nat, f1, fuel1);
                if let Some((_, t2, _)) = run_from(p, f, b2 as nat, f1, fuel1) { lemma_nm_add(t1, t2); }
            },
            Term::Switch(op, ts, o) => {
                let b2 = switch_target(ts@, 0, as_int(eval_op(f1, op).0), o) as nat;
                theorem_no_mint(p, f, b2, f1, fuel1);
                lemma_nm_cond(t1, f1, op);
                let pre = t1 + eval_op(f1, op).1 + seq![Event::Cond(as_int(eval_op(f1, op).0))];
                if let Some((_, t2, _)) = run_from(p, f, b2, f1, fuel1) { lemma_nm_add(pre, t2); }
            },
            Term::Assert(op, _, b2) => {
                theorem_no_mint(p, f, b2 as nat, f1, fuel1);
                lemma_nm_cond(t1, f1, op);
                let pre = t1 + eval_op(f1, op).1 + seq![Event::Cond(as_int(eval_op(f1, op).0))];
                if let Some((_, t2, _)) = run_from(p, f, b2 as nat, f1, fuel1) { lemma_nm_add(pre, t2); }
            },
            Term::Call(Callee::Fn(g), args, dst, next) => {
                let (cf, wb, ae) = call_enter(p, g as nat, f1, args@);
                theorem_no_mint(p, g as nat, 0, cf, fuel1);
                if let Some((cf2, ct, _)) = run_from(p, g as nat, 0, cf, fuel1) {
                    let (f2, de) = call_leave(f1, cf2, wb, dst);
                    lemma_nm_assign(write_back(f1, cf2.slots, wb), dst, nth(cf2.locals, 0));
                    lemma_nm_call(p, t1, f1, g as nat, args@, ct, de);
                    theorem_no_mint(p, f, next as nat, f2, fuel1);
                    let pre = t1 + ae + call_ev(p, g as nat, f1, args@) + ct + de;
                    if let Some((_, t3, _)) = run_from(p, f, next as nat, f2, fuel1) { lemma_nm_add(pre, t3); }
                }
            },
            Term::Call(Callee::Intr(k), args, dst, next) => {
                lemma_nm_intr(k, f1, args@, dst);
                if let Some((f2, e, _)) = exec_intr(k, f1, args@, dst) {
                    lemma_nm_add(t1, e);
                    theorem_no_mint(p, f, next as nat, f2, fuel1);
                    if let Some((_, t3, _)) = run_from(p, f, next as nat, f2, fuel1) { lemma_nm_add(t1 + e, t3); }
                }
            },
            _ => {},
        }
    }
    if let Some((_, t, _)) = run_from(p, f, b, fr, fuel) { lemma_nm_mints(t); }
}

// ------------------------------------------------------------------ the mint potential

/// Fn `g` calls neither a mint-marked fn nor `r`.
pub open spec fn clean_fn(p: Program, r: nat, g: nat) -> bool {
    forall|b: int| 0 <= b < p.fns@[g as int].blocks@.len() ==>
        (#[trigger] p.fns@[g as int].blocks@[b].term matches Term::Call(Callee::Fn(h), _, _, _) ==>
            (h as nat) < p.fns@.len() && h as nat != r && !(p.fns@[h as int].mark is Mint))
}

pub open spec fn mp_at(mp: Seq<nat>, b: nat) -> nat { if b < mp.len() { mp[b as int] } else { 0 } }

/// Block `b` of fn `r`: its flag covers its successors', less one across a mint call; calls never re-enter `r`.
pub open spec fn mint_block_ok(p: Program, r: nat, mp: Seq<nat>, b: nat) -> bool {
    let t = mp_at(mp, b);
    &&& t <= 1
    &&& match p.fns@[r as int].blocks@[b as int].term {
        Term::Goto(b2) => mp_at(mp, b2 as nat) <= t,
        Term::Switch(_, ts, o) => mp_at(mp, o as nat) <= t && forall|k: int| 0 <= k < ts@.len() ==> mp_at(mp, (#[trigger] ts@[k]).1 as nat) <= t,
        Term::Assert(_, _, b2) => mp_at(mp, b2 as nat) <= t,
        Term::Call(Callee::Intr(_), _, _, next) => mp_at(mp, next as nat) <= t,
        Term::Call(Callee::Fn(h), _, _, next) => (h as nat) < p.fns@.len() && h as nat != r
            && mp_at(mp, next as nat) + (if p.fns@[h as int].mark is Mint { 1nat } else { 0nat }) <= t,
        Term::Return | Term::Abort => true,
    }
}

pub open spec fn mint_ok(p: Program, r: nat, mp: Seq<nat>) -> bool {
    &&& r < p.fns@.len()
    &&& mp.len() == p.fns@[r as int].blocks@.len()
    &&& forall|g: nat| g < p.fns@.len() && g != r ==> #[trigger] clean_fn(p, r, g)
    &&& forall|b: nat| b < mp.len() ==> #[trigger] mint_block_ok(p, r, mp, b)
}

/// A run of a fn other than `r`, under `mint_ok`, emits no `Mint`.
pub proof fn lemma_clean_run(p: Program, r: nat, mp: Seq<nat>, g: nat, b: nat, fr: Frame, fuel: nat)
    requires mint_ok(p, r, mp), g != r,
    ensures run_from(p, g, b, fr, fuel) matches Some((_, t, _)) ==> no_mint(t),
    decreases fuel,
{
    if fuel > 0 && g < p.fns@.len() && b < p.fns@[g as int].blocks@.len() {
        let blk = p.fns@[g as int].blocks@[b as int];
        let (f1, t1) = exec_stmts(blk.stmts@, 0, fr);
        let fuel1 = (fuel - 1) as nat;
        lemma_nm_stmts(blk.stmts@, 0, fr);
        assert(clean_fn(p, r, g));
        match blk.term {
            Term::Goto(b2) => {
                lemma_clean_run(p, r, mp, g, b2 as nat, f1, fuel1);
                if let Some((_, t2, _)) = run_from(p, g, b2 as nat, f1, fuel1) { lemma_nm_add(t1, t2); }
            },
            Term::Switch(op, ts, o) => {
                let b2 = switch_target(ts@, 0, as_int(eval_op(f1, op).0), o) as nat;
                lemma_clean_run(p, r, mp, g, b2, f1, fuel1);
                lemma_nm_cond(t1, f1, op);
                let pre = t1 + eval_op(f1, op).1 + seq![Event::Cond(as_int(eval_op(f1, op).0))];
                if let Some((_, t2, _)) = run_from(p, g, b2, f1, fuel1) { lemma_nm_add(pre, t2); }
            },
            Term::Assert(op, _, b2) => {
                lemma_clean_run(p, r, mp, g, b2 as nat, f1, fuel1);
                lemma_nm_cond(t1, f1, op);
                let pre = t1 + eval_op(f1, op).1 + seq![Event::Cond(as_int(eval_op(f1, op).0))];
                if let Some((_, t2, _)) = run_from(p, g, b2 as nat, f1, fuel1) { lemma_nm_add(pre, t2); }
            },
            Term::Call(Callee::Fn(h), args, dst, next) => {
                assert(p.fns@[g as int].blocks@[b as int].term matches Term::Call(Callee::Fn(h), _, _, _));
                let (cf, wb, ae) = call_enter(p, h as nat, f1, args@);
                lemma_clean_run(p, r, mp, h as nat, 0, cf, fuel1);
                if let Some((cf2, ct, _)) = run_from(p, h as nat, 0, cf, fuel1) {
                    let (f2, de) = call_leave(f1, cf2, wb, dst);
                    lemma_nm_assign(write_back(f1, cf2.slots, wb), dst, nth(cf2.locals, 0));
                    lemma_nm_call_plain(p, t1, f1, h as nat, args@, ct, de);
                    lemma_clean_run(p, r, mp, g, next as nat, f2, fuel1);
                    let pre = t1 + ae + call_ev(p, h as nat, f1, args@) + ct + de;
                    if let Some((_, t3, _)) = run_from(p, g, next as nat, f2, fuel1) { lemma_nm_add(pre, t3); }
                }
            },
            Term::Call(Callee::Intr(k), args, dst, next) => {
                lemma_nm_intr(k, f1, args@, dst);
                if let Some((f2, e, _)) = exec_intr(k, f1, args@, dst) {
                    lemma_nm_add(t1, e);
                    lemma_clean_run(p, r, mp, g, next as nat, f2, fuel1);
                    if let Some((_, t3, _)) = run_from(p, g, next as nat, f2, fuel1) { lemma_nm_add(t1 + e, t3); }
                }
            },
            _ => {},
        }
    }
}

/// `lemma_nm_call` for a callee that is not mint-marked.
proof fn lemma_nm_call_plain(p: Program, t1: Seq<Event>, f1: Frame, h: nat, args: Seq<Operand>, ct: Seq<Event>, de: Seq<Event>)
    requires h < p.fns@.len(), !(p.fns@[h as int].mark is Mint), no_mint(t1), no_mint(ct), no_mint(de),
    ensures no_mint(t1 + call_enter(p, h, f1, args).2 + call_ev(p, h, f1, args) + ct + de),
{
    lemma_nm_ops(f1, args);
    let ae = call_enter(p, h, f1, args).2;
    let ce = call_ev(p, h, f1, args);
    lemma_call_ev(p, h, f1, args);
    assert(no_mint(ce));
    lemma_nm_add(t1, ae);
    lemma_nm_add(t1 + ae, ce);
    lemma_nm_add(t1 + ae + ce, ct);
    lemma_nm_add(t1 + ae + ce + ct, de);
}

/// `pre`'s mints, then the rest's.
proof fn lemma_mints_join(pre: Seq<Event>, t: Seq<Event>, a: nat, b: nat)
    requires mints(pre) <= a, mints(t) <= b,
    ensures mints(pre + t) <= a + b,
{
    lemma_mints_add(pre, t);
}

/// A call's part of the trace (args, its event, the callee's, the destination's) holds one mint for a mint-marked
/// callee, none otherwise, when the callee's own trace holds none.
proof fn lemma_call_mints(p: Program, t1: Seq<Event>, f1: Frame, h: nat, args: Seq<Operand>, ct: Seq<Event>, de: Seq<Event>)
    requires h < p.fns@.len(), no_mint(t1), no_mint(ct), no_mint(de),
    ensures mints(t1 + call_enter(p, h, f1, args).2 + call_ev(p, h, f1, args) + ct + de) == (if p.fns@[h as int].mark is Mint { 1nat } else { 0nat }),
{
    let ae = call_enter(p, h, f1, args).2;
    let ce = call_ev(p, h, f1, args);
    lemma_call_ev(p, h, f1, args);
    lemma_nm_ops(f1, args);
    lemma_nm_add(t1, ae);
    lemma_nm_mints(t1 + ae);
    lemma_nm_mints(ct);
    lemma_nm_mints(de);
    if p.fns@[h as int].mark is Mint {
        assert(ce == seq![Event::Mint]);
        assert(seq![Event::Mint].drop_last() =~= Seq::<Event>::empty());
        assert(mints(Seq::<Event>::empty()) == 0);
        assert(mints(ce) == 1);
    } else {
        assert(no_mint(ce));
        lemma_nm_mints(ce);
    }
    lemma_mints_add(t1 + ae, ce);
    lemma_mints_add(t1 + ae + ce, ct);
    lemma_mints_add(t1 + ae + ce + ct, de);
}

/// `theorem_mint_once` at a block of `r` ending in a call: the callee emits no mint (`lemma_clean_run`), the call's own
/// event at most the flag drop.
proof fn lemma_mint_call(p: Program, r: nat, mp: Seq<nat>, b: nat, fr: Frame, fuel: nat)
    requires mint_ok(p, r, mp), fuel > 0, b < p.fns@[r as int].blocks@.len(),
        p.fns@[r as int].blocks@[b as int].term matches Term::Call(Callee::Fn(_), _, _, _),
    ensures run_from(p, r, b, fr, fuel) matches Some((_, t, _)) ==> mints(t) <= mp_at(mp, b),
    decreases fuel, 0nat,
{
    hide(exec_intr);
    let blk = p.fns@[r as int].blocks@[b as int];
    let (f1, t1) = exec_stmts(blk.stmts@, 0, fr);
    let fuel1 = (fuel - 1) as nat;
    lemma_nm_stmts(blk.stmts@, 0, fr);
    lemma_nm_mints(t1);
    assert(mint_block_ok(p, r, mp, b));
    if let Term::Call(Callee::Fn(h), args, dst, next) = blk.term {
        let (cf, wb, ae) = call_enter(p, h as nat, f1, args@);
        let ce = call_ev(p, h as nat, f1, args@);
        lemma_clean_run(p, r, mp, h as nat, 0, cf, fuel1);
        if let Some((cf2, ct, _)) = run_from(p, h as nat, 0, cf, fuel1) {
            let (f2, de) = call_leave(f1, cf2, wb, dst);
            let m = if p.fns@[h as int].mark is Mint { 1nat } else { 0nat };
            lemma_nm_assign(write_back(f1, cf2.slots, wb), dst, nth(cf2.locals, 0));
            lemma_call_mints(p, t1, f1, h as nat, args@, ct, de);
            let pre = t1 + ae + ce + ct + de;
            theorem_mint_once(p, r, mp, next as nat, f2, fuel1);
            if let Some((_, t3, _)) = run_from(p, r, next as nat, f2, fuel1) { lemma_mints_join(pre, t3, m, mp_at(mp, next as nat)); }
        }
    
    }
}

/// **Mint once**: a run of `r` from block `b` emits at most `mp[b]` mints.
pub proof fn theorem_mint_once(p: Program, r: nat, mp: Seq<nat>, b: nat, fr: Frame, fuel: nat)
    requires mint_ok(p, r, mp),
    ensures run_from(p, r, b, fr, fuel) matches Some((_, t, _)) ==> mints(t) <= mp_at(mp, b),
    decreases fuel, 1nat,
{
    if fuel > 0 && b < p.fns@[r as int].blocks@.len() {
        let blk = p.fns@[r as int].blocks@[b as int];
        let (f1, t1) = exec_stmts(blk.stmts@, 0, fr);
        let fuel1 = (fuel - 1) as nat;
        lemma_nm_stmts(blk.stmts@, 0, fr);
        lemma_nm_mints(t1);
        assert(mint_block_ok(p, r, mp, b));
        match blk.term {
            Term::Goto(b2) => {
                theorem_mint_once(p, r, mp, b2 as nat, f1, fuel1);
                if let Some((_, t2, _)) = run_from(p, r, b2 as nat, f1, fuel1) { lemma_mints_join(t1, t2, 0, mp_at(mp, b2 as nat)); }
            },
            Term::Switch(op, ts, o) => {
                let b2 = switch_target(ts@, 0, as_int(eval_op(f1, op).0), o) as nat;
                let i = lemma_target_index(ts@, 0, as_int(eval_op(f1, op).0), o);
                theorem_mint_once(p, r, mp, b2, f1, fuel1);
                lemma_nm_cond(t1, f1, op);
                let pre = t1 + eval_op(f1, op).1 + seq![Event::Cond(as_int(eval_op(f1, op).0))];
                lemma_nm_mints(pre);
                if let Some((_, t2, _)) = run_from(p, r, b2, f1, fuel1) { lemma_mints_join(pre, t2, 0, mp_at(mp, b2)); }
            },
            Term::Assert(op, _, b2) => {
                theorem_mint_once(p, r, mp, b2 as nat, f1, fuel1);
                lemma_nm_cond(t1, f1, op);
                let pre = t1 + eval_op(f1, op).1 + seq![Event::Cond(as_int(eval_op(f1, op).0))];
                lemma_nm_mints(pre);
                if let Some((_, t2, _)) = run_from(p, r, b2 as nat, f1, fuel1) { lemma_mints_join(pre, t2, 0, mp_at(mp, b2 as nat)); }
            },
            Term::Call(Callee::Fn(_), _, _, _) => lemma_mint_call(p, r, mp, b, fr, fuel),
            Term::Call(Callee::Intr(k), args, dst, next) => {
                lemma_nm_intr(k, f1, args@, dst);
                if let Some((f2, e, _)) = exec_intr(k, f1, args@, dst) {
                    lemma_nm_add(t1, e);
                    lemma_nm_mints(t1 + e);
                    theorem_mint_once(p, r, mp, next as nat, f2, fuel1);
                    if let Some((_, t3, _)) = run_from(p, r, next as nat, f2, fuel1) { lemma_mints_join(t1 + e, t3, 0, mp_at(mp, next as nat)); }
                }
            },
            _ => {},
        }
    }
}

proof fn lemma_target_index(ts: Seq<(u128, usize)>, k: nat, v: u128, o: usize) -> (i: int)
    requires k <= ts.len(),
    ensures k <= i <= ts.len(), switch_target(ts, k, v, o) == (if i < ts.len() { ts[i].1 } else { o }),
    decreases ts.len() - k,
{
    if k == ts.len() { k as int } else if ts[k as int].0 == v { k as int } else { lemma_target_index(ts, k + 1, v, o) }
}

} // verus!
