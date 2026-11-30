//! Mint sanity (Task 16 review M3): a one-mint program emits `Mint` once, and meets `mint_ok`, which an exec witness
//! shows satisfiable. Its own module, so `sem_sanity`'s context does not gain `mints`.
#[allow(unused_imports)]
use crate::mints::*;
#[allow(unused_imports)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::sem_sanity::{fr2, local};
#[allow(unused_imports)]
use crate::syntax::*;
use vstd::prelude::*;

verus! {

/// Caller: `_1 = f1() -> bb1`, `bb1: return`; callee fn 1, mint-marked: `return`.
pub open spec fn one_mint(p: Program) -> bool {
    &&& p.fns@.len() == 2
    &&& p.fns@[0].blocks@.len() == 2
    &&& p.fns@[0].blocks@[0].stmts@.len() == 0
    &&& p.fns@[0].blocks@[0].term matches Term::Call(Callee::Fn(1), args, d, 1) && args@.len() == 0 && local(d, 1)
    &&& p.fns@[0].blocks@[1].stmts@.len() == 0
    &&& p.fns@[0].blocks@[1].term == Term::Return
    &&& p.fns@[1].mark is Mint
    &&& p.fns@[1].blocks@.len() == 1
    &&& p.fns@[1].blocks@[0].stmts@.len() == 0
    &&& p.fns@[1].blocks@[0].term == Term::Return
}

/// `one_mint` is satisfiable (Task 16 review M3).
pub fn one_mint_witness() -> (p: Program)
    ensures one_mint(p),
{
    let mut b0: Vec<Block> = Vec::new();
    b0.push(Block { stmts: Vec::new(), term: Term::Call(Callee::Fn(1), Vec::new(), Place { local: 1, proj: Vec::new() }, 1) });
    b0.push(Block { stmts: Vec::new(), term: Term::Return });
    let mut l0: Vec<Ty> = Vec::new();
    l0.push(Ty::Unit);
    l0.push(Ty::Unit);
    let mut b1: Vec<Block> = Vec::new();
    b1.push(Block { stmts: Vec::new(), term: Term::Return });
    let mut l1: Vec<Ty> = Vec::new();
    l1.push(Ty::Unit);
    let mut fns: Vec<Body> = Vec::new();
    fns.push(Body { nargs: 0, locals: l0, blocks: b0, mark: Mark::Plain });
    fns.push(Body { nargs: 0, locals: l1, blocks: b1, mark: Mark::Mint });
    Program { fns }
}

/// `one_mint`: the call emits `Mint` before the callee's (empty) part; steps 1 + 1 + 1.
pub proof fn sanity_mint_call_emits(p: Program)
    requires one_mint(p),
    ensures run_fn(p, 0, fr2(Val::Unit, Val::Unit, seq![]), 2) matches Some((_, t, n)) && t == seq![Event::Mint] && n == 3,
{
    hide(run_from);
    hide(exec_stmts);
    hide(call_enter);
    hide(call_leave);
    let e = Seq::<Event>::empty();
    let fr = fr2(Val::Unit, Val::Unit, seq![]);
    assert(exec_stmts(p.fns@[0].blocks@[0].stmts@, 0, fr) == (fr, e)) by { reveal(exec_stmts); }
    if let Term::Call(_, args, dst, _) = p.fns@[0].blocks@[0].term {
        let (cf, wb, ae) = call_enter(p, 1, fr, args@);
        assert(ae == e) by {
            reveal(call_enter);
            reveal_with_fuel(ops_ev, 1);
            assert(e + e =~= e);
        }
        lemma_call_ev(p, 1, fr, args@);
        assert(call_ev(p, 1, fr, args@) == seq![Event::Mint]);
        assert(exec_stmts(p.fns@[1].blocks@[0].stmts@, 0, cf) == (cf, e)) by { reveal(exec_stmts); }
        assert(run_from(p, 1, 0, cf, 1) == Some((cf, e, 1nat))) by { reveal(run_from); }
        let (f2, de) = call_leave(fr, cf, wb, dst);
        assert(de == e) by { reveal(call_leave); }
        assert(exec_stmts(p.fns@[0].blocks@[1].stmts@, 0, f2) == (f2, e)) by { reveal(exec_stmts); }
        assert(run_from(p, 0, 1, f2, 1) == Some((f2, e, 1nat))) by { reveal(run_from); }
        assert(e + e + seq![Event::Mint] + e + e + e =~= seq![Event::Mint]);
        assert(run_from(p, 0, 0, fr, 2) == Some((f2, seq![Event::Mint], 3nat))) by { reveal(run_from); }
    }
}

/// `one_mint` meets `mint_ok` at root 0 with flags `[1, 0]`: `theorem_mint_once`'s premise is satisfiable.
pub proof fn sanity_mint_ok(p: Program)
    requires one_mint(p),
    ensures mint_ok(p, 0, seq![1nat, 0nat]),
{
    let mp = seq![1nat, 0nat];
    assert forall|g: nat| g < p.fns@.len() && g != 0 implies #[trigger] clean_fn(p, 0, g) by {
        assert(g == 1);
    }
    assert forall|b: nat| b < mp.len() implies #[trigger] mint_block_ok(p, 0, mp, b) by {
        assert(mp_at(mp, 0) == 1 && mp_at(mp, 1) == 0);
    }
}

} // verus!
