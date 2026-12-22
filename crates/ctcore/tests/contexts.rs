//! `infer::contexts`: a fn's labels per call context.
use ctcore::infer::{contexts, MAX_CTX};
use ctcore::*;

fn u8t() -> Ty { Ty::Int(IntTy::U8) }
fn pl(x: usize) -> Place { Place { local: x, proj: vec![] } }
fn cp(x: usize) -> Operand { Operand::Copy(pl(x)) }
fn blk(stmts: Vec<Stmt>, term: Term) -> Block { Block { stmts, term } }
fn body(nargs: usize, n: usize, blocks: Vec<Block>) -> Body { Body { nargs, locals: (0..n).map(|_| u8t()).collect(), blocks, mark: Mark::Plain } }
fn call(g: usize, arg: usize, dst: usize, next: usize) -> Term { Term::Call(Callee::Fn(g), vec![cp(arg)], pl(dst), next) }
fn ret() -> Block { blk(vec![], Term::Return) }
fn id() -> Body { body(1, 2, vec![blk(vec![Stmt::Assign(pl(0), Rvalue::Use(cp(1)))], Term::Return)]) }
/// `fn f(k, x) { _3 = g(k); _4 = g(x); _5 = g(k) }`.
fn caller(g: usize) -> Body { body(2, 6, vec![blk(vec![], call(g, 1, 3, 1)), blk(vec![], call(g, 2, 4, 2)), blk(vec![], call(g, 1, 5, 3)), ret()]) }

#[test]
fn a_context_per_secret_argument_set() {
    let p = Program { fns: vec![caller(1), id()] };
    let cs = contexts(&p, &vec![Some(vec![true, false]), Some(vec![true])]).unwrap();
    // both fns under all their declared secrets, then `g` on public data
    assert_eq!(cs.iter().map(|c| (c.f, c.sec.clone())).collect::<Vec<_>>(), [(0, vec![true, false]), (1, vec![true]), (1, vec![false])]);
    assert_eq!(cs[0].tgt[..3], [1, 2, 1]);
}

#[test]
fn an_undeclared_param_gets_no_context() {
    // the secret argument stays outside the context, so `check_program` still refuses the call (`ArgLabel`)
    let p = Program { fns: vec![caller(1), id()] };
    let cs = contexts(&p, &vec![Some(vec![true, false]), None]).unwrap();
    assert_eq!(cs.len(), 2);
    assert_eq!(cs[1].sec, [false]);
}

#[test]
fn recursion_and_a_flood_give_none() {
    let p = Program { fns: vec![body(1, 2, vec![blk(vec![], call(0, 1, 0, 1)), ret()])] };
    assert!(contexts(&p, &vec![None]).is_none());
    let p = Program { fns: (0..MAX_CTX).map(|_| id()).collect() };
    assert!(contexts(&p, &(0..MAX_CTX).map(|_| None).collect()).is_none());
}
