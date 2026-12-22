//! Label inference (exec, functionally unverified, D10). Its labels reach a verdict only through
//! `check_prog` and the verified `decl_ok` loop in `check_program`, so a wrong inference can only
//! cause a rejection. Verus still proves it memory-safe and terminating.
//!
//! Callees are labelled before callers (a fn's labels are its call summary). Per fn, labels start
//! from the declared params and rise to the least fixpoint of the flows of `ct.rs`: `lab(rv)`
//! into the destination, joins both ways for the `==` rules (`RefMut`, a `Mut` copy, a `Mut`
//! arg against its param), and the per-intrinsic flows.
//!
//! `contexts` splits the fns by call context (which declared-secret params a call passes secrets to), so a helper called on
//! public data gives public results there: ctmir lowers a fn per context (`lower_fn::lower_ctxs`), and each has its own labels.
#[allow(unused_imports)]
use crate::ct::*;
#[allow(unused_imports)]
use crate::syntax::*;
use vstd::prelude::*;

verus! {

/// Label of local `x`; out of range is public.
pub fn get(lv: &Vec<bool>, x: usize) -> bool { x < lv.len() && lv[x] }

pub fn op_sec(lv: &Vec<bool>, op: &Operand) -> bool {
    match op { Operand::Copy(pl) => get(lv, pl.local), _ => false }
}

fn raise(lv: &mut Vec<bool>, x: usize, ch: &mut bool)
    ensures final(lv)@.len() == old(lv)@.len(),
{
    if x < lv.len() && !lv[x] {
        lv.set(x, true);
        *ch = true;
    }
}

fn raise_op(lv: &mut Vec<bool>, op: &Operand, ch: &mut bool)
    ensures final(lv)@.len() == old(lv)@.len(),
{
    if let Operand::Copy(pl) = op { raise(lv, pl.local, ch); }
}

/// An `==` rule: if either side is secret, both are.
fn join(lv: &mut Vec<bool>, x: usize, y: usize, ch: &mut bool)
    ensures final(lv)@.len() == old(lv)@.len(),
{
    if get(lv, x) || get(lv, y) {
        raise(lv, x, ch);
        raise(lv, y, ch);
    }
}

fn is_mut_ty(b: &Body, x: usize) -> bool {
    x < b.locals.len() && match &b.locals[x] { Ty::Mut(_) => true, _ => false }
}

/// Over-approximates `sec_rv`.
fn rv_sec(lv: &Vec<bool>, rv: &Rvalue) -> bool {
    match rv {
        Rvalue::Use(x) => op_sec(lv, x),
        Rvalue::Bin(_, _, x, y) => op_sec(lv, x) || op_sec(lv, y),
        Rvalue::Un(_, _, x) => op_sec(lv, x),
        Rvalue::Cast(_, _, x) => op_sec(lv, x),
        Rvalue::Len(_) => false,
        Rvalue::Discr(_) => false,
        Rvalue::Aggregate(_, ops) => {
            let mut i: usize = 0;
            while i < ops.len()
                decreases ops.len() - i,
            {
                if op_sec(lv, &ops[i]) { return true; }
                i += 1;
            }
            false
        },
        Rvalue::Repeat(x, _) => op_sec(lv, x),
        Rvalue::RefShr(pl) => get(lv, pl.local),
        Rvalue::RefMut(pl) => get(lv, pl.local),
    }
}

fn flow_stmt(b: &Body, lv: &mut Vec<bool>, s: &Stmt, ch: &mut bool)
    ensures final(lv)@.len() == old(lv)@.len(),
{
    if let Stmt::Assign(pl, rv) = s {
        match rv {
            Rvalue::RefMut(q) => join(lv, pl.local, q.local, ch),
            Rvalue::Use(Operand::Copy(q)) if q.proj.len() == 0 && is_mut_ty(b, q.local) => join(lv, pl.local, q.local, ch),
            _ => if rv_sec(lv, rv) { raise(lv, pl.local, ch); },
        }
    }
}

/// A call of the fn `gb` whose labels are `gl`: its return label, and the Mut-param `==`.
#[verifier::loop_isolation(false)]
fn flow_call(gb: &Body, gl: &Vec<bool>, lv: &mut Vec<bool>, args: &Vec<Operand>, dst: &Place, ch: &mut bool)
    ensures final(lv)@.len() == old(lv)@.len(),
{
    if get(gl, 0) { raise(lv, dst.local, ch); }
    let mut j: usize = 0;
    while j < args.len() && j < gb.locals.len()
        invariant lv@.len() == old(lv)@.len(),
        decreases args.len() - j,
    {
        // the Mut-param `==`: a secret param makes the caller's `&mut` (and, by the
        // RefMut join, the borrowed buffer) secret
        if j + 1 < gb.locals.len() && is_mut_ty(gb, j + 1) && get(gl, j + 1) {
            raise_op(lv, &args[j], ch);
        }
        j += 1;
    }
}

#[verifier::loop_isolation(false)]
fn flow_term(p: &Program, ls: &Vec<FnLab>, lv: &mut Vec<bool>, t: &Term, ch: &mut bool)
    ensures final(lv)@.len() == old(lv)@.len(),
{
    match t {
        Term::Call(Callee::Fn(g), args, dst, _) => {
            if *g < ls.len() && *g < p.fns.len() { flow_call(&p.fns[*g], &ls[*g].locals, lv, args, dst, ch); }
        },
        Term::Call(Callee::Intr(k), args, dst, _) => {
            let n = args.len();
            match k {
                Intrinsic::VecPush | Intrinsic::VecExtendFromSlice =>
                    if n >= 2 && op_sec(lv, &args[1]) { raise_op(lv, &args[0], ch); },
                Intrinsic::VecSet => if n >= 3 && op_sec(lv, &args[2]) { raise_op(lv, &args[0], ch); },
                Intrinsic::VecAsSlice | Intrinsic::ArrayAsSlice | Intrinsic::VecIndex | Intrinsic::SliceSubrange
                | Intrinsic::SliceToVec | Intrinsic::BoxNew => if n >= 1 && op_sec(lv, &args[0]) { raise(lv, dst.local, ch); },
                Intrinsic::Wrapping(_, _) =>
                    if n >= 2 && (op_sec(lv, &args[0]) || op_sec(lv, &args[1])) { raise(lv, dst.local, ch); },
                _ => {},
            }
        },
        _ => {},
    }
}

/// One pass over every flow of `b`; `ch` is set if a label rose.
#[verifier::loop_isolation(false)]
fn pass(p: &Program, ls: &Vec<FnLab>, b: &Body, lv: &mut Vec<bool>, ch: &mut bool)
    ensures final(lv)@.len() == old(lv)@.len(),
{
    let mut i: usize = 0;
    while i < b.blocks.len()
        invariant lv@.len() == old(lv)@.len(),
        decreases b.blocks.len() - i,
    {
        let blk = &b.blocks[i];
        let mut k: usize = 0;
        while k < blk.stmts.len()
            invariant lv@.len() == old(lv)@.len(),
            decreases blk.stmts.len() - k,
        {
            flow_stmt(b, lv, &blk.stmts[k], ch);
            k += 1;
        }
        flow_term(p, ls, lv, &blk.term, ch);
        i += 1;
    }
}

/// Fn `f`'s least fixpoint, given its callees' labels in `ls`; `None` if `nlocals + 1` passes
/// do not reach it.
#[verifier::loop_isolation(false)]
fn infer_fn(p: &Program, ls: &Vec<FnLab>, decl: &Vec<Option<Vec<bool>>>, f: usize) -> Option<Vec<bool>>
    requires f < p.fns@.len(),
{
    let b = &p.fns[f];
    let n = b.locals.len();
    let mut lv: Vec<bool> = Vec::new();
    while lv.len() < n
        invariant lv@.len() <= n,
        decreases n - lv.len(),
    {
        lv.push(false);
    }
    if f < decl.len() {
        if let Some(d) = &decl[f] {
            let mut j: usize = 0;
            while j < d.len()
                invariant lv@.len() == n,
                decreases d.len() - j,
            {
                // params only: an entry past `nargs` stays unset, so `decl_ok` rejects it
                if d[j] && j < b.nargs && j + 1 < n { lv.set(j + 1, true); }
                j += 1;
            }
        }
    }
    let mut left = n;
    loop
        invariant lv@.len() == n,
        decreases left,
    {
        let mut ch = false;
        pass(p, ls, b, &mut lv, &mut ch);
        if !ch { return Some(lv); }
        if left == 0 { return None; }
        left -= 1;
    }
}

/// Fn `f` calls no fn left undone.
#[verifier::loop_isolation(false)]
fn callees_done(p: &Program, f: usize, done: &Vec<bool>) -> bool
    requires f < p.fns@.len(),
{
    let b = &p.fns[f];
    let mut i: usize = 0;
    while i < b.blocks.len()
        decreases b.blocks.len() - i,
    {
        if let Term::Call(Callee::Fn(g), _, _, _) = &b.blocks[i].term {
            if *g < done.len() && !done[*g] { return false; }
        }
        i += 1;
    }
    true
}

/// The fns in callee-first order, or `Err(f)` for a fn `f` left on or above a call cycle.
#[verifier::loop_isolation(false)]
pub fn callee_order(p: &Program) -> (r: Result<Vec<usize>, usize>)
    ensures r is Ok ==> forall|i: int| 0 <= i < r->Ok_0@.len() ==> r->Ok_0@[i] < p.fns@.len(),
{
    let n = p.fns.len();
    let mut done: Vec<bool> = Vec::new();
    while done.len() < n
        invariant done@.len() <= n,
        decreases n - done.len(),
    {
        done.push(false);
    }
    let mut order: Vec<usize> = Vec::new();
    let mut round: usize = 0;
    // each round completes at least one fn, so `n` rounds complete all of them
    // O(n^2) rounds over the call graph; a DFS topological sort would take one pass.
    while round < n
        invariant done@.len() == n, forall|i: int| 0 <= i < order@.len() ==> order@[i] < n,
        decreases n - round,
    {
        let mut progress = false;
        let mut f: usize = 0;
        while f < n
            invariant done@.len() == n, forall|i: int| 0 <= i < order@.len() ==> order@[i] < n,
            decreases n - f,
        {
            if !done[f] && callees_done(p, f, &done) {
                done.set(f, true);
                order.push(f);
                progress = true;
            }
            f += 1;
        }
        if !progress { break; }
        round += 1;
    }
    let mut f: usize = 0;
    while f < n
        invariant done@.len() == n,
        decreases n - f,
    {
        if !done[f] { return Err(f); }
        f += 1;
    }
    Ok(order)
}

#[verifier::loop_isolation(false)]
pub fn infer_labels(p: &Program, decl: &Vec<Option<Vec<bool>>>) -> (r: Result<Vec<FnLab>, usize>)
    ensures r is Ok ==> r->Ok_0@.len() == p.fns@.len(),
{
    let order = match callee_order(p) { Ok(o) => o, Err(f) => return Err(f) };
    let mut ls: Vec<FnLab> = Vec::new();
    while ls.len() < p.fns.len()
        invariant ls@.len() <= p.fns@.len(),
        decreases p.fns.len() - ls.len(),
    {
        ls.push(FnLab { locals: Vec::new() });
    }
    let mut i: usize = 0;
    while i < order.len()
        invariant ls@.len() == p.fns@.len(), forall|k: int| 0 <= k < order@.len() ==> order@[k] < p.fns@.len(),
        decreases order.len() - i,
    {
        let f = order[i];
        match infer_fn(p, &ls, decl, f) {
            Some(lv) => ls.set(f, FnLab { locals: lv }),
            None => return Err(f),
        }
        i += 1;
    }
    Ok(ls)
}

// ------------------------------------------------------------------ one summary per call context

/// One context of fn `f`: `sec` are the params it is called with as secret, `tgt` the context each block's call goes to
/// (unused in a block with no fn call).
pub struct Ctx { pub f: usize, pub sec: Vec<bool>, pub tgt: Vec<usize> }

/// A context's labels, as inferred.
struct Memo { f: usize, sec: Vec<bool>, labs: Vec<bool> }

/// More contexts than this and there are none: the program is then checked with one summary per fn.
pub const MAX_CTX: usize = 4096;

fn bools_eq(a: &Vec<bool>, b: &Vec<bool>) -> bool {
    if a.len() != b.len() { return false; }
    let mut i: usize = 0;
    while i < a.len()
        invariant a@.len() == b@.len(),
        decreases a.len() - i,
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    true
}

fn bools_copy(a: &Vec<bool>) -> Vec<bool> {
    let mut r: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < a.len()
        decreases a.len() - i,
    {
        r.push(a[i]);
        i += 1;
    }
    r
}

/// Param `j` of fn `g` is declared secret.
fn declared(decl: &Vec<Option<Vec<bool>>>, g: usize, j: usize) -> bool {
    g < decl.len() && match &decl[g] { Some(d) => j < d.len() && d[j], None => false }
}

/// The context of a call of `g`: its declared-secret params whose argument is secret in `lv`. A secret argument of an
/// undeclared param is not in it, so the checker still rejects that call (`ArgLabel`). `None` for `lv`: every declared one.
fn call_ctx(p: &Program, decl: &Vec<Option<Vec<bool>>>, g: usize, lv: Option<&Vec<bool>>, args: &Vec<Operand>) -> Vec<bool>
    requires g < p.fns@.len(),
{
    let mut r: Vec<bool> = Vec::new();
    let mut j: usize = 0;
    while j < p.fns[g].nargs
        invariant g < p.fns@.len(),
        decreases p.fns@[g as int].nargs - j,
    {
        let a = match lv { Some(l) => j < args.len() && op_sec(l, &args[j]), None => true };
        r.push(a && declared(decl, g, j));
        j += 1;
    }
    r
}

fn find_memo(memo: &Vec<Memo>, f: usize, sec: &Vec<bool>) -> (r: Option<usize>)
    ensures r matches Some(k) ==> k < memo@.len() && memo@[k as int].f == f,
{
    let mut k: usize = 0;
    while k < memo.len()
        decreases memo.len() - k,
    {
        if memo[k].f == f && bools_eq(&memo[k].sec, sec) { return Some(k); }
        k += 1;
    }
    None
}

/// The memo entry of context (`f`, `sec`), inferred with its callees' if it has none: the least fixpoint from the params
/// `sec`, each call under its own context's labels. `None`: too many contexts, or calls nested deeper than `depth`.
#[verifier::loop_isolation(false)]
fn infer_ctx(p: &Program, decl: &Vec<Option<Vec<bool>>>, memo: &mut Vec<Memo>, f: usize, sec: Vec<bool>, depth: usize) -> (r: Option<usize>)
    requires f < p.fns@.len(), forall|k: int| 0 <= k < old(memo)@.len() ==> (#[trigger] old(memo)@[k]).f < p.fns@.len(),
    ensures final(memo)@.len() >= old(memo)@.len(), forall|k: int| 0 <= k < final(memo)@.len() ==> (#[trigger] final(memo)@[k]).f < p.fns@.len(),
        r matches Some(k) ==> k < final(memo)@.len() && final(memo)@[k as int].f == f,
    decreases depth,
{
    if let Some(k) = find_memo(memo, f, &sec) { return Some(k); }
    if depth == 0 { return None; }
    let b = &p.fns[f];
    let n = b.locals.len();
    let mut lv: Vec<bool> = Vec::new();
    while lv.len() < n
        invariant lv@.len() <= n,
        decreases n - lv.len(),
    {
        let x = lv.len();
        lv.push(x >= 1 && get(&sec, x - 1));
    }
    let mut left = n;
    loop
        invariant memo@.len() >= old(memo)@.len(), forall|k: int| 0 <= k < memo@.len() ==> (#[trigger] memo@[k]).f < p.fns@.len(),
        decreases left,
    {
        let mut ch = false;
        let mut i: usize = 0;
        while i < b.blocks.len()
            invariant memo@.len() >= old(memo)@.len(), forall|k: int| 0 <= k < memo@.len() ==> (#[trigger] memo@[k]).f < p.fns@.len(),
            decreases b.blocks.len() - i,
        {
            let blk = &b.blocks[i];
            let mut k: usize = 0;
            while k < blk.stmts.len()
                decreases blk.stmts.len() - k,
            {
                flow_stmt(b, &mut lv, &blk.stmts[k], &mut ch);
                k += 1;
            }
            match &blk.term {
                Term::Call(Callee::Fn(g), args, dst, _) => {
                    if *g >= p.fns.len() { return None; }
                    let s = call_ctx(p, decl, *g, Some(&lv), args);
                    match infer_ctx(p, decl, memo, *g, s, depth - 1) {
                        Some(q) => flow_call(&p.fns[*g], &memo[q].labs, &mut lv, args, dst, &mut ch),
                        None => return None,
                    }
                },
                t => flow_term(p, &Vec::new(), &mut lv, t, &mut ch),
            }
            i += 1;
        }
        if !ch { break; }
        if left == 0 { return None; }
        left -= 1;
    }
    if memo.len() >= MAX_CTX { return None; }
    memo.push(Memo { f, sec, labs: lv });
    Some(memo.len() - 1)
}

/// The contexts of a program whose fns' declared secrets are `decl`: first each fn under all its declared secrets, in fn
/// order (so every declaration is checked as it stands, whoever calls the fn), then each other context a call reaches from
/// those. `None` on recursion or past `MAX_CTX`. Unverified like the labels: `check_program` checks the program built on it.
#[verifier::loop_isolation(false)]
pub fn contexts(p: &Program, decl: &Vec<Option<Vec<bool>>>) -> (r: Option<Vec<Ctx>>)
    ensures r matches Some(cs) ==> cs@.len() >= p.fns@.len() && (forall|c: int| 0 <= c < cs@.len() ==> (#[trigger] cs@[c]).f < p.fns@.len())
        && forall|c: int| 0 <= c < p.fns@.len() ==> (#[trigger] cs@[c]).f == c,
{
    if callee_order(p).is_err() { return None; }
    let n = p.fns.len();
    if n >= MAX_CTX { return None; }
    let none: Vec<Operand> = Vec::new();
    let mut memo: Vec<Memo> = Vec::new();
    // the memo entry of each context, in order
    let mut ks: Vec<usize> = Vec::new();
    while ks.len() < n
        invariant ks@.len() <= n, forall|k: int| 0 <= k < memo@.len() ==> (#[trigger] memo@[k]).f < p.fns@.len(),
            forall|c: int| 0 <= c < ks@.len() ==> (#[trigger] ks@[c]) < memo@.len(),
        decreases n - ks.len(),
    {
        let f = ks.len();
        let s = call_ctx(p, decl, f, None, &none);
        match infer_ctx(p, decl, &mut memo, f, s, n + 1) {
            Some(k) => ks.push(k),
            None => return None,
        }
    }
    let mut out: Vec<Ctx> = Vec::new();
    while out.len() < ks.len() && out.len() < MAX_CTX
        invariant ks@.len() >= n, forall|k: int| 0 <= k < memo@.len() ==> (#[trigger] memo@[k]).f < p.fns@.len(),
            forall|c: int| 0 <= c < ks@.len() ==> (#[trigger] ks@[c]) < memo@.len(),
            forall|c: int| 0 <= c < out@.len() ==> (#[trigger] out@[c]).f < p.fns@.len() && (c < n ==> out@[c].f == c),
        decreases MAX_CTX - out.len(),
    {
        let c = out.len();
        let f = memo[ks[c]].f;
        if c < n && f != c { return None; }
        let b = &p.fns[f];
        let mut tgt: Vec<usize> = Vec::new();
        while tgt.len() < b.blocks.len()
            invariant ks@.len() >= n, c < ks@.len(), forall|k: int| 0 <= k < memo@.len() ==> (#[trigger] memo@[k]).f < p.fns@.len(),
                forall|c: int| 0 <= c < ks@.len() ==> (#[trigger] ks@[c]) < memo@.len(),
            decreases b.blocks.len() - tgt.len(),
        {
            match &b.blocks[tgt.len()].term {
                Term::Call(Callee::Fn(g), args, _, _) => {
                    if *g >= n { return None; }
                    let s = call_ctx(p, decl, *g, Some(&memo[ks[c]].labs), args);
                    let k = match find_memo(&memo, *g, &s) { Some(k) => k, None => return None };
                    let mut q: usize = 0;
                    while q < ks.len() && ks[q] != k
                        invariant q <= ks@.len(),
                        decreases ks.len() - q,
                    {
                        q += 1;
                    }
                    if q == ks.len() { ks.push(k); }
                    tgt.push(q);
                },
                _ => tgt.push(0),
            }
        }
        out.push(Ctx { f, sec: bools_copy(&memo[ks[c]].sec), tgt });
    }
    if out.len() < ks.len() { None } else { Some(out) }
}

} // verus!
