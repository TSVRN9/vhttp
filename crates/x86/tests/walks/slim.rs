//! A node that waits for the end of the round keeps the terms that it says something of, not all that its way has made.
use x86::ef_state::*;
use x86::ef_val::*;
use x86::ef_walk::Hit;
use x86::tv_sym::*;
use x86::tv_term::*;

fn pk(p: &mut PK, f: &mut impl FnMut(&mut usize)) { match p { PK::Word(t) => f(t), PK::Own { off, .. } => f(off) } }
fn pl(p: &mut SPl, f: &mut impl FnMut(&mut usize)) { pk(&mut p.p, f); if let Some(d) = &mut p.meta { pk(d, f); } }
fn cks(cs: &mut [Ck], f: &mut impl FnMut(&mut usize)) { for c in cs { match &mut c.k { CK::Int(t) | CK::Word(t) | CK::Nil(t) => f(t), CK::Own { off, .. } => f(off), CK::Un | CK::Any => {} } } }

/// Every term that the node names.
fn each(facts: &mut [Fact], m: &mut MS, st: &mut SSt, f: &mut impl FnMut(&mut usize)) {
    for x in facts { f(&mut x.t); }
    for t in &mut m.g { f(t); }
    let l = &mut m.fl;
    for t in [&mut l.cf, &mut l.zf, &mut l.sf, &mut l.of, &mut l.lt].into_iter().flatten() { f(t); }
    for s in &mut m.stk { f(&mut s.t); }
    for w in m.log.iter_mut().chain(&mut st.log) { f(&mut w.at); f(&mut w.t); }
    for (l, h) in m.x.iter_mut().flatten() { f(l); f(h); }
    for a in &mut st.frs {
        for l in &mut a.locs { if let LK::Pub(t, ..) = l { f(t); } }
        if let Some(p) = &mut a.dest { pl(p, f); }
    }
    for o in &mut st.obs { cks(&mut o.cs, f); }
}

fn below(n: &mut Node, f: &mut impl FnMut(&mut usize)) {
    match n { Node::Var(_) | Node::Const(_) => {}, Node::Bin(_, x, y) => { f(x); f(y); } Node::Low(_, x) | Node::Load(_, x) => f(x), Node::Can(_, x, y) | Node::Live(x, y) => { f(x); f(y); } }
}

pub fn slim(h: &mut Hit) {
    let mut has = vec![false; h.a.ns.len()];
    let mut all = |f: &mut dyn FnMut(&mut usize)| {
        each(&mut h.facts, &mut h.m, &mut h.st, &mut |t| f(t));
        if let Some((_, c)) = &mut h.leaf { for v in &mut c.args { cks(&mut v.cs, &mut |t| f(t)); } pl(&mut c.d, &mut |t| f(t)); }
    };
    all(&mut |t| has[*t] = true);
    for i in (0..has.len()).rev() { if has[i] { below(&mut h.a.ns[i], &mut |t| has[*t] = true); } }
    let mut to = vec![0; has.len()];
    let mut ns = Vec::with_capacity(has.iter().filter(|b| **b).count());
    for (i, mut n) in std::mem::take(&mut h.a.ns).into_iter().enumerate() {
        if has[i] { below(&mut n, &mut |t| *t = to[*t]); to[i] = ns.len(); ns.push(n); }
    }
    all(&mut |t| *t = to[*t]);
    h.a.ns = ns;
}
