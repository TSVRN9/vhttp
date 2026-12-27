//! A node that waits for the end of the round keeps the terms that it says something of, not all that its way has made.
use x86::ef_act::{Rd, Site};
use x86::ef_cut::Stop;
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

/// The terms of a cut with its variables first and every sum in the order that the rules give it (`tv_term::r_chain`), which goes by the terms' places in the arena: put together
/// from two others they have come in any order, and one sum would be two terms, the machine's and MIR's. (Products stay as they are: `ef_join::facts_join` goes by how they are written.)
fn ranked(a: &mut Arena, all: &mut dyn FnMut(&mut dyn FnMut(&mut usize))) {
    let ns = std::mem::take(&mut a.ns);
    let mut has = vec![false; ns.len()];
    all(&mut |t| has[*t] = true);
    for i in (0..has.len()).rev() { if has[i] { below(&mut ns[i].clone(), &mut |t| has[*t] = true); } }
    let key = |n: &Node| match *n { Node::Var(k) => (0u8, 0u8, k, 0), Node::Const(c) => (1, 0, c as usize, 0), Node::Bin(o, x, y) => (2, o as u8, x, y), Node::Low(n, x) => (3, n, x, 0), Node::Load(n, x) => (4, n, x, 0), Node::Can(w, x, y) => (5, w as u8, x, y), Node::Live(x, y) => (6, 0, x, y) };
    let (mut out, mut at, mut to) = (Vec::<Node>::with_capacity(ns.len()), std::collections::HashMap::new(), vec![0; ns.len()]);
    let mut put = |out: &mut Vec<Node>, n: Node| *at.entry(key(&n)).or_insert_with(|| { out.push(n); out.len() - 1 });
    let mut vs: Vec<usize> = (0..ns.len()).filter(|&i| has[i] && matches!(ns[i], Node::Var(_))).collect();
    vs.sort_by_key(|&i| if let Node::Var(k) = ns[i] { k } else { 0 });
    for i in vs { to[i] = put(&mut out, ns[i]); }
    for (i, n) in ns.iter().enumerate() {
        if !has[i] || matches!(n, Node::Var(_)) { continue; }
        let mut n = *n;
        below(&mut n, &mut |t| *t = to[*t]);
        if let Node::Bin(o @ Op::Add, x, y) = n { if !matches!(out[x], Node::Const(_)) && !matches!(out[y], Node::Const(_)) {
            // (one that ends in a constant is a part of its own)
            let mut v = vec![];
            for mut t in [x, y] { while let Node::Bin(Op::Add, u, w) = out[t] { if matches!(out[w], Node::Const(_)) { break; } v.push(w); t = u; } v.push(t); }
            v.sort();
            let l = v.pop().unwrap();
            let mut r = v[0];
            for &t in &v[1..] { r = put(&mut out, Node::Bin(o, r, t)); }
            n = Node::Bin(o, r, l);
        } }
        to[i] = put(&mut out, n);
    }
    all(&mut |t| *t = to[*t]);
    a.ns = out;
}
fn rds(cans: &mut [Rd], f: &mut dyn FnMut(&mut usize)) { for e in cans { f(&mut e.t); if let Some(o) = &mut e.w { f(&mut o.t); } } }

pub fn stop(mut c: Stop, mut d: Option<SPl>) -> (Stop, Option<SPl>) {
    let (a, fs, m, st, cans) = (&mut c.a, &mut c.facts, &mut c.m, &mut c.st, &mut c.cans);
    ranked(a, &mut |f| { each(fs, m, st, &mut |t| f(t)); rds(cans, f); if let Some(d) = &mut d { pl(d, &mut |t| f(t)); } });
    (c, d)
}

pub fn site(mut c: Site) -> Site {
    let (a, fs, m, st, cans, d, kept, bare, area) = (&mut c.a, &mut c.facts, &mut c.m, &mut c.st, &mut c.cans, &mut c.dest, &mut c.kept, &mut c.bare, &mut c.area);
    ranked(a, &mut |f| { each(fs, m, st, &mut |t| f(t)); rds(cans, f); f(area); if let Some(d) = d { pl(d, &mut |t| f(t)); } for s in kept.iter_mut().chain(bare.iter_mut()) { f(&mut s.t); } });
    c
}
