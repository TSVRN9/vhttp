//! Where the arguments of a function are, if not where rustc's convention puts them: LLVM gives an internal function a convention of its own, drops what no call needs, and writes a
//! constant that all calls pass into the function. So an entry cut is made from the calls: for each chunk of an argument the places that fit it at every call. Nothing here is trusted:
//! each call is checked against the cut, and the function is walked from it.
use super::*;
use vstd::prelude::Ghost;
use x86::ef_join::{facts_join, ob_join};
use x86::tv_term::known;

/// Where a chunk is: in a register from this byte on (from 16 on: an argument word on the stack), a constant, that far from the image's base, somewhere unknown (a variable of the cut), or nothing is said of it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum In { Reg(usize, u8), Is(u64), At(u64), Some, Any }

/// LLVM passes what a reference is of, field by field, and not the reference (argument promotion): of the pointer that is chunk `i` of argument `o`, the `n` bytes at `off` are in the register `r`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Via { o: usize, i: usize, off: usize, n: u8, r: usize }

/// For each argument, each of its chunks, what fits; best first. And the facts of the entry, by number, that a call does not know. `hi`: for each chunk that is a number the power of two that it is
/// below at every call, 0 for none, and the least that it is: LLVM carries the range of an argument into an internal function.
#[derive(Clone, PartialEq, Debug, Default)]
pub struct Fits { of: Vec<Vec<Vec<In>>>, not: Vec<usize>, via: Vec<Via>, hi: Vec<Vec<(u64, u64)>> }

/// The registers of arguments.
const PASS: [usize; 6] = [7, 6, 2, 1, 8, 9];

/// The fields in memory behind the pointer `y` that a register of arguments holds, by the type of the reference.
fn via(z: &Cx, h: &x86::ef_walk::Hit, c: &Stop, o: usize, i: usize, y: usize) -> Vec<Via> {
    let f = &c.st.frs[0];
    let Some(l) = f.locs.iter().position(|l| matches!(l, LK::Priv(p) if *p == o)) else { return vec![] };
    let Some(b) = z.m.insts[f.inst].body.as_ref() else { return vec![] };
    let Some(TyKind::RigidTy(RigidTy::Ref(_, p, _))) = z.m.tys.iter().find(|x| x.id == b.locals[l].ty).map(|x| &x.kind) else { return vec![] };
    let (Some((s, _)), mut bs) = (x_szal(z, *p), vec![]) else { return vec![] };
    if i > 0 || s > 64 || leaves(z, *p, 0, 32, &mut bs).is_none() { return vec![]; }
    let mut a = Arena { ns: h.a.ns.clone() };
    let mut v = vec![];
    for b in pieces(s, &bs) {
        let at = x86::tv_term::bin_c(&mut a, Op::Add, y, b.off as u64, 8);
        let Some(t) = x86::ef_logs::read(&mut a, &h.facts, &h.m.log, at, b.n as u8) else { continue };
        if known(&a, &h.facts, t).is_some() { continue; }
        for r in PASS {
            let x = x86::tv_term::low(&mut a, b.n as u8, h.m.g[r]);
            if x == t || x86::ef_same::same_val(&mut a, &h.facts, t, x, 1) { v.push(Via { o, i, off: b.off, n: b.n as u8, r }); }
        }
    }
    v
}

pub fn copy(c: &Stop) -> Stop {
    let m = MS { g: c.m.g.clone(), fl: c.m.fl, stk: vec![], pc: c.m.pc, log: vec![], x: vec![], hs: c.m.hs.iter().map(|h| x86::tv_sym::Hole { off: h.off, n: h.n }).collect() };
    Stop { f: c.f, a: Arena { ns: c.a.ns.clone() }, facts: c.facts.clone(), m, st: x86::ef_end::st_copy(&c.st), nv: c.nv, cans: c.cans.iter().map(|d| Rd { t: d.t, n: d.n, w: d.w, h: 0 }).collect() }
}

pub fn copies(c: &[Stop]) -> Vec<Stop> { c.iter().map(copy).collect() }

/// The base's place of a chunk.
fn base(c: &Stop, k: &Ck) -> Option<In> {
    let (CK::Int(t) | CK::Word(t)) = k.k else { return None };
    let t = if let Node::Low(_, x) = c.a.ns[t] { x } else { t };
    match c.a.ns[t] {
        Node::Var(v) if v >= V_GPR && v < V_CUT => Some(In::Reg(v - V_GPR, 0)),
        Node::Bin(Op::Shr, x, k) => match (c.a.ns[x], c.a.ns[k]) { (Node::Var(v), Node::Const(s)) => Some(In::Reg(v - V_GPR, (s / 8) as u8)), _ => None },
        _ => None,
    }
}

fn put(a: &mut Arena, i: In, k: &Ck, nv: &mut usize) -> Ck {
    let t = match i {
        In::Reg(r, s) => { let v = var(a, if r == 4 { V_RSP } else { V_GPR + r }); if s == 0 { v } else { let k = konst(a, 8 * s as u64); intern(a, Node::Bin(Op::Shr, v, k)) } }
        In::Is(c) => konst(a, c),
        In::At(c) => { let v = var(a, V_BASE); x86::tv_term::bin_c(a, Op::Add, v, c, 8) }
        In::Some => { *nv += 1; var(a, V_CUT + *nv - 1) }
        In::Any => return Ck { n: k.n, k: CK::Any },
    };
    let t = if let (In::Reg(..), true) = (i, k.n < 8) { x86::tv_term::low(a, k.n as u8, t) } else { t };
    Ck { n: k.n, k: if let CK::Word(_) = k.k { CK::Word(t) } else { CK::Int(t) } }
}

/// The objects of the arguments: the callee's, and that of the node.
fn pairs(h: &x86::ef_walk::Hit, c: &Stop) -> Vec<(usize, usize)> {
    let f = h.st.frs.last().unwrap();
    c.st.frs[0].locs.iter().zip(&f.locs).filter_map(|(x, y)| match (x, y) { (LK::Priv(o), LK::Priv(p)) => Some((*o, *p)), _ => None }).collect()
}

/// The entry of a function some of whose arguments nothing reads: LLVM drops those of an internal function, and the others move up. That is a guess, made where the code reads (`asks`) a register that
/// rustc's convention has no argument in that is read (`live`), and none that the guess has not.
pub fn closed(c: &Stop, live: impl Fn(usize) -> bool, asks: u16) -> Option<Stop> {
    let place = |r: usize| PASS.iter().position(|x| *x == r).or((r >= 16).then_some(r.wrapping_sub(10)));
    let reg = |p: usize| if p < 6 { PASS[p] } else { p + 10 };
    // the places of the arguments, in order, and whether each is read
    let mut all = std::collections::BTreeMap::<usize, bool>::new();
    let f = &c.st.frs[0];
    for (l, k) in f.locs.iter().enumerate() {
        match k {
            LK::Pub(t, ..) => if let Node::Var(v) = c.a.ns[*t] { if v >= V_GPR && v < V_CUT { all.insert(place(v - V_GPR)?, true); } },
            LK::Priv(o) => for k in &c.st.obs[*o].cs { if let Some(In::Reg(r, _)) = base(c, k) { *all.entry(place(r)?).or_default() |= live(l); } },
        }
    }
    // (a register that no argument is in has the place of the result)
    for p in 0..all.keys().max().map_or(0, |p| *p) { all.entry(p).or_insert(true); }
    let kept: Vec<usize> = all.iter().filter(|x| *x.1).map(|x| *x.0).collect();
    let set = |v: &[usize]| v.iter().filter(|p| **p < 6).fold(0u16, |s, p| s | 1 << PASS[*p]);
    let up: Vec<usize> = (0..kept.len()).collect();
    if kept.len() == all.len() || asks & !set(&kept) == 0 || asks & !set(&up) != 0 { return None; }
    let mut v = Fits { of: vec![vec![]; c.st.obs.len()], not: vec![], via: vec![], hi: vec![vec![]; c.st.obs.len()] };
    for k in f.locs.iter() { if let LK::Priv(o) = k { for k in &c.st.obs[*o].cs {
        v.of[*o].push(match base(c, k) { Some(In::Reg(r, s)) => vec![place(r).and_then(|p| kept.iter().position(|q| *q == p)).map_or(In::Any, |p| In::Reg(reg(p), s))], _ => vec![] });
        v.hi[*o].push((0, 0));
    } } }
    Some(v.entry(c))
}

/// The least power of two that the number is below, 0 if none is found.
fn top(a: &mut Arena, fs: &Vec<Fact>, t: usize, n: usize) -> u64 {
    let below = |a: &mut Arena, k: u32| { let z = konst(a, 1 << k); let l = x86::tv_term::bin(a, Op::Lt, t, z, 8); x86::ef_same::is_val(a, fs, l, 1) };
    let mut k = (8 * n as u32).min(64) - 1;
    if !below(a, k) { return 0; }
    while k > 0 && below(a, k - 1) { k -= 1; }
    1 << k
}

/// What `t` is at least.
fn least(a: &mut Arena, fs: &Vec<Fact>, t: usize) -> u64 {
    if let Some(c) = known(a, fs, t) { return c; }
    let z = konst(a, 0);
    let l = x86::tv_term::bin(a, Op::Eq, t, z, 8);
    x86::tv_term::range(a, fs, t).0.max(x86::ef_same::is_val(a, fs, l, 0) as u64)
}

/// The ranges that hold for both. A range that is one number is that number; two numbers are below a power of two again, so that a range grows a few times only.
fn wider(x: &mut (u64, u64), y: &(u64, u64)) {
    if x == y { return; }
    let up = |h: u64| h.checked_next_power_of_two().unwrap_or(0);
    *x = (if x.0 == 0 || y.0 == 0 { 0 } else { up(x.0).max(up(y.0)) }, x.1.min(y.1))
}

/// What fits at the call `h`, by the entry `c` that rustc's convention gives.
pub fn fits(z: &Cx, h: &x86::ef_walk::Hit, u: &Fun, stk: u64, c: &Stop) -> Option<Fits> {
    let mut a = Arena { ns: h.a.ns.clone() };
    let ids = entry_ids(&mut a, h);
    // the file is at 0, which the check of a call goes by too
    let mut fs = h.facts.clone();
    fs.push(Fact { t: ids[x86::tv_sym::V_BASE], v: 0 });
    // what the check of the call knows of the callee's frame
    if let Some(d) = x86::ef_match::past(&a, h.m.g[4], V_RSP).map(|p| 0u64.wrapping_sub(p)) { fs = x86::ef_beneath::beneath_x(Ghost::assume_new(), Ghost::assume_new(), u, &mut a, &fs, &h.m, &h.st, c, d, stk); }
    let fs = &fs;
    let below = |a: &Arena, t: usize| x86::ef_match::past(a, t, V_RSP).map(|p| 0u64.wrapping_sub(p)).is_some_and(|p| p > 0 && p < 1 << 28);
    let mut v = Fits { of: vec![vec![]; c.st.obs.len()], not: vec![], via: vec![], hi: vec![vec![]; c.st.obs.len()] };
    let mut ca = Arena { ns: c.a.ns.clone() };
    for (o, p) in pairs(h, c) {
        let (x, y) = (&c.st.obs[o], &h.st.obs[p]);
        if x.cs.len() != y.cs.len() { return None; }
        for i in 0..x.cs.len() {
            let mut w = vec![];
            let home = base(c, &x.cs[i]);
            if let Some(home) = home {
                let mut regs = vec![home];
                for s in 0..8 { for r in [7, 6, 2, 1, 8, 9, 0, 10, 11, 3, 5, 12, 13, 14, 15] { if s as usize + x.cs[i].n <= 8 && In::Reg(r, s) != home { regs.push(In::Reg(r, s)); } } }
                for e in regs {
                    let ok = match (y.cs[i].k, e) {
                        // a pointer to a local that has no place yet: any address in the frame may be it
                        (CK::Own { .. }, In::Reg(r, 0)) => below(&a, ids[V_GPR + r]),
                        _ => {
                            let k = put(&mut ca, e, &x.cs[i], &mut 0);
                            let cs = (0..x.cs.len()).map(|j| if j == i { k } else { Ck { n: x.cs[j].n, k: CK::Any } }).collect();
                            ob_join(&ca, &Ob { cs, live: x.live, al: x.al, pos: 0 }, &ids, Ghost::assume_new(), &mut a, fs, y, &vec![])
                        }
                    };
                    if ok { w.push(e); }
                }
                if let (true, true, CK::Int(t) | CK::Word(t)) = (!w.contains(&home), std::env::var("SHOW").is_ok(), y.cs[i].k) { if true { eprintln!("  AWAY {} {} {:?}: {} in {:?}", c.st.frs[0].inst, h.st.frs[0].inst, h.m.stk.last().map(|s| show(&a, s.t, 9)), show(&a, t, 9), [home].into_iter().map(|e| if let In::Reg(r @ 0..16, _) = e { show(&a, h.m.g[r], 9) } else { String::new() }).collect::<Vec<_>>()); } }
                if let CK::Int(t) | CK::Word(t) = y.cs[i].k { if let Some(k) = known(&a, fs, t) { w.push(In::Is(k)); } }
                if let CK::Word(t) = y.cs[i].k { if let Some(k) = x86::ef_match::past(&a, t, V_BASE) { w.push(In::At(k)); } }
                if let (CK::Word(_), CK::Word(p), false) = (x.cs[i].k, y.cs[i].k, w.contains(&home)) {
                    let e = via(z, h, c, o, i, p);
                    // a register that is not one of arguments has it by chance
                    if !e.is_empty() { w.retain(|x| matches!(x, In::Reg(r, _) if PASS.contains(r))); }
                    v.via.extend(e);
                }
                if matches!((x.cs[i].k, y.cs[i].k), (_, CK::Int(_) | CK::Un) | (CK::Word(_), CK::Word(_))) { w.push(In::Some); }
                if x.cs[i].n != y.cs[i].n { return None; }
                w.push(In::Any);
            }
            v.of[o].push(w);
            v.hi[o].push(if let CK::Int(t) = y.cs[i].k { match known(&a, fs, t) { Some(k) if k < u64::MAX => (k + 1, k), _ => (top(&mut a, fs, t, x.cs[i].n), least(&mut a, fs, t)) } } else { (0, 0) });
        }
    }
    // the facts are of the arguments, wherever they are: a register of the convention stands for the value that MIR has, or for what is in the register that the argument is in
    let mut vals = ids.clone();
    for (o, p) in pairs(h, c) { for i in 0..c.st.obs[o].cs.len() {
        let Some(In::Reg(r, 0)) = base(c, &c.st.obs[o].cs[i]) else { continue };
        match (h.st.obs[p].cs[i].k, v.of[o][i].first()) {
            (_, Some(In::Reg(q, 0))) => vals[V_GPR + r] = ids[V_GPR + q],
            (CK::Int(t) | CK::Word(t), _) if c.st.obs[o].cs[i].n == 8 => vals[V_GPR + r] = t,
            _ => {}
        }
    } }
    for (i, f) in c.facts.iter().enumerate() { if !facts_join(&c.a, &vec![Fact { t: f.t, v: f.v }], &vals, Ghost::assume_new(), &mut a, fs) {
        v.not.push(i);
        if std::env::var("SHOW").is_ok() { eprintln!("  NOT {} {}: {} = {:#x}", c.st.frs[0].inst, h.st.frs[0].inst, show(&c.a, f.t, 9), f.v); }
    } }
    Some(v)
}

impl Fits {
    /// What fits at both calls.
    pub fn and(self, o: Option<&Fits>) -> Fits {
        let Some(o) = o else { return self.apiece() };
        let mut r = self;
        for (x, y) in r.of.iter_mut().zip(&o.of) { for (x, y) in x.iter_mut().zip(y) { x.retain(|e| y.contains(e)); } }
        for (x, y) in r.hi.iter_mut().flatten().zip(o.hi.iter().flatten()) { wider(x, y); }
        r.via.retain(|e| o.via.contains(e));
        r.not.extend(&o.not);
        r.not.sort();
        r.not.dedup();
        r.apiece()
    }
    /// Two chunks that have the same value at every call seen are still in two registers, in the order of the arguments.
    fn apiece(mut self) -> Fits {
        let mut used: Vec<usize> = vec![];
        for w in self.of.iter_mut().flatten() {
            let rank = |r: usize| PASS.iter().position(|x| *x == r);
            if matches!(w.first(), Some(In::Reg(r, 0)) if used.contains(r)) {
                let top = used.iter().filter_map(|r| rank(*r)).max();
                if let Some(i) = w.iter().position(|e| matches!(e, In::Reg(r, 0) if rank(*r) > top)) { let e = w.remove(i); w.insert(0, e); }
            }
            if let Some(In::Reg(r, _)) = w.first() { used.push(*r); }
        }
        self
    }
    /// What fits most of the calls, of which `plain` more are by rustc's convention; that, where nothing else does.
    pub fn most(v: &[(usize, Fits)], c: &Stop, plain: usize) -> Fits {
        let mut r = v[0].1.clone();
        r.not.clear();
        for (_, w) in v { r.via.retain(|e| w.via.contains(e)); }
        for x in r.hi.iter_mut().flatten() { if plain > 0 { *x = (0, 0); } }
        for (_, w) in v { for (x, y) in r.hi.iter_mut().flatten().zip(w.hi.iter().flatten()) { wider(x, y); } }
        for o in 0..r.of.len() {
            for i in 0..r.of[o].len() {
                let mut n: Vec<(usize, In)> = base(c, &c.st.obs[o].cs[i]).into_iter().map(|h| (plain, h)).collect();
                for (_, w) in v { for e in &w.of[o][i] { match n.iter_mut().find(|x| x.1 == *e) { Some(x) => x.0 += 1, None => n.push((1, *e)) } } }
                // of two, the one that says something and that comes first
                n.retain(|x| !matches!(x.1, In::Some | In::Any));
                let best = n.iter().map(|x| x.0).max().and_then(|m| n.iter().find(|x| x.0 == m)).map(|x| x.1);
                if !r.of[o][i].is_empty() { r.of[o][i] = vec![best.or_else(|| base(c, &c.st.obs[o].cs[i])).unwrap_or(In::Any)]; }
            }
        }
        r
    }
    /// Whether the entry `e` has what fits here.
    pub fn has(&self, e: &Fits) -> bool { e.via.iter().filter(|x| e.apart(x)).all(|x| self.via.contains(x)) && self.of.iter().zip(&e.of).all(|(x, y)| x.iter().zip(y).all(|(x, y)| y.first().is_none_or(|b| x.contains(b))))
        && self.hi.iter().flatten().zip(e.hi.iter().flatten()).all(|(x, y)| (y.0 == 0 || x.0 != 0 && x.0 <= y.0) && x.1 >= y.1) }
    /// The same without ranges.
    pub fn wide(&self) -> Fits { let mut r = self.clone(); for x in r.hi.iter_mut().flatten() { *x = (0, 0); } r }
    /// The ranges that `e` has not are gone.
    pub fn widen(&mut self, e: &Fits) { for (x, y) in self.hi.iter_mut().flatten().zip(e.hi.iter().flatten()) { if y.0 == 0 || y.0 > x.0 { x.0 = 0; } x.1 = x.1.min(y.1); } }
    /// Whether a range of an argument is known.
    pub fn ranged(&self) -> bool { self.hi.iter().flatten().any(|h| h.0 != 0 || h.1 != 0) }
    /// Whether the pointer itself is not in a register.
    fn apart(&self, x: &Via) -> bool { matches!(self.of[x.o][x.i].first(), Some(In::Some)) }
    /// The chunks of which the entry says nothing.
    pub fn loose(&self) -> usize { self.of.iter().flatten().filter(|w| matches!(w.first(), Some(In::Some | In::Any))).count() }
    /// The entry with the best of what fits.
    pub fn entry(&self, c: &Stop) -> Stop {
        let mut r = copy(c);
        r.cans.clear();
        let (mut moved, mut away) = (Vec::<(usize, Option<usize>)>::new(), vec![]);
        for (o, ws) in self.of.iter().enumerate() {
            for (i, w) in ws.iter().enumerate() {
                let (Some(e), Some(h)) = (w.first(), base(c, &c.st.obs[o].cs[i])) else { continue };
                let k = put(&mut r.a, *e, &c.st.obs[o].cs[i], &mut r.nv);
                r.st.obs[o].cs[i] = k;
                let (CK::Int(t) | CK::Word(t)) = c.st.obs[o].cs[i].k else { continue };
                if *e != h { moved.push((t, if let (CK::Int(u) | CK::Word(u), In::Reg(q, _)) = (k.k, h) { away.push(q); Some(u) } else { if let In::Reg(q, _) = h { away.push(q); } None })); }
                if let (In::Reg(..), CK::Word(q)) = (e, k.k) { if let Some(d) = c.cans.iter().find(|d| d.t == t) { r.cans.push(Rd { t: q, n: d.n, w: None, h: 0 }); } }
            }
        }
        for x in &self.via {
            let CK::Word(p) = r.st.obs[x.o].cs[x.i].k else { continue };
            if !self.apart(x) { continue; }
            let t = x86::tv_term::bin_c(&mut r.a, Op::Add, p, x.off as u64, 8);
            if r.cans.iter().any(|d| d.t == t) { continue; }
            let g = var(&mut r.a, V_GPR + x.r);
            let g = x86::tv_term::low(&mut r.a, x.n, g);
            r.cans.push(Rd { t, n: x.n as u64, w: Some(x86::ef_act::Old { n: x.n, t: g }), h: x.n as u64 });
        }
        for l in &c.st.frs[0].locs { if let LK::Pub(t, ..) = l { if let Some(d) = c.cans.iter().find(|d| d.t == *t) { r.cans.push(Rd { t: d.t, n: d.n, w: None, h: 0 }); } } }
        // a fact on an argument that is elsewhere now is one on what is there
        fn put_in(a: &mut Arena, t: usize, to: &[(usize, Option<usize>)], away: &[usize]) -> Option<usize> {
            if let Some(x) = to.iter().find(|x| x.0 == t) { return x.1; }
            Some(match a.ns[t] {
                Node::Var(v) => if v >= V_GPR && away.contains(&(v - V_GPR)) { return None } else { t },
                Node::Const(_) => t,
                Node::Bin(op, x, y) => { let (p, q) = (put_in(a, x, to, away)?, put_in(a, y, to, away)?); if (p, q) == (x, y) { t } else { x86::tv_term::bin(a, op, p, q, 8) } }
                Node::Low(n, x) => { let p = put_in(a, x, to, away)?; if p == x { t } else { x86::tv_term::low(a, n, p) } }
                Node::Load(n, x) => { let p = put_in(a, x, to, away)?; if p == x { t } else { intern(a, Node::Load(n, p)) } }
                Node::Can(w, x, n) => { let (p, q) = (put_in(a, x, to, away)?, put_in(a, n, to, away)?); if (p, q) == (x, n) { t } else { intern(a, Node::Can(w, p, q)) } }
                Node::Live(x, n) => { let (p, q) = (put_in(a, x, to, away)?, put_in(a, n, to, away)?); if (p, q) == (x, n) { t } else { intern(a, Node::Live(p, q)) } }
            })
        }
        let old = std::mem::take(&mut r.facts);
        for (n, f) in old.into_iter().enumerate() {
            if self.not.contains(&n) { continue; }
            let Some(t) = put_in(&mut r.a, f.t, &moved, &away) else { continue };
            if matches!(r.a.ns[t], Node::Const(_)) || r.facts.iter().any(|g| g.t == t) { continue; }
            r.facts.push(Fact { t, v: f.v });
        }
        for (o, ws) in self.hi.iter().enumerate() {
            for (i, h) in ws.iter().enumerate() {
                let CK::Int(t) = r.st.obs[o].cs[i].k else { continue };
                if matches!(r.a.ns[t], Node::Const(_)) { continue; }
                // one number: MIR has it, and so has the register, where the code has not the number in it instead
                if h.0 != 0 && h.0 == h.1 + 1 {
                    let z = konst(&mut r.a, h.1);
                    r.st.obs[o].cs[i].k = CK::Int(z);
                    r.facts.retain(|f| f.t != t);
                    r.facts.push(Fact { t, v: h.1 });
                    continue;
                }
                if h.1 != 0 {
                    let z = konst(&mut r.a, h.1);
                    let l = x86::tv_term::bin(&mut r.a, Op::Lt, t, z, 8);
                    if !matches!(r.a.ns[l], Node::Const(_)) && !r.facts.iter().any(|f| f.t == l) { r.facts.push(Fact { t: l, v: 0 }); }
                }
                if h.0 == 0 { continue; }
                let z = konst(&mut r.a, h.0);
                let l = x86::tv_term::bin(&mut r.a, Op::Lt, t, z, 8);
                if !matches!(r.a.ns[l], Node::Const(_)) && !r.facts.iter().any(|f| f.t == l) { r.facts.push(Fact { t: l, v: 1 }); }
            }
        }
        r
    }
}

/// Whether the callee's activation at `h` is the cut `c`, or would be with places for the locals that are lent to it.
pub fn right(h: &x86::ef_walk::Hit, c: &Stop) -> bool {
    let mut a = Arena { ns: h.a.ns.clone() };
    let fs = &h.facts;
    let ids = entry_ids(&mut a, h);
    let Some((d, _)) = x86::ef_match::called_from(&a, &h.m) else { return true };
    let _ = d;
    let mut i2 = ids.clone();
    // the variables of the cut are what the node has there
    let mut own = vec![None; c.nv];
    for (o, p) in pairs(h, c) { for (x, y) in c.st.obs[o].cs.iter().zip(&h.st.obs[p].cs) { if let (CK::Int(t) | CK::Word(t), CK::Int(u) | CK::Word(u)) = (x.k, y.k) { if let Node::Var(v) = c.a.ns[t] { if v >= V_CUT { own[v - V_CUT] = Some(u); } } } } }
    let zero = konst(&mut a, 0);
    i2.extend(own.into_iter().map(|x| x.unwrap_or(zero)));
    for (o, p) in pairs(h, c) {
        let (x, y) = (&c.st.obs[o], &h.st.obs[p]);
        if x.cs.len() != y.cs.len() { return false; }
        let cs = x.cs.iter().zip(&y.cs).map(|(x, y)| match (x.k, y.k) {
            (CK::Word(t), CK::Own { .. }) => { let r = match c.a.ns[t] { Node::Var(v) if v < V_CUT => ids[v], _ => return *x }; if x86::ef_match::past(&a, r, V_RSP).is_some() { Ck { n: x.n, k: CK::Any } } else { *x } }
            _ => *x,
        }).collect();
        if !ob_join(&c.a, &Ob { cs, live: x.live, al: x.al, pos: 0 }, &i2, Ghost::assume_new(), &mut a, fs, y, &vec![]) { return false; }
    }
    facts_join(&c.a, &c.facts, &i2, Ghost::assume_new(), &mut a, fs)
}
