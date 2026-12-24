//! The producer of cuts (docs/x86/design.md §8.5). Nothing here is trusted: `tv_seg::segment` checks what it proposes, and a wrong cut is refused.
//!
//! A cut joins a MIR block to a machine address. For a choice of one such pair per loop, both sides are run from the entry to the pairs, and the state
//! that arrives is taken as the cut; then from each cut around its loop, and what arrives is joined with what arrived before, until nothing changes.
//! The join of the arrivals, position by position (registers, stack slots, locals): a term over the entry's variables that is the same in all
//! stays; the others become variables, one for all positions that hold the same term in each arrival, or a sum over another's variable.
//! The facts of the cut are those of an arrival, said of the cut's variables, that every arrival knows.
use ctmir::interp_val::CVal;
use ctmir::mir::*;
use std::collections::BTreeMap;
use x86::isa::*;
use x86::tv_cut::{inst, Cut, Src, IDEPTH};
use x86::tv_mt::{mt, sf_clone, ML, MT};
use x86::tv_mx::{ms_clone, simp};
use x86::tv_run::{no_gh, Cx};
use x86::tv_step::{sym_step, Go};
use x86::tv_sym::*;
use x86::tv_term::*;

const VC: usize = V_CUT;

/// A state that comes to a cut, over the arena of the segment it comes from.
pub struct Arr { a: Arena, m: MS, f: SF, facts: Vec<Fact> }

fn fcl(f: &[Fact]) -> Vec<Fact> { f.iter().map(|x| Fact { t: x.t, v: x.v }).collect() }

fn succ(b: &Body, i: usize) -> Vec<usize> {
    match &b.blocks[i].terminator.kind {
        TerminatorKind::Goto { target } => vec![*target as usize],
        TerminatorKind::SwitchInt { targets, .. } => targets.branches.iter().map(|x| x.1 as usize).chain([targets.otherwise as usize]).collect(),
        TerminatorKind::Call { target: Some(t), .. } => vec![*t as usize],
        TerminatorKind::Assert { target, .. } | TerminatorKind::Drop { target, .. } => vec![*target as usize],
        _ => vec![],
    }
}

/// The cycles of the graph without the blocks `cut`: its strongly connected components that hold an edge, in the order the entry reaches them.
fn sccs(b: &Body, cut: &[usize]) -> Vec<Vec<usize>> {
    let n = b.blocks.len();
    let reach = |from: usize| {
        let (mut seen, mut w) = (vec![false; n], vec![from]);
        while let Some(i) = w.pop() {
            for t in succ(b, i) { if !seen[t] && !cut.contains(&t) { seen[t] = true; w.push(t); } }
        }
        seen
    };
    let r: Vec<Vec<bool>> = (0..n).map(|i| if cut.contains(&i) { vec![false; n] } else { reach(i) }).collect();
    let mut order = vec![];
    let (mut seen, mut w) = (vec![false; n], std::collections::VecDeque::from([0]));
    seen[0] = true;
    while let Some(i) = w.pop_front() { order.push(i); for t in succ(b, i) { if !seen[t] { seen[t] = true; w.push_back(t); } } }
    let (mut out, mut done) = (vec![], vec![false; n]);
    for &i in &order {
        if done[i] || !r[i][i] { continue; }
        let c: Vec<usize> = order.iter().copied().filter(|&j| r[i][j] && r[j][i]).collect();
        for &j in &c { done[j] = true; }
        out.push(c);
    }
    out
}

/// The addresses that jumps back go to, in the order of the code.
fn heads(code: &[u8], at: u64, size: u64) -> Vec<u64> {
    let (mut p, mut v) = (0usize, vec![]);
    while p < size as usize {
        let Some((i, l)) = x86::decode::decode(&code[p..p + 15], at + p as u64) else { break };
        let t = match i { Instr::Jmp { t: Target::Direct(t) } => Some(t), Instr::Jcc { t, .. } => Some(t), _ => None };
        if let Some(t) = t { if t >= at && t <= at + p as u64 { v.push(t); } }
        p += l;
    }
    v.sort();
    v.dedup();
    v
}

// ---- the arrivals ----

pub struct Pair { pub bb: usize, pub pc: u64 }

/// What the runs from a cut come to: the arrivals at each pair, or the reason a run stops short of one.
struct Runs<'a, 'b> { cx: &'a Cx<'b>, pairs: &'a [Pair], out: Vec<(usize, Arr)>, steps: u32, why: Option<String> }

impl Runs<'_, '_> {
    fn fail(&mut self, s: String) { if self.why.is_none() { self.why = Some(s); } }

    fn leaves(&mut self, a: &mut Arena, t: &MT, fs: &mut Vec<Fact>, m0: &MS) {
        if self.why.is_some() { return; }
        match t {
            MT::Ev(_, t) => self.leaves(a, t, fs, m0),
            MT::If(c, t, e) => for (v, x) in [(1, t), (0, e)] {
                let n = fs.len();
                x86::tv_mx::add_fact(a, fs, *c, v);
                self.leaves(a, x, fs, m0);
                fs.truncate(n);
            },
            MT::End(l @ (ML::At(..) | ML::Call(_))) => {
                if let ML::At(bb, _) = l { if !self.pairs.iter().any(|p| p.bb == *bb) { return self.fail(format!("no pair for block {bb}")); } }
                self.run(a, fs, ms_clone(m0, m0.pc), l, true);
            },
            MT::End(_) => {},
        }
    }

    /// Runs the machine to the pair of `l`'s block, or through the call `l` and on.
    fn run(&mut self, a: &mut Arena, fs: &Vec<Fact>, mut m: MS, l: &ML, mut first: bool) {
        let with = |a: &Arena, t: usize, v: u64| { let mut g = fcl(fs); x86::tv_mx::add_fact(a, &mut g, t, v); g };
        loop {
            if self.why.is_some() { return; }
            match l {
                ML::At(bb, f) => {
                    let k = self.pairs.iter().position(|p| p.bb == *bb).unwrap();
                    if !first && m.pc == self.pairs[k].pc {
                        if m.log.len() > 0 { return self.fail("a store before the cut".into()); }
                        self.out.push((k, Arr { a: Arena { ns: a.ns.clone() }, m, f: sf_clone(f), facts: fcl(fs) }));
                        return;
                    }
                },
                ML::Call(c) => if let Some(k) = x86::tv_call::callee(self.cx, c, m.pc) {
                    return match past(self.cx, a, fs, &m, c, k) {
                        Ok((m2, t, mut fs2)) => self.leaves(a, &t, &mut fs2, &m2),
                        Err(w) => self.fail(format!("call of {:x}: {w}", m.pc)),
                    };
                },
                _ => {},
            }
            first = false;
            if self.steps == 0 { return self.fail("steps".into()); }
            self.steps -= 1;
            if let Some(f) = x86::tv_memcall::routine(self.cx.mt, m.pc) {
                match x86::tv_memcall::after_mem(self.cx, a, fs, &m, f) { Some((m2, _)) => m = m2, None => return self.fail("a byte routine's arguments".into()) }
                continue;
            }
            if let Some((t, ks)) = x86::tv_case::cases(self.cx, a, fs, &m) {
                for v in ks { let g = with(a, t, v); self.run(a, &g, ms_clone(&m, m.pc), l, false); }
                return;
            }
            let pc = m.pc;
            let o = pc.wrapping_sub(self.cx.sym) as usize;
            if o + 15 > self.cx.code.len() { return self.fail(format!("calls {pc:x}, of which there is no row or not the MIR run's")); }
            let Some((i, n)) = x86::decode::decode(&self.cx.code[o..o + 15], pc) else { return self.fail("undecoded".into()) };
            match sym_step(a, self.cx.stk, &self.cx.gs, fs, &mut m, &i, n as u64) {
                None => return self.fail(format!("refused at {pc:x} under {}", fs.iter().map(|f| format!("{}={:x}", term(a, f.t), f.v)).collect::<Vec<_>>().join(" "))),
                Some((Go::Ret, _)) => return self.fail(format!("returns before the cut under {}", fs.iter().map(|f| format!("{}={:x}", term(a, f.t), f.v)).collect::<Vec<_>>().join(" "))),
                Some((Go::On, _)) => {},
                Some((Go::Br { c, t, f: e }, _)) => match x86::tv_case::decide(a, fs, c) {
                    Some(v) => m.pc = if v == 1 { t } else { e },
                    None => {
                        for (v, to) in [(1, t), (0, e)] { let g = with(a, c, v); self.run(a, &g, ms_clone(&m, to), l, false); }
                        return;
                    },
                },
            }
        }
    }
}

/// The state after the call `c` of row `k` that `m` has come to, as `tv_call::mx_call` makes it, and what is left of the MIR run.
pub fn past(cx: &Cx, a: &mut Arena, fs: &Vec<Fact>, m: &MS, c: &x86::tv_kont::CL, k: usize) -> Result<(MS, MT, Vec<Fact>), &'static str> {
    use crate::proof_off;
    let sg = &cx.sigs[k];
    let s = x86::tv_callee::enter_row(cx, sg, a, fs, m, &c.cf).ok_or("the callee's entry")?;
    let v = x86::tv_call::fresh_var(a).ok_or("no variable")?;
    let mw = x86::tv_wrote::put_all(a, &cx.gs, cx.stk, proof_off(), m, &sg.gs, &s.ps, v + 16, proof_off()).ok_or("what the callee wrote")?;
    let (ar, r0) = x86::tv_res::area_x(&sg.rk, &sg.gs, &s.ps, v + 16, &mw.g, proof_off()).ok_or("the result's area")?;
    let m2 = x86::tv_call::state_x(a, cx.stk, &mw, s.off, s.ra, v, r0);
    let sl = x86::tv_back::back_slots(cx.x, &c.ks, a, sg, &s.ps, v + 16).ok_or("what `&mut` arguments hold after it")?;
    let cg = x86::tv_res::result(a, &sg.rk, m2.g[0], m2.g[2], ar).ok_or("the result")?;
    let cg = x86::tv_sym::SF { locals: cg.locals, slots: sl };
    let mut fs2 = fcl(fs);
    fs2.append(&mut x86::tv_back::told_x(a, sg, proof_off(), proof_off(), &cg));
    let t = x86::tv_mt::resume(cx.x, cx.bi, cx.b, cx.stops, &c.ks, a, &mut fs2, cg, 400).ok_or("the MIR run after it")?;
    Ok((m2, t, fs2))
}

// ---- the join ----

/// `t` with its sums collected.
fn sum(a: &mut Arena, t: usize) -> usize {
    let mut l = x86::tv_lin::Lin { ts: vec![], k: 0 };
    x86::tv_lin::add_to(a, &mut l, t, 1, 12);
    let mut r = None;
    for (t, c) in l.ts {
        let c = konst(a, c);
        let m = bin(a, Op::Mul, t, c, 8);
        r = Some(match r { None => m, Some(r) => bin(a, Op::Add, r, m, 8) });
    }
    let k = konst(a, l.k);
    match r { None => k, Some(r) => bin(a, Op::Add, r, k, 8) }
}

/// `t` holds no variable of a cut.
fn entry_only(a: &Arena, t: usize) -> bool {
    match a.ns[t] {
        Node::Var(k) => k < VC,
        Node::Const(_) => true,
        Node::Bin(_, x, y) => entry_only(a, x) && entry_only(a, y),
        Node::Low(_, x) | Node::Load(_, x) => entry_only(a, x),
        Node::Can(..) | Node::Live(..) => false,
    }
}

/// The new cut under construction.
struct Join<'a> {
    xs: &'a [Arr],
    a: Arena,
    /// the terms of a class, one per arrival, and the cut's term for it; `None` while no place to read it from is known
    cls: BTreeMap<Vec<usize>, usize>,
    src: Vec<Src>,
    /// classes to say others by: their terms and their variable
    base: Vec<(Vec<usize>, usize)>,
}

impl Join<'_> {
    /// The same term over the entry's variables in every arrival.
    fn fixed(&mut self, ts: &[usize]) -> Option<usize> {
        let mut r = None;
        for (x, t) in self.xs.iter().zip(ts) {
            if !entry_only(&x.a, *t) { return None; }
            let y = inst(&x.a, *t, &vec![], &mut self.a, IDEPTH)?;
            if *r.get_or_insert(y) != y { return None; }
        }
        r
    }

    /// The class as `k * v + d` of another class `v`, with `d` fixed or a class.
    fn affine(&mut self, ts: &[usize]) -> Option<usize> {
        for b in 0..self.base.len() {
            let (vs, var) = (self.base[b].0.clone(), self.base[b].1);
            for n in [1u8, 2, 4] {
                let ls: Vec<Option<usize>> = self.xs.iter().zip(&vs).map(|(x, v)| find_low(&x.a, n, *v)).collect();
                if ls.iter().zip(ts).all(|(l, t)| *l == Some(*t)) { return Some(low(&mut self.a, n, var)); }
            }
            for k in [1u64, 2, 4, 8, 16, 32, u64::MAX, 2u64.wrapping_neg(), 4u64.wrapping_neg(), 8u64.wrapping_neg()] {
                let mut ds = vec![];
                let mut as_: Vec<Arena> = vec![];
                for ((x, v), t) in self.xs.iter().zip(&vs).zip(ts) {
                    let mut a = Arena { ns: x.a.ns.clone() };
                    let c = konst(&mut a, k);
                    let p = bin(&mut a, Op::Mul, *v, c, 8);
                    let d = bin(&mut a, Op::Sub, *t, p, 8);
                    let d = simp(&mut a, &x.facts, d, 32);
                    ds.push(sum(&mut a, d));
                    as_.push(a);
                }
                let mut r = None;
                let same = as_.iter().zip(&ds).all(|(a, d)| entry_only(a, *d) && inst(a, *d, &vec![], &mut self.a, IDEPTH).is_some_and(|y| *r.get_or_insert(y) == y));
                let d = if same { r } else { self.base.iter().find(|(w, _)| *w == ds).map(|x| x.1) };
                if let Some(d) = d {
                    let c = konst(&mut self.a, k);
                    let p = bin(&mut self.a, Op::Mul, var, c, 8);
                    return Some(bin(&mut self.a, Op::Add, p, d, 8));
                }
            }
        }
        None
    }

    fn place(&mut self, ts: Vec<usize>, src: Option<Src>) -> Option<usize> {
        if let Some(t) = self.fixed(&ts) { return Some(t); }
        if let Some(t) = self.cls.get(&ts) { return Some(*t); }
        if let Some(t) = self.affine(&ts) { self.cls.insert(ts, t); return Some(t); }
        let s = src?;
        let t = intern(&mut self.a, Node::Var(VC + self.src.len()));
        self.src.push(s);
        self.cls.insert(ts.clone(), t);
        self.base.push((ts, t));
        Some(t)
    }

    fn value(&mut self, vs: Vec<&SV>, src: Option<usize>) -> Option<SV> {
        let ints = |g: &dyn Fn(&SV) -> Option<usize>| vs.iter().map(|v| g(v)).collect::<Option<Vec<usize>>>();
        match vs[0] {
            SV::Int(_) => { let ts = ints(&|v| if let SV::Int(t) = v { Some(*t) } else { None })?; self.place(ts, src.map(Src::Loc)).map(SV::Int) },
            SV::C(CVal::Unit) => vs.iter().all(|v| matches!(v, SV::C(CVal::Unit))).then_some(SV::C(CVal::Unit)),
            SV::Wide(..) => {
                let l = ints(&|v| if let SV::Wide(t, _) = v { Some(*t) } else { None })?;
                let h = ints(&|v| if let SV::Wide(_, t) = v { Some(*t) } else { None })?;
                Some(SV::Wide(self.place(l, None)?, self.place(h, None)?))
            },
            SV::Arr { w, .. } => {
                let p = ints(&|v| if let SV::Arr { p, w: x, .. } = v { (x == w).then_some(*p) } else { None })?;
                let n = ints(&|v| if let SV::Arr { n, .. } = v { Some(*n) } else { None })?;
                Some(SV::Arr { p: self.place(p, None)?, n: self.place(n, None)?, w: *w })
            },
            SV::Shr(_) => {
                let ws = vs.iter().map(|v| if let SV::Shr(b) = v { Some(&**b) } else { None }).collect::<Option<Vec<_>>>()?;
                Some(SV::Shr(Box::new(self.value(ws, None)?)))
            },
            SV::Tup(x) => {
                let mut r = vec![];
                for i in 0..x.len() { let ws = vs.iter().map(|v| if let SV::Tup(y) = v { y.get(i) } else { None }).collect::<Option<Vec<_>>>()?; r.push(self.value(ws, None)?); }
                Some(SV::Tup(r))
            },
            SV::Adt(d, x) => {
                let mut r = vec![];
                if !vs.iter().all(|v| matches!(v, SV::Adt(e, _) if e == d)) { return None; }
                for i in 0..x.len() { let ws = vs.iter().map(|v| if let SV::Adt(_, y) = v { y.get(i) } else { None }).collect::<Option<Vec<_>>>()?; r.push(self.value(ws, None)?); }
                Some(SV::Adt(*d, r))
            },
            _ => None,
        }
    }

    /// The term `t` of arrival `x`, said of the cut's variables. `open`: a comparison is said by its operands, though a variable holds its result.
    fn said(&mut self, x: usize, t: usize, open: bool) -> Option<usize> {
        let ar = &self.xs[x].a;
        if open && matches!(ar.ns[t], Node::Bin(Op::Lt | Op::Eq, _, _)) {} else if let Some((_, v)) = self.base.iter().find(|(ts, _)| ts[x] == t && !matches!(ar.ns[t], Node::Const(_))) { return Some(*v); }
        match ar.ns[t] {
            Node::Var(k) => (k < VC).then(|| intern(&mut self.a, Node::Var(k))),
            Node::Const(c) => Some(konst(&mut self.a, c)),
            Node::Bin(op, u, v) => { let u = self.said(x, u, open)?; let v = self.said(x, v, open)?; Some(bin(&mut self.a, op, u, v, 8)) },
            Node::Low(n, u) => { let u = self.said(x, u, open)?; Some(low(&mut self.a, n, u)) },
            Node::Load(n, u) => { let u = self.said(x, u, open)?; Some(load(&mut self.a, n, u)) },
            Node::Can(..) | Node::Live(..) => None,
        }
    }
}

fn find_low(a: &Arena, n: u8, v: usize) -> Option<usize> { a.ns.iter().position(|x| matches!(x, Node::Low(m, u) if *m == n && *u == v)) }

fn join(xs: &[Arr], bb: usize, pc: u64) -> Cut {
    let mut j = Join { xs, a: Arena { ns: (0..VC).map(Node::Var).collect() }, cls: BTreeMap::new(), src: vec![], base: vec![] };
    let n = xs[0].f.locals.len();
    // the ints first, so that they are what the others are said by
    let mut ls: Vec<Option<SV>> = (0..n).map(|_| None).collect();
    let ints: Vec<usize> = (0..n).filter(|i| matches!(xs[0].f.locals[*i], SV::Int(_))).collect();
    for &i in &ints { ls[i] = j.value(xs.iter().map(|x| &x.f.locals[i]).collect(), Some(i)); }
    let g: Vec<usize> = (0..16).map(|k| j.place(xs.iter().map(|x| x.m.g[k]).collect(), Some(Src::Reg(k))).unwrap()).collect();
    let mut stk = vec![];
    for s in &xs[0].m.stk {
        let ts: Option<Vec<usize>> = xs.iter().map(|x| x.m.stk.iter().find(|t| t.off == s.off && t.n == s.n).map(|t| t.t)).collect();
        if let Some(t) = ts.and_then(|ts| j.place(ts, Some(Src::Stk(s.off, s.n)))) { stk.push(Slot { off: s.off, n: s.n, t }); }
    }
    for i in 0..n { if !ints.contains(&i) { ls[i] = j.value(xs.iter().map(|x| &x.f.locals[i]).collect(), None); } }
    let locals = ls.into_iter().enumerate().map(|(i, v)| v.unwrap_or(SV::Free(i))).collect();
    // facts of any arrival that all know
    let mut facts: Vec<Fact> = vec![];
    for x in 0..xs.len() {
        for (f, open) in xs[x].facts.iter().flat_map(|f| [(f, false), (f, true)]) {
            let Some(t) = j.said(x, f.t, open) else { if std::env::var("TV_FACTS").is_ok() { println!("    arrival {x} cannot say {}", term(&xs[x].a, f.t)); } continue };
            if matches!(j.a.ns[t], Node::Const(_)) || facts.iter().any(|g| g.t == t) { continue; }
            let c = Cut { a: Arena { ns: j.a.ns.clone() }, m: empty(pc), f: SF { locals: vec![], slots: vec![] }, bb, facts: vec![], src: vec![], fl: vec![] };
            let show = std::env::var("TV_FACTS").is_ok();
            if xs.iter().enumerate().all(|(k, y)| {
                let ids: Vec<usize> = j.base.iter().map(|b| b.0[k]).collect();
                let mut a = Arena { ns: y.a.ns.clone() };
                let r = inst(&c.a, t, &ids, &mut a, IDEPTH).and_then(|z| known(&a, &y.facts, z).or_else(|| x86::tv_ord::ord(&a, &y.facts, z))) == Some(f.v);
                if show && !r { println!("    not in arrival {k}: {}={} ({:?})", term(&c.a, t), f.v, inst(&c.a, t, &ids, &mut a, IDEPTH).map(|z| term(&a, z))); }
                r
            }) { facts.push(Fact { t, v: f.v }); }
        }
    }
    let fl = (0..VC + j.src.len()).map(|k| k < 4).collect();
    Cut { a: j.a, m: MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk, pc, hs: vec![], log: vec![], x: vec![] },
        f: SF { locals, slots: sf_clone(&xs[0].f).slots }, bb, facts, src: j.src, fl }
}

fn empty(pc: u64) -> MS { MS { g: vec![], fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: vec![], pc, hs: vec![], log: vec![], x: vec![] } }

fn key(c: &Cut) -> String { print(c) }

fn cut_clone(c: &Cut) -> Cut {
    let src = c.src.iter().map(|s| match s { Src::Reg(k) => Src::Reg(*k), Src::Stk(o, n) => Src::Stk(*o, *n), Src::Loc(k) => Src::Loc(*k) }).collect();
    Cut { a: Arena { ns: c.a.ns.clone() }, m: ms_clone(&c.m, c.m.pc), f: sf_clone(&c.f), bb: c.bb, facts: fcl(&c.facts), src, fl: c.fl.clone() }
}

/// The function to print every try of.
fn loud() -> Option<u64> { std::env::var("TV_ONLY").ok().and_then(|n| u64::from_str_radix(&n, 16).ok()) }

/// The cuts for `pairs`, `cut0` first, or how far they came and why no further.
fn settle(cx: &Cx, cut0: &Cut, pairs: &[Pair]) -> Result<Vec<Cut>, (usize, String)> {
    let mut cuts: Vec<Option<Cut>> = vec![Some(cut_clone(cut0))];
    cuts.extend(pairs.iter().map(|_| None));
    // what arrives at pair k from cut c
    let mut from: BTreeMap<(usize, usize), Vec<Arr>> = BTreeMap::new();
    let mut work = std::collections::VecDeque::from([0usize]);
    let mut rounds = 0;
    while let Some(c) = work.pop_front() {
        rounds += 1;
        if rounds > 12 * cuts.len() { return Err((rounds, "does not settle".into())); }
        let cu = cuts[c].as_ref().unwrap();
        let mut a = Arena { ns: cu.a.ns.clone() };
        for k in 0..VC + cu.src.len() { intern(&mut a, Node::Var(k)); }
        let mut facts = fcl(&cu.facts);
        let Some(t) = mt(cx.x, cx.bi, cx.b, cx.stops, &mut a, &mut facts, sf_clone(&cu.f), cu.bb, true, 400) else { return Err((rounds, format!("MIR side from cut {c}"))) };
        let mut r = Runs { cx, pairs, out: vec![], steps: 20_000, why: None };
        r.leaves(&mut a, &t, &mut facts, &cu.m);
        if let Some(w) = r.why { if loud() == Some(cx.sym) && c > 0 { println!("  FROM {}", print(cu)); } return Err((rounds, format!("from cut {c}: {w}"))); }
        let mut by: BTreeMap<usize, Vec<Arr>> = BTreeMap::new();
        for (k, x) in r.out { by.entry(k).or_default().push(x); }
        for (k, xs) in by {
            from.insert((k, c), xs);
            let all: Vec<Arr> = from.iter().filter(|(x, _)| x.0 == k).flat_map(|(_, v)| v.iter().map(|x| Arr { a: Arena { ns: x.a.ns.clone() }, m: ms_clone(&x.m, x.m.pc), f: sf_clone(&x.f), facts: fcl(&x.facts) })).collect();
            if all.len() > 40 { return Err((rounds, "too many arrivals".into())); }
            let new = join(&all, pairs[k].bb, pairs[k].pc);
            if cuts[k + 1].as_ref().map_or(true, |o| key(o) != key(&new)) {
                cuts[k + 1] = Some(new);
                if !work.contains(&(k + 1)) { work.push_back(k + 1); }
            }
        }
    }
    cuts.into_iter().collect::<Option<Vec<Cut>>>().ok_or((rounds, "a cut nothing reaches".into()))
}

/// Prints what of the segment from cut `c` does not check.
fn explain(cx: &Cx, cuts: &Vec<Cut>, c: usize) {
    crate::STEPS.set(20_000);
    let cu = &cuts[c];
    let mut a = Arena { ns: cu.a.ns.clone() };
    for k in 0..VC + cu.src.len() { intern(&mut a, Node::Var(k)); }
    let mut facts = fcl(&cu.facts);
    let Some(t) = mt(cx.x, cx.bi, cx.b, cx.stops, &mut a, &mut facts, sf_clone(&cu.f), cu.bb, true, 400) else { return println!("  WHY the MIR side") };
    crate::leaves(&mut a, &t, &mut facts, &mut |a, fs, l| {
        let mut gs = fcl(fs);
        if x86::tv_mx::mx(cx, cuts, a, &mut gs, ms_clone(&cu.m, cu.m.pc), l, x86::tv_seg::X_FUEL).is_some() { return; }
        let said = |a: &Arena, fs: &[Fact]| fs.iter().map(|f| format!("{}={:x}", term(a, f.t), f.v)).collect::<Vec<_>>().join(" ");
        println!("  WHY {} under {}", match l { ML::At(b, _) => format!("the way to bb{b}"), ML::Ret(_) => "a return".into(), ML::Call(_) => "a call".into(), _ => "?".into() }, said(a, fs));
        if let ML::Ret(f) = l { println!("    MIR returns {}", value(a, &f.locals[0])); }
        let ML::At(bb, _) = l else { return crate::trace(a, fs, cx, ms_clone(&cu.m, cu.m.pc), l, &mut vec![]) };
        let Some(k) = cuts.iter().skip(1).position(|x| x.bb == *bb) else { return };
        let pairs: Vec<Pair> = cuts[1..].iter().map(|c| Pair { bb: c.bb, pc: c.m.pc }).collect();
        let mut r = Runs { cx, pairs: &pairs, out: vec![], steps: 20_000, why: None };
        r.run(a, fs, ms_clone(&cu.m, cu.m.pc), l, true);
        println!("    runs: {:?}", r.why);
        for (_, x) in r.out {
            let mut b = Arena { ns: x.a.ns.clone() };
            if x86::tv_cut::enter(&cuts[k + 1], cx.stk, &mut b, &x.facts, &x.m, &x.f).is_some() { continue; }
            println!("    does not enter: {} facts {}", print(&Cut { a: x.a, m: x.m, f: x.f, bb: *bb, facts: vec![], src: vec![], fl: vec![] }), said(&b, &x.facts));
        }
    });
}

/// Cuts under which every segment checks, `cut0` first; or the best try's reason.
pub fn find(cx: &Cx, cut0: &Cut, size: u64) -> Result<Vec<Cut>, String> {
    let hs = heads(&cx.code, cx.sym, size);
    let loud = loud() == Some(cx.sym);
    if hs.is_empty() {
        // the compiler unrolled every loop: so does the MIR side
        let cuts = vec![cut_clone(cut0)];
        if x86::tv_seg::segment(cx, &cuts, 0).is_some() { return Ok(cuts); }
        if loud { explain(cx, &cuts, 0); }
        return Err("no jump back".into());
    }
    let mut best = (0, "nothing tried".to_string());
    let mut tries = 0;
    // one block for each cycle, then for what cycles are left without it
    let mut sets: Vec<Vec<usize>> = vec![vec![]];
    let mut full = vec![];
    while let Some(s) = sets.pop() {
        let cs = sccs(cx.b, &s);
        let Some(c) = cs.first() else { full.push(s); continue };
        if s.len() >= 3 || full.len() > 400 { continue; }
        for &b in c.iter().rev() { let mut t = s.clone(); t.push(b); sets.push(t); }
    }
    for s in full {
        let mut stops = vec![0];
        stops.extend(&s);
        let cx = Cx { stops: &stops, code: cx.code.clone(), gs: cx.gs.to_vec(), sigs: cx.sigs, pbs: cx.pbs, rk: cx.rk, en: cx.en, x: cx.x, b: cx.b, gh: no_gh(), ..*cx };
        let mut ix = vec![0; s.len()];
        'pcs: loop {
            tries += 1;
            if tries > 3000 { return Err(best.1); }
            let pairs: Vec<Pair> = s.iter().zip(&ix).map(|(bb, i)| Pair { bb: *bb, pc: hs[*i] }).collect();
            let at = || pairs.iter().map(|p| format!("bb{} {:x}", p.bb, p.pc)).collect::<Vec<_>>().join(", ");
            match settle(&cx, cut0, &pairs) {
                Ok(cuts) => {
                    let bad = (0..cuts.len()).find(|c| x86::tv_seg::segment(&cx, &cuts, *c).is_none());
                    if loud { println!("  CUT {}: settled, refused {bad:?}", at()); for c in &cuts[1..] { println!("  {}", print(c)); } if let Some(c) = bad { explain(&cx, &cuts, c); } }
                    match bad { None => return Ok(cuts), Some(c) => if best.0 < 1000 + c { best = (1000 + c, format!("settled at {}, segment {c} refused", at())); } }
                },
                Err((n, w)) => {
                    let n = n * 4 + if w.contains("MIR") { 0 } else if w.contains("before") || w.contains("leaves") { 1 } else { 2 };
                    if loud { println!("  CUT {}: {w}", at()); }
                    if best.0 < n { best = (n, format!("{}: {w}", at())); }
                },
            }
            for i in ix.iter_mut() { *i += 1; if *i < hs.len() { continue 'pcs; } *i = 0; }
            break;
        }
    }
    Err(best.1)
}

fn term(a: &Arena, t: usize) -> String { crate::show(a, t, 40) }

pub fn value(a: &Arena, v: &SV) -> String {
    match v {
        SV::Int(t) => term(a, *t),
        SV::Shr(b) => format!("&{}", value(a, b)),
        SV::Arr { p, n, w } => format!("[{};{};{w}]", term(a, *p), term(a, *n)),
        SV::Free(_) => "_".into(),
        SV::Tup(x) | SV::Adt(_, x) => format!("{{{}}}", x.iter().map(|v| value(a, v)).collect::<Vec<_>>().join(", ")),
        SV::C(_) => "()".into(),
        _ => "?".into(),
    }
}

fn print(c: &Cut) -> String {
    format!("bb{} {:x}: regs {}; stack {}; locals {}; facts {}", c.bb, c.m.pc, c.m.g.iter().enumerate().map(|(k, t)| format!("{k}:{}", term(&c.a, *t))).collect::<Vec<_>>().join(" "),
        c.m.stk.iter().map(|s| format!("{:x}/{}:{}", s.off, s.n, term(&c.a, s.t))).collect::<Vec<_>>().join(" "),
        c.f.locals.iter().enumerate().map(|(k, v)| format!("_{k}={}", value(&c.a, v))).collect::<Vec<_>>().join(" "),
        c.facts.iter().map(|f| format!("{}={:x}", term(&c.a, f.t), f.v)).collect::<Vec<_>>().join(" "))
}
