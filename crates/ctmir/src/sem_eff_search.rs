//! The search for the witness that `sem_eff_okx::x_closed` and `sem_eff_ready::x_ready` check: plain Rust, and nothing rests on it. It walks a dump from one
//! function through calls, drops, fn pointers and vtables. What it missed is a reason of the checker's.
use crate::eval_tab::{ix_allocs, ix_calls, t_drop_row, t_inst_idx, Tabs};
use crate::mir::*;
use crate::sem_eff_ok::Wit;
use crate::sem_eff_okx::*;
use std::collections::{BTreeMap, BTreeSet};

/// The blocks normal edges lead to from `t`.
fn succs(t: &TerminatorKind) -> Vec<usize> {
    match t {
        TerminatorKind::Goto { target } | TerminatorKind::Drop { target, .. } | TerminatorKind::Assert { target, .. } => vec![*target],
        TerminatorKind::SwitchInt { targets, .. } => targets.branches.iter().map(|b| b.1).chain([targets.otherwise]).collect(),
        TerminatorKind::Call { target, .. } => target.iter().copied().collect(),
        _ => vec![],
    }
}

fn blocks(b: &Body) -> Vec<bool> {
    let mut seen = vec![false; b.blocks.len()];
    let mut work = vec![0];
    while let Some(k) = work.pop() {
        if k < seen.len() && !std::mem::replace(&mut seen[k], true) { work.extend(succs(&b.blocks[k].terminator.kind)); }
    }
    seen
}

/// What a walk found: functions by index, rows of `allocs`, the instances pointers name, and who calls whom by name.
#[derive(Default)]
pub struct Found { pub fns: BTreeSet<usize>, pub ga: BTreeSet<usize>, pub fp: BTreeSet<usize>, calls: BTreeSet<(usize, usize)>, at: usize, work: Vec<usize> }

impl Found {
    fn call(&mut self, j: usize) { if self.fns.insert(j) { self.work.push(j); } }

    /// A pointer to instance `i`.
    fn point(&mut self, cx: &Cx, i: InstanceDef) {
        if let (true, Some(j)) = (x_on(&cx.w.fp, i), t_inst_idx(cx.m, cx.tb, i)) { self.fp.insert(i); self.call(j); }
    }

    /// A pointer to allocation `id`, and what its memory points to.
    fn global(&mut self, cx: &Cx, id: AllocId) {
        let Some(k) = ix_allocs(cx.m, cx.tb, id) else { return };
        let k = match &cx.m.allocs[k].alloc {
            GlobalAlloc::Function(j) => return if let Some(i) = x_fn_alloc(j) { self.point(cx, i) },
            GlobalAlloc::VTable(_, _) => k + 1,
            _ => k,
        };
        if x_on(&cx.w.ga, k) && self.ga.insert(k) {
            if let GlobalAlloc::Memory(a) = &cx.m.allocs[k].alloc { for p in &a.provenance.ptrs { self.global(cx, p.1) } }
        }
    }

    fn oper(&mut self, cx: &Cx, x: &Operand) {
        if let Operand::Constant(c) = x {
            if let ConstantKind::Allocated(a) = &c.const_.kind { for p in &a.provenance.ptrs { self.global(cx, p.1) } }
        }
    }

    fn rvalue(&mut self, cx: &Cx, b: &Body, rv: &Rvalue) {
        match rv {
            Rvalue::Use(x, _) | Rvalue::UnaryOp(_, x) | Rvalue::Repeat(x, _) => self.oper(cx, x),
            Rvalue::BinaryOp(_, x, y) | Rvalue::CheckedBinaryOp(_, x, y) => { self.oper(cx, x); self.oper(cx, y) }
            Rvalue::Aggregate(_, xs) => xs.iter().for_each(|x| self.oper(cx, x)),
            Rvalue::Cast(ck, x, to) => {
                self.oper(cx, x);
                let (CastKind::PointerCoercion(pc), Ok(t)) = (ck, x_oper(cx, b, x)) else { return };
                match pc {
                    PointerCoercion::ReifyFnPointer(_) | PointerCoercion::ClosureFnPointer(_) => if let Some(i) = x_reified(cx, t) { self.point(cx, i) },
                    PointerCoercion::Unsize => if let (Some(p), Some(q)) = (x_inner(cx, t, cx.tf), x_inner(cx, *to, cx.tf)) {
                        if let Some(k) = x_vtable_for(cx, p, q) { self.global(cx, cx.m.allocs[k].id) }
                    },
                    _ => {}
                }
            }
            _ => {}
        }
    }

    fn block(&mut self, cx: &Cx, b: &Body, k: &BasicBlock) {
        for s in &k.statements {
            match &s.kind {
                StatementKind::Assign(_, rv) => self.rvalue(cx, b, rv),
                StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => self.oper(cx, x),
                StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => [&c.src, &c.dst, &c.count].iter().for_each(|x| self.oper(cx, x)),
                _ => {}
            }
        }
        match &k.terminator.kind {
            TerminatorKind::SwitchInt { discr: x, .. } | TerminatorKind::Assert { cond: x, .. } => self.oper(cx, x),
            TerminatorKind::Drop { place, .. } => {
                let Ok(q) = x_place(cx, b, place) else { return };
                if let Some(d) = t_drop_row(cx.m, cx.tb, q.ty) { if !d.empty { if let Some(j) = t_inst_idx(cx.m, cx.tb, d.glue) { self.named(cx, j) } } }
            }
            TerminatorKind::Call { func, args, target, .. } => {
                self.oper(cx, func);
                args.iter().for_each(|x| self.oper(cx, x));
                let Ok(t) = x_oper(cx, b, func) else { return };
                let Some(r) = ix_calls(cx.m, cx.tb, t) else { return };
                let Some(j) = cx.m.calls[r].resolved.and_then(|i| t_inst_idx(cx.m, cx.tb, i)) else { return };
                if !(x_panics(&cx.m.insts[j]) && target.is_none()) { self.named(cx, j) }
            }
            _ => {}
        }
    }

    /// A call of `insts[j]` by name; one without a body in the subset is the caller's reason.
    fn named(&mut self, cx: &Cx, j: usize) { if x_on(&cx.w.s, j) { self.calls.insert((self.at, j)); self.call(j) } }
}

/// The largest witness: every function with a body, the memory whose pointers all have a meaning, the types that can be read.
pub fn largest(m: &MirCrate, tb: &Tabs) -> Option<Wit> {
    let body = |x: &Inst| x.body.is_some() && matches!(x.kind, InstanceKind::Item | InstanceKind::Shim) && x_leaf_of(x).is_none();
    let ids = m.insts.iter().map(|x| x.id + 1).max().unwrap_or(0);
    let mut fp = vec![false; ids];
    for x in &m.insts { fp[x.id] = body(x); }
    let mut w = Wit {
        s: m.insts.iter().map(&body).collect(),
        rs: m.insts.iter().map(|x| x.body.as_ref().map_or(vec![], blocks)).collect(),
        ga: m.allocs.iter().map(|r| matches!(r.alloc, GlobalAlloc::Memory(_))).collect(),
        fp,
        nd: vec![0; m.tys.iter().map(|r| r.id + 1).max().unwrap_or(0)],
    };
    loop {
        let c = x_cx(m, tb, &w)?;
        let bad: Vec<usize> = (0..w.ga.len()).filter(|&k| w.ga[k] && !matches!(&m.allocs[k].alloc, GlobalAlloc::Memory(a) if x_alloc_st(&c, a))).collect();
        if bad.is_empty() { break; }
        for k in bad { w.ga[k] = false; }
    }
    for r in 1.. {
        let c = x_cx(m, tb, &w)?;
        let new: Vec<usize> = (0..w.nd.len()).filter(|&t| w.nd[t] == 0 && x_norm(&c, t, r)).collect();
        if new.is_empty() { break; }
        for t in new { w.nd[t] = r; }
    }
    Some(w)
}

/// The walk from `insts[root]` within `w`.
pub fn walk(m: &MirCrate, tb: &Tabs, w: &Wit, root: usize) -> Option<Found> {
    let mut f = Found::default();
    f.call(root);
    let c = x_cx(m, tb, w)?;
    while let Some(j) = f.work.pop() {
        let Some(b) = &m.insts[j].body else { continue };
        f.at = j;
        for k in 0..b.blocks.len() { if w.rs[j][k] { f.block(&c, b, &b.blocks[k]) } }
    }
    Some(f)
}

impl Found {
    /// The witness of what was found.
    pub fn witness(&self, w: Wit) -> Wit {
        Wit {
            s: (0..w.s.len()).map(|j| self.fns.contains(&j)).collect(),
            ga: (0..w.ga.len()).map(|k| self.ga.contains(&k)).collect(),
            fp: (0..w.fp.len()).map(|i| self.fp.contains(&i)).collect(),
            ..w
        }
    }

    /// Of each function, the most locals alive in a call of it (`sem_eff_room::down`); 0 where it recurses, which the checker refuses.
    pub fn ranks(&self, m: &MirCrate) -> Vec<usize> {
        fn go(f: &Found, m: &MirCrate, j: usize, on: &mut BTreeSet<usize>, r: &mut BTreeMap<usize, usize>) -> Option<usize> {
            if let Some(k) = r.get(&j) { return Some(*k); }
            if !on.insert(j) { return None; }
            let mut k = 0;
            for (_, g) in f.calls.range((j, 0)..(j + 1, 0)) { k = k.max(go(f, m, *g, on, r)?); }
            let k = k + m.insts[j].body.as_ref()?.locals.len();
            on.remove(&j);
            r.insert(j, k);
            Some(k)
        }
        let (mut v, mut r) = (vec![0; m.insts.len()], BTreeMap::new());
        for &j in &self.fns { v[j] = go(self, m, j, &mut BTreeSet::new(), &mut r).unwrap_or(0); }
        v
    }
}
