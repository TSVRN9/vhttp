//! Which locals of a body MIR may still read: what a cut says of the others only keeps two ways apart. Nothing here is trusted: a cut that says `Any` of what is read after all is one that the walk
//! gets stuck from.
use ctmir::mir::*;
use std::collections::BTreeSet;
use x86::ef_state::{LK, SSt};
use x86::ef_val::{Ck, CK};

type Set = BTreeSet<usize>;

/// Of each block what is live at its start and before its terminator.
pub struct Lives(Vec<Option<Vec<[Set; 2]>>>);

fn index(p: &Place, s: &mut Set) { for e in &p.projection { if let ProjectionElem::Index(i) = e { s.insert(*i); } } }
fn read(p: &Place, s: &mut Set) { s.insert(p.local); index(p, s); }
fn oper(o: &Operand, s: &mut Set) { if let Operand::Copy(p) | Operand::Move(p) = o { read(p, s); } }
/// A place that is written: a whole local is dead before it.
fn write(p: &Place, s: &mut Set) { if p.projection.is_empty() { s.remove(&p.local); } else { read(p, s); } }

fn value(r: &Rvalue, s: &mut Set) {
    match r {
        Rvalue::Aggregate(_, v) => for o in v { oper(o, s) },
        Rvalue::BinaryOp(_, x, y) | Rvalue::CheckedBinaryOp(_, x, y) => { oper(x, s); oper(y, s); }
        Rvalue::Cast(_, o, _) | Rvalue::Repeat(o, _) | Rvalue::UnaryOp(_, o) | Rvalue::Use(o, _) => oper(o, s),
        Rvalue::AddressOf(_, p) | Rvalue::CopyForDeref(p) | Rvalue::Discriminant(p) | Rvalue::Len(p) | Rvalue::Ref(_, _, p) | Rvalue::Reborrow(_, _, p) => read(p, s),
        Rvalue::ThreadLocalRef(_) | Rvalue::Unknown(_) => {}
    }
}

fn body(b: &Body) -> Vec<[Set; 2]> {
    // what a pointer may lead to is read anywhere
    let mut told = Set::from([0]);
    let mut odd = false;
    for x in &b.blocks {
        for t in &x.statements { match &t.kind {
            StatementKind::Assign(_, Rvalue::Ref(_, _, p) | Rvalue::AddressOf(_, p) | Rvalue::Reborrow(_, _, p)) => if !p.projection.iter().any(|e| matches!(e, ProjectionElem::Deref)) { told.insert(p.local); },
            StatementKind::Unknown(_) | StatementKind::Assign(_, Rvalue::Unknown(_)) => odd = true,
            _ => {}
        } }
        match &x.terminator.kind { TerminatorKind::Drop { place, .. } => { told.insert(place.local); } TerminatorKind::InlineAsm { .. } | TerminatorKind::Unknown(_) => odd = true, _ => {} }
    }
    if odd { told = (0..b.locals.len()).collect(); }
    let mut v: Vec<[Set; 2]> = b.blocks.iter().map(|_| [told.clone(), told.clone()]).collect();
    loop {
        let mut new = false;
        for k in (0..b.blocks.len()).rev() {
            let x = &b.blocks[k];
            let mut s = told.clone();
            let mut to = |t: &usize, s: &mut Set| s.extend(v[*t][0].iter());
            match &x.terminator.kind {
                TerminatorKind::Goto { target } | TerminatorKind::Drop { target, .. } => to(target, &mut s),
                TerminatorKind::SwitchInt { discr, targets } => { for (_, t) in &targets.branches { to(t, &mut s); } to(&targets.otherwise, &mut s); oper(discr, &mut s); }
                TerminatorKind::Call { func, args, destination, target, .. } => { if let Some(t) = target { to(t, &mut s); } write(destination, &mut s); oper(func, &mut s); for o in args { oper(o, &mut s); } }
                TerminatorKind::Assert { cond, target, .. } => { to(target, &mut s); oper(cond, &mut s); }
                _ => {}
            }
            s.extend(told.iter());
            let term = s.clone();
            for t in x.statements.iter().rev() {
                match &t.kind {
                    StatementKind::Assign(p, r) => { write(p, &mut s); value(r, &mut s); }
                    StatementKind::SetDiscriminant { place, .. } | StatementKind::FakeRead(_, place) | StatementKind::PlaceMention(place) => read(place, &mut s),
                    StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => { s.remove(l); }
                    StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(o)) => oper(o, &mut s),
                    StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => { oper(&c.src, &mut s); oper(&c.dst, &mut s); oper(&c.count, &mut s); }
                    _ => {}
                }
            }
            s.extend(told.iter());
            let n = [s, term];
            if n != v[k] { v[k] = n; new = true; }
        }
        if !new { return v; }
    }
}

impl Lives {
    pub fn new(m: &MirCrate) -> Lives { Lives(m.insts.iter().map(|i| i.body.as_ref().map(body)).collect()) }

    /// Whether the function reads its argument `l`.
    pub fn asks(&self, inst: usize, l: usize) -> bool { self.0[inst].as_ref().is_none_or(|v| v[0][0].contains(&l)) }

    /// Of the locals that are not read again nothing is said, but that one has not been written: a callee that has just been entered has such.
    pub fn dim(&self, st: &mut SSt) {
        for i in 0..st.frs.len() {
            let f = &st.frs[i];
            let Some(v) = &self.0[f.inst] else { continue };
            // one that waits for a call goes on where that returns to; the last is at the start of its block or at its end
            let mut on: Set = match st.frs.get(i + 1) { Some(g) => match g.next { Some(n) => v[n][0].clone(), None => Set::new() }, None => v[f.bb][0].iter().chain(v[f.bb][1].iter()).copied().collect() };
            on.insert(0);
            for l in 0..f.locs.len() {
                if on.contains(&l) { continue; }
                if let LK::Priv(o) = st.frs[i].locs[l] { for c in &mut st.obs[o].cs { if c.n > 0 && !matches!(c.k, CK::Un) { *c = Ck { n: c.n, k: CK::Any }; } } }
            }
        }
    }
}
