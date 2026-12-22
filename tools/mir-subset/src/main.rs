//! mir-subset: how much of what `main` reaches, outside panics, `ctmir::sem_eff` gives a meaning to. A measurement, not a
//! gate. It reads a dump of the whole program (scripts/x86-mir.sh), walks it from `main` through calls, drops, fn pointers
//! and vtables, and hands what it found to the verified checker (`ctmir::sem_eff_okx`) as the witness of
//! `sem_eff_ok::closed`. The walk decides nothing: a function, a block or a global it missed is a reason of the checker's.
//!
//! Usage: `mir-subset <dump.json> <out-file> [<image.txt>]`. The out-file has each function outside the subset with its reasons.
//! With image.txt (scripts/static-build.sh dump) it also sorts the executable's symbols: MIR of the set, MIR that only a
//! panic reaches, or none. One with none needs a contract on its instructions (`x86::asm`), so each is printed.
//! With a certificate and a policy it asks `ctmir::leak_xd::x_secrets` instead whether secrets stay secret, and exits 1 if not.
use ctmir::eval_tab::{ix_allocs, ix_calls, t_adt_row, t_drop_row, t_inst_idx, t_rigid, tabs, Tabs};
use ctmir::mir::*;
use ctmir::sem_eff_ok::Wit;
use ctmir::sem_eff_okx::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::process::exit;

mod leak;

fn die(msg: &str) -> ! {
    eprintln!("mir-subset: {msg}");
    exit(1)
}

fn text(b: &[u8]) -> String { String::from_utf8_lossy(b).into_owned() }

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

/// What a walk found: functions by index, rows of `allocs`, the instances pointers name.
#[derive(Default)]
struct Found { fns: BTreeSet<usize>, ga: BTreeSet<usize>, fp: BTreeSet<usize>, work: Vec<usize> }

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
    fn named(&mut self, cx: &Cx, j: usize) { if x_on(&cx.w.s, j) { self.call(j) } }
}

fn ty_name(cx: &Cx, t: Ty) -> String {
    if let Some(a) = t_adt_row(cx.m, cx.tb, t) { return text(&a.name); }
    match t_rigid(cx.m, cx.tb, t) {
        Some(RigidTy::Ref(_, p, _)) => format!("&{}", ty_name(cx, *p)),
        Some(RigidTy::RawPtr(p, _)) => format!("*{}", ty_name(cx, *p)),
        Some(RigidTy::Dynamic(_, _)) => format!("dyn (type {t})"),
        Some(r) => format!("{r:?}").split(['(', '{']).next().unwrap().to_string(),
        None => format!("type {t}"),
    }
}

/// The reason's line in the table, and its detail.
fn label(cx: &Cx, w: &Why) -> (String, String) {
    let m = cx.m;
    let inst = |i: usize| t_inst_idx(m, cx.tb, i).map(|j| &m.insts[j]);
    let (s, t): (&str, Vec<Ty>) = match *w {
        Why::NoBody(i) | Why::Leaf(i) => {
            let Some(x) = inst(i) else { return ("an instance that is not in the dump".into(), i.to_string()) };
            let s = match (&x.kind, w) {
                (_, Why::Leaf(_)) => "a leaf call at types it does not take",
                (InstanceKind::Intrinsic, _) => "an intrinsic without a meaning",
                _ if x.body.is_none() => "a foreign function (libc's, by the C ABI)",
                _ => "a function the walk missed",
            };
            return (s.into(), text(&x.name));
        }
        Why::Local(t) => ("a local or a type without a layout", vec![t]),
        Why::Value(t) => ("a value of a type without a meaning", vec![t]),
        Why::Sig => ("a frame", vec![]),
        Why::Deref(t) => ("a dereference", vec![t]),
        Why::Field(t) => ("a field", vec![t]),
        Why::Tail(t) => ("an unsized field", vec![t]),
        Why::Index(t) => ("an index", vec![t]),
        Why::Subslice(t) => ("a subslice of an array", vec![t]),
        Why::Downcast(t) => ("a downcast", vec![t]),
        Why::Proj => ("another projection", vec![]),
        Why::Global(t) => ("a constant that points to a TypeId, a foreign static or a function without a body", vec![t]),
        Why::Const(t) => ("another constant", vec![t]),
        Why::Checks => ("RuntimeChecks", vec![]),
        Why::Oper => ("another operand", vec![]),
        Why::Use(t) => ("an assignment between two types", vec![t]),
        Why::Wide(t) => ("an assignment to an unsized place", vec![t]),
        Why::Binary(t) => ("a binary operator", vec![t]),
        Why::Unary(t) => ("a unary operator", vec![t]),
        Why::IntCast(t) => ("an integer cast", vec![t]),
        Why::PtrCast(t) => ("a pointer cast", vec![t]),
        Why::Transmute(t) => ("a transmute", vec![t]),
        Why::Reify(t) => ("a fn pointer to a function without a body", vec![t]),
        Why::Unsize(t, u) => ("an unsizing of a pointer that is already wide", vec![t, u]),
        Why::Cast(t) => ("another cast", vec![t]),
        Why::Aggregate(t) => ("an aggregate", vec![t]),
        Why::Repeat(t) => ("an array repeat", vec![t]),
        Why::Borrow(t) => ("a borrow", vec![t]),
        Why::Address(t) => ("a raw borrow", vec![t]),
        Why::Len(t) => ("a length", vec![t]),
        Why::Discriminant(t) => ("a discriminant", vec![t]),
        Why::ThreadLocal => ("a thread-local static", vec![]),
        Why::Rvalue => ("another rvalue", vec![]),
        Why::Stmt => ("another statement", vec![]),
        Why::SetDiscr(t) => ("SetDiscriminant", vec![t]),
        Why::Copy(t) => ("copy_nonoverlapping", vec![t]),
        Why::Callee(t) => ("a callee the dump does not resolve", vec![t]),
        Why::Args(t) => ("the arguments of a rust-call or virtual call", vec![t]),
        Why::Drop(t) => ("a drop", vec![t]),
        Why::Switch(t) => ("a switch or an assertion", vec![t]),
        Why::Asm => ("inline assembly", vec![]),
        Why::Term => ("another terminator", vec![]),
        Why::Block => ("a block the walk missed", vec![]),
    };
    (s.into(), t.iter().map(|t| ty_name(cx, *t)).collect::<Vec<_>>().join(" to "))
}

fn cx_of<'a>(m: &'a MirCrate, tb: &'a Tabs, w: &'a Wit) -> Cx<'a> { x_cx(m, tb, w).unwrap_or_else(|| die("too many types")) }

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (dump, out, image, cert) = match &args[..] {
        [d, o] => (d, o, None, None),
        [d, o, i] => (d, o, Some(i), None),
        [d, o, i, c, p] => (d, o, Some(i), Some((c, p))),
        _ => die("usage: mir-subset <dump.json> <out-file> [<image.txt> [<certificate.json> <policy.txt>]]"),
    };
    let bytes = std::fs::read(dump).unwrap_or_else(|e| die(&format!("{dump}: {e}")));
    let json = ctmir::json::parse(&bytes).unwrap_or_else(|| die(&format!("{dump} does not parse")));
    let m = ctmir::schema::decode(json).unwrap_or_else(|| die(&format!("{dump} does not decode")));
    let tb = tabs(&m).unwrap_or_else(|| die("an id past the tables' cap"));

    // the largest witness: every function with a body, the memory whose pointers all have a meaning, the types that can be read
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
        let c = cx_of(&m, &tb, &w);
        let bad: Vec<usize> = (0..w.ga.len()).filter(|&k| w.ga[k] && !matches!(&m.allocs[k].alloc, GlobalAlloc::Memory(a) if x_alloc_st(&c, a))).collect();
        if bad.is_empty() { break; }
        for k in bad { w.ga[k] = false; }
    }
    for r in 1.. {
        let c = cx_of(&m, &tb, &w);
        let new: Vec<usize> = (0..w.nd.len()).filter(|&t| w.nd[t] == 0 && x_norm(&c, t, r)).collect();
        if new.is_empty() { break; }
        for t in new { w.nd[t] = r; }
    }

    let mains: Vec<usize> = (0..m.insts.len()).filter(|&j| matches!(&text(&m.insts[j].name)[..], "os::main" | "os_static::rt_start")).collect();
    let [main] = mains[..] else { die(&format!("{} functions are os::main or os_static::rt_start", mains.len())) };
    let mut f = Found::default();
    f.call(main);
    let c = cx_of(&m, &tb, &w);
    while let Some(j) = f.work.pop() {
        let Some(b) = &m.insts[j].body else { continue };
        for k in 0..b.blocks.len() { if w.rs[j][k] { f.block(&c, b, &b.blocks[k]) } }
    }

    // the witness of what was found, and the checker's answer on it
    let w = Wit {
        s: (0..w.s.len()).map(|j| f.fns.contains(&j)).collect(),
        ga: (0..w.ga.len()).map(|k| f.ga.contains(&k)).collect(),
        fp: (0..w.fp.len()).map(|i| f.fp.contains(&i)).collect(),
        ..w
    };
    let cx = cx_of(&m, &tb, &w);
    if !x_nd(&cx) || !x_ga(&cx) || !x_fp(&cx) { die("the walk's types, globals or fn pointers are not closed") }
    let (mut table, mut list, mut good) = (BTreeMap::<String, (usize, BTreeMap<String, usize>)>::new(), String::new(), 0);
    for &j in &f.fns {
        let why: BTreeSet<_> = x_fn(&cx, j).iter().map(|y| label(&cx, y)).collect();
        if why.is_empty() { good += 1; continue; }
        writeln!(list, "{}", text(&m.insts[j].name)).unwrap();
        for (s, d) in &why { writeln!(list, "    {s}: {d}").unwrap(); }
        for s in why.iter().map(|y| &y.0).collect::<BTreeSet<_>>() { table.entry(s.clone()).or_default().0 += 1; }
        for (s, d) in why { *table.get_mut(&s).unwrap().1.entry(d).or_default() += 1; }
    }
    println!("mir-subset: from {} {} functions, {} of them named by {} pointers' globals or casts; {good} in the subset, {} outside", text(&m.insts[main].name), f.fns.len(), f.fp.len(), f.ga.len(), f.fns.len() - good);
    let mut rows: Vec<_> = table.into_iter().collect();
    rows.sort_by_key(|r| std::cmp::Reverse(r.1 .0));
    for (s, (n, d)) in rows {
        println!("{n:6} {s}");
        let mut d: Vec<_> = d.into_iter().collect();
        d.sort_by_key(|r| std::cmp::Reverse(r.1));
        for (t, n) in d.iter().take(40) { println!("       {n:6} {t}"); }
    }
    if good == f.fns.len() {
        if !x_runs_ok(&cx, main) { die("every function passes but the set is not closed") }
        println!("mir-subset: the set is closed (x_runs_ok): no run of {} ends in Unsup", text(&m.insts[main].name));
    }
    if let Some((c, p)) = cert { if !leak::check(&cx, main, c, p) { exit(1) } return; }
    if let Some(p) = image {
        let lines = std::fs::read_to_string(p).unwrap_or_else(|e| die(&format!("{p}: {e}")));
        let (mut own, mut panic, mut none, mut seen) = (0, 0, vec![], BTreeSet::new());
        for l in lines.lines() {
            let c: Vec<&str> = l.split(' ').collect();
            let [_, _, sym, id] = c[..] else { die(&format!("{p}: {l}")) };
            match id.parse().ok().and_then(|i| t_inst_idx(&m, &tb, i)) {
                Some(j) if m.insts[j].body.is_some() => if f.fns.contains(&j) { own += 1; seen.insert(j); } else { panic += 1 },
                _ => none.push(sym),
            }
        }
        println!("mir-subset: the executable's {} symbols: {own} have a body in the set, {panic} one that only a panic reaches, {} none: {}", own + panic + none.len(), none.len(), none.join(" "));
        println!("mir-subset: {} functions of the set have no symbol: LLVM inlined them", f.fns.len() - seen.len());
    }
    // what the program's own functions call in the standard library: Verus has a contract of each, and no proof of it
    let std = |j: usize| matches!(&text(&m.insts[j].krate)[..], "core" | "alloc" | "std");
    let mut calls = BTreeMap::<String, (usize, BTreeSet<String>)>::new();
    for &j in f.fns.iter().filter(|&&j| !std(j)) {
        let b = m.insts[j].body.as_ref().unwrap_or_else(|| die("a function of the set without a body"));
        for k in (0..b.blocks.len()).filter(|&k| w.rs[j][k]) {
            let TerminatorKind::Call { func, target, .. } = &b.blocks[k].terminator.kind else { continue };
            let Some(r) = x_oper(&cx, b, func).ok().and_then(|t| ix_calls(&m, &tb, t)) else { continue };
            let Some(i) = m.calls[r].resolved.and_then(|i| t_inst_idx(&m, &tb, i)) else { continue };
            if !std(i) || x_panics(&m.insts[i]) && target.is_none() { continue }
            let e = calls.entry(text(&m.calls[r].def_name)).or_default();
            e.0 += 1;
            e.1.insert(text(&m.insts[i].name));
        }
    }
    println!("mir-subset: the program's own code calls {} functions of the standard library by name", calls.len());
    let mut lib = String::new();
    for (d, (n, is)) in &calls { writeln!(lib, "{n} {d}\n    {}", is.iter().cloned().collect::<Vec<_>>().join("\n    ")).unwrap(); }
    let p = format!("{out}.std");
    std::fs::write(&p, lib).unwrap_or_else(|e| die(&format!("{p}: {e}")));
    std::fs::write(out, list).unwrap_or_else(|e| die(&format!("{out}: {e}")));
}
