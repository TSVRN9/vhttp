//! mir-subset: how much of what `main` reaches, outside panics, `ctmir::sem_eff` gives a meaning to. A measurement, not a
//! gate. It reads a dump of the whole program (scripts/x86-mir.sh), walks it from `main` through calls, drops, fn pointers
//! and vtables, and hands what it found to the verified checker (`ctmir::sem_eff_okx`) as the witness of
//! `sem_eff_ok::closed`. The walk decides nothing: a function, a block or a global it missed is a reason of the checker's.
//!
//! Usage: `mir-subset <dump.json> <out-file> [<image.txt>]`. The out-file has each function outside the subset with its reasons.
//! With image.txt (scripts/static-build.sh dump) it also sorts the executable's symbols: MIR of the set, MIR that only a
//! panic reaches, or none. One with none needs a contract on its instructions (`x86::asm`), so each is printed.
use ctmir::eval_tab::{ix_allocs, ix_calls, t_adt_row, t_drop_row, t_inst_idx, t_rigid, tabs, Tabs};
use ctmir::mir::*;
use ctmir::sem_eff_idem::x_fit;
use ctmir::sem_eff_ok::Wit;
use ctmir::sem_eff_okx::*;
use ctmir::sem_eff_search::{largest, walk};
use ctmir::sem_eff_xm::XEnv;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::process::exit;

fn die(msg: &str) -> ! {
    eprintln!("mir-subset: {msg}");
    exit(1)
}

fn text(b: &[u8]) -> String { String::from_utf8_lossy(b).into_owned() }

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
    let (dump, out, image) = match &args[..] {
        [d, o] => (d, o, None),
        [d, o, i] => (d, o, Some(i)),
        _ => die("usage: mir-subset <dump.json> <out-file> [<image.txt>]"),
    };
    let bytes = std::fs::read(dump).unwrap_or_else(|e| die(&format!("{dump}: {e}")));
    let json = ctmir::json::parse(&bytes).unwrap_or_else(|| die(&format!("{dump} does not parse")));
    let m = ctmir::schema::decode(json).unwrap_or_else(|| die(&format!("{dump} does not decode")));
    let tb = tabs(&m).unwrap_or_else(|| die("an id past the tables' cap"));

    let w = largest(&m, &tb).unwrap_or_else(|| die("too many types"));
    let mains: Vec<usize> = (0..m.insts.len()).filter(|&j| matches!(&text(&m.insts[j].name)[..], "os::main" | "os_static::rt_start")).collect();
    let [main] = mains[..] else { die(&format!("{} functions are os::main or os_static::rt_start", mains.len())) };
    let f = walk(&m, &tb, &w, main).unwrap_or_else(|| die("too many types"));
    let w = f.witness(w);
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
    // how the block step of the refinement proof (x86::ef_end_call, ef_end_drop) has to take each call and drop
    let mut ways = BTreeMap::<String, usize>::new();
    for &j in &f.fns {
        let Some(b) = m.insts[j].body.as_ref() else { continue };
        for k in (0..b.blocks.len()).filter(|&k| w.rs[j][k]) {
            let way = match &b.blocks[k].terminator.kind {
                TerminatorKind::Call { func, target, .. } => {
                    let t = x_oper(&cx, b, func).ok();
                    match t.and_then(|t| t_rigid(&m, &tb, t)) {
                        Some(RigidTy::FnPtr(_)) => "call through a fn pointer".to_string(),
                        _ => match t.and_then(|t| ix_calls(&m, &tb, t)).and_then(|r| m.calls[r].resolved).and_then(|i| t_inst_idx(&m, &tb, i)) {
                            None => "call of nothing the dump resolves".to_string(),
                            Some(i) => match (&m.insts[i].kind, &m.insts[i].body) {
                                (InstanceKind::Virtual { .. }, _) => "call through a vtable".to_string(),
                                (InstanceKind::Intrinsic, _) => format!("intrinsic {}", text(&m.insts[i].path)),
                                (_, None) => format!("no body {}", text(&m.insts[i].path)),
                                (_, Some(_)) if target.is_none() => "call that does not return".to_string(),
                                _ => "call of a body".to_string(),
                            },
                        },
                    }
                }
                TerminatorKind::Drop { place, .. } => match x_place(&cx, b, place) {
                    Ok(q) => match t_rigid(&m, &tb, q.ty) {
                        Some(RigidTy::Dynamic(_, _)) => "drop of a trait object".to_string(),
                        _ => match t_drop_row(&m, &tb, q.ty) { Some(d) => if d.empty { "drop without glue" } else if q.meta { "drop of glue, wide" } else { "drop of glue" }, None => "drop without a row" }.to_string(),
                    },
                    Err(_) => "drop of a place without a meaning".to_string(),
                },
                _ => continue,
            };
            *ways.entry(way).or_default() += 1;
        }
    }
    println!("mir-subset: the calls and drops of the set's reachable blocks");
    let mut ways: Vec<_> = ways.into_iter().collect();
    ways.sort_by_key(|r| std::cmp::Reverse(r.1));
    for (s, n) in ways { println!("{n:6} {s}"); }
    // what `sem_eff_idem` needs of the dump, and how often it saves the refinement proof a second copy of a value
    let c = ctmir::sem_eff_xt::x_cx(&m, XEnv { globs: Vec::new(), base: 0, lim: 0, script: Vec::new(), strict: false, num: false }).unwrap_or_else(|| die("too many types"));
    println!("mir-subset: a typed copy of a typed copy {}", if x_fit(&c) { "is the same (x_fit)" } else { "MAY DIFFER: x_fit refuses the layouts" });
    let (mut same, mut diff, mut asg, mut asgd) = (0, BTreeMap::<String, usize>::new(), 0, BTreeMap::<String, usize>::new());
    for &j in &f.fns {
        let Some(b) = m.insts[j].body.as_ref() else { continue };
        for k in (0..b.blocks.len()).filter(|&k| w.rs[j][k]) {
            for s in &b.blocks[k].statements {
                let StatementKind::Assign(p, Rvalue::Use(x, ..)) = &s.kind else { continue };
                let (Ok(q), Ok(t)) = (x_place(&cx, b, p), x_oper(&cx, b, x)) else { continue };
                if q.ty == t { asg += 1 } else { *asgd.entry(format!("{} to {}", ty_name(&cx, t), ty_name(&cx, q.ty))).or_default() += 1 }
            }
            let TerminatorKind::Call { func, args, .. } = &b.blocks[k].terminator.kind else { continue };
            let Some(r) = x_oper(&cx, b, func).ok().and_then(|t| ix_calls(&m, &tb, t)) else { continue };
            let Some(g) = m.calls[r].resolved.and_then(|i| t_inst_idx(&m, &tb, i)).and_then(|i| m.insts[i].body.as_ref()) else { continue };
            if g.spread_arg.is_some() || g.arg_count != args.len() { continue }
            for (i, a) in args.iter().enumerate() {
                let (Ok(t), u) = (x_oper(&cx, b, a), g.locals[i + 1].ty) else { continue };
                if t == u { same += 1 } else { *diff.entry(format!("{} to {}", ty_name(&cx, t), ty_name(&cx, u))).or_default() += 1 }
            }
        }
    }
    for (what, n, d) in [("arguments", same, diff), ("assignments", asg, asgd)] {
        println!("mir-subset: {n} {what} have the type of what they go to, {} another", d.values().sum::<usize>());
        let mut d: Vec<_> = d.into_iter().collect();
        d.sort_by_key(|r| std::cmp::Reverse(r.1));
        for (t, n) in d.iter().take(10) { println!("       {n:6} {t}"); }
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
