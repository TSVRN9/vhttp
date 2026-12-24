//! The walk over the MIR and the machine together (docs/x86/calls.md §2.4a) on functions of the shipped executable (`X86_STATIC`: the file, `TV_STATIC`: `target/static`, from
//! `scripts/static-build.sh dump`). That what it accepts is right is proved; that it accepts the server's functions is not, and is tested here.

use std::collections::BTreeMap;

use x86::ef_reads::Tables;
use x86::ef_table::{table, walk_all};
use x86::ef_walk::{Lg, Sort};
use x86::elf::Image;
mod known;
mod walks;
use walks::*;

struct In { m: ctmir::mir::MirCrate, img: Image, ss: Vec<Sym> }

fn load() -> Option<In> {
    let (Ok(x), Ok(d)) = (std::env::var("X86_STATIC"), std::env::var("TV_STATIC")) else { eprintln!("skipped: X86_STATIC or TV_STATIC is not set"); return None };
    let m = ctmir::schema::decode(ctmir::json::parse(&std::fs::read(format!("{d}/mir/mir-os_static-bin.json")).unwrap()).expect("parse")).expect("decode");
    let ss = syms(&m, &std::fs::read_to_string(format!("{d}/mir/image.txt")).unwrap());
    Some(In { img: x86::elf::read_elf(&std::fs::read(x).unwrap()).expect("read_elf"), m, ss })
}

/// Functions that call none and have no loop: which the walk takes, and where it refuses.
#[test]
fn functions_without_calls() {
    let Some(In { m, img, ss }) = load() else { return };
    const N: usize = 4;
    let (all, slow) = (std::env::var("ALL").is_ok(), std::env::var("SLOW").is_ok());
    let start = std::time::Instant::now();
    let one = |t: usize| {
        let tb = ctmir::eval_tab::tabs(&m).expect("tabs");
        let rd = x86::ef_means::readable(&m, &tb, &ctmir::sem_eff_search::largest(&m, &tb).unwrap()).expect("readable");
        let k = known::constants(&m, &img);
        let globs = (0..m.allocs.len()).map(|j| 0x200_0000_0000_0000 + ((j as u64) << 20) + k.copy.iter().find(|c| c.0 == j).map_or(0, |c| c.1 % 4096)).collect();
        let cx = || ctmir::sem_eff_xt::x_cx(&m, ctmir::sem_eff_xm::XEnv { globs, base: 0, lim: 0, script: vec![], strict: false, num: true }).expect("tables");
        let cx = cx();
        assert!(ctmir::sem_eff_idem::x_fit(&cx));
        let mut z = cx;
        let ds = dies(&img, &ss);
        let (mut ok, mut why, mut n) = (0, BTreeMap::<String, Vec<String>>::new(), 0);
        let (only, all) = (std::env::var("ONLY").ok(), all);
        let r = Tables { rd: rd.clone(), k: known::again(&k) };
        if slow { eprintln!("ready after {:?}", start.elapsed()); }
        for (nth, s) in ss.iter().enumerate() {
            if nth % N != t { continue; }
            if only.as_ref().is_some_and(|o| !s.name.contains(o.as_str())) { continue; }
            let is = dis(&bytes(&img, s.at, s.size), s.at);
            use x86::isa::{Instr, Target};
            let far = |t: u64| t < s.at || t >= s.at + s.size;
            if !all && is.iter().any(|(p, i)| match i {
                Instr::Call { t: Target::Direct(t) } | Instr::Jmp { t: Target::Direct(t) } => (far(*t) || t <= p) && !ds.contains(t),
                Instr::Call { .. } | Instr::Jmp { .. } => true,
                Instr::Jcc { t, .. } => far(*t) || t <= p,
                _ => false,
            }) { continue; }
            n += 1;
            let (mut u, cut) = match row(&z, &img, s, 0) { Ok(x) => x, Err(e) => { why.entry(e.into()).or_default().push(s.name.clone()); continue } };
            u.g.stops = ds.clone();
            let t = match table(z, Tables { rd: rd.clone(), k: known::again(&k) }, &img, vec![u], vec![], vec![cut], ds.clone(), 10_000) { Ok(t) => t, Err(e) => panic!("{}: {}", s.name, bad(e)) };
            let mut lg = Lg { left: 0, why: vec![], keep: true, at: None };
            let t0 = std::time::Instant::now();
            if walk_all(&t, 5_000, if all { 400 } else { 20_000 }, &mut lg) { ok += 1; if slow { eprintln!("{:?} {}", t0.elapsed(), s.name); } } else {
                if slow && t0.elapsed().as_millis() > 500 { eprintln!("{:?} {} size {}", t0.elapsed(), s.name, s.size); }
                let w = last(&lg).map_or("no reason".into(), |w| format!("{} at block {} of {}", sort(w.sort), w.bb, w.inst));
                if let (true, Some(w)) = (std::env::var("SHOW").is_ok(), last(&lg)) {
                    let b = z_body(&m, w.inst);
                    let k = &b.blocks[w.bb];
                    eprintln!("{} {:x} {}: {} {}", s.name, w.pc, sort(w.sort), String::from_utf8_lossy(&m.insts[w.inst].name), w.bb);
                    for x in &k.statements { eprintln!("    {:?}", x.kind); }
                    eprintln!("    {:?}", k.terminator.kind);
                }
                if only.is_some() { eprintln!("{} {:?}", s.name, lg.why.iter().map(|w| format!("{:x} {} {} {}", w.pc, w.inst, w.bb, sort(w.sort))).collect::<Vec<_>>()); }
                if let (true, Some(l), Some((mut a, f, st))) = (all, last(&lg).copied(), lg.at.take()) {
                    let i = is.iter().find(|x| x.0 == l.pc).map(|x| x.1);
                    let mach = match i { Some(Instr::Call { .. }) => "call", Some(Instr::Jmp { .. }) => "jump", Some(Instr::Jcc { .. }) => "branch", Some(Instr::Ret) => "ret", _ => "step" };
                    let w = if matches!(l.sort, Sort::Block) { refused(&r, &mut a, &t.c, f, st) } else { sort(l.sort).into() };
                    why.entry(format!("{mach} / {w}")).or_default().push(format!("{:x} {} {} {}", l.pc, l.inst, l.bb, s.name));
                } else { why.entry(w.split(" at").next().unwrap().into()).or_default().push(format!("{w}, {}", s.name)); }
            }
            z = t.c;
        }
        (ok, n, why)
    };
    let (mut ok, mut n, mut why) = (0, 0, BTreeMap::<String, Vec<String>>::new());
    std::thread::scope(|sc| {
        let hs: Vec<_> = (0..N).map(|t| { let one = &one; std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(sc, move || one(t)).unwrap() }).collect();
        for h in hs { let (a, b, w) = h.join().unwrap(); ok += a; n += b; for (k, v) in w { why.entry(k).or_default().extend(v); } }
    });
        eprintln!("{ok} of {n}");
        let mut why: Vec<_> = why.into_iter().collect();
        why.sort_by_key(|x| std::cmp::Reverse(x.1.len()));
        for (w, v) in &why { eprintln!("  {} {w}: {:#?}", v.len(), &v[..v.len().min(if all { 3 } else { 40 })]); }
}

/// The statement of the block that is refused, in short.
fn refused(r: &Tables, a: &mut x86::tv_term::Arena, c: &ctmir::sem_eff_xt::Cx, mut f: Vec<x86::tv_term::Fact>, mut st: x86::ef_state::SSt) -> String {
    let (i, b) = st.frs.last().map(|x| (x.inst, x.bb)).unwrap();
    let bd = z_body(c.m, i);
    let short = |s: String| { let s = s.replace("Place ", "").replace("Constant(ConstOperand", "K("); s.split("local:").next().unwrap().split("ty: ").next().unwrap().chars().take(70).collect::<String>() };
    for k in &bd.blocks[b].statements {
        match x86::ef_block::stmt_x(r, a, c, bd, &f, st, &k.kind) {
            Some((f1, s1)) => { f = f1; st = s1; }
            None => return match &k.kind { ctmir::mir::StatementKind::Assign(_, rv) => short(format!("{rv:?}")), k => short(format!("{k:?}")) },
        }
    }
    if x86::ef_block::term_x(r, a, c, bd, &f, &st, &bd.blocks[b].terminator.kind).is_none() { return format!("T {}", format!("{:?}", bd.blocks[b].terminator.kind).split([' ', '{', '(']).next().unwrap()); }
    "nothing".into()
}

fn z_body(m: &ctmir::mir::MirCrate, i: usize) -> &ctmir::mir::Body { m.insts[i].body.as_ref().unwrap() }
/// Where the walk gave up: a refused return comes before the block that shows it was none.
fn last(lg: &Lg) -> Option<&x86::ef_walk::Why> { let w = lg.why.last()?; if lg.why.len() > 1 { let v = &lg.why[lg.why.len() - 2]; if matches!(v.sort, Sort::Gives | Sort::End) && (v.inst, v.bb) == (w.inst, w.bb) { return Some(v); } } Some(w) }
fn sort(s: Sort) -> &'static str { match s { Sort::Fuel => "fuel", Sort::Block => "a block", Sort::Panic => "a panic", Sort::Lost => "lost", Sort::Back => "returns to a site", Sort::End => "the last block", Sort::Gives => "the result" } }
fn bad(b: x86::ef_table::Bad) -> String { use x86::ef_table::Bad::*; match b { Fun(k) => format!("function {k}"), Site(k) => format!("site {k}"), Back(k) => format!("back {k}"), Cut(k) => format!("cut {k}"), Die => "dies".into() } }

/// The first steps of the function `STEPS`, side by side, to see why a walk stops.
#[test]
fn steps() {
    let Ok(name) = std::env::var("STEPS") else { return };
    let Some(In { m, img, ss }) = load() else { return };
    std::thread::Builder::new().stack_size(1 << 30).spawn(move || {
        let tb = ctmir::eval_tab::tabs(&m).expect("tabs");
        let rd = x86::ef_means::readable(&m, &tb, &ctmir::sem_eff_search::largest(&m, &tb).unwrap()).expect("readable");
        let k = known::constants(&m, &img);
        let globs = (0..m.allocs.len()).map(|j| 0x200_0000_0000_0000 + ((j as u64) << 20) + k.copy.iter().find(|c| c.0 == j).map_or(0, |c| c.1 % 4096)).collect();
        let c = ctmir::sem_eff_xt::x_cx(&m, ctmir::sem_eff_xm::XEnv { globs, base: 0, lim: 0, script: vec![], strict: false, num: true }).expect("tables");
        let r = Tables { rd, k };
        let s = ss.iter().find(|s| s.name.contains(&name)).unwrap();
        let (u, cut) = row(&c, &img, s, 0).unwrap();
        let x86::ef_cut::Stop { mut a, facts, mut m, st, .. } = cut;
        let mut ws = vec![(facts, st)];
        while ws.len() == 1 {
            let (f, st) = ws.pop().unwrap();
            let (i, b) = (st.frs.last().unwrap().inst, st.frs.last().unwrap().bb);
            let k = &z_body(c.m, i).blocks[b];
            eprintln!("-- block {b} of {i}\n    {:?}\n    {:?}", k.statements.iter().map(|x| &x.kind).collect::<Vec<_>>(), k.terminator.kind);
            let n = f.len();
            for f in &f { eprintln!("  fact {} = {}", term(&a, f.t), f.v); }
            for (k, o) in st.obs.iter().enumerate() { eprintln!("  ob {k} {}", o.cs.iter().map(|c| match c.k { x86::ef_val::CK::Un => format!("{}:un ", c.n), x86::ef_val::CK::Any => format!("{}:any ", c.n), x86::ef_val::CK::Int(t) => format!("{}:{} ", c.n, term(&a, t)), x86::ef_val::CK::Word(t) => format!("{}:word {} ", c.n, term(&a, t)), x86::ef_val::CK::Own { ob, off } => format!("{}:own {ob}+{} ", c.n, term(&a, off)) }).collect::<String>()); }
            let _ = n;
            let mut m1 = x86::tv_mx::ms_clone(&m, m.pc);
            loop {
                let pc = m1.pc;
                match x86::tv_glue::one(&u.g, &mut a, &f, &mut m1) { Some((x86::tv_step::Go::On, _)) => eprintln!("  {pc:x} on: rax {}", term(&a, m1.g[0])), x => { eprintln!("  {pc:x} {}", if x.is_some() { "goes" } else { "refused" }); break } }
            }
            m = x86::tv_mx::ms_clone(&m1, m1.pc);
            let Some((w, die)) = x86::ef_block::block_x(&r, &mut a, &c, &f, st) else { eprintln!("  no block"); break };
            eprintln!("  {} ways, {die}", w.len());
            ws = w.into_iter().map(|w| (w.facts, w.st)).collect();
        }
    }).unwrap().join().unwrap();
}

fn term(a: &x86::tv_term::Arena, t: usize) -> String {
    use x86::tv_term::Node::*;
    match a.ns[t] {
        Var(k) => format!("v{k}"),
        Const(c) => format!("{c:#x}"),
        Bin(o, x, y) => format!("({} {} {})", term(a, x), match o { x86::tv_term::Op::Add => "+", x86::tv_term::Op::Sub => "-", x86::tv_term::Op::Mul => "*", x86::tv_term::Op::Mulh => "*h", x86::tv_term::Op::Div => "/", x86::tv_term::Op::And => "&", x86::tv_term::Op::Or => "|", x86::tv_term::Op::Xor => "^", x86::tv_term::Op::Shl => "<<", x86::tv_term::Op::Shr => ">>", x86::tv_term::Op::Lt => "<", x86::tv_term::Op::Slt => "<s", x86::tv_term::Op::Eq => "==" }, term(a, y)),
        Low(n, x) => format!("low{n}({})", term(a, x)),
        Load(n, x) => format!("[{}]{n}", term(a, x)),
        Can(w, x, n) => format!("can{}({}, {})", if w { "w" } else { "r" }, term(a, x), term(a, n)),
    }
}
