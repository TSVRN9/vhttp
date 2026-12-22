//! The census of the shipped `.text`: which function symbols the segment checker accepts without cuts, and what stops the others.
//! `TV_DUMPS=<mir-a.json,mir-b.json> TV_OS=<binary> TV_SYMS=<nm -S --demangle's text symbols, "addr size t name">
//! cargo test --release -p x86 --test tv_survey -- --nocapture`; skipped when unset. It asserts nothing.
//! `TV_TRACE=<hex address>` also runs that symbol's code under the facts of every end of its MIR tree and prints where each run stops.
//! `TV_IMAGE=<target/static/mir/image.txt>`, which names each symbol's MIR body, goes before the names.
//! One line per symbol, `reason: name`, then the tally. A symbol in several dumps counts by the furthest it gets in one.
use ctmir::eval_tab::{t_inst_body, t_int_ty, t_layout, t_rigid, tabs, Tabs};
use ctmir::json::parse;
use ctmir::mir::*;
use ctmir::policy::parse_manifests;
use ctmir::schema::decode;
use std::collections::BTreeMap;
use x86::decode::decode as dis;
use x86::elf::read_elf;
use x86::isa::Instr;
use x86::tv_cut::Cut;
use x86::tv_mir::sym_entry;
use x86::tv_mt::{mt, Mx};
use x86::tv_entry::entry_of;
use x86::tv_mx::Cx;
use x86::tv_seg::segment;
use x86::tv_step::{sym_step, Go};
use x86::tv_sym::{Rg, MS, SFl};
use x86::tv_term::{intern, Arena, Fact, Node, Op};

fn arena() -> Arena { Arena { ns: (0..20).map(Node::Var).collect() } }

fn ms(pc: u64) -> MS {
    let mut g: Vec<usize> = (4..20).collect();
    g[4] = 3;
    MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: vec![], pc, log: vec![], x: vec![] }
}

/// The checker recurses along paths, so a large function needs more stack than a test thread has.
#[test]
fn survey() { std::thread::Builder::new().stack_size(4 << 30).spawn(all).unwrap().join().unwrap() }

fn all() {
    let (Ok(ds), Ok(os), Ok(sy)) = (std::env::var("TV_DUMPS"), std::env::var("TV_OS"), std::env::var("TV_SYMS")) else { return };
    let img = read_elf(&std::fs::read(os).unwrap()).expect("elf");
    let mut syms: BTreeMap<String, Vec<(u64, u64)>> = BTreeMap::new();
    // address -> (how far it got, reason, line)
    let mut best: BTreeMap<u64, (usize, String, String)> = BTreeMap::new();
    let skip = std::env::var("TV_SKIP").unwrap_or_default(); // a name left out
    for l in std::fs::read_to_string(sy).unwrap().lines() {
        let p: Vec<&str> = l.splitn(4, ' ').collect();
        if p.len() < 4 || !p[2].eq_ignore_ascii_case("t") || !skip.is_empty() && p[3].contains(&skip) { continue; }
        let (at, size) = (u64::from_str_radix(p[0], 16).unwrap(), u64::from_str_radix(p[1], 16).unwrap());
        best.entry(at).or_insert((0, "no MIR body of that name".into(), format!("{} ({size:#x} bytes)", p[3])));
        syms.entry(canon(p[3])).or_default().push((at, size));
    }
    let man = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/ct-driver/manifest.txt");
    let pol = parse_manifests(&vec![std::fs::read(man).unwrap()]).ok().expect("policy");
    // instance (its `id` in the dump) -> its symbols
    let image: Option<BTreeMap<usize, Vec<u64>>> = std::env::var("TV_IMAGE").ok().map(|p| {
        let mut r: BTreeMap<usize, Vec<u64>> = BTreeMap::new();
        for l in std::fs::read_to_string(p).unwrap().lines() {
            let f: Vec<&str> = l.split(' ').collect();
            if let Ok(i) = f[3].parse() { r.entry(i).or_default().push(u64::from_str_radix(f[0], 16).unwrap()); }
        }
        r
    });
    let sizes: BTreeMap<u64, u64> = syms.values().flatten().copied().collect();
    let best = std::sync::Mutex::new(best);
    let jobs = std::env::var("TV_JOBS").ok().and_then(|n| n.parse().ok()).unwrap_or(4);
    for d in ds.split(',') {
        let Some(j) = parse(&std::fs::read(d).unwrap()) else { continue };
        let Some(m) = decode(j) else { println!("{d}: no decode"); continue };
        let Some(tb) = tabs(&m) else { println!("{d}: no tabs"); continue };
        let mut work = vec![];
        for (i, inst) in m.insts.iter().enumerate() {
            let name = String::from_utf8_lossy(&inst.name).into_owned();
            let ats: Vec<(u64, u64)> = match &image {
                Some(im) => im.get(&(inst.id as usize)).into_iter().flatten().filter_map(|at| Some((*at, *sizes.get(at)?))).collect(),
                None => syms.get(&canon(&name)).cloned().unwrap_or_default(),
            };
            let Some(b) = t_inst_body(&m, &tb, i) else { continue };
            for (at, size) in ats { work.push((i, name.clone(), b, at, size)); }
        }
        let next = std::sync::atomic::AtomicUsize::new(0);
        std::thread::scope(|s| for _ in 0..jobs {
            std::thread::Builder::new().stack_size(4 << 30).spawn_scoped(s, || while let Some((i, name, b, at, size)) = work.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                let t0 = std::time::Instant::now();
                let (rank, why, more) = one(&img, &m, &tb, &pol, *i, b, *at, *size);
                if t0.elapsed().as_secs() >= 5 { println!("SLOW {:?} {at:#x} {name}: {why}", t0.elapsed()); }
                let mut best = best.lock().unwrap();
                if best.get(at).map_or(true, |x| x.0 < rank) {
                    best.insert(*at, (rank, why, format!("{name} ({size:#x} bytes) {more}")));
                }
            }).unwrap();
        });
    }
    let best = best.into_inner().unwrap();
    let mut tally: BTreeMap<String, usize> = BTreeMap::new();
    for (at, (_, why, line)) in &best {
        println!("{why}: {at:#x} {line}");
        *tally.entry(why.clone()).or_default() += 1;
    }
    let mut t: Vec<(usize, String)> = tally.into_iter().map(|(k, n)| (n, k)).collect();
    t.sort_by(|x, y| y.cmp(x));
    println!("TALLY of {}", best.len());
    for (n, k) in t { println!("TALLY {n:5} {k}"); }
}

/// rustc's and the demangler's spelling of one path: `core` and `alloc` as `std`, no lifetimes, no angle brackets.
fn canon(n: &str) -> String {
    let n = n.replace("'_, ", "").replace("<'_>", "").replace("'_", "").replace("::<", "<");
    let (mut r, mut i) = (String::new(), 0);
    while i < n.len() {
        let at_start = !r.ends_with(|c: char| c == ':' || c == '_' || c.is_alphanumeric());
        let k = ["core::", "alloc::"].iter().find(|k| at_start && n[i..].starts_with(**k));
        if let Some(k) = k { r += "std::"; i += k.len(); continue; }
        let c = n[i..].chars().next().unwrap();
        r.push(c);
        i += c.len_utf8();
    }
    r.replace(['<', '>', ' '], "")
}

/// A cycle in the body's graph of blocks, panic paths left out by `mt` or not.
fn loops(b: &Body) -> bool {
    fn go(b: &Body, i: usize, st: &mut Vec<u8>) -> bool {
        if st[i] == 1 { return true; }
        if st[i] == 2 { return false; }
        st[i] = 1;
        let ts: Vec<usize> = match &b.blocks[i].terminator.kind {
            TerminatorKind::Goto { target } => vec![*target as usize],
            TerminatorKind::SwitchInt { targets, .. } => {
                let mut v: Vec<usize> = targets.branches.iter().map(|x| x.1 as usize).collect();
                v.push(targets.otherwise as usize);
                v
            },
            TerminatorKind::Call { target: Some(t), .. } => vec![*t as usize],
            TerminatorKind::Assert { target, .. } => vec![*target as usize],
            TerminatorKind::Drop { target, .. } => vec![*target as usize],
            _ => vec![],
        };
        let r = ts.into_iter().any(|t| go(b, t, st));
        st[i] = 2;
        r
    }
    go(b, 0, &mut vec![0; b.blocks.len()])
}

/// How far a row gets, why it stops, and details.
fn one(img: &x86::elf::Image, m: &MirCrate, tb: &Tabs, pol: &ctmir::policy::Policy, i: usize, b: &Body, at: u64, size: u64) -> (usize, String, String) {
    let g = img.segs.iter().find(|g| g.x && g.vaddr <= at && at < g.vaddr + g.data.len() as u64).unwrap();
    let o = (at - g.vaddr) as usize;
    let code = g.data[o..(o + size as usize + 15).min(g.data.len())].to_vec();
    let mut en = entry_of(m, tb, i);
    let mut roms = vec![];
    let gs = en.as_mut().map_or(&mut roms, |e| &mut e.gs);
    x86::tv_rom::roms(img, &code, at, gs);
    let gs = &gs.to_vec();
    let (mut p, mut bad) = (0, vec![]);
    while p < size as usize {
        let Some((ins, l)) = dis(&code[p..], at + p as u64) else { bad.push("undecoded".to_string()); break };
        let mut a2 = arena();
        if sym_step(&mut a2, 256, gs, &vec![], &mut ms(at + p as u64), &ins, l as u64).is_none() { bad.push(kind(&ins).to_string()); }
        p += l;
    }
    bad.sort();
    bad.dedup();
    let more = format!("{}[{}]", if loops(b) { "loop " } else { "" }, bad.join(" "));
    let Some(en) = en else {
        let tys: Vec<String> = (0..=b.arg_count).map(|k| ty(m, tb, b.locals[k].ty)).collect();
        return (1, "signature".into(), format!("{more} {} -> {}", tys[1..].join(", "), tys[0]));
    };
    let mut a = en.a;
    let mx = Mx { m, tb, pol };
    let Some(f) = sym_entry(m, tb, i, &mut a, en.args) else { return (2, "entry frame".into(), more) };
    let copy = || en.facts.iter().map(|x| Fact { t: x.t, v: x.v }).collect::<Vec<_>>();
    let mut a3 = Arena { ns: a.ns.clone() };
    let f3 = x86::tv_mt::sf_clone(&f);
    let mir = mt(&mx, b, &vec![], &mut a3, &mut copy(), f3, 0, true, 400).is_some();
    let mut m0 = ms(at);
    m0.g = (0..16).map(|k| intern(&mut a, Node::Var(if k == 4 { 3 } else { 4 + k }))).collect();
    let c = Cut { a, m: m0, f, bb: 0, facts: copy(), src: vec![], fl: (0..20).map(|k| k < 4).collect() };
    let cx = Cx { code, sym: at, stk: 256, rk: en.rk, en: en.ends, gs: en.gs };
    if std::env::var("TV_TRACE").ok().and_then(|n| u64::from_str_radix(&n, 16).ok()) == Some(at) {
        let mut at_ = Arena { ns: c.a.ns.clone() };
        if let Some(t) = mt(&mx, b, &vec![], &mut at_, &mut copy(), x86::tv_mt::sf_clone(&c.f), 0, true, 400) {
            leaves(&mut at_, &t, &mut copy(), &mut |a, fs, g| trace(a, fs, &cx, x86::tv_mx::ms_clone(&c.m, at), g));
        }
    }
    let (mut a4, f4) = (Arena { ns: c.a.ns.clone() }, x86::tv_mt::sf_clone(&c.f));
    if segment(&mx, b, &cx, &vec![c], 0).is_some() { return (9, "accepted".into(), more) }
    if loops(b) { return (3, "loop, needs the producer's cuts".into(), more) }
    if !mir {
        let mut why = None;
        let mut left = 3000;
        why_mir(&mx, b, &mut a4, f4, 0, 0, &mut left, &mut why);
        return (3, "MIR side".into(), format!("{more} WHY {}", why.unwrap_or("fuel".into())));
    }
    if !bad.is_empty() { return (4, "an instruction".into(), more) }
    (5, "both sides run, no match".into(), more)
}

/// Runs the MIR along every branch, without the facts, and says what is refused first. The frames at the returns.
fn why_mir(x: &Mx, b: &Body, a: &mut Arena, f: x86::tv_sym::SF, bb: usize, depth: usize, left: &mut usize, why: &mut Option<String>) -> Vec<x86::tv_sym::SF> {
    use x86::tv_mir::{sym_ret, sym_term, ST};
    let (mut work, mut out) = (vec![(bb, f)], vec![]);
    let short = |s: String| s.replace("projection: ", "").chars().take(230).collect::<String>();
    while let Some((bb, mut f)) = work.pop() {
        if *left == 0 || why.is_some() || depth > 30 { return out; }
        *left -= 1;
        let mut es = vec![];
        for s in &b.blocks[bb].statements {
            match x86::tv_mir_rv::e_stmt(x.m, x.tb, b, a, &mut f, s) {
                Some(_) => {},
                None => {
                    let t = match &s.kind { StatementKind::Assign(p, _) => ctmir::eval_tab::t_place_ty(x.m, x.tb, b, p).map_or("?".into(), |t| ty(x.m, x.tb, t)), _ => String::new() };
                    *why = Some(short(format!("stmt {t} <- {:?}", s.kind)));
                    return out;
                },
            }
        }
        let t = &b.blocks[bb].terminator.kind;
        match sym_term(x.m, x.tb, x.pol, b, a, &mut f, t, &mut es) {
            None => {
                let s = match t {
                    TerminatorKind::Call { func, args, .. } => format!("call {} ({})",
                        ctmir::eval_tab::t_callee_of(x.m, x.tb, func).map_or("?".into(), |(j, _)| String::from_utf8_lossy(&x.m.insts[j].name).into_owned()),
                        args.iter().map(|o| ctmir::eval_tab::t_op_ty(x.m, x.tb, b, o).map_or("?".into(), |t| ty(x.m, x.tb, t))).collect::<Vec<_>>().join(", ")),
                    t => format!("term {t:?}"),
                };
                *why = Some(short(s));
                return out;
            },
            Some(ST::To { to, .. }) => work.push((to, f)),
            Some(ST::Sw { br, other, .. }) => {
                for (_, t) in &br { work.push((*t, x86::tv_mt::sf_clone(&f))); }
                work.push((other, f));
            },
            Some(ST::Ret) => out.push(f),
            Some(ST::Dead) => {},
            Some(ST::Call { j, cf, to }) => {
                let Some(cb) = t_inst_body(x.m, x.tb, j) else { *why = Some("callee without a body".into()); return out };
                for g in why_mir(x, cb, a, cf, 0, depth + 1, left, why).into_iter().take(4) {
                    let mut f2 = x86::tv_mt::sf_clone(&f);
                    if !sym_ret(x.m, x.tb, a, &mut f2, t, &g, &mut es) { *why = Some(short(format!("return into {t:?}"))); return out; }
                    work.push((to, f2));
                }
            },
        }
    }
    out
}

/// Every end of the MIR tree with the facts on the way.
fn leaves(a: &mut Arena, t: &x86::tv_mt::MT, fs: &mut Vec<Fact>, f: &mut dyn FnMut(&mut Arena, &Vec<Fact>, &x86::tv_sym::SF)) {
    use x86::tv_mt::MT;
    match t {
        MT::Ev(_, t) => leaves(a, t, fs, f),
        MT::If(c, t, e) => {
            for (v, x) in [(1, t), (0, e)] {
                let n = fs.len();
                x86::tv_mx::add_fact(a, fs, *c, v);
                leaves(a, x, fs, f);
                fs.truncate(n);
            }
        },
        MT::Dead => {},
        MT::Ret(g) | MT::At(_, g) => f(a, fs, g),
    }
}

/// Runs the machine under `fs` and prints where it stops.
fn trace(a: &mut Arena, fs: &Vec<Fact>, cx: &Cx, mut m: MS, g: &x86::tv_sym::SF) {
    let (code, at, gs): (&[u8], u64, &Vec<Rg>) = (&cx.code, cx.sym, &cx.gs);
    let with = |t: usize, v: u64| fs.iter().map(|x| Fact { t: x.t, v: x.v }).chain([Fact { t, v }]).collect::<Vec<_>>();
    let say = |a: &Arena, m: &MS, w: String| println!("  TRACE {:x} {w}; facts {}; regs {}", m.pc, fs.iter().map(|f| format!("{}={:x}", show(a, f.t, 5), f.v)).collect::<Vec<_>>().join(" "),
        m.g.iter().enumerate().map(|(k, t)| format!("{k}:{}", show(a, *t, 5))).collect::<Vec<_>>().join(" "));
    for _ in 0..4000 {
        if let Some((t, ks)) = x86::tv_case::cases(cx, a, fs, &m) {
            for k in ks { trace(a, &with(t, k), cx, x86::tv_mx::ms_clone(&m, m.pc), g); }
            return;
        }
        let Some((i, l)) = m.pc.checked_sub(at).and_then(|o| dis(code.get(o as usize..)?, m.pc)) else { return say(a, &m, "left the code".into()) };
        let pc = m.pc;
        let before = x86::tv_mx::ms_clone(&m, pc);
        match sym_step(a, 256, gs, fs, &mut m, &i, l as u64) {
            None => { m.pc = pc; return say(a, &m, format!("refused {}", kind(&i))) },
            Some((Go::Ret, _)) => {
                let x = x86::tv_mx::simp(a, fs, m.g[0], 32);
                let w = match &g.locals[0] {
                    x86::tv_sym::SV::Int(t) => { let lo = x86::tv_term::low(a, en_n(cx), x); let x = x86::tv_mx::simp(a, fs, lo, 32); let y = x86::tv_mx::simp(a, fs, *t, 32); if x == y { return println!("  TRACE same"); } show(a, y, 6) },
                    x86::tv_sym::SV::Adt(_, fs1) | x86::tv_sym::SV::Tup(fs1) => fs1.iter().filter_map(|v| if let x86::tv_sym::SV::Int(t) = v { Some(*t) } else { None }).map(|t| { let y = x86::tv_mx::simp(a, fs, t, 32); let xl = x86::tv_mx::simp(a, fs, x, 32); let xl = x86::tv_simp::low_in(a, fs, 1, xl); differ(a, xl, y); show(a, y, 6) }).collect::<Vec<_>>().join(", "),
                    _ => "no int".into(),
                };
                if let Some((t, ks)) = x86::tv_case::a_byte(a, fs) {
                    for k in ks { trace(a, &with(t, k), cx, x86::tv_mx::ms_clone(&before, pc), g); }
                    return;
                }
                return say(a, &m, format!("ret with {} for {w}", show(a, x, 6)));
            },
            Some((Go::On, _)) => {},
            Some((Go::Br { c, t, f }, _)) => match x86::tv_case::decide(a, fs, c) {
                Some(v) => m.pc = if v == 1 { t } else { f },
                None => {
                    for (v, to) in [(1, t), (0, f)] {
                        trace(a, &with(c, v), cx, x86::tv_mx::ms_clone(&m, to), g);
                    }
                    return;
                },
            },
        }
    }
}

/// Every term in `x`.
fn below(a: &Arena, x: usize, r: &mut std::collections::BTreeSet<usize>) {
    if !r.insert(x) { return; }
    match a.ns[x] { Node::Bin(_, u, v) => { below(a, u, r); below(a, v, r) }, Node::Low(_, u) | Node::Load(_, u) => below(a, u, r), _ => {} }
}

/// Prints where two different terms begin to differ: the terms of one side only whose operands both sides have.
fn differ(a: &Arena, x: usize, y: usize) {
    let (mut l, mut r) = Default::default();
    below(a, x, &mut l);
    below(a, y, &mut r);
    for (n, p, q) in [("left", &l, &r), ("right", &r, &l)] {
        for t in p.difference(q) {
            let new = match a.ns[*t] { Node::Bin(_, u, v) => q.contains(&u) && q.contains(&v), Node::Low(_, u) | Node::Load(_, u) => q.contains(&u), _ => true };
            if new { println!("  DIFFER {n} {t}: {}", show(a, *t, 6)); }
        }
    }
}

fn show(a: &Arena, t: usize, d: usize) -> String {
    if d == 0 { return "..".into(); }
    match a.ns[t] {
        Node::Var(k) => format!("v{k}"),
        Node::Const(c) => format!("{c:x}"),
        Node::Low(n, x) => format!("low{n}({})", show(a, x, d - 1)),
        Node::Load(n, x) => format!("load{n}({})", show(a, x, d - 1)),
        Node::Bin(o, x, y) => format!("({} {} {})", show(a, x, d - 1), opn(o), show(a, y, d - 1)),
    }
}

fn en_n(cx: &Cx) -> u8 { match cx.rk.sh { x86::tv_layout::Sh::Int(n, _) => n, _ => 8 } }

fn opn(o: Op) -> &'static str {
    match o { Op::Add => "+", Op::Sub => "-", Op::Mul => "*", Op::Mulh => "*hi", Op::Div => "/", Op::And => "&", Op::Or => "|", Op::Xor => "^", Op::Shl => "<<", Op::Shr => ">>", Op::Lt => "<", Op::Slt => "<s", Op::Eq => "==" }
}

/// A type's kind, `?` after one without a layout row.
fn ty(m: &MirCrate, tb: &Tabs, t: Ty) -> String {
    let k = match t_rigid(m, tb, t) {
        Some(RigidTy::Ref(_, p, mu)) => format!("&{}{}", if matches!(mu, Mutability::Mut) { "mut " } else { "" }, ty(m, tb, *p)),
        Some(RigidTy::Tuple(ts)) => format!("({})", ts.iter().map(|t| ty(m, tb, *t)).collect::<Vec<_>>().join(",")),
        Some(RigidTy::Slice(e)) => format!("[{}]", ty(m, tb, *e)),
        Some(RigidTy::Array(e, _)) => format!("[{};n]", ty(m, tb, *e)),
        Some(RigidTy::Adt(_, _)) => "Adt".into(),
        Some(RigidTy::Str) => "str".into(),
        _ => if t_int_ty(m, tb, t).is_some() { "int".into() } else { "other".into() },
    };
    if k.contains("int") && !k.contains("Adt") && !k.contains('(') || t_layout(m, tb, t).is_some() || k.starts_with('&') || k.starts_with('[') || k == "()" { k } else { k + "?" }
}

fn kind(i: &Instr) -> &'static str {
    use Instr::*;
    match i {
        Alu { .. } => "Alu", Mov { .. } => "Mov", Movx { .. } => "Movx", Lea { .. } => "Lea", Sh { .. } => "Sh",
        Shd { .. } => "Shd", Un { .. } => "Un", MulDiv { .. } => "MulDiv", Imul { .. } => "Imul", Bit { .. } => "Bit",
        Setcc { .. } => "Setcc", Cmov { .. } => "Cmov", Xchg { .. } => "Xchg", Push { .. } => "Push", Pop { .. } => "Pop",
        Call { .. } => "Call", Jmp { .. } => "Jmp", Jcc { .. } => "Jcc", Ret => "Ret", Ud2 => "Ud2",
        Setdoitm => "Setdoitm", Rddoitm { .. } => "Rddoitm", Syscall => "Syscall", Nop => "Nop", Sse { .. } => "Sse", RepMovs { .. } => "RepMovs", RepStos { .. } => "RepStos",
        Cld => "Cld", Std => "Std", Scan { .. } => "Scan", Conv { .. } => "Conv", Cwd { .. } => "Cwd",
        Atomic { .. } => "Atomic",
    }
}
