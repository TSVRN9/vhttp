//! The census of the shipped `.text`: which function symbols the segment checker accepts without cuts, and what stops the others.
//! `TV_DUMPS=<mir-a.json,mir-b.json> TV_OS=<binary> TV_SYMS=<nm -S --demangle's text symbols, "addr size t name">
//! cargo test --release -p x86 --test tv_survey -- --nocapture`; skipped when unset. It asserts nothing.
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
use x86::tv_step::sym_step;
use x86::tv_sym::{MS, SFl};
use x86::tv_term::{intern, Arena, Fact, Node};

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
    for l in std::fs::read_to_string(sy).unwrap().lines() {
        let p: Vec<&str> = l.splitn(4, ' ').collect();
        if p.len() < 4 || !p[2].eq_ignore_ascii_case("t") { continue; }
        let (at, size) = (u64::from_str_radix(p[0], 16).unwrap(), u64::from_str_radix(p[1], 16).unwrap());
        best.entry(at).or_insert((0, "no MIR body of that name".into(), format!("{} ({size:#x} bytes)", p[3])));
        syms.entry(canon(p[3])).or_default().push((at, size));
    }
    let man = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/ct-driver/manifest.txt");
    let pol = parse_manifests(&vec![std::fs::read(man).unwrap()]).ok().expect("policy");
    for d in ds.split(',') {
        let Some(j) = parse(&std::fs::read(d).unwrap()) else { continue };
        let Some(m) = decode(j) else { println!("{d}: no decode"); continue };
        let Some(tb) = tabs(&m) else { println!("{d}: no tabs"); continue };
        for (i, inst) in m.insts.iter().enumerate() {
            let name = String::from_utf8_lossy(&inst.name).into_owned();
            let Some(ats) = syms.get(&canon(&name)) else { continue };
            let Some(b) = t_inst_body(&m, &tb, i) else { continue };
            for &(at, size) in ats {
                let (rank, why, more) = one(&img, &m, &tb, &pol, i, b, at, size);
                if best.get(&at).map_or(true, |x| x.0 < rank) {
                    best.insert(at, (rank, why, format!("{name} ({size:#x} bytes) {more}")));
                }
            }
        }
    }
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
    let en = entry_of(m, tb, i);
    let none = vec![];
    let gs = en.as_ref().map_or(&none, |e| &e.gs);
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
    if segment(&mx, b, &cx, &vec![c], 0).is_some() { return (9, "accepted".into(), more) }
    if loops(b) { return (3, "loop, needs the producer's cuts".into(), more) }
    if !mir { return (3, "MIR side".into(), more) }
    if !bad.is_empty() { return (4, "an instruction".into(), more) }
    (5, "both sides run, no match".into(), more)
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
