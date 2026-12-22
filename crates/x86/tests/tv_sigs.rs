//! The census of `tv_survey.rs` by function name, with the signature shapes `tv_entry` refuses, most frequent first.
//! `TV_DUMPS=<mir-a.json,mir-b.json> TV_OS=<binary> TV_SYMS=<lines "addr size demangled::name", from nm -S --demangle>
//! cargo test --release -p x86 --test tv_sigs -- --nocapture`; skipped when unset. It asserts nothing.
use ctmir::eval_tab::{t_adt_row, t_inst_body, t_int_ty, t_layout, t_rigid, tabs, Tabs};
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
use x86::tv_run::{no_gh, Cx};
use x86::tv_seg::segment;
use x86::tv_step::sym_step;
use x86::tv_sym::{Rg, MS, SFl};
use x86::tv_term::{intern, Arena, Fact, Node};

fn arena() -> Arena { Arena { ns: (0..20).map(Node::Var).collect() } }

fn ms(pc: u64) -> MS {
    let mut g: Vec<usize> = (4..20).collect();
    g[4] = 3;
    MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: vec![], pc, log: vec![], x: vec![] }
}

#[test]
fn sigs() { std::thread::Builder::new().stack_size(16 << 20).spawn(all).unwrap().join().unwrap() }

/// One symbol's best result over the dumps: its rank (`REASONS`), a line about it, the instruction kinds refused.
type Got = BTreeMap<String, (usize, String, Vec<String>)>;

const REASONS: [&str; 7] = ["accepted", "both sides run, no match", "an instruction", "MIR side", "entry frame", "signature", "no MIR body"];

/// The checker recurses along paths, so a large function needs more stack than a test thread has.
/// Every symbol of the shipped `.text` is counted once; the dumps are looked at side by side.
fn all() {
    let (Ok(ds), Ok(os), Ok(sy)) = (std::env::var("TV_DUMPS"), std::env::var("TV_OS"), std::env::var("TV_SYMS")) else { return };
    let img = read_elf(&std::fs::read(os).unwrap()).expect("elf");
    let mut syms: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    for l in std::fs::read_to_string(sy).unwrap().lines() {
        let mut p = l.splitn(3, ' ');
        let (a, s, n) = (p.next().unwrap(), p.next().unwrap(), p.next().unwrap());
        syms.insert(n.to_string(), (u64::from_str_radix(a, 16).unwrap(), u64::from_str_radix(s, 16).unwrap()));
    }
    let mut got: Got = syms.keys().map(|n| (n.clone(), (6, String::new(), vec![]))).collect();
    let (img, syms) = (&img, &syms);
    let mut left: Vec<&str> = ds.split(',').collect();
    left.sort_by_key(|d| std::fs::metadata(d).map(|m| m.len()).unwrap_or(0));
    let left = std::sync::Mutex::new(left);
    let left = &left;
    std::thread::scope(|sc| {
        let hs: Vec<_> = (0..4).map(|_| std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(sc, move || {
            let mut r = Got::new();
            loop {
                let d = left.lock().unwrap().pop();
                let Some(d) = d else { return r };
                one(d, img, syms, &mut r);
            }
        }).unwrap()).collect();
        for h in hs {
            for (n, g) in h.join().unwrap() {
                if g.0 < got[&n].0 { got.insert(n, g); }
            }
        }
    });
    let mut tally: BTreeMap<&str, (usize, u64)> = BTreeMap::new();
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    let mut sigs: BTreeMap<String, usize> = BTreeMap::new();
    for (n, (k, line, bad)) in &got {
        println!("{}: {n} ({:#x} bytes) {line}", REASONS[*k], syms[n].1);
        let t = tally.entry(REASONS[*k]).or_default();
        *t = (t.0 + 1, t.1 + syms[n].1);
        for b in bad { *(if *k == 5 { &mut sigs } else { &mut kinds }).entry(b.clone()).or_default() += 1; }
    }
    println!("{} functions (count, bytes): {tally:#?}\ninstructions refused, by functions: {kinds:?}", got.len());
    let mut sigs: Vec<_> = sigs.into_iter().collect();
    sigs.sort_by_key(|x| std::cmp::Reverse(x.1));
    println!("signatures refused, by the shapes in them:");
    for (s, n) in sigs { println!("{n:5} {s}"); }
}

fn one(d: &str, img: &x86::elf::Image, syms: &BTreeMap<String, (u64, u64)>, r: &mut Got) {
    let man = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/ct-driver/manifest.txt");
    let pol = parse_manifests(&vec![std::fs::read(man).unwrap()]).ok().expect("policy");
    let Some(j) = parse(&std::fs::read(d).unwrap()) else { return };
    let Some(m) = decode(j) else { println!("{d}: no decode"); return };
    let Some(tb) = tabs(&m) else { println!("{d}: no tabs"); return };
    for (i, inst) in m.insts.iter().enumerate() {
        let name = String::from_utf8_lossy(&inst.name).into_owned();
        let Some(&(at, size)) = syms.get(&name) else { continue };
        let Some(b) = t_inst_body(&m, &tb, i) else { continue };
        let mut put = |k: usize, line: String, bad: Vec<String>| if r.get(&name).is_none_or(|g| k < g.0) { r.insert(name.clone(), (k, line, bad)); };
        let g = img.segs.iter().find(|g| g.x && g.vaddr <= at && at < g.vaddr + g.data.len() as u64).unwrap();
        let o = (at - g.vaddr) as usize;
        let code = g.data[o..(o + size as usize + 15).min(g.data.len())].to_vec();
        let Some(mut en) = entry_of(&m, &tb, i) else {
            let tys: Vec<String> = (0..=b.arg_count).map(|k| ty(&m, &tb, b.locals[k].ty, 3)).collect();
            let mut bad: Vec<String> = tys.iter().enumerate().map(|(k, t)| format!("{} {t}", if k == 0 { "result" } else { "parameter" })).collect();
            bad.retain(|t| !matches!(&t[..], "result int" | "result ()" | "result zst" | "parameter int" | "parameter ()" | "parameter zst" | "parameter &[int]" | "parameter &[int;n]"));
            bad.sort();
            bad.dedup();
            put(5, format!("{} -> {}; {}", tys[1..].join(", "), tys[0], refused(&code, at, size, &vec![]).join(" ")), bad);
            continue;
        };
        let mut a = en.a;
        x86::tv_rom::roms(img, &code, at, &mut en.gs);
        let bad = refused(&code, at, size, &en.gs);
        let (rows, stops, sigs, pbs) = (vec![], vec![0], vec![], vec![]);
        let mx = Mx { m: &m, tb: &tb, pol: &pol, rows: &rows };
        let Some(f) = sym_entry(&m, &tb, i, &mut a, en.args) else { put(4, String::new(), vec![]); continue };
        let mut a3 = Arena { ns: a.ns.clone() };
        let f3 = x86::tv_mt::sf_clone(&f);
        let copy = || en.facts.iter().map(|x| Fact { t: x.t, v: x.v }).collect::<Vec<_>>();
        let mir = mt(&mx, i, b, &vec![], &mut a3, &mut copy(), f3, 0, true, 400).is_some();
        let mut m0 = ms(at);
        m0.g = (0..16).map(|k| intern(&mut a, Node::Var(if k == 4 { 3 } else { 4 + k }))).collect();
        let c = Cut { a, m: m0, f, bb: 0, facts: copy(), src: vec![], fl: (0..20).map(|k| k < 4).collect() };
        let cx = Cx { code, sym: at, stk: 256, rk: &en.rk, en: &en.ends, gs: en.gs, x: &mx, bi: i, b, stops: &stops, sigs: &sigs, pbs: &pbs, gh: no_gh() };
        let got = segment(&cx, &vec![c], 0).is_some();
        put(if got { 0 } else if !mir { 3 } else if !bad.is_empty() { 2 } else { 1 }, bad.join(" "), bad);
    }
}

/// The kinds of instruction the machine side refuses, each looked at from the entry's registers.
fn refused(code: &[u8], at: u64, size: u64, gs: &Vec<Rg>) -> Vec<String> {
    let (mut p, mut bad) = (0, vec![]);
    while p < size as usize {
        let Some((ins, l)) = dis(&code[p..], at + p as u64) else { bad.push("undecoded".to_string()); break };
        if sym_step(&mut arena(), 256, gs, &vec![], &mut ms(at + p as u64), &ins, l as u64).is_none() { bad.push(kind(&ins).to_string()); }
        p += l;
    }
    bad.sort();
    bad.dedup();
    bad
}

/// A type's kind, `?` after one without a layout row.
fn ty(m: &MirCrate, tb: &Tabs, t: Ty, fuel: u8) -> String {
    let k = match t_rigid(m, tb, t) {
        Some(RigidTy::Ref(_, p, mu)) => format!("&{}{}", if matches!(mu, Mutability::Mut) { "mut " } else { "" }, ty(m, tb, *p, fuel)),
        Some(RigidTy::Tuple(ts)) => format!("({})", ts.iter().map(|t| ty(m, tb, *t, fuel)).collect::<Vec<_>>().join(",")),
        Some(RigidTy::Slice(e)) => format!("[{}]", ty(m, tb, *e, fuel)),
        Some(RigidTy::Array(e, _)) => format!("[{};n]", ty(m, tb, *e, fuel)),
        Some(RigidTy::Adt(_, _)) => match t_adt_row(m, tb, t) {
            Some(r) if t_layout(m, tb, t).is_some_and(|l| l.size.num_bits == 0) => { let _ = r; "zst".into() },
            Some(r) if r.is_box => "Box".into(),
            Some(r) if matches!(&r.name[..], b"std::vec::Vec") => "Vec".into(),
            Some(r) if fuel == 0 => { let _ = r; "..".into() },
            Some(r) => match r.kind {
                AdtKind::Struct => format!("{{{}}}", r.variants[0].fields.iter().map(|t| ty(m, tb, *t, fuel - 1)).collect::<Vec<_>>().join(",")),
                AdtKind::Enum => format!("enum[{}]", r.variants.iter().map(|v| v.fields.iter().map(|t| ty(m, tb, *t, fuel - 1)).collect::<Vec<_>>().join(",")).collect::<Vec<_>>().join("|")),
                _ => "union".into(),
            },
            None => "Adt".into(),
        },
        Some(RigidTy::Str) => "str".into(),
        _ => if t_int_ty(m, tb, t).is_some() { "int".into() } else { "other".into() },
    };
    if k == "int" || t_layout(m, tb, t).is_some() || k.starts_with('&') || k.starts_with('[') || k == "()" { k } else { k + "?" }
}

fn kind(i: &Instr) -> &'static str {
    use Instr::*;
    match i {
        Alu { .. } => "Alu", Mov { .. } => "Mov", Movx { .. } => "Movx", Lea { .. } => "Lea", Sh { .. } => "Sh",
        Shd { .. } => "Shd", Un { .. } => "Un", MulDiv { .. } => "MulDiv", Imul { .. } => "Imul", Bit { .. } => "Bit",
        Setcc { .. } => "Setcc", Cmov { .. } => "Cmov", Xchg { .. } => "Xchg", Push { .. } => "Push", Pop { .. } => "Pop",
        Call { .. } => "Call", Jmp { .. } => "Jmp", Jcc { .. } => "Jcc", Ret => "Ret", Ud2 => "Ud2",
        Syscall => "Syscall", Nop => "Nop", Sse { .. } => "Sse", RepMovs { .. } => "RepMovs", RepStos { .. } => "RepStos",
        Cld => "Cld", Std => "Std", Scan { .. } => "Scan", Conv { .. } => "Conv", Cwd { .. } => "Cwd",
        Atomic { .. } => "Atomic", Setdoitm => "Setdoitm", Rddoitm { .. } => "Rddoitm",
    }
}
