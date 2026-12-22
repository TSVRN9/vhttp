//! Which shipped functions the segment checker accepts without cuts, and what stops the others.
//! `TV_DUMPS=<mir-a.json,mir-b.json> TV_OS=<binary> TV_SYMS=<lines "addr size demangled::name", from nm -S --demangle>
//! cargo test --release -p x86 --test tv_survey -- --nocapture`; skipped when unset. It asserts nothing.
use ctcore::syntax::IntTy;
use ctmir::eval_tab::{t_inst_body, t_int_ty, t_is_zst, t_layout, t_rigid, tabs, Tabs};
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
use x86::tv_mx::{Cx, RK};
use x86::tv_seg::segment;
use x86::tv_step::sym_step;
use x86::tv_sym::{MS, SFl, SV};
use x86::tv_term::{low, Arena, Node};

fn arena() -> Arena { Arena { ns: (0..20).map(Node::Var).collect() } }

fn ms(pc: u64) -> MS {
    let mut g: Vec<usize> = (4..20).collect();
    g[4] = 3;
    MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: vec![], pc }
}

#[test]
fn survey() {
    let (Ok(ds), Ok(os), Ok(sy)) = (std::env::var("TV_DUMPS"), std::env::var("TV_OS"), std::env::var("TV_SYMS")) else { return };
    let img = read_elf(&std::fs::read(os).unwrap()).expect("elf");
    let mut syms: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    for l in std::fs::read_to_string(sy).unwrap().lines() {
        let mut p = l.splitn(3, ' ');
        let (a, s, n) = (p.next().unwrap(), p.next().unwrap(), p.next().unwrap());
        syms.insert(n.to_string(), (u64::from_str_radix(a, 16).unwrap(), u64::from_str_radix(s, 16).unwrap()));
    }
    let man = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/ct-driver/manifest.txt");
    let pol = parse_manifests(&vec![std::fs::read(man).unwrap()]).ok().expect("policy");
    let mut tally: BTreeMap<String, usize> = BTreeMap::new();
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    for d in ds.split(',') {
        let Some(j) = parse(&std::fs::read(d).unwrap()) else { continue };
        let Some(m) = decode(j) else { println!("{d}: no decode"); continue };
        let Some(tb) = tabs(&m) else { println!("{d}: no tabs"); continue };
        for (i, inst) in m.insts.iter().enumerate() {
            let name = String::from_utf8_lossy(&inst.name).into_owned();
            let Some(&(at, size)) = syms.get(&name) else { continue };
            let Some(b) = t_inst_body(&m, &tb, i) else { continue };
            let mut a = arena();
            let (mut args, mut ok) = (vec![], b.arg_count <= 6);
            for k in 0..b.arg_count.min(6) {
                let reg = [7, 6, 2, 1, 8, 9][k];
                match t_int_ty(&m, &tb, b.locals[k + 1].ty).map(bytes) {
                    Some(n) if n <= 8 => args.push(SV::Int(low(&mut a, n, 4 + reg))),
                    _ => ok = false,
                }
            }
            let rk = match t_int_ty(&m, &tb, b.locals[0].ty).map(bytes) {
                Some(n) if n <= 8 => RK { n, max: u64::MAX >> (64 - 8 * n as u32), slots: b.arg_count },
                None if t_is_zst(&m, &tb, b.locals[0].ty) => RK { n: 0, max: 0, slots: b.arg_count },
                _ => { ok = false; RK { n: 0, max: 0, slots: 0 } },
            };
            if !ok {
                let tys: Vec<String> = (0..=b.arg_count).map(|k| ty(&m, &tb, b.locals[k].ty)).collect();
                println!("signature: {name} ({size:#x} bytes) {} -> {}", tys[1..].join(", "), tys[0]);
            }
            if !ok { *tally.entry("signature".into()).or_default() += 1; continue; }
            let g = img.segs.iter().find(|g| g.x && g.vaddr <= at && at < g.vaddr + g.data.len() as u64).unwrap();
            let o = (at - g.vaddr) as usize;
            let code = g.data[o..(o + size as usize + 15).min(g.data.len())].to_vec();
            let (mut p, mut bad) = (0, vec![]);
            while p < size as usize {
                let Some((ins, l)) = dis(&code[p..], at + p as u64) else { bad.push("undecoded".to_string()); break };
                let mut a2 = arena();
                if sym_step(&mut a2, 256, &vec![], &vec![], &mut ms(at + p as u64), &ins, l as u64).is_none() {
                    bad.push(kind(&ins).to_string());
                }
                p += l;
            }
            let mk = |a: &mut Arena, args: Vec<SV>| sym_entry(&m, &tb, i, a, args);
            let mx = Mx { m: &m, tb: &tb, pol: &pol };
            let Some(f) = mk(&mut a, args) else { *tally.entry("entry frame".into()).or_default() += 1; continue };
            let mut a3 = Arena { ns: a.ns.clone() };
            let f3 = x86::tv_mt::sf_clone(&f);
            let mir = mt(&mx, b, &vec![], &mut a3, &mut vec![], f3, 0, true, 400).is_some();
            let c = Cut { a, m: ms(at), f, bb: 0, facts: vec![], src: vec![], fl: (0..20).map(|k| k < 4).collect() };
            let cx = Cx { code, sym: at, stk: 256, rk, gs: vec![] };
            let got = segment(&mx, b, &cx, &vec![c], 0).is_some();
            let s = if got { "accepted" } else if !mir { "MIR side" } else if !bad.is_empty() { "an instruction" } else { "both sides run, no match" };
            bad.sort();
            bad.dedup();
            println!("{s}: {name} ({size:#x} bytes) {}", bad.join(" "));
            *tally.entry(s.into()).or_default() += 1;
            for k in bad { *kinds.entry(k).or_default() += 1; }
        }
    }
    println!("{tally:#?}\ninstructions refused, by functions: {kinds:?}");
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

fn bytes(t: IntTy) -> u8 {
    match t { IntTy::U8 | IntTy::I8 | IntTy::Bool => 1, IntTy::U16 | IntTy::I16 => 2, IntTy::U32 | IntTy::I32 => 4, IntTy::U128 | IntTy::I128 => 16, _ => 8 }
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
