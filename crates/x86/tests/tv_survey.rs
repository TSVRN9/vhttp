//! The census of the shipped `.text`: which function symbols the segment checker accepts without cuts, and what stops the others.
//! `TV_DUMPS=<mir-a.json,mir-b.json> TV_OS=<binary> TV_SYMS=<nm -S --demangle's text symbols, "addr size t name">
//! cargo test --release -p x86 --test tv_survey -- --nocapture`; skipped when unset. It asserts nothing.
//! `TV_IMAGE=<image.txt of scripts/static-build.sh dump>` finds each symbol's instance by its number there instead of by name; it names one dump, the static executable's.
//! `TV_OWNS=1` only counts, by signature, by locals and with all they call, the functions whose types hold heap memory or a raw pointer, one line `OWNS` each.
//! `TV_ONLY=<hex,...>` runs those symbols only, and prints where each run of the code stops under the facts of every end of the MIR tree; `TV_SKIP=<hex,...>` leaves them out.
//! `TV_SHAPES=1` also prints the parameters and results of every signature refused, one line `SHAPE address shape` each.
//! `TV_JOBS`: threads, 4 if unset.
//! One line per symbol, `reason: name`, then the tally. A symbol in several dumps counts by the furthest it gets in one.
mod cuts;
mod miss;
use ctmir::eval_tab::{t_adt_row, t_inst_body, t_int_ty, t_layout, t_rigid, tabs, Tabs};
use ctmir::json::parse;
use ctmir::mir::*;
use ctmir::policy::{parse_manifests, Policy};
use ctmir::schema::decode;
use std::collections::BTreeMap;
use x86::decode::decode as dis;
use x86::elf::{read_elf, Image, RelKind};
use x86::isa::{Alu, Gpr, Instr, Opnd, Target};
use x86::tv_cut::Cut;
use x86::tv_mir::sym_entry;
use x86::refine::Row;
use x86::tv_fun::{head, Cert};
use x86::tv_mt::{mt, Mx, ML, MT};
use x86::tv_mx::ms_clone;
use x86::tv_entry::entry_of;
use x86::tv_run::{no_gh, Cx, Sig};
use x86::tv_seg::segment;
use x86::tv_step::{sym_step, Go};
use x86::tv_sym::{Rg, MS, SFl, SV};
use x86::tv_term::{intern, Arena, Fact, Node, Op};

/// A ghost argument, of which nothing is left in a plain build.
fn proof_off<T>() -> vstd::prelude::Ghost<T> { vstd::prelude::Ghost::assume_new() }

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
    // address -> the `id` of its instance in the one dump (scripts/static-build.sh dump writes the file); without it, by name
    let ids: Option<BTreeMap<u64, usize>> = std::env::var("TV_IMAGE").ok().map(|f| std::fs::read_to_string(f).unwrap().lines().filter_map(|l| {
        let p: Vec<&str> = l.split(' ').collect();
        Some((u64::from_str_radix(p[0], 16).unwrap(), p[3].parse().ok()?))
    }).collect());
    let (Ok(ds), Ok(os), Ok(sy)) = (std::env::var("TV_DUMPS"), std::env::var("TV_OS"), std::env::var("TV_SYMS")) else { return };
    let mut img = read_elf(&std::fs::read(os).unwrap()).expect("elf");
    // no row's head is made of an executable that imports from libc
    img.rels.retain(|r| r.kind == RelKind::Relative);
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
    let outs0: BTreeMap<u64, (Vec<u64>, u64)> = syms.values().flatten().map(|&(at, size)| (at, outs(&img, at, size))).collect();
    let mut memo = BTreeMap::new();
    let stk0: BTreeMap<u64, u64> = outs0.keys().map(|at| (*at, stack(&outs0, *at, &mut vec![], &mut memo))).collect();
    let man = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/ct-driver/manifest.txt");
    let mut pol = parse_manifests(&vec![std::fs::read(man).unwrap()]).ok().expect("policy");
    // TV_COLD: what else would stop the functions that call `cold_path`, which `ctmir::sem` gives no meaning. Not a policy a row may have.
    if std::env::var("TV_COLD").is_ok() { println!("TV_COLD: cold_path taken for a no-op, so no count below is of rows"); pol.ghost_unit.push(b"core::intrinsics::cold_path".to_vec()); }
    // instance (its `id` in the dump) -> its symbols
    let jobs = std::env::var("TV_JOBS").ok().and_then(|n| n.parse().ok()).unwrap_or(4);
    // TV_SKIP: addresses left out, separated by commas
    let skip: Vec<u64> = std::env::var("TV_SKIP").unwrap_or_default().split(',').filter_map(|x| u64::from_str_radix(x, 16).ok()).collect();
    for d in ds.split(',') {
        let Some(j) = parse(&std::fs::read(d).unwrap()) else { continue };
        let Some(m) = decode(j) else { println!("{d}: no decode"); continue };
        // a dump of the whole program: the translator behind the witness check may go into every crate (`translate-crate`; `cpol` does not hold it)
        let mut pol = parse_manifests(&vec![std::fs::read(man).unwrap()]).ok().expect("policy");
        for x in &m.insts { if !pol.translate_crates.contains(&x.krate) { pol.translate_crates.push(x.krate.clone()); } }
        // TV_COLD: what else would stop the functions that call `cold_path`, which `ctmir::sem` gives no meaning. Not a policy a row may have.
        if std::env::var("TV_COLD").is_ok() { println!("TV_COLD: cold_path taken for a no-op, so no count below is of rows"); pol.ghost_unit.push(b"core::intrinsics::cold_path".to_vec()); }
        let Some(tb) = tabs(&m) else { println!("{d}: no tabs"); continue };
        let mut work: Vec<(usize, String, &Body, u64, u64)> = vec![];
        let mut by: BTreeMap<usize, Vec<(u64, u64)>> = BTreeMap::new();
        if let Some(ids) = &ids { for &(at, size) in syms.values().flatten() { if let Some(i) = ids.get(&at) { by.entry(*i).or_default().push((at, size)); } } }
        for (i, inst) in m.insts.iter().enumerate() {
            let name = String::from_utf8_lossy(&inst.name).into_owned();
            let Some(ats) = (if ids.is_some() { by.get(&(inst.id as usize)) } else { syms.get(&canon(&name)) }) else { continue };
            let Some(b) = t_inst_body(&m, &tb, i) else { continue };
            for &(at, size) in ats { if skip.contains(&at) { best.insert(at, (9, "skipped".into(), name.clone())); continue; } work.push((i, name.clone(), b, at, size)); }
        }
        let mut rs = Rows { rows: BTreeMap::new(), outs: outs0.clone(), stk: stk0.clone(), none: Default::default() };
        for w in &work { rs.rows.entry(w.3).or_insert((vec![], w.4)).0.push(w.0); }
        if std::env::var("TV_OWNS").is_ok() { owners(&m, &tb, &rs, &work.iter().map(|w| (w.3, w.0)).collect()); return; }
        // TV_ONLY: the addresses to look at, separated by commas; the others still give heads
        if let Ok(x) = std::env::var("TV_ONLY") { let x: Vec<u64> = x.split(',').filter_map(|x| u64::from_str_radix(x, 16).ok()).collect(); work.retain(|w| x.contains(&w.3)); }
        let next = std::sync::atomic::AtomicUsize::new(0);
        let got = std::sync::Mutex::new(vec![]);
        std::thread::scope(|s| for _ in 0..3 {
            std::thread::Builder::new().stack_size(4 << 30).spawn_scoped(s, || while let Some((i, name, b, at, size)) = work.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                let t0 = std::time::Instant::now();
                let (rank, why, more) = one(&img, &m, &tb, &pol, &rs, *i, b, *at, *size);
                let ms = t0.elapsed().as_millis();
                if ms > 2000 { println!("SLOW {ms} ms {at:#x} {name}"); }
                got.lock().unwrap().push((*at, (rank, why, format!("{name} ({size:#x} bytes) {more}"))));
            }).unwrap();
        });
        for (at, x) in got.into_inner().unwrap() {
            if best.get(&at).map_or(true, |y| y.0 < x.0) { best.insert(at, x); }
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
    // accepted, and so is every function called: the rows a table can hold today
    let mut all: std::collections::BTreeSet<u64> = best.iter().filter(|(_, x)| x.0 == 9).map(|(at, _)| *at).collect();
    loop {
        let n = all.len();
        all = all.iter().copied().filter(|at| outs0[at].0.iter().all(|t| all.contains(t))).collect();
        if all.len() == n { break; }
    }
    println!("TALLY {:5} accepted with all they call: {}", all.len(), all.iter().map(|at| format!("{at:#x}")).collect::<Vec<_>>().join(" "));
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

/// What a type holds that a `Val` of a plain row does not: a box or another raw pointer, a function or trait object, a reference inside a value.
fn owns(m: &MirCrate, tb: &Tabs, t: Ty, seen: &mut std::collections::BTreeSet<Ty>) -> bool {
    if !seen.insert(t) { return false; }
    match t_rigid(m, tb, t) {
        // `Pat`: `NonNull` is a pattern type over a raw pointer
        Some(RigidTy::Ref(_, p, _)) | Some(RigidTy::Pat(p, _)) => owns(m, tb, *p, seen),
        Some(RigidTy::Tuple(ts)) => ts.iter().any(|t| owns(m, tb, *t, seen)),
        Some(RigidTy::Slice(e)) | Some(RigidTy::Array(e, _)) => owns(m, tb, *e, seen),
        Some(RigidTy::Adt(_, _)) => match t_adt_row(m, tb, t) {
            Some(r) => r.is_box || r.variants.iter().any(|v| v.fields.iter().any(|t| owns(m, tb, *t, seen))),
            None => true,
        },
        Some(RigidTy::RawPtr(..) | RigidTy::FnPtr(..) | RigidTy::Dynamic(..)) => true,
        _ => false,
    }
}

fn owners(m: &MirCrate, tb: &Tabs, rs: &Rows, work: &BTreeMap<u64, usize>) {
    // 2: in the signature; 1: in a local; 0: not at all
    let of: BTreeMap<u64, u8> = work.iter().map(|(at, i)| {
        let b = t_inst_body(m, tb, *i).unwrap();
        let h = |n: usize| (0..n).any(|k| owns(m, tb, b.locals[k].ty, &mut Default::default()));
        (*at, if h(b.arg_count + 1) { 2 } else if h(b.locals.len()) { 1 } else { 0 })
    }).collect();
    let mut plain: std::collections::BTreeSet<u64> = of.iter().filter(|x| *x.1 == 0).map(|x| *x.0).collect();
    loop {
        let n = plain.len();
        plain = plain.iter().copied().filter(|at| rs.outs[at].0.iter().all(|t| plain.contains(t))).collect();
        if plain.len() == n { break; }
    }
    for (at, k) in &of { println!("OWNS {at:#x} {k} {} {}", plain.contains(at), String::from_utf8_lossy(&m.insts[work[at]].name)); }
    println!("TALLY of {}: {} in the signature, {} in a local only, {} nowhere, {} nowhere with all they call", of.len(), of.values().filter(|k| **k == 2).count(),
        of.values().filter(|k| **k == 1).count(), of.values().filter(|k| **k == 0).count(), plain.len());
}

fn bytes(img: &Image, at: u64, n: u64) -> &[u8] {
    let g = img.segs.iter().find(|g| g.x && g.vaddr <= at && at < g.vaddr + g.data.len() as u64).unwrap();
    let o = (at - g.vaddr) as usize;
    &g.data[o..(o + n as usize).min(g.data.len())]
}

/// The targets of the direct CALLs and JMPs that leave the function, and the stack its own pushes and SUBs take.
fn outs(img: &Image, at: u64, size: u64) -> (Vec<u64>, u64) {
    let code = bytes(img, at, size + 15);
    let (mut p, mut v, mut k, mut red) = (0, vec![], 0, 0);
    while p < size as usize {
        let Some((ins, l)) = dis(&code[p..], at + p as u64) else { break };
        match ins {
            Instr::Call { t: Target::Direct(t) } => v.push(t),
            Instr::Jmp { t: Target::Direct(t) } if t < at || t >= at + size => v.push(t),
            Instr::Push { .. } => k += 8,
            Instr::Alu { op: Alu::Sub, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Imm(n), .. } => k += n as u64,
            _ => {},
        }
        // below `rsp`, as a leaf function may (SysV 3.2.2)
        if let Some((mm, _)) = x86::tv_rom::mem_of(&ins) { if matches!(mm.base, Some(Gpr::Rsp)) && mm.disp < 0 { red = red.max(mm.disp.unsigned_abs()); } }
        p += l;
    }
    v.sort();
    v.dedup();
    (v, k + red)
}

/// The stack a function and all it calls take; recursion counts once.
fn stack(outs: &BTreeMap<u64, (Vec<u64>, u64)>, at: u64, on: &mut Vec<u64>, memo: &mut BTreeMap<u64, u64>) -> u64 {
    if let Some(k) = memo.get(&at) { return *k; }
    let Some((ts, k)) = outs.get(&at) else { return 64 };
    if on.contains(&at) { return 0; }
    on.push(at);
    let d = ts.iter().map(|t| 8 + stack(outs, *t, on, memo)).max().unwrap_or(0);
    on.pop();
    if on.is_empty() { memo.insert(at, k + d); }
    k + d
}

/// The heads of the rows a function may call: `rows`, address to instances and size.
struct Rows { rows: BTreeMap<u64, (Vec<usize>, u64)>, outs: BTreeMap<u64, (Vec<u64>, u64)>, stk: BTreeMap<u64, u64>, none: std::sync::Mutex<std::collections::BTreeSet<(u64, usize)>> }

/// How far a row gets, why it stops, and details.
fn one(img: &Image, m: &MirCrate, tb: &Tabs, pol: &Policy, rs: &Rows, i: usize, b: &Body, at: u64, size: u64) -> (usize, String, String) {
    let code = bytes(img, at, size + 15).to_vec();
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
        let tys: Vec<String> = (0..=b.arg_count).map(|k| ty(m, tb, b.locals[k].ty, 3)).collect();
        if std::env::var("TV_SHAPES").is_ok() {
            let mut bad: Vec<String> = tys.iter().enumerate().map(|(k, t)| format!("{} {t}", if k == 0 { "result" } else { "parameter" })).collect();
            bad.retain(|t| !matches!(&t[..], "result int" | "result ()" | "result zst" | "parameter int" | "parameter ()" | "parameter zst" | "parameter &[int]" | "parameter &[int;n]"));
            bad.sort();
            bad.dedup();
            for t in bad { println!("SHAPE {at:#x} {t}"); }
        }
        return (1, "signature".into(), format!("{more} {} -> {}", tys[1..].join(", "), tys[0]));
    };
    let mut a = en.a;
    let mut sigs: Vec<Sig> = vec![];
    for t in &rs.outs[&at].0 {
        let Some((is, size)) = rs.rows.get(t) else { continue };
        for j in is {
            let r = Row { inst: *j, sym: *t, stk: rs.stk[t], eff: false };
            if rs.none.lock().unwrap().contains(&(*t, *j)) && std::env::var("TV_ONLY").is_err() { continue; }
            if let Some((g, _)) = head(img, m, tb, pol, &r, Cert { cuts: vec![], len: size + 15 }) { sigs.push(g); } else if rs.none.lock().unwrap().insert((*t, *j)) && std::env::var("TV_ONLY").is_ok() { println!("  NO HEAD {t:#x}: image {} signature {} sat {} subset {}", x86::mem_img::img_ok_x(img), x86::tv_entry_sig::x_sig(m, tb, *j).is_some(), x86::tv_entry_sat::sat_row(img, m, tb, pol, &r), lowered(m, pol, *j)); }
        }
    }
    let rows: Vec<usize> = sigs.iter().map(|g| g.inst).collect();
    let more = format!("{more} {} of {} callees have heads", sigs.len(), rs.outs[&at].0.len());
    let (stops, pbs) = (vec![0], vec![]);
    let mx = Mx { m, tb, pol, rows: &rows };
    let Some(f) = sym_entry(m, tb, i, &a, en.args, en.sls) else { return (2, "entry frame".into(), more) };
    let copy = || en.facts.iter().map(|x| Fact { t: x.t, v: x.v }).collect::<Vec<_>>();
    let mut a3 = Arena { ns: a.ns.clone() };
    let f3 = x86::tv_mt::sf_clone(&f);
    let mir = mt(&mx, i, b, &vec![], &mut a3, &mut copy(), f3, 0, true, 400).is_some();
    let mut m0 = ms(at);
    m0.g = (0..16).map(|k| intern(&mut a, Node::Var(if k == 4 { 3 } else { 4 + k }))).collect();
    let c = Cut { a, m: m0, f, bb: 0, facts: copy(), src: vec![], fl: (0..20).map(|k| k < 4).collect() };
    let cx = Cx { code, sym: at, stk: rs.stk[&at], rk: &en.rk, en: &en.ends, gs: en.gs, x: &mx, bi: i, b, stops: &stops, sigs: &sigs, pbs: &pbs, gh: no_gh() };
    // why the machine's runs under the ends of the MIR tree stop, the first reason for each end
    let mut why: Vec<String> = vec![];
    if mir && !loops(b) {
        STEPS.set(20_000);
        let mut at_ = Arena { ns: c.a.ns.clone() };
        let t = mt(&mx, i, b, &vec![], &mut at_, &mut copy(), x86::tv_mt::sf_clone(&c.f), 0, true, 400).unwrap();
        leaves(&mut at_, &t, &mut copy(), &mut |a, fs, g| if why.len() < 200 { trace(a, fs, &cx, ms_clone(&c.m, at), g, &mut why) });
        why.sort();
        why.dedup();
    }
    let (mut a4, f4) = (Arena { ns: c.a.ns.clone() }, x86::tv_mt::sf_clone(&c.f));
    let c = vec![c];
    if segment(&cx, &c, 0).is_some() {
        // the row also needs a call that MIR completes, with every body in this dump
        if head(img, m, tb, pol, &Row { inst: i, sym: at, stk: rs.stk[&at], eff: false }, Cert { cuts: vec![], len: size + 15 }).is_none() { return (6, "no witness call".into(), more) }
        return (9, "accepted".into(), more)
    }
    if loops(b) {
        return match cuts::find(&cx, &c[0], size) {
            Ok(v) => {
                let n = v.len();
                if head(img, m, tb, pol, &Row { inst: i, sym: at, stk: rs.stk[&at], eff: false }, Cert { cuts: v, len: size + 15 }).is_none() { return (6, "no witness call".into(), more) }
                (9, "accepted".into(), format!("{more} {n} cuts"))
            },
            Err(w) => {
                let mut why = None;
                let mut left = 3000;
                why_mir(&mx, b, &mut a4, f4, 0, 0, &mut left, &mut why);
                (3, "loop, no cuts found".into(), format!("{more} CUTS {w} WHY {}", why.unwrap_or("fuel".into())))
            },
        };
    }
    if !mir {
        let mut why = None;
        let mut left = 3000;
        why_mir(&mx, b, &mut a4, f4, 0, 0, &mut left, &mut why);
        return (3, "MIR side".into(), format!("{more} WHY {}", why.unwrap_or("fuel".into())));
    }
    if !why.is_empty() { return (4, why.join(", "), more) }
    (5, "both sides run, no match".into(), more)
}

/// Every end of the MIR tree with the facts on the way.
fn leaves(a: &mut Arena, t: &x86::tv_mt::MT, fs: &mut Vec<Fact>, f: &mut dyn FnMut(&mut Arena, &Vec<Fact>, &ML)) {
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
        MT::End(ML::Dead) => {},
        MT::End(l) => f(a, fs, l),
    }
}

thread_local! { static STEPS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) }; }

/// Runs the machine under `fs` and prints where it stops.
fn trace(a: &mut Arena, fs: &Vec<Fact>, cx: &Cx, mut m: MS, l0: &ML, why: &mut Vec<String>) {
    // a budget for the row, as paths can be many
    if why.len() >= 200 || STEPS.get() == 0 { return; }
    let loud = std::env::var("TV_ONLY").is_ok();
    let (code, at, gs): (&[u8], u64, &Vec<Rg>) = (&cx.code, cx.sym, &cx.gs);
    let with = |a: &Arena, t: usize, v: u64| { let mut l = fs.iter().map(|x| Fact { t: x.t, v: x.v }).collect::<Vec<_>>(); x86::tv_mx::add_fact(a, &mut l, t, v); l };
    let say = |a: &Arena, m: &MS, w: String| if loud { println!("  TRACE {:x} {w}; facts {}; regs {}", m.pc, fs.iter().map(|f| format!("{}={:x}", show(a, f.t, 5), f.v)).collect::<Vec<_>>().join(" "),
        m.g.iter().enumerate().map(|(k, t)| format!("{k}:{}", show(a, *t, 5))).collect::<Vec<_>>().join(" ")) };
    for _ in 0..4000 {
        if let ML::Call(c) = l0 {
            if let Some(k) = x86::tv_call::callee(cx, c, m.pc) {
                let s = x86::tv_callee::enter_row(cx, &cx.sigs[k], a, fs, &m, &c.cf);
                // past the call as `mx_call` goes, then every end of the MIR run's rest
                if let Some(s) = s {
                    say(a, &m, format!("same: enters {:#x}", m.pc));
                    let v = x86::tv_call::fresh_var(a).unwrap();
                    let sg = &cx.sigs[k];
                    let after = x86::tv_wrote::put_all(a, &cx.gs, cx.stk, proof_off(), &m, &sg.gs, &s.ps, v + 16, proof_off())
                        .and_then(|mw| x86::tv_res::area_x(&sg.rk, &sg.gs, &s.ps, v + 16, &mw.g, proof_off()).map(|p| (mw, p)));
                    let Some((mw, (ar, r0))) = after else { why.push("call: what the callee wrote".into()); return say(a, &m, "what the callee wrote".into()) };
                    let m2 = x86::tv_call::state_x(a, cx.stk, &mw, &s, v, r0);
                    let Some(cg) = x86::tv_res::result(a, &sg.rk, m2.g[0], m2.g[2], ar) else { why.push("call: the result".into()); return say(a, &m, "the result".into()) };
                    let mut fs2: Vec<Fact> = fs.iter().map(|x| Fact { t: x.t, v: x.v }).collect();
                    let Some(t) = x86::tv_mt::resume(cx.x, cx.bi, cx.b, cx.stops, &c.ks, a, &mut fs2, cg, 400) else { why.push("MIR side after a call".into()); return say(a, &m2, "the MIR run after the call".into()) };
                    leaves(a, &t, &mut fs2, &mut |a, fs, g| if why.len() < 200 { trace(a, fs, cx, x86::tv_mx::ms_clone(&m2, m2.pc), g, why) });
                    return;
                }
                why.push("call: the callee's entry".into());
                return say(a, &m, format!("call: {}, {} args {}", s.is_some(), cx.sigs[k].stk, c.cf.locals.iter().map(|v| if let SV::Int(t) = v { show(a, *t, 6) } else { "?".into() }).collect::<Vec<_>>().join(" ")));
            }
        }
        if let Some((t, ks)) = x86::tv_case::cases(cx, a, fs, &m) {
            for k in ks { { let l = with(a, t, k); trace(a, &l, cx, x86::tv_mx::ms_clone(&m, m.pc), l0, why); } }
            return;
        }
        let Some((i, l)) = m.pc.checked_sub(at).and_then(|o| dis(code.get(o as usize..)?, m.pc)) else { { let w = if matches!(l0, ML::Call(_)) { "a callee that is not the MIR run's" } else { "a callee without a row" }; why.push(w.into()); return say(a, &m, w.into()) } };
        let pc = m.pc;
        if STEPS.get() == 0 { why.push("too many paths".into()); return; }
        STEPS.set(STEPS.get() - 1);
        let before = x86::tv_mx::ms_clone(&m, pc);
        match sym_step(a, cx.stk, gs, fs, &mut m, &i, l as u64) {
            None => { m.pc = pc; why.push(kind(&i).to_string()); return say(a, &m, format!("refused {}", kind(&i))) },
            Some((Go::Ret, _)) => {
                let x = x86::tv_mx::simp(a, fs, m.g[0], 32);
                let ML::Ret(g) = l0 else { why.push("returns before the MIR run".into()); return say(a, &m, "returns early".into()) };
                if loud { for w in miss::miss(cx.rk, a, fs, &cx.gs, &m, &g.locals[0]) { println!("  MISS {w}"); } }
                let w = match &g.locals[0] {
                    x86::tv_sym::SV::Int(t) => { let lo = x86::tv_term::low(a, 8, x); let x = x86::tv_mx::simp(a, fs, lo, 32); let y = x86::tv_mx::simp(a, fs, *t, 32); if x == y { if loud { println!("  TRACE same"); } return; } let (x, y) = (x86::tv_canon::canon(a, x), x86::tv_canon::canon(a, y)); if x == y { return; } if loud { differ(a, x, y); } show(a, y, 6) },
                    x86::tv_sym::SV::Adt(_, fs1) | x86::tv_sym::SV::Tup(fs1) => fs1.iter().filter_map(|v| if let x86::tv_sym::SV::Int(t) = v { Some(*t) } else { None }).map(|t| { let y = x86::tv_mx::simp(a, fs, t, 32); let xl = x86::tv_mx::simp(a, fs, x, 32); let xl = x86::tv_simp::low_in(a, fs, 1, xl); if loud { differ(a, xl, y); } show(a, y, 6) }).collect::<Vec<_>>().join(", "),
                    _ => "no int".into(),
                };
                if let Some((t, ks)) = x86::tv_case::a_byte(a, fs) {
                    for k in ks { { let l = with(a, t, k); trace(a, &l, cx, x86::tv_mx::ms_clone(&before, pc), l0, why); } }
                    return;
                }
                why.push("return".into());
                return say(a, &m, format!("ret with {} for {w}", show(a, x, 6)));
            },
            Some((Go::On, _)) => {},
            Some((Go::Br { c, t, f }, _)) => match x86::tv_case::decide(a, fs, c) {
                Some(v) => m.pc = if v == 1 { t } else { f },
                None => {
                    for (v, to) in [(1, t), (0, f)] {
                        { let l = with(a, c, v); trace(a, &l, cx, x86::tv_mx::ms_clone(&m, to), l0, why); }
                    }
                    return;
                },
            },
        }
    }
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
                    let t = match &s.kind { StatementKind::Assign(p, _) => ctmir::eval_tab::t_place_ty(x.m, x.tb, b, p).map_or("?".into(), |t| ty(x.m, x.tb, t, 3)), _ => String::new() };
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
                        args.iter().map(|o| ctmir::eval_tab::t_op_ty(x.m, x.tb, b, o).map_or("?".into(), |t| ty(x.m, x.tb, t, 3))).collect::<Vec<_>>().join(", ")),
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
fn leaves(a: &mut Arena, t: &x86::tv_mt::MT, fs: &mut Vec<Fact>, f: &mut dyn FnMut(&mut Arena, &Vec<Fact>, &ML)) {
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
        MT::End(ML::Dead) => {},
        MT::End(l) => f(a, fs, l),
    }
}

thread_local! { static STEPS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) }; }

/// Runs the machine under `fs` and prints where it stops.
fn trace(a: &mut Arena, fs: &Vec<Fact>, cx: &Cx, mut m: MS, l0: &ML, why: &mut Vec<String>) {
    // a budget for the row, as paths can be many
    if why.len() >= 200 || STEPS.get() == 0 { return; }
    let loud = std::env::var("TV_ONLY").is_ok();
    let (code, at, gs): (&[u8], u64, &Vec<Rg>) = (&cx.code, cx.sym, &cx.gs);
    let with = |a: &Arena, t: usize, v: u64| { let mut l = fs.iter().map(|x| Fact { t: x.t, v: x.v }).collect::<Vec<_>>(); x86::tv_mx::add_fact(a, &mut l, t, v); l };
    let say = |a: &Arena, m: &MS, w: String| if loud { println!("  TRACE {:x} {w}; facts {}; regs {}", m.pc, fs.iter().map(|f| format!("{}={:x}", show(a, f.t, 5), f.v)).collect::<Vec<_>>().join(" "),
        m.g.iter().enumerate().map(|(k, t)| format!("{k}:{}", show(a, *t, 5))).collect::<Vec<_>>().join(" ")) };
    for _ in 0..4000 {
        if let ML::Call(c) = l0 {
            if let Some(k) = x86::tv_call::callee(cx, c, m.pc) {
                say(a, &m, format!("calls {:#x}", m.pc));
                return match cuts::past(cx, a, fs, &m, c, k) {
                    Ok((m2, t, mut fs2)) => leaves(a, &t, &mut fs2, &mut |a, fs, g| if why.len() < 200 { trace(a, fs, cx, ms_clone(&m2, m2.pc), g, why) }),
                    Err(w) => {
                        why.push(format!("call: {w}"));
                        say(a, &m, format!("call: {w}, stack {} args {}", cx.sigs[k].stk, c.cf.locals.iter().map(|v| if let SV::Int(t) = v { show(a, *t, 6) } else { "?".into() }).collect::<Vec<_>>().join(" ")))
                    },
                };
            }
        }
        if let Some((t, ks)) = x86::tv_case::cases(cx, a, fs, &m) {
            for k in ks { { let l = with(a, t, k); trace(a, &l, cx, ms_clone(&m, m.pc), l0, why); } }
            return;
        }
        let Some((i, l)) = m.pc.checked_sub(at).and_then(|o| dis(code.get(o as usize..)?, m.pc)) else { { let w = if matches!(l0, ML::Call(_)) { "a callee that is not the MIR run's" } else { "a callee without a row" }; why.push(w.into()); return say(a, &m, w.into()) } };
        let pc = m.pc;
        if STEPS.get() == 0 { why.push("too many paths".into()); return; }
        STEPS.set(STEPS.get() - 1);
        let before = ms_clone(&m, pc);
        match sym_step(a, cx.stk, gs, fs, &mut m, &i, l as u64) {
            None => { m.pc = pc; why.push(kind(&i).to_string()); return say(a, &m, format!("refused {}", kind(&i))) },
            Some((Go::Ret, _)) => {
                let x = x86::tv_mx::simp(a, fs, m.g[0], 32);
                let ML::Ret(g) = l0 else { why.push("returns before the MIR run".into()); return say(a, &m, "returns early".into()) };
                if loud { for w in miss::miss(cx.rk, a, fs, &cx.gs, &m, &g.locals[0]) { println!("  MISS {w}"); } }
                let w = match &g.locals[0] {
                    x86::tv_sym::SV::Int(t) => { let lo = x86::tv_term::low(a, 8, x); let x = x86::tv_mx::simp(a, fs, lo, 32); let y = x86::tv_mx::simp(a, fs, *t, 32); if x == y { if loud { println!("  TRACE same"); } return; } let (x, y) = (x86::tv_canon::canon(a, x), x86::tv_canon::canon(a, y)); if x == y { return; } if loud { differ(a, x, y); } show(a, y, 6) },
                    x86::tv_sym::SV::Adt(_, fs1) | x86::tv_sym::SV::Tup(fs1) => fs1.iter().filter_map(|v| if let x86::tv_sym::SV::Int(t) = v { Some(*t) } else { None }).map(|t| { let y = x86::tv_mx::simp(a, fs, t, 32); let xl = x86::tv_mx::simp(a, fs, x, 32); let xl = x86::tv_simp::low_in(a, fs, 1, xl); if loud { differ(a, xl, y); } show(a, y, 6) }).collect::<Vec<_>>().join(", "),
                    _ => "no int".into(),
                };
                if let Some((t, ks)) = x86::tv_case::a_byte(a, fs) {
                    for k in ks { { let l = with(a, t, k); trace(a, &l, cx, ms_clone(&before, pc), l0, why); } }
                    return;
                }
                why.push("return".into());
                return say(a, &m, format!("ret with {} for {w}", show(a, x, 6)));
            },
            Some((Go::On, _)) => {},
            Some((Go::Br { c, t, f }, _)) => match x86::tv_case::decide(a, fs, c) {
                Some(v) => m.pc = if v == 1 { t } else { f },
                None => {
                    for (v, to) in [(1, t), (0, f)] {
                        { let l = with(a, c, v); trace(a, &l, cx, ms_clone(&m, to), l0, why); }
                    }
                    return;
                },
            },
        }
    }
}

fn why_not(e: &ctmir::lower::Reject) -> String {
    use ctmir::lower::Reject::*;
    let s = |v: &Vec<u8>| String::from_utf8_lossy(v).into_owned();
    match e {
        Unsupported { path, what, .. } => format!("{}: {}", s(path), s(what)),
        Unresolved { path, callee, .. } => format!("{} calls {}", s(path), s(callee)),
        Attr { path, msg } | Root { path, msg } => format!("{}: {}", s(path), s(msg)),
    }
}

/// Whether the subset takes the instance as a root, which a row's head asks for, or why not.
fn lowered(m: &MirCrate, pol: &Policy, j: usize) -> String {
    let mut es = vec![];
    if x86::tv_subset::x_in_subset(m, pol, j, &mut es) { "ok".into() } else { es.iter().map(why_not).collect::<Vec<_>>().join("; ") }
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
            if new { println!("  DIFFER {n} {t}: {}", show(a, *t, 9)); }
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


fn opn(o: Op) -> &'static str {
    match o { Op::Add => "+", Op::Sub => "-", Op::Mul => "*", Op::Mulh => "*hi", Op::Div => "/", Op::And => "&", Op::Or => "|", Op::Xor => "^", Op::Shl => "<<", Op::Shr => ">>", Op::Lt => "<", Op::Slt => "<s", Op::Eq => "==" }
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
        Setdoitm => "Setdoitm", Rddoitm { .. } => "Rddoitm", Syscall => "Syscall", Nop => "Nop", Sse { .. } => "Sse", RepMovs { .. } => "RepMovs", RepStos { .. } => "RepStos",
        Cld => "Cld", Std => "Std", Scan { .. } => "Scan", Conv { .. } => "Conv", Cwd { .. } => "Cwd",
        Atomic { .. } => "Atomic",
    }
}
