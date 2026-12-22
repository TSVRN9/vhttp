//! Runs `tv_mir` over a shipped dump: every path of `varint_len` and its callees, printing what is refused.
//! `TV_MIR_DUMP=<mir-wire.json> cargo test -p x86 --test tv_mir -- --nocapture`; `TV_MIR_MANIFEST` overrides the policy.
//! Skipped when the variable is unset or the file is missing.
//! With `TV_OS=<the release os binary that has `varint_len`>` as well, `tv_entry` accepts it; a call is found once the
//! glibc relocations are dropped.
use ctmir::eval_tab::{tabs, t_int_ty, Tabs};
use ctmir::json::parse;
use ctmir::mir::*;
use ctmir::policy::{parse_manifests, Policy};
use ctmir::schema::decode;
use x86::elf::RelKind;
use x86::elf_read::read_image;
use x86::refine::Row;
use x86::tv_entry::{entry_of, sat_row};
use x86::tv_mir::{sym_entry, sym_ret, sym_stmts, sym_term, ST};
use x86::tv_sym::{RLen, SE, SF, SV};
use x86::tv_term::{intern, Arena, Node};

fn dup(v: &SV) -> SV {
    match v {
        SV::Int(i) => SV::Int(*i),
        SV::C(c) => SV::C(ctmir::interp_val::cclone(c)),
        SV::Tup(vs) => SV::Tup(vs.iter().map(dup).collect()),
        SV::Adt(k, vs) => SV::Adt(*k, vs.iter().map(dup).collect()),
        SV::Shr(b) => SV::Shr(Box::new(dup(b))),
        SV::Free(k) => SV::Free(*k),
        SV::Arr { p, n, w } => SV::Arr { p: *p, n: *n, w: *w },
    }
}

fn dup_f(f: &SF) -> SF { SF { locals: f.locals.iter().map(dup).collect(), slots: f.slots.iter().map(dup).collect() } }

struct Run<'a> { m: &'a MirCrate, tb: Tabs, pol: Policy, a: Arena, steps: usize, blocks: usize, refused: Vec<String> }

impl Run<'_> {
    fn name(&self, i: usize) -> String { String::from_utf8_lossy(&self.m.insts[i].name).into_owned() }

    fn refuse(&mut self, i: usize, bb: usize, what: String) {
        let s = format!("{} bb{bb}: {what}", self.name(i));
        if !self.refused.contains(&s) { self.refused.push(s); }
    }

    /// The frames in which the paths of instance `i` from `(bb, f)` return.
    fn path(&mut self, i: usize, bb: usize, mut f: SF, depth: usize) -> Vec<SF> {
        let m = self.m;
        let Some(b) = m.insts[i].body.as_ref() else {
            self.refuse(i, bb, "no body".into());
            return vec![];
        };
        self.steps += 1;
        if self.steps > 2000 || depth > 30 {
            self.refuse(i, bb, "walk budget".into());
            return vec![];
        }
        self.blocks += 1;
        let blk = &b.blocks[bb];
        let mut es: Vec<SE> = Vec::new();
        if !sym_stmts(m, &self.tb, b, &mut self.a, &mut f, &blk.statements, &mut es) {
            let ks: Vec<String> = blk.statements.iter().map(|s| format!("{:?}", s.kind)).collect();
            self.refuse(i, bb, format!("a statement of {ks:?}"));
            return vec![];
        }
        let t = &blk.terminator.kind;
        let Some(st) = sym_term(m, &self.tb, &self.pol, b, &mut self.a, &mut f, t, &mut es) else {
            self.refuse(i, bb, format!("terminator {t:?}"));
            return vec![];
        };
        match st {
            ST::To { to, .. } => self.path(i, to, f, depth + 1),
            ST::Sw { br, other, .. } => {
                let mut out = vec![];
                let mut tos: Vec<usize> = br.iter().map(|x| x.1).collect();
                tos.push(other);
                for to in tos { out.extend(self.path(i, to, dup_f(&f), depth + 1)); }
                out
            },
            ST::Ret => vec![f],
            ST::Dead => vec![],
            ST::Call { j, cf, to } => {
                let mut out = vec![];
                for r in self.path(j, 0, cf, depth + 1) {
                    let mut g = dup_f(&f);
                    if sym_ret(m, &self.tb, &mut self.a, &mut g, t, &r, &mut es) {
                        out.extend(self.path(i, to, g, depth + 1));
                    } else {
                        self.refuse(i, bb, "sym_ret".into());
                    }
                }
                out
            },
        }
    }
}

#[test]
fn varint_len_paths() {
    let Ok(path) = std::env::var("TV_MIR_DUMP") else { return };
    let Ok(bytes) = std::fs::read(&path) else { return };
    let man = std::env::var("TV_MIR_MANIFEST")
        .unwrap_or_else(|_| concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/ct-driver/manifest.txt").into());
    let pol = parse_manifests(&vec![std::fs::read(man).expect("manifest")]).ok().expect("policy");
    let m = decode(parse(&bytes).expect("parse")).expect("decode");
    let tb = tabs(&m).expect("tabs");
    let i = m.insts.iter().position(|x| x.name == b"wire::varint::varint_len").expect("varint_len");
    let mut run = Run { m: &m, tb, pol, a: Arena { ns: Vec::new() }, steps: 0, blocks: 0, refused: vec![] };
    let b = m.insts[i].body.as_ref().expect("body");
    let args: Vec<SV> = (0..b.arg_count)
        .map(|k| match t_int_ty(&m, &run.tb, b.locals[k + 1].ty) {
            Some(_) => SV::Int(intern(&mut run.a, Node::Var(k))),
            None => SV::Free(k),
        })
        .collect();
    let f = sym_entry(&m, &run.tb, i, &mut run.a, args).expect("sym_entry");
    let rets = run.path(i, 0, f, 0);
    println!("{} blocks walked, {} returning paths, {} terms", run.blocks, rets.len(), run.a.ns.len());
    for f in &rets {
        match &f.locals[0] {
            SV::Int(t) => println!("return term {t}: {}", show(&run.a, *t, 6)),
            _ => println!("return: not an int"),
        }
    }
    for r in &run.refused { println!("refused: {r}"); }
}

fn show(a: &Arena, t: usize, d: usize) -> String {
    if d == 0 { return "..".into(); }
    match a.ns[t] {
        Node::Var(k) => format!("v{k}"),
        Node::Const(c) => format!("{c}"),
        Node::Bin(op, x, y) => format!("{}({}, {})", opn(op), show(a, x, d - 1), show(a, y, d - 1)),
        Node::Low(n, x) => format!("low{n}({})", show(a, x, d - 1)),
        Node::Load(n, x) => format!("load{n}({})", show(a, x, d - 1)),
    }
}

fn opn(op: x86::tv_term::Op) -> &'static str {
    use x86::tv_term::Op::*;
    match op { Add => "add", Sub => "sub", Mul => "mul", And => "and", Or => "or", Xor => "xor", Shl => "shl", Shr => "shr", Lt => "lt", Slt => "slt", Eq => "eq" }
}

#[test]
fn varint_len_entry() {
    let (Ok(path), Ok(bin)) = (std::env::var("TV_MIR_DUMP"), std::env::var("TV_OS")) else { return };
    let (Ok(bytes), Ok(elf)) = (std::fs::read(&path), std::fs::read(&bin)) else { return };
    let man = std::env::var("TV_MIR_MANIFEST")
        .unwrap_or_else(|_| concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/ct-driver/manifest.txt").into());
    let pol = parse_manifests(&vec![std::fs::read(man).expect("manifest")]).ok().expect("policy");
    let m = decode(parse(&bytes).expect("parse")).expect("decode");
    let tb = tabs(&m).expect("tabs");
    let i = m.insts.iter().position(|x| x.name == b"wire::varint::varint_len").expect("varint_len");
    let en = entry_of(&m, &tb, i).expect("entry_of");
    assert_eq!((en.args.len(), en.facts.len(), en.rk.slots), (1, 0, 1));
    assert!(matches!((&en.rk.sh, en.rk.at), (x86::tv_shape::Sh::Int(8, u64::MAX), x86::tv_mode::RM::One(8))));
    let mut img = read_image(&elf).expect("image");
    let has = |n: &[u8], p: &[u8]| n.windows(p.len()).any(|w| w == p);
    let sym = img.syms.iter().find(|s| has(&s.name, b"6varint10varint_len")).expect("symbol").value;
    let row = Row { inst: i, sym, stk: 64, eff: false };
    // as linked the binary imports from glibc (GlobDat, JumpSlot), so `elf::loaded` holds of no state and no `entry` exists
    assert!(img.rels.iter().any(|r| r.kind != RelKind::Relative));
    assert!(!sat_row(&img, &m, &tb, &pol, &row));
    // with those relocations dropped a call is found
    img.rels.retain(|r| r.kind == RelKind::Relative);
    assert!(sat_row(&img, &m, &tb, &pol, &row));
}

/// `load_be64(b: &[u8], off)` with `b` read at variable 0, its length variable 1, `off` variable 2: the one path returns.
/// `TV_MIR_CRYPTO=<mir-crypto.json>`.
#[test]
fn load_be64_paths() {
    let Ok(path) = std::env::var("TV_MIR_CRYPTO") else { return };
    let Ok(bytes) = std::fs::read(&path) else { return };
    let man = std::env::var("TV_MIR_MANIFEST")
        .unwrap_or_else(|_| concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/ct-driver/manifest.txt").into());
    let pol = parse_manifests(&vec![std::fs::read(man).expect("manifest")]).ok().expect("policy");
    let m = decode(parse(&bytes).expect("parse")).expect("decode");
    let tb = tabs(&m).expect("tabs");
    let i = m.insts.iter().position(|x| x.name == b"crypto::mont::load_be64").expect("load_be64");
    let mut run = Run { m: &m, tb, pol, a: Arena { ns: Vec::new() }, steps: 0, blocks: 0, refused: vec![] };
    let v: Vec<usize> = (0..3).map(|k| intern(&mut run.a, Node::Var(k))).collect();
    let args = vec![SV::Shr(Box::new(SV::Arr { p: v[0], n: v[1], w: 1 })), SV::Int(v[2])];
    let f = sym_entry(&m, &run.tb, i, &mut run.a, args).expect("sym_entry");
    let rets = run.path(i, 0, f, 0);
    println!("{} blocks walked, {} returning paths, {} terms", run.blocks, rets.len(), run.a.ns.len());
    for r in &run.refused { println!("refused: {r}"); }
    assert!(run.refused.is_empty() && rets.len() == 1);
    let SV::Int(t) = rets[0].locals[0] else { panic!("not an int") };
    println!("return term {t}: {}", show(&run.a, t, 40));
    // the entry: the slice in rdi and rsi (one region), `off` in rdx; and some call of it completes
    let en = entry_of(&m, &run.tb, i).expect("entry_of");
    assert_eq!((en.args.len(), en.facts.len(), en.gs.len(), en.rk.slots), (2, 0, 1, 2));
    let g = en.gs[0];
    assert!((g.arg, g.p, g.w) == (0, 7, 1) && matches!(g.len, RLen::Reg(6)));
    let Ok(bin) = std::env::var("TV_OS") else { return };
    let Ok(elf) = std::fs::read(&bin) else { return };
    let mut img = read_image(&elf).expect("image");
    img.rels.retain(|r| r.kind == RelKind::Relative);
    // the row's symbol only places `rip`: the MIR run does not read it
    let row = Row { inst: i, sym: 0x1000, stk: 64, eff: false };
    assert!(sat_row(&img, &m, &run.tb, &run.pol, &row));
}
