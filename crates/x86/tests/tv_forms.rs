//! Which instruction forms of a whole executable `sym_step` transfers, whatever the function around them: every function of `TV_SYMS`
//! (lines "addr size t demangled::name", as for `tv_survey`) in `TV_OS` is read instruction by instruction, each from a state that knows
//! every register, XMM register, flag and stack slot and the image's words, its other memory operands moved to a stack slot at a multiple of 16. So a refusal here is of the form, not of an address
//! (`tv_survey` runs the checker itself). `cargo test --release -p x86 --test tv_forms -- --nocapture`; skipped when unset. It prints, for
//! the nine verified crates and for all, the refused forms by count and how many functions hold none.
use std::collections::BTreeMap;
use x86::decode::decode;
use x86::elf::read_elf;
use x86::isa::*;
use x86::tv_step::sym_step;
use x86::tv_sym::{SFl, Slot, MS};
use x86::tv_term::{Arena, Node};

const OURS: [&str; 9] = ["wire", "crypto", "h3", "byteq", "quic", "tls", "quictls", "shell", "loader"];

fn state(pc: u64) -> (Arena, MS) {
    let a = Arena { ns: (0..60).map(Node::Var).collect() };
    let mut g: Vec<usize> = (4..20).collect();
    g[4] = 3;
    let k = Some;
    let stk = vec![Slot { off: 72, n: 8, t: 30 }, Slot { off: 64, n: 8, t: 31 }];
    (a, MS { g, fl: SFl { cf: k(20), zf: k(21), sf: k(22), of: k(23), lt: k(24) }, stk, pc, hs: vec![], log: vec![], x: (0..16).map(|i| Some((25 + 2 * i, 26 + 2 * i))).collect() })
}

fn on_stack(o: Opnd) -> Opnd {
    match o {
        Opnd::Mem(m) if !m.rip => Opnd::Mem(Mem { base: Some(Gpr::Rsp), index: None, scale: 1, disp: -72, rip: false }),
        o => o,
    }
}

/// The form with its operands' memory on the stack, and its name.
fn form(i: Instr) -> (Instr, String) {
    use Instr::*;
    let o = |x: Opnd| match x { Opnd::Mem(m) if m.rip => "rip", Opnd::Mem(_) => "m", Opnd::Reg(_) => "r", Opnd::Imm(_) => "i", Opnd::Xmm(_) => "x", Opnd::RegH(_) => "h", Opnd::MemFs(_) => "fs" };
    match i {
        Alu { op, w, dst, src } => (Alu { op, w, dst: on_stack(dst), src: on_stack(src) }, format!("{} {},{}", name(op as u8, &["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp", "test"]), o(dst), o(src))),
        Mov { w, dst, src } => (Mov { w, dst: on_stack(dst), src: on_stack(src) }, format!("mov {},{}", o(dst), o(src))),
        Movx { signed, w, src_w, dst, src } => (Movx { signed, w, src_w, dst, src: on_stack(src) }, format!("mov{}x r,{}", if signed { "s" } else { "z" }, o(src))),
        Lea { m, .. } => (i, format!("lea {}", if m.rip { "rip" } else { "m" })),
        Sh { op, w, dst, count } => (Sh { op, w, dst: on_stack(dst), count }, format!("{} {},{}", name(op as u8, &["rol", "ror", "rcl", "rcr", "shl", "shr", "sar"]), o(dst), if matches!(count, Count::Cl) { "cl" } else { "i" })),
        Shd { left, w, dst, src, count } => (Shd { left, w, dst: on_stack(dst), src, count }, format!("sh{}d {},{}", if left { "l" } else { "r" }, o(dst), if matches!(count, Count::Cl) { "cl" } else { "i" })),
        Un { op, w, dst } => (Un { op, w, dst: on_stack(dst) }, format!("{} {}", name(op as u8, &["not", "neg", "inc", "dec", "bswap"]), o(dst))),
        MulDiv { op, w, src } => (MulDiv { op, w, src: on_stack(src) }, format!("{}1 {}", name(op as u8, &["mul", "imul", "div", "idiv"]), o(src))),
        Imul { w, dst, src, imm } => (Imul { w, dst, src: on_stack(src), imm }, format!("imul r,{}", o(src))),
        Bit { op, w, dst, bit } => (Bit { op, w, dst: on_stack(dst), bit }, format!("{} {},{}", name(op as u8, &["bt", "bts", "btr", "btc"]), o(dst), o(bit))),
        Setcc { c, dst } => (Setcc { c, dst: on_stack(dst) }, format!("setcc {}", cc(c))),
        Cmov { c, w, dst, src } => (Cmov { c, w, dst, src: on_stack(src) }, format!("cmov {} {}", cc(c), o(src))),
        Xchg { w, a, b } => (Xchg { w, a: on_stack(a), b }, "xchg".into()),
        Push { src } => (Push { src: on_stack(src) }, format!("push {}", o(src))),
        Pop { dst } => (Pop { dst: on_stack(dst) }, format!("pop {}", o(dst))),
        Jcc { c, .. } => (i, format!("jcc {}", cc(c))),
        Call { t: Target::Direct(_) } => (i, "call".into()),
        Call { .. } => (i, "call ind".into()),
        Jmp { t: Target::Direct(_) } => (i, "jmp".into()),
        Jmp { .. } => (i, "jmp ind".into()),
        Setdoitm => (i, "setdoitm".into()),
        Rddoitm { .. } => (i, "rddoitm".into()),
        Sse { op, ps, dst, src, imm } => {
            let p = match ps { PsKind::Sll(n) => format!("sll{n}"), PsKind::Srl(n) => format!("srl{n}"), PsKind::Sra(n) => format!("sra{n}"), PsKind::Slldq => "slldq".into(), PsKind::Srldq => "srldq".into() };
            let n = if matches!(op, x86::isa::Sse::PsImm) { p } else { sse(op).into() };
            (Sse { op, ps, dst: on_stack(dst), src: on_stack(src), imm }, format!("{n} {},{}", o(dst), o(src)))
        },
        Atomic { .. } => (i, "lock".into()),
        Scan { op, src, .. } => (i, format!("{} {}", name(op as u8, &["bsf", "bsr", "tzcnt"]), o(src))),
        Ret => (i, "ret".into()),
        Ud2 => (i, "ud2".into()),
        Nop => (i, "nop".into()),
        RepMovs { .. } => (i, "rep movs".into()),
        RepStos { .. } => (i, "rep stos".into()),
        Conv { .. } => (i, "cdqe".into()),
        Cwd { .. } => (i, "cqo".into()),
        Syscall => (i, "syscall".into()),
        Cld => (i, "cld".into()),
        Std => (i, "std".into()),
    }
}

fn name(k: u8, ns: &[&'static str]) -> &'static str { ns[k as usize] }

fn cc(c: Cond) -> &'static str { name(c as u8, &["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"]) }

fn sse(op: Sse) -> &'static str {
    name(op as u8, &["movd", "movq", "movaps", "movups", "movdqa", "movdqu", "movsd", "movupd", "pxor", "pand", "pandn", "por", "xorps", "xorpd",
        "punpcklbw", "punpcklwd", "punpckldq", "punpcklqdq", "punpckhbw", "punpckhdq", "pcmpeqb", "pcmpeqd", "pcmpgtb", "packuswb", "paddb", "paddq",
        "pshufd", "pshuflw", "pshufhw", "pinsrw", "pmovmskb", "psimm", "paddd", "psubd", "pmuludq", "pcmpgtd", "pminub", "pmaxub", "punpckhwd",
        "punpckhqdq", "movlhps", "movlps", "movss", "movmskps", "pextrw"])
}

#[derive(Default)]
struct Tally { fns: usize, whole: usize, but_call: usize, instrs: usize, ok: usize, bad: BTreeMap<String, (usize, usize)> }

#[test]
fn forms() {
    let (Ok(os), Ok(sy)) = (std::env::var("TV_OS"), std::env::var("TV_SYMS")) else { return };
    let img = read_elf(&std::fs::read(os).unwrap()).expect("elf");
    let mut seen = std::collections::BTreeSet::new();
    let (mut ours, mut all) = (Tally::default(), Tally::default());
    for l in std::fs::read_to_string(sy).unwrap().lines() {
        let p: Vec<&str> = l.splitn(4, ' ').collect();
        if p.len() < 4 || !p[2].eq_ignore_ascii_case("t") { continue; }
        let (a, s, n) = (p[0], p[1], p[3]);
        let (at, size) = (u64::from_str_radix(a, 16).unwrap(), u64::from_str_radix(s, 16).unwrap());
        let Some(g) = img.segs.iter().find(|g| g.x && g.vaddr <= at && at < g.vaddr + g.data.len() as u64) else { continue };
        if size == 0 || !seen.insert(at) { continue; }
        let o = (at - g.vaddr) as usize;
        let code = &g.data[o..(o + size as usize + 15).min(g.data.len())];
        let (mut p, mut bad): (usize, BTreeMap<String, usize>) = (0, BTreeMap::new());
        let (mut cnt, mut ok) = (0, 0);
        let mut gs = vec![];
        x86::tv_rom::roms(&img, &code.to_vec(), at, &mut gs);
        while p < size as usize {
            let Some((i, l)) = decode(&code[p..], at + p as u64) else { *bad.entry("undecoded".into()).or_default() += 1; break };
            let (i, nm) = form(i);
            let (mut ar, mut m) = state(at + p as u64);
            cnt += 1;
            // DIV wants a divisor the path makes other than 0 and a high half of 0
            let mut fs = vec![];
            if let Instr::MulDiv { op: MulDiv::Div, .. } = i {
                ar.ns.push(Node::Const(0));
                m.g[2] = 60;
                for t in 0..60 {
                    for n in [8, 4, 2] {
                        let mut k = t;
                        if n < 8 { ar.ns.push(Node::Low(n, t)); k = ar.ns.len() - 1; }
                        ar.ns.push(Node::Bin(x86::tv_term::Op::Eq, k, 60));
                        fs.push(x86::tv_term::Fact { t: ar.ns.len() - 1, v: 0 });
                    }
                }
            }
            // RET needs the entry's `rsp`, which this state has
            if sym_step(&mut ar, 4096, &gs, &fs, &mut m, &i, l as u64).is_some() { ok += 1 } else { *bad.entry(nm).or_default() += 1 }
            p += l;
        }
        let k = n.trim_start_matches('<');
        let mine = OURS.iter().any(|c| k.strip_prefix(c).is_some_and(|r| r.starts_with("::")));
        for t in [Some(&mut all), mine.then_some(&mut ours)].into_iter().flatten() {
            t.fns += 1;
            t.instrs += cnt;
            t.ok += ok;
            t.whole += bad.is_empty() as usize;
            t.but_call += bad.keys().all(|k| k.starts_with("call") || k == "jmp ind" || k == "ud2") as usize;
            for (k, c) in &bad {
                let e = t.bad.entry(k.clone()).or_default();
                e.0 += c;
                e.1 += 1;
            }
        }
    }
    for (n, t) in [("verified crates", ours), ("whole .text", all)] {
        println!("{n}: {} functions, {} of them of accepted forms only, {} but for CALL, UD2 and indirect jumps; {} instructions, {} accepted", t.fns, t.whole, t.but_call, t.instrs, t.ok);
        let mut v: Vec<_> = t.bad.into_iter().collect();
        v.sort_by_key(|(_, (c, _))| std::cmp::Reverse(*c));
        for (k, (c, f)) in v { println!("  {c:6} in {f:4} functions: {k}"); }
    }
}
