//! What `decode` makes of every instruction of a real binary's `.text`, operand by operand against `objdump -d -M intel`: mnemonic, widths,
//! registers, addressing, displacements, immediates and branch targets (`decode_all.rs` compares lengths). The binary is `X86_ELF`, else
//! `X86_STATIC`, else this test's own executable. And every byte of `.text` is accounted for: decoding on from the start, each byte
//! belongs to one instruction or is INT3, the padding between functions, which does not decode and so faults. Skipped without `objdump`.
use std::collections::BTreeMap;
use std::process::Command;
use x86::decode::decode;
use x86::isa::*;

const R8: [&str; 16] = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"];

fn n(r: Gpr) -> usize { r as usize }

fn reg(r: Gpr, w: Width) -> String {
    let (i, q) = (n(r), R8[n(r)]);
    match (w, i >= 8) {
        (Width::W8, _) => q.into(),
        (Width::W4, true) => format!("{q}d"),
        (Width::W2, true) => format!("{q}w"),
        (_, true) => format!("{q}b"),
        (Width::W4, _) => format!("e{}", &q[1..]),
        (Width::W2, _) => q[1..].into(),
        _ => ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"][i].into(),
    }
}

fn mem(m: Mem) -> String {
    let mut s = String::new();
    if m.rip { s += "rip"; }
    if let Some(b) = m.base { s += R8[n(b)]; }
    if let Some(x) = m.index { if !s.is_empty() { s += "+"; } s += &format!("{}*{}", R8[n(x)], m.scale); }
    if m.rip { format!("[rip+{:#x}]", m.disp) }
    else if s.is_empty() { format!("ds:{:#x}", m.disp) }
    else if m.disp < 0 { format!("[{s}-{:#x}]", m.disp.unsigned_abs()) }
    else if m.disp > 0 { format!("[{s}+{:#x}]", m.disp) }
    else { format!("[{s}]") }
}

fn ptr(b: u8) -> &'static str { match b { 1 => "BYTE PTR ", 2 => "WORD PTR ", 4 => "DWORD PTR ", 8 => "QWORD PTR ", 16 => "XMMWORD PTR ", _ => "" } }

fn bytes(w: Width) -> u8 { match w { Width::W1 => 1, Width::W2 => 2, Width::W4 => 4, Width::W8 => 8, Width::W16 => 16 } }

fn imm(k: i64, w: Width) -> String { let b = bytes(w); format!("{:#x}", if b >= 8 { k as u64 } else { k as u64 & ((1 << (8 * b)) - 1) }) }

/// `p`: the size objdump writes before a memory operand.
fn opnd(o: Opnd, w: Width, p: u8) -> String {
    match o {
        Opnd::Reg(r) => reg(r, w),
        Opnd::RegH(r) => ["ah", "ch", "dh", "bh"][n(r)].into(),
        Opnd::Imm(k) => imm(k, w),
        Opnd::Xmm(x) => format!("xmm{x}"),
        Opnd::Mem(m) => format!("{}{}", ptr(p), mem(m)),
        Opnd::MemFs(m) => format!("{}fs:{}", ptr(p), mem(m).trim_start_matches("ds:")),
    }
}

const CC: [&str; 16] = ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"];
const ALU: [&str; 9] = ["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp", "test"];

fn sse(op: Sse, ps: PsKind, dst: Opnd, src: Opnd, k: u8) -> Option<String> {
    use Sse::*;
    let x = |o| opnd(o, Width::W8, 16);
    let sized = |o, b| opnd(o, if b == 8 { Width::W8 } else { Width::W4 }, b);
    let two = |m: &str, b| format!("{m} {},{}", sized(dst, b), sized(src, b));
    if let PsImm = op {
        let l = |b: u8| match b { 2 => "w", 4 => "d", _ => "q" };
        let m = match ps { PsKind::Sll(b) => format!("psll{}", l(b)), PsKind::Srl(b) => format!("psrl{}", l(b)), PsKind::Sra(b) => format!("psra{}", l(b)), PsKind::Slldq => "pslldq".into(), PsKind::Srldq => "psrldq".into() };
        return Some(format!("{m} {},{k:#x}", x(dst)));
    }
    let name = match op {
        Movaps => "movaps", Movups => "movups", Movdqa => "movdqa", Movdqu => "movdqu", Movupd => "movupd", Pxor => "pxor", Pand => "pand", Pandn => "pandn", Por => "por",
        Xorps => "xorps", Xorpd => "xorpd", Punpcklbw => "punpcklbw", Punpcklwd => "punpcklwd", Punpckldq => "punpckldq", Punpcklqdq => "punpcklqdq", Punpckhbw => "punpckhbw",
        Punpckhdq => "punpckhdq", Pcmpeqb => "pcmpeqb", Pcmpeqd => "pcmpeqd", Pcmpgtb => "pcmpgtb", Packuswb => "packuswb", Paddb => "paddb", Paddq => "paddq", Paddd => "paddd",
        Psubd => "psubd", Pmuludq => "pmuludq", Pcmpgtd => "pcmpgtd", Pminub => "pminub", Pmaxub => "pmaxub", Punpckhwd => "punpckhwd", Punpckhqdq => "punpckhqdq", Movlhps => "movlhps",
        Movd => return Some(two("movd", 4)),
        Movq => return Some(two("movq", 8)),
        Movsd => return Some(two("movsd", 8)),
        Movss => return Some(two("movss", 4)),
        Movlps => return Some(two("movlps", 8)),
        Pshufd => return Some(format!("pshufd {},{},{k:#x}", x(dst), x(src))),
        Pshuflw => return Some(format!("pshuflw {},{},{k:#x}", x(dst), x(src))),
        Pshufhw => return Some(format!("pshufhw {},{},{k:#x}", x(dst), x(src))),
        Pinsrw => return Some(format!("pinsrw {},{},{k:#x}", x(dst), opnd(src, Width::W4, 2))),
        Pextrw => return Some(format!("pextrw {},{},{k:#x}", opnd(dst, Width::W4, 2), x(src))),
        Pmovmskb => return Some(format!("pmovmskb {},{}", opnd(dst, Width::W4, 4), x(src))),
        Movmskps => return Some(format!("movmskps {},{}", opnd(dst, Width::W4, 4), x(src))),
        PsImm => return None,
    };
    Some(format!("{name} {},{}", x(dst), x(src)))
}

/// The instruction as objdump writes it, after `norm`.
fn text(i: Instr) -> Option<String> {
    use Instr::*;
    let o = |x: Opnd, w: Width| opnd(x, w, bytes(w));
    let un = |u: Unary| ["not", "neg", "inc", "dec", "bswap"][u as usize];
    let (q, d) = (Width::W8, Width::W4);
    Some(match i {
        Alu { op, w, dst, src } => format!("{} {},{}", ALU[op as usize], o(dst, w), o(src, w)),
        Mov { w, dst, src } => format!("mov {},{}", o(dst, w), o(src, w)),
        Movx { signed, w, src_w, dst, src } => format!("mov{}x{} {},{}", if signed { "s" } else { "z" }, if signed && src_w == d { "d" } else { "" }, reg(dst, w), o(src, src_w)),
        Lea { w, dst, m } => format!("lea {},{}", reg(dst, w), mem(m)),
        Sh { op, w, dst, count } => format!("{} {},{}", ["rol", "ror", "rcl", "rcr", "shl", "shr", "sar"][op as usize], o(dst, w), cnt(count)),
        Shd { left, w, dst, src, count } => format!("sh{}d {},{},{}", if left { "l" } else { "r" }, o(dst, w), reg(src, w), cnt(count)),
        Un { op, w, dst } => format!("{} {}", un(op), o(dst, w)),
        MulDiv { op, w, src } => format!("{} {}", ["mul", "imul", "div", "idiv"][op as usize], o(src, w)),
        Imul { w, dst, src, imm: None } => format!("imul {},{}", reg(dst, w), o(src, w)),
        Imul { w, dst, src, imm: Some(k) } => format!("imul {},{},{}", reg(dst, w), o(src, w), imm(k, w)),
        Bit { op, w, dst, bit } => format!("{} {},{}", ["bt", "bts", "btr", "btc"][op as usize], o(dst, w), if let Opnd::Imm(k) = bit { imm(k, Width::W1) } else { o(bit, w) }),
        Setcc { c, dst } => format!("set{} {}", CC[c as usize], o(dst, Width::W1)),
        Cmov { c, w, dst, src } => format!("cmov{} {},{}", CC[c as usize], reg(dst, w), o(src, w)),
        Xchg { w, a, b } => format!("xchg {},{}", o(a, w), reg(b, w)),
        Push { src } => format!("push {}", o(src, q)),
        Pop { dst } => format!("pop {}", o(dst, q)),
        Call { t: Target::Direct(a) } => format!("call {a:x}"),
        Call { t: Target::Ind(x) } => format!("call {}", o(x, q)),
        Jmp { t: Target::Direct(a) } => format!("jmp {a:x}"),
        Jmp { t: Target::Ind(x) } => format!("jmp {}", o(x, q)),
        Jcc { c, t } => format!("j{} {t:x}", CC[c as usize]),
        Ret => "ret".into(),
        Ud2 => "ud2".into(),
        Syscall => "syscall".into(),
        Nop => "nop".into(),
        Setdoitm => "setdoitm".into(),
        Rddoitm { .. } => "rddoitm".into(),
        Sse { op, ps, dst, src, imm } => return sse(op, ps, dst, src, imm),
        RepMovs { w } => format!("rep movs {}es:[rdi],{}ds:[rsi]", ptr(bytes(w)), ptr(bytes(w))),
        RepStos { w } => format!("rep stos {}es:[rdi],{}", ptr(bytes(w)), reg(Gpr::Rax, w)),
        Cld => "cld".into(),
        Std => "std".into(),
        Scan { op, w, dst, src } => format!("{} {},{}", ["bsf", "bsr", "tzcnt"][op as usize], reg(dst, w), o(src, w)),
        Conv { w } => match w { Width::W2 => "cbw", Width::W4 => "cwde", _ => "cdqe" }.into(),
        Cwd { w } => match w { Width::W2 => "cwd", Width::W4 => "cdq", _ => "cqo" }.into(),
        Atomic { op, w, dst, src } => {
            let m = o(Opnd::Mem(dst), w);
            match op { LockOp::Alu(a) => format!("lock {} {m},{}", ALU[a as usize], o(src, w)), LockOp::Un(u) => format!("lock {} {m}", un(u)), LockOp::Xadd => format!("lock xadd {m},{}", o(src, w)), LockOp::Cmpxchg => format!("lock cmpxchg {m},{}", o(src, w)) }
        },
    })
}

fn cnt(c: Count) -> String { match c { Count::Imm(k) => format!("{k:#x}"), Count::Cl => "cl".into(), Count::One => "1".into() } }

/// objdump's text without comments and symbols, one blank after the mnemonic, no zero displacement, a RIP displacement with its sign's bits, and
/// one name for each thing it has several for: MOVABS, the NOPs, XCHG's operands (the memory one or the ModRM one first).
fn norm(t: &str) -> String {
    let t = t.split('#').next().unwrap();
    let t = t.split(" <").next().unwrap();
    let mut w: Vec<&str> = t.split_whitespace().collect();
    while w.len() > 1 && (w[0] == "data16" || w[0] == "cs" || w[0] == "ds" || w[0] == "repz" && w[1] != "ret" || w[0].starts_with("rex") || w[0] == "notrack" || w[0] == "bnd") { w.remove(0); }
    if w[0] == "nop" || w[0] == "pause" || w[0] == "endbr64" || w == ["xchg", "ax,ax"] { return if w.len() > 1 && w[1] == "esp" { "setdoitm".into() } else { "nop".into() }; }
    if w[0] == "movabs" { w[0] = "mov"; }
    w.join(" ").replace("+0x0]", "]")
}

fn same(ours: &str, theirs: &str, i: Instr) -> bool {
    if ours == theirs { return true; }
    // an XCHG names its operands in either order
    if let Instr::Xchg { .. } = i {
        let f = |s: &str| { let mut v: Vec<String> = s.trim_start_matches("xchg ").split(',').map(String::from).collect(); v.sort(); v };
        return f(ours) == f(theirs);
    }
    false
}

#[test]
fn text_is_what_objdump_reads() {
    let path = std::env::var_os("X86_ELF").or_else(|| std::env::var_os("X86_STATIC")).map(Into::into).unwrap_or_else(|| std::env::current_exe().unwrap());
    let out = match Command::new("objdump").args(["-d", "-j", ".text", "-M", "intel", "--insn-width=16"]).arg(&path).output() {
        Ok(o) if o.status.success() => o,
        _ => { eprintln!("skipped: objdump did not run on {}", path.display()); return; },
    };
    let out = String::from_utf8_lossy(&out.stdout);
    let mut code: Vec<u8> = vec![];
    let mut lines: BTreeMap<u64, &str> = BTreeMap::new();
    let mut start = None;
    for l in out.lines() {
        let mut f = l.split('\t');
        let Some(at) = f.next().and_then(|a| u64::from_str_radix(a.trim().strip_suffix(':')?, 16).ok()) else { continue };
        let (Some(b), Some(t)) = (f.next(), f.next()) else { continue };
        let b: Vec<u8> = b.split_whitespace().map(|x| u8::from_str_radix(x, 16).unwrap()).collect();
        let s = *start.get_or_insert(at);
        assert!(at >= s + code.len() as u64, "objdump goes back at {at:#x}");
        code.resize((at - s) as usize, 0); // objdump leaves out runs of zeros
        code.extend(b);
        lines.insert(at, t);
    }
    let start = start.expect("objdump's output was not read");
    let len = code.len();
    code.resize(len + 16, 0xcc);
    let (mut p, mut good, mut int3) = (0, 0u64, 0u64);
    let (mut bad, mut refused) = (vec![], BTreeMap::<String, u64>::new());
    while p < len {
        let at = start + p as u64;
        let t = lines.get(&at).copied();
        if code[p] == 0xcc { int3 += 1; p += 1; continue; }
        match decode(&code[p..], at) {
            Some((i, l)) => {
                let (ours, theirs) = (text(i), t.map(norm));
                match (&ours, &theirs) {
                    // objdump 2.42 has no name for RDDOITM
                    (Some(a), _) if a == "rddoitm" => good += 1,
                    (Some(a), Some(b)) if same(a, b, i) => good += 1,
                    _ => bad.push(format!("{at:#x}: ours {ours:?}, objdump's {theirs:?}")),
                }
                p += l;
            },
            None => {
                *refused.entry(t.map(|t| t.split_whitespace().next().unwrap_or("").to_string()).unwrap_or("inside an instruction".into())).or_default() += 1;
                p += 1;
                while p < len && !lines.contains_key(&(start + p as u64)) { p += 1; }
            },
        }
    }
    println!("{}: {len} bytes, {good} instructions as objdump has them, {int3} INT3, {} not, refused {refused:?}", path.display(), bad.len());
    for b in bad.iter().take(60) { println!("  {b}"); }
    assert!(good > 1000 && bad.is_empty(), "{} instructions read otherwise", bad.len());
    // the static image has nothing the decoder does not know
    if std::env::var_os("X86_STATIC").is_some_and(|s| s == path) { assert!(refused.is_empty(), "{refused:?}"); }
}
