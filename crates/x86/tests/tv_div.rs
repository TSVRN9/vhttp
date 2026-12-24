//! Division, shifts by CL and `u128` by a variable, both sides. Code that LLVM makes of our crates (or of the same source on its own) runs
//! through `sym_step`: the terms, evaluated from many states, are what `step_x` computes, and the result's term is the very one the MIR side
//! builds for the operation. Then what must be refused: a divisor that may be 0, a quotient that may not fit.
use ctcore::syntax::{BinOp, IntTy};
use vstd::prelude::Ghost;
use x86::decode::decode;
use x86::state::Flags;
use x86::step::step_x;
use x86::tv_mir_div::t_bin_nz;
use x86::tv_mir_int::tr;
use x86::tv_step::{sym_step, Go};
use x86::tv_sym::{SFl, Slot, MS};
use x86::tv_term::{bin, bin_c, konst, op_x, Arena, Fact, Node, Op};
use x86::tv_wide::w_mul;
use x86::tv_wide_mul::w_mul_over;
use x86::tv_wide_sh::w_shv;
use x86::xstate::XState;

const RIP: u64 = 0x1000;
const BASE: u64 = 0x20000;
const RSP: u64 = BASE + 0x108;
const CF: usize = 20;
const SLOT: usize = 24;
const XM: usize = 40;
// the registers' variables
const RAX: usize = 4;
const RCX: usize = 5;
const RDX: usize = 6;
const RSI: usize = 10;
const RDI: usize = 11;
const R8: usize = 12;

fn ev(a: &Arena, v: &[u64], t: usize) -> u64 {
    match a.ns[t] {
        Node::Var(k) => v[k],
        Node::Const(c) => c,
        Node::Bin(op, x, y) => op_x(op, ev(a, v, x), ev(a, v, y)),
        Node::Low(n, x) => { let r = ev(a, v, x); if n >= 8 { r } else { r & ((1u64 << (8 * n)) - 1) } },
        Node::Load(..) => panic!("no region here"),
        Node::Can(..) | Node::Live(..) => panic!("no permission here"),
    }
}

/// A state that knows every register, flag, XMM register but the last, and the 16 words under `rsp`.
fn sym() -> (Arena, MS) {
    let mut g: Vec<usize> = (4..20).collect();
    g[4] = 3;
    let stk = (0..16).map(|i| Slot { off: 128 - 8 * i as u64, n: 8, t: SLOT + i }).collect();
    let fl = SFl { cf: Some(CF), zf: Some(CF + 1), sf: Some(CF + 2), of: Some(CF + 3), lt: None };
    let x = (0..15).map(|i| Some((XM + 2 * i, XM + 1 + 2 * i))).collect();
    (Arena { ns: (0..XM + 32).map(Node::Var).collect() }, MS { g, fl, stk, pc: RIP, hs: vec![], log: vec![], x })
}

fn vals(r: &mut impl FnMut() -> u64) -> Vec<u64> {
    let mut v: Vec<u64> = (0..XM + 32).map(|_| r()).collect();
    v[0] = 0; // the load base: `RIP` is the offset in the image too
    v[3] = RSP;
    for f in 0..4 { v[CF + f] &= 1; }
    v
}

fn machine(v: &[u64]) -> XState {
    let mut gpr = [0; 16];
    for i in 0..16 { gpr[i] = if i == 4 { RSP } else { v[4 + i] }; }
    let mut mem = vec![0u8; 0x200];
    for i in 0..16 {
        let at = (RSP - 128 - BASE) as usize + 8 * i;
        mem[at..at + 8].copy_from_slice(&v[SLOT + i].to_le_bytes());
    }
    let b = |k: usize| Some(v[CF + k] == 1);
    let xmm = std::array::from_fn(|i| v[XM + 2 * i] as u128 | (v[XM + 1 + 2 * i] as u128) << 64);
    XState { rip: RIP, gpr, xmm, flags: Flags { cf: b(0), zf: b(1), sf: b(2), of: b(3), pf: None, af: None }, df: false, base: BASE, mem, wlo: 0, whi: 0x200, doitm: x86::state::Doitm::Nop }
}

/// `xor edx,edx; div rdi`
const DIV_RDI: &str = "31d248f7f7";
/// `xor edx,edx; div edi`
const DIV_EDI: &str = "31d2f7f7";
/// `mov cx,7; mov ax,0xfff; xor edx,edx; div cx`
const DIV_CX: &str = "66b9070066b8ff0f31d266f7f1";
/// `mov rax,rsi; xor edx,edx; div rdi`
const ARM64: &str = "4889f031d248f7f7";
/// `mov eax,esi; xor edx,edx; div edi`
const ARM32: &str = "89f031d2f7f7";
/// `lea rdi,[rax*2+7]; mov rax,rsi; xor edx,edx; div rdi`
const DIV_ODD: &str = "488d3c45070000004889f031d248f7f7";
/// `mov rax,rdi; movabs rcx,0xcccccccccccccccd; mul rcx; shr rdx,3`
const DIV10: &str = "4889f848b9cdcccccccccccccc48f7e148c1ea03";
/// `mov rax,rdi; movabs rcx,0xcccccccccccccccd; mul rcx; shr rdx,3; add rdx,rdx; lea rax,[rdx+rdx*4]; sub rdi,rax`
const REM10: &str = "4889f848b9cdcccccccccccccc48f7e148c1ea034801d2488d04924829c7";
/// `mov rax,rdi; shr rax,3; movabs rcx,0x2e8ba2e8ba2e8ba3; mul rcx; shr rdx,1`
const DIV88: &str = "4889f848c1e80348b9a38b2ebae8a28b2e48f7e148d1ea";
/// `mov rax,rdi; shr rax,3; movabs rcx,0x20c49ba5e353f7cf; mul rcx; shr rdx,4`
const DIV1000: &str = "4889f848c1e80348b9cff753e3a59bc42048f7e148c1ea04";
/// `mov rax,rdi; movabs rcx,0x431bde82d7b634db; mul rcx; shr rdx,0x12`
const DIV1000000: &str = "4889f848b9db34b6d782de1b4348f7e148c1ea12";
/// `mov rax,rdi; movabs rcx,0x346dc5d63886594b; mul rcx; shr rdx,0xb`
const DIV10000: &str = "4889f848b94b598638d6c56d3448f7e148c1ea0b";
/// `mov rax,rdi; movabs rcx,0x2492492492492493; mul rcx; mov rax,rdi; sub rax,rdx; shr rax,1; add rax,rdx; shr rax,2`
const DIV7: &str = "4889f848b9932449922449922448f7e14889f84829d048d1e84801d048c1e802";
/// `mov ecx,edi; mov eax,0xcccccccd; imul rax,rcx; shr rax,0x23`
const DIV10_32: &str = "89f9b8cdcccccc480fafc148c1e823";
/// `movzx eax,di; shr eax,2; imul eax,eax,0x147b; shr eax,0x11`
const DIV100_16: &str = "0fb7c7c1e80269c07b140000c1e811";
/// `movzx eax,di; imul eax,eax,0xcccd; shr eax,0x13`
const DIV10_16: &str = "0fb7c769c0cdcc0000c1e813";
/// `xor r8d,r8d; mov eax,1; shld r8,rax,cl; mov r9d,1; shl r9,cl; xor r10d,r10d; test cl,0x40; cmovne r8,r9; cmovne r9,r10`
const ONE_SHL: &str = "4531c0b801000000490fa5c041b90100000049d3e14531d2f6c1404d0f45c14d0f45ca";
/// `mov rdx,rsi; mov rax,rdi; shld rdx,rdi,cl; shl rax,cl; xor r8d,r8d; test cl,0x40; cmovne rdx,rax; cmovne rax,r8`
const SHL: &str = "4889f24889f8480fa5fa48d3e04531c0f6c140480f45d0490f45c0";
/// `mov rax,rdi; shrd rax,rsi,cl; shr rsi,cl; xor edx,edx; test cl,0x40; cmovne rax,rsi; cmove rdx,rsi`
const SHR: &str = "4889f8480fadf048d3ee31d2f6c140480f45c6480f44d6";
/// `mov rsi,-2; rol rsi,cl`
const ROL_HOLE: &str = "48c7c6feffffff48d3c6";
/// `shld rdx,rdi,cl`
const SHLD_CL: &str = "480fa5fa";
/// `shrd rdx,rdi,cl`
const SHRD_CL: &str = "480fadfa";
/// `shld rcx,rcx,cl`
const SHLD_CL_SAME: &str = "480fa5c9";
/// `shld [rsp-128],rdi,cl`
const SHLD_MEM: &str = "480fa57c2480";
/// `rol rdx,cl`
const ROL_CL: &str = "48d3c2";
/// `ror rdx,cl`
const ROR_CL: &str = "48d3ca";
/// `rol rcx,cl`
const ROL_RCX: &str = "48d3c1";
/// `mov r10,rdx; mov rax,rdx; test r8,r8; setne dl; test rax,rax; setne r10b; and r10b,dl; mul rcx; mov r9,rax; seto r11b; mov rax,r8; mul rsi; seto r8b; or r8b,r11b; or r8b,r10b; add r9,rax; mov rax,rsi; mul rcx; add rdx,r9; setb cl; or cl,r8b; mov [rsp-112],cl`
const MULO: &str = "4989d24889d04d85c00f95c24885c0410f95c24120d248f7e14989c1410f90c34c89c048f7e6410f90c04508d84508d04901c14889f048f7e14c01ca0f92c14408c1884c2490";
/// `mov rax,rsi; mul rcx; mov r8,rax; seto r9b; mov rax,rdi; mul rcx; add rdx,r8; setb cl; or cl,r9b; movzx ecx,cl`
const MULW: &str = "4889f048f7e14989c0410f90c14889f848f7e14c01c20f92c14408c90fb6c9";
/// `xor edx,edx; div cl`
const R_DIV_CL: &str = "31d2f6f1";
/// `xor edx,edx; idiv rdi`
const R_IDIV: &str = "31d248f7ff";
/// `xor edx,edx; div qword ptr [rsp-128]`
const R_DIV_MEM: &str = "31d248f7742480";
/// `rol edx,cl`
const R_ROL32: &str = "d3c2";
/// `shld edx,edi,cl`
const R_SHLD32: &str = "0fa5fa";
/// `div rdi`
const R_RDX: &str = "48f7f7";
/// `mov edx,1; div rdi`
const R_RDX1: &str = "ba0100000048f7f7";

fn bytes(h: &str) -> Vec<u8> { (0..h.len() / 2).map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap()).collect() }

fn steps(a: &mut Arena, m: &mut MS, fs: &Vec<Fact>, code: &[u8]) -> bool {
    let mut k = 0;
    while k < code.len() {
        let (i, l) = decode(&code[k..], RIP + k as u64).expect("decodes");
        match sym_step(a, 0x100, &vec![], fs, m, &i, l as u64) { Some((Go::On, _)) => {}, _ => return false }
        k += l;
    }
    true
}

/// Runs `h` both ways from states where `fs` holds. The end's arena and state.
fn run(name: &str, h: &str, facts: impl Fn(&mut Arena) -> Vec<Fact>) -> (Arena, MS) {
    let code = bytes(h);
    let (mut a, mut m) = sym();
    let fs = facts(&mut a);
    assert!(steps(&mut a, &mut m, &fs, &code), "{name} is refused");
    let mut z = 0x9e37_79b9_7f4a_7c15u64;
    let mut n = 0u64;
    let mut rnd = move || {
        z ^= z << 13; z ^= z >> 7; z ^= z << 17;
        n += 1;
        match z % 8 { 0 => 0, 1 => u64::MAX, 2 => 1 << (n % 64), 3 | 4 => z >> (n % 64), _ => z }
    };
    let mut seen = 0;
    for _ in 0..4000 {
        let v = vals(&mut rnd);
        if fs.iter().any(|f| ev(&a, &v, f.t) != f.v) { continue; }
        seen += 1;
        let mut s = machine(&v);
        while s.rip < RIP + code.len() as u64 {
            assert!(step_x(0, &code[(s.rip - RIP) as usize..], &mut s), "{name}: the machine faults");
        }
        for r in 0..16 { assert_eq!(ev(&a, &v, m.g[r]), s.gpr[r], "{name}: register {r}"); }
        for k in &m.stk {
            let at = (RSP - k.off - BASE) as usize;
            let mut w = [0; 8];
            w[..k.n as usize].copy_from_slice(&s.mem[at..at + k.n as usize]);
            assert_eq!(ev(&a, &v, k.t), u64::from_le_bytes(w), "{name}: slot {}", k.off);
        }
        for (f, t, x) in [("cf", m.fl.cf, s.flags.cf), ("zf", m.fl.zf, s.flags.zf), ("sf", m.fl.sf, s.flags.sf), ("of", m.fl.of, s.flags.of)] {
            if let Some(t) = t { assert_eq!(Some(ev(&a, &v, t) == 1), x, "{name}: {f}"); }
        }
    }
    assert!(seen > 100, "{name}: {seen} states");
    (a, m)
}

fn none(_: &mut Arena) -> Vec<Fact> { vec![] }

/// `t != 0` as the branch before the division leaves it.
fn not0(a: &mut Arena, t: usize) -> Fact { Fact { t: bin_c(a, Op::Eq, t, 0, 8), v: 0 } }

/// The MIR operator on two variables, cut to its type as `e_bin` cuts them.
fn mir(a: &mut Arena, op: BinOp, it: IntTy, w: u8, x: usize, y: Result<usize, u64>) -> usize {
    let x = tr(a, w, x);
    let y = match y { Ok(y) => tr(a, w, y), Err(c) => konst(a, c) };
    t_bin_nz(a, &op, &it, w, x, y).expect("taken")
}

fn show(a: &Arena, t: usize) -> String {
    match a.ns[t] {
        Node::Var(k) => format!("v{k}"),
        Node::Const(c) => format!("{c:#x}"),
        Node::Bin(op, x, y) => format!("op{}({}, {})", op as u8, show(a, x), show(a, y)),
        Node::Low(n, x) => format!("Low({n}, {})", show(a, x)),
        Node::Load(..) => "load".into(),
        Node::Live(..) => "live".into(),
        Node::Can(..) => "can".into(),
    }
}

fn same(name: &str, a: &Arena, machine: usize, mir: usize) {
    assert!(machine == mir, "{name}:\n  machine {}\n  mir     {}", show(a, machine), show(a, mir));
}

#[test]
fn division_by_a_variable() {
    let d = |a: &mut Arena| vec![not0(a, RDI)];
    let (mut a, m) = run("div rdi", ARM64, d);
    let (q, r) = (mir(&mut a, BinOp::Div, IntTy::U64, 64, RSI, Ok(RDI)), mir(&mut a, BinOp::Rem, IntTy::U64, 64, RSI, Ok(RDI)));
    same("/ u64", &a, m.g[0], q);
    same("% u64", &a, m.g[2], r);
    // LLVM's short cut: both operands below 2^32
    let (mut a, m) = run("div edi, both short", ARM32, |a| {
        let o = bin(a, Op::Or, RDI, RSI, 8);
        let h = bin_c(a, Op::Shr, o, 32, 8);
        vec![not0(a, RDI), Fact { t: bin_c(a, Op::Eq, h, 0, 8), v: 1 }]
    });
    let (q, r) = (mir(&mut a, BinOp::Div, IntTy::U64, 64, RSI, Ok(RDI)), mir(&mut a, BinOp::Rem, IntTy::U64, 64, RSI, Ok(RDI)));
    same("/ u64, short", &a, m.g[0], q);
    same("% u64, short", &a, m.g[2], r);
    // u32
    let (mut a, m) = run("div edi", ARM32, |a| { let e = tr(a, 32, RDI); vec![not0(a, e)] });
    let (q, r) = (mir(&mut a, BinOp::Div, IntTy::U32, 32, RSI, Ok(RDI)), mir(&mut a, BinOp::Rem, IntTy::U32, 32, RSI, Ok(RDI)));
    same("/ u32", &a, m.g[0], q);
    same("% u32", &a, m.g[2], r);
    // an odd divisor needs no fact, nor does a constant
    run("div by 2x + 7", DIV_ODD, none);
    run("div cx", DIV_CX, none);
}

#[test]
fn division_by_a_constant() {
    for (n, h, r, op, c) in [
        ("/ 10", DIV10, 2, BinOp::Div, 10u64), ("% 10", REM10, 7, BinOp::Rem, 10), ("/ 88", DIV88, 2, BinOp::Div, 88), ("/ 1000", DIV1000, 2, BinOp::Div, 1000),
        ("/ 1000000", DIV1000000, 2, BinOp::Div, 1_000_000), ("/ 10000", DIV10000, 2, BinOp::Div, 10000), ("/ 7", DIV7, 0, BinOp::Div, 7),
    ] {
        let (mut a, m) = run(n, h, none);
        let t = mir(&mut a, op, IntTy::U64, 64, RDI, Err(c));
        same(n, &a, m.g[r], t);
    }
    let (mut a, m) = run("u32 / 10", DIV10_32, none);
    let t = mir(&mut a, BinOp::Div, IntTy::U32, 32, RDI, Err(10));
    same("u32 / 10", &a, m.g[0], t);
    for (n, h, c) in [("u16 / 100", DIV100_16, 100), ("u16 / 10", DIV10_16, 10)] {
        let (mut a, m) = run(n, h, none);
        let t = mir(&mut a, BinOp::Div, IntTy::U16, 16, RDI, Err(c));
        same(n, &a, m.g[0], t);
    }
}

#[test]
fn shifts_by_cl() {
    for (n, h) in [("shld", SHLD_CL), ("shrd", SHRD_CL), ("shld rcx, rcx", SHLD_CL_SAME), ("shld [m]", SHLD_MEM), ("rol", ROL_CL), ("ror", ROR_CL), ("rol rcx", ROL_RCX)] {
        run(n, h, none);
    }
    let (mut a, m) = run("rol -2, cl", ROL_HOLE, none);
    let one = konst(&mut a, 1);
    let b = mir(&mut a, BinOp::Shl, IntTy::U64, 64, one, Ok(RCX));
    let t = bin_c(&mut a, Op::Xor, b, u64::MAX, 8);
    same("!(1 << n)", &a, m.g[6], t);
}

#[test]
fn wide_shifts_by_a_variable() {
    let (mut a, m) = run("u128 <<", SHL, none);
    let r = w_shv(&mut a, true, (RDI, RSI), RCX);
    same("<<, low", &a, m.g[0], r.0);
    same("<<, high", &a, m.g[2], r.1);
    // the count as a u32
    let n = tr(&mut a, 32, RCX);
    let r2 = w_shv(&mut a, true, (RDI, RSI), n);
    assert_eq!(r, r2);
    let (mut a, m) = run("u128 >>", SHR, none);
    let r = w_shv(&mut a, false, (RDI, RSI), RCX);
    same(">>, low", &a, m.g[0], r.0);
    same(">>, high", &a, m.g[2], r.1);
    let (mut a, m) = run("1 << n", ONE_SHL, none);
    let (o, z) = (konst(&mut a, 1), konst(&mut a, 0));
    let r = w_shv(&mut a, true, (o, z), RCX);
    same("1 << n, low", &a, m.g[9], r.0);
    same("1 << n, high", &a, m.g[8], r.1);
}

fn pair(l: u64, h: u64) -> u128 { l as u128 | (h as u128) << 64 }

#[test]
fn wide_operations_are_native() {
    const W: [u64; 9] = [0, 1, 2, 0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000, u64::MAX, u64::MAX - 1, 0xffff_ffff, 0x0123_4567_89ab_cdef];
    let mut a = Arena { ns: (0..4).map(Node::Var).collect() };
    let o = w_mul_over(&mut a, (0, 1), (2, 3));
    let (l, r) = (w_shv(&mut a, true, (0, 1), 2), w_shv(&mut a, false, (0, 1), 2));
    for x in W { for y in W {
        for z in W { for w in W {
            let v = [x, y, z, w];
            assert_eq!(ev(&a, &v, o), pair(x, y).overflowing_mul(pair(z, w)).1 as u64, "{v:x?}");
        } }
        for n in 0..256u64 {
            let v = [x, y, n, 0];
            assert_eq!(pair(ev(&a, &v, l.0), ev(&a, &v, l.1)), pair(x, y).wrapping_shl(n as u32), "{x:x} {y:x} << {n}");
            assert_eq!(pair(ev(&a, &v, r.0), ev(&a, &v, r.1)), pair(x, y).wrapping_shr(n as u32), "{x:x} {y:x} >> {n}");
        }
    } }
}

#[test]
fn checked_wide_multiplication() {
    // rsi and rdx times rcx and r8
    let (mut a, m) = run("u128 *", MULO, none);
    let (x, y) = ((RSI, RDX), (RCX, R8));
    let p = w_mul(&mut a, x, y);
    let o = w_mul_over(&mut a, x, y);
    same("*, low", &a, m.g[0], p.0);
    same("*, high", &a, m.g[2], p.1);
    let s = m.stk.iter().find(|k| k.off == 112 && k.n == 1).expect("the flag's slot");
    same("*, overflow", &a, s.t, o);
    // rdi and rsi times the word rcx
    let (mut a, m) = run("u128 * u64", MULW, none);
    let z = konst(&mut a, 0);
    let (x, y) = ((RDI, RSI), (RCX, z));
    let p = w_mul(&mut a, x, y);
    let o = w_mul_over(&mut a, x, y);
    same("* u64, low", &a, m.g[0], p.0);
    same("* u64, high", &a, m.g[2], p.1);
    same("* u64, overflow", &a, m.g[1], o);
    // of two words there is none
    let o = w_mul_over(&mut a, (RDI, z), (RCX, z));
    assert!(matches!(a.ns[o], Node::Const(0)), "{}", show(&a, o));
}

#[test]
fn refused() {
    let no = |n: &str, h: &str, facts: &dyn Fn(&mut Arena) -> Vec<Fact>| {
        let (mut a, mut m) = sym();
        let fs = facts(&mut a);
        assert!(!steps(&mut a, &mut m, &fs, &bytes(h)), "{n} is taken");
    };
    no("div by what may be 0", DIV_RDI, &none);
    no("div edi by what may be 0", DIV_EDI, &none);
    // rdi is not 0, but its low half may be
    no("div edi, only rdi known", DIV_EDI, &|a| vec![not0(a, RDI)]);
    no("the fact that it is 0", DIV_RDI, &|a| vec![Fact { t: bin_c(a, Op::Eq, RDI, 0, 8), v: 1 }]);
    no("a fact on the dividend", DIV_RDI, &|a| vec![not0(a, RAX)]);
    no("rdx unknown: the quotient may not fit", R_RDX, &|a| vec![not0(a, RDI)]);
    no("rdx 1", R_RDX1, &|a| vec![not0(a, RDI)]);
    no("a byte's div", R_DIV_CL, &|a| { let c = tr(a, 8, RCX); vec![not0(a, c)] });
    no("idiv", R_IDIV, &|a| vec![not0(a, RDI)]);
    no("div by memory that may be 0", R_DIV_MEM, &none);
    no("rol edx, cl", R_ROL32, &none);
    no("shld edx, edi, cl", R_SHLD32, &none);
    // div by a slot that is not 0
    run("div [m]", R_DIV_MEM, |a| vec![not0(a, SLOT)]);
    // MIR: a signed division, and `%` by the constant 0
    let (mut a, _) = sym();
    let (c, z) = (konst(&mut a, 7), konst(&mut a, 0));
    assert!(t_bin_nz(&mut a, &BinOp::Div, &IntTy::I64, 64, RDI, c).is_none());
    assert!(t_bin_nz(&mut a, &BinOp::Rem, &IntTy::I64, 64, RDI, c).is_none());
    assert!(x86::tv_mir_div::t_div(&mut a, true, false, Ghost::assume_new(), Ghost::assume_new(), RDI, z).is_none());
    // the short cut's fact makes nothing of a division of 64 bits
    let (mut a, m) = run("div edi of unknown halves", ARM32, |a| { let e = tr(a, 32, RDI); vec![not0(a, e)] });
    let q = mir(&mut a, BinOp::Div, IntTy::U64, 64, RSI, Ok(RDI));
    assert_ne!(m.g[0], q);
}
