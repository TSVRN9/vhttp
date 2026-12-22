//! `exec_shift_x` and `exec_arith_x` against this CPU: every op at every width on edge and random register values, with
//! random flags in. Registers are compared in full, and each flag the model defines. `unsafe` here is for `asm!` only.
#![cfg(target_arch = "x86_64")]

use core::arch::asm;
use x86::grp_arith::exec_arith_x;
use x86::grp_shift::exec_shift_x;
use x86::isa::*;
use x86::state::{Flags, Doitm};
use x86::xstate::XState;

const EDGES: [u64; 17] = [
    0, 1, 2, 3, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff, 0x7fff_ffff_ffff_ffff,
    0x8000_0000_0000_0000, 0xffff_ffff_ffff_fffe, u64::MAX,
];
const ROUNDS: usize = 4000;
const WIDTHS: [Width; 4] = [Width::W1, Width::W2, Width::W4, Width::W8];
/// The bits of RFLAGS for CF, PF, AF, ZF, SF, OF.
const FBITS: [u32; 6] = [0, 2, 4, 6, 7, 11];

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn val(&mut self) -> u64 {
        match self.next() % 4 {
            0 => EDGES[(self.next() % EDGES.len() as u64) as usize],
            1 => self.next() % 256,
            _ => self.next(),
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Regs {
    a: u64,
    c: u64,
    d: u64,
    /// Bit `k` is the flag at `FBITS[k]`.
    f: u8,
}

fn regs(r: &mut Rng) -> Regs {
    Regs { a: r.val(), c: r.val(), d: r.val(), f: r.next() as u8 & 0x3f }
}

fn rflags(f: u8) -> u64 {
    FBITS.iter().enumerate().fold(0x202, |x, (k, b)| x | (((f >> k) as u64 & 1) << b))
}

macro_rules! run1 {
    ($r:ident, $ins:expr) => {{
        let (mut a, mut c, mut d, mut f) = ($r.a, $r.c, $r.d, rflags($r.f));
        // SAFETY: the instruction writes only the registers and flags declared here; the flags popped have DF clear.
        unsafe {
            asm!("push {f}", "popfq", $ins, "pushfq", "pop {f}", f = inout(reg) f, inout("rax") a, inout("rcx") c,
                inout("rdx") d)
        }
        (a, c, d, f)
    }};
}

macro_rules! by_w {
    ($w:ident, $r:ident, $b:literal, $h:literal, $e:literal, $q:literal) => {
        match $w {
            Width::W1 => run1!($r, $b),
            Width::W2 => run1!($r, $h),
            Width::W4 => run1!($r, $e),
            _ => run1!($r, $q),
        }
    };
}

fn model(i: Instr, r: Regs) -> Option<XState> {
    let mut gpr = [0x5555_5555_5555_5555u64; 16];
    (gpr[0], gpr[1], gpr[2]) = (r.a, r.c, r.d);
    let b = |k: u8| Some(r.f >> k & 1 == 1);
    let flags = Flags { cf: b(0), pf: b(1), af: b(2), zf: b(3), sf: b(4), of: b(5) };
    let mut s = XState { rip: 0, gpr, xmm: [0; 16], flags, df: false, doitm: Doitm::Nop, base: 0, mem: Vec::new(), wlo: 0, whi: 0 };
    let ok = match i {
        Instr::Sh { .. } | Instr::Shd { .. } => exec_shift_x(0, &i, &mut s),
        _ => exec_arith_x(0, &i, &mut s),
    };
    ok.then_some(s)
}

fn same(i: &str, r: Regs, m: &XState, cpu: (u64, u64, u64, u64)) {
    let (a, c, d, f) = cpu;
    assert_eq!((m.gpr[0], m.gpr[1], m.gpr[2]), (a, c, d), "{i}: registers from {r:x?}");
    for k in 3..16 {
        assert_eq!(m.gpr[k], 0x5555_5555_5555_5555, "{i}: register {k} from {r:x?}");
    }
    let g = m.flags;
    for (k, x) in [g.cf, g.pf, g.af, g.zf, g.sf, g.of].into_iter().enumerate() {
        if let Some(x) = x {
            assert_eq!(x, f >> FBITS[k] & 1 == 1, "{i}: flag bit {} from {r:x?}", FBITS[k]);
        }
    }
}

const RAX: Opnd = Opnd::Reg(Gpr::Rax);
const RCX: Opnd = Opnd::Reg(Gpr::Rcx);

fn shift_cpu(op: Shift, w: Width, one: bool, r: Regs) -> (u64, u64, u64, u64) {
    macro_rules! sh {
        ($m:literal) => {
            if one {
                match w {
                    Width::W1 => run1!(r, concat!($m, " al, 1")),
                    Width::W2 => run1!(r, concat!($m, " ax, 1")),
                    Width::W4 => run1!(r, concat!($m, " eax, 1")),
                    _ => run1!(r, concat!($m, " rax, 1")),
                }
            } else {
                match w {
                    Width::W1 => run1!(r, concat!($m, " al, cl")),
                    Width::W2 => run1!(r, concat!($m, " ax, cl")),
                    Width::W4 => run1!(r, concat!($m, " eax, cl")),
                    _ => run1!(r, concat!($m, " rax, cl")),
                }
            }
        };
    }
    match op {
        Shift::Rol => sh!("rol"),
        Shift::Ror => sh!("ror"),
        Shift::Rcl => sh!("rcl"),
        Shift::Rcr => sh!("rcr"),
        Shift::Shl => sh!("shl"),
        Shift::Shr => sh!("shr"),
        Shift::Sar => sh!("sar"),
    }
}

#[test]
fn shifts_and_rotates() {
    let mut g = Rng(0x9e37_79b9_7f4a_7c15);
    for op in [Shift::Rol, Shift::Ror, Shift::Rcl, Shift::Rcr, Shift::Shl, Shift::Shr, Shift::Sar] {
        for w in WIDTHS {
            for n in 0..ROUNDS {
                let mut r = regs(&mut g);
                // every count 0-255, several times over
                r.c = (r.c & !0xff) | (n % 256) as u64;
                for (count, one) in [(Count::Cl, false), (Count::One, true)] {
                    let m = model(Instr::Sh { op, w, dst: RAX, count }, r).expect("a shift with CF defined");
                    same(&format!("{} {w_} one={one}", name(op), w_ = bits(w)), r, &m, shift_cpu(op, w, one, r));
                }
            }
        }
    }
}

fn name(op: Shift) -> &'static str {
    match op {
        Shift::Rol => "rol",
        Shift::Ror => "ror",
        Shift::Rcl => "rcl",
        Shift::Rcr => "rcr",
        Shift::Shl => "shl",
        Shift::Shr => "shr",
        Shift::Sar => "sar",
    }
}

fn bits(w: Width) -> u32 {
    match w {
        Width::W1 => 8,
        Width::W2 => 16,
        Width::W4 => 32,
        _ => 64,
    }
}

#[test]
fn double_shifts() {
    let mut g = Rng(0x2545_f491_4f6c_dd1d);
    for w in [Width::W2, Width::W4, Width::W8] {
        for n in 0..4 * ROUNDS {
            let mut r = regs(&mut g);
            r.c = (r.c & !0xff) | (n % 256) as u64;
            for left in [true, false] {
                let i = Instr::Shd { left, w, dst: RAX, src: Gpr::Rdx, count: Count::Cl };
                let t = (r.c & 0xff) % if w == Width::W8 { 64 } else { 32 };
                let m = model(i, r);
                // undefined, so `None`, exactly when the masked count exceeds the operand size
                assert_eq!(m.is_none(), t > bits(w) as u64, "shd {w_} from {r:x?}", w_ = bits(w));
                let Some(m) = m else { continue };
                let cpu = match (left, w) {
                    (true, Width::W2) => run1!(r, "shld ax, dx, cl"),
                    (true, Width::W4) => run1!(r, "shld eax, edx, cl"),
                    (true, _) => run1!(r, "shld rax, rdx, cl"),
                    (false, Width::W2) => run1!(r, "shrd ax, dx, cl"),
                    (false, Width::W4) => run1!(r, "shrd eax, edx, cl"),
                    (false, _) => run1!(r, "shrd rax, rdx, cl"),
                };
                same(&format!("shd left={left} {}", bits(w)), r, &m, cpu);
            }
        }
    }
}

#[test]
fn one_operand() {
    let mut g = Rng(0x6c62_272e_07bb_0142);
    for w in WIDTHS {
        for _ in 0..ROUNDS {
            let r = regs(&mut g);
            for op in [Unary::Not, Unary::Neg, Unary::Inc, Unary::Dec] {
                let m = model(Instr::Un { op, w, dst: RAX }, r).expect("unary");
                let cpu = match op {
                    Unary::Not => by_w!(w, r, "not al", "not ax", "not eax", "not rax"),
                    Unary::Neg => by_w!(w, r, "neg al", "neg ax", "neg eax", "neg rax"),
                    Unary::Inc => by_w!(w, r, "inc al", "inc ax", "inc eax", "inc rax"),
                    _ => by_w!(w, r, "dec al", "dec ax", "dec eax", "dec rax"),
                };
                same(&format!("unary {} {}", op as u8, bits(w)), r, &m, cpu);
            }
            if w == Width::W4 || w == Width::W8 {
                let m = model(Instr::Un { op: Unary::Bswap, w, dst: RAX }, r).expect("bswap");
                let cpu = if w == Width::W4 { run1!(r, "bswap eax") } else { run1!(r, "bswap rax") };
                same(&format!("bswap {}", bits(w)), r, &m, cpu);
            }
        }
    }
}

/// Whether DIV or IDIV of `r` by `rcx` at `w` completes, computed with Rust's own division.
fn divides(signed: bool, w: Width, r: Regs) -> bool {
    let n = bits(w);
    let mask = u64::MAX >> (64 - n);
    let (hi, lo) = if w == Width::W1 { (r.a >> 8 & 0xff, r.a & 0xff) } else { (r.d & mask, r.a & mask) };
    let u = (hi as u128) << n | lo as u128;
    let d = r.c & mask;
    if signed {
        let x = ((u << (128 - 2 * n)) as i128) >> (128 - 2 * n);
        let y = (((d as u128) << (128 - n)) as i128) >> (128 - n);
        x.checked_div(y).is_some_and(|q| q >= -(1i128 << (n - 1)) && q < 1i128 << (n - 1))
    } else {
        u.checked_div(d as u128).is_some_and(|q| q <= mask as u128)
    }
}

#[test]
fn multiply_and_divide() {
    let mut g = Rng(0xda94_2042_e4dd_58b5);
    for w in WIDTHS {
        let mut done = [0usize; 2];
        for n in 0..4 * ROUNDS {
            let mut r = regs(&mut g);
            // a high half that is small, or the sign of the low half, so that most divisions complete
            match n % 4 {
                0 => r.d = 0,
                1 => r.d = ((r.a << (64 - bits(w))) as i64 >> 63) as u64,
                2 => r.d %= 16,
                _ => {}
            }
            if w == Width::W1 && n % 4 != 3 {
                let h = if n % 4 == 1 { if r.a & 0x80 != 0 { 0xff } else { 0 } } else { r.d & 0xff };
                r.a = (r.a & !0xff00) | h << 8;
            }
            for op in [MulDiv::Mul, MulDiv::Imul] {
                let m = model(Instr::MulDiv { op, w, src: RCX }, r).expect("multiply");
                let cpu = if op == MulDiv::Mul {
                    by_w!(w, r, "mul cl", "mul cx", "mul ecx", "mul rcx")
                } else {
                    by_w!(w, r, "imul cl", "imul cx", "imul ecx", "imul rcx")
                };
                same(&format!("mul signed={} {}", op == MulDiv::Imul, bits(w)), r, &m, cpu);
            }
            for (k, op) in [MulDiv::Div, MulDiv::Idiv].into_iter().enumerate() {
                let m = model(Instr::MulDiv { op, w, src: RCX }, r);
                assert_eq!(m.is_some(), divides(k == 1, w, r), "div signed={} {} from {r:x?}", k == 1, bits(w));
                let Some(m) = m else { continue };
                done[k] += 1;
                let cpu = if k == 0 {
                    by_w!(w, r, "div cl", "div cx", "div ecx", "div rcx")
                } else {
                    by_w!(w, r, "idiv cl", "idiv cx", "idiv ecx", "idiv rcx")
                };
                same(&format!("div signed={} {}", k == 1, bits(w)), r, &m, cpu);
            }
        }
        assert!(done[0] > ROUNDS && done[1] > ROUNDS / 2, "too few divisions completed: {done:?}");
    }
}

#[test]
fn two_and_three_operand_imul() {
    let mut g = Rng(0x1234_5678_9abc_def1);
    for w in [Width::W2, Width::W4, Width::W8] {
        for _ in 0..4 * ROUNDS {
            let r = regs(&mut g);
            let i = |imm| Instr::Imul { w, dst: Gpr::Rax, src: RCX, imm };
            let check = |imm, cpu| same(&format!("imul {imm:?} {}", bits(w)), r, &model(i(imm), r).expect("imul"), cpu);
            check(None, by_w!(w, r, "ud2", "imul ax, cx", "imul eax, ecx", "imul rax, rcx"));
            check(Some(-7), by_w!(w, r, "ud2", "imul ax, cx, -7", "imul eax, ecx, -7", "imul rax, rcx, -7"));
            check(Some(10000), by_w!(w, r, "ud2", "imul ax, cx, 10000", "imul eax, ecx, 10000", "imul rax, rcx, 10000"));
        }
    }
}

#[test]
fn sign_extensions() {
    let mut g = Rng(0x0fed_cba9_8765_4321);
    for _ in 0..ROUNDS {
        let r = regs(&mut g);
        for w in [Width::W2, Width::W4, Width::W8] {
            let m = model(Instr::Conv { w }, r).expect("conv");
            let cpu = by_w!(w, r, "ud2", "cbw", "cwde", "cdqe");
            same(&format!("conv {}", bits(w)), r, &m, cpu);
            let m = model(Instr::Cwd { w }, r).expect("cwd");
            let cpu = by_w!(w, r, "ud2", "cwd", "cdq", "cqo");
            same(&format!("cwd {}", bits(w)), r, &m, cpu);
        }
    }
}
