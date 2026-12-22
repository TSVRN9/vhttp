//! Differential test of `step::step_x` against this CPU (docs/x86/tasks.md, cl-x86-diff). Encodings are enumerated
//! byte by byte and `decode` says which exist, so no form is missed; a sample of each row runs on random and edge
//! states, natively and in the model, and the two final states are compared. The model refusing what the CPU runs is a
//! refusal (counted and listed); the model running what faults, or any difference in a register, a byte, a defined
//! flag, DF or the next `rip`, is a failure.
//!
//! One arena at a low address: guard, a data window of two pages (the second read-only), guard, code pages, a cell
//! page. The window is the model's memory; the code is not in it. `unsafe` and `asm` are this harness's.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use core::arch::{asm, global_asm};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::atomic::{AtomicBool, Ordering};
use x86::decode::decode;
use x86::isa::*;
use x86::state::{Flags, Doitm};
use x86::step::step_x;
use x86::xops::{Ops, XOps};
use x86::xstate::XState;

// ---- the trampoline ----

/// The guest's registers, in and out.
#[repr(C, align(16))]
#[derive(Clone, Copy)]
struct Regs {
    gpr: [u64; 16],
    rflags: u64,
    pad: u64,
    xmm: [u128; 16],
}

global_asm!(
    ".pushsection .bss.diff,\"aw\",@nobits",
    ".balign 16",
    ".global diff_regs",
    "diff_regs: .zero 400",
    ".global diff_code",
    "diff_code: .zero 8",
    "diff_hsp: .zero 8",
    ".popsection",
    ".pushsection .text.diff,\"ax\",@progbits",
    ".global diff_enter",
    "diff_enter:",
    "push rbp", "push rbx", "push r12", "push r13", "push r14", "push r15",
    "mov [rip + diff_hsp], rsp",
    "movdqa xmm0, [rip + diff_regs + 144]", "movdqa xmm1, [rip + diff_regs + 160]",
    "movdqa xmm2, [rip + diff_regs + 176]", "movdqa xmm3, [rip + diff_regs + 192]",
    "movdqa xmm4, [rip + diff_regs + 208]", "movdqa xmm5, [rip + diff_regs + 224]",
    "movdqa xmm6, [rip + diff_regs + 240]", "movdqa xmm7, [rip + diff_regs + 256]",
    "movdqa xmm8, [rip + diff_regs + 272]", "movdqa xmm9, [rip + diff_regs + 288]",
    "movdqa xmm10, [rip + diff_regs + 304]", "movdqa xmm11, [rip + diff_regs + 320]",
    "movdqa xmm12, [rip + diff_regs + 336]", "movdqa xmm13, [rip + diff_regs + 352]",
    "movdqa xmm14, [rip + diff_regs + 368]", "movdqa xmm15, [rip + diff_regs + 384]",
    "push qword ptr [rip + diff_regs + 128]",
    "popfq",
    "mov rax, [rip + diff_regs + 0]", "mov rcx, [rip + diff_regs + 8]", "mov rdx, [rip + diff_regs + 16]",
    "mov rbx, [rip + diff_regs + 24]", "mov rbp, [rip + diff_regs + 40]", "mov rsi, [rip + diff_regs + 48]",
    "mov rdi, [rip + diff_regs + 56]", "mov r8, [rip + diff_regs + 64]", "mov r9, [rip + diff_regs + 72]",
    "mov r10, [rip + diff_regs + 80]", "mov r11, [rip + diff_regs + 88]", "mov r12, [rip + diff_regs + 96]",
    "mov r13, [rip + diff_regs + 104]", "mov r14, [rip + diff_regs + 112]", "mov r15, [rip + diff_regs + 120]",
    "mov rsp, [rip + diff_regs + 32]",
    "jmp qword ptr [rip + diff_code]",
    ".global diff_exit",
    "diff_exit:",
    "mov [rip + diff_regs + 0], rax", "mov [rip + diff_regs + 8], rcx", "mov [rip + diff_regs + 16], rdx",
    "mov [rip + diff_regs + 24], rbx", "mov [rip + diff_regs + 32], rsp", "mov [rip + diff_regs + 40], rbp",
    "mov [rip + diff_regs + 48], rsi", "mov [rip + diff_regs + 56], rdi", "mov [rip + diff_regs + 64], r8",
    "mov [rip + diff_regs + 72], r9", "mov [rip + diff_regs + 80], r10", "mov [rip + diff_regs + 88], r11",
    "mov [rip + diff_regs + 96], r12", "mov [rip + diff_regs + 104], r13", "mov [rip + diff_regs + 112], r14",
    "mov [rip + diff_regs + 120], r15",
    "mov rsp, [rip + diff_hsp]",
    "pushfq",
    "pop qword ptr [rip + diff_regs + 128]",
    "movdqa [rip + diff_regs + 144], xmm0", "movdqa [rip + diff_regs + 160], xmm1",
    "movdqa [rip + diff_regs + 176], xmm2", "movdqa [rip + diff_regs + 192], xmm3",
    "movdqa [rip + diff_regs + 208], xmm4", "movdqa [rip + diff_regs + 224], xmm5",
    "movdqa [rip + diff_regs + 240], xmm6", "movdqa [rip + diff_regs + 256], xmm7",
    "movdqa [rip + diff_regs + 272], xmm8", "movdqa [rip + diff_regs + 288], xmm9",
    "movdqa [rip + diff_regs + 304], xmm10", "movdqa [rip + diff_regs + 320], xmm11",
    "movdqa [rip + diff_regs + 336], xmm12", "movdqa [rip + diff_regs + 352], xmm13",
    "movdqa [rip + diff_regs + 368], xmm14", "movdqa [rip + diff_regs + 384], xmm15",
    "xor eax, eax",
    "jmp 2f",
    ".global diff_fault",
    "diff_fault:",
    "mov rsp, [rip + diff_hsp]",
    "mov eax, 1",
    "2:",
    "cld",
    "pop r15", "pop r14", "pop r13", "pop r12", "pop rbx", "pop rbp",
    "ret",
    ".popsection",
);

extern "C" {
    static mut diff_regs: Regs;
    static mut diff_code: u64;
    fn diff_enter() -> u64;
    fn diff_exit();
    fn diff_fault();
}

// ---- libc ----

#[repr(C)]
struct SigAction {
    handler: usize,
    mask: [u64; 16],
    flags: i32,
    restorer: usize,
}

#[repr(C)]
struct SigStack {
    sp: *mut u8,
    flags: i32,
    size: usize,
}

extern "C" {
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    fn mprotect(addr: *mut u8, len: usize, prot: i32) -> i32;
    fn sigaction(sig: i32, act: *const SigAction, old: *mut SigAction) -> i32;
    fn sigaltstack(ss: *const SigStack, old: *mut SigStack) -> i32;
    fn signal(sig: i32, handler: usize) -> usize;
}

static IN_GUEST: AtomicBool = AtomicBool::new(false);

/// Sends a fault in the guest back to the trampoline; a fault in the harness kills the process as usual.
extern "C" fn on_fault(sig: i32, _info: *mut u8, uc: *mut u8) {
    unsafe {
        if IN_GUEST.load(Ordering::SeqCst) {
            // ucontext_t: uc_mcontext.gregs at byte 40, REG_RIP = 16
            (uc.add(40 + 16 * 8) as *mut u64).write(diff_fault as *const () as u64);
        } else {
            signal(sig, 0);
        }
    }
}

// ---- the arena ----

const ARENA: u64 = 0x2000_0000;
const PAGE: usize = 4096;
/// The window: a writable page then a read-only one.
const WIN: u64 = ARENA + 0x1_0000;
const WLEN: usize = 2 * PAGE;
const CODE: u64 = ARENA + 0x3_0000;
const CODE_LEN: usize = 4 * PAGE;
/// The landing pads' cell.
const CELL: u64 = ARENA + 0x4_0000;
/// Where the instruction under test lies.
const AT: u64 = CODE + 0x1000;
const PAD_LEN: usize = 24;

fn setup() -> Vec<u8> {
    unsafe {
        // PROT_NONE reservation: MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE
        let p = mmap(ARENA as *mut u8, 0x5_0000, 0, 0x02 | 0x20 | 0x10_0000, -1, 0);
        assert_eq!(p as u64, ARENA, "cannot map the arena");
        assert_eq!(mprotect(WIN as *mut u8, WLEN, 3), 0);
        assert_eq!(mprotect(CODE as *mut u8, CODE_LEN, 7), 0);
        assert_eq!(mprotect(CELL as *mut u8, PAGE, 3), 0);
        core::ptr::write_bytes(CODE as *mut u8, 0xcc, CODE_LEN);
        let mut r = Rng(0x7157);
        let ro: Vec<u8> = (0..PAGE).map(|_| r.byte()).collect();
        core::ptr::copy_nonoverlapping(ro.as_ptr(), (WIN as usize + PAGE) as *mut u8, PAGE);
        assert_eq!(mprotect((WIN as usize + PAGE) as *mut u8, PAGE, 1), 0);

        let stack = Box::leak(vec![0u8; 1 << 16].into_boxed_slice());
        let ss = SigStack { sp: stack.as_mut_ptr(), flags: 0, size: stack.len() };
        assert_eq!(sigaltstack(&ss, core::ptr::null_mut()), 0);
        // SA_SIGINFO | SA_ONSTACK | SA_NODEFER on SIGILL, SIGTRAP, SIGBUS, SIGFPE, SIGSEGV
        let act = SigAction { handler: on_fault as *const () as usize, mask: [0; 16], flags: 4 | 0x0800_0000 | 0x4000_0000, restorer: 0 };
        for sig in [4, 5, 7, 8, 11] {
            assert_eq!(sigaction(sig, &act, core::ptr::null_mut()), 0);
        }
        ro
    }
}

fn fs_base() -> u64 {
    let v: u64;
    // glibc's thread control block starts with its own address (the psABI's TLS layout)
    unsafe { asm!("mov {}, qword ptr fs:[0]", out(reg) v) };
    v
}

// ---- random values ----

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn byte(&mut self) -> u8 {
        match self.below(8) {
            0 => 0,
            1 => 0xff,
            2 => 0x80,
            3 => 0x7f,
            _ => self.next() as u8,
        }
    }

    fn pick<T: Copy>(&mut self, v: &[T]) -> T {
        v[self.below(v.len() as u64) as usize]
    }

    /// A register value: edges, shift counts, small numbers, anything.
    fn val(&mut self) -> u64 {
        match self.below(8) {
            0 => self.pick(&[0, 1, u64::MAX, i64::MIN as u64, i64::MAX as u64, 0x8000_0000, 0x7fff_ffff, 0xffff_ffff,
                0x80, 0x7f, 0xff, 0x8000, 0x7fff, 0xffff, 2, u64::MAX - 1]),
            1 => self.pick(&[0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65]),
            2 => self.below(128).wrapping_sub(64),
            3 => self.next() as u32 as u64,
            4 => (self.byte() as u64) * 0x0101_0101_0101_0101,
            _ => self.next(),
        }
    }

    fn wide(&mut self) -> u128 {
        (0..16).fold(0, |v, _| (v << 8) | self.byte() as u128)
    }
}

// ---- encodings ----

/// An encoding under test: the bytes, where its ModRM byte is, and its length.
#[derive(Clone)]
struct Enc {
    bytes: [u8; 15],
    modrm: usize,
    len: usize,
    instr: Instr,
}

const PREFIXES: [&[u8]; 11] = [&[], &[0x66], &[0xf2], &[0xf3], &[0xf0], &[0x64], &[0x66, 0xf0], &[0x66, 0x2e], &[0x2e], &[0x66, 0xf3], &[0x66, 0x64]];
const REXES: [Option<u8>; 9] = [None, Some(0x40), Some(0x41), Some(0x42), Some(0x44), Some(0x48), Some(0x49), Some(0x4c), Some(0x4f)];
const SIBS: [u8; 10] = [0x00, 0x24, 0x25, 0x0c, 0x65, 0xe5, 0x88, 0xd9, 0x3f, 0x64];

/// The length of the displacement ModRM `m` (with SIB `sib`) announces.
fn disp_len(m: u8, sib: u8) -> usize {
    match (m >> 6, m & 7) {
        (0, 5) => 4,
        (0, 4) if sib & 7 == 5 => 4,
        (1, _) => 1,
        (2, _) => 4,
        _ => 0,
    }
}

/// Every row the decoder has, with a sample of two encodings per (opcode, prefixes, REX, form), and in addition per
/// addressing shape (mod, kind of r/m) without a prefix or with 66.
fn enumerate(r: &mut Rng) -> Vec<Enc> {
    let mut rows: HashMap<(u16, usize, usize, String, u8, u8), (u64, Vec<Enc>)> = HashMap::new();
    let mut try_one = |r: &mut Rng, pi: usize, ri: usize, op: u16, m: u8, sib: u8| -> bool {
        let mut b = [0u8; 15];
        let mut k = 0;
        for &x in PREFIXES[pi] {
            b[k] = x;
            k += 1;
        }
        if let Some(x) = REXES[ri] {
            b[k] = x;
            k += 1;
        }
        if op >= 0x100 {
            b[k] = 0x0f;
            k += 1;
        }
        b[k] = op as u8;
        k += 1;
        let modrm = k;
        b[k] = m;
        k += 1;
        if m >> 6 != 3 && m & 7 == 4 {
            b[k] = sib;
            k += 1;
        }
        let dl = disp_len(m, sib);
        for x in b.iter_mut().skip(k) {
            *x = r.byte();
        }
        if dl == 4 {
            let d = (r.below(512) as i32 - 256).to_le_bytes();
            b[k..k + 4].copy_from_slice(&d);
        }
        let Some((instr, len)) = decode(&b, AT) else { return false };
        let rm = if m >> 6 == 3 { m & 7 } else if m & 7 == 4 { 8 + sib % 16 } else if m & 7 == 5 { 30 } else { 31 };
        let (md, rm) = if pi <= 1 && ri == 0 { (m >> 6, rm) } else { (u8::from(m >> 6 == 3), 0) };
        let row = rows.entry((op, pi, ri, form(&instr), md, rm)).or_insert((0, Vec::new()));
        row.0 += 1;
        let e = Enc { bytes: b, modrm, len, instr };
        // a reservoir of two
        if row.1.len() < 2 {
            row.1.push(e);
        } else {
            let j = r.below(row.0) as usize;
            if j < 2 {
                row.1[j] = e;
            }
        }
        true
    };
    for op in 0u16..0x200 {
        // the escape, the prefixes and REX are not opcodes of the one-byte map
        if matches!(op, 0x0f | 0x26 | 0x2e | 0x36 | 0x3e | 0x40..=0x4f | 0x64..=0x67 | 0xf0 | 0xf2 | 0xf3) {
            continue;
        }
        for pi in 0..PREFIXES.len() {
            for ri in 0..REXES.len() {
                // a probe over mod and /digit decides whether the row exists at all
                let mut any = false;
                for m in [0x00u8, 0xc0] {
                    for reg in 0..8 {
                        any |= try_one(r, pi, ri, op, m | (reg << 3), 0);
                    }
                }
                if !any {
                    continue;
                }
                for m in 0..=255u8 {
                    if m >> 6 != 3 && m & 7 == 4 {
                        for sib in SIBS {
                            try_one(r, pi, ri, op, m, sib);
                        }
                    } else {
                        try_one(r, pi, ri, op, m, 0);
                    }
                }
            }
        }
    }
    let mut keys: Vec<_> = rows.keys().cloned().collect();
    keys.sort();
    keys.iter().flat_map(|k| rows[k].1.clone()).collect()
}

// ---- naming and coverage ----

fn kind(o: &Opnd) -> &'static str {
    match o {
        Opnd::Reg(_) => "r",
        Opnd::Mem(_) => "m",
        Opnd::Imm(_) => "imm",
        Opnd::Xmm(_) => "x",
        Opnd::RegH(_) => "h",
        Opnd::MemFs(_) => "fs",
    }
}

fn alu(a: Alu) -> &'static str {
    ["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp", "test"][a as usize]
}

fn shift(a: Shift) -> &'static str {
    ["rol", "ror", "rcl", "rcr", "shl", "shr", "sar"][a as usize]
}

fn un(a: Unary) -> &'static str {
    ["not", "neg", "inc", "dec", "bswap"][a as usize]
}

fn muldiv(a: MulDiv) -> &'static str {
    ["mul", "imul1", "div", "idiv"][a as usize]
}

fn bitop(a: BitOp) -> &'static str {
    ["bt", "bts", "btr", "btc"][a as usize]
}

fn scan(a: ScanOp) -> &'static str {
    ["bsf", "bsr", "tzcnt"][a as usize]
}

fn cond(c: Cond) -> &'static str {
    ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"][c as usize]
}

const SSE: [Sse; 45] = [
    Sse::Movd, Sse::Movq, Sse::Movaps, Sse::Movups, Sse::Movdqa, Sse::Movdqu, Sse::Movsd, Sse::Movupd, Sse::Pxor, Sse::Pand,
    Sse::Pandn, Sse::Por, Sse::Xorps, Sse::Xorpd, Sse::Punpcklbw, Sse::Punpcklwd, Sse::Punpckldq, Sse::Punpcklqdq,
    Sse::Punpckhbw, Sse::Punpckhdq, Sse::Pcmpeqb, Sse::Pcmpeqd, Sse::Pcmpgtb, Sse::Packuswb, Sse::Paddb, Sse::Paddq,
    Sse::Pshufd, Sse::Pshuflw, Sse::Pshufhw, Sse::Pinsrw, Sse::Pmovmskb, Sse::PsImm, Sse::Paddd, Sse::Psubd, Sse::Pmuludq,
    Sse::Pcmpgtd, Sse::Pminub, Sse::Pmaxub, Sse::Punpckhwd, Sse::Punpckhqdq, Sse::Movlhps, Sse::Movlps, Sse::Movss,
    Sse::Movmskps, Sse::Pextrw,
];

fn sse_name(o: Sse) -> String {
    const N: [&str; 45] = ["movd", "movq", "movaps", "movups", "movdqa", "movdqu", "movsd", "movupd", "pxor", "pand",
        "pandn", "por", "xorps", "xorpd", "punpcklbw", "punpcklwd", "punpckldq", "punpcklqdq", "punpckhbw", "punpckhdq",
        "pcmpeqb", "pcmpeqd", "pcmpgtb", "packuswb", "paddb", "paddq", "pshufd", "pshuflw", "pshufhw", "pinsrw",
        "pmovmskb", "psimm", "paddd", "psubd", "pmuludq", "pcmpgtd", "pminub", "pmaxub", "punpckhwd", "punpckhqdq",
        "movlhps", "movlps", "movss", "movmskps", "pextrw"];
    N[SSE.iter().position(|&x| x == o).unwrap()].to_string()
}

fn ps_name(p: PsKind) -> String {
    match p {
        PsKind::Sll(n) => format!("sll{n}"),
        PsKind::Srl(n) => format!("srl{n}"),
        PsKind::Sra(n) => format!("sra{n}"),
        PsKind::Slldq => "slldq".into(),
        PsKind::Srldq => "srldq".into(),
    }
}

/// The coverage key of an instruction: its variant and the enum value in it.
fn key(i: &Instr) -> String {
    match *i {
        Instr::Alu { op, .. } => format!("alu.{}", alu(op)),
        Instr::Mov { .. } => "mov".into(),
        Instr::Movx { signed, .. } => if signed { "movsx".into() } else { "movzx".into() },
        Instr::Lea { .. } => "lea".into(),
        Instr::Sh { op, .. } => format!("sh.{}", shift(op)),
        Instr::Shd { left, .. } => if left { "shld".into() } else { "shrd".into() },
        Instr::Un { op, .. } => format!("un.{}", un(op)),
        Instr::MulDiv { op, .. } => format!("muldiv.{}", muldiv(op)),
        Instr::Imul { .. } => "imul".into(),
        Instr::Bit { op, .. } => format!("bit.{}", bitop(op)),
        Instr::Setcc { c, .. } => format!("set.{}", cond(c)),
        Instr::Cmov { c, .. } => format!("cmov.{}", cond(c)),
        Instr::Xchg { .. } => "xchg".into(),
        Instr::Push { .. } => "push".into(),
        Instr::Pop { .. } => "pop".into(),
        Instr::Call { t } => if matches!(t, Target::Direct(_)) { "call.rel".into() } else { "call.ind".into() },
        Instr::Jmp { t } => if matches!(t, Target::Direct(_)) { "jmp.rel".into() } else { "jmp.ind".into() },
        Instr::Jcc { c, .. } => format!("j.{}", cond(c)),
        Instr::Ret => "ret".into(),
        Instr::Ud2 => "ud2".into(),
        Instr::Syscall => "syscall".into(),
        Instr::Nop => "nop".into(),
        Instr::Setdoitm => "setdoitm".into(),
        Instr::Rddoitm { .. } => "rddoitm".into(),
        Instr::Sse { op, ps, .. } => if op == Sse::PsImm { format!("psimm.{}", ps_name(ps)) } else { sse_name(op) },
        Instr::RepMovs { .. } => "repmovs".into(),
        Instr::RepStos { .. } => "repstos".into(),
        Instr::Cld => "cld".into(),
        Instr::Std => "std".into(),
        Instr::Scan { op, .. } => format!("scan.{}", scan(op)),
        Instr::Conv { w } => format!("conv.{}", w as usize),
        Instr::Cwd { w } => format!("cwd.{}", w as usize),
        Instr::Atomic { op, .. } => match op {
            LockOp::Alu(a) => format!("lock.{}", alu(a)),
            LockOp::Un(u) => format!("lock.{}", un(u)),
            LockOp::Xadd => "lock.xadd".into(),
            LockOp::Cmpxchg => "lock.cmpxchg".into(),
        },
    }
}

/// Every key the AST has.
fn all_keys() -> BTreeSet<String> {
    use Instr as I;
    let r = Opnd::Reg(Gpr::Rax);
    let w = Width::W4;
    let m = Mem { base: None, index: None, scale: 1, disp: 0, rip: false };
    let mut v = vec![
        I::Mov { w, dst: r, src: r }, I::Movx { signed: true, w, src_w: w, dst: Gpr::Rax, src: r },
        I::Movx { signed: false, w, src_w: w, dst: Gpr::Rax, src: r }, I::Lea { w, dst: Gpr::Rax, m },
        I::Shd { left: true, w, dst: r, src: Gpr::Rax, count: Count::Cl }, I::Shd { left: false, w, dst: r, src: Gpr::Rax, count: Count::Cl },
        I::Imul { w, dst: Gpr::Rax, src: r, imm: None }, I::Xchg { w, a: r, b: Gpr::Rax }, I::Push { src: r }, I::Pop { dst: r },
        I::Call { t: Target::Direct(0) }, I::Call { t: Target::Ind(r) }, I::Jmp { t: Target::Direct(0) }, I::Jmp { t: Target::Ind(r) },
        I::Ret, I::Ud2, I::Syscall, I::Nop, I::Setdoitm, I::Rddoitm { dst: Gpr::Rax }, I::RepMovs { w }, I::RepStos { w }, I::Cld, I::Std,
    ];
    for op in [Alu::Add, Alu::Or, Alu::Adc, Alu::Sbb, Alu::And, Alu::Sub, Alu::Xor, Alu::Cmp, Alu::Test] {
        v.push(I::Alu { op, w, dst: r, src: r });
        // LOCK is defined for the forms that write memory
        if !matches!(op, Alu::Cmp | Alu::Test) {
            v.push(I::Atomic { op: LockOp::Alu(op), w, dst: m, src: r });
        }
    }
    for op in [Shift::Rol, Shift::Ror, Shift::Rcl, Shift::Rcr, Shift::Shl, Shift::Shr, Shift::Sar] {
        v.push(I::Sh { op, w, dst: r, count: Count::One });
    }
    for op in [Unary::Not, Unary::Neg, Unary::Inc, Unary::Dec, Unary::Bswap] {
        v.push(I::Un { op, w, dst: r });
    }
    for op in [LockOp::Un(Unary::Inc), LockOp::Un(Unary::Dec), LockOp::Xadd, LockOp::Cmpxchg] {
        v.push(I::Atomic { op, w, dst: m, src: r });
    }
    for op in [MulDiv::Mul, MulDiv::Imul, MulDiv::Div, MulDiv::Idiv] {
        v.push(I::MulDiv { op, w, src: r });
    }
    for op in [BitOp::Bt, BitOp::Bts, BitOp::Btr, BitOp::Btc] {
        v.push(I::Bit { op, w, dst: r, bit: r });
    }
    for t in 0..16 {
        let c = x86::prim_ops::cond_of_x(t);
        v.extend([I::Setcc { c, dst: r }, I::Cmov { c, w, dst: Gpr::Rax, src: r }, I::Jcc { c, t: 0 }]);
    }
    for op in SSE {
        if op != Sse::PsImm {
            v.push(I::Sse { op, ps: PsKind::Slldq, dst: r, src: r, imm: 0 });
        }
    }
    for ps in [PsKind::Sll(2), PsKind::Sll(4), PsKind::Sll(8), PsKind::Srl(2), PsKind::Srl(4), PsKind::Srl(8),
        PsKind::Sra(2), PsKind::Sra(4), PsKind::Slldq, PsKind::Srldq] {
        v.push(I::Sse { op: Sse::PsImm, ps, dst: r, src: r, imm: 0 });
    }
    for op in [ScanOp::Bsf, ScanOp::Bsr, ScanOp::Tzcnt] {
        v.push(I::Scan { op, w, dst: Gpr::Rax, src: r });
    }
    for w in [Width::W2, Width::W4, Width::W8] {
        v.extend([I::Conv { w }, I::Cwd { w }]);
    }
    v.iter().map(key).collect()
}

/// The keys no state can compare: the model refuses them by design.
fn never_runs(k: &str) -> bool {
    k == "ud2" || k == "syscall"
}

/// The form for the refusal and failure lists: key, width and operand kinds.
fn form(i: &Instr) -> String {
    let k = key(i);
    let w = |w: Width| 8 << w as usize;
    match *i {
        Instr::Alu { w: n, dst, src, .. } | Instr::Mov { w: n, dst, src } => format!("{k}{} {},{}", w(n), kind(&dst), kind(&src)),
        Instr::Sh { w: n, dst, count, .. } => format!("{k}{} {},{}", w(n), kind(&dst), match count { Count::Imm(_) => "imm", Count::Cl => "cl", Count::One => "1" }),
        Instr::Shd { w: n, dst, .. } => format!("{k}{} {}", w(n), kind(&dst)),
        Instr::Un { w: n, dst, .. } => format!("{k}{} {}", w(n), kind(&dst)),
        Instr::MulDiv { w: n, src, .. } | Instr::Scan { w: n, src, .. } => format!("{k}{} {}", w(n), kind(&src)),
        Instr::Bit { w: n, dst, bit, .. } => format!("{k}{} {},{}", w(n), kind(&dst), kind(&bit)),
        Instr::Cmov { w: n, src, .. } | Instr::Imul { w: n, src, .. } => format!("{k}{} {}", w(n), kind(&src)),
        Instr::Atomic { w: n, src, .. } => format!("{k}{} m,{}", w(n), kind(&src)),
        Instr::Sse { dst, src, .. } => format!("{k} {},{}", kind(&dst), kind(&src)),
        Instr::RepMovs { w: n } | Instr::RepStos { w: n } | Instr::Xchg { w: n, .. } => format!("{k}{}", w(n)),
        _ => k,
    }
}

// ---- operands ----

fn mems(i: &Instr) -> Vec<(Mem, bool)> {
    let one = |o: &Opnd| match *o {
        Opnd::Mem(m) => vec![(m, false)],
        Opnd::MemFs(m) => vec![(m, true)],
        _ => vec![],
    };
    match i {
        Instr::Alu { dst, src, .. } | Instr::Mov { dst, src, .. } | Instr::Sse { dst, src, .. } => [one(dst), one(src)].concat(),
        Instr::Movx { src, .. } | Instr::MulDiv { src, .. } | Instr::Imul { src, .. } | Instr::Cmov { src, .. }
        | Instr::Scan { src, .. } | Instr::Push { src } => one(src),
        Instr::Sh { dst, .. } | Instr::Shd { dst, .. } | Instr::Un { dst, .. } | Instr::Setcc { dst, .. }
        | Instr::Pop { dst } | Instr::Bit { dst, .. } => one(dst),
        Instr::Xchg { a, .. } => one(a),
        Instr::Atomic { dst, .. } => vec![(*dst, false)],
        Instr::Call { t: Target::Ind(o) } | Instr::Jmp { t: Target::Ind(o) } => one(o),
        _ => vec![],
    }
}

fn gi(g: Gpr) -> usize {
    Ops::gpr_index_x(g)
}

/// An address for a memory operand: mostly inside the writable page and 16-aligned, sometimes not, at times at an edge
/// (the start of the window, the read-only page, the guard after it).
fn target(r: &mut Rng) -> u64 {
    match r.below(16) {
        0 => WIN + r.below(20),
        1 => WIN + PAGE as u64 - r.below(20),
        2 => WIN + WLEN as u64 - r.below(20),
        3 => WIN + PAGE as u64 + 16 * r.below(200),
        4 | 5 => WIN + 256 + r.below(3000),
        _ => WIN + 256 + 16 * r.below(200),
    }
}

/// The pads: fall-through first, then forward, backward and far.
fn pads(len: usize) -> [u64; 4] {
    let next = AT + len as u64;
    [next, next + 40, AT - 64, AT + 0x400]
}

fn put_pad(at: u64, id: u32) {
    let mut p = [0u8; PAD_LEN];
    p[0] = 0xc7;
    p[1] = 0x05;
    p[2..6].copy_from_slice(&((CELL.wrapping_sub(at + 10)) as u32).to_le_bytes());
    p[6..10].copy_from_slice(&id.to_le_bytes());
    p[10..16].copy_from_slice(&[0xff, 0x25, 0, 0, 0, 0]);
    p[16..24].copy_from_slice(&(diff_exit as *const () as u64).to_le_bytes());
    unsafe { core::ptr::copy_nonoverlapping(p.as_ptr(), at as *mut u8, PAD_LEN) };
}

// ---- one case ----

#[derive(Default)]
struct Tally {
    cases: u64,
    compared: u64,
    both_fault: u64,
    covered: BTreeSet<String>,
    forms: BTreeSet<String>,
    divided: BTreeMap<String, u64>,
    refused: BTreeMap<String, (u64, String)>,
    failed: BTreeMap<String, (u64, String)>,
}

struct Harness {
    rng: Rng,
    ro: Vec<u8>,
    rw: Vec<u8>,
    /// Random bytes the writable page is cut from.
    pool: Vec<u8>,
    fs: u64,
    model: XState,
    tally: Tally,
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x} ")).collect()
}

impl Harness {
    fn case(&mut self, e: &Enc) {
        let r = &mut self.rng;
        let mut code = e.bytes;
        let len = e.len;
        let ps = pads(len);
        let mut gpr = [0u64; 16];
        for g in gpr.iter_mut() {
            *g = r.val();
        }
        let off = r.below((self.pool.len() - PAGE) as u64) as usize;
        self.rw.copy_from_slice(&self.pool[off..off + PAGE]);
        gpr[4] = match r.below(16) {
            0 => WIN + r.below(24),
            1 => WIN + PAGE as u64 + r.below(24),
            2 => WIN + PAGE as u64 + 64 + r.below(64),
            _ => WIN + 512 + 8 * r.below(384) + if r.below(8) == 0 { r.below(8) } else { 0 },
        };
        match e.instr {
            Instr::Bit { bit: Opnd::Reg(g), dst: Opnd::Mem(_), .. } => {
                if r.below(4) != 0 {
                    gpr[gi(g)] = r.below(256).wrapping_sub(128);
                }
            },
            Instr::Sh { .. } | Instr::Shd { .. } => {
                if r.below(2) == 0 {
                    gpr[1] = r.pick(&[0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 255]) | (r.next() << 8);
                }
            },
            // mostly a dividend whose quotient fits: rdx (ah for the byte form) zero, rax's sign, or small
            Instr::MulDiv { op: MulDiv::Div | MulDiv::Idiv, w, src } => {
                if r.below(4) != 0 {
                    let sign = if (gpr[0] >> ((8 << w as usize) - 1)) & 1 == 1 { u64::MAX } else { 0 };
                    gpr[2] = r.pick(&[0, sign, sign, 1, 2]);
                    if w == Width::W1 {
                        gpr[0] = (gpr[0] & !0xff00) | (r.pick(&[0, 1, 0xff, (gpr[0] >> 7 & 1) * 0xff]) << 8);
                    }
                }
                if let Opnd::Reg(g) = src {
                    if r.below(2) == 0 && !matches!(g, Gpr::Rax | Gpr::Rdx) {
                        gpr[gi(g)] = r.pick(&[0, 1, u64::MAX, 2, 3, 0x7f, 0x80, 0x100, 0x7fff_ffff, 0x8000_0000, i64::MIN as u64]);
                    }
                }
            },
            Instr::RepMovs { .. } | Instr::RepStos { .. } => {
                gpr[1] = r.below(12);
                let si = WIN + 512 + r.below(1024);
                gpr[6] = si;
                gpr[7] = match r.below(8) {
                    0 => si,
                    1..=4 => si.wrapping_add(r.below(33)).wrapping_sub(16),
                    5 => WIN + PAGE as u64 - r.below(40),
                    6 => WIN + r.below(40),
                    _ => WIN + 2048 + r.below(1024),
                };
            },
            _ => {},
        }

        // steer memory operands into the window
        let dl = disp_len(code[e.modrm], code.get(e.modrm + 1).copied().unwrap_or(0));
        let sib = usize::from(code[e.modrm] >> 6 != 3 && code[e.modrm] & 7 == 4);
        let dpos = e.modrm + 1 + sib;
        for (m, fs) in mems(&e.instr) {
            let t = target(r).wrapping_sub(if fs { self.fs } else { 0 });
            if m.rip {
                let d = (t.wrapping_sub(AT + len as u64)) as u32;
                code[dpos..dpos + 4].copy_from_slice(&d.to_le_bytes());
                continue;
            }
            let index = if r.below(4) == 0 { r.below(33).wrapping_sub(16) } else { r.below(4) };
            match (m.base, m.index) {
                (None, x) => {
                    if dl == 4 {
                        code[dpos..dpos + 4].copy_from_slice(&(t as u32).to_le_bytes());
                    }
                    if let Some(x) = x {
                        gpr[gi(x)] = if r.below(2) == 0 { 0 } else { index };
                    }
                },
                (Some(b), Some(x)) if b == x => {
                    let k = 1 + m.scale as u64;
                    gpr[gi(b)] = (t.wrapping_sub(m.disp as u64) as i64 / k as i64) as u64;
                },
                (Some(b), x) => {
                    let mut off = 0u64;
                    if let Some(x) = x {
                        gpr[gi(x)] = index;
                        off = index.wrapping_mul(m.scale as u64);
                    }
                    gpr[gi(b)] = t.wrapping_sub(off).wrapping_sub(m.disp as u64);
                },
            }
        }

        // branch targets: relative ones in the bytes, indirect ones in the register or memory they come from
        let dest = ps[1 + r.below(3) as usize];
        match e.instr {
            Instr::Call { t: Target::Direct(_) } | Instr::Jmp { t: Target::Direct(_) } | Instr::Jcc { .. } => {
                // the displacement follows the opcode, which is where this enumeration put its "ModRM" byte
                let n = len - e.modrm;
                let to = if r.below(8) == 0 { ps[0] } else if n == 1 { ps[1 + r.below(2) as usize] } else { dest };
                let rel = to.wrapping_sub(AT + len as u64);
                if n == 1 {
                    code[e.modrm] = rel as u8;
                } else {
                    assert_eq!(n, 4, "{}", hex(&code[..len]));
                    code[e.modrm..len].copy_from_slice(&(rel as u32).to_le_bytes());
                }
            },
            _ => {},
        }

        let Some((instr, l2)) = decode(&code, AT) else { panic!("patched bytes do not decode: {}", hex(&code)) };
        assert_eq!(l2, len);

        // the values branches read
        let ea = |m: &Mem, gpr: &[u64; 16]| {
            if m.rip {
                (AT + len as u64).wrapping_add(m.disp as u64)
            } else {
                let b = m.base.map_or(0, |g| gpr[gi(g)]);
                let x = m.index.map_or(0, |g| gpr[gi(g)].wrapping_mul(m.scale as u64));
                b.wrapping_add(x).wrapping_add(m.disp as u64)
            }
        };
        let poke = |rw: &mut [u8], a: u64, v: u64| {
            if a >= WIN && a + 8 <= WIN + PAGE as u64 {
                let o = (a - WIN) as usize;
                rw[o..o + 8].copy_from_slice(&v.to_le_bytes());
                true
            } else {
                false
            }
        };
        let mut run_native = true;
        match instr {
            Instr::Call { t: Target::Ind(o) } | Instr::Jmp { t: Target::Ind(o) } => match o {
                Opnd::Reg(Gpr::Rsp) => return,
                Opnd::Reg(g) => gpr[gi(g)] = dest,
                Opnd::Mem(m) => {
                    // where the pointer cannot be planted the load may succeed and jump anywhere: not run
                    let a = ea(&m, &gpr);
                    run_native = poke(&mut self.rw, a, dest) || !(a >= WIN - 8 && a < WIN + WLEN as u64);
                },
                _ => {},
            },
            Instr::Ret => run_native = poke(&mut self.rw, gpr[4], dest) || !(gpr[4] >= WIN - 8 && gpr[4] < WIN + WLEN as u64),
            Instr::Syscall => run_native = false,
            _ => {},
        }
        // an edge value where a memory operand points
        if !matches!(instr, Instr::Call { .. } | Instr::Jmp { .. } | Instr::Ret) && r.below(2) == 0 {
            for (m, fs) in mems(&instr) {
                let a = ea(&m, &gpr).wrapping_add(if fs { self.fs } else { 0 });
                let v = if let Instr::Atomic { .. } = instr { if r.below(2) == 0 { gpr[0] } else { r.val() } } else { r.val() };
                poke(&mut self.rw, a, v);
            }
        }

        let mut xmm = [0u128; 16];
        for x in xmm.iter_mut() {
            *x = r.wide();
        }
        if r.below(4) == 0 {
            xmm = [xmm[0]; 16];
        }
        let bits = r.next();
        let df = bits & 0x400 != 0;
        let rflags = 0x202 | (bits & 0xcd5);
        let f = |k: u32| Some(rflags >> k & 1 == 1);
        let mut flags = Flags { cf: f(0), pf: f(2), af: f(4), zf: f(6), sf: f(7), of: f(11) };
        if r.below(8) == 0 {
            let m = r.next();
            for (k, x) in [&mut flags.cf, &mut flags.pf, &mut flags.af, &mut flags.zf, &mut flags.sf, &mut flags.of].into_iter().enumerate() {
                if m >> k & 1 == 1 {
                    *x = None;
                }
            }
        }

        // the model
        let s = &mut self.model;
        s.rip = AT;
        s.gpr = gpr;
        s.xmm = xmm;
        s.flags = flags;
        s.df = df;
        s.doitm = cpu_mode();
        s.mem[..PAGE].copy_from_slice(&self.rw);
        s.mem[PAGE..].copy_from_slice(&self.ro);
        let ok = step_x(self.fs, &code[..len], s);

        // the CPU
        self.tally.cases += 1;
        if !run_native {
            // SYSCALL must not be executed here, and the model refuses it. The other cases are branches through a
            // pointer the harness could not plant (in the read-only page, across an edge): wherever it leads, not run.
            if ok && instr == Instr::Syscall {
                self.fail(&instr, &code[..len], &gpr, "the model runs SYSCALL".into());
            }
            return;
        }
        let (fault, hit, out) = unsafe {
            core::ptr::copy_nonoverlapping(self.rw.as_ptr(), WIN as *mut u8, PAGE);
            for (k, &p) in ps.iter().enumerate() {
                put_pad(p, k as u32);
            }
            core::ptr::copy_nonoverlapping(code.as_ptr(), AT as *mut u8, len);
            (CELL as *mut u32).write_volatile(u32::MAX);
            (&raw mut diff_regs).write(Regs { gpr, rflags, pad: 0, xmm });
            (&raw mut diff_code).write(AT);
            IN_GUEST.store(true, Ordering::SeqCst);
            let fault = diff_enter();
            IN_GUEST.store(false, Ordering::SeqCst);
            let hit = (CELL as *const u32).read_volatile();
            core::ptr::write_bytes(AT as *mut u8, 0xcc, len);
            for &p in &ps {
                core::ptr::write_bytes(p as *mut u8, 0xcc, PAD_LEN);
            }
            (fault != 0, hit, (&raw const diff_regs).read())
        };
        if fault {
            if ok {
                self.fail(&instr, &code[..len], &gpr, format!("the CPU faults, the model runs it; flags {rflags:#x}"));
            } else {
                self.tally.both_fault += 1;
            }
            return;
        }
        if !ok {
            let why = self.why_refused(&instr, &code[..len], gpr, xmm, rflags, df);
            let ent = self.tally.refused.entry(format!("{} ({why})", form(&instr))).or_insert((0, String::new()));
            ent.0 += 1;
            if ent.1.is_empty() {
                ent.1 = hex(&code[..len]);
            }
            return;
        }
        self.tally.compared += 1;
        self.tally.covered.insert(key(&instr));
        self.tally.forms.insert(form(&instr));
        if let Instr::MulDiv { op: MulDiv::Div | MulDiv::Idiv, .. } = instr {
            *self.tally.divided.entry(form(&instr)).or_default() += 1;
        }
        let s = &self.model;
        let mut diff = String::new();
        for k in 0..16 {
            if s.gpr[k] != out.gpr[k] {
                diff += &format!(" gpr{k}: model {:#x} cpu {:#x};", s.gpr[k], out.gpr[k]);
            }
            if s.xmm[k] != out.xmm[k] {
                diff += &format!(" xmm{k}: model {:#034x} cpu {:#034x} (was {:#034x});", s.xmm[k], out.xmm[k], xmm[k]);
            }
        }
        let g = &s.flags;
        for (name, v, k) in [("cf", g.cf, 0), ("pf", g.pf, 2), ("af", g.af, 4), ("zf", g.zf, 6), ("sf", g.sf, 7), ("of", g.of, 11)] {
            if let Some(v) = v {
                if v != (out.rflags >> k & 1 == 1) {
                    diff += &format!(" {name}: model {v};");
                }
            }
        }
        if s.doitm != cpu_mode() {
            diff += " doitm;";
        }
        if s.df != (out.rflags & 0x400 != 0) {
            diff += " df;";
        }
        let real = unsafe { core::slice::from_raw_parts(WIN as *const u8, WLEN) };
        if s.mem[..] != *real {
            let k = (0..WLEN).find(|&k| s.mem[k] != real[k]).unwrap_or(0);
            diff += &format!(" mem[{k:#x}]: model {:#x} cpu {:#x};", s.mem[k], real[k]);
        }
        match ps.get(hit as usize) {
            Some(&p) if p == s.rip => {},
            _ => diff += &format!(" rip: model {:#x}, cpu at pad {hit} of {ps:x?};", s.rip),
        }
        if !diff.is_empty() {
            let why = format!("{diff} in: flags {rflags:#x} {flags_in}", flags_in = if bits & 0x400 != 0 { "df" } else { "" });
            self.fail(&instr, &code[..len], &gpr, why);
        }
    }

    /// The documented reason of a refusal, or "?": the model is asked again with every flag defined, and the operands
    /// are read for the undefined-value cases (design D1, D2).
    fn why_refused(&mut self, i: &Instr, code: &[u8], gpr: [u64; 16], xmm: [u128; 16], rflags: u64, df: bool) -> &'static str {
        let f = |k: u32| Some(rflags >> k & 1 == 1);
        let s = &mut self.model;
        (s.rip, s.gpr, s.xmm, s.df) = (AT, gpr, xmm, df);
        s.flags = Flags { cf: f(0), pf: f(2), af: f(4), zf: f(6), sf: f(7), of: f(11) };
        s.mem[..PAGE].copy_from_slice(&self.rw);
        s.mem[PAGE..].copy_from_slice(&self.ro);
        if step_x(self.fs, code, s) {
            return "reads a flag given as undefined";
        }
        match i {
            Instr::Scan { .. } => "zero source",
            Instr::Shd { w: Width::W2, .. } => "16-bit double shift by more than 16",
            _ => "?",
        }
    }

    fn fail(&mut self, i: &Instr, code: &[u8], gpr: &[u64; 16], why: String) {
        let ent = self.tally.failed.entry(form(i)).or_insert((0, String::new()));
        ent.0 += 1;
        if ent.1.is_empty() {
            ent.1 = format!("bytes {}; gpr {gpr:x?};{why}", hex(code));
        }
    }
}

/// The constant-time mode here: RDDOITM leaves its operand alone where the mode's instructions are not enabled.
fn cpu_mode() -> Doitm {
    let mut r = 2u64;
    unsafe { asm!(".byte 0xf3, 0x48, 0x0f, 0x1e, 0xf0", inout("rax") r, options(nomem, nostack)) };
    [Doitm::Off, Doitm::On, Doitm::Nop][r as usize]
}

#[test]
fn step_x_matches_the_cpu() {
    let start = std::time::Instant::now();
    let ro = setup();
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let encs = enumerate(&mut rng);
    eprintln!("enumerated: {} encodings in {:?}", encs.len(), start.elapsed());
    let flags = Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None };
    let model = XState { rip: AT, gpr: [0; 16], xmm: [0; 16], flags, df: false, doitm: Doitm::Nop, base: WIN, mem: vec![0; WLEN], wlo: 0, whi: PAGE };
    let pool: Vec<u8> = (0..1 << 16).map(|_| rng.next() as u8).collect();
    let mut h = Harness { rng, ro, rw: vec![0; PAGE], pool, fs: fs_base(), model, tally: Tally::default() };

    // every sampled encoding a few times, then every key as often as the rarest needs
    for e in &encs {
        for _ in 0..4 {
            h.case(e);
        }
    }
    let mut by_key: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (k, e) in encs.iter().enumerate() {
        by_key.entry(form(&e.instr)).or_default().push(k);
    }
    for v in by_key.values() {
        for _ in 0..200 {
            let k = v[h.rng.below(v.len() as u64) as usize];
            h.case(&encs[k]);
        }
    }

    let t = &h.tally;
    eprintln!("{} cases over {} forms: {} compared, {} fault on both sides, {:?}", t.cases, by_key.len(), t.compared,
        t.both_fault, start.elapsed());
    eprintln!("divisions compared by form: {:?}", t.divided);
    let idle: Vec<_> = by_key.keys().filter(|f| !t.forms.contains(*f)).collect();
    eprintln!("forms decoded and never compared: {idle:?}");
    let all = all_keys();
    let decoded: BTreeSet<String> = encs.iter().map(|e| key(&e.instr)).collect();
    eprintln!("coverage: {} of {} keys compared, {} decoded", t.covered.len(), all.len(), decoded.len());
    let missing: Vec<_> = all.iter().filter(|k| !t.covered.contains(*k) && !never_runs(k)).collect();
    eprintln!("not compared: {missing:?}");
    eprintln!("refused by the model where the CPU runs ({} forms): count, form, first bytes", t.refused.len());
    let mut reasons: BTreeMap<&str, (u64, usize)> = BTreeMap::new();
    for (f, (n, b)) in &t.refused {
        eprintln!("  {n:6} {f:60} {b}");
        let why = f.split_once(" (").map_or("", |x| x.1.trim_end_matches(')'));
        let e = reasons.entry(why).or_default();
        *e = (e.0 + n, e.1 + 1);
    }
    for (why, (n, forms)) in reasons {
        eprintln!("refused, {why}: {n} cases in {forms} forms");
    }
    eprintln!("FAILURES ({} forms):", t.failed.len());
    for (f, (n, why)) in &t.failed {
        eprintln!("  {n:6} {f}: {why}");
    }
    assert!(t.failed.is_empty(), "the model and the CPU differ");
    assert!(missing.is_empty(), "not covered: {missing:?}");
    for k in ["ud2", "syscall"] {
        assert!(decoded.contains(k), "{k} does not decode");
    }
}
