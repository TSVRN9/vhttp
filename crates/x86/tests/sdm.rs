//! Encodings read by hand from the Intel SDM, Vol. 2, against `decode`, and the faults of single instructions against `step_x`. Both are proved
//! equal to the model's spec, so this checks the transcription itself, the dispatch included. `diff.rs` compares results with the CPU; it cannot
//! say that a form is refused for the right reason, or that the model faults where a flag is undefined.
use x86::decode::decode;
use x86::isa::*;
use x86::state::{Doitm, Flags};
use x86::step::step_x;
use x86::xstate::XState;
use Gpr::*;
use Width::*;

const AT: u64 = 0x1000;

fn at(b: Option<Gpr>, disp: i64) -> Mem { Mem { base: b, index: None, scale: 1, disp, rip: false } }
fn r(g: Gpr) -> Opnd { Opnd::Reg(g) }
fn m(b: Gpr, disp: i64) -> Opnd { Opnd::Mem(at(Some(b), disp)) }
fn sse(op: Sse, dst: Opnd, src: Opnd, imm: u8) -> Instr { Instr::Sse { op, ps: PsKind::Sll(0), dst, src, imm } }
fn x(n: u8) -> Opnd { Opnd::Xmm(n) }

fn dec(b: &[u8]) -> Option<(Instr, usize)> {
    let mut w = b.to_vec();
    w.resize(15, 0xcc);
    decode(&w, AT).map(|(i, l)| (i, l as usize))
}

#[test]
fn encodings_of_the_manual() {
    let lock = |op, src| Instr::Atomic { op, w: W4, dst: at(Some(Rdi), 0), src };
    let rows: Vec<(&[u8], Instr)> = vec![
        (&[0x48, 0x01, 0xd8], Instr::Alu { op: Alu::Add, w: W8, dst: r(Rax), src: r(Rbx) }),
        (&[0x66, 0x3d, 0xfe, 0xff], Instr::Alu { op: Alu::Cmp, w: W2, dst: r(Rax), src: Opnd::Imm(-2) }),
        (&[0xa8, 0x01], Instr::Alu { op: Alu::Test, w: W1, dst: r(Rax), src: Opnd::Imm(1) }),
        (&[0xf6, 0xc3, 0x01], Instr::Alu { op: Alu::Test, w: W1, dst: r(Rbx), src: Opnd::Imm(1) }),
        (&[0x83, 0xe0, 0xf0], Instr::Alu { op: Alu::And, w: W4, dst: r(Rax), src: Opnd::Imm(-16) }),
        (&[0x48, 0xf7, 0xd8], Instr::Un { op: Unary::Neg, w: W8, dst: r(Rax) }),
        (&[0x49, 0x0f, 0xc9], Instr::Un { op: Unary::Bswap, w: W8, dst: r(R9) }),
        (&[0x0f, 0xaf, 0xc3], Instr::Imul { w: W4, dst: Rax, src: r(Rbx), imm: None }),
        (&[0x6b, 0xc3, 0x05], Instr::Imul { w: W4, dst: Rax, src: r(Rbx), imm: Some(5) }),
        (&[0x99], Instr::Cwd { w: W4 }),
        (&[0xf0, 0x0f, 0xb1, 0x0f], lock(LockOp::Cmpxchg, r(Rcx))),
        (&[0xf0, 0x0f, 0xc1, 0x0f], lock(LockOp::Xadd, r(Rcx))),
        (&[0xf0, 0x09, 0x0f], lock(LockOp::Alu(Alu::Or), r(Rcx))),
        (&[0x0f, 0x83, 0x0b, 0xff, 0xff, 0xff], Instr::Jcc { c: Cond::Ae, t: AT + 6 - 0xf5 }),
        (&[0x41, 0x57], Instr::Push { src: r(R15) }),
        (&[0x6a, 0xff], Instr::Push { src: Opnd::Imm(-1) }),
        (&[0xff, 0xd0], Instr::Call { t: Target::Ind(r(Rax)) }),
        (&[0xc3], Instr::Ret),
        (&[0x0f, 0x05], Instr::Syscall),
        (&[0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0], Instr::Nop),
        (&[0xf3, 0x90], Instr::Nop),
        (&[0xf3, 0x0f, 0x1e, 0xfa], Instr::Nop),
        (&[0xf3, 0x0f, 0x1e, 0xfc], Instr::Setdoitm),
        (&[0xf3, 0x49, 0x0f, 0x1e, 0xf5], Instr::Rddoitm { dst: R13 }),
        (&[0x49, 0x0f, 0xa3, 0xc4], Instr::Bit { op: BitOp::Bt, w: W8, dst: r(R12), bit: r(Rax) }),
        (&[0x0f, 0xba, 0xe8, 0x05], Instr::Bit { op: BitOp::Bts, w: W4, dst: r(Rax), bit: Opnd::Imm(5) }),
        (&[0x0f, 0x92, 0xc0], Instr::Setcc { c: Cond::B, dst: r(Rax) }),
        (&[0x0f, 0x43, 0xc3], Instr::Cmov { c: Cond::Ae, w: W4, dst: Rax, src: r(Rbx) }),
        (&[0xf3, 0x0f, 0xbc, 0xc8], Instr::Scan { op: ScanOp::Tzcnt, w: W4, dst: Rcx, src: r(Rax) }),
        (&[0x48, 0x0f, 0xbd, 0xc8], Instr::Scan { op: ScanOp::Bsr, w: W8, dst: Rcx, src: r(Rax) }),
        // a SIB byte with no index; one with an index and a displacement; RIP-relative
        (&[0x48, 0x8b, 0x44, 0x24, 0x10], Instr::Mov { w: W8, dst: r(Rax), src: m(Rsp, 0x10) }),
        (&[0x4c, 0x8b, 0x04, 0x8c], Instr::Mov { w: W8, dst: r(R8), src: Opnd::Mem(Mem { index: Some(Rcx), scale: 4, ..at(Some(Rsp), 0) }) }),
        (&[0x8b, 0x05, 0xf0, 0xff, 0xff, 0xff], Instr::Mov { w: W4, dst: r(Rax), src: Opnd::Mem(Mem { rip: true, ..at(None, -16) }) }),
        (&[0x88, 0xc4], Instr::Mov { w: W1, dst: Opnd::RegH(Rax), src: r(Rax) }),
        (&[0x64, 0x48, 0x8b, 0x04, 0x25, 0, 0, 0, 0], Instr::Mov { w: W8, dst: r(Rax), src: Opnd::MemFs(at(None, 0)) }),
        (&[0x66, 0xb8, 0x00, 0x80], Instr::Mov { w: W2, dst: r(Rax), src: Opnd::Imm(-0x8000) }),
        (&[0x48, 0xb8, 1, 0, 0, 0, 0, 0, 0, 0x80], Instr::Mov { w: W8, dst: r(Rax), src: Opnd::Imm(-0x7fff_ffff_ffff_ffff) }),
        (&[0x0f, 0xb6, 0xc1], Instr::Movx { signed: false, w: W4, src_w: W1, dst: Rax, src: r(Rcx) }),
        (&[0x48, 0x63, 0xc1], Instr::Movx { signed: true, w: W8, src_w: W4, dst: Rax, src: r(Rcx) }),
        (&[0x41, 0x90], Instr::Xchg { w: W4, a: r(Rax), b: R8 }),
        (&[0x48, 0xc1, 0xe0, 0x04], Instr::Sh { op: Shift::Shl, w: W8, dst: r(Rax), count: Count::Imm(4) }),
        (&[0xd1, 0xe8], Instr::Sh { op: Shift::Shr, w: W4, dst: r(Rax), count: Count::One }),
        (&[0x0f, 0xa5, 0xc2], Instr::Shd { left: true, w: W4, dst: r(Rdx), src: Rax, count: Count::Cl }),
        (&[0xf3, 0xa4], Instr::RepMovs { w: W1 }),
        (&[0xf3, 0x48, 0xab], Instr::RepStos { w: W8 }),
        (&[0xfd], Instr::Std),
        (&[0x66, 0x0f, 0xef, 0xc0], sse(Sse::Pxor, x(0), x(0), 0)),
        (&[0x66, 0x0f, 0x7f, 0x44, 0x24, 0x50], sse(Sse::Movdqa, m(Rsp, 0x50), x(0), 0)),
        (&[0x66, 0x48, 0x0f, 0x6e, 0xc0], sse(Sse::Movq, x(0), r(Rax), 0)),
        (&[0x66, 0x0f, 0xd7, 0xc1], sse(Sse::Pmovmskb, r(Rax), x(1), 0)),
        (&[0x66, 0x0f, 0x73, 0xd8, 0x08], Instr::Sse { op: Sse::PsImm, ps: PsKind::Srldq, dst: x(0), src: x(0), imm: 8 }),
        (&[0x66, 0x0f, 0x70, 0xc1, 0x1b], sse(Sse::Pshufd, x(0), x(1), 0x1b)),
        (&[0x66, 0x0f, 0xfe, 0xd1], sse(Sse::Paddd, x(2), x(1), 0)),
        (&[0x66, 0x0f, 0xc5, 0xc1, 0x03], sse(Sse::Pextrw, r(Rax), x(1), 3)),
        (&[0x0f, 0x16, 0xca], sse(Sse::Movlhps, x(1), x(2), 0)),
        (&[0x0f, 0x13, 0x00], sse(Sse::Movlps, m(Rax, 0), x(0), 0)),
        (&[0xf3, 0x0f, 0x10, 0x00], sse(Sse::Movss, x(0), m(Rax, 0), 0)),
        (&[0x0f, 0x50, 0xc1], sse(Sse::Movmskps, r(Rax), x(1), 0)),
    ];
    for (b, i) in rows { assert!(dec(b) == Some((i, b.len())), "{b:02x?}"); }
}

#[test]
fn forms_outside_the_model_are_refused() {
    let rows: [&[u8]; 28] = [
        &[0x00, 0xe0], &[0xf3, 0x01, 0xd8],                                           // add al, ah; ADD under REP
        &[0x66, 0x0f, 0xc8],                                                          // bswap of 16 bits
        &[0xf0, 0x0f, 0xb1, 0xc8], &[0xf0, 0x39, 0x0f], &[0xf0, 0x0b, 0x0f],          // LOCK: to a register, CMP, from memory
        &[0xf3, 0xc3], &[0x66, 0x50],                                                 // repz ret; push ax
        &[0xf3, 0x0f, 0xbd, 0xc8], &[0x0f, 0xba, 0xd8, 0x05], &[0x0f, 0x92, 0xc4],    // LZCNT; 0F BA /3; setb ah
        &[0x8d, 0xc0], &[0x64, 0x89, 0x00],                                           // LEA of a register; a store under FS
        &[0xd1, 0xf0], &[0xd0, 0xe4],                                                 // D1 /6; shl ah, 1
        &[0xa4], &[0x48, 0x66, 0x8b, 0xc0],                                           // MOVSB without REP; a REX before a prefix
        &[0x0f, 0x6f, 0xc0], &[0x66, 0x0f, 0xd7, 0x00], &[0x66, 0x0f, 0x71, 0xc0, 1], // MMX; PMOVMSKB from memory; 71 /0
        &[0x0f, 0x12, 0xc1], &[0x0f, 0x16, 0x00], &[0x64, 0x0f, 0x28, 0x00],          // MOVHLPS; MOVHPS; SSE under FS
        &[0x66, 0xf3, 0x0f, 0x6f, 0xc0],                                              // two mandatory prefixes
        &[0x0f, 0x0d, 0x00], &[0x0f, 0xa2], &[0xf4], &[0xcc],                         // PREFETCHW; CPUID; HLT; INT3
    ];
    for b in rows { assert!(dec(b).is_none(), "{b:02x?}"); }
    // a truncated ModRM, displacement and immediate
    for b in [&[0x48u8, 0x8b][..], &[0x48, 0x8b, 0x44, 0x24], &[0xb8, 1, 2]] { assert!(decode(b, AT).is_none(), "{b:02x?}"); }
}

fn state() -> XState {
    let f = Some(false);
    XState { rip: AT, gpr: [0x8000; 16], xmm: [0; 16], flags: Flags { cf: f, pf: f, af: f, zf: f, sf: f, of: f }, df: false, doitm: Doitm::Nop,
        base: 0x8000, mem: vec![0; 64], wlo: 0, whi: 32 }
}

fn runs(b: &[u8], f: impl Fn(&mut XState)) -> bool {
    let mut w = b.to_vec();
    w.resize(15, 0xcc);
    let mut s = state();
    f(&mut s);
    step_x(0, &w, &mut s)
}

#[test]
fn faults_and_undefined_flags_stop_the_model() {
    let none = |s: &mut XState| s.flags.cf = None;
    let jae: &[u8] = &[0x73, 0x10];
    let rcl: &[u8] = &[0x48, 0xd1, 0xd0];
    assert!(runs(jae, |_| ()) && !runs(jae, none));
    assert!(runs(rcl, |_| ()) && !runs(rcl, none));
    assert!(!runs(&[0x0f, 0x0b], |_| ()));
    // DIV by zero and by one; IDIV of -128 by -1 at a byte (AX = 0xff80, BL = 0xff)
    let div: &[u8] = &[0xf7, 0xf3];
    assert!(!runs(div, |s| { s.gpr[2] = 0; s.gpr[3] = 0 }) && runs(div, |s| { s.gpr[2] = 0; s.gpr[3] = 1 }));
    assert!(!runs(&[0xf6, 0xfb], |s| { s.gpr[0] = 0xff80; s.gpr[3] = 0xff }));
    // MOVDQA faults one byte off, MOVDQU does not; a store outside the writable bytes faults
    let (a, u): (&[u8], &[u8]) = (&[0x66, 0x0f, 0x6f, 0x00], &[0xf3, 0x0f, 0x6f, 0x00]);
    assert!(runs(a, |_| ()) && !runs(a, |s| s.gpr[0] += 1) && runs(u, |s| s.gpr[0] += 1));
    let st: &[u8] = &[0x48, 0x89, 0x08];
    assert!(runs(st, |_| ()) && !runs(st, |s| s.gpr[0] += 32));
}
