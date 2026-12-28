//! Which registers the code may still read at a place. What a cut says of the others keeps apart laps of a loop that are alike in all that counts. Nothing here is trusted: a cut that forgets a register
//! that is read after all is one that the walk gets stuck from.
use x86::isa::*;

const ALL: u16 = 0xffff;
/// What a call reads at most, what it leaves undefined, and what a return hands on (psABI §3.2.3 and Figure 3.4).
const ARGS: u16 = bits(&[1, 2, 6, 7, 8, 9, 10]);
const LOST: u16 = bits(&[0, 1, 2, 6, 7, 8, 9, 10, 11]);
const KEPT: u16 = bits(&[3, 4, 5, 12, 13, 14, 15]);

const fn bits(r: &[u8]) -> u16 { let (mut i, mut b) = (0, 0); while i < r.len() { b |= 1 << r[i]; i += 1; } b }
fn bit(r: &Gpr) -> u16 { 1 << (*r as usize) }
fn mem(m: &Mem) -> u16 { m.base.as_ref().map_or(0, bit) | m.index.as_ref().map_or(0, bit) }
fn read(o: &Opnd) -> u16 { match o { Opnd::Reg(r) | Opnd::RegH(r) => bit(r), Opnd::Mem(m) | Opnd::MemFs(m) => mem(m), Opnd::Imm(_) | Opnd::Xmm(_) => 0 } }
/// What a write to `o` reads (its address, or the rest of the register), and what it overwrites whole.
fn write(o: &Opnd, w: Width) -> (u16, u16) { match o { Opnd::Reg(r) if matches!(w, Width::W4 | Width::W8) => (0, bit(r)), _ => (read(o), 0) } }

/// What the instruction reads and what it overwrites; `None`: not known.
fn does(i: &Instr) -> Option<(u16, u16)> {
    let both = |o: &Opnd, w: Width, more: u16| { let (_, k) = write(o, w); (read(o) | more, k) };
    Some(match i {
        // a register less itself is 0
        Instr::Alu { op: Alu::Xor | Alu::Sub, dst: Opnd::Reg(d), src: Opnd::Reg(s), w } if d == s => write(&Opnd::Reg(*d), *w),
        Instr::Alu { op: Alu::Cmp | Alu::Test, dst, src, .. } => (read(dst) | read(src), 0),
        Instr::Alu { dst, src, w, .. } => both(dst, *w, read(src)),
        Instr::Mov { w, dst, src } => { let (r, k) = write(dst, *w); (r | read(src), k) }
        Instr::Movx { w, dst, src, .. } => { let (r, k) = write(&Opnd::Reg(*dst), *w); (r | read(src), k) }
        Instr::Lea { w, dst, m } => { let (r, k) = write(&Opnd::Reg(*dst), *w); (r | mem(m), k) }
        Instr::Sh { w, dst, count, .. } => both(dst, *w, if matches!(count, Count::Cl) { bits(&[1]) } else { 0 }),
        Instr::Shd { w, dst, src, count, .. } => both(dst, *w, bit(src) | if matches!(count, Count::Cl) { bits(&[1]) } else { 0 }),
        Instr::Un { w, dst, .. } => both(dst, *w, 0),
        Instr::MulDiv { op, w, src } => (read(src) | bits(&[0]) | if matches!(op, MulDiv::Div | MulDiv::Idiv) || !matches!(w, Width::W4 | Width::W8) { bits(&[2]) } else { 0 }, if matches!(w, Width::W4 | Width::W8) { bits(&[0, 2]) } else { 0 }),
        Instr::Imul { w, dst, src, imm } => { let (r, k) = write(&Opnd::Reg(*dst), *w); (r | read(src) | if imm.is_none() { bit(dst) } else { 0 }, k) }
        Instr::Bit { dst, bit: b, .. } => (read(dst) | read(b), 0),
        Instr::Setcc { dst, .. } => (read(dst), 0),
        Instr::Cmov { dst, src, .. } => (bit(dst) | read(src), 0),
        Instr::Xchg { a, b, .. } => (read(a) | bit(b), 0),
        Instr::Push { src } => (read(src) | bits(&[4]), 0),
        Instr::Pop { dst } => { let (r, k) = write(dst, Width::W8); (r | bits(&[4]), k) }
        Instr::Nop | Instr::Cld | Instr::Std | Instr::Jcc { .. } => (0, 0),
        Instr::Ud2 => (0, ALL),
        Instr::Ret => (KEPT | bits(&[0, 2]), ALL),
        Instr::Call { t } => (ARGS | bits(&[4]) | if let Target::Ind(o) = t { read(o) } else { 0 }, LOST),
        Instr::Sse { dst, src, .. } => { let (r, k) = if matches!(dst, Opnd::Reg(_)) { write(dst, Width::W8) } else { (read(dst), 0) }; (r | read(src), k) }
        Instr::Scan { op: ScanOp::Tzcnt, w, dst, src } => { let (r, k) = write(&Opnd::Reg(*dst), *w); (r | read(src), k) }
        Instr::Scan { dst, src, .. } => (bit(dst) | read(src), 0),
        Instr::Conv { .. } => (bits(&[0]), 0),
        Instr::Cwd { w } => (bits(&[0]), if matches!(w, Width::W4 | Width::W8) { bits(&[2]) } else { 0 }),
        _ => return None,
    })
}

/// The registers that are live at each instruction, a bit each.
pub fn lives(is: &[(u64, Instr)]) -> Vec<u16> { lives_by(is, ARGS) }

/// The registers of arguments that the function reads itself, whatever it calls.
pub fn asks(is: &[(u64, Instr)]) -> u16 { lives_by(is, 0).first().map_or(0, |l| l & bits(&[7, 6, 2, 1, 8, 9])) }

/// The same where a call reads `args`.
fn lives_by(is: &[(u64, Instr)], args: u16) -> Vec<u16> {
    let at: std::collections::BTreeMap<u64, usize> = is.iter().enumerate().map(|(k, x)| (x.0, k)).collect();
    let mut v = vec![0u16; is.len()];
    loop {
        let mut more = false;
        for k in (0..is.len()).rev() {
            let next = if k + 1 < is.len() { v[k + 1] } else { ALL };
            // a jump out of the function is a call of another, a jump through a table may go anywhere
            let to = |t: &u64| at.get(t).map_or(KEPT | args, |j| v[*j]);
            let out = match &is[k].1 { Instr::Jmp { t: Target::Direct(t) } => to(t), Instr::Jmp { .. } => ALL & !ARGS | args, Instr::Jcc { t, .. } => next | to(t), _ => next };
            let l = match does(&is[k].1) { Some((r, w)) => (if matches!(is[k].1, Instr::Call { .. }) { r & !ARGS | args } else { r }) | out & !w, None if matches!(is[k].1, Instr::Jmp { .. }) => out, None => ALL };
            if l | v[k] != v[k] { v[k] |= l; more = true; }
        }
        if !more { return v; }
    }
}

/// The registers that are dead at `pc`.
pub fn dead(is: &[(u64, Instr)], pc: u64) -> Vec<usize> { is.iter().position(|x| x.0 == pc).map_or(vec![], |k| { let l = lives(is)[k]; (0..16).filter(|r| l >> r & 1 == 0).collect() }) }
