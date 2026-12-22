//! Instruction group `arith` (docs/x86/design.md §3-4): NOT NEG INC DEC BSWAP MUL IMUL DIV IDIV CBW/CWDE/CDQE
//! CWD/CDQ/CQO (69, 6B, 98, 99, F6/F7 /2-/7, FE/FF /0 /1, 0F AF, 0F C8+r). DIV and IDIV are `None` on #DE. AST:
//! `Un`, `MulDiv`, `Imul`, `Conv`, `Cwd`. F6/F7 /0 /1 (TEST) is `decode::fam`'s `Alu`. Phase ctasm's `decode_arith` and
//! `sem_arith` (18ce0032); DIV, IDIV, `Conv` and `Cwd` are new. The values are `grp_arith_val`'s.
#[cfg(verus_keep_ghost)]
use crate::grp_arith_val::*;
use crate::grp_arith_val::{extend_x, imul_x, muldiv_x, put_pair_x, un_x};
use crate::isa::*;
use crate::prim::*;
use crate::prim_ops::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::state::Flags;
use crate::xops::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

// ---- decode ----

/// F6/F7 /2 NOT, /3 NEG, /4 MUL, /5 IMUL, /6 DIV, /7 IDIV r/m (SDM Vol. 2 NOT, NEG, MUL, IMUL, DIV, IDIV, one-operand
/// rows). Even opcode: r/m8. /0 /1 are TEST, another group's.
pub open spec fn grp3_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    let byte = bs[n as int] % 2 == 0;
    let w = sz_w(p, byte);
    if !row_ok(p, byte) {
        None
    } else {
        match mrm(bs, n + 1, p, w, false) {
            None => None,
            Some((reg, o, e)) => match reg % 8 {
                2 => Some((Instr::Un { op: Unary::Not, w, dst: o }, e)),
                3 => Some((Instr::Un { op: Unary::Neg, w, dst: o }, e)),
                4 => Some((Instr::MulDiv { op: MulDiv::Mul, w, src: o }, e)),
                5 => Some((Instr::MulDiv { op: MulDiv::Imul, w, src: o }, e)),
                6 => Some((Instr::MulDiv { op: MulDiv::Div, w, src: o }, e)),
                7 => Some((Instr::MulDiv { op: MulDiv::Idiv, w, src: o }, e)),
                _ => None,
            },
        }
    }
}

/// FE /0 INC r/m8, FE /1 DEC r/m8, FF /0 INC r/m, FF /1 DEC r/m (SDM Vol. 2 INC, DEC).
pub open spec fn grp45_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    let byte = bs[n as int] == 0xfe;
    let w = sz_w(p, byte);
    if !row_ok(p, byte) {
        None
    } else {
        match mrm(bs, n + 1, p, w, false) {
            None => None,
            Some((reg, o, e)) => if reg % 8 == 0 {
                Some((Instr::Un { op: Unary::Inc, w, dst: o }, e))
            } else if reg % 8 == 1 {
                Some((Instr::Un { op: Unary::Dec, w, dst: o }, e))
            } else {
                None
            },
        }
    }
}

/// 69 /r iz IMUL r, r/m, imm16|32; 6B /r ib IMUL r, r/m, imm8, sign-extended (SDM Vol. 2 IMUL).
pub open spec fn imul3_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    let w = opsz(p);
    if !row_ok(p, false) {
        None
    } else {
        match mrm(bs, n + 1, p, w, true) {
            None => None,
            Some((reg, o, e)) => match imm(bs, e, if bs[n as int] == 0x6b { Width::W1 } else { iz_w(w) }) {
                None => None,
                Some((v, k)) => Some((Instr::Imul { w, dst: gpr_of(reg), src: o, imm: Some(v) }, e + k)),
            },
        }
    }
}

/// 98 CBW/CWDE/CDQE; 99 CWD/CDQ/CQO; the width is the operand size (SDM Vol. 2 CBW/CWDE/CDQE, CWD/CDQ/CQO).
pub open spec fn conv_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if !row_ok(p, false) {
        None
    } else if bs[n as int] == 0x98 {
        Some((Instr::Conv { w: opsz(p) }, n + 1))
    } else {
        Some((Instr::Cwd { w: opsz(p) }, n + 1))
    }
}

/// 0F AF /r IMUL r, r/m; 0F C8+rd BSWAP r32, REX.W 0F C8+rd BSWAP r64, no 66: BSWAP r16 is undefined (SDM Vol. 2
/// IMUL, BSWAP). The `0F` is at `bs[n]`.
pub open spec fn twob_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n + 1 >= bs.len() {
        None
    } else {
        let op = bs[(n + 1) as int];
        if op == 0xaf {
            if !row_ok(p, false) {
                None
            } else {
                match mrm(bs, n + 2, p, opsz(p), true) {
                    None => None,
                    Some((reg, o, e)) => Some((Instr::Imul { w: opsz(p), dst: gpr_of(reg), src: o, imm: None }, e)),
                }
            }
        } else if 0xc8 <= op && op <= 0xcf && row_ok(p, true) {
            let w = if rex_bit(p, 3) == 1u8 { Width::W8 } else { Width::W4 };
            Some((Instr::Un { op: Unary::Bswap, w, dst: Opnd::Reg(plus_reg(p, op)) }, n + 2))
        } else {
            None
        }
    }
}

/// The instruction whose opcode byte is `bs[n]`, after the prefixes `p`, and its whole length; `None` outside the rows.
pub open spec fn dec_arith(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n >= bs.len() {
        None
    } else {
        let op = bs[n as int];
        if op == 0xf6 || op == 0xf7 {
            grp3_at(bs, p, n)
        } else if op == 0xfe || op == 0xff {
            grp45_at(bs, p, n)
        } else if op == 0x69 || op == 0x6b {
            imul3_at(bs, p, n)
        } else if op == 0x98 || op == 0x99 {
            conv_at(bs, p, n)
        } else if op == 0x0f {
            twob_at(bs, p, n)
        } else {
            None
        }
    }
}

fn grp3_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> grp3_at(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    let byte = s[n] % 2 == 0;
    let w = sz_w_x(p, byte);
    if !row_ok_x(p, byte) {
        return None;
    }
    match mrm_x(s, n + 1, p, w, false) {
        None => None,
        Some((reg, o, e)) => match reg % 8 {
            2 => Some((Instr::Un { op: Unary::Not, w, dst: o }, e)),
            3 => Some((Instr::Un { op: Unary::Neg, w, dst: o }, e)),
            4 => Some((Instr::MulDiv { op: MulDiv::Mul, w, src: o }, e)),
            5 => Some((Instr::MulDiv { op: MulDiv::Imul, w, src: o }, e)),
            6 => Some((Instr::MulDiv { op: MulDiv::Div, w, src: o }, e)),
            7 => Some((Instr::MulDiv { op: MulDiv::Idiv, w, src: o }, e)),
            _ => None,
        },
    }
}

fn grp45_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> grp45_at(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    let byte = s[n] == 0xfe;
    let w = sz_w_x(p, byte);
    if !row_ok_x(p, byte) {
        return None;
    }
    match mrm_x(s, n + 1, p, w, false) {
        None => None,
        Some((reg, o, e)) => if reg % 8 == 0 {
            Some((Instr::Un { op: Unary::Inc, w, dst: o }, e))
        } else if reg % 8 == 1 {
            Some((Instr::Un { op: Unary::Dec, w, dst: o }, e))
        } else {
            None
        },
    }
}

fn imul3_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> imul3_at(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    let w = opsz_x(p);
    if !row_ok_x(p, false) {
        return None;
    }
    match mrm_x(s, n + 1, p, w, true) {
        None => None,
        Some((reg, o, e)) => match imm_x(s, e, if s[n] == 0x6b { Width::W1 } else { iz_w_x(w) }) {
            None => None,
            Some((v, k)) => Some((Instr::Imul { w, dst: gpr_of_x(reg), src: o, imm: Some(v) }, e + k)),
        },
    }
}

fn twob_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> twob_at(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    if n + 1 >= len {
        return None;
    }
    let op = s[n + 1];
    if op == 0xaf {
        if !row_ok_x(p, false) {
            None
        } else {
            let w = opsz_x(p);
            match mrm_x(s, n + 2, p, w, true) {
                None => None,
                Some((reg, o, e)) => Some((Instr::Imul { w, dst: gpr_of_x(reg), src: o, imm: None }, e)),
            }
        }
    } else if 0xc8 <= op && op <= 0xcf && row_ok_x(p, true) {
        let w = if rex_bit_x(p, 3) == 1u8 { Width::W8 } else { Width::W4 };
        Some((Instr::Un { op: Unary::Bswap, w, dst: Opnd::Reg(plus_reg_x(p, op)) }, n + 2))
    } else {
        None
    }
}

pub fn dec_arith_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_arith(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let op = s[n];
    if op == 0xf6 || op == 0xf7 {
        grp3_at_x(s, p, n)
    } else if op == 0xfe || op == 0xff {
        grp45_at_x(s, p, n)
    } else if op == 0x69 || op == 0x6b {
        imul3_at_x(s, p, n)
    } else if op == 0x98 || op == 0x99 {
        let len = s.len();
        if !row_ok_x(p, false) {
            None
        } else if op == 0x98 {
            Some((Instr::Conv { w: opsz_x(p) }, n + 1))
        } else {
            Some((Instr::Cwd { w: opsz_x(p) }, n + 1))
        }
    } else if op == 0x0f {
        twob_at_x(s, p, n)
    } else {
        None
    }
}

// ---- semantics ----

/// NOT NEG INC DEC BSWAP.
pub open spec fn exec_un(op: Unary, w: Width, dst: Opnd, s: MState) -> Option<(MState, Seq<Leak>)> {
    match read_opnd(s, dst, w, s.rip) {
        None => None,
        Some((v, rl)) => match un_val(op, w, v, s.flags, dst is Reg) {
            None => None,
            Some((r, f)) => match write_opnd(s, dst, w, r, s.rip) {
                None => None,
                Some((s2, wl)) => Some((with_flags(s2, f), rl + wl)),
            },
        },
    }
}

/// MUL IMUL DIV IDIV r/m.
pub open spec fn exec_muldiv(op: MulDiv, w: Width, src: Opnd, s: MState) -> Option<(MState, Seq<Leak>)> {
    match read_opnd(s, src, w, s.rip) {
        None => None,
        Some((b, rl)) => match muldiv_val(op, w, b, s.gpr[0], s.gpr[2]) {
            None => None,
            Some((lo, hi, f)) => Some((MState { gpr: put_pair(s.gpr, w, lo, hi), flags: f, ..s }, rl)),
        },
    }
}

/// IMUL r, r/m and IMUL r, r/m, imm (SDM Vol. 2 IMUL): the signed product truncated to `w`; CF = OF = it did not fit.
pub open spec fn exec_imul(w: Width, dst: Gpr, src: Opnd, imm: Option<i64>, s: MState) -> Option<(MState, Seq<Leak>)> {
    if w == Width::W1 || w == Width::W16 {
        None
    } else {
        match read_opnd(s, src, w, s.rip) {
            None => None,
            Some((b, rl)) => {
                let a: u64 = match imm { None => (s.gpr[gpr_index(dst) as int] as nat % wmod(w)) as u64, Some(_) => b };
                let y: u64 = match imm { None => b, Some(k) => (k as int % wmod(w) as int) as u64 };
                let (r, c) = imul_val(w, a, y);
                match write_opnd(s, Opnd::Reg(dst), w, r, s.rip) {
                    None => None,
                    Some((s2, wl)) => Some((with_flags(s2, mul_flags(c)), rl + wl)),
                }
            },
        }
    }
}

/// CBW/CWDE/CDQE (SDM Vol. 2): AX, EAX or RAX = SignExtend(AL, AX or EAX); no flags.
pub open spec fn exec_conv(w: Width, s: MState) -> Option<(MState, Seq<Leak>)> {
    match half(w) {
        None => None,
        Some(h) => {
            let v = (sx(h, s.gpr[0] as nat % wmod(h)) % wmod(w) as int) as u64;
            Some((MState { gpr: s.gpr.update(0, merge_gpr(s.gpr[0], w, v)), ..s }, seq![]))
        },
    }
}

/// CWD/CDQ/CQO (SDM Vol. 2): DX, EDX or RDX = the sign bit of AX, EAX or RAX in every bit; no flags.
pub open spec fn exec_cwd(w: Width, s: MState) -> Option<(MState, Seq<Leak>)> {
    if half(w) is None {
        None
    } else {
        let v: u64 = if msb(w, s.gpr[0] as nat) { (wmod(w) - 1) as u64 } else { 0 };
        Some((MState { gpr: s.gpr.update(2, merge_gpr(s.gpr[2], w, v)), ..s }, seq![]))
    }
}

/// The effect of `i` on `s`, whose `rip` is already the next instruction's address, and its `Rd`/`Wr` events in
/// order; `fs` is the FS base. `None` is a fault, an undefined value read, or an `i` of another group.
pub open spec fn exec_arith(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::Un { op, w, dst } => exec_un(op, w, dst, s),
        Instr::MulDiv { op, w, src } => exec_muldiv(op, w, src, s),
        Instr::Imul { w, dst, src, imm } => exec_imul(w, dst, src, imm, s),
        Instr::Conv { w } => exec_conv(w, s),
        Instr::Cwd { w } => exec_cwd(w, s),
        _ => None,
    }
}

// ---- exec ----

fn un_at_x(op: Unary, w: Width, dst: Opnd, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_un(op, w, dst, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    hide(read_opnd);
    hide(write_opnd);
    hide(un_val);
    if matches!(w, Width::W16) {
        proof { reveal(read_opnd); }
        return false;
    }
    let rip = s.rip;
    let f = s.flags;
    let v = match Ops::read_opnd_x(s, dst, w, rip) { Some(v) => v, None => return false };
    let (r, g) = match un_x(op, w, v, f, matches!(dst, Opnd::Reg(_))) { Some(x) => x, None => return false };
    if !Ops::write_opnd_x(s, dst, w, r, rip) {
        return false;
    }
    s.flags = g;
    true
}

fn muldiv_at_x(op: MulDiv, w: Width, src: Opnd, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_muldiv(op, w, src, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    hide(read_opnd);
    hide(muldiv_val);
    hide(put_pair);
    if matches!(w, Width::W16) {
        proof { reveal(read_opnd); }
        return false;
    }
    let rip = s.rip;
    let b = match Ops::read_opnd_x(s, src, w, rip) { Some(b) => b, None => return false };
    proof { lemma_read_lt(s@, src, w, rip); }
    let (lo, hi, g) = match muldiv_x(op, w, b, s.gpr[0], s.gpr[2]) { Some(x) => x, None => return false };
    put_pair_x(s, w, lo, hi);
    s.flags = g;
    true
}

fn imul_at_x(w: Width, dst: Gpr, src: Opnd, imm: Option<i64>, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_imul(w, dst, src, imm, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    hide(read_opnd);
    hide(write_opnd);
    hide(imul_val);
    let rip = s.rip;
    if matches!(w, Width::W1 | Width::W16) {
        return false;
    }
    let b = match Ops::read_opnd_x(s, src, w, rip) { Some(b) => b, None => return false };
    let (a, y) = match imm {
        None => (trunc_x(w, s.gpr[Ops::gpr_index_x(dst)]), b),
        Some(k) => {
            proof { reveal(read_opnd); }
            (b, match Ops::read_opnd_x(s, Opnd::Imm(k), w, rip) { Some(y) => y, None => return false })
        },
    };
    let (r, c) = imul_x(w, a, y);
    if !Ops::write_opnd_x(s, Opnd::Reg(dst), w, r, rip) {
        return false;
    }
    s.flags = Flags { cf: Some(c), pf: None, af: None, zf: None, sf: None, of: Some(c) };
    true
}

fn conv_at_x(w: Width, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_conv(w, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    let h = match w {
        Width::W2 => Width::W1,
        Width::W4 => Width::W2,
        Width::W8 => Width::W4,
        _ => return false,
    };
    let v = extend_x(h, w, s.gpr[0]);
    let ghost g0 = s@.gpr;
    let a = merge_gpr_x(s.gpr[0], w, v);
    s.gpr[0] = a;
    assert(s@.gpr =~= g0.update(0, a));
    true
}

fn cwd_at_x(w: Width, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_cwd(w, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    if !matches!(w, Width::W2 | Width::W4 | Width::W8) {
        return false;
    }
    let m = wmod_x(w);
    let v: u64 = if msb_x(w, s.gpr[0]) { (m - 1) as u64 } else { 0 };
    let ghost g0 = s@.gpr;
    let d = merge_gpr_x(s.gpr[2], w, v);
    s.gpr[2] = d;
    assert(s@.gpr =~= g0.update(2, d));
    true
}

/// `exec_arith` run on a concrete state: what the differential test compares with the CPU.
pub fn exec_arith_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_arith(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    match *i {
        Instr::Un { op, w, dst } => un_at_x(op, w, dst, s),
        Instr::MulDiv { op, w, src } => muldiv_at_x(op, w, src, s),
        Instr::Imul { w, dst, src, imm } => imul_at_x(w, dst, src, imm, s),
        Instr::Conv { w } => conv_at_x(w, s),
        Instr::Cwd { w } => cwd_at_x(w, s),
        _ => false,
    }
}

/// A value read at width `w` is below its modulus.
proof fn lemma_read_lt(s: MState, o: Opnd, w: Width, next: u64)
    ensures read_opnd(s, o, w, next) matches Some((v, _)) ==> v < wmod(w),
{
    if let Opnd::Mem(m) = o {
        lemma_le_bound(s.mem, ea(s, m, next), width_bytes(w));
        if w != Width::W16 { lemma_wmod_pow2(w); }
    }
}

// ---- witnesses ----

/// SDM rows on concrete bytes: `neg rax` (48 f7 d8), `imul eax, ebx` (0f af c3), `imul eax, ebx, 5` (6b c3 05), `cdq`
/// (99), `bswap r9` (49 0f c9); `ff /2`, `f6 /0` and `bswap` with 66 reject.
proof fn witness_dec_arith() {
    assert(dec_arith(seq![0x48u8, 0xf7u8, 0xd8u8], Pfx { opsize: false, rep: false, repne: false, cs: false, lock: false,
        fs: false, rex: Some(0x48u8) }, 1) == Some((Instr::Un { op: Unary::Neg, w: Width::W8, dst: Opnd::Reg(Gpr::Rax) },
        3nat))) by (compute);
    assert(dec_arith(seq![0x0fu8, 0xafu8, 0xc3u8], no_pfx(), 0) == Some((
        Instr::Imul { w: Width::W4, dst: Gpr::Rax, src: Opnd::Reg(Gpr::Rbx), imm: None }, 3nat))) by (compute);
    assert(dec_arith(seq![0x6bu8, 0xc3u8, 0x05u8], no_pfx(), 0) == Some((
        Instr::Imul { w: Width::W4, dst: Gpr::Rax, src: Opnd::Reg(Gpr::Rbx), imm: Some(5i64) }, 3nat))) by (compute);
    assert(dec_arith(seq![0x99u8], no_pfx(), 0) == Some((Instr::Cwd { w: Width::W4 }, 1nat))) by (compute);
    assert(dec_arith(seq![0x49u8, 0x0fu8, 0xc9u8], Pfx { opsize: false, rep: false, repne: false, cs: false, lock: false,
        fs: false, rex: Some(0x49u8) }, 1) == Some((Instr::Un { op: Unary::Bswap, w: Width::W8, dst: Opnd::Reg(Gpr::R9) },
        3nat))) by (compute);
    assert(dec_arith(seq![0xffu8, 0xd0u8], no_pfx(), 0) is None) by (compute);
    assert(dec_arith(seq![0xf6u8, 0xc0u8, 0x01u8], no_pfx(), 0) is None) by (compute);
}

} // verus!
