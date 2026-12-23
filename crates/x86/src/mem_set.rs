//! `memset` proved on its own bytes (`mem_code::set_code`, docs/x86/design.md §6 D7): its trace, `mem::mem_post`, and
//! the run through `step::run`. Also the one-instruction steps that `mem_cmp` shares. Proofs, and the trace spec.
use crate::decode::*;
#[cfg(verus_keep_ghost)]
use crate::grp_alu::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::mem::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
use crate::state::*;
use crate::step::*;
use vstd::prelude::*;

verus! {

// ---- one instruction ----

/// The routine does not wrap.
pub proof fn room(z: Fix, s: MState)
    requires inside(z, s),
    ensures z.at + z.bs.len() <= u64::MAX,
{
}

/// The `Pc` event of the instruction at offset `o` of the routine at `at`.
pub open spec fn lp(at: u64, o: int) -> Leak { Leak::Pc((at + o) as u64) }

/// The direction of a conditional jump, as it leaks.
pub open spec fn taken(b: bool) -> Leak { Leak::Vt(seq![if b { 1u64 } else { 0u64 }]) }

/// `s` can fetch and run the instruction `i`, `l` bytes long, at offset `o`.
pub open spec fn at_op(z: Fix, s: MState, o: int, i: Instr, l: nat) -> bool {
    &&& inside(z, s)
    &&& 0 <= o && o + 15 <= z.bs.len()
    &&& s.rip == pc(z, o)
    &&& dec0(at15(z.bs, o)) == Some((i, l))
    &&& 1 <= l <= 15
}

/// ADD, SUB, OR and XOR of 64 bits into a register.
#[verifier::spinoff_prover]
pub proof fn h_bin(z: Fix, s: MState, o: int, l: nat, op: Alu, r: Gpr, src: Opnd) -> (s2: MState)
    requires
        at_op(z, s, o, alu(op, rg(r), src), l), src is Reg || (src matches Opnd::Imm(k) && 0 <= k),
        op is Add || op is Sub || op is Or || op is Xor, r != Gpr::Rsp,
    ensures
        inside(z, s2), goesa(z, s, s2, seq![lp(z.at, o)], 1),
        s2 == (MState { rip: pc(z, o + l), flags: s2.flags,
            gpr: s.gpr.update(gpr_index(r) as int, alu_val(op, Width::W8, gv(s, r), src_val(s, src), false)), ..s }),
{
    hide(dec0);
    hide(code_in);
    hide(step_instr);
    hide(alu_val);
    hide(alu_flags);
    room(z, s);
    f_alu(z.ctx.fs, s, op, r, src, l);
    let v = alu_val(op, Width::W8, gv(s, r), src_val(s, src), false);
    let s2 = put_r(s, l, r, v, alu_flags(op, Width::W8, gv(s, r), src_val(s, src), false, v));
    lemma_one_a(z, s, o, alu(op, rg(r), src), l, s2, pc1(s));
    s2
}

/// CMP r64 with a register or immediate: B is "below".
#[verifier::spinoff_prover]
pub proof fn h_cmp(z: Fix, s: MState, o: int, l: nat, r: Gpr, src: Opnd) -> (s2: MState)
    requires at_op(z, s, o, alu(Alu::Cmp, rg(r), src), l), src is Reg || (src matches Opnd::Imm(k) && 0 <= k),
    ensures
        inside(z, s2), goesa(z, s, s2, seq![lp(z.at, o)], 1),
        s2 == (MState { rip: pc(z, o + l), flags: s2.flags, ..s }),
        cond(Cond::B, s2.flags) == Some(gv(s, r) < src_val(s, src)),
{
    hide(dec0);
    hide(code_in);
    hide(step_instr);
    hide(alu_val);
    hide(alu_flags);
    hide(cond);
    hide(gpr_index);
    room(z, s);
    let (a, b) = (gv(s, r), src_val(s, src));
    f_alu(z.ctx.fs, s, Alu::Cmp, r, src, l);
    f_cmp(a, b);
    let f = alu_flags(Alu::Cmp, Width::W8, a, b, false, alu_val(Alu::Cmp, Width::W8, a, b, false));
    let s2 = put_r(s, l, r, a, f);
    assert(s2.gpr =~= s.gpr);
    lemma_one_a(z, s, o, alu(Alu::Cmp, rg(r), src), l, s2, pc1(s));
    s2
}

/// TEST r, r.
#[verifier::spinoff_prover]
pub proof fn h_test(z: Fix, s: MState, o: int, l: nat, r: Gpr) -> (s2: MState)
    requires at_op(z, s, o, alu(Alu::Test, rg(r), rg(r)), l),
    ensures
        inside(z, s2), goesa(z, s, s2, seq![lp(z.at, o)], 1),
        s2 == (MState { rip: pc(z, o + l), flags: s2.flags, ..s }),
        cond(Cond::E, s2.flags) == Some(gv(s, r) == 0),
        cond(Cond::Ne, s2.flags) == Some(gv(s, r) != 0),
{
    hide(dec0);
    hide(code_in);
    hide(step_instr);
    hide(alu_val);
    hide(alu_flags);
    hide(cond);
    room(z, s);
    let a = gv(s, r);
    f_alu(z.ctx.fs, s, Alu::Test, r, rg(r), l);
    f_test(a);
    let f = alu_flags(Alu::Test, Width::W8, a, a, false, alu_val(Alu::Test, Width::W8, a, a, false));
    let s2 = put_r(s, l, r, a, f);
    assert(s2.gpr =~= s.gpr);
    lemma_one_a(z, s, o, alu(Alu::Test, rg(r), rg(r)), l, s2, pc1(s));
    s2
}

/// A conditional jump from `o` to `tgt`, `t` its relative target as decoded.
#[verifier::spinoff_prover]
pub proof fn h_jcc(z: Fix, s: MState, o: int, l: nat, c: Cond, t: u64, tgt: int, b: bool) -> (s2: MState)
    requires
        at_op(z, s, o, Instr::Jcc { c, t }, l), cond(c, s.flags) == Some(b),
        o + l + t == tgt || o + l + t == tgt + 0x1_0000_0000_0000_0000, 0 <= tgt <= z.bs.len(),
    ensures
        inside(z, s2), goesa(z, s, s2, seq![lp(z.at, o), taken(b)], 1),
        s2 == go_to(s, pc(z, if b { tgt } else { o + l })),
{
    hide(dec0);
    hide(code_in);
    hide(step_instr);
    hide(cond);
    room(z, s);
    let abs = ((pc(z, o + l) + t) % 0x1_0000_0000_0000_0000) as u64;
    assert(abs == pc(z, tgt));
    f_jcc(z.ctx.fs, s, c, abs, l, b);
    let s2 = go_to(s, if b { abs } else { wrap(s.rip + l) });
    let ev = pc1(s) + seq![taken(b)];
    lemma_one_a(z, s, o, Instr::Jcc { c, t }, l, s2, ev);
    assert(ev =~= seq![lp(z.at, o), taken(b)]);
    s2
}

/// JMP from `o` to `tgt`.
#[verifier::spinoff_prover]
pub proof fn h_jmp(z: Fix, s: MState, o: int, l: nat, t: u64, tgt: int) -> (s2: MState)
    requires
        at_op(z, s, o, Instr::Jmp { t: Target::Direct(t) }, l),
        o + l + t == tgt || o + l + t == tgt + 0x1_0000_0000_0000_0000, 0 <= tgt <= z.bs.len(),
    ensures
        inside(z, s2), goesa(z, s, s2, seq![lp(z.at, o), Leak::Vt(seq![])], 1),
        s2 == go_to(s, pc(z, tgt)),
{
    hide(dec0);
    hide(code_in);
    hide(step_instr);
    room(z, s);
    let abs = ((pc(z, o + l) + t) % 0x1_0000_0000_0000_0000) as u64;
    assert(abs == pc(z, tgt));
    f_jmp(z.ctx.fs, s, abs, l);
    let s2 = go_to(s, abs);
    let ev = pc1(s) + seq![Leak::Vt(seq![])];
    lemma_one_a(z, s, o, Instr::Jmp { t: Target::Direct(t) }, l, s2, ev);
    assert(ev =~= seq![lp(z.at, o), Leak::Vt(seq![])]);
    s2
}

/// The final RET: it reads the return address at `rsp`.
#[verifier::spinoff_prover]
pub proof fn h_ret(z: Fix, s: MState, o: int) -> (s2: MState)
    requires at_op(z, s, o, Instr::Ret, 1), mapped(s, s.gpr[4], 8),
    ensures
        goesa(z, s, s2, seq![lp(z.at, o), Leak::Vt(seq![]), Leak::Rd(s.gpr[4], 8)], 1),
        s2 == after_ret(s),
{
    hide(dec0);
    hide(code_in);
    hide(step_instr);
    hide(mapped);
    hide(le_bytes);
    room(z, s);
    f_ret(z.ctx.fs, s, 1);
    let ev = pc1(s) + seq![Leak::Vt(seq![]), Leak::Rd(s.gpr[4], 8)];
    lemma_one_a(z, s, o, Instr::Ret, 1, after_ret(s), ev);
    assert(ev =~= seq![lp(z.at, o), Leak::Vt(seq![]), Leak::Rd(s.gpr[4], 8)]);
    after_ret(s)
}

/// `goes`, one more step.
pub proof fn then(z: Fix, a: MState, b: MState, c: MState, t: Seq<Leak>, m: nat, ev: Seq<Leak>)
    requires goesa(z, a, b, t, m), goesa(z, b, c, ev, 1),
    ensures goesa(z, a, c, t + ev, m + 1),
{
    lemma_goesa_trans(z, a, b, c, t, m, ev, 1);
}

// ---- memory ----

/// `[a + k, a + k + m)` of a writable or mapped range.
pub proof fn lemma_sub_range(s: MState, a: u64, n: nat, k: nat, m: nat)
    requires k + m <= n, a + n <= 0x1_0000_0000_0000_0000,
    ensures
        writable(s, a, n) ==> writable(s, wrap(a + k), m),
        mapped(s, a, n) ==> mapped(s, wrap(a + k), m),
{
    assert forall|j: int| 0 <= j < m implies #[trigger] wrap(wrap(a + k) + j) == wrap(a + (k + j)) by {}
    if writable(s, a, n) {
        assert forall|j: int| 0 <= j < m implies s.wr.contains(#[trigger] wrap(wrap(a + k) + j)) by {
            assert(s.wr.contains(wrap(a + (k + j))));
        }
    }
    if mapped(s, a, n) {
        assert forall|j: int| 0 <= j < m implies s.mem.dom().contains(#[trigger] wrap(wrap(a + k) + j)) by {
            assert(s.mem.dom().contains(wrap(a + (k + j))));
        }
    }
}

/// Writes inside a writable range keep the code in place.
pub proof fn lemma_code_keep(z: Fix, s: MState, m2: Map<u64, u8>, a: u64, n: nat)
    requires
        code_in(z, s.mem, s.wr), writable(s, a, n), a + n <= 0x1_0000_0000_0000_0000, m2.dom() == s.mem.dom(),
        forall|b: u64| #[trigger] s.mem.dom().contains(b) && !(a <= b < a + n) ==> m2[b] == s.mem[b],
    ensures code_in(z, m2, s.wr),
{
    assert forall|o: int| 0 <= o < z.bs.len() implies {
        let c = #[trigger] pc(z, o);
        m2.dom().contains(c) && z.ctx.code.contains(c) && !s.wr.contains(c) && m2[c] == z.bs[o]
    } by {
        let c = pc(z, o);
        if a <= c < a + n {
            assert(wrap(a + (c - a)) == c);
        }
    }
}

/// `le_bytes` reads only its own bytes.
pub proof fn lemma_le_frame(m1: Map<u64, u8>, m2: Map<u64, u8>, a: u64, n: nat)
    requires forall|k: int| 0 <= k < n ==> m1[#[trigger] wrap(a + k)] == m2[wrap(a + k)],
    ensures le_bytes(m1, a, n) == le_bytes(m2, a, n),
    decreases n,
{
    if n > 0 {
        assert(wrap(a + 0) == a);
        assert forall|k: int| 0 <= k < n - 1 implies m1[#[trigger] wrap(wrap(a + 1) + k)] == m2[wrap(wrap(a + 1) + k)] by {
            vstd::arithmetic::div_mod::lemma_add_mod_noop(a + 1, k, 0x1_0000_0000_0000_0000);
            vstd::arithmetic::div_mod::lemma_add_mod_noop((a + 1) % 0x1_0000_0000_0000_0000, k, 0x1_0000_0000_0000_0000);
            vstd::arithmetic::div_mod::lemma_mod_twice(a + 1, 0x1_0000_0000_0000_0000);
            assert(wrap(wrap(a + 1) + k) == wrap(a + (k + 1)));
        }
        lemma_le_frame(m1, m2, wrap(a + 1), (n - 1) as nat);
    }
}

/// `n` bytes equal to `x`, as a little-endian number.
pub open spec fn fill(x: nat, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { x + 0x100 * fill(x, (n - 1) as nat) }
}

/// Storing `fill(x, n)` writes `x` to each of the `n` bytes.
pub proof fn lemma_put_fill(m: Map<u64, u8>, a: u64, n: nat, x: nat)
    requires x < 0x100, a + n <= 0x1_0000_0000_0000_0000, forall|b: u64| a <= b < a + n ==> #[trigger] m.dom().contains(b),
    ensures
        put_bytes(m, a, n, fill(x, n)).dom() == m.dom(),
        forall|b: u64| #[trigger] put_bytes(m, a, n, fill(x, n))[b] == if a <= b < a + n { x as u8 } else { m[b] },
    decreases n,
{
    if n > 0 {
        let v = fill(x, n);
        let r = fill(x, (n - 1) as nat);
        assert(v == x + 0x100 * r);
        assert(v % 0x100 == x && v / 0x100 == r);
        let m1 = m.insert(a, x as u8);
        assert(m.dom().contains(a));
        assert(m1.dom() =~= m.dom());
        let a1 = wrap(a + 1);
        if n > 1 { assert(a1 == a + 1); }
        lemma_put_fill(m1, a1, (n - 1) as nat, x);
        assert(put_bytes(m, a, n, v) == put_bytes(m1, a1, (n - 1) as nat, r));
    }
}

/// `x * 0x0101010101010101` is `x` in all eight bytes.
pub proof fn lemma_fill8(x: nat)
    ensures fill(x, 8) == x * 0x0101_0101_0101_0101, fill(x, 1) == x,
{
    reveal_with_fuel(fill, 9);
}

/// The length of the routine.
proof fn set_len()
    ensures set_code().len() == 74,
{
}

// ---- the trace ----

/// The 8-byte loop from offset 0x15: `n` bytes left at `d`.
pub open spec fn set8(at: u64, d: u64, n: u64) -> Seq<Leak>
    decreases n,
{
    if n < 8 {
        seq![lp(at, 0x15), lp(at, 0x19), taken(true)]
    } else {
        seq![lp(at, 0x15), lp(at, 0x19), taken(false), lp(at, 0x1b), Leak::Wr(d, 8), lp(at, 0x1e), lp(at, 0x22), lp(at, 0x26),
            Leak::Vt(seq![])] + set8(at, wrap(d + 8), (n - 8) as u64)
    }
}

/// The byte loop from offset 0x28.
pub open spec fn set1(at: u64, d: u64, n: u64) -> Seq<Leak>
    decreases n,
{
    if n == 0 {
        seq![lp(at, 0x28), lp(at, 0x2b), taken(true)]
    } else {
        seq![lp(at, 0x28), lp(at, 0x2b), taken(false), lp(at, 0x2d), Leak::Wr(d, 1), lp(at, 0x30), lp(at, 0x34), lp(at, 0x38),
            Leak::Vt(seq![])] + set1(at, wrap(d + 1), (n - 1) as u64)
    }
}

/// `memset`'s whole trace: the addresses and the length, never the fill byte.
pub open spec fn set_leak(at: u64, rsp: u64, d: u64, n: u64) -> Seq<Leak> {
    seq![lp(at, 0x0), lp(at, 0x3), lp(at, 0x7), lp(at, 0x11)] + set8(at, d, n) + set1(at, wrap(d + 8 * (n / 8)), n % 8)
        + seq![lp(at, 0x3a), Leak::Vt(seq![]), Leak::Rd(rsp, 8)]
}

// ---- the loops ----

/// What a loop leaves of its entry state `s`: `[d, d + n)` holds `x`, rdi and rdx are as given, the other registers but
/// the flags are unchanged.
pub open spec fn filled(s: MState, s2: MState, d: u64, n: nat, x: nat, rdi: u64, rdx: u64) -> bool {
    &&& s2.gpr == s.gpr.update(7, rdi).update(2, rdx)
    &&& s2.xmm == s.xmm && s2.wr == s.wr && s2.df == s.df
    &&& s2.mem.dom() == s.mem.dom()
    &&& forall|b: u64| #[trigger] s2.mem[b] == if d <= b < d + n { x as u8 } else { s.mem[b] }
}

/// What both loops ask: the range left is writable and mapped, and rsi holds the byte `x` in all of its bytes.
pub open spec fn loop_ok(z: Fix, s: MState, x: nat) -> bool {
    &&& inside(z, s)
    &&& z.bs == set_code()
    &&& x < 0x100 && s.gpr[6] == fill(x, 8)
    &&& s.gpr[7] + s.gpr[2] <= 0x1_0000_0000_0000_0000
    &&& writable(s, s.gpr[7], s.gpr[2] as nat) && mapped(s, s.gpr[7], s.gpr[2] as nat)
}

/// A store of `w` bytes of `x` at rdi.
#[verifier::spinoff_prover]
proof fn h_st(z: Fix, s: MState, o: int, w: Width, x: nat) -> (s2: MState)
    requires
        at_op(z, s, o, Instr::Mov { w, dst: md(Gpr::Rdi), src: rg(Gpr::Rsi) }, 3), w is W1 || w is W8,
        x < 0x100, s.gpr[6] == fill(x, 8), s.gpr[7] + width_bytes(w) <= 0x1_0000_0000_0000_0000,
        writable(s, s.gpr[7], width_bytes(w)), mapped(s, s.gpr[7], width_bytes(w)),
    ensures
        inside(z, s2), goesa(z, s, s2, seq![lp(z.at, o), Leak::Wr(s.gpr[7], width_bytes(w))], 1),
        s2 == (MState { rip: pc(z, o + 3), mem: s2.mem, ..s }),
        s2.mem.dom() == s.mem.dom(),
        forall|b: u64| #[trigger] s2.mem[b] == if s.gpr[7] <= b < s.gpr[7] + width_bytes(w) { x as u8 } else { s.mem[b] },
{
    hide(dec0);
    hide(step_instr);
    hide(writable);
    hide(mapped);
    let d = s.gpr[7];
    let n = width_bytes(w);
    let v = gv(s, Gpr::Rsi) as nat % wmod(w);
    lemma_fill8(x);
    assert(v == fill(x, n));
    f_st(z.ctx.fs, s, w, Gpr::Rdi, Gpr::Rsi, 3);
    let s2 = put_m(s, 3, d, n, v);
    let ev = pc1(s) + seq![Leak::Wr(d, n)];
    lemma_one_a(z, s, o, Instr::Mov { w, dst: md(Gpr::Rdi), src: rg(Gpr::Rsi) }, 3, s2, ev);
    assert forall|b: u64| d <= b < d + n implies #[trigger] s.mem.dom().contains(b) by {
        reveal(mapped);
        assert(wrap(d + (b - d)) == b);
    }
    lemma_put_fill(s.mem, d, n, x);
    lemma_code_keep(z, s, s2.mem, d, n);
    assert(ev =~= seq![lp(z.at, o), Leak::Wr(d, n)]);
    s2
}

/// The CMP and JB at the head of the 8-byte loop.
proof fn set8_head(z: Fix, s: MState) -> (s2: MState)
    requires inside(z, s), z.bs == set_code(), s.rip == pc(z, 0x15),
    ensures
        inside(z, s2),
        goesa(z, s, s2, seq![lp(z.at, 0x15), lp(z.at, 0x19), taken(s.gpr[2] < 8)], 2),
        s2 == (MState { rip: pc(z, if s.gpr[2] < 8 { 0x28int } else { 0x1b }), flags: s2.flags, ..s }),
{
    hide(dec0);
    hide(code_in);
    hide(set_code);
    hide(cond);
    set_len();
    set_dec(0x15);
    set_dec(0x19);
    let s1 = h_cmp(z, s, 0x15, 4, Gpr::Rdx, Opnd::Imm(0x8));
    let s2 = h_jcc(z, s1, 0x19, 2, Cond::B, 0xd, 0x28, s.gpr[2] < 8);
    lemma_goesa_trans(z, s, s1, s2, seq![lp(z.at, 0x15)], 1, seq![lp(z.at, 0x19), taken(s.gpr[2] < 8)], 1);
    assert(seq![lp(z.at, 0x15)] + seq![lp(z.at, 0x19), taken(s.gpr[2] < 8)] =~= seq![lp(z.at, 0x15), lp(z.at, 0x19), taken(s.gpr[2] < 8)]);
    s2
}

/// One turn of the 8-byte loop after its head.
proof fn set8_body(z: Fix, s: MState, x: nat) -> (s4: MState)
    requires loop_ok(z, s, x), s.rip == pc(z, 0x1b), s.gpr[2] >= 8,
    ensures
        loop_ok(z, s4, x), s4.rip == pc(z, 0x15),
        goesa(z, s, s4, seq![lp(z.at, 0x1b), Leak::Wr(s.gpr[7], 8), lp(z.at, 0x1e), lp(z.at, 0x22), lp(z.at, 0x26),
            Leak::Vt(seq![])], 4),
        filled(s, s4, s.gpr[7], 8, x, wrap(s.gpr[7] + 8), (s.gpr[2] - 8) as u64),
{
    hide(dec0);
    hide(code_in);
    hide(set_code);
    hide(writable);
    hide(mapped);
    hide(alu_val);
    set_len();
    let (d, n) = (s.gpr[7], s.gpr[2]);
    lemma_sub_range(s, d, n as nat, 0, 8);
    set_dec(0x1b);
    set_dec(0x1e);
    set_dec(0x22);
    set_dec(0x26);
    let s1 = h_st(z, s, 0x1b, Width::W8, x);
    let s2 = h_bin(z, s1, 0x1e, 4, Alu::Add, Gpr::Rdi, Opnd::Imm(0x8));
    f_vals(d, 8);
    let s3 = h_bin(z, s2, 0x22, 4, Alu::Sub, Gpr::Rdx, Opnd::Imm(0x8));
    f_vals(n, 8);
    let s4 = h_jmp(z, s3, 0x26, 2, 0xffffffffffffffed, 0x15);
    let t1 = seq![lp(z.at, 0x1b), Leak::Wr(d, 8)];
    then(z, s, s1, s2, t1, 1, seq![lp(z.at, 0x1e)]);
    then(z, s, s2, s3, t1 + seq![lp(z.at, 0x1e)], 2, seq![lp(z.at, 0x22)]);
    then(z, s, s3, s4, t1 + seq![lp(z.at, 0x1e)] + seq![lp(z.at, 0x22)], 3, seq![lp(z.at, 0x26), Leak::Vt(seq![])]);
    assert(t1 + seq![lp(z.at, 0x1e)] + seq![lp(z.at, 0x22)] + seq![lp(z.at, 0x26), Leak::Vt(seq![])]
        =~= seq![lp(z.at, 0x1b), Leak::Wr(d, 8), lp(z.at, 0x1e), lp(z.at, 0x22), lp(z.at, 0x26), Leak::Vt(seq![])]);
    assert(s4.gpr =~= s.gpr.update(7, wrap(d + 8)).update(2, (n - 8) as u64));
    lemma_sub_range(s, d, n as nat, 8, (n - 8) as nat);
    reveal(writable);
    reveal(mapped);
    assert(s4.wr == s.wr && s4.mem.dom() == s.mem.dom());
    s4
}

/// What is left after one turn of the 8-byte loop.
proof fn lemma_left8(d: u64, n: u64)
    requires n >= 8, d + n <= 0x1_0000_0000_0000_0000,
    ensures
        (n - 8) as u64 == n - 8, (n - 8) % 8 == n % 8, 8 * ((n - 8) / 8) == 8 * (n / 8) - 8, 8 <= 8 * (n / 8) <= n,
        wrap(wrap(d + 8) + 8 * ((n - 8) / 8)) == wrap(d + 8 * (n / 8)), (n - 8) / 8 > 0 ==> wrap(d + 8) == d + 8,
{
}

/// The 8-byte loop: it fills `8 * (n / 8)` bytes and leaves at 0x28.
proof fn loop8(z: Fix, s: MState, x: nat) -> (r: (nat, MState))
    requires loop_ok(z, s, x), s.rip == pc(z, 0x15),
    ensures
        goesa(z, s, r.1, set8(z.at, s.gpr[7], s.gpr[2]), r.0),
        inside(z, r.1), r.1.rip == pc(z, 0x28),
        filled(s, r.1, s.gpr[7], (8 * (s.gpr[2] / 8)) as nat, x, wrap(s.gpr[7] + 8 * (s.gpr[2] / 8)), s.gpr[2] % 8),
    decreases s.gpr[2],
{
    hide(code_in);
    hide(set_code);
    hide(writable);
    hide(mapped);
    hide(wrap);
    let (d, n) = (s.gpr[7], s.gpr[2]);
    let h = set8_head(z, s);
    let th = seq![lp(z.at, 0x15), lp(z.at, 0x19), taken(n < 8)];
    if n < 8 {
        assert(wrap(d as int) == d) by { reveal(wrap); }
        assert(h.gpr =~= s.gpr.update(7, d).update(2, n));
        (2, h)
    } else {
        assert(writable(h, d, n as nat) && mapped(h, d, n as nat)) by { reveal(writable); reveal(mapped); }
        let b = set8_body(z, h, x);
        let tb = seq![lp(z.at, 0x1b), Leak::Wr(d, 8), lp(z.at, 0x1e), lp(z.at, 0x22), lp(z.at, 0x26), Leak::Vt(seq![])];
        lemma_left8(d, n);
        let (m, e) = loop8(z, b, x);
        lemma_goesa_trans(z, s, h, b, th, 2, tb, 4);
        lemma_goesa_trans(z, s, b, e, th + tb, 6, set8(z.at, wrap(d + 8), (n - 8) as u64), m);
        assert(th + tb + set8(z.at, wrap(d + 8), (n - 8) as u64) =~= set8(z.at, d, n));
        assert(e.gpr =~= s.gpr.update(7, wrap(d + 8 * (n / 8))).update(2, n % 8));
        ((6 + m) as nat, e)
    }
}

/// The TEST and JE at the head of the byte loop.
proof fn set1_head(z: Fix, s: MState) -> (s2: MState)
    requires inside(z, s), z.bs == set_code(), s.rip == pc(z, 0x28),
    ensures
        inside(z, s2),
        goesa(z, s, s2, seq![lp(z.at, 0x28), lp(z.at, 0x2b), taken(s.gpr[2] == 0)], 2),
        s2 == (MState { rip: pc(z, if s.gpr[2] == 0 { 0x3aint } else { 0x2d }), flags: s2.flags, ..s }),
{
    hide(dec0);
    hide(code_in);
    hide(set_code);
    hide(cond);
    set_len();
    set_dec(0x28);
    set_dec(0x2b);
    let s1 = h_test(z, s, 0x28, 3, Gpr::Rdx);
    let s2 = h_jcc(z, s1, 0x2b, 2, Cond::E, 0xd, 0x3a, s.gpr[2] == 0);
    lemma_goesa_trans(z, s, s1, s2, seq![lp(z.at, 0x28)], 1, seq![lp(z.at, 0x2b), taken(s.gpr[2] == 0)], 1);
    assert(seq![lp(z.at, 0x28)] + seq![lp(z.at, 0x2b), taken(s.gpr[2] == 0)] =~= seq![lp(z.at, 0x28), lp(z.at, 0x2b), taken(s.gpr[2] == 0)]);
    s2
}

/// One turn of the byte loop after its head.
proof fn set1_body(z: Fix, s: MState, x: nat) -> (s4: MState)
    requires loop_ok(z, s, x), s.rip == pc(z, 0x2d), s.gpr[2] >= 1,
    ensures
        loop_ok(z, s4, x), s4.rip == pc(z, 0x28),
        goesa(z, s, s4, seq![lp(z.at, 0x2d), Leak::Wr(s.gpr[7], 1), lp(z.at, 0x30), lp(z.at, 0x34), lp(z.at, 0x38),
            Leak::Vt(seq![])], 4),
        filled(s, s4, s.gpr[7], 1, x, wrap(s.gpr[7] + 1), (s.gpr[2] - 1) as u64),
{
    hide(dec0);
    hide(code_in);
    hide(set_code);
    hide(writable);
    hide(mapped);
    hide(alu_val);
    set_len();
    let (d, n) = (s.gpr[7], s.gpr[2]);
    lemma_sub_range(s, d, n as nat, 0, 1);
    set_dec(0x2d);
    set_dec(0x30);
    set_dec(0x34);
    set_dec(0x38);
    let s1 = h_st(z, s, 0x2d, Width::W1, x);
    let s2 = h_bin(z, s1, 0x30, 4, Alu::Add, Gpr::Rdi, Opnd::Imm(0x1));
    f_vals(d, 1);
    let s3 = h_bin(z, s2, 0x34, 4, Alu::Sub, Gpr::Rdx, Opnd::Imm(0x1));
    f_vals(n, 1);
    let s4 = h_jmp(z, s3, 0x38, 2, 0xffffffffffffffee, 0x28);
    let t1 = seq![lp(z.at, 0x2d), Leak::Wr(d, 1)];
    then(z, s, s1, s2, t1, 1, seq![lp(z.at, 0x30)]);
    then(z, s, s2, s3, t1 + seq![lp(z.at, 0x30)], 2, seq![lp(z.at, 0x34)]);
    then(z, s, s3, s4, t1 + seq![lp(z.at, 0x30)] + seq![lp(z.at, 0x34)], 3, seq![lp(z.at, 0x38), Leak::Vt(seq![])]);
    assert(t1 + seq![lp(z.at, 0x30)] + seq![lp(z.at, 0x34)] + seq![lp(z.at, 0x38), Leak::Vt(seq![])]
        =~= seq![lp(z.at, 0x2d), Leak::Wr(d, 1), lp(z.at, 0x30), lp(z.at, 0x34), lp(z.at, 0x38), Leak::Vt(seq![])]);
    assert(s4.gpr =~= s.gpr.update(7, wrap(d + 1)).update(2, (n - 1) as u64));
    lemma_sub_range(s, d, n as nat, 1, (n - 1) as nat);
    reveal(writable);
    reveal(mapped);
    assert(s4.wr == s.wr && s4.mem.dom() == s.mem.dom());
    s4
}

/// The byte loop: it fills the `n` bytes left and leaves at the RET.
proof fn loop1(z: Fix, s: MState, x: nat) -> (r: (nat, MState))
    requires loop_ok(z, s, x), s.rip == pc(z, 0x28),
    ensures
        goesa(z, s, r.1, set1(z.at, s.gpr[7], s.gpr[2]), r.0),
        inside(z, r.1), r.1.rip == pc(z, 0x3a),
        filled(s, r.1, s.gpr[7], s.gpr[2] as nat, x, wrap(s.gpr[7] + s.gpr[2]), 0),
    decreases s.gpr[2],
{
    let (d, n) = (s.gpr[7], s.gpr[2]);
    let h = set1_head(z, s);
    let th = seq![lp(z.at, 0x28), lp(z.at, 0x2b), taken(n == 0)];
    if n == 0 {
        assert(h.gpr =~= s.gpr.update(7, d).update(2, 0));
        (2, h)
    } else {
        assert(writable(h, d, n as nat) && mapped(h, d, n as nat)) by { reveal(writable); reveal(mapped); }
        let b = set1_body(z, h, x);
        let tb = seq![lp(z.at, 0x2d), Leak::Wr(d, 1), lp(z.at, 0x30), lp(z.at, 0x34), lp(z.at, 0x38), Leak::Vt(seq![])];
        let (m, e) = loop1(z, b, x);
        lemma_goesa_trans(z, s, h, b, th, 2, tb, 4);
        lemma_goesa_trans(z, s, b, e, th + tb, 6, set1(z.at, wrap(d + 1), (n - 1) as u64), m);
        assert(th + tb + set1(z.at, wrap(d + 1), (n - 1) as u64) =~= set1(z.at, d, n));
        assert(e.gpr =~= s.gpr.update(7, wrap(d + n)).update(2, 0));
        ((6 + m) as nat, e)
    }
}

// ---- the routine ----

/// `imul_val` of two values that are not negative, and whose product fits.
#[verifier::spinoff_prover]
proof fn imul_small(a: u64, b: u64)
    requires a < 0x8000_0000_0000_0000, b < 0x8000_0000_0000_0000, a * b < 0x1_0000_0000_0000_0000,
    ensures crate::grp_arith_val::imul_val(Width::W8, a, b).0 == (a * b) as u64,
{
    assert(a * b >= 0) by (nonlinear_arith) requires a >= 0, b >= 0;
    assert(wmod(Width::W8) == 0x1_0000_0000_0000_0000);
    assert(sx(Width::W8, a as nat) == a);
    assert(sx(Width::W8, b as nat) == b);
    vstd::arithmetic::div_mod::lemma_small_mod((a * b) as nat, 0x1_0000_0000_0000_0000);
}

/// The group's part of `f_imul`: the product in `r`, its flags, no events.
#[verifier::spinoff_prover]
proof fn imul_exec(s: MState, r: Gpr, q: Gpr) -> (f: Flags)
    requires
        state_ok(s), gv(s, r) < 0x8000_0000_0000_0000, gv(s, q) < 0x8000_0000_0000_0000,
        gv(s, r) * gv(s, q) < 0x1_0000_0000_0000_0000,
    ensures
        crate::grp_arith::exec_imul(Width::W8, r, rg(q), None, s) == Some((
            MState { gpr: s.gpr.update(gpr_index(r) as int, (gv(s, r) * gv(s, q)) as u64), flags: f, ..s },
            Seq::<Leak>::empty(),
        )),
{
    hide(gpr_index);
    hide(read_opnd);
    hide(write_opnd);
    hide(crate::grp_arith_val::mul_flags);
    hide(crate::grp_arith_val::imul_val);
    let (a, b) = (gv(s, r), gv(s, q));
    let e = Seq::<Leak>::empty();
    let v = (a * b) as u64;
    let c = crate::grp_arith_val::imul_val(Width::W8, a, b).1;
    imul_small(a, b);
    assert(wmod(Width::W8) == 0x1_0000_0000_0000_0000);
    assert(a as nat % wmod(Width::W8) == a);
    let f = crate::grp_arith_val::mul_flags(c);
    assert(read_opnd(s, rg(q), Width::W8, s.rip) == Some((b, e))) by { reveal(read_opnd); }
    assert(write_opnd(s, rg(r), Width::W8, v, s.rip) == Some((MState { gpr: s.gpr.update(gpr_index(r) as int, v), ..s }, e))) by {
        reveal(write_opnd);
    }
    assert(e + e =~= e);
    f
}

/// IMUL r64, r64 of two non-negative values whose product fits in 64 bits.
#[verifier::spinoff_prover]
proof fn f_imul(fs: u64, s: MState, r: Gpr, q: Gpr, l: nat) -> (f: Flags)
    requires
        state_ok(s), gv(s, r) < 0x8000_0000_0000_0000, gv(s, q) < 0x8000_0000_0000_0000,
        gv(s, r) * gv(s, q) < 0x1_0000_0000_0000_0000,
    ensures
        step_instr(fs, Instr::Imul { w: Width::W8, dst: r, src: rg(q), imm: None }, l, s)
            == Some((put_r(s, l, r, (gv(s, r) * gv(s, q)) as u64, f), pc1(s))),
{
    hide(crate::grp_alu::exec_alu);
    hide(crate::grp_mov::exec_mov);
    hide(crate::grp_ctl::exec_ctl);
    hide(crate::grp_flag::exec_flag);
    hide(crate::grp_sse::exec_sse);
    hide(crate::grp_shift::exec_shift);
    hide(crate::grp_str::exec_str);
    hide(crate::grp_atomic::exec_atomic);
    hide(crate::grp_arith::exec_imul);
    hide(data_operands);
    hide(gpr_index);
    let i = Instr::Imul { w: Width::W8, dst: r, src: rg(q), imm: None };
    let s1 = at_rip(s, wrap(s.rip + l));
    assert(gv(s1, r) == gv(s, r) && gv(s1, q) == gv(s, q));
    let f = imul_exec(s1, r, q);
    let s2 = put_r(s, l, r, (gv(s, r) * gv(s, q)) as u64, f);
    let e = Seq::<Leak>::empty();
    assert(exec_instr(fs, i, s1) == Some((s2, e)));
    assert(doit(i));
    assert(pc1(s) + e + e =~= pc1(s));
    f
}

/// MOV r64 from a register or immediate.
#[verifier::spinoff_prover]
pub proof fn h_mov(z: Fix, s: MState, o: int, l: nat, r: Gpr, src: Opnd) -> (s2: MState)
    requires
        at_op(z, s, o, Instr::Mov { w: Width::W8, dst: rg(r), src }, l), src is Reg || (src matches Opnd::Imm(k) && 0 <= k),
        r != Gpr::Rsp,
    ensures
        inside(z, s2), goesa(z, s, s2, seq![lp(z.at, o)], 1),
        s2 == (MState { rip: pc(z, o + l), gpr: s.gpr.update(gpr_index(r) as int, src_val(s, src)), ..s }),
{
    hide(dec0);
    hide(code_in);
    hide(step_instr);
    room(z, s);
    f_mov(z.ctx.fs, s, r, src, l);
    let s2 = put_r(s, l, r, src_val(s, src), s.flags);
    lemma_one_a(z, s, o, Instr::Mov { w: Width::W8, dst: rg(r), src }, l, s2, pc1(s));
    s2
}

/// MOVZX r32, r8.
#[verifier::spinoff_prover]
pub proof fn h_zxb(z: Fix, s: MState, o: int, l: nat, i: Instr, r: Gpr, q: Gpr) -> (s2: MState)
    requires
        at_op(z, s, o, i, l), r != Gpr::Rsp,
        i == (Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: r, src: rg(q) }),
    ensures
        inside(z, s2), goesa(z, s, s2, seq![lp(z.at, o)], 1),
        s2 == (MState { rip: pc(z, o + l), gpr: s.gpr.update(gpr_index(r) as int, (gv(s, q) % 0x100) as u64), ..s }),
{
    hide(dec0);
    hide(code_in);
    hide(step_instr);
    room(z, s);
    f_zxb(z.ctx.fs, s, r, q, l);
    let s2 = put_r(s, l, r, (gv(s, q) % 0x100) as u64, s.flags);
    lemma_one_a(z, s, o, i, l, s2, pc1(s));
    s2
}

/// IMUL r64, r64 as a step of the routine.
#[verifier::spinoff_prover]
proof fn h_imul(z: Fix, s: MState, o: int, l: nat, r: Gpr, q: Gpr) -> (s2: MState)
    requires
        at_op(z, s, o, Instr::Imul { w: Width::W8, dst: r, src: rg(q), imm: None }, l), r != Gpr::Rsp,
        gv(s, r) < 0x8000_0000_0000_0000, gv(s, q) < 0x8000_0000_0000_0000,
        gv(s, r) * gv(s, q) < 0x1_0000_0000_0000_0000,
    ensures
        inside(z, s2), goesa(z, s, s2, seq![lp(z.at, o)], 1),
        s2 == (MState { rip: pc(z, o + l), flags: s2.flags,
            gpr: s.gpr.update(gpr_index(r) as int, (gv(s, r) * gv(s, q)) as u64), ..s }),
{
    hide(dec0);
    hide(code_in);
    hide(step_instr);
    room(z, s);
    let f = f_imul(z.ctx.fs, s, r, q, l);
    let s2 = put_r(s, l, r, (gv(s, r) * gv(s, q)) as u64, f);
    lemma_one_a(z, s, o, Instr::Imul { w: Width::W8, dst: r, src: rg(q), imm: None }, l, s2, pc1(s));
    s2
}

/// The four instructions before the loops: rax = `d`, rsi = the fill byte in all eight bytes.
proof fn set_entry(z: Fix, s: MState) -> (s4: MState)
    requires inside(z, s), z.bs == set_code(), s.rip == z.at,
    ensures
        inside(z, s4), s4.rip == pc(z, 0x15),
        goesa(z, s, s4, seq![lp(z.at, 0x0), lp(z.at, 0x3), lp(z.at, 0x7), lp(z.at, 0x11)], 4),
        s4 == (MState { rip: s4.rip, flags: s4.flags, gpr: s4.gpr, ..s }),
        s4.gpr == s.gpr.update(0, s.gpr[7]).update(6, fill((s.gpr[6] % 0x100) as nat, 8) as u64).update(1, 0x0101010101010101),
        fill((s.gpr[6] % 0x100) as nat, 8) <= u64::MAX,
{
    hide(dec0);
    hide(code_in);
    hide(set_code);
    hide(fill);
    room(z, s);
    set_len();
    let x = (s.gpr[6] % 0x100) as nat;
    lemma_fill8(x);
    set_dec(0x0);
    set_dec(0x3);
    set_dec(0x7);
    set_dec(0x11);
    assert(pc(z, 0) == z.at);
    let s1 = h_mov(z, s, 0x0, 3, Gpr::Rax, rg(Gpr::Rdi));
    let s2 = h_zxb(z, s1, 0x3, 4, set_i(0x3).0, Gpr::Rsi, Gpr::Rsi);
    let s3 = h_mov(z, s2, 0x7, 10, Gpr::Rcx, Opnd::Imm(0x0101010101010101));
    assert(x * 0x0101_0101_0101_0101 < 0x1_0000_0000_0000_0000);
    let s4 = h_imul(z, s3, 0x11, 4, Gpr::Rsi, Gpr::Rcx);
    let (p0, p1, p2, p3) = (seq![lp(z.at, 0x0)], seq![lp(z.at, 0x3)], seq![lp(z.at, 0x7)], seq![lp(z.at, 0x11)]);
    then(z, s, s1, s2, p0, 1, p1);
    then(z, s, s2, s3, p0 + p1, 2, p2);
    then(z, s, s3, s4, p0 + p1 + p2, 3, p3);
    assert(p0 + p1 + p2 + p3 =~= seq![lp(z.at, 0x0), lp(z.at, 0x3), lp(z.at, 0x7), lp(z.at, 0x11)]);
    assert(s4.gpr =~= s.gpr.update(0, s.gpr[7]).update(6, fill(x, 8) as u64).update(1, 0x0101010101010101));
    s4
}

/// The leaks of the five parts.
#[verifier::spinoff_prover]
proof fn set_trace(z: Fix, s: MState, a: MState, b: MState, c: MState, t: MState, m8: nat, m1: nat)
    requires
        ({
            let (d, n) = (s.gpr[7], s.gpr[2]);
            &&& goesa(z, s, a, seq![lp(z.at, 0x0), lp(z.at, 0x3), lp(z.at, 0x7), lp(z.at, 0x11)], 4) && goesa(z, a, b, set8(z.at, d, n), m8)
            &&& goesa(z, b, c, set1(z.at, wrap(d + 8 * (n / 8)), n % 8), m1) && goesa(z, c, t, seq![lp(z.at, 0x3a), Leak::Vt(seq![]), Leak::Rd(s.gpr[4], 8)], 1)
        }),
    ensures goesa(z, s, t, set_leak(z.at, s.gpr[4], s.gpr[7], s.gpr[2]), (4 + m8 + m1 + 1) as nat),
{
    let (d, n) = (s.gpr[7], s.gpr[2]);
    let t0 = seq![lp(z.at, 0x0), lp(z.at, 0x3), lp(z.at, 0x7), lp(z.at, 0x11)];
    let t8 = set8(z.at, d, n);
    let t1 = set1(z.at, wrap(d + 8 * (n / 8)), n % 8);
    lemma_goesa_trans(z, s, a, b, t0, 4, t8, m8);
    lemma_goesa_trans(z, s, b, c, t0 + t8, 4 + m8, t1, m1);
    lemma_goesa_trans(z, s, c, t, t0 + t8 + t1, 4 + m8 + m1, seq![lp(z.at, 0x3a), Leak::Vt(seq![]), Leak::Rd(s.gpr[4], 8)], 1);
}

/// `[d, d + n)` holds the byte, and the return address is outside of it.
#[verifier::spinoff_prover]
proof fn set_mem(s: MState, a: MState, b: MState, c: MState, x: nat)
    requires
        mem_pre(MemFn::Memset, s), a.mem == s.mem,
        ({
            let (d, n) = (s.gpr[7], s.gpr[2]);
            &&& filled(a, b, d, (8 * (n / 8)) as nat, x, wrap(d + 8 * (n / 8)), n % 8)
            &&& filled(b, c, wrap(d + 8 * (n / 8)), (n % 8) as nat, x, wrap(wrap(d + 8 * (n / 8)) + n % 8), 0)
        }),
    ensures
        forall|w: u64| #[trigger] c.mem[w] == if s.gpr[7] <= w < s.gpr[7] + s.gpr[2] { x as u8 } else { s.mem[w] },
        le_bytes(c.mem, s.gpr[4], 8) == le_bytes(s.mem, s.gpr[4], 8),
{
    hide(le_bytes);
    hide(writable);
    let (d, n, sp) = (s.gpr[7], s.gpr[2], s.gpr[4]);
    let k = (8 * (n / 8)) as nat;
    assert forall|w: u64| #[trigger] c.mem[w] == if d <= w < d + n { x as u8 } else { s.mem[w] } by { assert(b.mem[w] == if d <= w < d + k { x as u8 } else { a.mem[w] }); }
    assert forall|j: int| 0 <= j < 8 implies c.mem[#[trigger] wrap(sp + j)] == s.mem[wrap(sp + j)] by { assert(!within(wrap(sp + j) as int, d, n)); }
    lemma_le_frame(c.mem, s.mem, sp, 8);
}

/// What the parts leave is what `memset` promises.
#[verifier::spinoff_prover]
proof fn set_post(s: MState, a: MState, b: MState, c: MState, t: MState)
    requires
        ({
            let (d, n, x) = (s.gpr[7], s.gpr[2], (s.gpr[6] % 0x100) as nat);
            &&& state_ok(s) && !s.df && a == (MState { rip: a.rip, flags: a.flags, gpr: a.gpr, ..s })
            &&& a.gpr == s.gpr.update(0, d).update(6, fill(x, 8) as u64).update(1, 0x0101010101010101)
            &&& filled(a, b, d, (8 * (n / 8)) as nat, x, wrap(d + 8 * (n / 8)), n % 8)
            &&& filled(b, c, wrap(d + 8 * (n / 8)), (n % 8) as nat, x, wrap(wrap(d + 8 * (n / 8)) + n % 8), 0)
            &&& t == after_ret(c) && le_bytes(c.mem, s.gpr[4], 8) == le_bytes(s.mem, s.gpr[4], 8)
            &&& forall|w: u64| #[trigger] c.mem[w] == if d <= w < d + n { x as u8 } else { s.mem[w] }
        }),
    ensures state_ok(t), mem_post(MemFn::Memset, s, t),
{
    hide(le_bytes);
    hide(fill);
    crate::xops::lemma_le_bound(s.mem, s.gpr[4], 8);
    assert(vstd::arithmetic::power2::pow2(64) == 0x1_0000_0000_0000_0000) by { vstd::arithmetic::power2::lemma2_to64(); }
    assert forall|w: u64| #[trigger] t.mem[w] == mem_byte(MemFn::Memset, s, w) by {}
}

/// `memset`, from its entry to its return.
pub proof fn lemma_set(z: Fix, s: MState) -> (r: (nat, MState))
    requires
        inside(z, s), z.bs == set_code(), s.rip == z.at, mem_pre(MemFn::Memset, s),
    ensures
        goesa(z, s, r.1, set_leak(z.at, s.gpr[4], s.gpr[7], s.gpr[2]), r.0),
        state_ok(r.1),
        mem_post(MemFn::Memset, s, r.1),
{
    hide(dec0);
    hide(code_in);
    hide(set_code);
    hide(writable);
    hide(mapped);
    hide(le_bytes);
    set_len();
    let (d, q, n, sp) = (s.gpr[7], s.gpr[6], s.gpr[2], s.gpr[4]);
    let x = (q % 0x100) as nat;
    let a = set_entry(z, s);
    assert(writable(a, d, n as nat) && mapped(a, d, n as nat)) by { reveal(writable); reveal(mapped); }
    let (m8, b) = loop8(z, a, x);
    let k = (8 * (n / 8)) as nat;
    lemma_sub_range(a, d, n as nat, k, (n % 8) as nat);
    assert(loop_ok(z, b, x)) by { reveal(writable); reveal(mapped); }
    let (m1, c) = loop1(z, b, x);
    set_mem(s, a, b, c, x);
    assert(mapped(c, sp, 8)) by { reveal(mapped); }
    set_dec(0x3a);
    let t = h_ret(z, c, 0x3a);
    set_trace(z, s, a, b, c, t, m8, m1);
    set_post(s, a, b, c, t);
    ((4 + m8 + m1 + 1) as nat, t)
}

} // verus!
