//! `bcmp` proved on its own bytes (`mem_code::cmp_code`, docs/x86/design.md §6 D7): its trace and `mem::mem_post`.
//! The steps it shares with `memset` are in `mem_set`. Proofs, and the trace spec.
#[cfg(verus_keep_ghost)]
use crate::abi::sysv_ret;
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
#[cfg(verus_keep_ghost)]
use crate::mem_set::*;
use crate::state::*;
use crate::step::*;
use vstd::prelude::*;

verus! {

// ---- the instructions only `bcmp` has ----

/// XOR eax, eax.
#[verifier::spinoff_prover]
proof fn h_zero(z: Fix, s: MState, o: int, l: nat) -> (s2: MState)
    requires at_op(z, s, o, Instr::Alu { op: Alu::Xor, w: Width::W4, dst: rg(Gpr::Rax), src: rg(Gpr::Rax) }, l),
    ensures
        inside(z, s2), goes(z, s, s2, seq![lp(z.at, o)], 1),
        s2 == (MState { rip: pc(z, o + l), flags: s2.flags, gpr: s.gpr.update(0, 0), ..s }),
{
    hide(dec0);
    hide(code_in);
    hide(step_instr);
    room(z, s);
    f_zero(z.ctx.fs, s, l);
    let s2 = put_r(s, l, Gpr::Rax, 0, flags_logic(Width::W4, 0));
    lemma_one(z, s, o, Instr::Alu { op: Alu::Xor, w: Width::W4, dst: rg(Gpr::Rax), src: rg(Gpr::Rax) }, l, s2, pc1(s));
    s2
}

/// MOV r64, [q].
#[verifier::spinoff_prover]
proof fn h_ld8(z: Fix, s: MState, o: int, l: nat, r: Gpr, q: Gpr) -> (s2: MState)
    requires
        at_op(z, s, o, Instr::Mov { w: Width::W8, dst: rg(r), src: md(q) }, l), r != Gpr::Rsp, mapped(s, gv(s, q), 8),
    ensures
        inside(z, s2), goes(z, s, s2, seq![lp(z.at, o), Leak::Rd(gv(s, q), 8)], 1),
        s2 == (MState { rip: pc(z, o + l), gpr: s.gpr.update(gpr_index(r) as int, le_bytes(s.mem, gv(s, q), 8) as u64), ..s }),
{
    hide(dec0);
    hide(code_in);
    hide(step_instr);
    hide(mapped);
    hide(le_bytes);
    room(z, s);
    f_ld8(z.ctx.fs, s, r, q, l);
    let s2 = put_r(s, l, r, le_bytes(s.mem, gv(s, q), 8) as u64, s.flags);
    let ev = pc1(s) + seq![Leak::Rd(gv(s, q), 8)];
    lemma_one(z, s, o, Instr::Mov { w: Width::W8, dst: rg(r), src: md(q) }, l, s2, ev);
    assert(ev =~= seq![lp(z.at, o), Leak::Rd(gv(s, q), 8)]);
    s2
}

/// MOVZX r32, byte [q].
#[verifier::spinoff_prover]
proof fn h_ldb(z: Fix, s: MState, o: int, l: nat, r: Gpr, q: Gpr) -> (s2: MState)
    requires
        at_op(z, s, o, Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: r, src: md(q) }, l), r != Gpr::Rsp,
        mapped(s, gv(s, q), 1),
    ensures
        inside(z, s2), goes(z, s, s2, seq![lp(z.at, o), Leak::Rd(gv(s, q), 1)], 1),
        s2 == (MState { rip: pc(z, o + l), gpr: s.gpr.update(gpr_index(r) as int, s.mem[gv(s, q)] as u64), ..s }),
{
    hide(dec0);
    hide(code_in);
    hide(step_instr);
    hide(mapped);
    room(z, s);
    f_ldb(z.ctx.fs, s, r, q, l);
    let s2 = put_r(s, l, r, s.mem[gv(s, q)] as u64, s.flags);
    let ev = pc1(s) + seq![Leak::Rd(gv(s, q), 1)];
    lemma_one(z, s, o, Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: r, src: md(q) }, l, s2, ev);
    assert(ev =~= seq![lp(z.at, o), Leak::Rd(gv(s, q), 1)]);
    s2
}

/// XOR r64, [q].
#[verifier::spinoff_prover]
proof fn h_xorm(z: Fix, s: MState, o: int, l: nat, r: Gpr, q: Gpr) -> (s2: MState)
    requires at_op(z, s, o, alu(Alu::Xor, rg(r), md(q)), l), r != Gpr::Rsp, mapped(s, gv(s, q), 8),
    ensures
        inside(z, s2), goes(z, s, s2, seq![lp(z.at, o), Leak::Rd(gv(s, q), 8)], 1),
        s2 == (MState { rip: pc(z, o + l), flags: s2.flags,
            gpr: s.gpr.update(gpr_index(r) as int, gv(s, r) ^ (le_bytes(s.mem, gv(s, q), 8) as u64)), ..s }),
{
    hide(dec0);
    hide(code_in);
    hide(step_instr);
    hide(mapped);
    hide(le_bytes);
    room(z, s);
    f_xorm(z.ctx.fs, s, r, q, l);
    let v = gv(s, r) ^ (le_bytes(s.mem, gv(s, q), 8) as u64);
    let s2 = put_r(s, l, r, v, flags_logic(Width::W8, v));
    let ev = pc1(s) + seq![Leak::Rd(gv(s, q), 8)];
    lemma_one(z, s, o, alu(Alu::Xor, rg(r), md(q)), l, s2, ev);
    assert(ev =~= seq![lp(z.at, o), Leak::Rd(gv(s, q), 8)]);
    s2
}

/// SETNE al.
#[verifier::spinoff_prover]
proof fn h_setne(z: Fix, s: MState, o: int, l: nat, b: bool) -> (s2: MState)
    requires at_op(z, s, o, Instr::Setcc { c: Cond::Ne, dst: rg(Gpr::Rax) }, l), cond(Cond::Ne, s.flags) == Some(b),
    ensures
        inside(z, s2), goes(z, s, s2, seq![lp(z.at, o)], 1),
        s2 == (MState { rip: pc(z, o + l), gpr: s.gpr.update(0, merge_gpr(s.gpr[0], Width::W1, if b { 1u64 } else { 0u64 })), ..s }),
{
    hide(dec0);
    hide(code_in);
    hide(step_instr);
    hide(cond);
    room(z, s);
    f_setcc(z.ctx.fs, s, Cond::Ne, l, b);
    let s2 = put_r(s, l, Gpr::Rax, merge_gpr(s.gpr[0], Width::W1, if b { 1 } else { 0 }), s.flags);
    lemma_one(z, s, o, Instr::Setcc { c: Cond::Ne, dst: rg(Gpr::Rax) }, l, s2, pc1(s));
    s2
}

// ---- equal ranges ----

/// The `n` bytes at `d` and at `q` are the same.
pub open spec fn same(m: Map<u64, u8>, d: u64, q: u64, n: int) -> bool {
    forall|k: int| 0 <= k < n ==> #[trigger] m[(d + k) as u64] == m[(q + k) as u64]
}

/// The first `a` bytes, then the next `b`.
proof fn lemma_same_split(m: Map<u64, u8>, d: u64, q: u64, a: int, b: int)
    requires 0 <= a, 0 <= b, d + a <= u64::MAX, q + a <= u64::MAX,
    ensures same(m, d, q, a + b) == (same(m, d, q, a) && same(m, (d + a) as u64, (q + a) as u64, b)),
{
    let (d2, q2) = ((d + a) as u64, (q + a) as u64);
    if same(m, d, q, a + b) {
        assert forall|k: int| 0 <= k < b implies #[trigger] m[(d2 + k) as u64] == m[(q2 + k) as u64] by {
            assert(m[(d + (a + k)) as u64] == m[(q + (a + k)) as u64]);
        }
    }
    if same(m, d, q, a) && same(m, d2, q2, b) {
        assert forall|k: int| 0 <= k < a + b implies #[trigger] m[(d + k) as u64] == m[(q + k) as u64] by {
            if k >= a {
                assert(m[(d2 + (k - a)) as u64] == m[(q2 + (k - a)) as u64]);
            }
        }
    }
}

/// Two little-endian numbers of `n` bytes are equal exactly when their bytes are.
proof fn lemma_le_eq(m: Map<u64, u8>, a: u64, b: u64, n: nat)
    requires a + n <= u64::MAX, b + n <= u64::MAX,
    ensures (le_bytes(m, a, n) == le_bytes(m, b, n)) == same(m, a, b, n as int),
    decreases n,
{
    if n > 0 {
        let (a1, b1) = ((a + 1) as u64, (b + 1) as u64);
        assert(wrap(a + 1) == a1 && wrap(b + 1) == b1);
        lemma_le_eq(m, a1, b1, (n - 1) as nat);
        lemma_same_split(m, a, b, 1, n - 1);
        assert(same(m, a, b, 1) == (m[a] == m[b])) by {
            if same(m, a, b, 1) {
                assert(m[(a + 0) as u64] == m[(b + 0) as u64]);
            }
        }
        let (x, y) = (le_bytes(m, a1, (n - 1) as nat), le_bytes(m, b1, (n - 1) as nat));
        assert(le_bytes(m, a, n) == m[a] + 0x100 * x);
        assert(le_bytes(m, b, n) == m[b] + 0x100 * y);
    }
}

/// ORing in the XOR of two words leaves zero exactly when both were nothing new.
proof fn lemma_acc(acc: u64, x: u64, y: u64)
    ensures (acc | (x ^ y) == 0) == (acc == 0 && x == y),
{
    assert((acc | (x ^ y) == 0) == (acc == 0 && x == y)) by (bit_vector);
}

// ---- the trace ----

/// The 8-byte loop from offset 0x2: `n` bytes left at `d` and `q`.
pub open spec fn cmp8(at: u64, d: u64, q: u64, n: u64) -> Seq<Leak>
    decreases n,
{
    if n < 8 {
        seq![lp(at, 0x2), lp(at, 0x6), taken(true)]
    } else {
        seq![lp(at, 0x2), lp(at, 0x6), taken(false), lp(at, 0x8), Leak::Rd(q, 8), lp(at, 0xb), Leak::Rd(d, 8), lp(at, 0xe),
            lp(at, 0x11), lp(at, 0x15), lp(at, 0x19), lp(at, 0x1d), Leak::Vt(seq![])]
            + cmp8(at, (d + 8) as u64, (q + 8) as u64, (n - 8) as u64)
    }
}

/// The byte loop from offset 0x1f.
pub open spec fn cmp1(at: u64, d: u64, q: u64, n: u64) -> Seq<Leak>
    decreases n,
{
    if n == 0 {
        seq![lp(at, 0x1f), lp(at, 0x22), taken(true)]
    } else {
        seq![lp(at, 0x1f), lp(at, 0x22), taken(false), lp(at, 0x24), Leak::Rd(q, 1), lp(at, 0x27), Leak::Rd(d, 1), lp(at, 0x2b),
            lp(at, 0x2e), lp(at, 0x31), lp(at, 0x35), lp(at, 0x39), lp(at, 0x3d), Leak::Vt(seq![])]
            + cmp1(at, (d + 1) as u64, (q + 1) as u64, (n - 1) as u64)
    }
}

/// `bcmp`'s whole trace: the addresses and the length, nothing of the bytes compared.
pub open spec fn cmp_leak(at: u64, rsp: u64, d: u64, q: u64, n: u64) -> Seq<Leak> {
    seq![lp(at, 0x0)] + cmp8(at, d, q, n) + cmp1(at, (d + 8 * (n / 8)) as u64, (q + 8 * (n / 8)) as u64, n % 8)
        + seq![lp(at, 0x3f), lp(at, 0x42), lp(at, 0x45), lp(at, 0x48), Leak::Vt(seq![]), Leak::Rd(rsp, 8)]
}

// ---- the loops ----

/// What a loop leaves alone.
pub open spec fn kept(s: MState, s2: MState) -> bool {
    &&& s2.mem == s.mem && s2.wr == s.wr && s2.df == s.df && s2.xmm == s.xmm
    &&& s2.gpr.len() == s.gpr.len()
    &&& s2.gpr[3] == s.gpr[3] && s2.gpr[4] == s.gpr[4] && s2.gpr[5] == s.gpr[5]
    &&& forall|i: int| 12 <= i < 16 ==> #[trigger] s2.gpr[i] == s.gpr[i]
}

/// What both loops ask: both ranges left are mapped.
pub open spec fn cloop_ok(z: Fix, s: MState) -> bool {
    &&& inside(z, s)
    &&& z.bs == cmp_code()
    &&& s.gpr[7] + s.gpr[2] <= u64::MAX && s.gpr[6] + s.gpr[2] <= u64::MAX
    &&& mapped(s, s.gpr[7], s.gpr[2] as nat) && mapped(s, s.gpr[6], s.gpr[2] as nat)
}

/// The pointers moved on by `k`, the length down by `k`.
pub open spec fn moved(s: MState, s2: MState, k: int) -> bool {
    &&& s2.gpr[7] == s.gpr[7] + k && s2.gpr[6] == s.gpr[6] + k && s2.gpr[2] == s.gpr[2] - k
}

/// rax is zero after exactly when it was before and the `k` bytes compared are the same.
pub open spec fn accum(s: MState, s2: MState, k: int) -> bool {
    (s2.gpr[0] == 0) == (s.gpr[0] == 0 && same(s.mem, s.gpr[7], s.gpr[6], k))
}

/// Every offset used has 15 bytes after it.
proof fn cmp_len()
    ensures cmp_code().len() == 88,
{
}

/// The CMP and JB at the head of the 8-byte loop.
proof fn cmp8_head(z: Fix, s: MState) -> (s2: MState)
    requires inside(z, s), z.bs == cmp_code(), s.rip == pc(z, 0x2),
    ensures
        inside(z, s2),
        goes(z, s, s2, seq![lp(z.at, 0x2), lp(z.at, 0x6), taken(s.gpr[2] < 8)], 2),
        s2 == (MState { rip: pc(z, if s.gpr[2] < 8 { 0x1fint } else { 0x8 }), flags: s2.flags, ..s }),
{
    hide(dec0);
    hide(code_in);
    hide(cmp_code);
    hide(cond);
    cmp_len();
    cmp_dec(0x2);
    cmp_dec(0x6);
    let s1 = h_cmp(z, s, 0x2, 4, Gpr::Rdx, Opnd::Imm(0x8));
    let s2 = h_jcc(z, s1, 0x6, 2, Cond::B, 0x17, 0x1f, s.gpr[2] < 8);
    lemma_goes_trans(z, s, s1, s2, seq![lp(z.at, 0x2)], 1, seq![lp(z.at, 0x6), taken(s.gpr[2] < 8)], 1);
    assert(seq![lp(z.at, 0x2)] + seq![lp(z.at, 0x6), taken(s.gpr[2] < 8)] =~= seq![lp(z.at, 0x2), lp(z.at, 0x6), taken(s.gpr[2] < 8)]);
    s2
}

/// The two loads and the OR of one turn of the 8-byte loop.
proof fn cmp8_data(z: Fix, s: MState) -> (s3: MState)
    requires cloop_ok(z, s), s.rip == pc(z, 0x8), s.gpr[2] >= 8,
    ensures
        inside(z, s3), s3.rip == pc(z, 0x11),
        goes(z, s, s3, seq![lp(z.at, 0x8), Leak::Rd(s.gpr[6], 8), lp(z.at, 0xb), Leak::Rd(s.gpr[7], 8), lp(z.at, 0xe)], 3),
        kept(s, s3), moved(s, s3, 0), accum(s, s3, 8),
{
    hide(dec0);
    hide(code_in);
    hide(cmp_code);
    hide(mapped);
    hide(le_bytes);
    cmp_len();
    let (d, q, n) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    lemma_sub_range(s, d, n as nat, 0, 8);
    lemma_sub_range(s, q, n as nat, 0, 8);
    cmp_dec(0x8);
    cmp_dec(0xb);
    cmp_dec(0xe);
    let s1 = h_ld8(z, s, 0x8, 3, Gpr::Rcx, Gpr::Rsi);
    assert(mapped(s1, d, 8)) by { reveal(mapped); }
    let s2 = h_xorm(z, s1, 0xb, 3, Gpr::Rcx, Gpr::Rdi);
    let s3 = h_bin(z, s2, 0xe, 3, Alu::Or, Gpr::Rax, rg(Gpr::Rcx));
    let lq = le_bytes(s.mem, q, 8);
    let ld = le_bytes(s.mem, d, 8);
    f_vals(s.gpr[0], (lq as u64) ^ (ld as u64));
    crate::xops::lemma_le_bound(s.mem, q, 8);
    crate::xops::lemma_le_bound(s.mem, d, 8);
    assert(vstd::arithmetic::power2::pow2(64) == 0x1_0000_0000_0000_0000) by { vstd::arithmetic::power2::lemma2_to64(); }
    lemma_le_eq(s.mem, d, q, 8);
    lemma_acc(s.gpr[0], lq as u64, ld as u64);
    assert(s3.gpr[0] == s.gpr[0] | ((lq as u64) ^ (ld as u64)));
    let t1 = seq![lp(z.at, 0x8), Leak::Rd(q, 8)];
    then(z, s, s1, s2, t1, 1, seq![lp(z.at, 0xb), Leak::Rd(d, 8)]);
    then(z, s, s2, s3, t1 + seq![lp(z.at, 0xb), Leak::Rd(d, 8)], 2, seq![lp(z.at, 0xe)]);
    assert(t1 + seq![lp(z.at, 0xb), Leak::Rd(d, 8)] + seq![lp(z.at, 0xe)]
        =~= seq![lp(z.at, 0x8), Leak::Rd(q, 8), lp(z.at, 0xb), Leak::Rd(d, 8), lp(z.at, 0xe)]);
    s3
}

/// The pointer updates and the jump back of the 8-byte loop.
proof fn cmp8_step(z: Fix, s: MState) -> (s4: MState)
    requires
        inside(z, s), z.bs == cmp_code(), s.rip == pc(z, 0x11), s.gpr[2] >= 8,
        s.gpr[7] + s.gpr[2] <= u64::MAX, s.gpr[6] + s.gpr[2] <= u64::MAX,
    ensures
        inside(z, s4), s4.rip == pc(z, 0x2),
        goes(z, s, s4, seq![lp(z.at, 0x11), lp(z.at, 0x15), lp(z.at, 0x19), lp(z.at, 0x1d), Leak::Vt(seq![])], 4),
        kept(s, s4), moved(s, s4, 8), s4.gpr[0] == s.gpr[0],
{
    hide(dec0);
    hide(code_in);
    hide(cmp_code);
    hide(alu_val);
    cmp_len();
    cmp_dec(0x11);
    cmp_dec(0x15);
    cmp_dec(0x19);
    cmp_dec(0x1d);
    let s1 = h_bin(z, s, 0x11, 4, Alu::Add, Gpr::Rsi, Opnd::Imm(0x8));
    f_vals(s.gpr[6], 8);
    let s2 = h_bin(z, s1, 0x15, 4, Alu::Add, Gpr::Rdi, Opnd::Imm(0x8));
    f_vals(s.gpr[7], 8);
    let s3 = h_bin(z, s2, 0x19, 4, Alu::Sub, Gpr::Rdx, Opnd::Imm(0x8));
    f_vals(s.gpr[2], 8);
    let s4 = h_jmp(z, s3, 0x1d, 2, 0xffffffffffffffe3, 0x2);
    let t1 = seq![lp(z.at, 0x11)];
    then(z, s, s1, s2, t1, 1, seq![lp(z.at, 0x15)]);
    then(z, s, s2, s3, t1 + seq![lp(z.at, 0x15)], 2, seq![lp(z.at, 0x19)]);
    then(z, s, s3, s4, t1 + seq![lp(z.at, 0x15)] + seq![lp(z.at, 0x19)], 3, seq![lp(z.at, 0x1d), Leak::Vt(seq![])]);
    assert(t1 + seq![lp(z.at, 0x15)] + seq![lp(z.at, 0x19)] + seq![lp(z.at, 0x1d), Leak::Vt(seq![])]
        =~= seq![lp(z.at, 0x11), lp(z.at, 0x15), lp(z.at, 0x19), lp(z.at, 0x1d), Leak::Vt(seq![])]);
    s4
}

/// The trace of one turn of the 8-byte loop.
spec fn turn8(at: u64, d: u64, q: u64) -> Seq<Leak> {
    seq![lp(at, 0x2), lp(at, 0x6), taken(false), lp(at, 0x8), Leak::Rd(q, 8), lp(at, 0xb), Leak::Rd(d, 8), lp(at, 0xe),
        lp(at, 0x11), lp(at, 0x15), lp(at, 0x19), lp(at, 0x1d), Leak::Vt(seq![])]
}

/// One turn of the 8-byte loop.
#[verifier::spinoff_prover]
proof fn cmp8_turn(z: Fix, s: MState) -> (b: MState)
    requires cloop_ok(z, s), s.rip == pc(z, 0x2), s.gpr[2] >= 8,
    ensures
        cloop_ok(z, b), b.rip == pc(z, 0x2), goes(z, s, b, turn8(z.at, s.gpr[7], s.gpr[6]), 9),
        kept(s, b), moved(s, b, 8), accum(s, b, 8),
{
    hide(cmp_code);
    hide(same);
    let (d, q, n) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    let h = cmp8_head(z, s);
    assert(cloop_ok(z, h)) by { reveal(mapped); }
    let a = cmp8_data(z, h);
    let b = cmp8_step(z, a);
    let th = seq![lp(z.at, 0x2), lp(z.at, 0x6), taken(false)];
    let ta = seq![lp(z.at, 0x8), Leak::Rd(q, 8), lp(z.at, 0xb), Leak::Rd(d, 8), lp(z.at, 0xe)];
    let tb = seq![lp(z.at, 0x11), lp(z.at, 0x15), lp(z.at, 0x19), lp(z.at, 0x1d), Leak::Vt(seq![])];
    lemma_sub_range(s, d, n as nat, 8, (n - 8) as nat);
    lemma_sub_range(s, q, n as nat, 8, (n - 8) as nat);
    assert(cloop_ok(z, b)) by { reveal(mapped); }
    lemma_goes_trans(z, s, h, a, th, 2, ta, 3);
    lemma_goes_trans(z, s, a, b, th + ta, 5, tb, 4);
    assert(th + ta + tb =~= turn8(z.at, d, q));
    b
}

/// The 8-byte loop: it compares `8 * (n / 8)` bytes and leaves at 0x1f.
#[verifier::spinoff_prover]
proof fn loop8(z: Fix, s: MState) -> (r: (nat, MState))
    requires cloop_ok(z, s), s.rip == pc(z, 0x2),
    ensures
        goes(z, s, r.1, cmp8(z.at, s.gpr[7], s.gpr[6], s.gpr[2]), r.0),
        inside(z, r.1), r.1.rip == pc(z, 0x1f),
        kept(s, r.1), moved(s, r.1, 8 * (s.gpr[2] / 8)), accum(s, r.1, 8 * (s.gpr[2] / 8)),
    decreases s.gpr[2],
{
    hide(cmp_code);
    hide(mapped);
    let (d, q, n) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    if n < 8 {
        (2, cmp8_head(z, s))
    } else {
        let b = cmp8_turn(z, s);
        let (d1, q1, n1) = ((d + 8) as u64, (q + 8) as u64, (n - 8) as u64);
        let (m, e) = loop8(z, b);
        lemma_goes_trans(z, s, b, e, turn8(z.at, d, q), 9, cmp8(z.at, d1, q1, n1), m);
        assert(turn8(z.at, d, q) + cmp8(z.at, d1, q1, n1) =~= cmp8(z.at, d, q, n));
        lemma_same_split(s.mem, d, q, 8, 8 * (n1 / 8));
        ((9 + m) as nat, e)
    }
}

/// The TEST and JE at the head of the byte loop.
proof fn cmp1_head(z: Fix, s: MState) -> (s2: MState)
    requires inside(z, s), z.bs == cmp_code(), s.rip == pc(z, 0x1f),
    ensures
        inside(z, s2),
        goes(z, s, s2, seq![lp(z.at, 0x1f), lp(z.at, 0x22), taken(s.gpr[2] == 0)], 2),
        s2 == (MState { rip: pc(z, if s.gpr[2] == 0 { 0x3fint } else { 0x24 }), flags: s2.flags, ..s }),
{
    hide(dec0);
    hide(code_in);
    hide(cmp_code);
    hide(cond);
    cmp_len();
    cmp_dec(0x1f);
    cmp_dec(0x22);
    let s1 = h_test(z, s, 0x1f, 3, Gpr::Rdx);
    let s2 = h_jcc(z, s1, 0x22, 2, Cond::E, 0x1b, 0x3f, s.gpr[2] == 0);
    lemma_goes_trans(z, s, s1, s2, seq![lp(z.at, 0x1f)], 1, seq![lp(z.at, 0x22), taken(s.gpr[2] == 0)], 1);
    assert(seq![lp(z.at, 0x1f)] + seq![lp(z.at, 0x22), taken(s.gpr[2] == 0)] =~= seq![lp(z.at, 0x1f), lp(z.at, 0x22), taken(s.gpr[2] == 0)]);
    s2
}

/// The two byte loads, the XOR and the OR of one turn of the byte loop.
proof fn cmp1_data(z: Fix, s: MState) -> (s4: MState)
    requires cloop_ok(z, s), s.rip == pc(z, 0x24), s.gpr[2] >= 1,
    ensures
        inside(z, s4), s4.rip == pc(z, 0x31),
        goes(z, s, s4, seq![lp(z.at, 0x24), Leak::Rd(s.gpr[6], 1), lp(z.at, 0x27), Leak::Rd(s.gpr[7], 1), lp(z.at, 0x2b),
            lp(z.at, 0x2e)], 4),
        kept(s, s4), moved(s, s4, 0), accum(s, s4, 1),
{
    hide(dec0);
    hide(code_in);
    hide(cmp_code);
    hide(mapped);
    hide(alu_val);
    cmp_len();
    let (d, q, n) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    lemma_sub_range(s, d, n as nat, 0, 1);
    lemma_sub_range(s, q, n as nat, 0, 1);
    cmp_dec(0x24);
    cmp_dec(0x27);
    cmp_dec(0x2b);
    cmp_dec(0x2e);
    let s1 = h_ldb(z, s, 0x24, 3, Gpr::Rcx, Gpr::Rsi);
    assert(mapped(s1, d, 1)) by { reveal(mapped); }
    let s2 = h_ldb(z, s1, 0x27, 4, Gpr::R8, Gpr::Rdi);
    let s3 = h_bin(z, s2, 0x2b, 3, Alu::Xor, Gpr::Rcx, rg(Gpr::R8));
    let (bq, bd) = (s.mem[q] as u64, s.mem[d] as u64);
    f_vals(bq, bd);
    let s4 = h_bin(z, s3, 0x2e, 3, Alu::Or, Gpr::Rax, rg(Gpr::Rcx));
    f_vals(s.gpr[0], bq ^ bd);
    lemma_acc(s.gpr[0], bq, bd);
    assert(s4.gpr[0] == s.gpr[0] | (bq ^ bd));
    assert(same(s.mem, d, q, 1) == (s.mem[d] == s.mem[q])) by {
        assert((d + 0) as u64 == d && (q + 0) as u64 == q);
        if same(s.mem, d, q, 1) {
            assert(s.mem[(d + 0) as u64] == s.mem[(q + 0) as u64]);
        }
    }
    let t1 = seq![lp(z.at, 0x24), Leak::Rd(q, 1)];
    let t2 = seq![lp(z.at, 0x27), Leak::Rd(d, 1)];
    then(z, s, s1, s2, t1, 1, t2);
    then(z, s, s2, s3, t1 + t2, 2, seq![lp(z.at, 0x2b)]);
    then(z, s, s3, s4, t1 + t2 + seq![lp(z.at, 0x2b)], 3, seq![lp(z.at, 0x2e)]);
    assert(t1 + t2 + seq![lp(z.at, 0x2b)] + seq![lp(z.at, 0x2e)]
        =~= seq![lp(z.at, 0x24), Leak::Rd(q, 1), lp(z.at, 0x27), Leak::Rd(d, 1), lp(z.at, 0x2b), lp(z.at, 0x2e)]);
    s4
}

/// The pointer updates and the jump back of the byte loop.
proof fn cmp1_step(z: Fix, s: MState) -> (s4: MState)
    requires
        inside(z, s), z.bs == cmp_code(), s.rip == pc(z, 0x31), s.gpr[2] >= 1,
        s.gpr[7] + s.gpr[2] <= u64::MAX, s.gpr[6] + s.gpr[2] <= u64::MAX,
    ensures
        inside(z, s4), s4.rip == pc(z, 0x1f),
        goes(z, s, s4, seq![lp(z.at, 0x31), lp(z.at, 0x35), lp(z.at, 0x39), lp(z.at, 0x3d), Leak::Vt(seq![])], 4),
        kept(s, s4), moved(s, s4, 1), s4.gpr[0] == s.gpr[0],
{
    hide(dec0);
    hide(code_in);
    hide(cmp_code);
    hide(alu_val);
    cmp_len();
    cmp_dec(0x31);
    cmp_dec(0x35);
    cmp_dec(0x39);
    cmp_dec(0x3d);
    let s1 = h_bin(z, s, 0x31, 4, Alu::Add, Gpr::Rsi, Opnd::Imm(0x1));
    f_vals(s.gpr[6], 1);
    let s2 = h_bin(z, s1, 0x35, 4, Alu::Add, Gpr::Rdi, Opnd::Imm(0x1));
    f_vals(s.gpr[7], 1);
    let s3 = h_bin(z, s2, 0x39, 4, Alu::Sub, Gpr::Rdx, Opnd::Imm(0x1));
    f_vals(s.gpr[2], 1);
    let s4 = h_jmp(z, s3, 0x3d, 2, 0xffffffffffffffe0, 0x1f);
    let t1 = seq![lp(z.at, 0x31)];
    then(z, s, s1, s2, t1, 1, seq![lp(z.at, 0x35)]);
    then(z, s, s2, s3, t1 + seq![lp(z.at, 0x35)], 2, seq![lp(z.at, 0x39)]);
    then(z, s, s3, s4, t1 + seq![lp(z.at, 0x35)] + seq![lp(z.at, 0x39)], 3, seq![lp(z.at, 0x3d), Leak::Vt(seq![])]);
    assert(t1 + seq![lp(z.at, 0x35)] + seq![lp(z.at, 0x39)] + seq![lp(z.at, 0x3d), Leak::Vt(seq![])]
        =~= seq![lp(z.at, 0x31), lp(z.at, 0x35), lp(z.at, 0x39), lp(z.at, 0x3d), Leak::Vt(seq![])]);
    s4
}

/// The byte loop: it compares the `n` bytes left and leaves at 0x3f.
proof fn loop1(z: Fix, s: MState) -> (r: (nat, MState))
    requires cloop_ok(z, s), s.rip == pc(z, 0x1f),
    ensures
        goes(z, s, r.1, cmp1(z.at, s.gpr[7], s.gpr[6], s.gpr[2]), r.0),
        inside(z, r.1), r.1.rip == pc(z, 0x3f),
        kept(s, r.1), accum(s, r.1, s.gpr[2] as int),
    decreases s.gpr[2],
{
    hide(code_in);
    hide(cmp_code);
    hide(mapped);
    let (d, q, n) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    let h = cmp1_head(z, s);
    let th = seq![lp(z.at, 0x1f), lp(z.at, 0x22), taken(n == 0)];
    if n == 0 {
        (2, h)
    } else {
        assert(cloop_ok(z, h)) by { reveal(mapped); }
        let a = cmp1_data(z, h);
        let b = cmp1_step(z, a);
        let ta = seq![lp(z.at, 0x24), Leak::Rd(q, 1), lp(z.at, 0x27), Leak::Rd(d, 1), lp(z.at, 0x2b), lp(z.at, 0x2e)];
        let tb = seq![lp(z.at, 0x31), lp(z.at, 0x35), lp(z.at, 0x39), lp(z.at, 0x3d), Leak::Vt(seq![])];
        let (d1, q1, n1) = ((d + 1) as u64, (q + 1) as u64, (n - 1) as u64);
        lemma_sub_range(s, d, n as nat, 1, n1 as nat);
        lemma_sub_range(s, q, n as nat, 1, n1 as nat);
        assert(cloop_ok(z, b)) by { reveal(mapped); }
        let (m, e) = loop1(z, b);
        lemma_goes_trans(z, s, h, a, th, 2, ta, 4);
        lemma_goes_trans(z, s, a, b, th + ta, 6, tb, 4);
        lemma_goes_trans(z, s, b, e, th + ta + tb, 10, cmp1(z.at, d1, q1, n1), m);
        assert(th + ta + tb + cmp1(z.at, d1, q1, n1) =~= cmp1(z.at, d, q, n));
        lemma_same_split(s.mem, d, q, 1, n1 as int);
        ((10 + m) as nat, e)
    }
}

// ---- the routine ----

/// TEST rax, rax; SETNE al; MOVZX eax, al: rax = 0 or 1.
proof fn cmp_result(z: Fix, s: MState) -> (s3: MState)
    requires inside(z, s), z.bs == cmp_code(), s.rip == pc(z, 0x3f),
    ensures
        inside(z, s3), s3.rip == pc(z, 0x48),
        goes(z, s, s3, seq![lp(z.at, 0x3f), lp(z.at, 0x42), lp(z.at, 0x45)], 3),
        kept(s, s3), s3.gpr[0] == if s.gpr[0] == 0 { 0u64 } else { 1u64 },
{
    hide(dec0);
    hide(code_in);
    hide(cmp_code);
    hide(cond);
    cmp_len();
    cmp_dec(0x3f);
    cmp_dec(0x42);
    cmp_dec(0x45);
    let b = s.gpr[0] != 0;
    let v: u64 = if b { 1 } else { 0 };
    let s1 = h_test(z, s, 0x3f, 3, Gpr::Rax);
    let s2 = h_setne(z, s1, 0x42, 3, b);
    let s3 = h_zxb(z, s2, 0x45, 3, cmp_i(0x45).0, Gpr::Rax, Gpr::Rax);
    let a = s.gpr[0];
    let merged = merge_gpr(a, Width::W1, v);
    assert(merged as nat % 0x100 == v) by {
        let high = (a as nat / 0x100) as int;
        assert(a as nat - a as nat % 0x100 == 0x100 * high);
        assert(merged as int == 0x100 * high + v);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(high, v as int, 0x100);
    }
    then(z, s, s1, s2, seq![lp(z.at, 0x3f)], 1, seq![lp(z.at, 0x42)]);
    then(z, s, s2, s3, seq![lp(z.at, 0x3f)] + seq![lp(z.at, 0x42)], 2, seq![lp(z.at, 0x45)]);
    assert(seq![lp(z.at, 0x3f)] + seq![lp(z.at, 0x42)] + seq![lp(z.at, 0x45)] =~= seq![lp(z.at, 0x3f), lp(z.at, 0x42), lp(z.at, 0x45)]);
    s3
}

/// XOR eax, eax, then both loops: rax is zero exactly when the ranges are the same.
proof fn cmp_body(z: Fix, s: MState) -> (r: (nat, MState))
    requires cloop_ok(z, s), s.rip == z.at,
    ensures
        goes(z, s, r.1, seq![lp(z.at, 0x0)] + cmp8(z.at, s.gpr[7], s.gpr[6], s.gpr[2])
            + cmp1(z.at, (s.gpr[7] + 8 * (s.gpr[2] / 8)) as u64, (s.gpr[6] + 8 * (s.gpr[2] / 8)) as u64, s.gpr[2] % 8), r.0),
        inside(z, r.1), r.1.rip == pc(z, 0x3f), kept(s, r.1),
        (r.1.gpr[0] == 0) == same(s.mem, s.gpr[7], s.gpr[6], s.gpr[2] as int),
{
    hide(dec0);
    hide(code_in);
    hide(cmp_code);
    hide(mapped);
    cmp_len();
    room(z, s);
    let (d, q, n) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    cmp_dec(0x0);
    assert(pc(z, 0) == z.at);
    let a = h_zero(z, s, 0x0, 2);
    assert(cloop_ok(z, a)) by { reveal(mapped); }
    let (m8, b) = loop8(z, a);
    let k = 8 * (n / 8);
    lemma_sub_range(s, d, n as nat, k as nat, (n % 8) as nat);
    lemma_sub_range(s, q, n as nat, k as nat, (n % 8) as nat);
    assert(cloop_ok(z, b)) by { reveal(mapped); }
    let (m1, c) = loop1(z, b);
    lemma_same_split(s.mem, d, q, k as int, (n % 8) as int);
    let t8 = cmp8(z.at, d, q, n);
    let t1 = cmp1(z.at, (d + k) as u64, (q + k) as u64, n % 8);
    lemma_goes_trans(z, s, a, b, seq![lp(z.at, 0x0)], 1, t8, m8);
    lemma_goes_trans(z, s, b, c, seq![lp(z.at, 0x0)] + t8, 1 + m8, t1, m1);
    ((1 + m8 + m1) as nat, c)
}

/// `same` on the entry registers, bound as `mem_post` binds them, so that the two quantifiers share their trigger.
spec fn same_in(s: MState) -> bool {
    let (d, q, n) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    forall|k: int| 0 <= k < n ==> #[trigger] s.mem[(d + k) as u64] == s.mem[(q + k) as u64]
}

/// The return from a state with rax = 0 or 1 meets `bcmp`'s result.
proof fn lemma_cmp_post(s: MState, b: MState)
    requires
        mem_pre(MemFn::Bcmp, s), kept(s, b),
        b.gpr[0] == if same(s.mem, s.gpr[7], s.gpr[6], s.gpr[2] as int) { 0u64 } else { 1u64 },
    ensures mem_post(MemFn::Bcmp, s, after_ret(b)),
{
    hide(mapped);
    hide(le_bytes);
    let (d, q, n) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    let sp = s.gpr[4];
    let t = after_ret(b);
    crate::xops::lemma_le_bound(s.mem, sp, 8);
    assert(vstd::arithmetic::power2::pow2(64) == 0x1_0000_0000_0000_0000) by { vstd::arithmetic::power2::lemma2_to64(); }
    assert(sysv_ret(s, t)) by {
        assert forall|j: int| 12 <= j < 16 implies #[trigger] t.gpr[j] == s.gpr[j] by {
            assert(b.gpr[j] == s.gpr[j]);
        }
    }
    assert forall|w: u64| s.mem.dom().contains(w) implies #[trigger] t.mem[w] == mem_byte(MemFn::Bcmp, s, w) by {}
    if same(s.mem, d, q, n as int) {
        assert(t.gpr[0] == 0);
        assert(mem_post(MemFn::Bcmp, s, t));
    } else {
        assert(t.gpr[0] == 1);
        assert(!same_in(s)) by {
            if same_in(s) {
                assert(same(s.mem, d, q, n as int)) by {
                    assert forall|k: int| 0 <= k < n implies #[trigger] s.mem[(d + k) as u64] == s.mem[(q + k) as u64] by {}
                }
            }
        }
        assert(mem_post(MemFn::Bcmp, s, t));
    }
}

/// `bcmp`, from its entry to its return.
pub proof fn lemma_cmp(z: Fix, s: MState) -> (r: (nat, MState))
    requires
        inside(z, s), z.bs == cmp_code(), s.rip == z.at, z.ret == le_bytes(s.mem, s.gpr[4], 8),
        mem_pre(MemFn::Bcmp, s),
    ensures
        goes(z, s, r.1, cmp_leak(z.at, s.gpr[4], s.gpr[7], s.gpr[6], s.gpr[2]), r.0),
        state_ok(r.1),
        mem_post(MemFn::Bcmp, s, r.1),
{
    hide(dec0);
    hide(code_in);
    hide(cmp_code);
    hide(mapped);
    hide(le_bytes);
    cmp_len();
    let (d, q, n, sp) = (s.gpr[7], s.gpr[6], s.gpr[2], s.gpr[4]);
    let (m, a) = cmp_body(z, s);
    let b = cmp_result(z, a);
    assert(mapped(b, sp, 8)) by { reveal(mapped); }
    cmp_dec(0x48);
    let t = h_ret(z, b, 0x48);
    let t0 = seq![lp(z.at, 0x0)] + cmp8(z.at, d, q, n) + cmp1(z.at, (d + 8 * (n / 8)) as u64, (q + 8 * (n / 8)) as u64, n % 8);
    let tm = seq![lp(z.at, 0x3f), lp(z.at, 0x42), lp(z.at, 0x45)];
    let tr = seq![lp(z.at, 0x48), Leak::Vt(seq![]), Leak::Rd(sp, 8)];
    lemma_goes_trans(z, s, a, b, t0, m, tm, 3);
    lemma_goes_trans(z, s, b, t, t0 + tm, m + 3, tr, 1);
    assert(t0 + tm + tr =~= cmp_leak(z.at, sp, d, q, n));
    crate::xops::lemma_le_bound(s.mem, sp, 8);
    assert(vstd::arithmetic::power2::pow2(64) == 0x1_0000_0000_0000_0000) by { vstd::arithmetic::power2::lemma2_to64(); }
    lemma_cmp_post(s, b);
    ((m + 3 + 1) as nat, t)
}

} // verus!
