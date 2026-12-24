//! `memcpy` and `memmove` (`mem_code::cpy_code`) proved on their machine code: the trace, and the memory afterwards.
//! Forwards when the destination does not start inside the source, else backwards; so overlap is allowed.
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::abi::sysv_ret;
#[cfg(verus_keep_ghost)]
use crate::mem::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
use crate::mem_run::*;
use crate::mem_tr::*;
use crate::state::*;
use vstd::prelude::*;

verus! {

// ---- the trace ----

/// One iteration of `fw16`.
pub open spec fn fw16_it(at: u64, d: u64, q: u64) -> Seq<Leak> {
    seq![p(at, 0xe), p(at, 0x12), vt(0), p(at, 0x14), Leak::Rd(q, 16), p(at, 0x17), Leak::Wr(d, 16), p(at, 0x1a), p(at, 0x1e), p(at, 0x22), p(at, 0x26), vt0()]
}

/// Forwards, 16 bytes at a time, from `q` to `d`, `n` bytes left.
pub open spec fn fw16(at: u64, d: u64, q: u64, n: nat) -> Seq<Leak>
    decreases n,
{
    if n < 16 {
        seq![p(at, 0xe), p(at, 0x12), vt(1)]
    } else {
        fw16_it(at, d, q) + fw16(at, wrap(d + 16), wrap(q + 16), (n - 16) as nat)
    }
}

/// One iteration of `fw1`.
pub open spec fn fw1_it(at: u64, d: u64, q: u64) -> Seq<Leak> {
    seq![p(at, 0x28), p(at, 0x2b), vt(0), p(at, 0x2d), Leak::Rd(q, 1), p(at, 0x30), Leak::Wr(d, 1), p(at, 0x32), p(at, 0x36), p(at, 0x3a), p(at, 0x3e), vt0()]
}

/// Forwards, byte by byte.
pub open spec fn fw1(at: u64, d: u64, q: u64, n: nat) -> Seq<Leak>
    decreases n,
{
    if n < 1 {
        seq![p(at, 0x28), p(at, 0x2b), vt(1)]
    } else {
        fw1_it(at, d, q) + fw1(at, wrap(d + 1), wrap(q + 1), (n - 1) as nat)
    }
}

/// One iteration of `bk16`.
pub open spec fn bk16_it(at: u64, d: u64, q: u64) -> Seq<Leak> {
    seq![p(at, 0x47), p(at, 0x4b), vt(0), p(at, 0x4d), p(at, 0x51), p(at, 0x55), Leak::Rd(wrap(q - 16), 16), p(at, 0x58), Leak::Wr(wrap(d - 16), 16), p(at, 0x5b), p(at, 0x5f), vt0()]
}

/// Backwards, 16 bytes at a time; `d` and `q` are the ends of what is left.
pub open spec fn bk16(at: u64, d: u64, q: u64, n: nat) -> Seq<Leak>
    decreases n,
{
    if n < 16 {
        seq![p(at, 0x47), p(at, 0x4b), vt(1)]
    } else {
        bk16_it(at, d, q) + bk16(at, wrap(d - 16), wrap(q - 16), (n - 16) as nat)
    }
}

/// One iteration of `bk1`.
pub open spec fn bk1_it(at: u64, d: u64, q: u64) -> Seq<Leak> {
    seq![p(at, 0x61), p(at, 0x64), vt(0), p(at, 0x66), p(at, 0x6a), p(at, 0x6e), Leak::Rd(wrap(q - 1), 1), p(at, 0x71), Leak::Wr(wrap(d - 1), 1), p(at, 0x73), p(at, 0x77), vt0()]
}

/// Backwards, byte by byte.
pub open spec fn bk1(at: u64, d: u64, q: u64, n: nat) -> Seq<Leak>
    decreases n,
{
    if n < 1 {
        seq![p(at, 0x61), p(at, 0x64), vt(1)]
    } else {
        bk1_it(at, d, q) + bk1(at, wrap(d - 1), wrap(q - 1), (n - 1) as nat)
    }
}

/// The size of the address space: a range may end there.
pub open spec fn top() -> int { 0x1_0000_0000_0000_0000 }

/// The trace of a copy of `n` bytes from `q` to `d` by the code at `at`, up to its RET.
pub open spec fn cpy_body(at: u64, d: u64, q: u64, n: u64) -> Seq<Leak> {
    let back = wrap(d - q) < n;
    let k = n as nat / 16 * 16;
    let i = (n - k) as nat;
    seq![p(at, 0), p(at, 3), p(at, 6), p(at, 9), p(at, 0xc), vt(if back { 1 } else { 0 })] + if back {
        seq![p(at, 0x41), p(at, 0x44)] + bk16(at, wrap(d + n), wrap(q + n), n as nat) + bk1(at, wrap(d + i), wrap(q + i), i)
    } else {
        fw16(at, d, q, n as nat) + fw1(at, wrap(d + k), wrap(q + k), i)
    }
}

/// The whole trace, entered with `rsp`.
pub open spec fn cpy_leak(at: u64, rsp: u64, d: u64, q: u64, n: u64) -> Seq<Leak> {
    cpy_body(at, d, q, n) + seq![p(at, 0x40), vt0(), Leak::Rd(rsp, 8)]
}

// ---- one iteration ----

/// The registers the caller may rely on, the vectors but xmm0, DF and the permissions are as they were.
pub open spec fn keeps(s: MState, r: MState) -> bool {
    &&& state_ok(r)
    &&& r.wr == s.wr && r.df == s.df && r.mem.dom() == s.mem.dom()
    &&& forall|j: int| 0 <= j < 16 && !(j == 1 || j == 2 || j == 6 || j == 7) ==> #[trigger] r.gpr[j] == s.gpr[j]
}

pub proof fn lemma_keeps_trans(a: MState, b: MState, c: MState)
    requires keeps(a, b), keeps(b, c),
    ensures keeps(a, c),
{
    assert forall|j: int| 0 <= j < 16 && !(j == 1 || j == 2 || j == 6 || j == 7) implies #[trigger] c.gpr[j] == a.gpr[j] by {
        assert(b.gpr[j] == a.gpr[j]);
    }
}

/// One iteration of `fw16` with at least 16 bytes left.
proof fn fw16_step(z: Fix, s: MState) -> (r: MState)
    requires
        inside(z, s), z.bs == cpy_code(), s.rip == pc(z, 0xe), s.gpr[2] >= 16,
        s.gpr[7] + 16 <= top(), s.gpr[6] + 16 <= top(),
        mapped(s, s.gpr[6], 16), mapped(s, s.gpr[7], 16), writable(s, s.gpr[7], 16),
    ensures
        goesa(z, s, r, fw16_it(z.at, s.gpr[7], s.gpr[6]), 8), inside(z, r), keeps(s, r), r.rip == pc(z, 0xe),
        r.gpr[2] == s.gpr[2] - 16, r.gpr[6] == wrap(s.gpr[6] + 16), r.gpr[7] == wrap(s.gpr[7] + 16),
        r.mem == put_bytes(s.mem, s.gpr[7], 16, le_bytes(s.mem, s.gpr[6], 16)),
{
    hide(dec0);
    hide(code_in);
    hide(cpy_code);
    hide(put_bytes);
    hide(le_bytes);
    hide(mapped);
    hide(writable);
    lemma_len(z);
    let t0 = x_start(z, s);
    cpy_dec(0xe);
    cpy_dec(0x12);
    let t1 = x_branch(t0, 0xe, Alu::Cmp, Gpr::Rdx, Opnd::Imm(16), 4, Cond::B, 0x14, 2, false, 0x14);
    assert(mapped(t1.s, s.gpr[6], 16)) by { reveal(mapped); }
    cpy_dec(0x14);
    let t2 = x_ld16(t1, 0x14, Gpr::Rsi, 3);
    assert(mapped(t2.s, s.gpr[7], 16) && writable(t2.s, s.gpr[7], 16)) by { reveal(mapped); reveal(writable); }
    cpy_dec(0x17);
    lemma_le_max(s.mem, s.gpr[6]);
    let t3 = x_st16(t2, 0x17, Gpr::Rdi, 3);
    cpy_dec(0x1a);
    let t4 = x_alu(t3, 0x1a, Alu::Add, Gpr::Rsi, Opnd::Imm(16), 4);
    cpy_dec(0x1e);
    let t5 = x_alu(t4, 0x1e, Alu::Add, Gpr::Rdi, Opnd::Imm(16), 4);
    cpy_dec(0x22);
    let t6 = x_alu(t5, 0x22, Alu::Sub, Gpr::Rdx, Opnd::Imm(16), 4);
    cpy_dec(0x26);
    let t7 = x_jmp(t6, 0x26, 0xffffffffffffffe6, 2, 0xe);
    x_done(t7);
    assert(t7.m == 8);
    assert(t7.tr =~= fw16_it(z.at, s.gpr[7], s.gpr[6]));
    lemma_put_dom(s, s.gpr[7], 16, le_bytes(s.mem, s.gpr[6], 16));
    t7.s
}

/// One iteration of `fw1` with at least 1 byte left.
proof fn fw1_step(z: Fix, s: MState) -> (r: MState)
    requires
        inside(z, s), z.bs == cpy_code(), s.rip == pc(z, 0x28), s.gpr[2] >= 1,
        s.gpr[7] + 1 <= top(), s.gpr[6] + 1 <= top(),
        mapped(s, s.gpr[6], 1), mapped(s, s.gpr[7], 1), writable(s, s.gpr[7], 1),
    ensures
        goesa(z, s, r, fw1_it(z.at, s.gpr[7], s.gpr[6]), 8), inside(z, r), keeps(s, r), r.rip == pc(z, 0x28),
        r.gpr[2] == s.gpr[2] - 1, r.gpr[6] == wrap(s.gpr[6] + 1), r.gpr[7] == wrap(s.gpr[7] + 1),
        r.mem == put_bytes(s.mem, s.gpr[7], 1, s.mem[s.gpr[6]] as nat),
{
    hide(dec0);
    hide(code_in);
    hide(cpy_code);
    hide(put_bytes);
    hide(le_bytes);
    hide(mapped);
    hide(writable);
    lemma_len(z);
    let t0 = x_start(z, s);
    cpy_dec(0x28);
    cpy_dec(0x2b);
    let t1 = x_branch(t0, 0x28, Alu::Test, Gpr::Rdx, rg(Gpr::Rdx), 3, Cond::E, 0x13, 2, false, 0x2d);
    assert(mapped(t1.s, s.gpr[6], 1)) by { reveal(mapped); }
    cpy_dec(0x2d);
    let t2 = x_ldb(t1, 0x2d, Gpr::Rcx, Gpr::Rsi, 3);
    assert(mapped(t2.s, s.gpr[7], 1) && writable(t2.s, s.gpr[7], 1)) by { reveal(mapped); reveal(writable); }
    cpy_dec(0x30);
    let t3 = x_st(t2, 0x30, Width::W1, Gpr::Rdi, Gpr::Rcx, 2);
    cpy_dec(0x32);
    let t4 = x_alu(t3, 0x32, Alu::Add, Gpr::Rsi, Opnd::Imm(1), 4);
    cpy_dec(0x36);
    let t5 = x_alu(t4, 0x36, Alu::Add, Gpr::Rdi, Opnd::Imm(1), 4);
    cpy_dec(0x3a);
    let t6 = x_alu(t5, 0x3a, Alu::Sub, Gpr::Rdx, Opnd::Imm(1), 4);
    cpy_dec(0x3e);
    let t7 = x_jmp(t6, 0x3e, 0xffffffffffffffe8, 2, 0x28);
    x_done(t7);
    assert(t7.m == 8);
    assert(t7.tr =~= fw1_it(z.at, s.gpr[7], s.gpr[6]));
    lemma_put_dom(s, s.gpr[7], 1, s.mem[s.gpr[6]] as nat);
    t7.s
}

/// One iteration of `bk16` with at least 16 bytes left.
proof fn bk16_step(z: Fix, s: MState) -> (r: MState)
    requires
        inside(z, s), z.bs == cpy_code(), s.rip == pc(z, 0x47), s.gpr[2] >= 16,
        wrap(s.gpr[7] - 16) + 16 <= top(), wrap(s.gpr[6] - 16) + 16 <= top(),
        mapped(s, wrap(s.gpr[6] - 16), 16), mapped(s, wrap(s.gpr[7] - 16), 16), writable(s, wrap(s.gpr[7] - 16), 16),
    ensures
        goesa(z, s, r, bk16_it(z.at, s.gpr[7], s.gpr[6]), 8), inside(z, r), keeps(s, r), r.rip == pc(z, 0x47),
        r.gpr[2] == s.gpr[2] - 16, r.gpr[6] == wrap(s.gpr[6] - 16), r.gpr[7] == wrap(s.gpr[7] - 16),
        r.mem == put_bytes(s.mem, wrap(s.gpr[7] - 16), 16, le_bytes(s.mem, wrap(s.gpr[6] - 16), 16)),
{
    hide(dec0);
    hide(code_in);
    hide(cpy_code);
    hide(put_bytes);
    hide(le_bytes);
    hide(mapped);
    hide(writable);
    lemma_len(z);
    let t0 = x_start(z, s);
    cpy_dec(0x47);
    cpy_dec(0x4b);
    let t1 = x_branch(t0, 0x47, Alu::Cmp, Gpr::Rdx, Opnd::Imm(16), 4, Cond::B, 0x14, 2, false, 0x4d);
    cpy_dec(0x4d);
    let t2 = x_alu(t1, 0x4d, Alu::Sub, Gpr::Rsi, Opnd::Imm(16), 4);
    cpy_dec(0x51);
    let t3 = x_alu(t2, 0x51, Alu::Sub, Gpr::Rdi, Opnd::Imm(16), 4);
    assert(mapped(t3.s, wrap(s.gpr[6] - 16), 16)) by { reveal(mapped); }
    cpy_dec(0x55);
    let t4 = x_ld16(t3, 0x55, Gpr::Rsi, 3);
    assert(mapped(t4.s, wrap(s.gpr[7] - 16), 16) && writable(t4.s, wrap(s.gpr[7] - 16), 16)) by { reveal(mapped); reveal(writable); }
    cpy_dec(0x58);
    lemma_le_max(s.mem, wrap(s.gpr[6] - 16));
    let t5 = x_st16(t4, 0x58, Gpr::Rdi, 3);
    cpy_dec(0x5b);
    let t6 = x_alu(t5, 0x5b, Alu::Sub, Gpr::Rdx, Opnd::Imm(16), 4);
    cpy_dec(0x5f);
    let t7 = x_jmp(t6, 0x5f, 0xffffffffffffffe6, 2, 0x47);
    x_done(t7);
    assert(t7.m == 8);
    assert(t7.tr =~= bk16_it(z.at, s.gpr[7], s.gpr[6]));
    lemma_put_dom(s, wrap(s.gpr[7] - 16), 16, le_bytes(s.mem, wrap(s.gpr[6] - 16), 16));
    t7.s
}

/// One iteration of `bk1` with at least 1 byte left.
proof fn bk1_step(z: Fix, s: MState) -> (r: MState)
    requires
        inside(z, s), z.bs == cpy_code(), s.rip == pc(z, 0x61), s.gpr[2] >= 1,
        wrap(s.gpr[7] - 1) + 1 <= top(), wrap(s.gpr[6] - 1) + 1 <= top(),
        mapped(s, wrap(s.gpr[6] - 1), 1), mapped(s, wrap(s.gpr[7] - 1), 1), writable(s, wrap(s.gpr[7] - 1), 1),
    ensures
        goesa(z, s, r, bk1_it(z.at, s.gpr[7], s.gpr[6]), 8), inside(z, r), keeps(s, r), r.rip == pc(z, 0x61),
        r.gpr[2] == s.gpr[2] - 1, r.gpr[6] == wrap(s.gpr[6] - 1), r.gpr[7] == wrap(s.gpr[7] - 1),
        r.mem == put_bytes(s.mem, wrap(s.gpr[7] - 1), 1, s.mem[wrap(s.gpr[6] - 1)] as nat),
{
    hide(dec0);
    hide(code_in);
    hide(cpy_code);
    hide(put_bytes);
    hide(le_bytes);
    hide(mapped);
    hide(writable);
    lemma_len(z);
    let t0 = x_start(z, s);
    cpy_dec(0x61);
    cpy_dec(0x64);
    let t1 = x_branch(t0, 0x61, Alu::Test, Gpr::Rdx, rg(Gpr::Rdx), 3, Cond::E, 0xffffffffffffffda, 2, false, 0x66);
    cpy_dec(0x66);
    let t2 = x_alu(t1, 0x66, Alu::Sub, Gpr::Rsi, Opnd::Imm(1), 4);
    cpy_dec(0x6a);
    let t3 = x_alu(t2, 0x6a, Alu::Sub, Gpr::Rdi, Opnd::Imm(1), 4);
    assert(mapped(t3.s, wrap(s.gpr[6] - 1), 1)) by { reveal(mapped); }
    cpy_dec(0x6e);
    let t4 = x_ldb(t3, 0x6e, Gpr::Rcx, Gpr::Rsi, 3);
    assert(mapped(t4.s, wrap(s.gpr[7] - 1), 1) && writable(t4.s, wrap(s.gpr[7] - 1), 1)) by { reveal(mapped); reveal(writable); }
    cpy_dec(0x71);
    let t5 = x_st(t4, 0x71, Width::W1, Gpr::Rdi, Gpr::Rcx, 2);
    cpy_dec(0x73);
    let t6 = x_alu(t5, 0x73, Alu::Sub, Gpr::Rdx, Opnd::Imm(1), 4);
    cpy_dec(0x77);
    let t7 = x_jmp(t6, 0x77, 0xffffffffffffffe8, 2, 0x61);
    x_done(t7);
    assert(t7.m == 8);
    assert(t7.tr =~= bk1_it(z.at, s.gpr[7], s.gpr[6]));
    lemma_put_dom(s, wrap(s.gpr[7] - 1), 1, s.mem[wrap(s.gpr[6] - 1)] as nat);
    t7.s
}

proof fn lemma_len(z: Fix)
    requires z.bs == cpy_code(),
    ensures z.bs.len() == 136,
{
    assert(cpy_code().len() == 136) by (compute_only);
}

proof fn lemma_put_dom(s: MState, a: u64, n: nat, v: nat)
    requires mapped(s, a, n), a + n <= top(),
    ensures put_bytes(s.mem, a, n, v).dom() == s.mem.dom(),
{
    lemma_put_frame(s.mem, a, n, v);
}

// ---- the loops ----

/// `m2` is `m` with the `n` bytes at `q` copied to `d`, all read before any is written.
pub open spec fn moved(m: Map<u64, u8>, m2: Map<u64, u8>, d: int, q: int, n: int) -> bool {
    forall|x: u64| #[trigger] m2[x] == if d <= x < d + n { m[(q + (x - d)) as u64] } else { m[x] }
}

/// One store of `n` bytes loaded from `q`.
pub proof fn lemma_store(m: Map<u64, u8>, src: Map<u64, u8>, a: u64, q: u64, n: nat)
    requires a + n <= top(), q + n <= top(),
    ensures
        forall|x: u64| #[trigger] put_bytes(m, a, n, le_bytes(src, q, n))[x] == if a <= x < a + n { src[(q + (x - a)) as u64] } else { m[x] },
    decreases n,
{
    if n > 0 {
        let v = le_bytes(src, q, n);
        let r = le_bytes(src, wrap(q + 1), (n - 1) as nat);
        let b = src[q];
        assert(v == b as nat + 0x100 * r);
        assert(v % 0x100 == b && v / 0x100 == r);
        let m1 = m.insert(a, b);
        if n > 1 { assert(wrap(a + 1) == a + 1 && wrap(q + 1) == q + 1); }
        lemma_store(m1, src, wrap(a + 1), wrap(q + 1), (n - 1) as nat);
        assert(put_bytes(m, a, n, v) == put_bytes(m1, wrap(a + 1), (n - 1) as nat, r));
    }
}

/// A copied block and then the rest, whose source the first block's store has not touched.
proof fn lemma_moved(m: Map<u64, u8>, m1: Map<u64, u8>, m2: Map<u64, u8>, d: int, q: int, n: int, d1: int, q1: int, n1: int, d2: int, q2: int, n2: int)
    requires
        moved(m, m1, d1, q1, n1), moved(m1, m2, d2, q2, n2), m1.dom() == m.dom(),
        0 <= d, 0 <= q, d + n <= top(), q + n <= top(), 0 <= n1, 0 <= n2, n1 + n2 == n,
        forall|y: u64| q <= y < q + n ==> #[trigger] m.dom().contains(y),
        (d1 == d && q1 == q && d2 == d + n1 && q2 == q + n1 && (d < q || q + n <= d))
            || (d2 == d && q2 == q && d1 == d + n2 && q1 == q + n2 && q <= d),
    ensures moved(m, m2, d, q, n),
{
    assert forall|x: u64| #[trigger] m2[x] == if d <= x < d + n { m[(q + (x - d)) as u64] } else { m[x] } by {
        assert(m1[x] == if d1 <= x < d1 + n1 { m[(q1 + (x - d1)) as u64] } else { m[x] });
        if d2 <= x < d2 + n2 {
            let y = (q2 + (x - d2)) as u64;
            assert(m.dom().contains(y));
            assert(m1[y] == m[y]);
        }
    }
}

/// `wrap` twice.
proof fn lemma_wrap2(a: int, i: int, j: int)
    ensures wrap(wrap(a + i) + j) == wrap(a + (i + j)), i + j == 0 && 0 <= a < top() ==> wrap(a + (i + j)) == a,
{
}

/// Forwards stays right for what is left after `w` bytes.
proof fn lemma_ahead(d: u64, q: u64, n: int, w: int)
    requires 0 <= w <= n, d + n <= top(), q + n <= top(), d < q || q + n <= d || n == 0,
    ensures wrap(d + w) < wrap(q + w) || wrap(q + w) + (n - w) <= wrap(d + w) || n == w,
{
}

/// Which way the copy goes.
proof fn lemma_way(d: u64, q: u64, n: int)
    requires 0 <= n, d + n <= top(), q + n <= top(),
    ensures if wrap(d - q) < n { q <= d } else { d < q || q + n <= d || n == 0 },
{
}

/// The part `i` bytes into a range, by its address modulo 2^64: that differs only at the end of the address space, where the part is empty.
proof fn lemma_moved_at(m: Map<u64, u8>, m2: Map<u64, u8>, d: int, q: int, i: int, n: int)
    requires moved(m, m2, wrap(d + i) as int, wrap(q + i) as int, n), 0 <= d, 0 <= q, 0 <= i, 0 <= n, d + i + n <= top(), q + i + n <= top(),
    ensures moved(m, m2, d + i, q + i, n),
{
    if n > 0 { assert(wrap(d + i) == d + i && wrap(q + i) == q + i); }
}

/// The part `w` bytes before the end `e` of a range of `n` bytes, and what is before it.
proof fn lemma_start(e: u64, n: int, w: int)
    ensures wrap(wrap(e - n) + (n - w)) == wrap(e - w), wrap(wrap(e - w) - (n - w)) == wrap(e - n), wrap(wrap(e - n) + n) == e,
        0 < w <= n && wrap(e - n) + n <= top() ==> wrap(e - w) == wrap(e - n) + (n - w),
{
}

proof fn lemma_mapped_dom(s: MState, a: u64, n: nat)
    requires mapped(s, a, n), a + n <= top(),
    ensures forall|y: u64| a <= y < a + n ==> #[trigger] s.mem.dom().contains(y),
{
    assert forall|y: u64| a <= y < a + n implies #[trigger] s.mem.dom().contains(y) by {
        assert(wrap(a + (y - a)) == y);
    }
}

/// `n` bytes at `d` may be written and `n` at `q` read, neither wrapping.
pub open spec fn ranges(s: MState, d: u64, q: u64, n: nat) -> bool {
    d + n <= top() && q + n <= top() && mapped(s, d, n) && mapped(s, q, n) && writable(s, d, n)
}

proof fn lemma_ranges(s: MState, r: MState, d: u64, q: u64, n: nat, i: nat, k: nat)
    requires ranges(s, d, q, n), i + k <= n, r.mem.dom() == s.mem.dom(), r.wr == s.wr,
    ensures ranges(r, wrap(d + i), wrap(q + i), k),
{
    lemma_part(s, d, n, i, k);
    lemma_part(s, q, n, i, k);
}

/// The loop `fw16`, to its exit.
proof fn fw16_run(z: Fix, s: MState, n: nat) -> (r: (nat, MState))
    requires
        inside(z, s), z.bs == cpy_code(), s.rip == pc(z, 0xe), n == s.gpr[2],
        ranges(s, s.gpr[7], s.gpr[6], n), s.gpr[7] < s.gpr[6] || s.gpr[6] + n <= s.gpr[7] || n == 0,
    ensures
        goesa(z, s, r.1, fw16(z.at, s.gpr[7], s.gpr[6], n), r.0), inside(z, r.1), keeps(s, r.1), r.1.rip == pc(z, 0x28),
        ({
            let k = (n / 16 * 16) as int;
            &&& r.1.gpr[2] == n - k
            &&& r.1.gpr[6] == wrap(s.gpr[6] + k)
            &&& r.1.gpr[7] == wrap(s.gpr[7] + k)
            &&& moved(s.mem, r.1.mem, s.gpr[7] as int, s.gpr[6] as int, k)
        }),
    decreases n,
{
    hide(dec0);
    hide(code_in);
    hide(cpy_code);
    hide(put_bytes);
    hide(le_bytes);
    hide(mapped);
    hide(writable);
    hide(fw16_it);
    hide(moved);
    hide(wrap);
    let k = (n / 16 * 16) as int;
    let (d, q) = (s.gpr[7], s.gpr[6]);
    if n < 16 {
        lemma_len(z);
        cpy_dec(0xe);
        cpy_dec(0x12);
        let t = x_start(z, s);
        assert(wrap(0x28 - (0xe + 4 + 2)) == 0x14) by { reveal(wrap); }
        let t = x_branch(t, 0xe, Alu::Cmp, Gpr::Rdx, Opnd::Imm(16), 4, Cond::B, 0x14, 2, true, 0x28);
        x_done(t);
        lemma_wrap2(d as int, 0, 0);
        lemma_wrap2(q as int, 0, 0);
        assert(t.tr =~= fw16(z.at, d, q, n));
        assert(moved(s.mem, t.s.mem, d as int, q as int, k)) by { reveal(moved); }
        (t.m, t.s)
    } else {
        lemma_wrap2(d as int, 0, 0);
        lemma_wrap2(q as int, 0, 0);
        lemma_ahead(d, q, n as int, 16);
        lemma_ranges(s, s, d, q, n, 0, 16);
        let s1 = fw16_step(z, s);
        lemma_ranges(s, s1, d, q, n, 16, (n - 16) as nat);
        let r = fw16_run(z, s1, (n - 16) as nat);
        let a = d;
        let b = q;
        lemma_store(s.mem, s.mem, a, b, 16);
        assert(moved(s.mem, s1.mem, d as int, q as int, 16)) by { reveal(moved); }
        lemma_ranges(s, s, d, q, n, 0, k as nat);
        lemma_mapped_dom(s, q, k as nat);
        lemma_moved_at(s1.mem, r.1.mem, d as int, q as int, 16, k - 16);
        lemma_wrap2(d as int, 16, k - 16);
        lemma_wrap2(q as int, 16, k - 16);
        lemma_moved(s.mem, s1.mem, r.1.mem, d as int, q as int, k, d as int, q as int, 16, d + 16, q + 16, k - 16);
        lemma_keeps_trans(s, s1, r.1);
        lemma_goesa_trans(z, s, s1, r.1, fw16_it(z.at, d, q), 8, fw16(z.at, s1.gpr[7], s1.gpr[6], (n - 16) as nat), r.0);
        (8 + r.0, r.1)
    }
}

/// The loop `fw1`, to its exit.
proof fn fw1_run(z: Fix, s: MState, n: nat) -> (r: (nat, MState))
    requires
        inside(z, s), z.bs == cpy_code(), s.rip == pc(z, 0x28), n == s.gpr[2],
        ranges(s, s.gpr[7], s.gpr[6], n), s.gpr[7] < s.gpr[6] || s.gpr[6] + n <= s.gpr[7] || n == 0,
    ensures
        goesa(z, s, r.1, fw1(z.at, s.gpr[7], s.gpr[6], n), r.0), inside(z, r.1), keeps(s, r.1), r.1.rip == pc(z, 0x40),
        ({
            let k = n as int;
            &&& r.1.gpr[2] == n - k
            &&& r.1.gpr[6] == wrap(s.gpr[6] + k)
            &&& r.1.gpr[7] == wrap(s.gpr[7] + k)
            &&& moved(s.mem, r.1.mem, s.gpr[7] as int, s.gpr[6] as int, k)
        }),
    decreases n,
{
    hide(dec0);
    hide(code_in);
    hide(cpy_code);
    hide(put_bytes);
    hide(le_bytes);
    hide(mapped);
    hide(writable);
    hide(fw1_it);
    hide(moved);
    hide(wrap);
    let k = n as int;
    let (d, q) = (s.gpr[7], s.gpr[6]);
    if n < 1 {
        lemma_len(z);
        cpy_dec(0x28);
        cpy_dec(0x2b);
        let t = x_start(z, s);
        assert(wrap(0x40 - (0x28 + 3 + 2)) == 0x13) by { reveal(wrap); }
        let t = x_branch(t, 0x28, Alu::Test, Gpr::Rdx, rg(Gpr::Rdx), 3, Cond::E, 0x13, 2, true, 0x40);
        x_done(t);
        lemma_wrap2(d as int, 0, 0);
        lemma_wrap2(q as int, 0, 0);
        assert(t.tr =~= fw1(z.at, d, q, n));
        assert(moved(s.mem, t.s.mem, d as int, q as int, k)) by { reveal(moved); }
        (t.m, t.s)
    } else {
        lemma_wrap2(d as int, 0, 0);
        lemma_wrap2(q as int, 0, 0);
        lemma_ahead(d, q, n as int, 1);
        lemma_ranges(s, s, d, q, n, 0, 1);
        let s1 = fw1_step(z, s);
        lemma_ranges(s, s1, d, q, n, 1, (n - 1) as nat);
        let r = fw1_run(z, s1, (n - 1) as nat);
        let a = d;
        let b = q;
        assert(le_bytes(s.mem, b, 1) == s.mem[b] as nat) by { reveal_with_fuel(le_bytes, 2); }
        lemma_store(s.mem, s.mem, a, b, 1);
        assert(moved(s.mem, s1.mem, d as int, q as int, 1)) by { reveal(moved); }
        lemma_ranges(s, s, d, q, n, 0, k as nat);
        lemma_mapped_dom(s, q, k as nat);
        lemma_moved_at(s1.mem, r.1.mem, d as int, q as int, 1, k - 1);
        lemma_wrap2(d as int, 1, k - 1);
        lemma_wrap2(q as int, 1, k - 1);
        lemma_moved(s.mem, s1.mem, r.1.mem, d as int, q as int, k, d as int, q as int, 1, d + 1, q + 1, k - 1);
        lemma_keeps_trans(s, s1, r.1);
        lemma_goesa_trans(z, s, s1, r.1, fw1_it(z.at, d, q), 8, fw1(z.at, s1.gpr[7], s1.gpr[6], (n - 1) as nat), r.0);
        (8 + r.0, r.1)
    }
}

/// The loop `bk16`, to its exit.
proof fn bk16_run(z: Fix, s: MState, n: nat) -> (r: (nat, MState))
    requires
        inside(z, s), z.bs == cpy_code(), s.rip == pc(z, 0x47), n == s.gpr[2],
        wrap(s.gpr[6] - n) <= wrap(s.gpr[7] - n), ranges(s, wrap(s.gpr[7] - n), wrap(s.gpr[6] - n), n),
    ensures
        goesa(z, s, r.1, bk16(z.at, s.gpr[7], s.gpr[6], n), r.0), inside(z, r.1), keeps(s, r.1), r.1.rip == pc(z, 0x61),
        ({
            let k = (n / 16 * 16) as int;
            &&& r.1.gpr[2] == n - k
            &&& r.1.gpr[6] == wrap(s.gpr[6] - k)
            &&& r.1.gpr[7] == wrap(s.gpr[7] - k)
            &&& moved(s.mem, r.1.mem, wrap(s.gpr[7] - n) + (n - k), wrap(s.gpr[6] - n) + (n - k), k)
        }),
    decreases n,
{
    hide(dec0);
    hide(code_in);
    hide(cpy_code);
    hide(put_bytes);
    hide(le_bytes);
    hide(mapped);
    hide(writable);
    hide(bk16_it);
    hide(moved);
    hide(wrap);
    let k = (n / 16 * 16) as int;
    let (d, q) = (s.gpr[7], s.gpr[6]);
    if n < 16 {
        lemma_len(z);
        cpy_dec(0x47);
        cpy_dec(0x4b);
        let t = x_start(z, s);
        assert(wrap(0x61 - (0x47 + 4 + 2)) == 0x14) by { reveal(wrap); }
        let t = x_branch(t, 0x47, Alu::Cmp, Gpr::Rdx, Opnd::Imm(16), 4, Cond::B, 0x14, 2, true, 0x61);
        lemma_wrap2(d as int, 0, 0);
        lemma_wrap2(q as int, 0, 0);
        x_done(t);
        assert(t.tr =~= bk16(z.at, d, q, n));
        assert(moved(s.mem, t.s.mem, wrap(d - n) + (n - k), wrap(q - n) + (n - k), k)) by { reveal(moved); }
        (t.m, t.s)
    } else {
        let (dl, ql) = (wrap(d - n), wrap(q - n));
        lemma_start(d, n as int, 16);
        lemma_start(d, n as int, k);
        lemma_start(d, k, 16);
        lemma_start(q, n as int, 16);
        lemma_start(q, n as int, k);
        lemma_start(q, k, 16);
        lemma_wrap2(dl as int, 0, 0);
        lemma_wrap2(ql as int, 0, 0);
        lemma_ranges(s, s, dl, ql, n, (n - 16) as nat, 16);
        assert(wrap(dl + (n - 16)) == wrap(d - 16) && wrap(ql + (n - 16)) == wrap(q - 16));
        let s1 = bk16_step(z, s);
        lemma_ranges(s, s1, dl, ql, n, 0, (n - 16) as nat);
        let r = bk16_run(z, s1, (n - 16) as nat);
        let a = wrap(d - 16);
        let b = wrap(q - 16);
        lemma_store(s.mem, s.mem, a, b, 16);
        assert(moved(s.mem, s1.mem, dl + (n - 16), ql + (n - 16), 16)) by { reveal(moved); }
        lemma_ranges(s, s, dl, ql, n, (n - k) as nat, k as nat);
        lemma_mapped_dom(s, wrap(ql + (n - k)), k as nat);
        lemma_moved(s.mem, s1.mem, r.1.mem, dl + (n - k), ql + (n - k), k, dl + (n - 16), ql + (n - 16), 16, dl + (n - k), ql + (n - k), k - 16);
        lemma_keeps_trans(s, s1, r.1);
        lemma_goesa_trans(z, s, s1, r.1, bk16_it(z.at, d, q), 8, bk16(z.at, s1.gpr[7], s1.gpr[6], (n - 16) as nat), r.0);
        (8 + r.0, r.1)
    }
}

/// The loop `bk1`, to its exit.
proof fn bk1_run(z: Fix, s: MState, n: nat) -> (r: (nat, MState))
    requires
        inside(z, s), z.bs == cpy_code(), s.rip == pc(z, 0x61), n == s.gpr[2],
        wrap(s.gpr[6] - n) <= wrap(s.gpr[7] - n), ranges(s, wrap(s.gpr[7] - n), wrap(s.gpr[6] - n), n),
    ensures
        goesa(z, s, r.1, bk1(z.at, s.gpr[7], s.gpr[6], n), r.0), inside(z, r.1), keeps(s, r.1), r.1.rip == pc(z, 0x40),
        ({
            let k = n as int;
            &&& r.1.gpr[2] == n - k
            &&& r.1.gpr[6] == wrap(s.gpr[6] - k)
            &&& r.1.gpr[7] == wrap(s.gpr[7] - k)
            &&& moved(s.mem, r.1.mem, wrap(s.gpr[7] - n) + (n - k), wrap(s.gpr[6] - n) + (n - k), k)
        }),
    decreases n,
{
    hide(dec0);
    hide(code_in);
    hide(cpy_code);
    hide(put_bytes);
    hide(le_bytes);
    hide(mapped);
    hide(writable);
    hide(bk1_it);
    hide(moved);
    hide(wrap);
    let k = n as int;
    let (d, q) = (s.gpr[7], s.gpr[6]);
    if n < 1 {
        lemma_len(z);
        cpy_dec(0x61);
        cpy_dec(0x64);
        let t = x_start(z, s);
        assert(wrap(0x40 - (0x61 + 3 + 2)) == 0xffffffffffffffda) by { reveal(wrap); }
        let t = x_branch(t, 0x61, Alu::Test, Gpr::Rdx, rg(Gpr::Rdx), 3, Cond::E, 0xffffffffffffffda, 2, true, 0x40);
        lemma_wrap2(d as int, 0, 0);
        lemma_wrap2(q as int, 0, 0);
        x_done(t);
        assert(t.tr =~= bk1(z.at, d, q, n));
        assert(moved(s.mem, t.s.mem, wrap(d - n) + (n - k), wrap(q - n) + (n - k), k)) by { reveal(moved); }
        (t.m, t.s)
    } else {
        let (dl, ql) = (wrap(d - n), wrap(q - n));
        lemma_start(d, n as int, 1);
        lemma_start(d, n as int, k);
        lemma_start(d, k, 1);
        lemma_start(q, n as int, 1);
        lemma_start(q, n as int, k);
        lemma_start(q, k, 1);
        lemma_wrap2(dl as int, 0, 0);
        lemma_wrap2(ql as int, 0, 0);
        lemma_ranges(s, s, dl, ql, n, (n - 1) as nat, 1);
        assert(wrap(dl + (n - 1)) == wrap(d - 1) && wrap(ql + (n - 1)) == wrap(q - 1));
        let s1 = bk1_step(z, s);
        lemma_ranges(s, s1, dl, ql, n, 0, (n - 1) as nat);
        let r = bk1_run(z, s1, (n - 1) as nat);
        let a = wrap(d - 1);
        let b = wrap(q - 1);
        assert(le_bytes(s.mem, b, 1) == s.mem[b] as nat) by { reveal_with_fuel(le_bytes, 2); }
        lemma_store(s.mem, s.mem, a, b, 1);
        assert(moved(s.mem, s1.mem, dl + (n - 1), ql + (n - 1), 1)) by { reveal(moved); }
        lemma_ranges(s, s, dl, ql, n, (n - k) as nat, k as nat);
        lemma_mapped_dom(s, wrap(ql + (n - k)), k as nat);
        lemma_moved(s.mem, s1.mem, r.1.mem, dl + (n - k), ql + (n - k), k, dl + (n - 1), ql + (n - 1), 1, dl + (n - k), ql + (n - k), k - 1);
        lemma_keeps_trans(s, s1, r.1);
        lemma_goesa_trans(z, s, s1, r.1, bk1_it(z.at, d, q), 8, bk1(z.at, s1.gpr[7], s1.gpr[6], (n - 1) as nat), r.0);
        (8 + r.0, r.1)
    }
}

// ---- the routine ----

/// Entry to the end of the copy, at the RET.
proof fn copy_run(z: Fix, s: MState) -> (r: (nat, MState))
    requires
        inside(z, s), z.bs == cpy_code(), s.rip == z.at, ranges(s, s.gpr[7], s.gpr[6], s.gpr[2] as nat),
    ensures ({
        let (d, q, n) = (s.gpr[7], s.gpr[6], s.gpr[2]);
        &&& goesa(z, s, r.1, cpy_body(z.at, d, q, n), r.0)
        &&& inside(z, r.1)
        &&& r.1.rip == pc(z, 0x40)
        &&& keeps(MState { gpr: s.gpr.update(0, d), ..s }, r.1)
        &&& moved(s.mem, r.1.mem, d as int, q as int, n as int)
    }),
{
    hide(dec0);
    hide(code_in);
    hide(cpy_code);
    hide(mapped);
    hide(writable);
    hide(moved);
    hide(fw16);
    hide(fw1);
    hide(bk16);
    hide(bk1);
    hide(wrap);
    let (d, q, n) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    let k = n as nat / 16 * 16;
    let back = wrap(d - q) < n;
    let e = MState { gpr: s.gpr.update(0, d), ..s };
    lemma_len(z);
    cpy_dec(0x0);
    cpy_dec(0x3);
    cpy_dec(0x6);
    cpy_dec(0x9);
    cpy_dec(0xc);
    let t = x_start(z, s);
    let t = x_mov(t, 0x0, Gpr::Rax, rg(Gpr::Rdi), 3);
    let t = x_mov(t, 0x3, Gpr::Rcx, rg(Gpr::Rdi), 3);
    let t = x_alu(t, 0x6, Alu::Sub, Gpr::Rcx, rg(Gpr::Rsi), 3);
    assert(wrap(0x41 - (0x9 + 3 + 2)) == 0x33) by { reveal(wrap); }
    lemma_way(d, q, n as int);
    lemma_wrap2(d as int, 0, 0);
    lemma_wrap2(q as int, 0, 0);
    let t = x_branch(t, 0x9, Alu::Cmp, Gpr::Rcx, rg(Gpr::Rdx), 3, Cond::B, 0x33, 2, back, if back { 0x41 } else { 0xe });
    let head = seq![p(z.at, 0), p(z.at, 3), p(z.at, 6), p(z.at, 9), p(z.at, 0xc), vt(if back { 1 } else { 0 })];
    assert(t.tr =~= head);
    lemma_ranges(s, s, d, q, n as nat, 0, n as nat);
    if back {
        cpy_dec(0x41);
        cpy_dec(0x44);
        let t = x_alu(t, 0x41, Alu::Add, Gpr::Rsi, rg(Gpr::Rdx), 3);
        let t = x_alu(t, 0x44, Alu::Add, Gpr::Rdi, rg(Gpr::Rdx), 3);
        x_done(t);
        let a = t.s;
        let h2 = seq![p(z.at, 0x41), p(z.at, 0x44)];
        assert(t.tr =~= head + h2);
        lemma_ranges(s, a, d, q, n as nat, 0, n as nat);
        lemma_wrap2(d as int, n as int, -n);
        lemma_wrap2(q as int, n as int, -n);
        lemma_wrap2(d as int, n as int, -k);
        lemma_wrap2(q as int, n as int, -k);
        lemma_wrap2(d as int, n - k, k - n);
        lemma_wrap2(q as int, n - k, k - n);
        assert(a.gpr[7] == wrap(d + n) && a.gpr[6] == wrap(q + n));
        let b = bk16_run(z, a, n as nat);
        lemma_ranges(s, b.1, d, q, n as nat, 0, (n - k) as nat);
        let c = bk1_run(z, b.1, (n - k) as nat);
        lemma_mapped_dom(s, q, n as nat);
        lemma_moved(s.mem, b.1.mem, c.1.mem, d as int, q as int, n as int, d + (n - k), q + (n - k), k as int, d as int, q as int, n - k);
        let x1 = bk16(z.at, a.gpr[7], a.gpr[6], n as nat);
        let x2 = bk1(z.at, b.1.gpr[7], b.1.gpr[6], (n - k) as nat);
        lemma_goesa_trans(z, s, a, b.1, t.tr, t.m, x1, b.0);
        lemma_goesa_trans(z, s, b.1, c.1, t.tr + x1, t.m + b.0, x2, c.0);
        assert(t.tr + x1 + x2 =~= cpy_body(z.at, d, q, n));
        assert(keeps(e, a));
        lemma_keeps_trans(e, a, b.1);
        lemma_keeps_trans(e, b.1, c.1);
        (t.m + b.0 + c.0, c.1)
    } else {
        x_done(t);
        let a = t.s;
        lemma_ranges(s, a, d, q, n as nat, 0, n as nat);
        let b = fw16_run(z, a, n as nat);
        lemma_ranges(s, b.1, d, q, n as nat, k, (n - k) as nat);
        lemma_ahead(d, q, n as int, k as int);
        let c = fw1_run(z, b.1, (n - k) as nat);
        lemma_moved_at(b.1.mem, c.1.mem, d as int, q as int, k as int, n - k);
        lemma_mapped_dom(s, q, n as nat);
        lemma_moved(s.mem, b.1.mem, c.1.mem, d as int, q as int, n as int, d as int, q as int, k as int, d + k, q + k, n - k);
        let x1 = fw16(z.at, d, q, n as nat);
        let x2 = fw1(z.at, b.1.gpr[7], b.1.gpr[6], (n - k) as nat);
        lemma_goesa_trans(z, s, a, b.1, t.tr, t.m, x1, b.0);
        lemma_goesa_trans(z, s, b.1, c.1, t.tr + x1, t.m + b.0, x2, c.0);
        assert(t.tr + x1 + x2 =~= cpy_body(z.at, d, q, n));
        assert(keeps(e, a));
        lemma_keeps_trans(e, a, b.1);
        lemma_keeps_trans(e, b.1, c.1);
        (t.m + b.0 + c.0, c.1)
    }
}

/// `memcpy` and `memmove` meet their contract and leak `cpy_leak`.
pub proof fn lemma_cpy(z: Fix, s: MState, f: MemFn) -> (r: (nat, MState))
    requires
        inside(z, s), z.bs == cpy_code(), s.rip == z.at, f is Memcpy || f is Memmove, mem_pre(f, s),
    ensures
        goesa(z, s, r.1, cpy_leak(z.at, s.gpr[4], s.gpr[7], s.gpr[6], s.gpr[2]), r.0), state_ok(r.1), mem_post(f, s, r.1), r.0 >= 1,
{
    hide(dec0);
    hide(code_in);
    hide(cpy_code);
    hide(le_bytes);
    hide(cpy_body);
    let (d, q, n, sp) = (s.gpr[7], s.gpr[6], s.gpr[2], s.gpr[4]);
    let c = copy_run(z, s);
    let e = c.1;
    let x1 = cpy_body(z.at, d, q, n);
    lemma_len(z);
    cpy_dec(0x40);
    let t = x_start(z, e);
    x_ret(t, 0x40, 1);
    let r = after_ret(e);
    let x2 = seq![p(z.at, 0x40), vt0(), Leak::Rd(sp, 8)];
    assert(t.tr + x2 =~= x2);
    lemma_goesa_trans(z, s, e, r, x1, c.0, x2, 1);
    assert forall|k: int| 0 <= k < 8 implies s.mem[#[trigger] wrap(sp + k)] == e.mem[wrap(sp + k)] by {
        assert(!within(wrap(sp + k) as int, d, n));
    }
    lemma_le_same(s.mem, e.mem, sp, 8);
    lemma_le_max(s.mem, sp);
    let e0 = MState { gpr: s.gpr.update(0, d), ..s };
    assert(e.gpr[0] == e0.gpr[0] && e.gpr[3] == e0.gpr[3] && e.gpr[5] == e0.gpr[5]);
    assert forall|j: int| 12 <= j < 16 implies #[trigger] r.gpr[j] == s.gpr[j] by { assert(e.gpr[j] == e0.gpr[j]); }
    (c.0 + 1, r)
}

} // verus!
