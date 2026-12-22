//! `rt_alloc` and `rt_free` proved on their own bytes (`rt_code`, docs/x86/runtime.md §2): their traces, and the runs
//! through `step::run`, at most 25 steps each. Proofs, and the trace specs.
#[cfg(verus_keep_ghost)]
use crate::abi::sysv_ret;
use crate::alloc::*;
#[cfg(verus_keep_ghost)]
use crate::alloc_heap::*;
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::*;
#[cfg(verus_keep_ghost)]
use crate::decode::*;
#[cfg(verus_keep_ghost)]
use crate::grp_alu::*;
#[cfg(verus_keep_ghost)]
use crate::grp_flag::high_bit;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
use crate::mem_run::*;
#[cfg(verus_keep_ghost)]
use crate::mem_tr::*;
#[cfg(verus_keep_ghost)]
use crate::rt_code::*;
#[cfg(verus_keep_ghost)]
use crate::rt_run::*;
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::Env;
use heap::model::*;
use vstd::prelude::*;

verus! {

// ---- the traces ----

/// The class of `(size, align)`, computed: the value BSR scans is a public function of the two.
pub open spec fn leak_cls(at: u64, size: u64, align: u64) -> Seq<Leak> {
    seq![p(at, 0x0), p(at, 0x4), p(at, 0x8), p(at, 0xb), p(at, 0xf), vt(need(size, align)), p(at, 0x13), p(at, 0x17)]
}

pub open spec fn rec_at(hp: u64, size: u64, align: u64) -> u64 { (hp + 64 * cls_of(size, align)) as u64 }

/// `rt_alloc`'s trace, from the records' address, the request and the class's words 0 to 3.
pub open spec fn leak_alloc(at: u64, rsp: u64, hp: u64, size: u64, align: u64, top: u64, stk: u64, bump: u64, end: u64) -> Seq<Leak> {
    let r = rec_at(hp, size, align);
    let head = leak_cls(at, size, align) + seq![p(at, 0x1a), Leak::Rd(r, 8), p(at, 0x1d), Leak::Rd((r + 8) as u64, 8), p(at, 0x21), p(at, 0x24),
        vt(if top == stk { 1 } else { 0 })];
    let next = seq![p(at, 0x31), Leak::Rd((r + 16) as u64, 8), p(at, 0x35), Leak::Rd((r + 24) as u64, 8), p(at, 0x39), p(at, 0x3c),
        vt(if bump == end { 1 } else { 0 })];
    if top != stk {
        head + seq![p(at, 0x26), p(at, 0x2a), Leak::Rd((top - 8) as u64, 8), p(at, 0x2d), Leak::Wr(r, 8), p(at, 0x30), vt0(), Leak::Rd(rsp, 8)]
    } else if bump != end {
        head + next + seq![p(at, 0x3e), Leak::Rd((r + 32) as u64, 8), p(at, 0x42), p(at, 0x45), Leak::Wr((r + 16) as u64, 8), p(at, 0x49), vt0(),
            Leak::Rd(rsp, 8)]
    } else {
        head + next + seq![p(at, 0x4a), p(at, 0x4c), vt0(), Leak::Rd(rsp, 8)]
    }
}

/// `rt_free`'s: the address freed is stored, not leaked.
pub open spec fn leak_free(at: u64, rsp: u64, hp: u64, size: u64, align: u64, top: u64) -> Seq<Leak> {
    let r = rec_at(hp, size, align);
    leak_cls(at, size, align) + seq![p(at, 0x1a), Leak::Rd(r, 8), p(at, 0x1d), Leak::Wr(top, 8), p(at, 0x20), p(at, 0x24), Leak::Wr(r, 8), p(at, 0x27),
        vt0(), Leak::Rd(rsp, 8)]
}

// ---- the class ----

pub proof fn lemma_high_bit(x: nat)
    ensures high_bit(x) == top_bit(x),
    decreases x,
{
    if x > 1 { lemma_high_bit(x / 2); }
}

/// What the class computation gives: the registers `need`, the class times 64, and the record's address.
proof fn lemma_cls_regs(hp: u64, size: u64, align: u64)
    requires size >= 1, align >= 1, hp + 4096 <= u64::MAX,
    ensures
        wrap(size - 1) == size - 1, wrap(align - 1) == align - 1,
        (((size - 1) as u64 | (align - 1) as u64) | 15u64) == need(size, align),
        (((align - 1) as u64 | (size - 1) as u64) | 15u64) == need(size, align),
        need(size, align) != 0,
        high_bit(need(size, align) as nat) == cls_of(size, align),
        3 <= cls_of(size, align) < 64,
        vstd::arithmetic::power2::pow2(6) == 64,
        wrap(hp + 64 * cls_of(size, align)) == rec_at(hp, size, align),
        rec_at(hp, size, align) == hp + 64 * cls_of(size, align),
{
    lemma_cls(size, align);
    lemma_high_bit(need(size, align) as nat);
    vstd::arithmetic::power2::lemma2_to64();
    let (x, y) = ((size - 1) as u64, (align - 1) as u64);
    assert((y | x) | 15 == (x | y) | 15) by (bit_vector);
    assert((x | y) | 15 != 0) by (bit_vector);
}

/// The first seven instructions, the same in both routines but for the registers: `sz` and `al` hold the request.
#[verifier::spinoff_prover]
proof fn cls_run(z: Fix, s: MState, f: AllocFn) -> (t: Tr)
    requires
        inside(z, s), s.rip == z.at, z.bs == (if f is Alloc { alloc_code() } else { free_code() }),
        s.gpr[7] + 4096 <= u64::MAX,
        ({
            let (size, align) = if f is Alloc { (s.gpr[6], s.gpr[2]) } else { (s.gpr[2], s.gpr[1]) };
            size >= 1 && align >= 1
        }),
    ensures
        ok(t), t.z == z, t.s0 == s, t.m == 7, t.s.rip == pc(z, 0x1a),
        ({
            let (size, align) = if f is Alloc { (s.gpr[6], s.gpr[2]) } else { (s.gpr[2], s.gpr[1]) };
            &&& t.tr == leak_cls(z.at, size, align)
            &&& t.s.gpr[7] == rec_at(s.gpr[7], size, align)
        }),
        t.s.gpr.len() == 16, t.s.mem == s.mem, t.s.wr == s.wr, t.s.df == s.df, t.s.xmm == s.xmm,
        forall|j: int| 0 <= j < 16 && j != 1 && j != 2 && j != 7 && !(f is Alloc && j == 6) ==> #[trigger] t.s.gpr[j] == s.gpr[j],
{
    hide(dec0);
    hide(code_in);
    hide(alloc_code);
    hide(free_code);
    hide(need);
    hide(cls_of);
    hide(high_bit);
    hide(rec_at);
    let (sz, al) = if f is Alloc { (Gpr::Rsi, Gpr::Rdx) } else { (Gpr::Rdx, Gpr::Rcx) };
    let (size, align, hp) = (gv(s, sz), gv(s, al), s.gpr[7]);
    lemma_cls_regs(hp, size, align);
    assert(pc(z, 0) == z.at);
    assert forall|o: int| o == 0 || o == 4 || o == 8 || o == 0xb || o == 0xf || o == 0x13 || o == 0x17 implies
        0 <= o && o + 15 <= z.bs.len() && dec0(#[trigger] at15(z.bs, o)) == Some(if f is Alloc { alloc_i(o) } else { free_i(o) }) by {
        if f is Alloc { alloc_dec(o); } else { free_dec(o); }
    }
    let t0 = x_start(z, s);
    let _ = at15(z.bs, 0);
    let t1 = x_alu(t0, 0x0, Alu::Sub, sz, Opnd::Imm(1), 4);
    let _ = at15(z.bs, 4);
    let t2 = x_alu(t1, 0x4, Alu::Sub, al, Opnd::Imm(1), 4);
    let _ = at15(z.bs, 8);
    let t3 = x_alu(t2, 0x8, Alu::Or, sz, rg(al), 3);
    let _ = at15(z.bs, 0xb);
    let t4 = x_alu(t3, 0xb, Alu::Or, sz, Opnd::Imm(0xf), 4);
    assert(gv(t4.s, sz) == need(size, align)) by { reveal(need); }
    let _ = at15(z.bs, 0xf);
    let t5 = x_bsr(t4, 0xf, Gpr::Rcx, sz, 4);
    let _ = at15(z.bs, 0x13);
    let t6 = x_shl(t5, 0x13, Gpr::Rcx, 6, 4);
    let _ = at15(z.bs, 0x17);
    let t7 = x_alu(t6, 0x17, Alu::Add, Gpr::Rdi, rg(Gpr::Rcx), 3);
    assert(t7.tr =~= leak_cls(z.at, size, align));
    t7
}

/// Word `j` of the record as a load at `rdi + 8 j` reads it.
proof fn lemma_rec_word(s0: MState, t: MState, hp: u64, b: int, j: int)
    requires
        rw_range(s0, hp as int, 4096), 0 <= b < 64, 0 <= j < 8, t.mem == s0.mem, t.wr == s0.wr, t.gpr[7] == hp + 64 * b, hp + 4096 <= u64::MAX,
    ensures
        wrap(t.gpr[7] + 8 * j) == t.gpr[7] + 8 * j,
        mapped(t, (t.gpr[7] + 8 * j) as u64, 8), writable(t, (t.gpr[7] + 8 * j) as u64, 8),
        le_bytes(t.mem, (t.gpr[7] + 8 * j) as u64, 8) as u64 == rec_w(s0, hp, b, j),
{
    lemma_rw_part(s0, hp as int, 4096, 64 * b + 8 * j, 8);
}

/// The return address stays: the allocator writes only its own bytes.
proof fn lemma_ret_kept(s: MState, m2: Map<u64, u8>, hp: u64)
    requires
        forall|k: int| 0 <= k < 8 ==> !own(s, hp, #[trigger] wrap(s.gpr[4] + k) as int),
        mapped(s, s.gpr[4], 8),
        forall|a: u64| s.mem.dom().contains(a) && !own(s, hp, a as int) ==> #[trigger] m2[a] == s.mem[a],
    ensures le_bytes(m2, s.gpr[4], 8) == le_bytes(s.mem, s.gpr[4], 8),
{
    assert forall|k: int| 0 <= k < 8 implies s.mem[#[trigger] wrap(s.gpr[4] + k)] == m2[wrap(s.gpr[4] + k)] by {}
    lemma_le_same(s.mem, m2, s.gpr[4], 8);
}

/// The history clause of the postcondition.
proof fn lemma_hist(f: AllocFn, s: MState, s2: MState, hp: u64, r: Req)
    requires
        view(s2, hp) == step(view(s, hp), r).0, f is Alloc ==> s2.gpr[0] == step(view(s, hp), r).1,
    ensures
        forall|h0: HeapV, rs: Seq<Req>| #[trigger] replay(h0, rs) == view(s, hp) ==>
            view(s2, hp) == replay(h0, rs.push(r)) && (f is Alloc ==> s2.gpr[0] == answer(h0, rs, r)),
{
    assert forall|h0: HeapV, rs: Seq<Req>| #[trigger] replay(h0, rs) == view(s, hp) implies
        view(s2, hp) == replay(h0, rs.push(r)) && (f is Alloc ==> s2.gpr[0] == answer(h0, rs, r)) by {
        lemma_replay_push(h0, rs, r);
    }
}

/// `heap_ok` reads memory and permissions only.
proof fn lemma_regs(s: MState, t: MState, hp: u64)
    requires t.mem == s.mem, t.wr == s.wr,
    ensures
        heap_ok(t, hp) == heap_ok(s, hp), view(t, hp) == view(s, hp),
        forall|a: int| #[trigger] own(t, hp, a) == own(s, hp, a),
        forall|b: int, j: int| #[trigger] rec_w(t, hp, b, j) == rec_w(s, hp, b, j),
{
    assert forall|b: int| #[trigger] class_v(t, hp, b) == class_v(s, hp, b) by {
        assert(class_v(t, hp, b).free =~= class_v(s, hp, b).free);
    }
    assert(view(t, hp) =~= view(s, hp));
    assert forall|a: int| #[trigger] own(t, hp, a) == own(s, hp, a) by {
        assert forall|d: int| #[trigger] in_stk(t, hp, d, a) == in_stk(s, hp, d, a) by {}
        if own(s, hp, a) && !(hp <= a < hp + 4096) {
            let d = choose|d: int| 0 <= d < 64 && #[trigger] in_stk(s, hp, d, a);
            assert(in_stk(t, hp, d, a));
        }
    }
    if heap_ok(s, hp) {
        assert forall|b: int| 0 <= b < 64 implies #[trigger] cls_rep(t, hp, b) by { assert(cls_rep(s, hp, b)); }
        assert forall|b: int, d: int| 0 <= b < 64 && 0 <= d < 64 implies #[trigger] cls_apart(t, hp, b, d) by { assert(cls_apart(s, hp, b, d)); }
    }
    if heap_ok(t, hp) {
        assert forall|b: int| 0 <= b < 64 implies #[trigger] cls_rep(s, hp, b) by { assert(cls_rep(t, hp, b)); }
        assert forall|b: int, d: int| 0 <= b < 64 && 0 <= d < 64 implies #[trigger] cls_apart(s, hp, b, d) by { assert(cls_apart(t, hp, b, d)); }
    }
}

/// `t` is the run up to the branch on an empty stack.
pub open spec fn split(z: Fix, s: MState, t: Tr) -> bool {
    let (hp, size, align) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    let b = cls_of(size, align);
    let r = rec_at(hp, size, align);
    let (top, stk) = (rec_w(s, hp, b, 0), rec_w(s, hp, b, 1));
    &&& ok(t) && t.z == z && t.s0 == s && t.m == 11
    &&& t.s.rip == pc(z, if top == stk { 0x31int } else { 0x26 })
    &&& t.tr == leak_cls(z.at, size, align) + seq![p(z.at, 0x1a), Leak::Rd(r, 8), p(z.at, 0x1d), Leak::Rd((r + 8) as u64, 8), p(z.at, 0x21),
        p(z.at, 0x24), vt(if top == stk { 1 } else { 0 })]
    &&& t.s.gpr[7] == r && r == hp + 64 * b && 3 <= b < 64 && t.s.gpr[1] == top && hp + 4096 <= u64::MAX
    &&& like(s, t.s)
    &&& t.s.mem == s.mem
}

/// What the routines leave alone but the heap: the permissions, the vectors, `rsp` and the registers a callee saves.
pub open spec fn like(s: MState, t: MState) -> bool {
    &&& state_ok(t)
    &&& t.wr == s.wr && t.df == s.df
    &&& t.gpr[3] == s.gpr[3] && t.gpr[4] == s.gpr[4] && t.gpr[5] == s.gpr[5]
    &&& forall|j: int| 12 <= j < 16 ==> #[trigger] t.gpr[j] == s.gpr[j]
}

/// `rt_alloc` as entered.
pub open spec fn entered(z: Fix, s: MState, f: AllocFn) -> bool {
    &&& inside(z, s) && s.rip == z.at && z.sp == s.gpr[4] && z.ret == le_bytes(s.mem, s.gpr[4], 8)
    &&& z.bs == (if f is Alloc { alloc_code() } else { free_code() })
    &&& alloc_pre(f, s)
}

#[verifier::spinoff_prover]
proof fn alloc_head(z: Fix, s: MState) -> (t: Tr)
    requires entered(z, s, AllocFn::Alloc),
    ensures split(z, s, t),
{
    hide(dec0);
    hide(code_in);
    hide(alloc_code);
    hide(need);
    hide(cls_of);
    hide(mapped);
    hide(writable);
    hide(le_bytes);
    hide(rec_w);
    hide(cls_rep);
    hide(cls_apart);
    hide(heap_inv);
    hide(leak_cls);
    let (hp, size, align) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    let b = cls_of(size, align);
    lemma_cls_regs(hp, size, align);
    let t0 = cls_run(z, s, AllocFn::Alloc);
    alloc_dec(0x1a);
    alloc_dec(0x1d);
    alloc_dec(0x21);
    alloc_dec(0x24);
    lemma_rec_word(s, t0.s, hp, b, 0);
    let t1 = x_ldd(t0, 0x1a, Gpr::Rcx, Gpr::Rdi, 0, 3);
    lemma_rec_word(s, t1.s, hp, b, 1);
    let t2 = x_ldd(t1, 0x1d, Gpr::Rdx, Gpr::Rdi, 8, 4);
    let e = rec_w(s, hp, b, 0) == rec_w(s, hp, b, 1);
    let t3 = x_breq(t2, 0x21, Gpr::Rcx, Gpr::Rdx, 3, 0xb, 2, e, if e { 0x31 } else { 0x26 });
    let r = rec_at(hp, size, align);
    assert(t3.tr =~= leak_cls(z.at, size, align) + seq![p(z.at, 0x1a), Leak::Rd(r, 8), p(z.at, 0x1d), Leak::Rd((r + 8) as u64, 8), p(z.at, 0x21),
        p(z.at, 0x24), vt(if e { 1 } else { 0 })]);
    t3
}

/// What a finished run gives: `alloc_post`, and the trace.
pub open spec fn done(z: Fix, f: AllocFn, s: MState, m: nat, r: MState) -> bool {
    let v = alloc_pubs(f, s);
    &&& m <= 25
    &&& goes(z, s, r, alloc_leak(f, z.at, s.gpr[4], v), m)
    &&& r.rip == z.ret && r.gpr[4] == wrap(z.sp + 8)
    &&& alloc_post(f, s, r)
}

/// The bytes that changed are the allocator's.
pub open spec fn only_own(s: MState, t: MState, hp: u64) -> bool {
    &&& t.mem.dom() == s.mem.dom()
    &&& forall|a: u64| s.mem.dom().contains(a) && !own(s, hp, a as int) ==> #[trigger] t.mem[a] == s.mem[a]
}

/// `alloc_post` for the state `after_ret(t)` from what the heap became.
#[verifier::spinoff_prover]
proof fn lemma_post(f: AllocFn, s: MState, t: MState)
    requires
        alloc_pre(f, s), like(s, t), only_own(s, t, s.gpr[7]),
        heap_ok(t, s.gpr[7]), forall|a: int| #[trigger] own(t, s.gpr[7], a) == own(s, s.gpr[7], a),
        view(t, s.gpr[7]) == step(view(s, s.gpr[7]), req_of(f, s)).0,
        f is Alloc ==> t.gpr[0] == step(view(s, s.gpr[7]), req_of(f, s)).1,
    ensures
        alloc_post(f, s, after_ret(t)), mapped(t, t.gpr[4], 8), after_ret(t).rip == le_bytes(s.mem, s.gpr[4], 8),
{
    hide(heap_ok);
    hide(own);
    hide(view);
    hide(le_bytes);
    hide(step);
    hide(served);
    hide(live);
    hide(heap_inv);
    let hp = s.gpr[7];
    lemma_ret_kept(s, t.mem, hp);
    lemma_le_max(s.mem, s.gpr[4]);
    let r = after_ret(t);
    lemma_regs(t, r, hp);
    assert(heap_inv(view(s, hp))) by { reveal(heap_ok); }
    theorem_served(view(s, hp), req_of(f, s));
    lemma_hist(f, s, r, hp, req_of(f, s));
}

#[verifier::spinoff_prover]
proof fn alloc_pop(z: Fix, s: MState, t: Tr) -> (r: (nat, MState))
    requires
        entered(z, s, AllocFn::Alloc), split(z, s, t),
        rec_w(s, s.gpr[7], cls_of(s.gpr[6], s.gpr[2]), 0) != rec_w(s, s.gpr[7], cls_of(s.gpr[6], s.gpr[2]), 1),
    ensures done(z, AllocFn::Alloc, s, r.0, r.1),
{
    hide(dec0);
    hide(code_in);
    hide(alloc_code);
    hide(need);
    hide(cls_of);
    hide(mapped);
    hide(writable);
    hide(le_bytes);
    hide(put_bytes);
    hide(heap_inv);
    hide(leak_cls);
    hide(view);
    hide(alloc_post);
    hide(rec_w);
    hide(h_alloc);
    hide(heap_ok);
    let (hp, size, align) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    let b = cls_of(size, align);
    let r = rec_at(hp, size, align);
    let (top, stk) = (rec_w(s, hp, b, 0), rec_w(s, hp, b, 1));
    assert(rw_range(s, hp as int, 4096) && cls_rep(s, hp, b)) by { reveal(heap_ok); }
    lemma_rw_part(s, stk as int, stk_len(s, hp, b), top - 8 - stk, 8);
    alloc_dec(0x26);
    alloc_dec(0x2a);
    alloc_dec(0x2d);
    alloc_dec(0x30);
    let t1 = x_alu(t, 0x26, Alu::Sub, Gpr::Rcx, Opnd::Imm(8), 4);
    let top2 = (top - 8) as u64;
    assert(t1.s.gpr[1] == top2);
    assert(mapped(t1.s, top2, 8)) by { reveal(mapped); }
    let t2 = x_ldd(t1, 0x2a, Gpr::Rax, Gpr::Rcx, 0, 3);
    lemma_rec_word(s, t2.s, hp, b, 0);
    let t3 = x_std(t2, 0x2d, Gpr::Rdi, 0, Gpr::Rcx, 3);
    lemma_rw_part(s, hp as int, 4096, 64 * b, 8);
    lemma_word_put(s, t3.s, r, top2);
    lemma_pop(s, t3.s, hp, size, align);
    assert(t3.s.gpr[0] == word(s, top - 8));
    assert(like(s, t3.s) && only_own(s, t3.s, hp));
    lemma_post(AllocFn::Alloc, s, t3.s);
    x_ret(t3, 0x30, 1);
    let v = alloc_pubs(AllocFn::Alloc, s);
    assert(t3.tr + seq![p(z.at, 0x30), vt0(), Leak::Rd(s.gpr[4], 8)] =~= alloc_leak(AllocFn::Alloc, z.at, s.gpr[4], v));
    ((t3.m + 1) as nat, after_ret(t3.s))
}

/// The empty stack: up to the branch on an area used up.
#[verifier::spinoff_prover]
proof fn alloc_next(z: Fix, s: MState, t: Tr) -> (u: Tr)
    requires
        entered(z, s, AllocFn::Alloc), split(z, s, t),
        rec_w(s, s.gpr[7], cls_of(s.gpr[6], s.gpr[2]), 0) == rec_w(s, s.gpr[7], cls_of(s.gpr[6], s.gpr[2]), 1),
    ensures ({
        let (hp, size, align) = (s.gpr[7], s.gpr[6], s.gpr[2]);
        let b = cls_of(size, align);
        let r = rec_at(hp, size, align);
        let (bump, end) = (rec_w(s, hp, b, 2), rec_w(s, hp, b, 3));
        &&& ok(u) && u.z == z && u.s0 == s && u.m == 15
        &&& u.s.rip == pc(z, if bump == end { 0x4aint } else { 0x3e })
        &&& u.tr == t.tr + seq![p(z.at, 0x31), Leak::Rd((r + 16) as u64, 8), p(z.at, 0x35), Leak::Rd((r + 24) as u64, 8), p(z.at, 0x39),
            p(z.at, 0x3c), vt(if bump == end { 1 } else { 0 })]
        &&& u.s.gpr[7] == r && u.s.gpr[0] == bump && like(s, u.s) && u.s.mem == s.mem
    }),
{
    hide(dec0);
    hide(code_in);
    hide(alloc_code);
    hide(need);
    hide(cls_of);
    hide(mapped);
    hide(writable);
    hide(le_bytes);
    hide(heap_inv);
    hide(leak_cls);
    hide(view);
    hide(rec_w);
    hide(heap_ok);
    let (hp, size, align) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    let b = cls_of(size, align);
    let r = rec_at(hp, size, align);
    assert(rw_range(s, hp as int, 4096)) by { reveal(heap_ok); }
    alloc_dec(0x31);
    alloc_dec(0x35);
    alloc_dec(0x39);
    alloc_dec(0x3c);
    lemma_rec_word(s, t.s, hp, b, 2);
    let t1 = x_ldd(t, 0x31, Gpr::Rax, Gpr::Rdi, 16, 4);
    lemma_rec_word(s, t1.s, hp, b, 3);
    let t2 = x_ldd(t1, 0x35, Gpr::Rcx, Gpr::Rdi, 24, 4);
    let e = rec_w(s, hp, b, 2) == rec_w(s, hp, b, 3);
    let t3 = x_breq(t2, 0x39, Gpr::Rax, Gpr::Rcx, 3, 0xc, 2, e, if e { 0x4a } else { 0x3e });
    assert(t3.tr =~= t.tr + seq![p(z.at, 0x31), Leak::Rd((r + 16) as u64, 8), p(z.at, 0x35), Leak::Rd((r + 24) as u64, 8), p(z.at, 0x39),
        p(z.at, 0x3c), vt(if e { 1 } else { 0 })]);
    t3
}

#[verifier::spinoff_prover]
proof fn alloc_empty(z: Fix, s: MState, t: Tr) -> (r: (nat, MState))
    requires
        entered(z, s, AllocFn::Alloc), split(z, s, t),
        rec_w(s, s.gpr[7], cls_of(s.gpr[6], s.gpr[2]), 0) == rec_w(s, s.gpr[7], cls_of(s.gpr[6], s.gpr[2]), 1),
    ensures done(z, AllocFn::Alloc, s, r.0, r.1),
{
    hide(dec0);
    hide(code_in);
    hide(alloc_code);
    hide(need);
    hide(cls_of);
    hide(mapped);
    hide(writable);
    hide(le_bytes);
    hide(put_bytes);
    hide(heap_inv);
    hide(leak_cls);
    hide(view);
    hide(alloc_post);
    hide(rec_w);
    hide(h_alloc);
    hide(heap_ok);
    let (hp, size, align) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    let b = cls_of(size, align);
    let r = rec_at(hp, size, align);
    let (bump, end) = (rec_w(s, hp, b, 2), rec_w(s, hp, b, 3));
    let v = alloc_pubs(AllocFn::Alloc, s);
    let u = alloc_next(z, s, t);
    assert(rw_range(s, hp as int, 4096)) by { reveal(heap_ok); }
    if bump == end {
        alloc_dec(0x4a);
        alloc_dec(0x4c);
        let t1 = x_zero(u, 0x4a, 2);
        lemma_none(s, hp, size, align);
        lemma_regs(s, t1.s, hp);
        lemma_post(AllocFn::Alloc, s, t1.s);
        x_ret(t1, 0x4c, 1);
        assert(t1.tr + seq![p(z.at, 0x4c), vt0(), Leak::Rd(s.gpr[4], 8)] =~= alloc_leak(AllocFn::Alloc, z.at, s.gpr[4], v));
        ((t1.m + 1) as nat, after_ret(t1.s))
    } else {
        alloc_dec(0x3e);
        alloc_dec(0x42);
        alloc_dec(0x45);
        alloc_dec(0x49);
        lemma_rec_word(s, u.s, hp, b, 4);
        let t1 = x_ldd(u, 0x3e, Gpr::Rcx, Gpr::Rdi, 32, 4);
        let t2 = x_alu(t1, 0x42, Alu::Add, Gpr::Rcx, rg(Gpr::Rax), 3);
        let w = wrap(rec_w(s, hp, b, 4) + bump);
        assert(t2.s.gpr[1] == w);
        lemma_rec_word(s, t2.s, hp, b, 2);
        let t3 = x_std(t2, 0x45, Gpr::Rdi, 16, Gpr::Rcx, 4);
        lemma_rw_part(s, hp as int, 4096, 64 * b + 16, 8);
        lemma_word_put(s, t3.s, (r + 16) as u64, w);
        lemma_bump(s, t3.s, hp, size, align);
        assert(like(s, t3.s) && only_own(s, t3.s, hp));
        lemma_post(AllocFn::Alloc, s, t3.s);
        x_ret(t3, 0x49, 1);
        assert(t3.tr + seq![p(z.at, 0x49), vt0(), Leak::Rd(s.gpr[4], 8)] =~= alloc_leak(AllocFn::Alloc, z.at, s.gpr[4], v));
        ((t3.m + 1) as nat, after_ret(t3.s))
    }
}

/// **`rt_alloc`**, from its entry to its return.
pub proof fn lemma_alloc(z: Fix, s: MState) -> (r: (nat, MState))
    requires entered(z, s, AllocFn::Alloc),
    ensures done(z, AllocFn::Alloc, s, r.0, r.1),
{
    hide(entered);
    hide(split);
    hide(done);
    let t = alloc_head(z, s);
    let b = cls_of(s.gpr[6], s.gpr[2]);
    if rec_w(s, s.gpr[7], b, 0) != rec_w(s, s.gpr[7], b, 1) { alloc_pop(z, s, t) } else { alloc_empty(z, s, t) }
}

/// **`rt_free`**, from its entry to its return.
#[verifier::spinoff_prover]
pub proof fn lemma_free(z: Fix, s: MState) -> (r: (nat, MState))
    requires entered(z, s, AllocFn::Free),
    ensures done(z, AllocFn::Free, s, r.0, r.1),
{
    hide(dec0);
    hide(code_in);
    hide(free_code);
    hide(need);
    hide(cls_of);
    hide(mapped);
    hide(writable);
    hide(le_bytes);
    hide(put_bytes);
    hide(heap_inv);
    hide(leak_cls);
    hide(view);
    hide(alloc_post);
    hide(rec_w);
    hide(h_free);
    hide(heap_ok);
    hide(live);
    let (hp, ptr, size, align) = (s.gpr[7], s.gpr[6], s.gpr[2], s.gpr[1]);
    let b = cls_of(size, align);
    let r = rec_at(hp, size, align);
    let top = rec_w(s, hp, b, 0);
    let v = alloc_pubs(AllocFn::Free, s);
    assert(rw_range(s, hp as int, 4096)) by { reveal(heap_ok); }
    lemma_cls_regs(hp, size, align);
    lemma_push_room(s, hp, ptr, size, align);
    free_dec(0x1a);
    free_dec(0x1d);
    free_dec(0x20);
    free_dec(0x24);
    free_dec(0x27);
    let t0 = cls_run(z, s, AllocFn::Free);
    lemma_rec_word(s, t0.s, hp, b, 0);
    let t1 = x_ldd(t0, 0x1a, Gpr::Rcx, Gpr::Rdi, 0, 3);
    lemma_rw_part(s, top as int, 8, 0, 8);
    assert(mapped(t1.s, top, 8) && writable(t1.s, top, 8)) by { reveal(mapped); reveal(writable); }
    assert(gv(t1.s, Gpr::Rcx) == top);
    assert(ad(t1.s, Gpr::Rcx, 0) == top);
    assert(mapped(t1.s, ad(t1.s, Gpr::Rcx, 0), 8) && writable(t1.s, ad(t1.s, Gpr::Rcx, 0), 8));
    let t2 = x_std(t1, 0x1d, Gpr::Rcx, 0, Gpr::Rsi, 3);
    lemma_word_put(s, t2.s, top, ptr);
    let t3 = x_alu(t2, 0x20, Alu::Add, Gpr::Rcx, Opnd::Imm(8), 4);
    lemma_rw_part(t3.s, hp as int, 4096, 64 * b, 8);
    let t4 = x_std(t3, 0x24, Gpr::Rdi, 0, Gpr::Rcx, 3);
    lemma_word_put(t3.s, t4.s, r, wrap(top + 8));
    assert(word_put(t2.s, t4.s, r as int, wrap(top + 8)));
    lemma_push_free(s, t2.s, t4.s, hp, ptr, size, align);
    assert(only_own(s, t4.s, hp)) by {
        assert forall|a: u64| s.mem.dom().contains(a) && !own(s, hp, a as int) implies #[trigger] t4.s.mem[a] == s.mem[a] by {
            if top <= a < top + 8 { assert(in_stk(s, hp, b, a as int)); }
            assert(t4.s.mem[a] == t2.s.mem[a]);
        }
    }
    assert(like(s, t4.s));
    lemma_post(AllocFn::Free, s, t4.s);
    x_ret(t4, 0x27, 1);
    assert(t4.tr + seq![p(z.at, 0x27), vt0(), Leak::Rd(s.gpr[4], 8)] =~= alloc_leak(AllocFn::Free, z.at, s.gpr[4], v));
    ((t4.m + 1) as nat, after_ret(t4.s))
}

} // verus!
