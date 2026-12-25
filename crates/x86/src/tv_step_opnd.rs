//! Operands for `tv_step`: addresses as terms, stack loads and stores, reads and writes at each width.
use crate::abi::Layout;
use crate::isa::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::tv_step_base::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

pub const FUEL: u8 = 8;

pub open spec fn wn(w: Width) -> u8 {
    match w { Width::W1 => 1, Width::W2 => 2, Width::W4 => 4, _ => 8 }
}

pub fn wn_x(w: Width) -> (r: u8)
    requires !(w is W16),
    ensures r == wn(w), n_ok(r), bmod(r) == wmod(w), r as nat == width_bytes(w),
{
    match w { Width::W1 => 1, Width::W2 => 2, Width::W4 => 4, _ => 8 }
}

pub fn gix(r: Gpr) -> (i: usize)
    ensures i == gpr_index(r), i < 16,
{
    match r {
        Gpr::Rax => 0, Gpr::Rcx => 1, Gpr::Rdx => 2, Gpr::Rbx => 3, Gpr::Rsp => 4, Gpr::Rbp => 5, Gpr::Rsi => 6,
        Gpr::Rdi => 7, Gpr::R8 => 8, Gpr::R9 => 9, Gpr::R10 => 10, Gpr::R11 => 11, Gpr::R12 => 12, Gpr::R13 => 13,
        Gpr::R14 => 14, Gpr::R15 => 15,
    }
}

/// The 64-bit pattern of a signed immediate or displacement.
pub fn i2u(k: i64) -> (r: u64)
    ensures r == wrap(k as int),
{
    if k >= 0 {
        k as u64
    } else {
        let m: u64 = (-(k + 1)) as u64;
        u64::MAX - m
    }
}

pub proof fn lemma_pows()
    ensures
        pow2(7) == 0x80, pow2(8) == 0x100, pow2(15) == 0x8000, pow2(16) == 0x1_0000, pow2(31) == 0x8000_0000,
        pow2(32) == 0x1_0000_0000, pow2(63) == 0x8000_0000_0000_0000, pow2(64) == 0x1_0000_0000_0000_0000,
{
    lemma2_to64();
    lemma2_to64_rest();
}

// ---- addresses ----

/// The address of a base-index operand, as a term.
pub fn sym_ea(a: &mut Arena, stk: u64, m: &MS, mm: Mem) -> (t: usize)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), !mm.rip,
    ensures
        grew(*old(a), *final(a), t),
        forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
            #![trigger rel(old(a).ns@, q, lay, s0, *m, stk, s), ea(s, mm, next)]
            rel(old(a).ns@, q, lay, s0, *m, stk, s) ==> val(final(a).ns@, q, t) == ea(s, mm, next),
{
    hide(op_val);
    let ghost a0 = *a;
    let base = match mm.base {
        Some(r) => {
            let i = gix(r);
            proof { assert(m.g@[i as int] < a.ns@.len()); }
            m.g[i]
        },
        None => konst(a, 0),
    };
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let sum = match mm.index {
        Some(r) => {
            let i = gix(r);
            proof { assert(m.g@[i as int] < a0.ns@.len()); }
            let x = bin_c(a, Op::Mul, m.g[i], mm.scale as u64, FUEL);
            let ghost a2 = *a;
            proof { lemma_ext(a1, a2); }
            bin(a, Op::Add, base, x, FUEL)
        },
        None => base,
    };
    let ghost a3 = *a;
    let d = i2u(mm.disp);
    let t = bin_c(a, Op::Add, sum, d, FUEL);
    proof {
        lemma_ext_trans(a0, a1, a3);
        lemma_ext_trans(a0, a3, *a);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
            #![trigger rel(a0.ns@, q, lay, s0, *m, stk, s), ea(s, mm, next)]
            rel(a0.ns@, q, lay, s0, *m, stk, s) implies val(a.ns@, q, t) == ea(s, mm, next) by {
            let b: int = match mm.base { Some(r) => s.gpr[gpr_index(r) as int] as int, None => 0 };
            let x: int = match mm.index { Some(r) => s.gpr[gpr_index(r) as int] as int * mm.scale as int, None => 0 };
            assert(val(a1.ns@, q, base) == b) by {
                if let Some(r) = mm.base {
                    assert(s.gpr[gpr_index(r) as int] == val(a0.ns@, q, m.g@[gpr_index(r) as int]));
                }
            }
            assert(val(a3.ns@, q, sum) == wrap(b + x)) by {
                reveal(op_val);
                if let Some(r) = mm.index {
                    assert(s.gpr[gpr_index(r) as int] == val(a0.ns@, q, m.g@[gpr_index(r) as int]));
                    assert(a0.has(m.g@[gpr_index(r) as int]));
                    lemma_add_wrap_r(b, x);
                }
            }
            reveal(op_val);
            lemma_add_wrap_l(b + x, mm.disp as int);
            lemma_add_wrap_r(wrap(b + x) as int, mm.disp as int);
        }
    }
    t
}

pub proof fn lemma_add_wrap_l(x: int, y: int)
    ensures wrap(wrap(x) + y) == wrap(x + y),
{
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_add_mod_noop(x, y, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(x % m, y, m);
    vstd::arithmetic::div_mod::lemma_mod_twice(x, m);
}

pub proof fn lemma_add_wrap_r(x: int, y: int)
    ensures wrap(x + wrap(y)) == wrap(x + y),
{
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_add_mod_noop(x, y, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(x, y % m, m);
    vstd::arithmetic::div_mod::lemma_mod_twice(y, m);
}

/// `c` with `t == rsp0 + c`, for a term that says so.
pub fn resolve(a: &Arena, t: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(t),
    ensures r matches Some(c) ==> forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a.ns@, q, t) == wrap(q.vars[3] + c),
{
    match a.ns[t] {
        Node::Var(k) => if k == V_RSP { Some(0) } else { None },
        Node::Bin(Op::Add, x, y) => {
            proof { lemma_node_bin(*a, t, Op::Add, x, y); }
            match (a.ns[x], a.ns[y]) {
                (Node::Var(k), Node::Const(c)) => if k == V_RSP {
                    proof {
                        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, t) == wrap(q.vars[3] + c) by {
                            assert(val(a.ns@, q, x) == q.vars[3]);
                            assert(val(a.ns@, q, y) == c);
                        }
                    }
                    Some(c)
                } else {
                    None
                },
                _ => None,
            }
        },
        _ => None,
    }
}

// ---- the stack ----

/// A narrower load at the same address is the low bytes.
pub proof fn lemma_le_low(m: Map<u64, u8>, a: u64, n: nat, k: nat)
    requires n <= k,
    ensures le_bytes(m, a, n) == le_bytes(m, a, k) % (pow2(8 * n) as int) as nat,
    decreases n,
{
    lemma_pow2_pos(8 * n);
    if n == 0 {
        lemma2_to64();
    } else {
        lemma_le_low(m, wrap(a + 1), (n - 1) as nat, (k - 1) as nat);
        let (x, y) = (le_bytes(m, wrap(a + 1), (n - 1) as nat), le_bytes(m, wrap(a + 1), (k - 1) as nat));
        let p = pow2((8 * (n - 1)) as nat) as int;
        lemma_pow2_pos((8 * (n - 1)) as nat);
        assert(pow2(8 * n) == 0x100 * p) by {
            lemma_pow2_adds(8, (8 * (n - 1)) as nat);
            lemma2_to64();
        }
        let b = m[a] as int;
        let h = y as int / p;
        assert(y as int == p * h + x) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(y as int, p);
        }
        assert(b + 0x100 * (y as int) == (0x100 * p) * h + (b + 0x100 * x)) by (nonlinear_arith)
            requires y as int == p * h + x;
        crate::xops::lemma_le_bound(m, wrap(a + 1), (n - 1) as nat);
        assert(0 <= b + 0x100 * x < 0x100 * p);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(b + 0x100 * (y as int), 0x100 * p, h, b + 0x100 * x);
    }
}

/// The bytes of a store read back as the value's low bytes.
proof fn lemma_le_put(m: Map<u64, u8>, a: u64, n: nat, v: nat)
    requires a + n <= u64::MAX, forall|k: int| 0 <= k < n ==> m.dom().contains(#[trigger] wrap(a + k)),
    ensures le_bytes(put_bytes(m, a, n, v), a, n) == v % (pow2(8 * n) as int) as nat,
    decreases n,
{
    lemma_pow2_pos(8 * n);
    if n == 0 {
        lemma2_to64();
    } else {
        let m1 = m.insert(a, (v % 0x100) as u8);
        let a1 = wrap(a + 1);
        assert(a1 == a + 1);
        assert(wrap(a + 0) == a);
        assert(m1.dom() =~= m.dom());
        assert forall|k: int| 0 <= k < n - 1 implies m1.dom().contains(#[trigger] wrap(a1 + k)) by {
            assert(wrap(a1 + k) == wrap(a + (k + 1)));
        }
        lemma_le_put(m1, a1, (n - 1) as nat, v / 0x100);
        crate::mem_run::lemma_put_frame(m1, a1, (n - 1) as nat, v / 0x100);
        let p = pow2((8 * (n - 1)) as nat) as int;
        lemma_pow2_pos((8 * (n - 1)) as nat);
        assert(pow2(8 * n) == 0x100 * p) by {
            lemma_pow2_adds(8, (8 * (n - 1)) as nat);
            lemma2_to64();
        }
        assert(put_bytes(m1, a1, (n - 1) as nat, v / 0x100)[a] == (v % 0x100) as u8);
        vstd::arithmetic::div_mod::lemma_mod_breakdown(v as int, 0x100, p);
    }
}

pub open spec fn disjoint(off: u64, n: int, k: Slot) -> bool { k.off - k.n >= off || off - n >= k.off }

/// The slots that survive a store of `n` bytes at `off`.
fn drop_over(v: &Vec<Slot>, off: u64, n: u8, Ghost(ns): Ghost<Seq<Node>>, Ghost(stk): Ghost<u64>) -> (r: Vec<Slot>)
    requires
        forall|i: int| 0 <= i < v@.len() ==> slot_in(ns, stk, #[trigger] v@[i]), n <= off,
    ensures
        forall|j: int| 0 <= j < r@.len() ==> v@.contains(#[trigger] r@[j]) && disjoint(off, n as int, r@[j]) && slot_in(ns, stk, r@[j]),
{
    let mut out: Vec<Slot> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(), n <= off, forall|i: int| 0 <= i < v@.len() ==> slot_in(ns, stk, #[trigger] v@[i]),
            forall|j: int| 0 <= j < out@.len() ==> v@.contains(#[trigger] out@[j]) && disjoint(off, n as int, out@[j]) && slot_in(ns, stk, out@[j]),
        decreases v@.len() - i,
    {
        let k = v[i];
        proof { assert(slot_in(ns, stk, v@[i as int])); }
        if k.off - k.n as u64 >= off || off - n as u64 >= k.off {
            out.push(k);
            proof { assert(v@.contains(k)) by { assert(v@[i as int] == k); } }
        }
        i += 1;
    }
    out
}

/// `[rsp0 - off, rsp0 - off + n)` is inside the callee's stack.
pub open spec fn in_stk(stk: u64, off: u64, n: u8) -> bool { n <= off <= stk }

/// The stack bytes of `n` at `rsp0 - off` are mapped and writable.
pub proof fn lemma_stk_ok(lay: Layout, s0: MState, s: MState, off: u64, n: u8)
    requires mem_rel(lay, s0, s), n <= off <= lay.stk, n_ok(n),
    ensures
        mapped(s, (lay.rsp - off) as u64, n as nat), writable(s, (lay.rsp - off) as u64, n as nat),
        wrap(lay.rsp + wrap(-off)) == lay.rsp - off,
{
    let ad = (lay.rsp - off) as u64;
    assert forall|j: int| 0 <= j < n implies s.mem.dom().contains(#[trigger] wrap(ad + j)) by {
        assert(wrap(ad + j) == ad + j);
        assert(s0.mem.dom().contains((ad + j) as u64));
    }
    assert forall|j: int| 0 <= j < n implies s.wr.contains(#[trigger] wrap(ad + j)) by {
        let b = (lay.rsp - lay.stk) as u64;
        assert(wrap(ad + j) == wrap(b + (lay.stk - off + j)));
        assert(s0.wr.contains(wrap(b + (lay.stk - off + j))));
    }
}

/// `rsp0 + c` is `rsp0 - off` for the offset `off == 0 - c`.
pub proof fn lemma_neg(rsp: u64, c: u64, off: u64)
    requires off == wrap(-(c as int)), off <= rsp,
    ensures wrap(rsp + c) == rsp - off, c != 0 ==> wrap(-(off as int)) == c,
{
}

pub fn neg_x(c: u64) -> (r: u64)
    ensures r == wrap(-(c as int)),
{
    if c == 0 { 0 } else { u64::MAX - c + 1 }
}

/// The `n` bytes at `rsp0 + c`: a slot, or the return address.
pub fn sym_load(a: &mut Arena, stk: u64, m: &MS, c: u64, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), n_ok(n),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, lay: Layout, s0: MState, s: MState|
            #[trigger] rel(old(a).ns@, q, lay, s0, *m, stk, s) ==> {
                let ad = wrap(lay.rsp + c);
                mapped(s, ad, n as nat) && le_bytes(s.mem, ad, n as nat) == val(final(a).ns@, q, t)
            },
{
    let ghost a0 = *a;
    if c == 0 && n == 8 {
        let t = intern(a, Node::Var(V_RET));
        proof {
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) implies ({
                let ad = wrap(lay.rsp + c);
                mapped(s, ad, n as nat) && le_bytes(s.mem, ad, n as nat) == val(a.ns@, q, t)
            }) by {
                let ad = lay.rsp;
                assert(wrap(lay.rsp + c) == ad);
                assert forall|j: int| 0 <= j < 8 implies s.mem.dom().contains(#[trigger] wrap(ad + j)) && s.mem[wrap(ad + j)] == s0.mem[wrap(ad + j)] by {
                    assert(wrap(ad + j) == ad + j);
                    assert(s0.mem.dom().contains((ad + j) as u64));
                    assert(!own(lay, (ad + j) as u64));
                }
                crate::mem_run::lemma_le_same(s.mem, s0.mem, ad, 8);
            }
        }
        return Some(t);
    }
    let off = neg_x(c);
    if !(n as u64 <= off && off <= stk) {
        return None;
    }
    let mut i: usize = 0;
    while i < m.stk.len()
        invariant i <= m.stk@.len(), *a == a0, a0 == *old(a), a0.wf(), ms_in(a0.ns@, stk, *m), n_ok(n), n <= off <= stk, off == wrap(-(c as int)),
        decreases m.stk@.len() - i,
    {
        let k = m.stk[i];
        proof { assert(slot_in(a0.ns@, stk, m.stk@[i as int])); }
        if k.off == off && n <= k.n {
            let t = low(a, n, k.t);
            proof {
                assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) implies ({
                    let ad = wrap(lay.rsp + c);
                    mapped(s, ad, n as nat) && le_bytes(s.mem, ad, n as nat) == val(a.ns@, q, t)
                }) by {
                    lemma_stk_ok(lay, s0, s, off, n);
                    lemma_neg(lay.rsp, c, off);
                    let ad = (lay.rsp - off) as u64;
                    assert(le_bytes(s.mem, ad, k.n as nat) == val(a0.ns@, q, k.t)) by {
                        assert(m.stk@[i as int] == k);
                    }
                    lemma_le_low(s.mem, ad, n as nat, k.n as nat);
                    lemma_pows();
                    assert(pow2((8 * n) as nat) == bmod(n));
                }
            }
            return Some(t);
        }
        i += 1;
    }
    let t = crate::tv_slots::glued(a, stk, m, off, n)?;
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) implies ({
            let ad = wrap(lay.rsp + c);
            mapped(s, ad, n as nat) && le_bytes(s.mem, ad, n as nat) == val(a.ns@, q, t)
        }) by {
            lemma_stk_ok(lay, s0, s, off, n);
            lemma_neg(lay.rsp, c, off);
        }
    }
    Some(t)
}

/// Whether the byte at `rsp0 + c` is in a hole: which rule reads or writes it.
pub fn at_hole(hs: &Vec<Hole>, c: u64) -> (r: bool)
{
    let off = 0u64.wrapping_sub(c);
    let mut j: usize = 0;
    while j < hs.len()
        decreases hs@.len() - j,
    {
        let h = hs[j];
        if h.off >= off && h.off - off < h.n { return true; }
        j += 1;
    }
    false
}

/// Whether `[rsp0 - off, rsp0 - off + n)` meets no hole.
pub fn holes_x(hs: &Vec<Hole>, off: u64, n: u8) -> (r: bool)
    requires n <= off,
    ensures r == off_holes(hs@, off, n),
{
    let mut j: usize = 0;
    while j < hs.len()
        invariant j <= hs@.len(), n <= off, forall|i: int| 0 <= i < j ==> off - n >= (#[trigger] hs@[i]).off || hs@[i].off - hs@[i].n >= off,
        decreases hs@.len() - j,
    {
        let h = hs[j];
        if !(off - n as u64 >= h.off || (h.off >= h.n && h.off - h.n >= off)) { return false; }
        j += 1;
    }
    true
}

/// Store the `n` low bytes of `v` at `rsp0 + c`, in no hole: the slots over them go, and one for them comes.
pub fn sym_store(a: &mut Arena, stk: u64, m: &mut MS, c: u64, n: u8, v: usize) -> (r: bool)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), n_ok(n), old(a).has(v),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), ms_in(final(a).ns@, stk, *final(m)),
        !r ==> *final(m) == *old(m),
        r ==> final(m).g == old(m).g && final(m).fl == old(m).fl && final(m).pc == old(m).pc,
        r ==> forall|q: Rho, lay: Layout, s0: MState, s: MState, x: nat|
            #![trigger rel(old(a).ns@, q, lay, s0, *old(m), stk, s), put_bytes(s.mem, wrap(lay.rsp + c), n as nat, x)]
            rel(old(a).ns@, q, lay, s0, *old(m), stk, s) && x % bmod(n) == val(old(a).ns@, q, v) as nat % bmod(n) ==> {
                let ad = wrap(lay.rsp + c);
                writable(s, ad, n as nat)
                    && rel(final(a).ns@, q, lay, s0, *final(m), stk, MState { mem: put_bytes(s.mem, ad, n as nat, x), ..s })
            },
{
    let ghost a0 = *a;
    let ghost m0 = *m;
    let off = neg_x(c);
    if !(n as u64 <= off && off <= stk) || !holes_x(&m.hs, off, n) {
        proof { lemma_rel_ext(a0, *a, stk, *m); }
        return false;
    }
    let ghost (a9, m9) = (a0, m0);
    crate::tv_slots::spare(a, stk, m, off, n);
    let ghost (a0, m0) = (*a, *m);
    proof { lemma_ext(a9, a0); }
    let t = low(a, n, v);
    let mut s2 = drop_over(&m.stk, off, n, Ghost(a0.ns@), Ghost(stk));
    let ghost kept = s2@;
    s2.push(Slot { off, n, t });
    m.stk = s2;
    proof {
        lemma_ext(a0, *a);
        lemma_ext_trans(a9, a0, *a);
        assert forall|i: int| 0 <= i < 16 implies #[trigger] m.g@[i] < a.ns@.len() by { assert(m0.g@[i] < a0.ns@.len()); }
        assert forall|j: int| 0 <= j < m.stk@.len() implies slot_in(a.ns@, stk, #[trigger] m.stk@[j]) by {
            if j < kept.len() { assert(slot_in(a0.ns@, stk, kept[j])); }
        }
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState, x: nat|
            #![trigger rel(a9.ns@, q, lay, s0, m9, stk, s), put_bytes(s.mem, wrap(lay.rsp + c), n as nat, x)]
            rel(a9.ns@, q, lay, s0, m9, stk, s) && x % bmod(n) == val(a9.ns@, q, v) as nat % bmod(n) implies ({
                let ad = wrap(lay.rsp + c);
                writable(s, ad, n as nat) && rel(a.ns@, q, lay, s0, *m, stk, MState { mem: put_bytes(s.mem, ad, n as nat, x), ..s })
            }) by {
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s));
            lemma_rel_ext(a0, *a, stk, m0);
            assert(rel(a.ns@, q, lay, s0, m0, stk, s));
            assert(val(a.ns@, q, t) == val(a0.ns@, q, v) as nat % bmod(n));
            lemma_store_rel(a.ns@, q, lay, s0, m0, *m, stk, s, off, c, n, t, x, kept);
        }
    }
    true
}

/// A slot kept by a store of `n` bytes at `rsp - off` reads as before.
proof fn lemma_kept_slot(ns: Seq<Node>, lay: Layout, stk: u64, m: Map<u64, u8>, m2: Map<u64, u8>, off: u64, n: u8, k: Slot)
    requires
        slot_in(ns, stk, k), n_ok(n), n <= off <= stk <= lay.stk <= lay.rsp, disjoint(off, n as int, k),
        forall|b: u64| !(lay.rsp - off <= b < lay.rsp - off + n) ==> #[trigger] m2[b] == m[b],
    ensures le_bytes(m2, (lay.rsp - k.off) as u64, k.n as nat) == le_bytes(m, (lay.rsp - k.off) as u64, k.n as nat),
{
    let b = (lay.rsp - k.off) as u64;
    assert forall|h: int| 0 <= h < k.n implies m2[#[trigger] wrap(b + h)] == m[wrap(b + h)] by { assert(wrap(b + h) == b + h); }
    crate::mem_run::lemma_le_same(m2, m, b, k.n as nat);
}

#[verifier::spinoff_prover]
proof fn lemma_store_rel(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, m1: MS, stk: u64, s: MState, off: u64, c: u64,
    n: u8, t: usize, x: nat, kept: Seq<Slot>)
    requires
        rel(ns, q, lay, s0, m, stk, s), ms_in(ns, stk, m), n_ok(n), n <= off <= stk, off == wrap(-(c as int)), off_holes(m.hs@, off, n), m1.hs == m.hs,
        m1.g == m.g, m1.fl == m.fl, m1.log == m.log, m1.x == m.x, m1.stk@ == kept.push(Slot { off, n, t }),
        forall|j: int| 0 <= j < kept.len() ==> m.stk@.contains(#[trigger] kept[j]) && disjoint(off, n as int, kept[j]),
        x % bmod(n) == val(ns, q, t),
    ensures
        writable(s, wrap(lay.rsp + c), n as nat),
        rel(ns, q, lay, s0, m1, stk, MState { mem: put_bytes(s.mem, wrap(lay.rsp + c), n as nat, x), ..s }),
{
    lemma_stk_ok(lay, s0, s, off, n);
    lemma_neg(lay.rsp, c, off);
    let ad = (lay.rsp - off) as u64;
    let mem2 = put_bytes(s.mem, ad, n as nat, x);
    let s2 = MState { mem: mem2, ..s };
    crate::mem_run::lemma_put_frame(s.mem, ad, n as nat, x);
    lemma_le_put(s.mem, ad, n as nat, x);
    lemma_pows();
    assert(pow2((8 * n) as nat) == bmod(n));
    assert forall|b: u64| !priv_at(q.may, lay, b) implies #[trigger] s2.mem[b] == s.mem[b] by {
        assert(!(ad <= b < ad + n));
    }
    assert(s2.mem.dom() =~= s.mem.dom()) by { crate::mem_run::lemma_put_frame(s.mem, ad, n as nat, x); }
    assert forall|j: int| 0 <= j < m1.stk@.len() implies
        le_bytes(s2.mem, (lay.rsp - (#[trigger] m1.stk@[j]).off) as u64, m1.stk@[j].n as nat) == val(ns, q, m1.stk@[j].t) by {
        if j < kept.len() {
            let k = kept[j];
            assert(m.stk@.contains(k));
            let i = choose|i: int| 0 <= i < m.stk@.len() && m.stk@[i] == k;
            assert(slot_in(ns, stk, m.stk@[i]));
            assert(le_bytes(s.mem, (lay.rsp - k.off) as u64, k.n as nat) == val(ns, q, k.t));
            lemma_kept_slot(ns, lay, stk, s.mem, s2.mem, off, n, k);
        }
    }
}

// ---- operands ----

/// `Rd` or `Wr` of the `n` bytes at the term, if the operand is in memory.
pub open spec fn rd_ev(ns: Seq<Node>, q: Rho, ad: Option<usize>, n: u8) -> Seq<Leak> {
    match ad { Some(a) => seq![Leak::Rd(val(ns, q, a), n as nat)], None => seq![] }
}

pub open spec fn wr_ev(ns: Seq<Node>, q: Rho, ad: Option<usize>, n: u8) -> Seq<Leak> {
    match ad { Some(a) => seq![Leak::Wr(val(ns, q, a), n as nat)], None => seq![] }
}

pub open spec fn ad_in(ns: Seq<Node>, ad: Option<usize>) -> bool { ad matches Some(a) ==> a < ns.len() }

/// The value of operand `o` at width `w`, and the address it was read from.
pub fn sym_read(a: &mut Arena, stk: u64, m: &MS, o: Opnd, w: Width) -> (r: Option<(usize, Option<usize>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((t, ad)) ==> final(a).has(t) && ad_in(final(a).ns@, ad) && (o is Mem <==> ad is Some)
            && forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
                #![trigger rel(old(a).ns@, q, lay, s0, *m, stk, s), read_opnd(s, o, w, next)]
                rel(old(a).ns@, q, lay, s0, *m, stk, s) ==>
                    read_opnd(s, o, w, next) == Some((val(final(a).ns@, q, t), rd_ev(final(a).ns@, q, ad, wn(w)))),
{
    match o {
        Opnd::Reg(r) => {
            let t = read_reg(a, stk, m, r, w);
            Some((t, None))
        },
        Opnd::Imm(k) => {
            let n = wn_x(w);
            let u = i2u(k);
            let v = if n == 8 { u } else { u % (mask_of(n) + 1) };
            let t = konst(a, v);
            proof {
                assert(v == (k as int % wmod(w) as int) as u64) by {
                    lemma_mod_narrow(k as int, w);
                }
            }
            Some((t, None))
        },
        Opnd::RegH(r) => {
            if !matches!(w, Width::W1) {
                return None;
            }
            let i = gix(r);
            proof { assert(m.g@[i as int] < a.ns@.len()); }
            let ghost a0 = *a;
            let h = bin_c(a, Op::Shr, m.g[i], 8, FUEL);
            let ghost a1 = *a;
            let t = low(a, 1, h);
            proof {
                lemma_ext_trans(a0, a1, *a);
                lemma_pows();
                assert forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
                    #![trigger rel(a0.ns@, q, lay, s0, *m, stk, s), read_opnd(s, o, w, next)]
                    rel(a0.ns@, q, lay, s0, *m, stk, s) implies
                        read_opnd(s, o, w, next) == Some((val(a.ns@, q, t), rd_ev(a.ns@, q, None, wn(w)))) by {
                    assert(s.gpr[i as int] == val(a0.ns@, q, m.g@[i as int]));
                }
            }
            Some((t, None))
        },
        Opnd::Mem(mm) => {
            if mm.rip {
                return None;
            }
            let n = wn_x(w);
            let ghost a0 = *a;
            let ad = sym_ea(a, stk, m, mm);
            let ghost a1 = *a;
            proof { lemma_rel_ext(a0, a1, stk, *m); }
            let c = match resolve(a, ad) { Some(c) => c, None => return None };
            let r = sym_load(a, stk, m, c, n);
            proof { lemma_ext_trans(a0, a1, *a); }
            match r {
                Some(t) => {
                    proof {
                        lemma_ext(a1, *a);
                        assert forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
                            #![trigger rel(a0.ns@, q, lay, s0, *m, stk, s), read_opnd(s, o, w, next)]
                            rel(a0.ns@, q, lay, s0, *m, stk, s) implies
                                read_opnd(s, o, w, next) == Some((val(a.ns@, q, t), rd_ev(a.ns@, q, Some(ad), wn(w)))) by {
                            assert(rel(a1.ns@, q, lay, s0, *m, stk, s));
                            assert(val(a1.ns@, q, ad) == ea(s, mm, next));
                            assert(val(a1.ns@, q, ad) == wrap(lay.rsp + c)) by { assert(q.vars[3] == lay.rsp); }
                            crate::xops::lemma_le_bound(s.mem, wrap(lay.rsp + c), n as nat);
                            lemma_pows();
                        }
                    }
                    Some((t, Some(ad)))
                },
                None => None,
            }
        },
        _ => None,
    }
}

/// An immediate's low bytes are its pattern's.
pub proof fn lemma_mod_narrow(k: int, w: Width)
    requires !(w is W16),
    ensures k % wmod(w) as int == if w is W8 { wrap(k) as int } else { wrap(k) as int % wmod(w) as int },
{
    let big = 0x1_0000_0000_0000_0000int;
    if !(w is W8) {
        let n = wmod(w) as int;
        let h: int = if w is W1 { 0x100_0000_0000_0000 } else if w is W2 { 0x1_0000_0000_0000 } else { 0x1_0000_0000 };
        assert(big == n * h);
        vstd::arithmetic::div_mod::lemma_mod_mod(k, n, h);
    }
}

/// A register at width `w`.
pub fn read_reg(a: &mut Arena, stk: u64, m: &MS, r: Gpr, w: Width) -> (t: usize)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), !(w is W16),
    ensures
        grew(*old(a), *final(a), t),
        forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
            #![trigger rel(old(a).ns@, q, lay, s0, *m, stk, s), read_opnd(s, Opnd::Reg(r), w, next)]
            rel(old(a).ns@, q, lay, s0, *m, stk, s) ==>
                read_opnd(s, Opnd::Reg(r), w, next) == Some((val(final(a).ns@, q, t), Seq::<Leak>::empty())),
{
    let n = wn_x(w);
    let i = gix(r);
    proof { assert(m.g@[i as int] < a.ns@.len()); }
    let ghost a0 = *a;
    let t = low(a, n, m.g[i]);
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
            #![trigger rel(a0.ns@, q, lay, s0, *m, stk, s), read_opnd(s, Opnd::Reg(r), w, next)]
            rel(a0.ns@, q, lay, s0, *m, stk, s) implies
                read_opnd(s, Opnd::Reg(r), w, next) == Some((val(a.ns@, q, t), Seq::<Leak>::empty())) by {
            assert(s.gpr[i as int] == val(a0.ns@, q, m.g@[i as int]));
        }
    }
    t
}

/// The register after a write of `v` at width `w`, or to the high byte.
pub open spec fn merged(old: u64, w: Width, high: bool, v: u64) -> u64 {
    if high { merge_gprh(old, v) } else { merge_gpr(old, w, v) }
}

fn sym_merge(a: &mut Arena, g: usize, w: Width, high: bool, v: usize) -> (t: usize)
    requires old(a).wf(), old(a).has(g), old(a).has(v), !(w is W16),
    ensures
        grew(*old(a), *final(a), t),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, t) == merged(val(old(a).ns@, q, g), w, high, val(old(a).ns@, q, v)),
{
    hide(op_val);
    hide(merge_gpr);
    hide(merge_gprh);
    let ghost a0 = *a;
    if !high && matches!(w, Width::W8) {
        proof { reveal(merge_gpr); }
        return v;
    }
    if !high && matches!(w, Width::W4) {
        let t = low(a, 4, v);
        proof {
            reveal(merge_gpr);
            assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == merged(val(a0.ns@, q, g), w, high, val(a0.ns@, q, v)) by {}
        }
        return t;
    }
    let n: u8 = if high { 1 } else { wn_x(w) };
    let keep: u64 = if high { 0xffff_ffff_ffff_00ff } else if n == 1 { 0xffff_ffff_ffff_ff00 } else { 0xffff_ffff_ffff_0000 };
    let x = low(a, n, v);
    let ghost a1 = *a;
    let y = if high { bin_c(a, Op::Shl, x, 8, FUEL) } else { x };
    let ghost a2 = *a;
    let z = bin_c(a, Op::And, g, keep, FUEL);
    let ghost a3 = *a;
    let t = bin(a, Op::Or, z, y, FUEL);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, *a);
        lemma_ext(a0, a1);
        lemma_ext(a0, a2);
        lemma_ext(a2, a3);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == merged(val(a0.ns@, q, g), w, high, val(a0.ns@, q, v)) by {
            let (o, u) = (val(a0.ns@, q, g), val(a0.ns@, q, v));
            let xv = val(a1.ns@, q, x);
            assert(xv == u as nat % bmod(n));
            assert(a1.has(x));
            assert(a2.has(y));
            assert(val(a3.ns@, q, y) == val(a2.ns@, q, y));
            assert(val(a2.ns@, q, g) == o);
            lemma_merge_term(o, u, w, high, xv, val(a2.ns@, q, y), keep);
        }
    }
    t
}

proof fn lemma_merge_term(o: u64, u: u64, w: Width, high: bool, xv: u64, yv: u64, keep: u64)
    requires
        high || w is W1 || w is W2,
        xv == u as nat % bmod(if high { 1 } else { wn(w) }),
        yv == if high { op_val(Op::Shl, xv, 8) } else { xv },
        keep == if high { 0xffff_ffff_ffff_00ffu64 } else if w is W1 { 0xffff_ffff_ffff_ff00 } else { 0xffff_ffff_ffff_0000 },
    ensures op_val(Op::Or, op_val(Op::And, o, keep), yv) == merged(o, w, high, u),
{
    lemma_pows();
    lemma_merge(o, u);
    if high {
        assert(xv == u % 0x100);
        assert(yv == (u % 0x100) * 0x100);
    }
}

/// The merges as masks, one lemma for each.
#[verifier::spinoff_prover]
proof fn lemma_merge1(o: u64, u: u64)
    ensures merge_gpr(o, Width::W1, u) == (o & 0xffff_ffff_ffff_ff00) | (u % 0x100) as u64,
{
    assert((o & 0xffff_ffff_ffff_ff00) | (u % 0x100) == add(sub(o, o % 0x100), u % 0x100)) by (bit_vector);
}

#[verifier::spinoff_prover]
proof fn lemma_merge2(o: u64, u: u64)
    ensures merge_gpr(o, Width::W2, u) == (o & 0xffff_ffff_ffff_0000) | (u % 0x1_0000) as u64,
{
    assert((o & 0xffff_ffff_ffff_0000) | (u % 0x1_0000) == add(sub(o, o % 0x1_0000), u % 0x1_0000)) by (bit_vector);
}

#[verifier::spinoff_prover]
proof fn lemma_mergeh(o: u64, u: u64)
    ensures merge_gprh(o, u) == (o & 0xffff_ffff_ffff_00ff) | ((u % 0x100) * 0x100) as u64,
{
    let (b, x) = (o % 0x1_0000, u % 0x100);
    assert(b <= o && o % 0x100 <= b && x * 0x100 <= 0xff00) by (nonlinear_arith) requires b == o % 0x1_0000, x == u % 0x100;
    assert((o & 0xffff_ffff_ffff_00ff) | mul(u % 0x100, 0x100) == add(add(sub(o, o % 0x1_0000), mul(u % 0x100, 0x100)), o % 0x100))
        by (bit_vector);
}

proof fn lemma_merge(o: u64, u: u64)
    ensures
        merge_gpr(o, Width::W1, u) == (o & 0xffff_ffff_ffff_ff00) | (u % 0x100) as u64,
        merge_gpr(o, Width::W2, u) == (o & 0xffff_ffff_ffff_0000) | (u % 0x1_0000) as u64,
        merge_gprh(o, u) == (o & 0xffff_ffff_ffff_00ff) | ((u % 0x100) * 0x100) as u64,
{
    hide(merge_gpr);
    hide(merge_gprh);
    lemma_merge1(o, u);
    lemma_merge2(o, u);
    lemma_mergeh(o, u);
}

/// Write `v` to register `r` (to its high byte if `high`).
pub fn write_reg(a: &mut Arena, stk: u64, m: &mut MS, r: Gpr, w: Width, high: bool, v: usize)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), old(a).has(v), !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), ms_in(final(a).ns@, stk, *final(m)),
        final(m).fl == old(m).fl, final(m).pc == old(m).pc, final(m).stk == old(m).stk && final(m).hs == old(m).hs,
        forall|q: Rho, lay: Layout, s0: MState, s: MState, x: u64|
            #![trigger rel(old(a).ns@, q, lay, s0, *old(m), stk, s), merged(s.gpr[gpr_index(r) as int], w, high, x)]
            rel(old(a).ns@, q, lay, s0, *old(m), stk, s) && x == val(old(a).ns@, q, v) ==>
                rel(final(a).ns@, q, lay, s0, *final(m), stk,
                    MState { gpr: s.gpr.update(gpr_index(r) as int, merged(s.gpr[gpr_index(r) as int], w, high, x)), ..s }),
{
    let ghost a0 = *a;
    let ghost m0 = *m;
    let i = gix(r);
    proof { assert(m.g@[i as int] < a.ns@.len()); }
    let t = sym_merge(a, m.g[i], w, high, v);
    m.g.set(i, t);
    proof {
        lemma_rel_ext(a0, *a, stk, m0);
        assert forall|j: int| 0 <= j < 16 implies #[trigger] m.g@[j] < a.ns@.len() by { assert(m0.g@[j] < a0.ns@.len()); }
        assert forall|j: int| 0 <= j < m.stk@.len() implies slot_in(a.ns@, stk, #[trigger] m.stk@[j]) by {
            assert(slot_in(a0.ns@, stk, m0.stk@[j]));
        }
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState, x: u64|
            #![trigger rel(a0.ns@, q, lay, s0, m0, stk, s), merged(s.gpr[gpr_index(r) as int], w, high, x)]
            rel(a0.ns@, q, lay, s0, m0, stk, s) && x == val(a0.ns@, q, v) implies
                rel(a.ns@, q, lay, s0, *m, stk,
                    MState { gpr: s.gpr.update(gpr_index(r) as int, merged(s.gpr[gpr_index(r) as int], w, high, x)), ..s }) by {
            let s2 = MState { gpr: s.gpr.update(i as int, merged(s.gpr[i as int], w, high, x)), ..s };
            assert(rel(a.ns@, q, lay, s0, m0, stk, s));
            assert(s.gpr[i as int] == val(a0.ns@, q, m0.g@[i as int]));
            assert forall|j: int| 0 <= j < 16 implies s2.gpr[j] == val(a.ns@, q, #[trigger] m.g@[j]) by {
                if j != i { assert(s.gpr[j] == val(a.ns@, q, m0.g@[j])); }
            }
            lemma_set_regs(a.ns@, q, lay, s0, m0, *m, stk, s, s2);
        }
    }
}

/// Write `v` to operand `o` at width `w`; the address written, for a memory operand.
pub fn sym_write(a: &mut Arena, stk: u64, m: &mut MS, o: Opnd, w: Width, v: usize) -> (r: Option<Option<usize>>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), old(a).has(v), !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), ms_in(final(a).ns@, stk, *final(m)),
        final(m).fl == old(m).fl, final(m).pc == old(m).pc,
        r matches Some(ad) ==> ad_in(final(a).ns@, ad) && (o is Mem <==> ad is Some)
            && forall|q: Rho, lay: Layout, s0: MState, s: MState, x: u64, next: u64|
                #![trigger rel(old(a).ns@, q, lay, s0, *old(m), stk, s), write_opnd(s, o, w, x, next)]
                rel(old(a).ns@, q, lay, s0, *old(m), stk, s) && x == val(old(a).ns@, q, v) ==>
                    (write_opnd(s, o, w, x, next) matches Some((s2, ev)) && ev == wr_ev(final(a).ns@, q, ad, wn(w))
                        && rel(final(a).ns@, q, lay, s0, *final(m), stk, s2) && s2.flags == s.flags && s2.rip == s.rip),
{
    let ghost a0 = *a;
    let ghost m0 = *m;
    proof { lemma_rel_ext(a0, a0, stk, m0); }
    match o {
        Opnd::Reg(r) => {
            write_reg(a, stk, m, r, w, false, v);
            proof {
                assert forall|q: Rho, lay: Layout, s0: MState, s: MState, x: u64, next: u64|
                    #![trigger rel(a0.ns@, q, lay, s0, m0, stk, s), write_opnd(s, o, w, x, next)]
                    rel(a0.ns@, q, lay, s0, m0, stk, s) && x == val(a0.ns@, q, v) implies
                        (write_opnd(s, o, w, x, next) matches Some((s2, ev)) && ev == wr_ev(a.ns@, q, None, wn(w))
                            && rel(a.ns@, q, lay, s0, *m, stk, s2) && s2.flags == s.flags && s2.rip == s.rip) by {
                    let y = merged(s.gpr[gpr_index(r) as int], w, false, x);
                    assert(y == merge_gpr(s.gpr[gpr_index(r) as int], w, x));
                }
            }
            Some(None)
        },
        Opnd::RegH(r) => {
            if !matches!(w, Width::W1) {
                return None;
            }
            write_reg(a, stk, m, r, w, true, v);
            proof {
                assert forall|q: Rho, lay: Layout, s0: MState, s: MState, x: u64, next: u64|
                    #![trigger rel(a0.ns@, q, lay, s0, m0, stk, s), write_opnd(s, o, w, x, next)]
                    rel(a0.ns@, q, lay, s0, m0, stk, s) && x == val(a0.ns@, q, v) implies
                        (write_opnd(s, o, w, x, next) matches Some((s2, ev)) && ev == wr_ev(a.ns@, q, None, wn(w))
                            && rel(a.ns@, q, lay, s0, *m, stk, s2) && s2.flags == s.flags && s2.rip == s.rip) by {
                    let y = merged(s.gpr[gpr_index(r) as int], w, true, x);
                    assert(y == merge_gprh(s.gpr[gpr_index(r) as int], x));
                }
            }
            Some(None)
        },
        Opnd::Mem(mm) => {
            if mm.rip {
                return None;
            }
            let n = wn_x(w);
            let ad = sym_ea(a, stk, m, mm);
            let ghost a1 = *a;
            proof { lemma_rel_ext(a0, a1, stk, m0); }
            let c = match resolve(a, ad) { Some(c) => c, None => return None };
            proof { assert(a0.has(v)); }
            if !sym_store(a, stk, m, c, n, v) {
                proof { lemma_ext_trans(a0, a1, *a); }
                return None;
            }
            proof {
                lemma_ext_trans(a0, a1, *a);
                lemma_ext(a1, *a);
                lemma_ext(a0, a1);
                assert forall|q: Rho, lay: Layout, s0: MState, s: MState, x: u64, next: u64|
                    #![trigger rel(a0.ns@, q, lay, s0, m0, stk, s), write_opnd(s, o, w, x, next)]
                    rel(a0.ns@, q, lay, s0, m0, stk, s) && x == val(a0.ns@, q, v) implies
                        (write_opnd(s, o, w, x, next) matches Some((s2, ev)) && ev == wr_ev(a.ns@, q, Some(ad), wn(w))
                            && rel(a.ns@, q, lay, s0, *m, stk, s2) && s2.flags == s.flags && s2.rip == s.rip) by {
                    assert(rel(a1.ns@, q, lay, s0, m0, stk, s));
                    assert(val(a1.ns@, q, ad) == ea(s, mm, next));
                    assert(val(a1.ns@, q, ad) == wrap(lay.rsp + c)) by { assert(q.vars[3] == lay.rsp); }
                    assert(val(a1.ns@, q, v) == x);
                    let xx = x as nat;
                    assert(xx % bmod(n) == val(a0.ns@, q, v) as nat % bmod(n));
                    let s2 = put_bytes(s.mem, wrap(lay.rsp + c), n as nat, xx);
                }
            }
            Some(Some(ad))
        },
        _ => None,
    }
}

} // verus!
