//! XMM registers and 16-byte memory in `tv`: a register is a pair of terms, its low and high eight bytes (`tv_sym::Xm`), and 16 bytes of
//! memory are two words of eight. A load comes from slots of the stack frame or from a region, a store goes to the stack frame.
use crate::abi::Layout;
use crate::isa::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::tv_step_base::*;
use crate::tv_step_opnd::*;
use crate::tv_step_rg::{in_rgs, sym_rg_read};
#[cfg(verus_keep_ghost)]
use crate::tv_step_rg::{lemma_le_word, lemma_off_read, off_own};
use crate::tv_step_src::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::tv_wide::{lemma_wide, wide};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

// ---- 16 bytes are twice 8 ----

/// `n + k` bytes are `n` and `k`.
pub proof fn lemma_le_split(m: Map<u64, u8>, a: u64, n: nat, k: nat)
    ensures le_bytes(m, a, n + k) == le_bytes(m, a, n) + pow2(8 * n) * le_bytes(m, wrap(a + n), k),
    decreases n,
{
    vstd::arithmetic::power2::lemma2_to64();
    if n == 0 {
        assert(wrap(a + 0) == a);
        assert(pow2(8 * n) == 1);
        assert(1 * le_bytes(m, a, k) == le_bytes(m, a, k));
    } else {
        let b = wrap(a + 1);
        lemma_le_split(m, b, (n - 1) as nat, k);
        lemma_add_wrap_l(a + 1, n - 1);
        assert(wrap(b + (n - 1)) == wrap(a + n));
        vstd::arithmetic::power2::lemma_pow2_adds(8, (8 * (n - 1)) as nat);
        let (p, x, y) = (pow2((8 * (n - 1)) as nat), le_bytes(m, b, (n - 1) as nat), le_bytes(m, wrap(a + n), k));
        assert((n + k - 1) as nat == (n - 1) as nat + k);
        assert(8 + (8 * (n - 1)) as nat == 8 * n);
        assert(pow2(8 * n) == 0x100 * p);
        assert(0x100 * (x + p * y) == 0x100 * x + (0x100 * p) * y) by (nonlinear_arith);
        assert(le_bytes(m, a, n + k) == m[a] as nat + 0x100 * le_bytes(m, b, (n + k - 1) as nat));
        assert(le_bytes(m, a, n) == m[a] as nat + 0x100 * x);
    }
}

/// Storing `n + k` bytes is storing `n`, then the next `k`.
pub proof fn lemma_put_split(m: Map<u64, u8>, a: u64, n: nat, k: nat, v: nat)
    ensures put_bytes(m, a, n + k, v) == put_bytes(put_bytes(m, a, n, v), wrap(a + n), k, v / pow2(8 * n)),
    decreases n,
{
    vstd::arithmetic::power2::lemma2_to64();
    if n == 0 {
        assert(wrap(a + 0) == a);
        assert(v / 1 == v);
    } else {
        let b = wrap(a + 1);
        lemma_put_split(m.insert(a, (v % 0x100) as u8), b, (n - 1) as nat, k, v / 0x100);
        lemma_add_wrap_l(a + 1, n - 1);
        assert(wrap(b + (n - 1)) == wrap(a + n));
        vstd::arithmetic::power2::lemma_pow2_adds(8, (8 * (n - 1)) as nat);
        vstd::arithmetic::power2::lemma_pow2_pos((8 * (n - 1)) as nat);
        assert(8 + (8 * (n - 1)) as nat == 8 * n);
        vstd::arithmetic::div_mod::lemma_div_denominator(v as int, 0x100, pow2((8 * (n - 1)) as nat) as int);
        assert((n + k - 1) as nat == (n - 1) as nat + k);
    }
}

/// Eight bytes mapped at `a` and at `a + 8` are 16 bytes read.
#[verifier::spinoff_prover]
pub proof fn lemma_read16(s: MState, a: u64, lo: u64, hi: u64)
    requires
        mapped(s, a, 8), mapped(s, wrap(a + 8), 8), le_bytes(s.mem, a, 8) == lo, le_bytes(s.mem, wrap(a + 8), 8) == hi,
    ensures read_mem(s, a, 16) == Some(wide(lo, hi) as nat),
{
    assert forall|j: int| 0 <= j < 16 implies s.mem.dom().contains(#[trigger] wrap(a + j)) by {
        if j >= 8 {
            lemma_add_wrap_l(a + 8, j - 8);
            assert(s.mem.dom().contains(wrap(wrap(a + 8) + (j - 8))));
        }
    }
    lemma_le_split(s.mem, a, 8, 8);
    vstd::arithmetic::power2::lemma2_to64();
    lemma_wide(lo, hi);
}

/// Two stores of eight bytes are one of 16.
#[verifier::spinoff_prover]
pub proof fn lemma_write16(s: MState, a: u64, lo: u64, hi: u64)
    requires writable(s, a, 8), writable(s, wrap(a + 8), 8),
    ensures
        write_mem(s, a, 16, wide(lo, hi) as nat)
            == Some(MState { mem: put_bytes(put_bytes(s.mem, a, 8, wide(lo, hi) as nat), wrap(a + 8), 8, hi as nat), ..s }),
        wide(lo, hi) as nat % 0x1_0000_0000_0000_0000 == lo,
{
    assert forall|j: int| 0 <= j < 16 implies s.wr.contains(#[trigger] wrap(a + j)) by {
        if j >= 8 {
            lemma_add_wrap_l(a + 8, j - 8);
            assert(s.wr.contains(wrap(wrap(a + 8) + (j - 8))));
        }
    }
    vstd::arithmetic::power2::lemma2_to64();
    lemma_wide(lo, hi);
    lemma_put_split(s.mem, a, 8, 8, wide(lo, hi) as nat);
}

// ---- the registers ----

/// The pair of register `y`.
pub fn x_get(m: &MS, y: u8, Ghost(ns): Ghost<Seq<Node>>, Ghost(stk): Ghost<u64>) -> (r: Xm)
    requires ms_in(ns, stk, *m),
    ensures
        r matches Some((l, h)) ==> y < 16 && l < ns.len() && h < ns.len() && forall|q: Rho, lay: Layout, s0: MState, s: MState|
            #[trigger] rel(ns, q, lay, s0, *m, stk, s) ==> s.xmm[y as int] == wide(val(ns, q, l), val(ns, q, h)),
{
    let k = y as usize;
    if k < m.x.len() {
        proof {
            assert(xm_in(ns, m.x@[k as int]));
            if let Some((l, h)) = m.x@[k as int] {
                assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(ns, q, lay, s0, *m, stk, s) implies
                    s.xmm[y as int] == wide(val(ns, q, l), val(ns, q, h)) by {
                    assert(xm_ok(ns, q, m.x@[k as int], s.xmm[k as int]));
                    lemma_wide(val(ns, q, l), val(ns, q, h));
                }
            }
        }
        m.x[k]
    } else {
        None
    }
}

/// Register `x` holds `p`.
pub fn x_set(m: &mut MS, x: u8, p: (usize, usize), Ghost(ns): Ghost<Seq<Node>>, Ghost(stk): Ghost<u64>)
    requires ms_in(ns, stk, *old(m)), x < 16, p.0 < ns.len(), p.1 < ns.len(),
    ensures
        ms_in(ns, stk, *final(m)), final(m).g == old(m).g, final(m).fl == old(m).fl, final(m).stk == old(m).stk && final(m).hs == old(m).hs, final(m).pc == old(m).pc,
        final(m).log == old(m).log,
        forall|q: Rho, lay: Layout, s0: MState, s: MState, v: u128| #![trigger rel(ns, q, lay, s0, *old(m), stk, s), s.xmm.update(x as int, v)]
            rel(ns, q, lay, s0, *old(m), stk, s) && v == wide(val(ns, q, p.0), val(ns, q, p.1))
            ==> rel(ns, q, lay, s0, *final(m), stk, MState { xmm: s.xmm.update(x as int, v), ..s }),
{
    let ghost m0 = *m;
    while m.x.len() <= x as usize
        invariant
            ms_in(ns, stk, m0), m0.x@.len() <= m.x@.len() <= 16, x < 16, m.g == m0.g, m.fl == m0.fl, m.stk == m0.stk && m.hs == m0.hs, m.pc == m0.pc, m.log == m0.log,
            forall|i: int| 0 <= i < m0.x@.len() ==> #[trigger] m.x@[i] == m0.x@[i],
            forall|i: int| m0.x@.len() <= i < m.x@.len() ==> #[trigger] m.x@[i] is None,
        decreases 16 - m.x@.len(),
    {
        m.x.push(None);
    }
    m.x.set(x as usize, Some(p));
    proof {
        assert forall|i: int| 0 <= i < m.x@.len() implies xm_in(ns, #[trigger] m.x@[i]) by {
            if i != x && i < m0.x@.len() { assert(xm_in(ns, m0.x@[i])); }
        }
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState, v: u128| #![trigger rel(ns, q, lay, s0, m0, stk, s), s.xmm.update(x as int, v)]
            rel(ns, q, lay, s0, m0, stk, s) && v == wide(val(ns, q, p.0), val(ns, q, p.1))
            implies rel(ns, q, lay, s0, *m, stk, MState { xmm: s.xmm.update(x as int, v), ..s }) by {
            let s2 = MState { xmm: s.xmm.update(x as int, v), ..s };
            lemma_wide(val(ns, q, p.0), val(ns, q, p.1));
            assert forall|i: int| 0 <= i < m.x@.len() implies xm_ok(ns, q, #[trigger] m.x@[i], s2.xmm[i]) by {
                if i != x && i < m0.x@.len() { assert(xm_ok(ns, q, m0.x@[i], s.xmm[i])); }
            }
            assert(mem_rel(lay, s0, s2) && mem_now(ns, q, lay, s0, m.log@, s2));
        }
    }
}

// ---- memory ----

/// The address `rsp0 + c` is a multiple of 16.
proof fn lemma_aligned(rsp: u64, c: u64)
    requires rsp % 16 == 8, c % 16 == 8,
    ensures wrap(rsp + c) % 16 == 0,
{
}

/// The operand 8 bytes further on.
proof fn lemma_ea8(s: MState, mm: Mem, m8: Mem, next: u64)
    requires mm.rip, mm.disp + 8 <= i64::MAX, m8 == (Mem { disp: (mm.disp + 8) as i64, ..mm }),
    ensures ea(s, m8, next) == wrap(ea(s, mm, next) + 8),
{
    lemma_add_wrap_l(next + mm.disp, 8);
}

/// Some word of the image's says that the load base is a multiple of 16: an image at fixed addresses has none (`elf::loaded`).
fn base16(gs: &Vec<Rg>) -> (r: bool)
    ensures r ==> forall|lay: Layout, s0: MState| #[trigger] rgs_ok(gs@, lay, s0) ==> lay.base % 16 == 0,
{
    let mut k: usize = 0;
    while k < gs.len()
        decreases gs@.len() - k,
    {
        if let RLen::Rom { al: true, .. } = gs[k].len {
            proof { assert forall|lay: Layout, s0: MState| #[trigger] rgs_ok(gs@, lay, s0) implies lay.base % 16 == 0 by { assert(rg_ok(gs@[k as int], lay, s0)); } }
            return true;
        }
        k += 1;
    }
    false
}

proof fn lemma_rel_gs(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, stk: u64, s: MState)
    requires rel(ns, q, lay, s0, m, stk, s),
    ensures rgs_ok(q.gs, lay, s0),
{
}

/// A RIP-relative operand at a multiple of 16 from the base.
proof fn lemma_aligned_ro(s: MState, mm: Mem, base: u64, to: u64)
    requires mm.rip, s.rip == wrap(base + to), base % 16 == 0, (to + mm.disp) % 16 == 0,
    ensures ea(s, mm, s.rip) % 16 == 0,
{
    lemma_add_wrap_l(base + to, mm.disp as int);
    let x = base + to + mm.disp;
    vstd::arithmetic::div_mod::lemma_mod_mod(x, 16, 0x1000_0000_0000_0000);
}

/// `x_load` of a RIP-relative operand, two words of the image (`tv_rom`); `to` is the offset in the image of the next instruction.
#[verifier::spinoff_prover]
fn x_load_ru(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &MS, mm: Mem, to: u64) -> (r: Option<((usize, usize), usize)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), facts_in(old(a).ns@, fs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((p, ad)) ==> final(a).has(p.0) && final(a).has(p.1) && final(a).has(ad)
            && forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(old(a).ns@, q, lay, s0, *m, stk, s) && q.gs == gs@
                && facts_ok(old(a).ns@, q, fs@) && s.rip == wrap(lay.base + to) ==> {
                    let at = ea(s, mm, s.rip);
                    &&& val(final(a).ns@, q, ad) == at
                    &&& read_mem(s, at, 16) == Some(wide(val(final(a).ns@, q, p.0), val(final(a).ns@, q, p.1)) as nat)
                },
{
    hide(op_val);
    hide(mrel);
    hide(ea);
    if !mm.rip || mm.disp > i64::MAX - 8 { return None; }
    let ghost a0 = *a;
    let (lo, ad) = sym_rg_read(a, stk, gs, fs, m, mm, Width::W8, to)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, *m); lemma_facts_ext(a0, a1, fs@); }
    let m8 = Mem { disp: mm.disp + 8, ..mm };
    let (hi, ad8) = sym_rg_read(a, stk, gs, fs, m, m8, Width::W8, to)?;
    proof {
        lemma_ext(a1, *a);
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@
            && facts_ok(a0.ns@, q, fs@) && s.rip == wrap(lay.base + to) implies ({
                let at = ea(s, mm, s.rip);
                &&& val(a.ns@, q, ad) == at
                &&& read_mem(s, at, 16) == Some(wide(val(a.ns@, q, lo), val(a.ns@, q, hi)) as nat)
            }) by {
            assert(rel(a1.ns@, q, lay, s0, *m, stk, s) && facts_ok(a1.ns@, q, fs@));
            let at = ea(s, mm, s.rip);
            let (r1, r2) = (read_opnd(s, Opnd::Mem(mm), Width::W8, s.rip), read_opnd(s, Opnd::Mem(m8), Width::W8, s.rip));
            assert(r1 == Some((val(a1.ns@, q, lo), seq![Leak::Rd(val(a1.ns@, q, ad), 8)])));
            assert(r2 == Some((val(a.ns@, q, hi), seq![Leak::Rd(val(a.ns@, q, ad8), 8)])));
            lemma_ea8(s, mm, m8, s.rip);
            lemma_read_two(s, mm, val(a1.ns@, q, lo), val(a1.ns@, q, ad));
            lemma_read_two(s, m8, val(a.ns@, q, hi), val(a.ns@, q, ad8));
            lemma_read16(s, at, val(a.ns@, q, lo), val(a.ns@, q, hi));
        }
    }
    Some(((lo, hi), ad))
}

fn sum16(to: u64, d: i64) -> (r: bool)
    ensures r == ((to + d) % 16 == 0),
{
    (to as i128 + d as i128) % 16 == 0
}

/// `x_load_ru` for any form: one that faults on an address that is no multiple of 16 (`al`) only where the load base is known to be one.
#[verifier::spinoff_prover]
pub fn x_load_ro(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &MS, mm: Mem, to: u64, al: bool) -> (r: Option<((usize, usize), usize)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), facts_in(old(a).ns@, fs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((p, ad)) ==> final(a).has(p.0) && final(a).has(p.1) && final(a).has(ad)
            && forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(old(a).ns@, q, lay, s0, *m, stk, s) && q.gs == gs@
                && facts_ok(old(a).ns@, q, fs@) && s.rip == wrap(lay.base + to) ==> {
                    let at = ea(s, mm, s.rip);
                    &&& val(final(a).ns@, q, ad) == at && (al ==> at % 16 == 0)
                    &&& read_mem(s, at, 16) == Some(wide(val(final(a).ns@, q, p.0), val(final(a).ns@, q, p.1)) as nat)
                },
{
    hide(rel);
    hide(ea);
    hide(read_mem);
    if !mm.rip || al && (!sum16(to, mm.disp) || !base16(gs)) { return None; }
    let ghost a0 = *a;
    let r = x_load_ru(a, stk, gs, fs, m, mm, to);
    proof {
        if al {
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@
                && s.rip == wrap(lay.base + to) implies ea(s, mm, s.rip) % 16 == 0 by {
                lemma_rel_gs(a0.ns@, q, lay, s0, *m, stk, s);
                lemma_aligned_ro(s, mm, lay.base, to);
            }
        }
    }
    r
}

/// What a word's read says of the memory.
proof fn lemma_read_two(s: MState, mm: Mem, v: u64, ad: u64)
    requires read_opnd(s, Opnd::Mem(mm), Width::W8, s.rip) == Some((v, seq![Leak::Rd(ad, 8)])),
    ensures ad == ea(s, mm, s.rip), mapped(s, ad, 8), le_bytes(s.mem, ad, 8) == v,
{
    hide(ea);
    hide(mapped);
    hide(le_bytes);
    let l = seq![Leak::Rd(ad, 8)];
    let k = read_opnd(s, Opnd::Mem(mm), Width::W8, s.rip)->Some_0.1;
    assert(k[0] == l[0]);
    crate::mem_run::lemma_le_max(s.mem, ea(s, mm, s.rip));
}

/// The 16 bytes a load's address names, as a pair, and the address. `al`: the form faults on an address that is no multiple of 16; one
/// off the stack frame is then refused.
#[verifier::spinoff_prover]
pub fn x_load(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &MS, mm: Mem, al: bool) -> (r: Option<((usize, usize), usize)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), facts_in(old(a).ns@, fs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((p, ad)) ==> final(a).has(p.0) && final(a).has(p.1) && final(a).has(ad)
            && forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(old(a).ns@, q, lay, s0, *m, stk, s) && q.gs == gs@
                && facts_ok(old(a).ns@, q, fs@) ==> {
                    let at = ea(s, mm, s.rip);
                    &&& val(final(a).ns@, q, ad) == at && (al ==> at % 16 == 0)
                    &&& read_mem(s, at, 16) == Some(wide(val(final(a).ns@, q, p.0), val(final(a).ns@, q, p.1)) as nat)
                },
{
    hide(op_val);
    hide(mapped);
    hide(le_bytes);
    hide(mem_rel);
    hide(mem_now);
    hide(read_mem);
    hide(ea);
    if mm.rip { return None; }
    let ghost a0 = *a;
    let ad = sym_ea(a, stk, m, mm);
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, *m); lemma_facts_ext(a0, a1, fs@); }
    let c = resolve(a, ad);
    let far = c.is_none() || at_hole(&m.hs, c.unwrap());
    if let (Some(c), false) = (c, far) {
        if al && c % 16 != 8 { return None; }
        let c8 = c.wrapping_add(8);
        let lo = sym_load(a, stk, m, c, 8)?;
        let ghost a2 = *a;
        proof { lemma_rel_ext(a1, a2, stk, *m); lemma_ext_trans(a0, a1, a2); }
        let hi = sym_load(a, stk, m, c8, 8)?;
        proof {
            lemma_ext_trans(a0, a2, *a);
            lemma_ext_trans(a1, a2, *a);
            lemma_ext(a2, *a);
            lemma_ext(a1, *a);
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@
                && facts_ok(a0.ns@, q, fs@) implies ({
                    let at = ea(s, mm, s.rip);
                    &&& val(a.ns@, q, ad) == at && (al ==> at % 16 == 0)
                    &&& read_mem(s, at, 16) == Some(wide(val(a.ns@, q, lo), val(a.ns@, q, hi)) as nat)
                }) by {
                assert(rel(a1.ns@, q, lay, s0, *m, stk, s) && rel(a2.ns@, q, lay, s0, *m, stk, s));
                lemma_rel_facts(a0.ns@, q, lay, s0, *m, stk, s);
                let at = ea(s, mm, s.rip);
                assert(at == wrap(lay.rsp + c));
                assert(wrap(at + 8) == wrap(lay.rsp + c8)) by {
                    lemma_add_wrap_l(lay.rsp + c, 8);
                    lemma_add_wrap_r(lay.rsp as int, c + 8);
                }
                if al { assert(lay.rsp % 16 == 8) by { reveal(mem_rel); } lemma_aligned(lay.rsp, c); }
                lemma_read16(s, at, val(a.ns@, q, lo), val(a.ns@, q, hi));
            }
        }
        return Some(((lo, hi), ad));
    }
    if al && !(c.is_some() && c.unwrap() % 16 == 8) { return None; }
    let ad8 = bin_c(a, Op::Add, ad, 8, FUEL);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); lemma_rel_ext(a0, a2, stk, *m); lemma_facts_ext(a0, a2, fs@); }
    let lo = crate::tv_words::read_at(a, stk, gs, fs, m, ad, 8)?;
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); lemma_rel_ext(a0, a3, stk, *m); lemma_facts_ext(a0, a3, fs@); }
    let hi = crate::tv_words::read_at(a, stk, gs, fs, m, ad8, 8)?;
    proof {
        lemma_ext(a3, *a);
        lemma_ext_trans(a0, a3, *a);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@
            && facts_ok(a0.ns@, q, fs@) implies ({
                let at = ea(s, mm, s.rip);
                &&& val(a.ns@, q, ad) == at && (al ==> at % 16 == 0)
                &&& read_mem(s, at, 16) == Some(wide(val(a.ns@, q, lo), val(a.ns@, q, hi)) as nat)
            }) by {
            lemma_rel_facts(a0.ns@, q, lay, s0, *m, stk, s);
            let at = ea(s, mm, s.rip);
            assert(val(a1.ns@, q, ad) == at && val(a2.ns@, q, ad) == at && val(a3.ns@, q, ad) == at);
            let at8 = wrap(at + 8);
            assert(val(a2.ns@, q, ad8) == at8) by { reveal(op_val); }
            assert(val(a3.ns@, q, ad8) == at8);
            assert(rel(a2.ns@, q, lay, s0, *m, stk, s) && rel(a3.ns@, q, lay, s0, *m, stk, s));
            assert(mapped(s, at, 8) && le_bytes(s.mem, at, 8) == val(a3.ns@, q, lo));
            assert(mapped(s, at8, 8) && le_bytes(s.mem, at8, 8) == val(a.ns@, q, hi));
            if al {
                assert(at == wrap(lay.rsp + c->Some_0));
                assert(lay.rsp % 16 == 8) by { reveal(mem_rel); }
                lemma_aligned(lay.rsp, c->Some_0);
            }
            lemma_read16(s, at, val(a.ns@, q, lo), val(a.ns@, q, hi));
        }
    }
    Some(((lo, hi), ad))
}

/// The second half's address, from the first's.
proof fn lemma_at8(sp: u64, c: u64, at: u64)
    requires at == wrap(sp + c),
    ensures wrap(at + 8) == wrap(sp + wrap(c + 8)),
{
    lemma_add_wrap_l(sp + c, 8);
    lemma_add_wrap_r(sp as int, c + 8);
}

/// Store a pair to the stack frame at `rsp0 + c`, one word after the other.
#[verifier::spinoff_prover]
fn store_two(a: &mut Arena, stk: u64, m: &mut MS, c: u64, p: (usize, usize)) -> (r: bool)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), old(a).has(p.0), old(a).has(p.1),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> ms_in(final(a).ns@, stk, *final(m)) && final(m).g == old(m).g && final(m).fl == old(m).fl && final(m).pc == old(m).pc
            && forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(old(a).ns@, q, lay, s0, *old(m), stk, s) ==> {
                    &&& write_mem(s, wrap(lay.rsp + c), 16, wide(val(old(a).ns@, q, p.0), val(old(a).ns@, q, p.1)) as nat) matches Some(s2)
                        && rel(final(a).ns@, q, lay, s0, *final(m), stk, s2) && s2.flags == s.flags && s2.rip == s.rip
                },
{
    hide(op_val);
    hide(writable);
    hide(put_bytes);
    hide(mrel);
    hide(write_mem);
    hide(wrap);
    hide(wide);
    let ghost a0 = *a;
    let ghost m0 = *m;
    let c8 = c.wrapping_add(8);
    if !sym_store(a, stk, m, c, 8, p.0) { return false; }
    let ghost a2 = *a;
    let ghost m1 = *m;
    proof { lemma_ext(a0, a2); }
    if !sym_store(a, stk, m, c8, 8, p.1) { return false; }
    proof {
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, m0, stk, s) implies ({
                &&& write_mem(s, wrap(lay.rsp + c), 16, wide(val(a0.ns@, q, p.0), val(a0.ns@, q, p.1)) as nat) matches Some(s2)
                    && rel(a.ns@, q, lay, s0, *m, stk, s2) && s2.flags == s.flags && s2.rip == s.rip
            }) by {
            let at = wrap(lay.rsp + c);
            let at8 = wrap(at + 8);
            assert(at8 == wrap(lay.rsp + c8)) by { assert(c8 == wrap(c + 8)) by { reveal(wrap); } lemma_at8(lay.rsp, c, at); }
            let (lo, hi) = (val(a0.ns@, q, p.0), val(a0.ns@, q, p.1));
            let v = wide(lo, hi) as nat;
            lemma_wide(lo, hi);
            assert(v % bmod(8) == lo as nat % bmod(8));
            let s1 = MState { mem: put_bytes(s.mem, at, 8, v), ..s };
            assert(writable(s, at, 8) && rel(a2.ns@, q, lay, s0, m1, stk, s1));
            assert(hi as nat % bmod(8) == val(a2.ns@, q, p.1) as nat % bmod(8));
            let s2 = MState { mem: put_bytes(s1.mem, at8, 8, hi as nat), ..s1 };
            assert(writable(s1, at8, 8) && rel(a.ns@, q, lay, s0, *m, stk, s2));
            assert(writable(s, at8, 8)) by { reveal(writable); }
            lemma_write16(s, at, lo, hi);
        }
    }
    true
}

/// Of the number stored only the bytes written count.
proof fn lemma_put_cut(m: Map<u64, u8>, a: u64, n: nat, v: nat)
    ensures put_bytes(m, a, n, v) == put_bytes(m, a, n, v % pow2(8 * n)),
    decreases n,
{
    vstd::arithmetic::power2::lemma2_to64();
    if n > 0 {
        let k = (n - 1) as nat;
        let p = pow2(8 * k);
        let h = v / 0x100;
        let l = v % 0x100;
        vstd::arithmetic::power2::lemma_pow2_adds(8, 8 * k);
        vstd::arithmetic::power2::lemma_pow2_pos(8 * k);
        assert(8 + 8 * k == 8 * n);
        assert(pow2(8 * n) == 0x100 * p);
        vstd::arithmetic::div_mod::lemma_mod_breakdown(v as int, 0x100, p as int);
        let w = v % pow2(8 * n);
        assert(w == 0x100 * (h % p) + l);
        assert(w % 0x100 == l && w / 0x100 == h % p);
        lemma_put_cut(m.insert(a, l as u8), wrap(a + 1), k, h);
        assert(put_bytes(m, a, n, v) == put_bytes(m.insert(a, l as u8), wrap(a + 1), k, h));
        assert(put_bytes(m, a, n, w) == put_bytes(m.insert(a, l as u8), wrap(a + 1), k, h % p));
        assert(put_bytes(m, a, n, v) == put_bytes(m, a, n, w));
    }
}

/// Store a pair at the term `ad` off the stack frame, one word after the other.
#[verifier::spinoff_prover]
fn store_far(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, ad: usize, p: (usize, usize)) -> (r: bool)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), old(a).has(ad), old(a).has(p.0), old(a).has(p.1),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> ms_in(final(a).ns@, stk, *final(m)) && final(m).g == old(m).g && final(m).fl == old(m).fl && final(m).pc == old(m).pc
            && forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(old(a).ns@, q, lay, s0, *old(m), stk, s) && q.gs == gs@ && facts_ok(old(a).ns@, q, fs@) ==> {
                    &&& write_mem(s, val(old(a).ns@, q, ad), 16, wide(val(old(a).ns@, q, p.0), val(old(a).ns@, q, p.1)) as nat) matches Some(s2)
                        && rel(final(a).ns@, q, lay, s0, *final(m), stk, s2) && s2.flags == s.flags && s2.rip == s.rip
                },
{
    hide(op_val);
    hide(writable);
    hide(put_bytes);
    hide(mrel);
    hide(write_mem);
    hide(wrap);
    hide(wide);
    let ghost (a0, m0) = (*a, *m);
    let ad8 = bin_c(a, Op::Add, ad, 8, FUEL);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); lemma_rel_ext(a0, a1, stk, m0); lemma_facts_ext(a0, a1, fs@); }
    if !crate::tv_words::write_at(a, stk, gs, fs, m, ad, 8, p.0) { proof { lemma_ext_trans(a0, a1, *a); } return false; }
    let ghost (a2, m1) = (*a, *m);
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); lemma_facts_ext(a0, a2, fs@); }
    let r = crate::tv_words::write_at(a, stk, gs, fs, m, ad8, 8, p.1);
    proof {
        lemma_ext_trans(a0, a2, *a);
        if r {
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, m0, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@) implies ({
                    &&& write_mem(s, val(a0.ns@, q, ad), 16, wide(val(a0.ns@, q, p.0), val(a0.ns@, q, p.1)) as nat) matches Some(s2)
                        && rel(a.ns@, q, lay, s0, *m, stk, s2) && s2.flags == s.flags && s2.rip == s.rip
                }) by {
                let (at, lo, hi) = (val(a0.ns@, q, ad), val(a0.ns@, q, p.0), val(a0.ns@, q, p.1));
                let at8 = wrap(at + 8);
                assert(rel(a1.ns@, q, lay, s0, m0, stk, s) && facts_ok(a1.ns@, q, fs@));
                assert(val(a1.ns@, q, ad8) == at8) by { assert(val(a1.ns@, q, ad) == at); reveal(op_val); }
                let s1 = crate::tv_words::put_mem(s, at, 8, lo as nat);
                assert(val(a1.ns@, q, ad) == at && val(a1.ns@, q, p.0) == lo);
                assert(writable(s, at, 8) && rel(a2.ns@, q, lay, s0, m1, stk, s1));
                assert(facts_ok(a2.ns@, q, fs@) && val(a2.ns@, q, ad8) == at8 && val(a2.ns@, q, p.1) == hi);
                let s2 = crate::tv_words::put_mem(s1, at8, 8, hi as nat);
                assert(writable(s1, at8, 8) && rel(a.ns@, q, lay, s0, *m, stk, s2));
                assert(writable(s, at8, 8)) by { reveal(writable); }
                lemma_write16(s, at, lo, hi);
                lemma_put_cut(s.mem, at, 8, wide(lo, hi) as nat);
                assert(pow2(8 * 8) == 0x1_0000_0000_0000_0000) by { vstd::arithmetic::power2::lemma2_to64(); }
            }
        }
    }
    r
}

/// Store a pair to the stack frame; the address.
#[verifier::spinoff_prover]
pub fn x_store(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, mm: Mem, al: bool, p: (usize, usize)) -> (r: Option<usize>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), old(a).has(p.0), old(a).has(p.1),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(ad) ==> ms_in(final(a).ns@, stk, *final(m)) && final(a).has(ad)
            && final(m).g == old(m).g && final(m).fl == old(m).fl && final(m).pc == old(m).pc
            && forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(old(a).ns@, q, lay, s0, *old(m), stk, s) && q.gs == gs@ && facts_ok(old(a).ns@, q, fs@) ==> {
                    let at = ea(s, mm, s.rip);
                    &&& val(final(a).ns@, q, ad) == at && (al ==> at % 16 == 0)
                    &&& write_mem(s, at, 16, wide(val(old(a).ns@, q, p.0), val(old(a).ns@, q, p.1)) as nat) matches Some(s2)
                        && rel(final(a).ns@, q, lay, s0, *final(m), stk, s2) && s2.flags == s.flags && s2.rip == s.rip
                },
{
    hide(op_val);
    hide(mem_rel);
    hide(mrel);
    hide(write_mem);
    hide(ea);
    hide(wrap);
    hide(wide);
    if mm.rip { return None; }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let ad = sym_ea(a, stk, m, mm);
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); lemma_ext(a0, a1); }
    let c = resolve(a, ad);
    if al && !(c.is_some() && c.unwrap() % 16 == 8) { return None; }
    if c.is_none() || at_hole(&m.hs, c.unwrap()) {
        proof { lemma_facts_ext(a0, a1, fs@); }
        if !store_far(a, stk, gs, fs, m, ad, p) { return None; }
        proof {
            lemma_ext_trans(a0, a1, *a);
            lemma_ext(a1, *a);
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, m0, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@) implies ({
                    let at = ea(s, mm, s.rip);
                    &&& val(a.ns@, q, ad) == at && (al ==> at % 16 == 0)
                    &&& write_mem(s, at, 16, wide(val(a0.ns@, q, p.0), val(a0.ns@, q, p.1)) as nat) matches Some(s2)
                        && rel(a.ns@, q, lay, s0, *m, stk, s2) && s2.flags == s.flags && s2.rip == s.rip
                }) by {
                assert(rel(a1.ns@, q, lay, s0, m0, stk, s));
                lemma_rel_facts(a0.ns@, q, lay, s0, m0, stk, s);
                assert(val(a1.ns@, q, ad) == ea(s, mm, s.rip));
                if al { assert(ea(s, mm, s.rip) == wrap(lay.rsp + c->Some_0)); assert(lay.rsp % 16 == 8) by { reveal(mem_rel); } lemma_aligned(lay.rsp, c->Some_0); }
            }
        }
        return Some(ad);
    }
    let c = c.unwrap();
    if !store_two(a, stk, m, c, p) { return None; }
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a1, *a);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, m0, stk, s) implies ({
                let at = ea(s, mm, s.rip);
                &&& val(a.ns@, q, ad) == at && (al ==> at % 16 == 0)
                &&& write_mem(s, at, 16, wide(val(a0.ns@, q, p.0), val(a0.ns@, q, p.1)) as nat) matches Some(s2)
                    && rel(a.ns@, q, lay, s0, *m, stk, s2) && s2.flags == s.flags && s2.rip == s.rip
            }) by {
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s));
            lemma_rel_facts(a0.ns@, q, lay, s0, m0, stk, s);
            assert(ea(s, mm, s.rip) == wrap(lay.rsp + c));
            if al { assert(lay.rsp % 16 == 8) by { reveal(mem_rel); } lemma_aligned(lay.rsp, c); }
        }
    }
    Some(ad)
}

} // verus!
