//! **A read of a table in the image at an index** (docs/x86/calls.md §4). Of the address only a range is known, over the load base: every byte there is one of a word of the image that nothing may
//! write, so what is read is what the entry's memory has there, `Node::Load`.
use crate::abi::Layout;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ro::reads_as;
use crate::tv_sym::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::tv_mem::{RLen, Rg};
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// Region `g` is a word of the image that has the byte at offset `j`.
pub open spec fn rom_has(g: Rg, j: int) -> bool { g.len matches RLen::Rom { at, .. } && at <= j < at + g.w }

pub open spec fn byte_in(gs: Seq<Rg>, j: int) -> bool { exists|k: int| 0 <= k < gs.len() && rom_has(#[trigger] gs[k], j) }

pub open spec fn covered(gs: Seq<Rg>, lo: int, hi: int) -> bool { forall|j: int| lo <= j < hi ==> #[trigger] byte_in(gs, j) }

fn covers(gs: &Vec<Rg>, lo: u64, hi: u64) -> (r: bool)
    ensures r ==> covered(gs@, lo as int, hi as int),
{
    let mut at = lo;
    let mut left: u64 = 4096;
    while at < hi
        invariant lo <= at, covered(gs@, lo as int, at as int),
        decreases left,
    {
        if left == 0 { return false; }
        let mut k: usize = 0;
        let mut to = at;
        while k < gs.len() && to == at
            invariant k <= gs@.len(), at <= to, to > at ==> covered(gs@, at as int, to as int),
            decreases gs@.len() - k,
        {
            if let RLen::Rom { at: c, .. } = gs[k].len {
                let w = gs[k].w as u64;
                if c <= at && w <= u64::MAX - c && at < c + w {
                    to = c + w;
                    proof { assert forall|j: int| at <= j < to implies #[trigger] byte_in(gs@, j) by { assert(rom_has(gs@[k as int], j)); } }
                }
            }
            k += 1;
        }
        if to == at { return false; }
        proof {
            assert forall|j: int| lo <= j < to implies #[trigger] byte_in(gs@, j) by { if j < at { assert(covered(gs@, lo as int, at as int)); } else { assert(covered(gs@, at as int, to as int)); } }
        }
        at = to;
        left -= 1;
    }
    true
}

/// The byte at `base + j` is as in the entry's memory.
proof fn lemma_rom_byte(gs: Seq<Rg>, may: ISet<(u64, bool)>, lay: Layout, s0: MState, s: MState, m: Map<u64, u8>, j: int)
    requires mem_rel(lay, s0, s), rgs_ok(gs, lay, s0), same_off(gs, may, lay, s0, m), may_ok(may, lay, s0), byte_in(gs, j),
    ensures s0.mem.dom().contains(wrap(lay.base + j)), m[wrap(lay.base + j)] == s0.mem[wrap(lay.base + j)],
{
    let k = choose|k: int| 0 <= k < gs.len() && rom_has(#[trigger] gs[k], j);
    let a = wrap(lay.base + j);
    lemma_rom_there(gs, lay, s0, k, j);
    lemma_off(gs, may, lay, s0, s, a);
}

/// The word is mapped and not to be written.
proof fn lemma_rom_there(gs: Seq<Rg>, lay: Layout, s0: MState, k: int, j: int)
    requires rgs_ok(gs, lay, s0), 0 <= k < gs.len(), rom_has(gs[k], j),
    ensures s0.mem.dom().contains(wrap(lay.base + j)), !s0.wr.contains(wrap(lay.base + j)),
{
    hide(par_ok);
    hide(arg_ok);
    assert(rg_ok(gs[k], lay, s0));
    let at = gs[k].len->Rom_at;
    assert(wrap(lay.base + j) == wrap(lay.base + at + (j - at)));
}

/// What nothing may write no write of the call's reaches.
proof fn lemma_off(gs: Seq<Rg>, may: ISet<(u64, bool)>, lay: Layout, s0: MState, s: MState, a: u64)
    requires mem_rel(lay, s0, s), rgs_ok(gs, lay, s0), may_ok(may, lay, s0), !s0.wr.contains(a),
    ensures !own(lay, a), !xset(gs, s0, a), !may.contains((a, true)),
{
    hide(rgs_ok);
    if own(lay, a) {
        let i = a - (lay.rsp - lay.stk);
        assert(wrap((lay.rsp - lay.stk) as u64 + i) == a);
        assert(s0.wr.contains(wrap((lay.rsp - lay.stk) as u64 + i)));
    }
    if xset(gs, s0, a) { lemma_xset(gs, lay, s0, a); }
    if may.contains((a, true)) { assert(s0.wr.contains(a)); }
}

/// The `n` bytes at `ad`, which is the load base and `x` from `lo` to `hi`.
#[verifier::spinoff_prover]
proof fn lemma_sym_tab(gs: Seq<Rg>, fs: Seq<Fact>, a0: Arena, a1: Arena, b: usize, x: usize, ad: usize, n: u8, lo: u64, hi: u64, t: usize)
    requires
        a0.wf(), a1.wf(), ad < a0.ns@.len(), n_ok(n), covered(gs, lo as int, hi + n), hi + n <= u64::MAX, ext(a0, a1), t < a1.ns@.len(), a1.ns@[t as int] == Node::Load(n, ad),
        forall|q: Rho| q.vars.len() >= V_CUT && facts_ok(a0.ns@, q, fs) ==> lo <= #[trigger] val(a1.ns@, q, x) <= hi && val(a1.ns@, q, x) == wrap(val(a0.ns@, q, ad) - q.vars[0]),
    ensures reads_as(gs, fs, a0.ns@, ad, n, a1.ns@, t),
{
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #![trigger pin(q, lay, s0), mem_rel(lay, s0, s)]
        pin(q, lay, s0) && q.gs == gs && facts_ok(a0.ns@, q, fs) && mem_rel(lay, s0, s) && same_off(q.gs, q.may, lay, s0, s.mem)
        implies mapped(s, val(a0.ns@, q, ad), n as nat) && le_bytes(s.mem, val(a0.ns@, q, ad), n as nat) == val(a1.ns@, q, t) by {
        let (y, d) = (val(a0.ns@, q, ad), val(a1.ns@, q, x));
        assert(q.vars[0] == lay.base && q.vars.len() >= V_CUT);
        assert(lo <= d <= hi && d == wrap(y - lay.base));
        assert(y == wrap(lay.base + d)) by { vstd::arithmetic::div_mod::lemma_add_mod_noop_right(lay.base as int, y - lay.base, 0x1_0000_0000_0000_0000); vstd::arithmetic::div_mod::lemma_small_mod(y as nat, 0x1_0000_0000_0000_0000); }
        assert forall|j: int| 0 <= j < n implies s.mem.dom().contains(#[trigger] wrap(y + j)) && s.mem[wrap(y + j)] == q.mem[wrap(y + j)] by {
            assert(wrap(y + j) == wrap(lay.base + (d + j))) by { vstd::arithmetic::div_mod::lemma_add_mod_noop_right(j, lay.base + d, 0x1_0000_0000_0000_0000); }
            assert(byte_in(gs, d + j));
            lemma_rom_byte(gs, q.may, lay, s0, s, s.mem, d + j);
            lemma_rom_byte(gs, q.may, lay, s0, s, q.mem, d + j);
        }
        crate::mem_run::lemma_le_same(s.mem, q.mem, y, n as nat);
        lemma_ext_val(a0, a1, q, ad);
        crate::tv_wrote::lemma_le_byte(q.mem, y, n as nat, 0);
        vstd::arithmetic::power2::lemma2_to64();
        assert(node_ok(a1.ns@[t as int], t as int));
        assert(val(a1.ns@, q, t) == le_bytes(q.mem, y, n as nat) as u64);
        assert(8 * n <= 64);
        if n < 8 { vstd::arithmetic::power2::lemma_pow2_strictly_increases(8 * n as nat, 64); }
    }
}

proof fn lemma_more(t: u64, b: u64, u: u64, x: u64, y: u64, r: u64)
    requires t == op_val(Op::Add, x, y), x == wrap(b + u), r == op_val(Op::Add, u, y),
    ensures t == wrap(b + r),
{
    crate::tv_rule_tag::lemma_plus(x, y);
    crate::tv_rule_tag::lemma_plus(u, y);
    crate::tv_rule_tag::lemma_plus(b, u);
    crate::tv_rule_tag::lemma_plus(b, r);
    assert(add(add(b, u), y) == add(b, add(u, y))) by (bit_vector);
}

/// What `t`, a sum, is without its addend `b`.
fn less(a: &mut Arena, t: usize, b: usize, fuel: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(t), old(a).has(b),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(r) ==> final(a).has(r) && forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == wrap(val(old(a).ns@, q, t) - val(old(a).ns@, q, b)) && val(old(a).ns@, q, t) == wrap(val(old(a).ns@, q, b) + val(final(a).ns@, q, r)),
    decreases fuel,
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[t as int], t as int)); }
    if t == b {
        let r = konst(a, 0);
        proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == wrap(val(a0.ns@, q, t) - val(a0.ns@, q, b)) && val(a0.ns@, q, t) == wrap(val(a0.ns@, q, b) + val(a.ns@, q, r)) by { vstd::arithmetic::div_mod::lemma_small_mod(val(a0.ns@, q, b) as nat, 0x1_0000_0000_0000_0000); } }
        return Some(r);
    }
    if fuel == 0 { return None; }
    let (x, y) = match a.ns[t] { Node::Bin(Op::Add, x, y) => (x, y), _ => return None };
    proof { lemma_node_bin(*a, t, Op::Add, x, y); }
    let (u, z, w) = match less(a, x, b, fuel - 1) {
        Some(u) => (u, x, y),
        None => {
            let ghost a1 = *a;
            match less(a, y, b, fuel - 1) {
                Some(u) => { proof { lemma_ext_trans(a0, a1, *a); assert forall|q: Rho| #[trigger] val(a0.ns@, q, y) == wrap(val(a0.ns@, q, b) + val(a.ns@, q, u)) by { lemma_ext_val(a0, a1, q, y); lemma_ext_val(a0, a1, q, b); assert(val(a.ns@, q, u) == val(a.ns@, q, u)); } } (u, y, x) },
                None => { proof { lemma_ext_trans(a0, a1, *a); } return None; },
            }
        },
    };
    let ghost a2 = *a;
    let r = bin(a, Op::Add, u, w, 8);
    proof {
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == wrap(val(a0.ns@, q, t) - val(a0.ns@, q, b)) && val(a0.ns@, q, t) == wrap(val(a0.ns@, q, b) + val(a.ns@, q, r)) by {
            let _ = (val(a2.ns@, q, u), val(a0.ns@, q, z));
            lemma_ext_val(a0, a2, q, w);
            assert(op_val(Op::Add, val(a0.ns@, q, x), val(a0.ns@, q, y)) == op_val(Op::Add, val(a0.ns@, q, y), val(a0.ns@, q, x)));
            lemma_more(val(a0.ns@, q, t), val(a0.ns@, q, b), val(a2.ns@, q, u), val(a0.ns@, q, z), val(a0.ns@, q, w), val(a.ns@, q, r));
            lemma_back_off(val(a0.ns@, q, t), val(a0.ns@, q, b), val(a.ns@, q, r));
        }
    }
    Some(r)
}

proof fn lemma_back_off(t: u64, b: u64, r: u64)
    requires t == wrap(b + r),
    ensures r == wrap(t - b),
{
    let m = 0x1_0000_0000_0000_0000int;
    if b + r < m { vstd::arithmetic::div_mod::lemma_small_mod((b + r) as nat, m as nat); vstd::arithmetic::div_mod::lemma_small_mod(r as nat, m as nat); }
    else { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(b + r, m, 1, b + r - m); vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(r - m, m, -1, r as int); }
}

/// Between which numbers `x` is: `range`, and through sums and through products with a number, which an index is made of.
fn reach(a: &Arena, fs: &Vec<Fact>, x: usize, fuel: u8) -> (r: (u64, u64))
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> r.0 <= #[trigger] val(a.ns@, q, x) <= r.1,
    decreases fuel,
{
    let (lo, hi) = range(a, fs, x);
    if fuel == 0 || lo >= hi { return (lo, hi); }
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    match a.ns[x] {
        Node::Bin(Op::Add, u, w) => {
            proof { lemma_node_bin(*a, x, Op::Add, u, w); }
            let (l1, h1) = reach(a, fs, u, fuel - 1);
            let (l2, h2) = reach(a, fs, w, fuel - 1);
            if l1 > h1 || l2 > h2 || h2 > u64::MAX - h1 || h1 + h2 >= hi { return (lo, hi); }
            proof {
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies l1 + l2 <= #[trigger] val(a.ns@, q, x) <= h1 + h2 by {
                    let (e, g) = (val(a.ns@, q, u), val(a.ns@, q, w));
                    assert(l1 <= e <= h1 && l2 <= g <= h2);
                    vstd::arithmetic::div_mod::lemma_small_mod((e + g) as nat, 0x1_0000_0000_0000_0000);
                }
            }
            (l1 + l2, h1 + h2)
        },
        Node::Bin(Op::Mul, u, w) => {
            let c = match as_const(a, w) { Some(c) => c, None => return (lo, hi) };
            proof { lemma_node_bin(*a, x, Op::Mul, u, w); lemma_node_const(*a, w, c); }
            let (l1, h1) = reach(a, fs, u, fuel - 1);
            if l1 > h1 || c > 0xffff || h1 > 0xffff_ffff { return (lo, hi); }
            proof {
                assert(l1 * c <= h1 * c <= 0xffff_ffff * 0xffff) by (nonlinear_arith) requires l1 <= h1 <= 0xffff_ffff, c <= 0xffff;
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies l1 * c <= #[trigger] val(a.ns@, q, x) <= h1 * c by {
                    let e = val(a.ns@, q, u);
                    assert(l1 <= e <= h1);
                    assert(l1 * c <= e * c <= h1 * c) by (nonlinear_arith) requires l1 <= e <= h1;
                    vstd::arithmetic::div_mod::lemma_small_mod((e * c) as nat, 0x1_0000_0000_0000_0000);
                }
            }
            (l1 * c, h1 * c)
        },
        _ => (lo, hi),
    }
}

proof fn lemma_from(at: u64, b: u64, e: u64, p: u64, c: u64, m: u64, x: u64)
    requires at == wrap(b + e), p == wrap(b + c), m == wrap(0 - c), x == op_val(Op::Add, e, m),
    ensures at == wrap(p + x),
{
    crate::tv_rule_tag::lemma_plus(b, e);
    crate::tv_rule_tag::lemma_plus(b, c);
    crate::tv_rule_tag::lemma_plus(e, m);
    crate::tv_rule_tag::lemma_plus(p, x);
    crate::tv_rule_tag::lemma_plus(c, m);
    let big = 0x1_0000_0000_0000_0000int;
    if c == 0 { vstd::arithmetic::div_mod::lemma_small_mod(0nat, big as nat); } else { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(0 - c, big, -1, big - c); vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(big, big, 1, 0); }
    assert(add(c, m) == 0);
    assert(add(b, e) == add(add(b, c), add(e, m))) by (bit_vector) requires add(c, m) == 0u64;
}

/// How far `at` is from `p`, if that is a small number whatever the index in it is: at most `most`.
fn from(a: &mut Arena, fs: &Vec<Fact>, at: usize, p: usize, most: u64) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(at), old(a).has(p), facts_in(old(a).ns@, fs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(x) ==> final(a).has(x) && forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, x) <= most && val(old(a).ns@, q, at) == wrap(val(old(a).ns@, q, p) + val(final(a).ns@, q, x)),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[p as int], p as int)); }
    let (b, c) = match a.ns[p] {
        Node::Bin(Op::Add, b, w) => match as_const(a, w) { Some(c) => { proof { lemma_node_bin(*a, p, Op::Add, b, w); lemma_node_const(*a, w, c); } (b, c) }, None => (p, 0u64) },
        _ => (p, 0u64),
    };
    proof {
        assert forall|q: Rho| #[trigger] val(a0.ns@, q, p) == wrap(val(a0.ns@, q, b) + c) by { if b == p && c == 0 { vstd::arithmetic::div_mod::lemma_small_mod(val(a0.ns@, q, p) as nat, 0x1_0000_0000_0000_0000); } }
    }
    let e = match less(a, at, b, 4) { Some(e) => e, None => return None };
    let ghost a1 = *a;
    let m = 0u64.wrapping_sub(c);
    let x = bin_c(a, Op::Add, e, m, 8);
    proof { lemma_ext_trans(a0, a1, *a); crate::tv_cut::lemma_facts_ext(a0, *a, fs@); }
    let (lo, hi) = reach(a, fs, x, 4);
    if lo > hi || hi > most { return None; }
    proof {
        assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, x) <= most && val(a0.ns@, q, at) == wrap(val(a0.ns@, q, p) + val(a.ns@, q, x)) by {
            assert(facts_ok(a.ns@, q, fs@));
            let _ = (val(a1.ns@, q, e), val(a0.ns@, q, p));
            lemma_from(val(a0.ns@, q, at), val(a0.ns@, q, b), val(a1.ns@, q, e), val(a0.ns@, q, p), c, m, val(a.ns@, q, x));
        }
    }
    Some(x)
}

/// The `n` bytes at `at` are among those that one fact lets the run read, whatever the index in `at` is: an array read at an index.
#[verifier::spinoff_prover]
pub fn in_can(a: &mut Arena, fs: &Vec<Fact>, at: usize, n: u8) -> (r: bool)
    requires old(a).wf(), old(a).has(at), facts_in(old(a).ns@, fs@), n_ok(n),
    ensures
        final(a).wf(), final(a).ns@ == old(a).ns@,
        r ==> forall|q: Rho, lay: Layout, s0: MState, s: MState|
            #![trigger pin(q, lay, s0), mem_rel(lay, s0, s), val(old(a).ns@, q, at)]
            pin(q, lay, s0) && facts_ok(old(a).ns@, q, fs@) && mem_rel(lay, s0, s) ==> crate::tv_step_rg::off_own(q.may, lay, s, val(old(a).ns@, q, at), n),
{
    hide(pin);
    hide(mem_rel);
    hide(may_at);
    hide(crate::tv_step_rg::off_own);
    let ghost a0 = *a;
    let n0 = a.ns.len();
    let mut k: usize = 0;
    while k < fs.len()
        invariant a0 == *old(a), a.wf(), a.ns@ == a0.ns@, a0.has(at), facts_in(a0.ns@, fs@), n_ok(n), k <= fs@.len(), n0 == a0.ns@.len(),
        decreases fs.len() - k,
    {
        let (t, v) = (fs[k].t, fs[k].v);
        proof { assert(fs@[k as int].t < a.ns@.len()); assert(node_ok(a.ns@[t as int], t as int)); }
        if v == 1 {
            if let Node::Can(w2, p, l) = a.ns[t] {
                if let Some(z) = as_const(a, l) {
                    // more than one element
                    if z > n as u64 {
                        proof { lemma_node_const(*a, l, z); }
                        let r = from(a, fs, at, p, z - n as u64);
                        let ghost a1 = *a;
                        crate::tv_case::back_to(a, n0, Ghost(a0));
                        if let Some(x) = r {
                            proof {
                                assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #![trigger pin(q, lay, s0), mem_rel(lay, s0, s), val(a0.ns@, q, at)]
                                    pin(q, lay, s0) && facts_ok(a0.ns@, q, fs@) && mem_rel(lay, s0, s) implies crate::tv_step_rg::off_own(q.may, lay, s, val(a0.ns@, q, at), n) by {
                                    assert(val(a0.ns@, q, fs@[k as int].t) == 1);
                                    assert(val(a0.ns@, q, l) == z);
                                    assert(may_at(q.may, val(a0.ns@, q, p), z, w2));
                                    let c = val(a1.ns@, q, x);
                                    let d = crate::tv_step_rg::Per { p, z, c };
                                    crate::tv_step_rg::lemma_can_is(a0.ns@, q, lay, s0, at, n, false, w2, d);
                                    assert(may_at(q.may, val(a0.ns@, q, at), n as u64, false)) by { reveal(crate::tv_step_rg::can_is); }
                                    crate::tv_step_rg::lemma_can_bytes(q, lay, s0, s, val(a0.ns@, q, at), n, false);
                                }
                            }
                            return true;
                        }
                    }
                }
            }
        }
        k += 1;
    }
    false
}

/// A read of `n` bytes at `ad`, if they are among the words of the image wherever the facts let `ad` be.
pub fn sym_tab(a: &mut Arena, gs: &Vec<Rg>, fs: &Vec<Fact>, ad: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(ad), facts_in(old(a).ns@, fs@), n_ok(n),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && reads_as(gs@, fs@, old(a).ns@, ad, n, final(a).ns@, t),
{
    let ghost a0 = *a;
    let b = intern(a, Node::Var(V_BASE));
    let ghost a1 = *a;
    let x = match less(a, ad, b, 4) { Some(x) => x, None => { proof { lemma_ext_trans(a0, a1, *a); } return None; } };
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); crate::tv_cut::lemma_facts_ext(a0, a2, fs@); }
    let (lo, hi) = reach(a, fs, x, 4);
    // a table, no more
    if lo > hi || hi - lo > 4096 || hi > 0xffff_ffff || !covers(gs, lo, hi + n as u64) { return None; }
    let t = intern(a, Node::Load(n, ad));
    proof {
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho| q.vars.len() >= V_CUT && facts_ok(a0.ns@, q, fs@) implies lo <= #[trigger] val(a.ns@, q, x) <= hi && val(a.ns@, q, x) == wrap(val(a0.ns@, q, ad) - q.vars[0]) by {
            lemma_ext_val(a2, *a, q, x);
            assert(facts_ok(a2.ns@, q, fs@));
            lemma_ext_val(a0, a1, q, ad);
            assert(val(a1.ns@, q, b) == q.vars[0]);
        }
        lemma_sym_tab(gs@, fs@, a0, *a, b, x, ad, n, lo, hi, t);
    }
    Some(t)
}

} // verus!
