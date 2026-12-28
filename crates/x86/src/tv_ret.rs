//! Where the machine's result is and that it is the MIR result (docs/x86/design.md §8.5): the bytes of rax and rdx are
//! compared with the symbolic MIR value along the result's shape (`tv_layout`). Padding and the bytes above the value are
//! not looked at.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::*;
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{put_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::tv_entry_sig::{lemma_rd_shift, lemma_reg_le};
use crate::tv_mode::RM;
#[cfg(verus_keep_ghost)]
use crate::tv_mode::{mode_of, rm_ok};
use crate::tv_mx::eq_under;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_layout::*;
#[cfg(verus_keep_ghost)]
use crate::tv_log::log_rg;
use crate::tv_mir_agg::{arr_get, arr_len};
#[cfg(verus_keep_ghost)]
use crate::tv_mir_agg::{elem_is, len_is};
use crate::tv_step_rg::{lin, Lin};
#[cfg(verus_keep_ghost)]
use crate::tv_step_rg::{lemma_wrap_id, lin_ok, oval};
#[cfg(verus_keep_ghost)]
use crate::tv_step_wr::{lemma_put_byte, lemma_put_off};
use crate::tv_sym::*;
use crate::tv_term::*;
use ctcore::sem::Val;
#[cfg(verus_keep_ghost)]
use ctmir::interp_val::{cv, cvs, lemma_cv};
use ctmir::interp_val::CVal;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, lemma_pow2_pos, pow2};
use vstd::prelude::*;

verus! {

/// The result's shape and place, and the number of parameters.
/// `z`: the bytes of the result area, for `RM::Area`; its address is `lay.ptrs[slots][0]`.
/// `unit`: the result is `()`, which its callers rely on.
pub struct RK { pub sh: Sh, pub at: RM, pub slots: usize, pub z: u64, pub unit: bool }

/// The bytes that hold the result in `s2`.
pub open spec fn ret_rd(at: RM, s2: MState) -> spec_fn(int) -> u8 { value_rd(mode_of(at), s2.gpr[0], s2.gpr[2]) }

/// The result `v` is where `rk` says; an area's address is in rax too.
pub open spec fn ret_val(rk: RK, v: Val, lay: Layout, s2: MState) -> bool {
    &&& rm_ok(rk.at)
    &&& match rk.at {
        RM::Ignore => true,
        RM::Area => {
            let p = lay.ptrs[rk.slots as int][0];
            s2.gpr[0] == p && holds(rk.sh, v, mem_rd(s2.mem, p as int), 0)
        },
        _ => holds(rk.sh, v, ret_rd(rk.at, s2), 0),
    }
}

// ---- the bytes of a register ----

proof fn lemma_byte_shift(w: u64, i: nat, k: nat)
    requires i < 8,
    ensures byte_of(w, (i + k) as int) == byte_of((w as nat / pow2(8 * i)) as u64, k as int),
    decreases i,
{
    lemma2_to64();
    if i > 0 {
        let j = (i - 1) as nat;
        lemma_byte_shift(w / 256, j, k);
        lemma_pow2_pos(8 * j);
        lemma_pow2_adds(8, 8 * j);
        assert(8 + 8 * j == 8 * i);
        vstd::arithmetic::div_mod::lemma_div_denominator(w as int, 256, pow2(8 * j) as int);
        assert((w / 256) as nat / pow2(8 * j) == w as nat / pow2(8 * i));
        assert(byte_of(w, (i + k) as int) == byte_of(w / 256, (j + k) as int));
    } else {
        assert(pow2(0) == 1);
        assert(w as nat / 1 == w as nat);
    }
}

/// `n` bytes of a register from byte `i` on.
pub proof fn lemma_part(f: spec_fn(int) -> u8, w: u64, o: int, i: nat, n: u8)
    requires n_ok(n), i + n <= 8, forall|k: int| 0 <= k < n ==> #[trigger] f(o + k) == byte_of(w, (i + k) as int),
    ensures rd_le(f, o, n as nat) == (w as nat / pow2(8 * i)) % bmod(n),
{
    let v = (w as nat / pow2(8 * i)) as u64;
    lemma_pow2_pos(8 * i);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(w as int, 1, pow2(8 * i) as int);
    let g = reg_rd(n as nat, v, n as nat, 0);
    assert forall|k: int| 0 <= k < n implies f(o + k) == #[trigger] g(0 + k) by { lemma_byte_shift(w, i, k as nat); }
    lemma_rd_shift(f, g, o, 0, n as nat);
    lemma_reg_le(v, n, n as nat, 0);
}

// ---- the bytes as terms ----

/// Where bytes come from: `n` bytes of the register term `w`; or `n0` bytes of `w0`, then `w1` from offset `o1` on
/// (`abi_pass::value_rd`); or the `z` bytes of memory at `p` after the writes `log` (`tv_mem::lmem`).
pub enum Sr { Reg { n: usize, w: usize }, Regs { n0: usize, w0: usize, o1: usize, w1: usize }, Mem { p: usize, z: u64, log: Vec<Wr> } }

pub open spec fn sr_in(ns: Seq<Node>, s: Sr) -> bool {
    match s {
        Sr::Reg { n, w } => n <= 8 && w < ns.len(),
        Sr::Regs { n0, w0, o1, w1 } => n0 <= o1 <= 8 && w0 < ns.len() && w1 < ns.len(),
        Sr::Mem { p, z, log } => p < ns.len() && log_in(ns, log@),
    }
}

pub open spec fn sr_is(ns: Seq<Node>, q: Rho, s: Sr, rd: spec_fn(int) -> u8) -> bool {
    match s {
        Sr::Reg { n, w } => rd == reg_rd(n as nat, val(ns, q, w), n as nat, 0),
        Sr::Regs { n0, w0, o1, w1 } => rd == reg_rd(n0 as nat, val(ns, q, w0), o1 as nat, val(ns, q, w1)),
        Sr::Mem { p, z, log } => val(ns, q, p) + z <= 0x1_0000_0000_0000_0000 && (forall|a: u64| val(ns, q, p) <= a < val(ns, q, p) + z ==> #[trigger] q.mem.dom().contains(a))
            && forall|k: int| 0 <= k < z ==> #[trigger] rd(k) == lmem(ns, q, log@)[(val(ns, q, p) + k) as u64],
    }
}

pub proof fn lemma_sr_ext(a: Arena, b: Arena, s: Sr)
    requires ext(a, b), sr_in(a.ns@, s),
    ensures sr_in(b.ns@, s), forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] sr_is(b.ns@, q, s, rd) == sr_is(a.ns@, q, s, rd),
{
    lemma_ext(a, b);
    if let Sr::Mem { p, z, log } = s {
        lemma_lmem_ext(a, b, rho0(), log@);
        assert forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] sr_is(b.ns@, q, s, rd) == sr_is(a.ns@, q, s, rd) by {
            lemma_lmem_ext(a, b, q, log@);
        }
    }
}

proof fn lemma_shr(v: u64, i: usize)
    requires i < 8,
    ensures op_val(Op::Shr, v, (8 * i) as u64) == v as nat / pow2(8 * i as nat), i == 0 ==> v == v as nat / pow2(8 * i as nat),
{
    let k = (8 * i) as u64;
    lemma_pow2_pos(k as nat);
    lemma_shr_by(v, k);
    if i == 0 { lemma_by_one(v); }
}

proof fn lemma_shr_by(v: u64, k: u64)
    requires k < 64,
    ensures op_val(Op::Shr, v, k) == v as nat / pow2(k as nat),
{
    vstd::bits::lemma_u64_shr_is_div(v, k);
}

proof fn lemma_by_one(v: u64)
    ensures v == v as nat / pow2(0),
{
    lemma2_to64();
    vstd::arithmetic::div_mod::lemma_div_basics(v as int);
}

/// Bytes `i..i + n` of the word `w`.
pub fn x_sub(a: &mut Arena, w: usize, i: usize, n: u8) -> (t: usize)
    requires old(a).wf(), old(a).has(w), n_ok(n), i + n <= 8,
    ensures grew(*old(a), *final(a), t), forall|q: Rho| #[trigger] val(final(a).ns@, q, t) == (val(old(a).ns@, q, w) as nat / pow2(8 * i as nat)) % bmod(n),
{
    hide(op_val);
    let ghost a0 = *a;
    let x = if i == 0 { w } else { bin_c(a, Op::Shr, w, 8 * i as u64, 8) };
    let ghost a1 = *a;
    let t = low(a, n, x);
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == (val(a0.ns@, q, w) as nat / pow2(8 * i as nat)) % bmod(n) by {
            let v = val(a0.ns@, q, w);
            if i == 0 { assert(val(a1.ns@, q, x) == v); } else { assert(val(a1.ns@, q, x) == op_val(Op::Shr, v, (8 * i) as u64)); }
            lemma_shr(v, i);
        }
    }
    t
}

fn id_eq(x: Option<usize>, y: Option<usize>) -> (r: bool)
    ensures r == (x == y),
{
    match (x, y) { (Some(i), Some(j)) => i == j, (None, None) => true, _ => false }
}

proof fn lemma_shift(s: int, k: u64, l: u64, c: u64)
    requires c == l.wrapping_sub(k),
    ensures wrap(s + l) == wrap(wrap(s + k) + c),
{
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_add_mod_noop(s + k, c as int, m);
    vstd::arithmetic::div_mod::lemma_small_mod(c as nat, m as nat);
    if l >= k { assert(s + k + c == s + l); } else { assert(s + k + c == m + (s + l)); vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(s + l, m); }
}

/// The sum `t` has a difference in it, or a multiple of one or of a sum: a place in a ring, `p + (h + i - n) * 56`. Or the low bits of an index, which `tv_whole` puts together with its high ones.
fn taken(a: &Arena, t: usize, fuel: u8) -> bool
    requires a.wf(), a.has(t),
    decreases fuel,
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(Op::Sub, _, _) => true,
        Node::Bin(Op::And, _, y) => as_const(a, y).is_some(),
        Node::Bin(Op::Add, x, y) => fuel > 0 && (taken(a, x, fuel - 1) || taken(a, y, fuel - 1)),
        Node::Bin(Op::Mul, x, y) => fuel > 0 && as_const(a, y).is_some() && (matches!(a.ns[x], Node::Bin(Op::Add, _, _)) || taken(a, x, fuel - 1)),
        _ => false,
    }
}

/// `t` is `p + c` as a linear form: an index `n - (l - i)` counted from the end, which MIR has as `i + (n - l)`.
fn far(a: &Arena, t: usize, p: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(t), a.has(p),
    ensures r matches Some(c) ==> forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, p) + c),
{
    let l = crate::tv_lin::diff(a, t, p);
    if l.ts.len() > 0 { return None; }
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, p) + l.k) by {
            let (v, w) = (val(a.ns@, q, t) as int, val(a.ns@, q, p) as int);
            assert(crate::tv_lin::cg(crate::tv_lin::lval(a.ns@, q, l), v - w));
            assert(crate::tv_lin::lval(a.ns@, q, l) == l.k);
            crate::tv_lin::lemma_cg_add(l.k as int, v - w, w, w);
            vstd::arithmetic::div_mod::lemma_small_mod(v as nat, 0x1_0000_0000_0000_0000);
        }
    }
    Some(l.k)
}

/// `t` and `p` are plainly one place and a constant (`x_off` without `far`).
pub fn near(a: &Arena, t: usize, p: usize) -> bool
    requires a.wf(), a.has(t), a.has(p),
{
    let (l, k) = (lin(a, t, 4), lin(a, p, 4));
    (id_eq(l.x, k.x) && id_eq(l.y, k.y)) || (id_eq(l.x, k.y) && id_eq(l.y, k.x))
}

/// `t` is `p + c`: `c`.
pub fn x_off(a: &Arena, t: usize, p: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(t), a.has(p),
    ensures r matches Some(c) ==> forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, p) + c),
{
    let (l, k) = (lin(a, t, 4), lin(a, p, 4));
    let same = (id_eq(l.x, k.x) && id_eq(l.y, k.y)) || (id_eq(l.x, k.y) && id_eq(l.y, k.x));
    if !same { return if taken(a, t, 3) || taken(a, p, 3) { far(a, t, p) } else { None }; }
    let c = l.c.wrapping_sub(k.c);
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, p) + c) by {
            let s = oval(a.ns@, q, k.x) + oval(a.ns@, q, k.y);
            assert(oval(a.ns@, q, l.x) + oval(a.ns@, q, l.y) == s);
            assert(val(a.ns@, q, p) == wrap(s + k.c) && val(a.ns@, q, t) == wrap(s + l.c));
            lemma_shift(s, k.c, l.c, c);
        }
    }
    Some(c)
}

/// The bytes `off..off + n` at `p` after `log` are those after its first `i` writes.
spec fn log_same(ns: Seq<Node>, p: usize, z: u64, log: Seq<Wr>, i: int, off: int, n: int) -> bool {
    forall|q: Rho, k: int| val(ns, q, p) + z <= 0x1_0000_0000_0000_0000 && (forall|a: u64| val(ns, q, p) <= a < val(ns, q, p) + z ==> #[trigger] q.mem.dom().contains(a)) && off <= k < off + n
        ==> #[trigger] lmem(ns, q, log)[(val(ns, q, p) + k) as u64] == lmem(ns, q, log.take(i))[(val(ns, q, p) + k) as u64]
}

/// Writes unmap nothing.
proof fn lemma_log_dom(ns: Seq<Node>, q: Rho, log: Seq<Wr>)
    ensures forall|a: u64| #[trigger] q.mem.dom().contains(a) ==> lmem(ns, q, log).dom().contains(a),
    decreases log.len(),
{
    if log.len() > 0 {
        let w = log.last();
        lemma_log_dom(ns, q, log.drop_last());
        lemma_put_dom(lmem(ns, q, log.drop_last()), val(ns, q, w.at), w.n as nat, val(ns, q, w.t) as nat);
    }
}

proof fn lemma_put_dom(m: Map<u64, u8>, a: u64, n: nat, v: nat)
    ensures forall|x: u64| #[trigger] m.dom().contains(x) ==> put_bytes(m, a, n, v).dom().contains(x),
    decreases n,
{
    broadcast use vstd::map::group_map_lemmas;
    if n > 0 {
        let m1 = m.insert(a, (v % 0x100) as u8);
        lemma_put_dom(m1, wrap(a + 1), (n - 1) as nat, v / 0x100);
        assert forall|x: u64| #[trigger] m.dom().contains(x) implies put_bytes(m, a, n, v).dom().contains(x) by { assert(m1.dom().contains(x)); }
    }
}

/// A write that has no byte at `x`, wherever it wraps around, leaves the byte there.
proof fn lemma_put_clear(m: Map<u64, u8>, a: u64, n: nat, v: nat, x: u64)
    requires forall|j: int| 0 <= j < n ==> #[trigger] wrap(a + j) != x,
    ensures put_bytes(m, a, n, v)[x] == m[x],
    decreases n,
{
    broadcast use vstd::map::group_map_lemmas;
    if n > 0 {
        assert(wrap(a + 0) == a);
        let a1 = wrap(a + 1);
        assert forall|j: int| 0 <= j < n - 1 implies #[trigger] wrap(a1 + j) != x by { assert(wrap(a1 + j) == wrap(a + (j + 1))); }
        lemma_put_clear(m.insert(a, (v % 0x100) as u8), a1, (n - 1) as nat, v / 0x100, x);
    }
}

proof fn lemma_clear(b: u64, c: u64, j: int, k: int)
    requires 0 <= j, c + j < 0x1_0000_0000_0000_0000, 0 <= k, b + k <= u64::MAX, c + j != k,
    ensures wrap(wrap(b + c) + j) != b + k,
{
}

/// Write `i - 1` starts `c` bytes past `p` and ends, going up, before it comes round to `p`: byte `k` is not among them.
proof fn lemma_log_miss(ns: Seq<Node>, q: Rho, p: usize, log: Seq<Wr>, i: int, c: u64, k: int)
    requires
        0 < i <= log.len(), c + log[i - 1].n <= 0x1_0000_0000_0000_0000, 0 <= k < c || c + log[i - 1].n <= k,
        val(ns, q, p) + k <= u64::MAX, val(ns, q, log[i - 1].at) == wrap(val(ns, q, p) + c),
    ensures lmem(ns, q, log.take(i))[(val(ns, q, p) + k) as u64] == lmem(ns, q, log.take(i - 1))[(val(ns, q, p) + k) as u64],
{
    let (w, b) = (log[i - 1], val(ns, q, p));
    assert(log.take(i).last() == w && log.take(i).drop_last() =~= log.take(i - 1));
    let at = val(ns, q, w.at);
    let x = (b + k) as u64;
    assert forall|j: int| 0 <= j < w.n implies #[trigger] wrap(at + j) != x by { lemma_clear(b, c, j, k); }
    lemma_put_clear(lmem(ns, q, log.take(i - 1)), at, w.n as nat, val(ns, q, w.t) as nat, x);
}

/// Byte `j` of a write is where it was put, wherever the write wraps around.
proof fn lemma_put_has(m: Map<u64, u8>, a: u64, n: nat, v: u64, j: int)
    requires 0 <= j < n <= 8,
    ensures put_bytes(m, a, n, v as nat)[wrap(a + j)] == byte_of(v, j),
    decreases n,
{
    broadcast use vstd::map::group_map_lemmas;
    reveal_with_fuel(byte_of, 2);
    let a1 = wrap(a + 1);
    let m1 = m.insert(a, (v as nat % 0x100) as u8);
    assert((v as nat / 0x100) as u64 == v / 256);
    if j == 0 {
        assert(wrap(a + 0) == a);
        assert forall|i: int| 0 <= i < n - 1 implies #[trigger] wrap(a1 + i) != a by { lemma_clear(a, 1, i, 0); }
        lemma_put_clear(m1, a1, (n - 1) as nat, v as nat / 0x100, a);
    } else {
        lemma_put_has(m1, a1, (n - 1) as nat, v / 256, j - 1);
        assert(wrap(a1 + (j - 1)) == wrap(a + j));
    }
}

proof fn lemma_turn(b: u64, c: u64, d: int, k: int)
    requires 0 <= d < 8, wrap(c + d) == k, b + k <= u64::MAX,
    ensures wrap(wrap(b + c) + d) == b + k,
{
}

/// `s` is `off - c` modulo 2^64.
proof fn lemma_back_turn(off: u64, c: u64, s: u64, k: int)
    requires s == if off >= c { off - c } else { off - c + 0x1_0000_0000_0000_0000 }, 0 <= k, s + k < 8, off + k <= u64::MAX,
    ensures wrap(c + (s + k)) == off + k,
{
}

/// Write `i - 1` starts `c` bytes past `p`, modulo 2^64: byte `k` past `p` is its byte `d`.
proof fn lemma_log_hit(ns: Seq<Node>, q: Rho, p: usize, log: Seq<Wr>, i: int, c: u64, k: int, d: int)
    requires
        0 < i <= log.len(), 0 <= d < log[i - 1].n <= 8, 0 <= k, wrap(c + d) == k, val(ns, q, p) + k <= u64::MAX,
        val(ns, q, log[i - 1].at) == wrap(val(ns, q, p) + c),
    ensures lmem(ns, q, log.take(i))[(val(ns, q, p) + k) as u64] == byte_of(val(ns, q, log[i - 1].t), d),
{
    hide(wrap);
    hide(byte_of);
    hide(put_bytes);
    let (w, b) = (log[i - 1], val(ns, q, p));
    assert(log.take(i).last() == w && log.take(i).drop_last() =~= log.take(i - 1));
    let at = val(ns, q, w.at);
    lemma_turn(b, c, d, k);
    lemma_put_has(lmem(ns, q, log.take(i - 1)), at, w.n as nat, val(ns, q, w.t), d);
}

/// The `n` bytes at `off` of the area: the last write over them, if it covers them, or those of the last cut, if none meets them.
#[verifier::spinoff_prover]
pub fn x_log(a: &mut Arena, p: usize, z: u64, log: &Vec<Wr>, off: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(p), log_in(old(a).ns@, log@), n_ok(n),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] sr_is(old(a).ns@, q, Sr::Mem { p, z, log: *log }, rd)
            ==> val(final(a).ns@, q, t) == rd_le(rd, off as int, n as nat),
{
    hide(op_val);
    hide(rd_le);
    hide(lmem);
    hide(byte_of);
    if z > 0xffff_ffff || off as u64 > z || n as u64 > z - off as u64 { return None; }
    let ghost a0 = *a;
    let mut i: usize = log.len();
    assert(log@.take(i as int) =~= log@);
    while i > 0
        invariant
            i <= log@.len(), *a == a0, a0 == *old(a), a0.wf(), a0.has(p), log_in(a0.ns@, log@), n_ok(n), off + n <= z <= 0xffff_ffff,
            log_same(a0.ns@, p, z, log@, i as int, off as int, n as int),
        decreases i,
    {
        let w = log[i - 1];
        proof { assert(wr_in(a0.ns@, log@[i - 1])); }
        let c = match x_off(a, w.at, p) { Some(c) => c, None => return None };
        if c as u128 + w.n as u128 <= off as u128 || off as u64 + n as u64 <= c && c as u128 + w.n as u128 <= 0x1_0000_0000_0000_0000 {
            proof {
                assert forall|q: Rho, k: int| val(a0.ns@, q, p) + z <= 0x1_0000_0000_0000_0000 && (forall|x: u64| val(a0.ns@, q, p) <= x < val(a0.ns@, q, p) + z ==> #[trigger] q.mem.dom().contains(x)) && off <= k < off + n
                    implies #[trigger] lmem(a0.ns@, q, log@)[(val(a0.ns@, q, p) + k) as u64] == lmem(a0.ns@, q, log@.take(i - 1))[(val(a0.ns@, q, p) + k) as u64] by {
                    assert(val(a0.ns@, q, w.at) == wrap(val(a0.ns@, q, p) + c));
                    lemma_log_miss(a0.ns@, q, p, log@, i as int, c, k);
                }
            }
            i = i - 1;
            continue;
        }
        let s = (off as u64).wrapping_sub(c);
        if s as u128 + n as u128 <= w.n as u128 {
            let t = x_sub(a, w.t, s as usize, n);
            proof {
                assert forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] sr_is(a0.ns@, q, Sr::Mem { p, z, log: *log }, rd) implies val(a.ns@, q, t) == rd_le(rd, off as int, n as nat) by {
                    let v = val(a0.ns@, q, w.t);
                    assert(val(a0.ns@, q, w.at) == wrap(val(a0.ns@, q, p) + c));
                    assert forall|k: int| 0 <= k < n implies #[trigger] rd(off + k) == byte_of(v, (s as nat + k) as int) by {
                        lemma_back_turn(off as u64, c, s, k);
                        lemma_log_hit(a0.ns@, q, p, log@, i as int, c, off + k, s + k);
                        assert(lmem(a0.ns@, q, log@)[(val(a0.ns@, q, p) + (off + k)) as u64] == lmem(a0.ns@, q, log@.take(i as int))[(val(a0.ns@, q, p) + (off + k)) as u64]);
                    }
                    lemma_part(rd, v, off as int, s as nat, n);
                }
            }
            return Some(t);
        }
        return None;
    }
    let u = if off == 0 { p } else { bin_c(a, Op::Add, p, off as u64, 8) };
    let ghost a1 = *a;
    let t = load(a, n, u);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] sr_is(a0.ns@, q, Sr::Mem { p, z, log: *log }, rd) implies val(a.ns@, q, t) == rd_le(rd, off as int, n as nat) by {
            let b = val(a0.ns@, q, p);
            assert(val(a1.ns@, q, u) == wrap(b + off)) by { reveal(op_val); lemma_wrap_id(b); }
            let g = mem_rd(q.mem, b as int);
            assert forall|k: int| 0 <= k < n implies rd(off + k) == #[trigger] g(off + k) by {
                lemma_wrap_id((b + (off + k)) as u64);
                assert(lmem(a0.ns@, q, log@)[(b + (off + k)) as u64] == lmem(a0.ns@, q, log@.take(0))[(b + (off + k)) as u64]);
                assert(lmem(a0.ns@, q, log@.take(0)) == q.mem) by { reveal_with_fuel(lmem, 1); }
            }
            lemma_rd_shift(rd, g, off as int, off as int, n as nat);
            crate::tv_entry_sig::lemma_rd_mem(q.mem, b as int, off as int, n as nat);
        }
    }
    Some(t)
}

/// The `n` bytes at `off`.
#[verifier::spinoff_prover]
pub fn x_bytes(a: &mut Arena, s: &Sr, off: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), sr_in(old(a).ns@, *s),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && n_ok(n) && forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] sr_is(old(a).ns@, q, *s, rd)
            ==> val(final(a).ns@, q, t) == rd_le(rd, off as int, n as nat),
{
    hide(op_val);
    hide(rd_le);
    if !(n == 1 || n == 2 || n == 4 || n == 8) || off > 0x1_ffff { return None; }
    let ghost a0 = *a;
    let (w, i) = match s {
        Sr::Reg { n: m, w } => if off + n as usize <= *m { (*w, off) } else { return None },
        Sr::Regs { n0, w0, o1, w1 } => if off + n as usize <= *n0 { (*w0, off) } else if off >= *o1 && off - *o1 + n as usize <= 8 { (*w1, off - *o1) } else { return None },
        Sr::Mem { p, z, log } => return crate::tv_slots::from_log(a, *p, *z, log, off, n),
    };
    let t = x_sub(a, w, i, n);
    proof {
        assert forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] sr_is(a0.ns@, q, *s, rd) implies val(a.ns@, q, t) == rd_le(rd, off as int, n as nat) by {
            let v = val(a0.ns@, q, w);
            assert forall|k: int| 0 <= k < n implies #[trigger] rd(off + k) == byte_of(v, i + k) by {}
            lemma_part(rd, v, off as int, i as nat, n);
        }
    }
    Some(t)
}

// ---- the value against the bytes ----

/// Where the facts hold, the bytes of `s` from `o` on hold `v` by the shape `h`.
pub open spec fn hold_ok(ns: Seq<Node>, fs: Seq<Fact>, h: Sh, v: SV, s: Sr, o: int) -> bool {
    forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(ns, q, fs) && #[trigger] sr_is(ns, q, s, rd) ==> #[trigger] holds(h, sval(ns, q, v), rd, o)
}

proof fn lemma_hold_back(a: Arena, b: Arena, fs: Seq<Fact>, h: Sh, v: SV, s: Sr, o: int)
    requires ext(a, b), facts_in(a.ns@, fs), sv_in(a.ns@, v), sr_in(a.ns@, s), hold_ok(b.ns@, fs, h, v, s, o),
    ensures hold_ok(a.ns@, fs, h, v, s, o),
{
    lemma_facts_ext(a, b, fs);
    lemma_sr_ext(a, b, s);
    assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a.ns@, q, fs) && #[trigger] sr_is(a.ns@, q, s, rd) implies #[trigger] holds(h, sval(a.ns@, q, v), rd, o) by {
        lemma_sval_ext(a, b, q, v);
        assert(sr_is(b.ns@, q, s, rd));
        assert(holds(h, sval(b.ns@, q, v), rd, o));
    }
}

/// The bytes at the tag are those of the variant.
fn x_tag(a: &mut Arena, facts: &Vec<Fact>, t: &Tg, s: &Sr, o: usize) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sr_in(old(a).ns@, *s),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(old(a).ns@, q, facts@) && #[trigger] sr_is(old(a).ns@, q, *s, rd) ==> tg_ok(*t, rd, o as int),
{
    let ghost a0 = *a;
    match t {
        Tg::Any => true,
        Tg::Is { off, n, v } => {
            if o > 0xffff || *off > 0xffff { return false; }
            let x = match x_bytes(a, s, o + *off, *n) { Some(x) => x, None => return false };
            let ghost a1 = *a;
            let c = konst(a, *v);
            let ghost a2 = *a;
            proof { lemma_facts_ext(a0, a2, facts@); lemma_ext(a1, a2); }
            let r = if crate::tv_eqc::fixed(a, facts, x) == Some(*v) { true } else { eq_under(a, facts, x, c) };
            proof {
                if r {
                    assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd) implies tg_ok(*t, rd, o as int) by {
                        assert(facts_ok(a2.ns@, q, facts@));
                        assert(val(a2.ns@, q, x) == val(a1.ns@, q, x));
                        assert(o as int + *off == (o + *off) as int);
                    }
                }
            }
            r
        },
        Tg::Not { off, n, lo, hi } => {
            if o > 0xffff || *off > 0xffff { return false; }
            let x = match x_bytes(a, s, o + *off, *n) { Some(x) => x, None => return false };
            let ghost a1 = *a;
            proof { lemma_facts_ext(a0, a1, facts@); }
            let (l, h) = range(a, facts, x);
            let r = h < *lo || l > *hi;
            proof {
                if r {
                    assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd) implies tg_ok(*t, rd, o as int) by {
                        assert(facts_ok(a1.ns@, q, facts@));
                        assert(l <= val(a1.ns@, q, x) <= h);
                        assert(o as int + *off == (o + *off) as int);
                    }
                }
            }
            r
        },
    }
}

fn x_int(a: &mut Arena, facts: &Vec<Fact>, n: u8, max: u64, v: usize, s: &Sr, o: usize) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sr_in(old(a).ns@, *s), old(a).has(v),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> hold_ok(old(a).ns@, facts@, Sh::Int(n, max), SV::Int(v), *s, o as int),
{
    let ghost a0 = *a;
    let x = match x_bytes(a, s, o, n) { Some(x) => x, None => return false };
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, facts@); lemma_ext(a0, a1); }
    let r = (range(a, facts, x).1 <= max || range(a, facts, v).1 <= max) && eq_under(a, facts, x, v);
    proof {
        if r {
            assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd)
                implies #[trigger] holds(Sh::Int(n, max), sval(a0.ns@, q, SV::Int(v)), rd, o as int) by {
                assert(facts_ok(a1.ns@, q, facts@));
                assert(val(a1.ns@, q, x) == val(a1.ns@, q, v));
                assert(val(a1.ns@, q, v) == val(a0.ns@, q, v));
                assert(val(a1.ns@, q, x) <= max);
            }
        }
    }
    r
}

/// The fields `fs` of an aggregate hold `vs`.
fn x_flds(a: &mut Arena, facts: &Vec<Fact>, fs: &Vec<(usize, Sh)>, vs: &Vec<SV>, s: &Sr, o: usize) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sr_in(old(a).ns@, *s), svs_in(old(a).ns@, vs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> fs@.len() == vs@.len() && forall|i: int| 0 <= i < fs@.len() ==> hold_ok(old(a).ns@, facts@, (#[trigger] fs@[i]).1, vs@[i], *s, o + fs@[i].0),
    decreases fs, 0nat,
{
    let ghost a0 = *a;
    if fs.len() != vs.len() || o > 0xffff { return false; }
    let mut i: usize = 0;
    while i < fs.len()
        invariant
            i <= fs@.len(), fs@.len() == vs@.len(), a0 == *old(a), a.wf(), ext(a0, *a), facts_in(a0.ns@, facts@), sr_in(a0.ns@, *s), svs_in(a0.ns@, vs@), o <= 0xffff,
            forall|j: int| 0 <= j < i ==> hold_ok(a0.ns@, facts@, (#[trigger] fs@[j]).1, vs@[j], *s, o + fs@[j].0),
        decreases fs@.len() - i,
    {
        let ghost a1 = *a;
        proof {
            assert(sv_in(a0.ns@, vs@[i as int]));
            lemma_facts_ext(a0, a1, facts@);
            lemma_sr_ext(a0, a1, *s);
            lemma_sval_ext(a0, a1, rho0(), vs@[i as int]);
        }
        if fs[i].0 > 0xffff { return false; }
        let ok = x_holds(a, facts, &fs[i].1, &vs[i], s, o + fs[i].0);
        proof { lemma_ext_trans(a0, a1, *a); }
        if !ok { return false; }
        proof { lemma_hold_back(a0, a1, facts@, fs@[i as int].1, vs@[i as int], *s, o + fs@[i as int].0); }
        i += 1;
    }
    true
}

/// **The bytes of `s` from `o` on hold `v` by the shape `h`**, wherever the facts hold. A constant is taken as terms first.
pub fn x_holds(a: &mut Arena, facts: &Vec<Fact>, h: &Sh, v: &SV, s: &Sr, o: usize) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sr_in(old(a).ns@, *s), sv_in(old(a).ns@, *v),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> hold_ok(old(a).ns@, facts@, *h, *v, *s, o as int),
    decreases h, 2nat,
{
    if let (SV::C(c), false) = (v, matches!(h, Sh::Arr { .. })) {
        let ghost a0 = *a;
        let l = match lift(a, c) { Some(l) => l, None => return matches!(h, Sh::Zst) };
        let ghost a1 = *a;
        proof { lemma_facts_ext(a0, a1, facts@); lemma_sr_ext(a0, a1, *s); }
        let r = x_hold1(a, facts, h, &l, s, o);
        proof {
            lemma_ext_trans(a0, a1, *a);
            if r {
                assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd) implies #[trigger] holds(*h, sval(a0.ns@, q, *v), rd, o as int) by {
                    assert(sr_is(a1.ns@, q, *s, rd));
                    assert(sval(a1.ns@, q, l) == cv(*c));
                    assert(holds(*h, sval(a1.ns@, q, l), rd, o as int));
                }
            }
        }
        return r;
    }
    x_hold1(a, facts, h, v, s, o)
}

fn x_hold1(a: &mut Arena, facts: &Vec<Fact>, h: &Sh, v: &SV, s: &Sr, o: usize) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sr_in(old(a).ns@, *s), sv_in(old(a).ns@, *v),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> hold_ok(old(a).ns@, facts@, *h, *v, *s, o as int),
    decreases h, 1nat,
{
    let ghost a0 = *a;
    match (h, v) {
        (Sh::Zst, _) => true,
        (Sh::Int(n, max), SV::Int(t)) => x_int(a, facts, *n, *max, *t, s, o),
        (Sh::Tup(fs), SV::Tup(vs)) => {
            let r = x_flds(a, facts, fs, vs, s, o);
            proof {
                if r {
                    assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd) implies #[trigger] holds(*h, sval(a0.ns@, q, *v), rd, o as int) by {
                        lemma_sval_agg(a0.ns@, q, *v);
                        assert forall|i: int| 0 <= i < fs@.len() implies holds((#[trigger] fs@[i]).1, svals(a0.ns@, q, vs@)[i], rd, o + fs@[i].0) by {
                            assert(hold_ok(a0.ns@, facts@, fs@[i].1, vs@[i], *s, o + fs@[i].0));
                            assert(holds(fs@[i].1, sval(a0.ns@, q, vs@[i]), rd, o + fs@[i].0));
                        }
                    }
                }
            }
            r
        },
        (Sh::Adt(ks), SV::Adt(k, vs)) => {
            if *k >= ks.len() { return false; }
            let vr = &ks[*k];
            if !x_tag(a, facts, &vr.tg, s, o) { return false; }
            let ghost a1 = *a;
            proof {
                lemma_facts_ext(a0, a1, facts@);
                lemma_sr_ext(a0, a1, *s);
                assert forall|i: int| 0 <= i < vs@.len() implies sv_in(a1.ns@, #[trigger] vs@[i]) by {
                    assert(sv_in(a0.ns@, vs@[i]));
                    lemma_sval_ext(a0, a1, rho0(), vs@[i]);
                }
            }
            let r = x_flds(a, facts, &vr.fs, vs, s, o);
            proof {
                lemma_ext_trans(a0, a1, *a);
                if r {
                    assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd) implies #[trigger] holds(*h, sval(a0.ns@, q, *v), rd, o as int) by {
                        lemma_sval_agg(a0.ns@, q, *v);
                        assert(tg_ok(vr.tg, rd, o as int));
                        assert(facts_ok(a1.ns@, q, facts@) && sr_is(a1.ns@, q, *s, rd));
                        assert forall|i: int| 0 <= i < vr.fs@.len() implies holds((#[trigger] vr.fs@[i]).1, svals(a0.ns@, q, vs@)[i], rd, o + vr.fs@[i].0) by {
                            assert(hold_ok(a1.ns@, facts@, vr.fs@[i].1, vs@[i], *s, o + vr.fs@[i].0));
                            assert(sv_in(a0.ns@, vs@[i]));
                            lemma_sval_ext(a0, a1, q, vs@[i]);
                            assert(holds(vr.fs@[i].1, sval(a1.ns@, q, vs@[i]), rd, o + vr.fs@[i].0));
                        }
                    }
                }
            }
            r
        },
        (Sh::Arr { n, z, e }, _) => x_elems(a, facts, *n, *z, &**e, v, s, o),
        _ => false,
    }
}

/// The elements of the array `v` are at `o`, `o + z`, ..
#[verifier::spinoff_prover]
fn x_elems(a: &mut Arena, facts: &Vec<Fact>, n: usize, z: usize, e: &Sh, v: &SV, s: &Sr, o: usize) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sr_in(old(a).ns@, *s), sv_in(old(a).ns@, *v),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(old(a).ns@, q, facts@) && #[trigger] sr_is(old(a).ns@, q, *s, rd)
            ==> (sval(old(a).ns@, q, *v) matches Val::Arr(vs) && vs.len() == n && forall|i: int| 0 <= i < vs.len() ==> holds(*e, #[trigger] vs[i], rd, o + i * z)),
    decreases e, 3nat,
{
    hide(holds);
    let ghost a0 = *a;
    if o > 0xffff || z > 0xffff || n > 0xffff { return false; }
    match arr_len(a, v) { Some(k) => if k != n as u64 { return false; }, None => return false }
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n <= 0xffff, z <= 0xffff, o <= 0xffff, a0 == *old(a), a.wf(), ext(a0, *a), facts_in(a0.ns@, facts@), sr_in(a0.ns@, *s), sv_in(a0.ns@, *v), len_is(a0.ns@, *v, n as u64),
            forall|q: Rho, rd: spec_fn(int) -> u8, j: int| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd) && 0 <= j < i
                ==> holds(*e, #[trigger] sval(a0.ns@, q, *v)->Arr_0[j], rd, o + j * z),
        decreases n - i,
    {
        let ghost a1 = *a;
        let t = konst(a, i as u64);
        let ghost a2 = *a;
        proof { lemma_ext_trans(a0, a1, a2); lemma_sval_ext(a0, a2, rho0(), *v); }
        let x = match arr_get(a, v, t) { Some(x) => x, None => { proof { lemma_ext_trans(a0, a2, *a); } return false } };
        let ghost a3 = *a;
        proof { lemma_ext_trans(a0, a2, a3); lemma_facts_ext(a0, a3, facts@); lemma_sr_ext(a0, a3, *s); }
        proof { assert(i * z <= 0xffff * 0xffff) by (nonlinear_arith) requires i <= 0xffff, z <= 0xffff; }
        let ok = x_holds(a, facts, e, &x, s, o + i * z);
        proof { lemma_ext_trans(a0, a3, *a); }
        if !ok { return false; }
        proof {
            assert forall|q: Rho, rd: spec_fn(int) -> u8, j: int| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd) && 0 <= j < i + 1
                implies holds(*e, #[trigger] sval(a0.ns@, q, *v)->Arr_0[j], rd, o + j * z) by {
                if j == i {
                    lemma_sval_ext(a0, a3, q, *v);
                    lemma_ext_val(a2, a3, q, t);
                    assert(val(a2.ns@, q, t) == i);
                    assert(sr_is(a3.ns@, q, *s, rd) && facts_ok(a3.ns@, q, facts@));
                    assert(sval(a0.ns@, q, *v) is Arr);
                    assert(sval(a3.ns@, q, *v) is Arr);
                    assert(holds(*e, sval(a3.ns@, q, x), rd, (o + i * z) as int));
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd)
            implies (sval(a0.ns@, q, *v) matches Val::Arr(vs) && vs.len() == n && forall|i: int| 0 <= i < vs.len() ==> holds(*e, #[trigger] vs[i], rd, o + i * z)) by {
            assert(sval(a0.ns@, q, *v) is Arr);
        }
    }
    true
}

/// `l` is the constant `c` over any extension of `ns`.
pub open spec fn lifted(ns: Seq<Node>, l: SV, c: CVal) -> bool { sv_in(ns, l) && forall|q: Rho| #[trigger] sval(ns, q, l) == cv(c) }

/// A constant of ints, tuples and ADTs as terms.
pub fn lift(a: &mut Arena, c: &CVal) -> (r: Option<SV>)
    requires old(a).wf(),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(l) ==> lifted(final(a).ns@, l, *c),
    decreases c,
{
    let ghost a0 = *a;
    match c {
        CVal::Int(n) => {
            if *n > 0xffff_ffff_ffff_ffff { return None; }
            let t = konst(a, *n as u64);
            proof { lemma_cv(*c); }
            Some(SV::Int(t))
        },
        CVal::Unit => Some(SV::C(CVal::Unit)),
        CVal::Tup(vs) => match lifts(a, vs) {
            Some(ls) => {
                let l = SV::Tup(ls);
                proof {
                    lemma_cv(*c);
                    assert forall|q: Rho| #[trigger] sval(a.ns@, q, l) == cv(*c) by { lemma_sval_agg(a.ns@, q, l); assert(svals(a.ns@, q, ls@) =~= cvs(vs@)); }
                }
                Some(l)
            },
            None => None,
        },
        CVal::Adt(k, vs) => match lifts(a, vs) {
            Some(ls) => {
                let l = SV::Adt(*k, ls);
                proof {
                    lemma_cv(*c);
                    assert forall|q: Rho| #[trigger] sval(a.ns@, q, l) == cv(*c) by { lemma_sval_agg(a.ns@, q, l); assert(svals(a.ns@, q, ls@) =~= cvs(vs@)); }
                }
                Some(l)
            },
            None => None,
        },
        _ => None,
    }
}

fn lifts(a: &mut Arena, vs: &Vec<CVal>) -> (r: Option<Vec<SV>>)
    requires old(a).wf(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(ls) ==> ls@.len() == vs@.len() && forall|i: int| 0 <= i < vs@.len() ==> lifted(final(a).ns@, #[trigger] ls@[i], vs@[i]),
    decreases vs,
{
    let ghost a0 = *a;
    let mut ls: Vec<SV> = Vec::new();
    let mut i: usize = 0;
    while i < vs.len()
        invariant
            i <= vs@.len(), ls@.len() == i, a0 == *old(a), a.wf(), ext(a0, *a),
            forall|j: int| 0 <= j < i ==> lifted(a.ns@, #[trigger] ls@[j], vs@[j]),
        decreases vs@.len() - i,
    {
        let ghost a1 = *a;
        let l = match lift(a, &vs[i]) { Some(l) => l, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|j: int| 0 <= j < i implies lifted(a.ns@, #[trigger] ls@[j], vs@[j]) by {
                assert(lifted(a1.ns@, ls@[j], vs@[j]));
                lemma_sval_ext(a1, *a, rho0(), ls@[j]);
                assert forall|q: Rho| #[trigger] sval(a.ns@, q, ls@[j]) == cv(vs@[j]) by { lemma_sval_ext(a1, *a, q, ls@[j]); assert(sval(a1.ns@, q, ls@[j]) == cv(vs@[j])); }
            }
        }
        ls.push(l);
        i += 1;
    }
    Some(ls)
}

/// Region `k` of `gs` is the `z` bytes of parameter `arg`, or of the result area if there is none such.
pub fn x_area(gs: &Vec<Rg>, arg: usize, z: u64) -> (r: Option<usize>)
    ensures r matches Some(k) ==> k < gs@.len() && gs@[k as int].arg == arg && gs@[k as int].p < 16 && gs@[k as int].w == 1 && gs@[k as int].len == RLen::Fix(z),
{
    let mut k: usize = 0;
    while k < gs.len()
        invariant k <= gs@.len(),
        decreases gs@.len() - k,
    {
        let g = gs[k];
        if g.arg == arg && g.p < 16 && g.w == 1 && match g.len { RLen::Fix(c) => c == z, _ => false } { return Some(k); }
        k += 1;
    }
    None
}

/// The bytes of the area in `s`.
proof fn lemma_area(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, s: MState, g: Rg, k: int, z: u64, p: usize, slots: int)
    requires
        mrel(ns, q, lay, s0, m, s), 0 <= k < q.gs.len(), q.gs[k] == g, g.arg == slots, g.w == 1, g.len == RLen::Fix(z), val(ns, q, p) == q.vars[V_GPR + g.p],
    ensures
        lay.ptrs[slots][0] == val(ns, q, p),
        sr_is(ns, q, Sr::Mem { p, z, log: m.log }, mem_rd(s.mem, lay.ptrs[slots][0] as int)),
{
    assert(rg_ok(q.gs[k], lay, s0));
    let b = val(ns, q, p);
    assert(b == s0.gpr[g.p as int]);
    let rd = mem_rd(s.mem, b as int);
    assert forall|a: u64| b <= a < b + z implies #[trigger] q.mem.dom().contains(a) by { assert(rg_has(g, s0, a)); }
    assert forall|j: int| 0 <= j < z implies #[trigger] rd(j) == lmem(ns, q, m.log@)[(b + j) as u64] by {
        lemma_wrap_id((b + j) as u64);
        assert(rg_has(g, s0, (b + j) as u64));
    }
}

/// What `x_ret_val` promises.
pub open spec fn ret_at(rk: RK, ns: Seq<Node>, facts: Seq<Fact>, gs: Seq<Rg>, m: MS, stk: u64, v: SV) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && facts_ok(ns, q, facts) && q.gs == gs && #[trigger] mrel(ns, q, lay, s0, m, s)
        ==> ret_val(rk, sval(ns, q, v), lay, s)
}

/// The bytes of parameter `arg`'s region hold `v` by `sh`, wherever `m` is.
pub open spec fn area_at(arg: usize, sh: Sh, ns: Seq<Node>, facts: Seq<Fact>, gs: Seq<Rg>, m: MS, stk: u64, v: SV) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && facts_ok(ns, q, facts) && q.gs == gs && #[trigger] mrel(ns, q, lay, s0, m, s)
        ==> holds(sh, sval(ns, q, v), mem_rd(s.mem, lay.ptrs[arg as int][0] as int), 0)
}

/// The value in region `k`, whose address is the term `p`, from its bytes over the arena `a1`.
#[verifier::spinoff_prover]
proof fn lemma_slot_area(arg: usize, z: u64, sh: Sh, a0: Arena, a1: Arena, facts: Seq<Fact>, gs: Seq<Rg>, m: MS, stk: u64, v: SV, k: int, p: usize, log: Vec<Wr>)
    requires
        ext(a0, a1), facts_in(a0.ns@, facts), sv_in(a0.ns@, v), ms_in(a0.ns@, stk, m), log_rg(a1.ns@, gs, facts, k, m.log@, log@),
        0 <= k < gs.len(), gs[k].arg == arg, gs[k].w == 1, gs[k].len == RLen::Fix(z), p < a1.ns@.len(),
        forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a1.ns@, q, p) == q.vars[V_GPR + gs[k].p],
        hold_ok(a1.ns@, facts, sh, v, Sr::Mem { p, z, log }, 0),
    ensures area_at(arg, sh, a0.ns@, facts, gs, m, stk, v),
{
    hide(holds);
    hide(mrel);
    let sr = Sr::Mem { p, z, log };
    lemma_facts_ext(a0, a1, facts);
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && facts_ok(a0.ns@, q, facts) && q.gs == gs && #[trigger] mrel(a0.ns@, q, lay, s0, m, s)
        implies holds(sh, sval(a0.ns@, q, v), mem_rd(s.mem, lay.ptrs[arg as int][0] as int), 0) by {
        lemma_sval_ext(a0, a1, q, v);
        assert(facts_ok(a1.ns@, q, facts));
        assert(q.vars.len() >= V_CUT) by { reveal(mrel); }
        assert(val(a1.ns@, q, p) == q.vars[V_GPR + gs[k].p]);
        let rd = mem_rd(s.mem, lay.ptrs[arg as int][0] as int);
        lemma_mrel_ext(a0, a1, stk, m, q, lay, s0, s);
        lemma_area(a1.ns@, q, lay, s0, m, s, gs[k], k, z, p, arg as int);
        assert(pin(q, lay, s0) && rg_ok(gs[k], lay, s0)) by { reveal(mrel); }
        let b = val(a1.ns@, q, p);
        assert forall|j: int| 0 <= j < z implies #[trigger] rd(j) == lmem(a1.ns@, q, log@)[(b + j) as u64] by { assert(rg_has(gs[k], s0, (b + j) as u64)); }
        assert(sr_is(a1.ns@, q, sr, rd));
    }
}

/// The address of region `k`'s bytes is the value of its register at the entry.
proof fn lemma_area_ptr(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, s: MState, k: int)
    requires mrel(ns, q, lay, s0, m, s), 0 <= k < q.gs.len(), q.gs[k].p < 16,
    ensures lay.ptrs[q.gs[k].arg as int][0] == q.vars[V_GPR + q.gs[k].p], q.vars.len() >= V_CUT, s.gpr[0] == val(ns, q, m.g@[0]),
{
    assert(rg_ok(q.gs[k], lay, s0));
    let _ = m.g@[0];
}

/// `lemma_rel_ext`, for `mrel`.
proof fn lemma_mrel_ext(a: Arena, b: Arena, stk: u64, m: MS, q: Rho, lay: Layout, s0: MState, s: MState)
    requires ext(a, b), ms_in(a.ns@, stk, m), mrel(a.ns@, q, lay, s0, m, s), stk <= lay.stk,
    ensures mrel(b.ns@, q, lay, s0, m, s),
{
    crate::tv_step_base::lemma_rel_ext(a, b, stk, m);
    let l2 = lay;
    assert(crate::tv_step_base::rel(a.ns@, q, l2, s0, m, stk, s));
    assert(crate::tv_step_base::rel(b.ns@, q, l2, s0, m, stk, s));
}

/// The bytes of parameter `arg`'s region of `z` bytes hold `v` by `sh`.
#[verifier::spinoff_prover]
pub fn x_slot(arg: usize, z: u64, sh: &Sh, a: &mut Arena, facts: &Vec<Fact>, gs: &Vec<Rg>, m: &MS, v: &SV, Ghost(stk): Ghost<u64>) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sv_in(old(a).ns@, *v), ms_in(old(a).ns@, stk, *m),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> area_at(arg, *sh, old(a).ns@, facts@, gs@, *m, stk, *v),
{
    hide(holds);
    hide(area_at);
    hide(hold_ok);
    let ghost a0 = *a;
    let k = match x_area(gs, arg, z) { Some(k) => k, None => return false };
    let p = intern(a, Node::Var(V_GPR + gs[k].p));
    let ghost a1 = *a;
    proof {
        lemma_facts_ext(a0, a1, facts@);
        lemma_ext(a0, a1);
        lemma_lmem_ext(a0, a1, rho0(), m.log@);
        lemma_sval_ext(a0, a1, rho0(), *v);
    }
    let log = crate::tv_log::log_of(a, gs, facts, k, &m.log);
    let ghost glog = log;
    let sr = Sr::Mem { p, z, log };
    let r = x_holds(a, facts, sh, v, &sr, 0);
    proof {
        lemma_ext_trans(a0, a1, *a);
        if r { lemma_slot_area(arg, z, *sh, a0, a1, facts@, gs@, *m, stk, *v, k as int, p, glog); }
    }
    r
}

/// `area_at` over a later arena is so over the arena it grew from.
pub proof fn lemma_area_back(arg: usize, sh: Sh, a: Arena, b: Arena, facts: Seq<Fact>, gs: Seq<Rg>, m: MS, stk: u64, v: SV)
    requires ext(a, b), facts_in(a.ns@, facts), sv_in(a.ns@, v), ms_in(a.ns@, stk, m), area_at(arg, sh, b.ns@, facts, gs, m, stk, v),
    ensures area_at(arg, sh, a.ns@, facts, gs, m, stk, v),
{
    hide(holds);
    hide(mrel);
    lemma_facts_ext(a, b, facts);
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && facts_ok(a.ns@, q, facts) && q.gs == gs && #[trigger] mrel(a.ns@, q, lay, s0, m, s)
        implies holds(sh, sval(a.ns@, q, v), mem_rd(s.mem, lay.ptrs[arg as int][0] as int), 0) by {
        lemma_sval_ext(a, b, q, v);
        lemma_mrel_ext(a, b, stk, m, q, lay, s0, s);
    }
}

/// `x_ret_val` for a result area.
#[verifier::spinoff_prover]
fn x_ret_area(rk: &RK, a: &mut Arena, facts: &Vec<Fact>, gs: &Vec<Rg>, m: &MS, v: &SV, Ghost(stk): Ghost<u64>) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sv_in(old(a).ns@, *v), ms_in(old(a).ns@, stk, *m), rk.at is Area,
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> ret_at(*rk, old(a).ns@, facts@, gs@, *m, stk, *v),
{
    hide(holds);
    let ghost a0 = *a;
    proof { assert(m.g@[0] < a.ns@.len()); }
    if !x_slot(rk.slots, rk.z, &rk.sh, a, facts, gs, m, v, Ghost(stk)) { return false; }
    let ghost a1 = *a;
    let k = match x_area(gs, rk.slots, rk.z) { Some(k) => k, None => return false };
    let p = intern(a, Node::Var(V_GPR + gs[k].p));
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_facts_ext(a0, a2, facts@); lemma_ext(a0, a2); }
    let r = eq_under(a, facts, m.g[0], p);
    proof {
        lemma_ext_trans(a0, a2, *a);
        if r {
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && facts_ok(a0.ns@, q, facts@) && q.gs == gs@ && #[trigger] mrel(a0.ns@, q, lay, s0, *m, s)
                implies ret_val(*rk, sval(a0.ns@, q, *v), lay, s) by {
                lemma_area_ptr(a0.ns@, q, lay, s0, *m, s, k as int);
                lemma_ext_val(a0, a2, q, m.g@[0]);
                assert(facts_ok(a2.ns@, q, facts@));
            }
        }
    }
    r
}

/// **The machine state `m` at the return has the MIR result `v`** where `rk` says; `gs` are the call's regions.
#[verifier::spinoff_prover]
pub fn x_ret_val(rk: &RK, a: &mut Arena, facts: &Vec<Fact>, gs: &Vec<Rg>, m: &MS, v: &SV, Ghost(stk): Ghost<u64>) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sv_in(old(a).ns@, *v), ms_in(old(a).ns@, stk, *m),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> ret_at(*rk, old(a).ns@, facts@, gs@, *m, stk, *v),
{
    hide(holds);
    let ghost a0 = *a;
    proof { assert(m.g@[0] < a.ns@.len() && m.g@[2] < a.ns@.len()); }
    let sr = match rk.at {
        RM::Ignore => return true,
        RM::One(n) => {
            if n > 8 { return false; }
            Sr::Reg { n, w: m.g[0] }
        },
        RM::Two(n0, o1, n1) => {
            if !(n0 <= o1 && o1 <= 8 && n1 <= 8) { return false; }
            Sr::Regs { n0, w0: m.g[0], o1, w1: m.g[2] }
        },
        RM::Area => return x_ret_area(rk, a, facts, gs, m, v, Ghost(stk)),
    };
    let r = x_holds(a, facts, &rk.sh, v, &sr, 0);
    proof {
        if r {
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && facts_ok(a0.ns@, q, facts@) && q.gs == gs@ && #[trigger] mrel(a0.ns@, q, lay, s0, *m, s)
                implies ret_val(*rk, sval(a0.ns@, q, *v), lay, s) by {
                let rd = ret_rd(rk.at, s);
                assert(s.gpr[0] == val(a0.ns@, q, m.g@[0]) && s.gpr[2] == val(a0.ns@, q, m.g@[2]));
                assert(sr_is(a0.ns@, q, sr, rd));
                assert(holds(rk.sh, sval(a0.ns@, q, *v), rd, 0));
            }
        }
    }
    r
}

} // verus!
