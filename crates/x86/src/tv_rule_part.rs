//! Bytes cut out of a wider load are a load of those bytes: compiled code reads 8 bytes at once and shifts where the MIR reads each.
use crate::state::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma2_to64_rest, pow2};
use vstd::prelude::*;

verus! {

pub open spec fn n1248(n: u8) -> bool { n == 1 || n == 2 || n == 4 || n == 8 }

/// Bytes `j .. j + n` of the `m` at `p`.
proof fn lemma_cut(mem: Map<u64, u8>, p: u64, m: u8, j: u8, n: u8)
    requires n1248(m), n1248(n), j + n <= m,
    ensures (le_bytes(mem, p, m as nat) / pow2(8 * j as nat)) % bmod(n) == le_bytes(mem, wrap(p + j), n as nat),
{
    let r = (m - j) as nat;
    crate::tv_xmm::lemma_le_split(mem, p, j as nat, r);
    crate::tv_xmm::lemma_le_split(mem, wrap(p + j), n as nat, (r - n) as nat);
    crate::xops::lemma_le_bound(mem, p, j as nat);
    crate::xops::lemma_le_bound(mem, wrap(p + j), n as nat);
    let (lo, hi, k) = (le_bytes(mem, p, j as nat) as int, le_bytes(mem, wrap(p + j), r) as int, pow2(8 * j as nat) as int);
    vstd::arithmetic::power2::lemma_pow2_pos(8 * j as nat);
    assert(lo + k * hi == hi * k + lo) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(lo + k * hi, k, hi, lo);
    let (l2, h2) = (le_bytes(mem, wrap(p + j), n as nat) as int, le_bytes(mem, wrap(wrap(p + j) + n), (r - n) as nat) as int);
    lemma2_to64();
    lemma2_to64_rest();
    assert(pow2(8 * n as nat) == bmod(n));
    assert(l2 + bmod(n) * h2 == h2 * bmod(n) + l2) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(l2 + bmod(n) * h2, bmod(n) as int, h2, l2);
}

/// `t` is `load_m(p) >> 8 j`, or the load itself.
fn shifted(a: &Arena, t: usize) -> (r: Option<(u8, usize, u8)>)
    requires a.wf(), a.has(t),
    ensures r matches Some((m, p, j)) ==> n1248(m) && j < m && a.has(p) && forall|q: Rho| #[trigger] val(a.ns@, q, t) == le_bytes(q.mem, val(a.ns@, q, p), m as nat) / pow2(8 * j as nat),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); lemma2_to64(); }
    let (l, c) = match a.ns[t] {
        Node::Bin(Op::Shr, x, y) => match as_const(a, y) { Some(c) => (x, c), None => return None },
        _ => (t, 0),
    };
    let (m, p) = match a.ns[l] { Node::Load(m, p) => (m, p), _ => return None };
    proof { assert(node_ok(a.ns@[l as int], l as int)); }
    if !(m == 1 || m == 2 || m == 4 || m == 8) || c % 8 != 0 || c / 8 >= m as u64 { return None; }
    let j = (c / 8) as u8;
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == le_bytes(q.mem, val(a.ns@, q, p), m as nat) / pow2(8 * j as nat) by {
            let v = le_bytes(q.mem, val(a.ns@, q, p), m as nat);
            crate::tv_bits::lemma_le_bmod(q.mem, val(a.ns@, q, p), m);
            assert(val(a.ns@, q, l) == v);
            assert(8 * j as nat == c);
            vstd::arithmetic::power2::lemma_pow2_pos(8 * j as nat);
            vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(v as int, 1, pow2(8 * j as nat) as int);
            if let Node::Bin(Op::Shr, x, y) = a.ns@[t as int] { lemma_node_bin(*a, t, Op::Shr, x, y); lemma_node_const(*a, y, c); }
            else { assert(pow2(0) == 1); }
        }
    }
    Some((m, p, j))
}

/// `i`, or the load of the bytes that it cuts out of a wider one.
pub fn part(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); lemma2_to64(); }
    let (n, t) = match a.ns[i] {
        Node::Low(n, t) => if n == 0 { return i; } else { (n, t) },
        Node::Bin(Op::Shr, _, _) => (0, i),
        _ => return i,
    };
    let (m, p, j) = match shifted(a, t) { Some(x) => x, None => return i };
    let k = if n == 0 { m - j } else { n };
    if !(k == 1 || k == 2 || k == 4 || k == 8) || k > m - j { return i; }
    let o = bin_c(a, Op::Add, p, j as u64, 8);
    let ghost a1 = *a;
    let r = intern(a, Node::Load(k, o));
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert(node_ok(a.ns@[r as int], r as int));
        assert(a.ns@[r as int] == Node::Load(k, o));
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            let vp = val(a0.ns@, q, p);
            assert(val(a.ns@, q, r) == le_bytes(q.mem, val(a.ns@, q, o), k as nat) as u64);
            lemma_ext_val(a1, *a, q, o);
            assert(val(a1.ns@, q, o) == wrap(vp + j));
            lemma_cut(q.mem, vp, m, j, k);
            crate::tv_bits::lemma_le_bmod(q.mem, wrap(vp + j), k);
            let w = val(a0.ns@, q, t);
            assert(w == le_bytes(q.mem, vp, m as nat) / pow2(8 * j as nat));
            let x = le_bytes(q.mem, vp, m as nat) / pow2(8 * j as nat);
            assert(x % bmod(k) == le_bytes(q.mem, wrap(vp + j), k as nat));
            if a0.ns@[i as int] is Low {
                assert(val(a0.ns@, q, i) == (w as nat % bmod(n)) as u64);
                if n == 0 { lemma_rest(q.mem, vp, m, j); assert(bmod(0) == 0x1_0000_0000_0000_0000); vstd::arithmetic::div_mod::lemma_small_mod(w as nat, bmod(0)); }
            } else { assert(t == i && n == 0); lemma_rest(q.mem, vp, m, j); }
            assert(val(a.ns@, q, r) == val(a0.ns@, q, i));
        }
    }
    r
}

/// What the shift leaves is no wider than the bytes left.
proof fn lemma_rest(mem: Map<u64, u8>, p: u64, m: u8, j: u8)
    requires n1248(m), j < m, n1248((m - j) as u8),
    ensures (le_bytes(mem, p, m as nat) / pow2(8 * j as nat)) % bmod((m - j) as u8) == le_bytes(mem, p, m as nat) / pow2(8 * j as nat),
{
    let r = (m - j) as nat;
    crate::tv_xmm::lemma_le_split(mem, p, j as nat, r);
    crate::xops::lemma_le_bound(mem, p, j as nat);
    let (lo, hi, k) = (le_bytes(mem, p, j as nat) as int, le_bytes(mem, wrap(p + j), r) as int, pow2(8 * j as nat) as int);
    vstd::arithmetic::power2::lemma_pow2_pos(8 * j as nat);
    assert(lo + k * hi == hi * k + lo) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(lo + k * hi, k, hi, lo);
    crate::tv_bits::lemma_le_bmod(mem, wrap(p + j), (m - j) as u8);
    vstd::arithmetic::div_mod::lemma_small_mod(hi as nat, bmod((m - j) as u8));
}

} // verus!
