//! The route tries' keys (9b4 F30, design §9.4): a connection ID of at most 20 bytes as three big-endian words
//! (bytes 0-7, 8-15, and 16-19 with the length in the low byte, zero-padded, so the encoding is injective); a reset
//! token as its two big-endian words.
use vstd::prelude::*;

use crate::codes::MAX_CID_LEN;

verus! {

/// Byte `i` of `s`, 0 past its end.
pub open spec fn pb(s: Seq<u8>, i: int) -> nat {
    if 0 <= i < s.len() {
        s[i] as nat
    } else {
        0
    }
}

/// The big-endian value of the `n` bytes of `s` from `o`, zero-padded.
pub open spec fn wbe(s: Seq<u8>, o: int, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        wbe(s, o, (n - 1) as nat) * 256 + pb(s, o + n - 1)
    }
}

pub open spec fn p256(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        256 * p256((n - 1) as nat)
    }
}

/// A connection ID's trie key.
pub open spec fn enc_cid(k: Seq<u8>) -> (u64, u64, u64) {
    (wbe(k, 0, 8) as u64, wbe(k, 8, 8) as u64, (wbe(k, 16, 4) * 256 + k.len()) as u64)
}

/// A reset token's words.
pub open spec fn tw0(t: Seq<u8>) -> u64 {
    wbe(t, 0, 8) as u64
}

pub open spec fn tw1(t: Seq<u8>) -> u64 {
    wbe(t, 8, 8) as u64
}

pub proof fn lemma_wbe_bound(s: Seq<u8>, o: int, n: nat)
    ensures
        wbe(s, o, n) < p256(n),
    decreases n,
{
    if n > 0 {
        lemma_wbe_bound(s, o, (n - 1) as nat);
        assert(pb(s, o + n - 1) < 256);
    }
}

pub proof fn lemma_p256_values()
    ensures
        p256(4) == 0x1_0000_0000,
        p256(8) == 0x1_0000_0000_0000_0000,
{
    reveal_with_fuel(p256, 9);
}

/// Equal words have equal bytes.
pub proof fn lemma_wbe_inj(s1: Seq<u8>, o1: int, s2: Seq<u8>, o2: int, n: nat)
    requires
        wbe(s1, o1, n) == wbe(s2, o2, n),
    ensures
        forall|i: int| 0 <= i < n ==> #[trigger] pb(s1, o1 + i) == pb(s2, o2 + i),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        let (x1, x2) = (wbe(s1, o1, m), wbe(s2, o2, m));
        let (r1, r2) = (pb(s1, o1 + m), pb(s2, o2 + m));
        assert(r1 < 256 && r2 < 256);
        assert(x1 * 256 + r1 == x2 * 256 + r2);
        assert(x1 == x2 && r1 == r2) by (nonlinear_arith)
            requires
                x1 * 256 + r1 == x2 * 256 + r2,
                r1 < 256,
                r2 < 256,
                0 <= r1,
                0 <= r2,
        ;
        lemma_wbe_inj(s1, o1, s2, o2, m);
        assert forall|i: int| 0 <= i < n implies #[trigger] pb(s1, o1 + i) == pb(s2, o2 + i) by {
            if i < m {
                assert(pb(s1, o1 + i) == pb(s2, o2 + i));
            }
        }
    }
}

/// The connection ID encoding is injective on keys of at most 20 bytes.
pub proof fn lemma_enc_cid_inj(k1: Seq<u8>, k2: Seq<u8>)
    requires
        k1.len() <= MAX_CID_LEN,
        k2.len() <= MAX_CID_LEN,
        enc_cid(k1) == enc_cid(k2),
    ensures
        k1 == k2,
{
    lemma_p256_values();
    lemma_wbe_bound(k1, 0, 8);
    lemma_wbe_bound(k2, 0, 8);
    lemma_wbe_bound(k1, 8, 8);
    lemma_wbe_bound(k2, 8, 8);
    lemma_wbe_bound(k1, 16, 4);
    lemma_wbe_bound(k2, 16, 4);
    let (x1, x2) = (wbe(k1, 16, 4), wbe(k2, 16, 4));
    let (l1, l2) = (k1.len() as nat, k2.len() as nat);
    assert(x1 * 256 + l1 == x2 * 256 + l2);
    assert(x1 == x2 && l1 == l2) by (nonlinear_arith)
        requires
            x1 * 256 + l1 == x2 * 256 + l2,
            l1 < 256,
            l2 < 256,
    ;
    lemma_wbe_inj(k1, 0, k2, 0, 8);
    lemma_wbe_inj(k1, 8, k2, 8, 8);
    lemma_wbe_inj(k1, 16, k2, 16, 4);
    assert forall|i: int| 0 <= i < k1.len() implies k1[i] == k2[i] by {
        if i < 8 {
            assert(pb(k1, 0 + i) == pb(k2, 0 + i));
        } else if i < 16 {
            assert(pb(k1, 8 + (i - 8)) == pb(k2, 8 + (i - 8)));
        } else {
            assert(pb(k1, 16 + (i - 16)) == pb(k2, 16 + (i - 16)));
        }
    }
    assert(k1 =~= k2);
}

/// A token's two words determine it.
pub proof fn lemma_tok_inj(t1: Seq<u8>, t2: Seq<u8>)
    requires
        t1.len() == 16,
        t2.len() == 16,
        tw0(t1) == tw0(t2),
        tw1(t1) == tw1(t2),
    ensures
        t1 == t2,
{
    lemma_p256_values();
    lemma_wbe_bound(t1, 0, 8);
    lemma_wbe_bound(t2, 0, 8);
    lemma_wbe_bound(t1, 8, 8);
    lemma_wbe_bound(t2, 8, 8);
    lemma_wbe_inj(t1, 0, t2, 0, 8);
    lemma_wbe_inj(t1, 8, t2, 8, 8);
    assert forall|i: int| 0 <= i < 16 implies t1[i] == t2[i] by {
        if i < 8 {
            assert(pb(t1, 0 + i) == pb(t2, 0 + i));
        } else {
            assert(pb(t1, 8 + (i - 8)) == pb(t2, 8 + (i - 8)));
        }
    }
    assert(t1 =~= t2);
}

/// Byte `i` of `b[o..o + n]`, 0 past its end.
fn byte_at(b: &[u8], o: usize, n: usize, i: usize) -> (r: u64)
    requires
        o + n <= b.len(),
    ensures
        r == pb(b@.subrange(o as int, o + n), i as int),
        r < 256,
{
    if i < n {
        b[o + i] as u64
    } else {
        0
    }
}

/// The big-endian word of `b[o..o + n]`'s bytes `s..s + 8`, zero-padded.
fn word8(b: &[u8], o: usize, n: usize, s: usize) -> (r: u64)
    requires
        o + n <= b.len(),
        s <= 16,
    ensures
        r == wbe(b@.subrange(o as int, o + n), s as int, 8),
{
    let ghost k = b@.subrange(o as int, o + n);
    let x0 = byte_at(b, o, n, s);
    let x1 = byte_at(b, o, n, s + 1);
    let x2 = byte_at(b, o, n, s + 2);
    let x3 = byte_at(b, o, n, s + 3);
    let x4 = byte_at(b, o, n, s + 4);
    let x5 = byte_at(b, o, n, s + 5);
    let x6 = byte_at(b, o, n, s + 6);
    let x7 = byte_at(b, o, n, s + 7);
    let w2 = x0 * 256 + x1;
    let w3 = w2 * 256 + x2;
    let w4 = w3 * 256 + x3;
    let w5 = w4 * 256 + x4;
    let w6 = w5 * 256 + x5;
    let w7 = w6 * 256 + x6;
    proof {
        reveal_with_fuel(wbe, 9);
        assert(wbe(k, s as int, 7) == w7);
        assert(w7 < 0x100_0000_0000_0000);
    }
    w7 * 256 + x7
}

/// The trie key of the connection ID `b[o..o + n]`.
pub fn enc_cid_at(b: &[u8], o: usize, n: usize) -> (r: (u64, u64, u64))
    requires
        o + n <= b.len(),
        n <= MAX_CID_LEN,
    ensures
        r == enc_cid(b@.subrange(o as int, o + n)),
{
    let ghost k = b@.subrange(o as int, o + n);
    let a = word8(b, o, n, 0);
    let c = word8(b, o, n, 8);
    let x0 = byte_at(b, o, n, 16);
    let x1 = byte_at(b, o, n, 17);
    let x2 = byte_at(b, o, n, 18);
    let x3 = byte_at(b, o, n, 19);
    let w = ((x0 * 256 + x1) * 256 + x2) * 256 + x3;
    proof {
        reveal_with_fuel(wbe, 5);
        lemma_p256_values();
        lemma_wbe_bound(k, 0, 8);
        lemma_wbe_bound(k, 8, 8);
        assert(wbe(k, 16, 4) == w);
    }
    (a, c, w * 256 + n as u64)
}

/// A reset token's two words.
pub fn tok_words(t: &[u8; 16]) -> (r: (u64, u64))
    ensures
        r == (tw0(t@), tw1(t@)),
{
    let s = t.as_slice();
    proof {
        assert(s@.subrange(0, 16) =~= t@);
        lemma_p256_values();
        lemma_wbe_bound(t@, 0, 8);
        lemma_wbe_bound(t@, 8, 8);
    }
    (word8(s, 0, 16, 0), word8(s, 0, 16, 8))
}

} // verus!
