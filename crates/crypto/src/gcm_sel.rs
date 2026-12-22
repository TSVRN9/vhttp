//! AES-128-GCM over one buffer `w` whose split into associated data and the rest is secret: one of the four
//! positions `lo + 1 + d`, `d < 4` (RFC 9001 §9.5: the packet number length is under header protection, and
//! the packet number ends the associated data). Every candidate split is worked at its public bounds and the
//! one for `d` is selected under masks, so no branch, index, length or loop count depends on `d`.
use crate::aes::*;
use crate::bytes::*;
use crate::gcm::*;
use byteq::wipe::*;
use byteq::budget::{tick, Budget};
use vstd::prelude::*;

verus! {

/// The select masks for `d`: `m[c]` is 0xff when `c == d`, else 0.
pub open spec fn masks_ok(m: Seq<u8>, d: u8) -> bool {
    &&& m.len() == 4
    &&& forall|c: int| 0 <= c < 4 ==> #[trigger] m[c] == if c == d as int { 0xffu8 } else { 0u8 }
}

/// `n` zero bytes.
pub open spec fn zeros(n: nat) -> Seq<u8> {
    Seq::new(n, |i: int| 0u8)
}

proof fn bv_eq_mask8(z: u16, nz: u16, r: u8, x: u8, c: u8)
    by (bit_vector)
    requires
        z == (x ^ c) as u16,
        nz == ((z + 0xffu16) as u16) >> 8u16,
    ensures
        nz <= 1u16,
        r == (((1u16 - nz) as u16) * 0xffu16) as u8 ==> r == if x == c { 0xffu8 } else { 0u8 },
{
}

/// 0xff when `x == c`, else 0, without a branch: `x ^ c` is nonzero exactly when its sum with 0xff carries.
#[ct::secret(x)] #[ct::public(c)]
fn eq_mask8(x: u8, c: u8) -> (r: u8)
    ensures
        r == if x == c { 0xffu8 } else { 0u8 },
{
    let z = (x ^ c) as u16;
    let nz = (z + 0xff) >> 8u16;
    proof {
        bv_eq_mask8(z, nz, (((1u16 - nz) as u16) * 0xffu16) as u8, x, c);
    }
    ((1 - nz) * 0xff) as u8
}

#[ct::secret(d)]
fn masks(d: u8) -> (m: [u8; 4])
    requires
        d < 4,
    ensures
        masks_ok(m@, d),
{
    let m = [eq_mask8(d, 0), eq_mask8(d, 1), eq_mask8(d, 2), eq_mask8(d, 3)];
    assert(masks_ok(m@, d));
    m
}

proof fn bv_sel4(a0: u8, a1: u8, a2: u8, a3: u8)
    by (bit_vector)
    ensures
        (0xffu8 & a0) | (0u8 & a1) | (0u8 & a2) | (0u8 & a3) == a0,
        (0u8 & a0) | (0xffu8 & a1) | (0u8 & a2) | (0u8 & a3) == a1,
        (0u8 & a0) | (0u8 & a1) | (0xffu8 & a2) | (0u8 & a3) == a2,
        (0u8 & a0) | (0u8 & a1) | (0u8 & a2) | (0xffu8 & a3) == a3,
{
}

/// `[a0, a1, a2, a3][d]` under the masks.
#[ct::secret(m, a0, a1, a2, a3)]
fn sel4(m: &[u8; 4], Ghost(d): Ghost<u8>, a0: u8, a1: u8, a2: u8, a3: u8) -> (r: u8)
    requires
        d < 4,
        masks_ok(m@, d),
    ensures
        r == if d == 0 { a0 } else if d == 1 { a1 } else if d == 2 { a2 } else { a3 },
{
    proof {
        bv_sel4(a0, a1, a2, a3);
        assert(m@[0] == m[0] && m@[1] == m[1] && m@[2] == m[2] && m@[3] == m[3]);
    }
    (m[0] & a0) | (m[1] & a1) | (m[2] & a2) | (m[3] & a3)
}

/// The block `[t0, t1, t2, t3][d]` under the masks.
#[ct::secret(m, t0, t1, t2, t3)]
fn sel_block(m: &[u8; 4], Ghost(d): Ghost<u8>, t0: &[u8; 16], t1: &[u8; 16], t2: &[u8; 16], t3: &[u8; 16], Tracked(bud): Tracked<&mut Budget>) -> (r: ([u8; 16], Ghost<nat>))
    requires
        old(bud).n() >= 16,
        d < 4,
        masks_ok(m@, d),
    ensures
        r.0@ == if d == 0 { t0@ } else if d == 1 { t1@ } else if d == 2 { t2@ } else { t3@ },
        r.1@ == 16,
        final(bud).n() == old(bud).n() - r.1@,
{
    let ghost mut work: nat = 0;
    let mut r = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            old(bud).n() >= 16,
            bud.n() + work == old(bud).n(),
            i <= 16,
            work == i,
            d < 4,
            masks_ok(m@, d),
            forall|k: int| 0 <= k < i ==> #[trigger] r@[k] == if d == 0 { t0@[k] } else if d == 1 { t1@[k] } else if d == 2 {
                t2@[k]
            } else {
                t3@[k]
            },
        decreases 16 - i,
    {
        r[i] = sel4(m, Ghost(d), t0[i], t1[i], t2[i], t3[i]);
        i += 1;
        tick(Tracked(bud), 1);
        proof {
            work = work + 1;
        }
    }
    assert(r@ =~= if d == 0 { t0@ } else if d == 1 { t1@ } else if d == 2 { t2@ } else { t3@ });
    (r, Ghost(work))
}

/// `w[lo + 1 + d .. end]`, then `d` zero bytes: a buffer of the public length `end - lo - 1`.
#[ct::secret(w, m)] #[ct::public(lo, end)]
fn shift_sel(w: &[u8], m: &[u8; 4], Ghost(d): Ghost<u8>, lo: usize, end: usize, Tracked(bud): Tracked<&mut Budget>) -> (x: (Vec<u8>, Ghost<nat>))
    requires
        old(bud).n() >= end - lo,
        d < 4,
        masks_ok(m@, d),
        lo + 4 <= end <= w@.len(),
    ensures
        x.0@ == w@.subrange(lo + 1 + d, end as int) + zeros(d as nat),
        // the allocation and one iteration per byte
        x.1@ == end - lo,
        final(bud).n() == old(bud).n() - x.1@,
{
    let n = end - lo - 1;
    let ghost mut work: nat = 1;
    tick(Tracked(bud), 1);
    let mut x: Vec<u8> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            old(bud).n() >= end - lo,
            bud.n() + work == old(bud).n(),
            d < 4,
            masks_ok(m@, d),
            lo + 4 <= end <= w@.len(),
            n == end - lo - 1,
            i <= n,
            x@.len() == i,
            work == 1 + i,
            forall|k: int| 0 <= k < i ==> #[trigger] x@[k] == if k + d < n { w@[lo + 1 + d + k] } else { 0u8 },
        decreases n - i,
    {
        let a0 = if i < n { w[lo + 1 + i] } else { 0u8 };
        let a1 = if i < n - 1 { w[lo + 2 + i] } else { 0u8 };
        let a2 = if i < n - 2 { w[lo + 3 + i] } else { 0u8 };
        let a3 = if i < n - 3 { w[lo + 4 + i] } else { 0u8 };
        let b = sel4(m, Ghost(d), a0, a1, a2, a3);
        x.push(b);
        i += 1;
        tick(Tracked(bud), 1);
        proof {
            work = work + 1;
        }
    }
    assert(x@ =~= w@.subrange(lo + 1 + d, end as int) + zeros(d as nat));
    (x, Ghost(work))
}

/// `y`'s first `y.len() - d` bytes, then `d` zero bytes.
#[ct::secret(y, m)]
fn keep_sel(y: &[u8], m: &[u8; 4], Ghost(d): Ghost<u8>, Tracked(bud): Tracked<&mut Budget>) -> (x: (Vec<u8>, Ghost<nat>))
    requires
        old(bud).n() >= y@.len() + 1,
        d < 4,
        masks_ok(m@, d),
        3 <= y@.len(),
    ensures
        x.0@ == y@.take(y@.len() - d) + zeros(d as nat),
        // the allocation and one iteration per byte
        x.1@ == y@.len() + 1,
        final(bud).n() == old(bud).n() - x.1@,
{
    let n = y.len();
    let ghost mut work: nat = 1;
    tick(Tracked(bud), 1);
    let mut x: Vec<u8> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            old(bud).n() >= y@.len() + 1,
            bud.n() + work == old(bud).n(),
            d < 4,
            masks_ok(m@, d),
            3 <= y@.len(),
            n == y@.len(),
            i <= n,
            x@.len() == i,
            work == 1 + i,
            forall|k: int| 0 <= k < i ==> #[trigger] x@[k] == if k + d < n { y@[k] } else { 0u8 },
        decreases n - i,
    {
        let v = y[i];
        let a0 = if i < n { v } else { 0u8 };
        let a1 = if i < n - 1 { v } else { 0u8 };
        let a2 = if i < n - 2 { v } else { 0u8 };
        let a3 = if i < n - 3 { v } else { 0u8 };
        let b = sel4(m, Ghost(d), a0, a1, a2, a3);
        x.push(b);
        i += 1;
        tick(Tracked(bud), 1);
        proof {
            work = work + 1;
        }
    }
    assert(x@ =~= y@.take(y@.len() - d) + zeros(d as nat));
    (x, Ghost(work))
}

/// The sum of `aes128_gcm_seal_sel`'s callees' work before its output loops (private: no object code).
proof fn lemma_seal_work(e: int, lo: int, n: int, wr: nat, wx: nat, wg: nat, wv: nat)
    requires
        n == e - lo - 1,
        0 <= lo,
        lo + 4 <= e,
        wr <= c_expand(),
        wx == e - lo,
        wg <= c_gctr_w(n),
        wv <= 40 * e + 158800,
    ensures
        wr + wx + (n + 1) + wg + wv + 1 + e + 16 <= 1300 * e + 200000,
{
    reveal(c_gctr_w);
}

/// `aes128_gcm_open_sel`'s work at its early return: the key schedule, the four tags, the selection, the compare
/// (private: no object code).
proof fn lemma_open_work_tag(l: int, lo: int, wr: nat, wv: nat, wn: nat)
    requires
        0 <= lo,
        lo + 20 <= l,
        wr <= c_expand(),
        wv <= 40 * l + 158800,
        wn == 16,
    ensures
        wr + wv + wn <= 1300 * l + 200000 - (1232 * l + 18413),
{
}

/// `aes128_gcm_open_sel`'s work at its last return: then the shift, y's n + 1, GCTR and the keep (private).
proof fn lemma_open_work(l: int, lo: int, n: int, wt: nat, wx: nat, wg: nat, wk: nat)
    requires
        n == l - 16 - lo - 1,
        0 <= lo,
        lo + 20 <= l,
        wt <= 1300 * l + 200000 - (1232 * l + 18413),
        wx == l - 16 - lo,
        wg <= c_gctr_w(n),
        wk == n + 1,
    ensures
        wt + wx + (n + 1) + wg + wk <= 1300 * l + 200000,
{
    reveal(c_gctr_w);
}

/// The callees' bounds over `n` octets of text after `lo + 1` of associated data (private: no object code).
proof fn lemma_sel_w(lo: int, n: int)
    ensures
        c_gctr_w(n) == 1228 * n + 18411,
        c_tag_w((lo + 1) + n) == 10 * (lo + 1 + n) + 39694,
        c_tag_w((lo + 2) + (n - 1)) == 10 * (lo + 1 + n) + 39694,
        c_tag_w((lo + 3) + (n - 2)) == 10 * (lo + 1 + n) + 39694,
        c_tag_w((lo + 4) + (n - 3)) == 10 * (lo + 1 + n) + 39694,
{
    lemma_w(n);
    lemma_w(lo + 1 + n);
}

/// SP 800-38D §6.5: GCTR is bytewise, so the GCTR of a prefix is the prefix of the GCTR.
pub proof fn lemma_gctr_prefix(key: Seq<u8>, icb: Seq<u8>, a: Seq<u8>, b: Seq<u8>)
    ensures
        gctr(key, icb, a + b).take(a.len() as int) == gctr(key, icb, a),
    decreases a.len(),
{
    let ks = spec_aes128_encrypt(key, icb);
    assert(ks.len() == 16);
    let ab = a + b;
    lemma_gctr_len(key, icb, ab);
    lemma_gctr_len(key, icb, a);
    if a.len() == 0 {
        assert(gctr(key, icb, ab).take(0) =~= gctr(key, icb, a));
    } else if a.len() >= 16 {
        let a1 = a.subrange(16, a.len() as int);
        assert(ab.subrange(0, 16) =~= a.subrange(0, 16));
        assert(ab.subrange(16, ab.len() as int) =~= a1 + b);
        lemma_gctr_prefix(key, inc32(icb), a1, b);
        lemma_gctr_len(key, inc32(icb), a1 + b);
        let h = xor_bytes(a.subrange(0, 16), ks.subrange(0, 16));
        assert(gctr(key, icb, ab) == h + gctr(key, inc32(icb), a1 + b));
        assert(gctr(key, icb, a) == h + gctr(key, inc32(icb), a1));
        assert(gctr(key, icb, ab).take(a.len() as int) =~= h + gctr(key, inc32(icb), a1 + b).take(a1.len() as int));
    } else {
        let n: int = if ab.len() >= 16 { 16 } else { ab.len() as int };
        let r = ab.subrange(n, ab.len() as int);
        lemma_gctr_len(key, inc32(icb), r);
        assert(gctr(key, icb, ab) == xor_bytes(ab.subrange(0, n), ks.subrange(0, n)) + gctr(key, inc32(icb), r));
        assert(a.subrange(a.len() as int, a.len() as int) =~= Seq::<u8>::empty());
        assert(gctr(key, inc32(icb), Seq::<u8>::empty()) == Seq::<u8>::empty());
        assert(gctr(key, icb, a) == xor_bytes(a.subrange(0, a.len() as int), ks.subrange(0, a.len() as int)) + gctr(
            key,
            inc32(icb),
            a.subrange(a.len() as int, a.len() as int),
        ));
        assert(gctr(key, icb, ab).take(a.len() as int) =~= gctr(key, icb, a));
    }
}

/// `aes128_gcm_seal_sel`'s output: `w[..s]` for the secret split `s = lo + 1 + d`, then `ys` less its last `d` bytes, then
/// the tag `t`, copied once per byte at public indices under the masks.
#[ct::secret(w, ys, t, m)] #[ct::public(lo)]
fn out_sel(w: &[u8], ys: &[u8], t: &[u8; 16], m: &[u8; 4], Ghost(d): Ghost<u8>, lo: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        old(bud).n() >= w@.len() + 17,
        d < 4,
        masks_ok(m@, d),
        lo + 4 <= w@.len() <= GCM_MAX_PT_LEN,
        w@.len() + 16 <= usize::MAX,
        ys@.len() == w@.len() - lo - 1,
    ensures
        r.0@ == w@.take(lo + 1 + d) + ys@.take(ys@.len() - d) + t@,
        // the allocation and one iteration per byte
        r.1@ == w@.len() + 17,
        final(bud).n() == old(bud).n() - r.1@,
{
    let e = w.len();
    let ghost n = e - lo - 1;
    let ghost s = lo + 1 + d;
    let mut out: Vec<u8> = Vec::with_capacity(e + 16);
    tick(Tracked(bud), 1);
    let ghost b0 = bud.n();
    let mut i: usize = 0;
    while i < e
        invariant
            d < 4,
            masks_ok(m@, d),
            lo + 4 <= e == w@.len() <= GCM_MAX_PT_LEN,
            n == e - lo - 1,
            s == lo + 1 + d,
            ys@.len() == n,
            i <= e,
            b0 >= e + 16,
            bud.n() + i == b0,
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] out@[k] == if k < s { w@[k] } else { ys@[k - s] },
        decreases e - i,
    {
        let a0 = if i < lo + 1 { w[i] } else { ys[i - (lo + 1)] };
        let a1 = if i < lo + 2 { w[i] } else { ys[i - (lo + 2)] };
        let a2 = if i < lo + 3 { w[i] } else { ys[i - (lo + 3)] };
        let a3 = if i < lo + 4 { w[i] } else { ys[i - (lo + 4)] };
        let b = sel4(m, Ghost(d), a0, a1, a2, a3);
        out.push(b);
        i += 1;
        tick(Tracked(bud), 1);
    }
    let mut j: usize = 0;
    while j < 16
        invariant
            e + 16 <= usize::MAX,
            out@.len() == e + j,
            j <= 16,
            b0 >= e + 16,
            bud.n() + e + j == b0,
            forall|k: int| 0 <= k < e ==> #[trigger] out@[k] == if k < s { w@[k] } else { ys@[k - s] },
            forall|k: int| 0 <= k < j ==> #[trigger] out@[e + k] == t@[k],
        decreases 16 - j,
    {
        out.push(t[j]);
        j += 1;
        tick(Tracked(bud), 1);
    }
    proof {
        let c = ys@.take(n - d);
        let want = w@.take(s as int) + c + t@;
        assert forall|k: int| 0 <= k < e + 16 implies #[trigger] out@[k] == want[k] by {
            if k < s {
            } else if k < e {
                assert(c[k - s] == ys@[k - s]);
            } else {
                assert(out@[e + (k - e)] == t@[k - e]);
            }
        }
        assert(out@ =~= want);
    }
    (out, Ghost((e + 17) as nat))
}

/// `aes128_gcm_seal_sel`'s tag: GCM's tag over the associated data `w[..s]` and the ciphertext `ys` less its last `d`
/// bytes, computed at all four public splits and selected for `s = lo + 1 + d`.
#[verifier::spinoff_prover]
#[ct::secret(rk, nonce, w, ys, m)] #[ct::public(lo)]
fn seal_tag_sel(
    rk: &[u8; 176],
    Ghost(key): Ghost<Seq<u8>>,
    nonce: &[u8],
    w: &[u8],
    ys: &[u8],
    m: &[u8; 4],
    Ghost(d): Ghost<u8>,
    lo: usize,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: ([u8; 16], Ghost<nat>))
    requires
        old(bud).n() >= 40 * w@.len() + 158800,
        rk_ok(rk@, key),
        nonce@.len() == 12,
        d < 4,
        masks_ok(m@, d),
        lo + 4 <= w@.len() <= GCM_MAX_PT_LEN,
        ys@.len() == w@.len() - lo - 1,
    ensures
        r.0@ == gcm_tag(key, nonce@, w@.take(lo + 1 + d), ys@.take(ys@.len() - d)),
        // four tags over at most |w| bytes each and the selection
        r.1@ <= 40 * w@.len() + 158800,
        final(bud).n() == old(bud).n() - r.1@,
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    hide(gcm_tag);
    hide(gctr);
    let ghost s = lo + 1 + d;
    proof { lemma_sel_w(lo as int, w@.len() - lo - 1); }
    let n = ys.len();
    assert(lo + 4 <= w.len());
    let (t0, Ghost(w0)) = gcm_tag_exec(rk, Ghost(key), nonce, vstd::slice::slice_subrange(w, 0, lo + 1), vstd::slice::slice_subrange(ys, 0, n), Tracked(bud));
    let (t1, Ghost(w1)) = gcm_tag_exec(rk, Ghost(key), nonce, vstd::slice::slice_subrange(w, 0, lo + 2), vstd::slice::slice_subrange(ys, 0, n - 1), Tracked(bud));
    let (t2, Ghost(w2)) = gcm_tag_exec(rk, Ghost(key), nonce, vstd::slice::slice_subrange(w, 0, lo + 3), vstd::slice::slice_subrange(ys, 0, n - 2), Tracked(bud));
    let (t3, Ghost(w3)) = gcm_tag_exec(rk, Ghost(key), nonce, vstd::slice::slice_subrange(w, 0, lo + 4), vstd::slice::slice_subrange(ys, 0, n - 3), Tracked(bud));
    let (t, Ghost(ws)) = sel_block(m, Ghost(d), &t0, &t1, &t2, &t3, Tracked(bud));
    proof {
        assert(ys@.subrange(0, n - d) =~= ys@.take(n - d));
        assert(w@.subrange(0, s as int) =~= w@.take(s as int));
        assert(t@ == gcm_tag(key, nonce@, w@.take(s as int), ys@.take(n - d)));
    }
    (t, Ghost(w0 + w1 + w2 + w3 + ws))
}

/// SP 800-38D §7.1 at the secret split `s = lo + 1 + d` of `w`: `w[..s]` is the associated data, `w[s..]` the
/// plaintext, and the result is `w[..s]` then C || T. All four candidate tags are computed at their public splits
/// over the one GCTR output, and the one for `d` is selected.
#[verifier::spinoff_prover]
#[ct::secret(key, nonce, w, d)] #[ct::public(lo)]
pub fn aes128_gcm_seal_sel(key: &[u8], nonce: &[u8], w: &[u8], lo: usize, d: u8, Tracked(bud): Tracked<&mut Budget>) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        old(bud).n() >= 1300 * w@.len() + 200000,
        key@.len() == 16,
        nonce@.len() == 12,
        d < 4,
        lo + 4 <= w@.len() <= GCM_MAX_PT_LEN,
        w@.len() + 16 <= usize::MAX,  // the output's length; implied by GCM_MAX_PT_LEN on 64-bit targets
    ensures
        r.0@ == w@.take(lo + 1 + d) + spec_gcm_seal(key@, nonce@, w@.take(lo + 1 + d), w@.skip(lo + 1 + d)),
        r.0@.len() == w@.len() + 16,
        // the key schedule, one GCTR pass, four tags over at most |w| bytes each, the selections and copies
        r.1@ <= 1300 * w@.len() + 200000,
        final(bud).n() == old(bud).n() - r.1@,
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    hide(gcm_tag);
    hide(gctr);
    let ghost s = lo + 1 + d;
    let ghost icb = inc32(gcm_j0(nonce@));
    proof { lemma_sel_w(lo as int, w@.len() - lo - 1); }
    let (mut rk, Ghost(wr)) = expand_key(key, Tracked(bud));
    let m = masks(d);
    let e = w.len();
    let n = e - lo - 1;
    // the plaintext w[s..], then d zeros; its GCTR from inc32(J0) = nonce || [2]_32 (SP 800-38D §7.1 step 3)
    let (x, Ghost(wx)) = shift_sel(w, &m, Ghost(d), lo, e, Tracked(bud));
    let mut y: Vec<u8> = vec![0u8; n];
    tick(Tracked(bud), n as u64 + 1);
    proof {
        lemma_j0(nonce@);
    }
    let Ghost(wg) = gctr_write(&rk, Ghost(key@), nonce, 2, x.as_slice(), &mut y, Tracked(bud));
    let ghost pt = w@.skip(s as int);
    let ghost c = gctr(key@, icb, pt);
    proof {
        assert(w@.subrange(s as int, e as int) =~= pt);
        lemma_gctr_len(key@, nonce@ + i2osp(2, 4), x@);
        assert(y@.skip(x@.len() as int) =~= Seq::<u8>::empty());
        assert(y@ =~= gctr(key@, icb, pt + zeros(d as nat)));
        lemma_gctr_prefix(key@, icb, pt, zeros(d as nat));
        lemma_gctr_len(key@, icb, pt);
        assert(y@.take(pt.len() as int) == c);
    }
    // SP 800-38D §7.1 steps 4-7 at each candidate split
    let ys = y.as_slice();
    let (t, Ghost(wv)) = seal_tag_sel(&rk, Ghost(key@), nonce, w, ys, &m, Ghost(d), lo, Tracked(bud));
    // the key schedule holds the key (tr-43)
    wipe176(&mut rk);
    assert(rk@ == zeroed(176));
    // the key schedule, the shift, y's n + 1, GCTR, the four tags and their selection
    let ghost mut work: nat = wr + wx + (n as nat + 1) + wg + wv;
    proof {
        lemma_seal_work(e as int, lo as int, n as int, wr, wx, wg, wv);
        assert(ys@.take(n - d) =~= y@.take(pt.len() as int));
        assert(t@ == gcm_tag(key@, nonce@, w@.take(s as int), c));
    }
    // w[..s], then C, then T
    let (out, Ghost(wo)) = out_sel(w, ys, &t, &m, Ghost(d), lo, Tracked(bud));
    proof {
        work = work + wo;
        assert(w@.take(s as int) + ys@.take(n - d) + t@ =~= w@.take(s as int) + (c + t@));
    }
    (out, Ghost(work))
}

// The tag verdict of `aes128_gcm_open_sel` is its outcome, so it may be released.
proof fn lemma_sel_verdict(key: &[u8], nonce: &[u8], w: &[u8], lo: usize, d: u8, t: Seq<u8>)
    requires
        lo + 17 + d <= w@.len(),
        t == gcm_tag(key@, nonce@, w@.take(lo + 1 + d), w@.skip(lo + 1 + d).subrange(0, w@.len() - lo - 17 - d)),
    ensures
        crate::ct::released(w@.subrange(w@.len() - 16, w@.len() as int) != t),
{
    hide(gcm_tag);
    hide(gctr);
    let ct = w@.skip(lo + 1 + d);
    assert(ct.subrange(ct.len() - 16, ct.len() as int) =~= w@.subrange(w@.len() - 16, w@.len() as int));
    crate::ct::outcome(crate::ct::Site::GcmOpenSel { key, nonce, w, lo, d });
}

/// `aes128_gcm_open_sel`'s tag: GCM's tag over the associated data `w[..s]` and the ciphertext `w[s..]` less its last 16
/// bytes, computed at all four public splits and selected for `s = lo + 1 + d`.
#[verifier::spinoff_prover]
#[ct::secret(rk, nonce, w, m)] #[ct::public(lo)]
fn open_tag_sel(
    rk: &[u8; 176],
    Ghost(key): Ghost<Seq<u8>>,
    nonce: &[u8],
    w: &[u8],
    m: &[u8; 4],
    Ghost(d): Ghost<u8>,
    lo: usize,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: ([u8; 16], Ghost<nat>))
    requires
        old(bud).n() >= 40 * w@.len() + 158800,
        rk_ok(rk@, key),
        nonce@.len() == 12,
        d < 4,
        masks_ok(m@, d),
        lo + 20 <= w@.len() <= GCM_MAX_PT_LEN,
    ensures
        r.0@ == gcm_tag(key, nonce@, w@.take(lo + 1 + d), w@.skip(lo + 1 + d).subrange(0, w@.len() - lo - 17 - d)),
        // four tags over at most |w| bytes each and the selection
        r.1@ <= 40 * w@.len() + 158800,
        final(bud).n() == old(bud).n() - r.1@,
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    hide(gcm_tag);
    hide(gctr);
    let ghost s = lo + 1 + d;
    let ghost ct = w@.skip(s as int);
    proof { lemma_sel_w(lo as int, w@.len() - 16 - lo - 1); }
    let e = w.len() - 16;
    let (t0, Ghost(w0)) = gcm_tag_exec(rk, Ghost(key), nonce, vstd::slice::slice_subrange(w, 0, lo + 1), vstd::slice::slice_subrange(w, lo + 1, e), Tracked(bud));
    let (t1, Ghost(w1)) = gcm_tag_exec(rk, Ghost(key), nonce, vstd::slice::slice_subrange(w, 0, lo + 2), vstd::slice::slice_subrange(w, lo + 2, e), Tracked(bud));
    let (t2, Ghost(w2)) = gcm_tag_exec(rk, Ghost(key), nonce, vstd::slice::slice_subrange(w, 0, lo + 3), vstd::slice::slice_subrange(w, lo + 3, e), Tracked(bud));
    let (t3, Ghost(w3)) = gcm_tag_exec(rk, Ghost(key), nonce, vstd::slice::slice_subrange(w, 0, lo + 4), vstd::slice::slice_subrange(w, lo + 4, e), Tracked(bud));
    let (t, Ghost(ws)) = sel_block(m, Ghost(d), &t0, &t1, &t2, &t3, Tracked(bud));
    proof {
        assert(w@.subrange(0, s as int) =~= w@.take(s as int));
        assert(ct.subrange(0, ct.len() - 16) =~= w@.subrange(s as int, e as int));
        assert(t@ == gcm_tag(key, nonce@, w@.take(s as int), ct.subrange(0, ct.len() - 16)));
    }
    (t, Ghost(w0 + w1 + w2 + w3 + ws))
}

/// SP 800-38D §7.2 at the secret split `s = lo + 1 + d` of `w`: `w[..s]` is the associated data and `w[s..]` the
/// ciphertext and tag. `None` exactly when GCM open fails; otherwise the plaintext, then `d` zero bytes, so its
/// length `w.len() - 16 - lo - 1` is public. All four candidate tags are computed at their public splits and the
/// one for `d` is compared (`tag_ne`); only then is the one ciphertext, selected at public bounds, decrypted.
#[verifier::spinoff_prover]
#[ct::secret(key, nonce, w, d)] #[ct::public(lo)]
pub fn aes128_gcm_open_sel(key: &[u8], nonce: &[u8], w: &[u8], lo: usize, d: u8, Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<Vec<u8>>, Ghost<nat>))
    requires
        old(bud).n() >= 1300 * w@.len() + 200000,
        key@.len() == 16,
        nonce@.len() == 12,
        d < 4,
        lo + 20 <= w@.len() <= GCM_MAX_PT_LEN,
    ensures
        // the key schedule, four tags over at most |w| bytes each, the compare, then the shift, GCTR and selection
        r.1@ <= 1300 * w@.len() + 200000,
        r.0.deep_view() == match spec_gcm_open(key@, nonce@, w@.take(lo + 1 + d), w@.skip(lo + 1 + d)) {
            Some(p) => Some(p + zeros(d as nat)),
            None => None,
        },
        final(bud).n() == old(bud).n() - r.1@,
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    hide(gcm_tag);
    hide(gctr);
    let ghost s = lo + 1 + d;
    let ghost icb = inc32(gcm_j0(nonce@));
    let ghost ct = w@.skip(s as int);
    proof { lemma_sel_w(lo as int, w@.len() - 16 - lo - 1); }
    let (mut rk, Ghost(wr)) = expand_key(key, Tracked(bud));
    let m = masks(d);
    let e = w.len() - 16;
    let n = e - lo - 1;
    // SP 800-38D §7.2 steps 2, 3, 5-7 at each candidate split
    let (t, Ghost(wv)) = open_tag_sel(&rk, Ghost(key@), nonce, w, &m, Ghost(d), lo, Tracked(bud));
    // SP 800-38D §7.2 step 8
    proof {
        assert(ct.subrange(0, ct.len() - 16) =~= w@.subrange(s as int, e as int));
        assert(ct.subrange(ct.len() - 16, ct.len() as int) =~= w@.subrange(e as int, e + 16));
        lemma_sel_verdict(key, nonce, w, lo, d, t@);
    }
    let (ne, Ghost(wn)) = tag_ne(&t, w, e, Tracked(bud));
    let ghost wt = wr + wv + wn;
    proof {
        lemma_open_work_tag(w@.len() as int, lo as int, wr, wv, wn);
    }
    if ne {
        wipe176(&mut rk);
        assert(rk@ == zeroed(176));
        return (None, Ghost(wt));
    }
    // SP 800-38D §7.2 step 4: P = GCTR_K(inc32(J0), C), only after the tag matched
    let (x, Ghost(wx)) = shift_sel(w, &m, Ghost(d), lo, e, Tracked(bud));
    let mut y: Vec<u8> = vec![0u8; n];
    tick(Tracked(bud), n as u64 + 1);
    proof {
        lemma_j0(nonce@);
    }
    let Ghost(wg) = gctr_write(&rk, Ghost(key@), nonce, 2, x.as_slice(), &mut y, Tracked(bud));
    wipe176(&mut rk);
    assert(rk@ == zeroed(176));
    let ghost c = w@.subrange(s as int, e as int);
    proof {
        lemma_gctr_len(key@, nonce@ + i2osp(2, 4), x@);
        assert(y@.skip(x@.len() as int) =~= Seq::<u8>::empty());
        assert(y@ =~= gctr(key@, icb, c + zeros(d as nat)));
        lemma_gctr_prefix(key@, icb, c, zeros(d as nat));
        lemma_gctr_len(key@, icb, c);
    }
    let (p, Ghost(wk)) = keep_sel(y.as_slice(), &m, Ghost(d), Tracked(bud));
    proof {
        assert(y@.take(y@.len() - d) == gctr(key@, icb, c));
        lemma_open_work(w@.len() as int, lo as int, n as int, wt, wx, wg, wk);
    }
    // y's allocation counts its n + 1 slots
    (Some(p), Ghost((wt + wx + (n as nat + 1) + wg + wk) as nat))
}

} // verus!
