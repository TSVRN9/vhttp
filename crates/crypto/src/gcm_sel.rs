//! AES-128-GCM over one buffer `w` whose split into associated data and the rest is secret: one of the four
//! positions `lo + 1 + d`, `d < 4` (RFC 9001 §9.5: the packet number length is under header protection, and
//! the packet number ends the associated data). Every candidate split is worked at its public bounds and the
//! one for `d` is selected under masks, so no branch, index, length or loop count depends on `d`.
use crate::aes::*;
use crate::bytes::*;
use crate::gcm::*;
use byteq::wipe::*;
use vstd::prelude::*;
use byteq::budget::Room;
use byteq::room::zeros_in;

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
fn sel_block(m: &[u8; 4], Ghost(d): Ghost<u8>, t0: &[u8; 16], t1: &[u8; 16], t2: &[u8; 16], t3: &[u8; 16]) -> (r: ([u8; 16], Ghost<nat>))
    requires
        d < 4,
        masks_ok(m@, d),
    ensures
        r.0@ == if d == 0 { t0@ } else if d == 1 { t1@ } else if d == 2 { t2@ } else { t3@ },
        r.1@ == 16,
{
    let ghost mut work: nat = 0;
    let mut r = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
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
        proof {
            work = work + 1;
        }
    }
    assert(r@ =~= if d == 0 { t0@ } else if d == 1 { t1@ } else if d == 2 { t2@ } else { t3@ });
    (r, Ghost(work))
}

/// `w[lo + 1 + d .. end]`, then `d` zero bytes: a buffer of the public length `end - lo - 1`.
#[ct::secret(w, m)] #[ct::public(lo, end)]
fn shift_sel(w: &[u8], m: &[u8; 4], Ghost(d): Ghost<u8>, lo: usize, end: usize, Tracked(rm): Tracked<&mut Room>) -> (x: (Vec<u8>, Ghost<nat>))
    requires
        old(rm).bytes() >= end - lo - 1,
        d < 4,
        masks_ok(m@, d),
        lo + 4 <= end <= w@.len(),
    ensures
        final(rm).bytes() == old(rm).bytes() - (end - lo - 1),
        x.0@ == w@.subrange(lo + 1 + d, end as int) + zeros(d as nat),
        // the allocation, its fill and one iteration per byte
        x.1@ == 2 * (end - lo) - 1,
{
    let n = end - lo - 1;
    let ghost mut work: nat = 1;
    // the allocation and its zero fill
    let mut x: Vec<u8> = zeros_in(n, Tracked(rm));
    proof {
        work = work + n as nat;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            d < 4,
            masks_ok(m@, d),
            lo + 4 <= end <= w@.len(),
            n == end - lo - 1,
            i <= n,
            x@.len() == n,
            work == 1 + n + i,
            forall|k: int| 0 <= k < i ==> #[trigger] x@[k] == if k + d < n { w@[lo + 1 + d + k] } else { 0u8 },
        decreases n - i,
    {
        let a0 = if i < n { w[lo + 1 + i] } else { 0u8 };
        let a1 = if i < n - 1 { w[lo + 2 + i] } else { 0u8 };
        let a2 = if i < n - 2 { w[lo + 3 + i] } else { 0u8 };
        let a3 = if i < n - 3 { w[lo + 4 + i] } else { 0u8 };
        let b = sel4(m, Ghost(d), a0, a1, a2, a3);
        x.set(i, b);
        i += 1;
        proof {
            work = work + 1;
        }
    }
    assert(x@ =~= w@.subrange(lo + 1 + d, end as int) + zeros(d as nat));
    (x, Ghost(work))
}

/// `y`'s first `y.len() - d` bytes, then `d` zero bytes.
#[ct::secret(y, m)]
fn keep_sel(y: &[u8], m: &[u8; 4], Ghost(d): Ghost<u8>, Tracked(rm): Tracked<&mut Room>) -> (x: (Vec<u8>, Ghost<nat>))
    requires
        old(rm).bytes() >= y@.len(),
        d < 4,
        masks_ok(m@, d),
        3 <= y@.len(),
    ensures
        final(rm).bytes() == old(rm).bytes() - y@.len(),
        x.0@ == y@.take(y@.len() - d) + zeros(d as nat),
        // the allocation, its fill and one iteration per byte
        x.1@ == 2 * y@.len() + 1,
{
    let n = y.len();
    let ghost mut work: nat = 1;
    // the allocation and its zero fill
    let mut x: Vec<u8> = zeros_in(n, Tracked(rm));
    proof {
        work = work + n as nat;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            d < 4,
            masks_ok(m@, d),
            3 <= y@.len(),
            n == y@.len(),
            i <= n,
            x@.len() == n,
            work == 1 + n + i,
            forall|k: int| 0 <= k < i ==> #[trigger] x@[k] == if k + d < n { y@[k] } else { 0u8 },
        decreases n - i,
    {
        let v = y[i];
        let a0 = if i < n { v } else { 0u8 };
        let a1 = if i < n - 1 { v } else { 0u8 };
        let a2 = if i < n - 2 { v } else { 0u8 };
        let a3 = if i < n - 3 { v } else { 0u8 };
        let b = sel4(m, Ghost(d), a0, a1, a2, a3);
        x.set(i, b);
        i += 1;
        proof {
            work = work + 1;
        }
    }
    assert(x@ =~= y@.take(y@.len() - d) + zeros(d as nat));
    (x, Ghost(work))
}

/// The sum of `aes128_gcm_seal_sel`'s callees' work before its output loops (private: no object code).
proof fn lemma_seal_work(e: int, lo: int, n: int, wr: nat, wx: nat, wg: nat, w0: nat, w1: nat, w2: nat, w3: nat, ws: nat)
    requires
        n == e - lo - 1,
        0 <= lo,
        lo + 4 <= e,
        wr <= c_expand(),
        wx == 2 * (e - lo) - 1,
        wg <= c_gctr_w(n),
        w0 <= c_tag_w((lo + 1) + n),
        w1 <= c_tag_w((lo + 2) + (n - 1)),
        w2 <= c_tag_w((lo + 3) + (n - 2)),
        w3 <= c_tag_w((lo + 4) + (n - 3)),
        ws == 16,
    ensures
        wr + wx + (n + 1) + wg + w0 + w1 + w2 + w3 + ws + 1 + 2 * (e + 16) <= 1300 * e + 200000,
{
    reveal(c_gctr_w);
    reveal(c_tag_w);
}

/// `aes128_gcm_open_sel`'s work at its early return: the key schedule, the four tags, the selection, the compare
/// (private: no object code).
proof fn lemma_open_work_tag(l: int, lo: int, n: int, wr: nat, w0: nat, w1: nat, w2: nat, w3: nat, ws: nat, wn: nat)
    requires
        n == l - 16 - lo - 1,
        0 <= lo,
        lo + 20 <= l,
        wr <= c_expand(),
        w0 <= c_tag_w((lo + 1) + n),
        w1 <= c_tag_w((lo + 2) + (n - 1)),
        w2 <= c_tag_w((lo + 3) + (n - 2)),
        w3 <= c_tag_w((lo + 4) + (n - 3)),
        ws == 16,
        wn == 16,
    ensures
        wr + w0 + w1 + w2 + w3 + ws + wn <= 1300 * l + 200000 - (1232 * l + 18413),
{
    reveal(c_tag_w);
}

/// `aes128_gcm_open_sel`'s work at its last return: then the shift, y's n + 1, GCTR and the keep (private).
proof fn lemma_open_work(l: int, lo: int, n: int, wt: nat, wx: nat, wg: nat, wk: nat)
    requires
        n == l - 16 - lo - 1,
        0 <= lo,
        lo + 20 <= l,
        wt <= 1300 * l + 200000 - (1232 * l + 18413),
        wx == 2 * (l - 16 - lo) - 1,
        wg <= c_gctr_w(n),
        wk == 2 * n + 1,
    ensures
        wt + wx + (n + 1) + wg + wk <= 1300 * l + 200000,
{
    reveal(c_gctr_w);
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

/// The bytes `aes128_gcm_seal_sel`'s two loops wrote, as its contract says them (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_seal_bytes(out: Seq<u8>, w: Seq<u8>, ys: Seq<u8>, t: Seq<u8>, n: nat, s: int)
    requires
        0 <= s <= w.len(),
        n == w.len() - s,
        n <= ys.len(),
        t.len() == 16,
        out.len() == w.len() + 16,
        forall|k: int| 0 <= k < w.len() ==> #[trigger] out[k] == if k < s { w[k] } else { ys[k - s] },
        forall|k: int| 0 <= k < 16 ==> #[trigger] out[w.len() + k] == t[k],
    ensures
        out == w.take(s) + (ys.take(n as int) + t),
{
    let want = w.take(s) + (ys.take(n as int) + t);
    assert forall|k: int| 0 <= k < out.len() implies #[trigger] out[k] == want[k] by {
        if k >= w.len() {
            assert(out[w.len() + (k - w.len())] == t[k - w.len()]);
        }
    }
    assert(out =~= want);
}

/// SP 800-38D §7.1 at the secret split `s = lo + 1 + d` of `w`: `w[..s]` is the associated data, `w[s..]` the
/// plaintext, and the result is `w[..s]` then C || T. All four candidate tags are computed at their public splits
/// over the one GCTR output, and the one for `d` is selected.
#[verifier::spinoff_prover]
#[ct::secret(key, nonce, w, d)] #[ct::public(lo)]
pub fn aes128_gcm_seal_sel(key: &[u8], nonce: &[u8], w: &[u8], lo: usize, d: u8, Tracked(rm): Tracked<&mut Room>) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        old(rm).bytes() >= 3 * w@.len() + 16,
        key@.len() == 16,
        nonce@.len() == 12,
        d < 4,
        lo + 4 <= w@.len() <= GCM_MAX_PT_LEN,
        w@.len() + 16 <= usize::MAX,  // the output's length; implied by GCM_MAX_PT_LEN on 64-bit targets
    ensures
        final(rm).bytes() >= old(rm).bytes() - (3 * w@.len() + 16),
        r.0@ == w@.take(lo + 1 + d) + spec_gcm_seal(key@, nonce@, w@.take(lo + 1 + d), w@.skip(lo + 1 + d)),
        r.0@.len() == w@.len() + 16,
        // the key schedule, one GCTR pass, four tags over at most |w| bytes each, the selections and copies
        r.1@ <= 1300 * w@.len() + 200000,
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    hide(gcm_tag);
    hide(gctr);
    let ghost s = lo + 1 + d;
    let ghost icb = inc32(gcm_j0(nonce@));
    let (mut rk, Ghost(wr)) = expand_key(key);
    let m = masks(d);
    let e = w.len();
    let n = e - lo - 1;
    // the plaintext w[s..], then d zeros; its GCTR from inc32(J0) = nonce || [2]_32 (SP 800-38D §7.1 step 3)
    let (x, Ghost(wx)) = shift_sel(w, &m, Ghost(d), lo, e, Tracked(rm));
    let mut y: Vec<u8> = zeros_in(n, Tracked(rm));
    let ghost y0 = y@;
    let Ghost(wg) = gctr_write(&rk, Ghost(key@), nonce, 2, x.as_slice(), &mut y);
    let ghost pt = w@.skip(s as int);
    let ghost c = gctr(key@, icb, pt);
    proof {
        assert(w@.subrange(s as int, e as int) =~= pt);
        lemma_gctr_padded(key@, nonce@, pt, d as nat, y0, y@);
    }
    // SP 800-38D §7.1 steps 4-7 at each candidate split
    let ys = y.as_slice();
    let (t0, Ghost(w0)) = gcm_tag_exec(&rk, Ghost(key@), nonce, vstd::slice::slice_subrange(w, 0, lo + 1), vstd::slice::slice_subrange(ys, 0, n));
    let (t1, Ghost(w1)) = gcm_tag_exec(&rk, Ghost(key@), nonce, vstd::slice::slice_subrange(w, 0, lo + 2), vstd::slice::slice_subrange(ys, 0, n - 1));
    let (t2, Ghost(w2)) = gcm_tag_exec(&rk, Ghost(key@), nonce, vstd::slice::slice_subrange(w, 0, lo + 3), vstd::slice::slice_subrange(ys, 0, n - 2));
    let (t3, Ghost(w3)) = gcm_tag_exec(&rk, Ghost(key@), nonce, vstd::slice::slice_subrange(w, 0, lo + 4), vstd::slice::slice_subrange(ys, 0, n - 3));
    // the key schedule holds the key (tr-43)
    wipe176(&mut rk);
    assert(rk@ == zeroed(176));
    let (t, Ghost(ws)) = sel_block(&m, Ghost(d), &t0, &t1, &t2, &t3);
    // the key schedule, the shift, y's n + 1, GCTR, the four tags, the selection, out's allocation
    let ghost mut work: nat = wr + wx + (n as nat + 1) + wg + w0 + w1 + w2 + w3 + ws + 1;
    proof {
        lemma_seal_work(e as int, lo as int, n as int, wr, wx, wg, w0, w1, w2, w3, ws);
        assert(ys@.subrange(0, n - d) =~= y@.take(pt.len() as int));
        assert(w@.subrange(0, s as int) =~= w@.take(s as int));
        assert(t@ == gcm_tag(key@, nonce@, w@.take(s as int), c));
    }
    // w[..s], then C, then T
    let mut out: Vec<u8> = zeros_in(e + 16, Tracked(rm));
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
            out@.len() == e + 16,
            forall|k: int| 0 <= k < i ==> #[trigger] out@[k] == if k < s { w@[k] } else { ys@[k - s] },
        decreases e - i,
    {
        let a0 = if i < lo + 1 { w[i] } else { ys[i - (lo + 1)] };
        let a1 = if i < lo + 2 { w[i] } else { ys[i - (lo + 2)] };
        let a2 = if i < lo + 3 { w[i] } else { ys[i - (lo + 3)] };
        let a3 = if i < lo + 4 { w[i] } else { ys[i - (lo + 4)] };
        let b = sel4(&m, Ghost(d), a0, a1, a2, a3);
        out.set(i, b);
        i += 1;
    }
    let mut j: usize = 0;
    while j < 16
        invariant
            e + 16 <= usize::MAX,
            out@.len() == e + 16,
            j <= 16,
            forall|k: int| 0 <= k < e ==> #[trigger] out@[k] == if k < s { w@[k] } else { ys@[k - s] },
            forall|k: int| 0 <= k < j ==> #[trigger] out@[e + k] == t@[k],
        decreases 16 - j,
    {
        out.set(e + j, t[j]);
        j += 1;
    }
    proof {
        // out's fill, then one unit per iteration of the two loops above: e, then 16
        work = (work + 2 * (e + 16)) as nat;
        lemma_seal_bytes(out@, w@, ys@, t@, pt.len(), s as int);
    }
    (out, Ghost(work))
}

/// GCTR over `p` and then `d` zero bytes, written over a buffer of that length: its first bytes are the GCTR of `p` (split
/// from `aes128_gcm_open_sel` and `aes128_gcm_seal_sel` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_gctr_padded(key: Seq<u8>, nonce: Seq<u8>, p: Seq<u8>, d: nat, y0: Seq<u8>, y: Seq<u8>)
    requires
        nonce.len() == 12,
        y0.len() == p.len() + d,
        y == gctr(key, nonce + i2osp(2, 4), p + zeros(d)) + y0.skip((p + zeros(d)).len() as int),
    ensures
        y.len() == p.len() + d,
        gctr(key, inc32(gcm_j0(nonce)), p).len() == p.len(),
        y.take(p.len() as int) == gctr(key, inc32(gcm_j0(nonce)), p),
{
    hide(spec_aes128_encrypt);
    hide(gctr);
    let icb = inc32(gcm_j0(nonce));
    lemma_j0(nonce);
    lemma_gctr_len(key, icb, p + zeros(d));
    assert(y0.skip((p + zeros(d)).len() as int) =~= Seq::<u8>::empty());
    assert(y =~= gctr(key, icb, p + zeros(d)));
    lemma_gctr_prefix(key, icb, p, zeros(d));
    lemma_gctr_len(key, icb, p);
}

// The tag computed at the secret split s, in the shape `spec_gcm_open` asks for (split from `open_sel_in` for the rlimit).
proof fn lemma_sel_tag(key: Seq<u8>, nonce: Seq<u8>, w: Seq<u8>, s: int, t: Seq<u8>)
    requires
        1 <= s <= w.len() - 16,
        t == gcm_tag(key, nonce, w.subrange(0, s), w.subrange(s, w.len() - 16)),
    ensures
        t == gcm_tag(key, nonce, w.take(s), w.skip(s).subrange(0, w.skip(s).len() - 16)),
        w.skip(s).subrange(w.skip(s).len() - 16, w.skip(s).len() as int) == w.subrange(w.len() - 16, w.len() as int),
{
    hide(gcm_tag);
    assert(w.subrange(0, s) =~= w.take(s));
    assert(w.skip(s).subrange(0, w.skip(s).len() - 16) =~= w.subrange(s, w.len() - 16));
    assert(w.skip(s).subrange(w.skip(s).len() - 16, w.skip(s).len() as int) =~= w.subrange(w.len() - 16, w.len() as int));
}

// What the open of `w` at the split s gives, once the tag is compared (split from `open_sel_in` for the rlimit).
proof fn lemma_sel_opened(key: Seq<u8>, nonce: Seq<u8>, w: Seq<u8>, s: int, t: Seq<u8>)
    requires
        1 <= s <= w.len() - 16,
        t == gcm_tag(key, nonce, w.take(s), w.skip(s).subrange(0, w.skip(s).len() - 16)),
    ensures
        spec_gcm_open(key, nonce, w.take(s), w.skip(s)) == if w.subrange(w.len() - 16, w.len() as int) == t {
            Some(gctr(key, inc32(gcm_j0(nonce)), w.subrange(s, w.len() - 16)))
        } else {
            None
        },
{
    hide(gcm_tag);
    hide(gctr);
    let ct = w.skip(s);
    assert(ct.subrange(0, ct.len() - 16) =~= w.subrange(s, w.len() - 16));
    assert(ct.subrange(ct.len() - 16, ct.len() as int) =~= w.subrange(w.len() - 16, w.len() as int));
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

/// SP 800-38D §7.2 at the secret split `s = lo + 1 + d` of `w`: `w[..s]` is the associated data and `w[s..]` the
/// ciphertext and tag. `None` exactly when GCM open fails; otherwise the plaintext, then `d` zero bytes, so its
/// length `w.len() - 16 - lo - 1` is public. All four candidate tags are computed at their public splits and the
/// one for `d` is compared (`tag_ne`); only then is the one ciphertext, selected at public bounds, decrypted.
#[verifier::spinoff_prover]
#[ct::secret(key, nonce, w, d)] #[ct::public(lo)]
pub fn aes128_gcm_open_sel(key: &[u8], nonce: &[u8], w: &[u8], lo: usize, d: u8, Tracked(rm): Tracked<&mut Room>) -> (r: (Option<Vec<u8>>, Ghost<nat>))
    requires
        old(rm).bytes() >= 3 * w@.len(),
        key@.len() == 16,
        nonce@.len() == 12,
        d < 4,
        lo + 20 <= w@.len() <= GCM_MAX_PT_LEN,
    ensures
        final(rm).bytes() >= old(rm).bytes() - (3 * w@.len()),
        // the key schedule, four tags over at most |w| bytes each, the compare, then the shift, GCTR and selection
        r.1@ <= 1300 * w@.len() + 200000,
        r.0.deep_view() == match spec_gcm_open(key@, nonce@, w@.take(lo + 1 + d), w@.skip(lo + 1 + d)) {
            Some(p) => Some(p + zeros(d as nat)),
            None => None,
        },
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    hide(gcm_tag);
    hide(gctr);
    let (mut rk, Ghost(wr)) = expand_key(key);
    open_sel_in(&mut rk, Ghost(key), nonce, w, lo, d, Ghost(wr), Tracked(rm))
}

// `aes128_gcm_open_sel` once the key schedule is made: whatever the tag says, the schedule is zeroed (tr-43).
#[verifier::spinoff_prover]
#[ct::secret(rk, nonce, w, d)] #[ct::public(lo)]
fn open_sel_in(rk: &mut [u8; 176], Ghost(key): Ghost<&[u8]>, nonce: &[u8], w: &[u8], lo: usize, d: u8, Ghost(wr): Ghost<nat>, Tracked(rm): Tracked<&mut Room>) -> (r: (Option<Vec<u8>>, Ghost<nat>))
    requires
        old(rm).bytes() >= 3 * w@.len(),
        key@.len() == 16,
        rk_ok(old(rk)@, key@),
        nonce@.len() == 12,
        d < 4,
        lo + 20 <= w@.len() <= GCM_MAX_PT_LEN,
        wr <= c_expand(),
    ensures
        final(rm).bytes() >= old(rm).bytes() - (3 * w@.len()),
        final(rk)@ == zeroed(176),
        r.1@ <= 1300 * w@.len() + 200000,
        r.0.deep_view() == match spec_gcm_open(key@, nonce@, w@.take(lo + 1 + d), w@.skip(lo + 1 + d)) {
            Some(p) => Some(p + zeros(d as nat)),
            None => None,
        },
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    hide(gcm_tag);
    hide(gctr);
    hide(spec_gcm_open);
    let ghost s = lo + 1 + d;
    let ghost icb = inc32(gcm_j0(nonce@));
    let ghost ct = w@.skip(s as int);
    let m = masks(d);
    let e = w.len() - 16;
    let n = e - lo - 1;
    // SP 800-38D §7.2 steps 2, 3, 5-7 at each candidate split
    let (t0, Ghost(w0)) = gcm_tag_exec(rk, Ghost(key@), nonce, vstd::slice::slice_subrange(w, 0, lo + 1), vstd::slice::slice_subrange(w, lo + 1, e));
    let (t1, Ghost(w1)) = gcm_tag_exec(rk, Ghost(key@), nonce, vstd::slice::slice_subrange(w, 0, lo + 2), vstd::slice::slice_subrange(w, lo + 2, e));
    let (t2, Ghost(w2)) = gcm_tag_exec(rk, Ghost(key@), nonce, vstd::slice::slice_subrange(w, 0, lo + 3), vstd::slice::slice_subrange(w, lo + 3, e));
    let (t3, Ghost(w3)) = gcm_tag_exec(rk, Ghost(key@), nonce, vstd::slice::slice_subrange(w, 0, lo + 4), vstd::slice::slice_subrange(w, lo + 4, e));
    let (t, Ghost(ws)) = sel_block(&m, Ghost(d), &t0, &t1, &t2, &t3);
    proof {
        lemma_sel_tag(key@, nonce@, w@, s as int, t@);
        lemma_sel_opened(key@, nonce@, w@, s as int, t@);
    }
    // SP 800-38D §7.2 step 8
    proof {
        lemma_sel_verdict(key, nonce, w, lo, d, t@);
    }
    let (ne, Ghost(wn)) = tag_ne(&t, w, e);
    let ghost wt = wr + w0 + w1 + w2 + w3 + ws + wn;
    proof {
        lemma_open_work_tag(w@.len() as int, lo as int, n as int, wr, w0, w1, w2, w3, ws, wn);
    }
    if ne {
        wipe176(rk);
        return (None, Ghost(wt));
    }
    // SP 800-38D §7.2 step 4: P = GCTR_K(inc32(J0), C), only after the tag matched
    let (x, Ghost(wx)) = shift_sel(w, &m, Ghost(d), lo, e, Tracked(rm));
    let mut y: Vec<u8> = zeros_in(n, Tracked(rm));
    let ghost y0 = y@;
    let Ghost(wg) = gctr_write(rk, Ghost(key@), nonce, 2, x.as_slice(), &mut y);
    wipe176(rk);
    let ghost c = w@.subrange(s as int, e as int);
    proof {
        lemma_gctr_padded(key@, nonce@, c, d as nat, y0, y@);
    }
    let (p, Ghost(wk)) = keep_sel(y.as_slice(), &m, Ghost(d), Tracked(rm));
    proof {
        assert(y@.take(y@.len() - d) == gctr(key@, icb, c));
        lemma_open_work(w@.len() as int, lo as int, n as int, wt, wx, wg, wk);
    }
    // y's allocation counts its n + 1 slots
    (Some(p), Ghost((wt + wx + (n as nat + 1) + wg + wk) as nat))
}

} // verus!
