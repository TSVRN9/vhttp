//! AES-128-GCM over one buffer `w` whose split into associated data and the rest is secret: one of the four
//! positions `lo + 1 + d`, `d < 4` (RFC 9001 §9.5: the packet number length is under header protection, and
//! the packet number ends the associated data). Every candidate split is worked at its public bounds and the
//! one for `d` is selected under masks, so no branch, index, length or loop count depends on `d`.
use crate::aes::*;
use crate::bytes::*;
use crate::gcm::*;
use byteq::wipe::*;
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

// Not inlined: seen as compares of `d`, a loop's selects can become a branch on it (docs/rca/2026-12-22-pn-len-unswitched.md).
#[inline(never)]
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

/// `x[..end - lo - 1]` := `w[lo + 1 + d .. end]`, then `d` zero bytes (the public length `end - lo - 1`), the rest
/// unchanged.
#[ct::secret(w, m, x)] #[ct::public(lo, end)]
fn shift_sel(w: &[u8], m: &[u8; 4], Ghost(d): Ghost<u8>, lo: usize, end: usize, x: &mut [u8]) -> (wk: Ghost<nat>)
    requires
        d < 4,
        masks_ok(m@, d),
        lo + 4 <= end <= w@.len(),
        end + 4 <= usize::MAX,
        end - lo - 1 <= old(x)@.len(),
    ensures
        final(x)@.len() == old(x)@.len(),
        final(x)@.take(end - lo - 1) == w@.subrange(lo + 1 + d, end as int) + zeros(d as nat),
        // the buffer and one iteration per byte
        wk@ == end - lo,
{
    let n = end - lo - 1;
    let ghost f = w@.subrange(lo + 1, end as int);
    let ghost mut work: nat = 1;
    // v0..v2: `f`'s octets from `i` on, 0 past its end; each octet is read once, out of line (`byte_at`)
    let mut v0 = byte_at(w, lo + 1);
    let mut v1 = byte_at(w, lo + 2);
    let mut v2 = byte_at(w, lo + 3);
    let mut i: usize = 0;
    while i < n
        invariant
            d < 4,
            masks_ok(m@, d),
            lo + 4 <= end <= w@.len(),
            end + 4 <= usize::MAX,
            n == end - lo - 1,
            f == w@.subrange(lo + 1, end as int),
            i <= n,
            n <= x@.len(),
            x@.len() == old(x)@.len(),
            work == 1 + i,
            v0 == if i < n { f[i as int] } else { 0u8 },
            v1 == if i + 1 < n { f[i + 1] } else { 0u8 },
            v2 == if i + 2 < n { f[i + 2] } else { 0u8 },
            forall|k: int| 0 <= k < i ==> #[trigger] x@[k] == if k + d < n { w@[lo + 1 + d + k] } else { 0u8 },
        decreases n - i,
    {
        let v3 = if i + 3 < n { byte_at(w, lo + 1 + i + 3) } else { 0u8 };
        let b = sel4(m, Ghost(d), v0, v1, v2, v3);
        byte_put(x, i, b);
        v0 = v1;
        v1 = v2;
        v2 = v3;
        i += 1;
        proof {
            work = work + 1;
        }
    }
    assert(x@.take(n as int) =~= w@.subrange(lo + 1 + d, end as int) + zeros(d as nat));
    Ghost(work)
}

/// `x` := `y`'s first `y.len() - d` bytes, then `d` zero bytes.
#[ct::secret(y, m, x)]
fn keep_sel(y: &[u8], m: &[u8; 4], Ghost(d): Ghost<u8>, x: &mut [u8]) -> (wk: Ghost<nat>)
    requires
        d < 4,
        masks_ok(m@, d),
        3 <= y@.len(),
        old(x)@.len() == y@.len(),
    ensures
        final(x)@ == y@.take(y@.len() - d) + zeros(d as nat),
        // the buffer and one iteration per byte
        wk@ == y@.len() + 1,
{
    let n = y.len();
    let ghost mut work: nat = 1;
    let mut i: usize = 0;
    while i < n
        invariant
            d < 4,
            masks_ok(m@, d),
            3 <= y@.len(),
            n == y@.len(),
            i <= n,
            x@.len() == n,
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
        byte_put(x, i, b);
        i += 1;
        proof {
            work = work + 1;
        }
    }
    assert(x@ =~= y@.take(y@.len() - d) + zeros(d as nat));
    Ghost(work)
}

/// The sum of `aes128_gcm_seal_sel`'s callees' work before its output loops (private: no object code).
proof fn lemma_seal_work(e: int, lo: int, n: int, wr: nat, wx: nat, wg: nat, wk: nat, w0: nat, w1: nat, w2: nat, w3: nat, ws: nat)
    requires
        n == e - lo - 1,
        0 <= lo,
        lo + 4 <= e,
        wr <= c_expand(),
        wx == e - lo,
        wg <= c_gctr_w(n),
        wk <= c_tag_keys(),
        w0 <= c_tag_w((lo + 1) + n),
        w1 <= c_tag_w((lo + 2) + (n - 1)),
        w2 <= c_tag_w((lo + 3) + (n - 2)),
        w3 <= c_tag_w((lo + 4) + (n - 3)),
        ws == 16,
    ensures
        wr + wx + (n + 1) + wg + wk + w0 + w1 + w2 + w3 + ws + 1 + e + 16 <= 1300 * e + 200000,
{
    reveal(c_gctr_w);
    reveal(c_tag_w);
    reveal(c_tag_keys);
}

/// `aes128_gcm_open_sel`'s work at its early return: the key schedule, the four tags, the selection, the compare
/// (private: no object code).
proof fn lemma_open_work_tag(l: int, lo: int, n: int, wr: nat, wh: nat, w0: nat, w1: nat, w2: nat, w3: nat, ws: nat, wn: nat)
    requires
        n == l - 16 - lo - 1,
        0 <= lo,
        lo + 20 <= l,
        wr <= c_expand(),
        wh <= c_tag_keys(),
        w0 <= c_tag_w((lo + 1) + n),
        w1 <= c_tag_w((lo + 2) + (n - 1)),
        w2 <= c_tag_w((lo + 3) + (n - 2)),
        w3 <= c_tag_w((lo + 4) + (n - 3)),
        ws == 16,
        wn == 16,
    ensures
        wr + wh + w0 + w1 + w2 + w3 + ws + wn <= 1300 * l + 200000 - (1232 * l + 18413),
{
    reveal(c_tag_w);
    reveal(c_tag_keys);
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

/// SP 800-38D §7.1 at the secret split `s = lo + 1 + d` of `w`: `w[..s]` is the associated data, `w[s..]` the
/// plaintext, and `out` gets `w[..s]` then C || T. All four candidate tags are computed at their public splits over
/// the one GCTR output, and the one for `d` is selected. No allocation (CTASM-R17): the shifted plaintext is staged
/// in `out` and GCTR's output in the caller's `y`, `w.len() - lo - 1` octets of it rewritten.
#[verifier::spinoff_prover]
#[ct::secret(key, nonce, w, d, out, y)] #[ct::public(lo)]
pub fn aes128_gcm_seal_sel(key: &[u8], nonce: &[u8], w: &[u8], lo: usize, d: u8, out: &mut [u8], y: &mut [u8]) -> (r: Ghost<nat>)
    requires
        key@.len() == 16,
        nonce@.len() == 12,
        d < 4,
        lo + 4 <= w@.len() <= GCM_MAX_PT_LEN,
        old(out)@.len() == w@.len() + 16,
        w@.len() - lo - 1 <= old(y)@.len(),
    ensures
        final(out)@ == w@.take(lo + 1 + d) + spec_gcm_seal(key@, nonce@, w@.take(lo + 1 + d), w@.skip(lo + 1 + d)),
        final(out)@.len() == w@.len() + 16,
        // the key schedule, one GCTR pass, four tags over at most |w| bytes each, the selections and copies
        r@ <= 1300 * w@.len() + 200000,
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    hide(gcm_tag);
    hide(gctr);
    let ghost s = lo + 1 + d;
    let ghost icb = inc32(gcm_j0(nonce@));
    let mut rk = [0u8; 176];
    let Ghost(wr) = expand_key(key, &mut rk);
    let m = masks(d);
    let e = w.len();
    // out's length is a usize
    let _ol = out.len();
    let n = e - lo - 1;
    // the plaintext w[s..], then d zeros, staged in out[..n]; its GCTR from inc32(J0) = nonce || [2]_32 into y[..n]
    // (SP 800-38D §7.1 step 3)
    let Ghost(wx) = shift_sel(w, &m, Ghost(d), lo, e, out);
    let x = vstd::slice::slice_subrange(&*out, 0, n);
    proof {
        lemma_j0(nonce@);
        assert(x@ =~= out@.take(n as int));
    }
    let ghost y0 = y@;
    let Ghost(wg) = gctr_write(&rk, Ghost(key@), nonce, 2, x, y);
    proof {
        lemma_gctr_len(key@, nonce@ + i2osp(2, 4), x@);
    }
    let ys = vstd::slice::slice_subrange(&*y, 0, n);
    let ghost pt = w@.skip(s as int);
    let ghost c = gctr(key@, icb, pt);
    proof {
        assert(w@.subrange(s as int, e as int) =~= pt);
        lemma_gctr_len(key@, nonce@ + i2osp(2, 4), x@);
        assert(ys@ =~= gctr(key@, nonce@ + i2osp(2, 4), x@));
        assert(ys@ =~= gctr(key@, icb, pt + zeros(d as nat)));
        lemma_gctr_prefix(key@, icb, pt, zeros(d as nat));
        lemma_gctr_len(key@, icb, pt);
        assert(ys@.take(pt.len() as int) == c);
    }
    // SP 800-38D §7.1 steps 4-7 at each candidate split
    let (h, mut ks, Ghost(wk)) = gcm_tag_keys(&rk, Ghost(key@), nonce);
    let (t0, Ghost(w0)) = gcm_tag_fin(h, &ks, Ghost(key@), Ghost(nonce@), vstd::slice::slice_subrange(w, 0, lo + 1), vstd::slice::slice_subrange(ys, 0, n));
    let (t1, Ghost(w1)) = gcm_tag_fin(h, &ks, Ghost(key@), Ghost(nonce@), vstd::slice::slice_subrange(w, 0, lo + 2), vstd::slice::slice_subrange(ys, 0, n - 1));
    let (t2, Ghost(w2)) = gcm_tag_fin(h, &ks, Ghost(key@), Ghost(nonce@), vstd::slice::slice_subrange(w, 0, lo + 3), vstd::slice::slice_subrange(ys, 0, n - 2));
    let (t3, Ghost(w3)) = gcm_tag_fin(h, &ks, Ghost(key@), Ghost(nonce@), vstd::slice::slice_subrange(w, 0, lo + 4), vstd::slice::slice_subrange(ys, 0, n - 3));
    // the key schedule holds the key, ks is the tags' mask (tr-43)
    wipe176(&mut rk);
    wipe16(&mut ks);
    assert(rk@ == zeroed(176) && ks@ == zeroed(16));
    let (t, Ghost(ws)) = sel_block(&m, Ghost(d), &t0, &t1, &t2, &t3);
    // the key schedule, the shift, y's n + 1, GCTR, the four tags, the selection, out's allocation
    let ghost mut work: nat = wr + wx + (n as nat + 1) + wg + wk + w0 + w1 + w2 + w3 + ws + 1;
    proof {
        lemma_seal_work(e as int, lo as int, n as int, wr, wx, wg, wk, w0, w1, w2, w3, ws);
        assert(ys@.subrange(0, n - d) =~= ys@.take(pt.len() as int));
        assert(w@.subrange(0, s as int) =~= w@.take(s as int));
        assert(t@ == gcm_tag(key@, nonce@, w@.take(s as int), c));
    }
    // w[..s], then C, then T
    let mut i: usize = 0;
    while i < lo + 1
        invariant
            lo + 4 <= e == w@.len(),
            e + 16 <= usize::MAX,
            i <= lo + 1,
            out@.len() == e + 16,
            forall|k: int| 0 <= k < i ==> #[trigger] out@[k] == w@[k],
        decreases lo + 1 - i,
    {
        byte_put(out, i, byte_at(w, i));
        i += 1;
    }
    // octet lo + 1 + p is w's while p < d, then ys[p - d]; u1..u3: ys's octets before p, each read once, out of line
    let (mut u1, mut u2, mut u3) = (0u8, 0u8, 0u8);
    let mut p: usize = 0;
    while p < n
        invariant
            d < 4,
            masks_ok(m@, d),
            lo + 4 <= e == w@.len(),
            e + 16 <= usize::MAX,
            n == e - lo - 1,
            s == lo + 1 + d,
            ys@.len() == n,
            p <= n,
            out@.len() == e + 16,
            p >= 1 ==> u1 == ys@[p - 1],
            p >= 2 ==> u2 == ys@[p - 2],
            p >= 3 ==> u3 == ys@[p - 3],
            forall|k: int| 0 <= k < lo + 1 + p ==> #[trigger] out@[k] == if k < s { w@[k] } else { ys@[k - s] },
        decreases n - p,
    {
        let x = byte_at(w, lo + 1 + p);
        let u0 = byte_at(ys, p);
        let a1 = if p < 1 { x } else { u1 };
        let a2 = if p < 2 { x } else { u2 };
        let a3 = if p < 3 { x } else { u3 };
        let b = sel4(&m, Ghost(d), u0, a1, a2, a3);
        byte_put(out, lo + 1 + p, b);
        u3 = u2;
        u2 = u1;
        u1 = u0;
        p += 1;
    }
    let mut j: usize = 0;
    while j < 16
        invariant
            out@.len() == e + 16 == _ol,
            j <= 16,
            forall|k: int| 0 <= k < e ==> #[trigger] out@[k] == if k < s { w@[k] } else { ys@[k - s] },
            forall|k: int| 0 <= k < j ==> #[trigger] out@[e + k] == t@[k],
        decreases 16 - j,
    {
        byte_put(out, e + j, t[j]);
        j += 1;
    }
    proof {
        // one unit per iteration of the three loops above: lo + 1 and n, e together, then 16
        work = (work + e + 16) as nat;
        assert(c.len() == e - s);
        let want = w@.take(s as int) + (c + t@);
        assert forall|k: int| 0 <= k < e + 16 implies #[trigger] out@[k] == want[k] by {
            if k < s {
            } else if k < e {
                assert(ys@.take(pt.len() as int)[k - s] == ys@[k - s]);
            } else {
                assert(out@[e + (k - e)] == t@[k - e]);
            }
        }
        assert(out@ =~= want);
    }
    Ghost(work)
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
/// ciphertext and tag. `false` exactly when GCM open fails; otherwise `true`, and `out` gets the plaintext, then `d`
/// zero bytes, so its length `w.len() - 16 - lo - 1` is public. All four candidate tags are computed at their public
/// splits and the one for `d` is compared (`tag_ne`); only then is the one ciphertext, selected at public bounds,
/// decrypted. No allocation (CTASM-R17): the shifted ciphertext is staged in `out` and GCTR's output in the caller's
/// `y`, `out.len()` octets of it rewritten.
#[verifier::spinoff_prover]
#[ct::secret(key, nonce, w, d, out, y)] #[ct::public(lo)]
pub fn aes128_gcm_open_sel(key: &[u8], nonce: &[u8], w: &[u8], lo: usize, d: u8, out: &mut [u8], y: &mut [u8]) -> (r: (bool, Ghost<nat>))
    requires
        key@.len() == 16,
        nonce@.len() == 12,
        d < 4,
        lo + 20 <= w@.len() <= GCM_MAX_PT_LEN,
        old(out)@.len() == w@.len() - 16 - lo - 1,
        old(out)@.len() <= old(y)@.len(),
    ensures
        // the key schedule, four tags over at most |w| bytes each, the compare, then the shift, GCTR and selection
        r.1@ <= 1300 * w@.len() + 200000,
        match spec_gcm_open(key@, nonce@, w@.take(lo + 1 + d), w@.skip(lo + 1 + d)) {
            Some(p) => r.0 && final(out)@ == p + zeros(d as nat),
            None => !r.0,
        },
{
    hide(spec_aes128_encrypt);
    hide(gf128_mul);
    hide(key_word);
    hide(gcm_tag);
    hide(gctr);
    let ghost s = lo + 1 + d;
    let ghost icb = inc32(gcm_j0(nonce@));
    let ghost ct = w@.skip(s as int);
    let mut rk = [0u8; 176];
    let Ghost(wr) = expand_key(key, &mut rk);
    let m = masks(d);
    let e = w.len() - 16;
    let n = e - lo - 1;
    // SP 800-38D §7.2 steps 2, 3, 5-7 at each candidate split
    let (h, mut ks, Ghost(wh)) = gcm_tag_keys(&rk, Ghost(key@), nonce);
    let (t0, Ghost(w0)) = gcm_tag_fin(h, &ks, Ghost(key@), Ghost(nonce@), vstd::slice::slice_subrange(w, 0, lo + 1), vstd::slice::slice_subrange(w, lo + 1, e));
    let (t1, Ghost(w1)) = gcm_tag_fin(h, &ks, Ghost(key@), Ghost(nonce@), vstd::slice::slice_subrange(w, 0, lo + 2), vstd::slice::slice_subrange(w, lo + 2, e));
    let (t2, Ghost(w2)) = gcm_tag_fin(h, &ks, Ghost(key@), Ghost(nonce@), vstd::slice::slice_subrange(w, 0, lo + 3), vstd::slice::slice_subrange(w, lo + 3, e));
    let (t3, Ghost(w3)) = gcm_tag_fin(h, &ks, Ghost(key@), Ghost(nonce@), vstd::slice::slice_subrange(w, 0, lo + 4), vstd::slice::slice_subrange(w, lo + 4, e));
    // the tags' mask (tr-43)
    wipe16(&mut ks);
    assert(ks@ == zeroed(16));
    let (t, Ghost(ws)) = sel_block(&m, Ghost(d), &t0, &t1, &t2, &t3);
    proof {
        assert(w@.subrange(0, s as int) =~= w@.take(s as int));
        assert(ct.subrange(0, ct.len() - 16) =~= w@.subrange(s as int, e as int));
        assert(ct.subrange(ct.len() - 16, ct.len() as int) =~= w@.subrange(e as int, e + 16));
        assert(t@ == gcm_tag(key@, nonce@, w@.take(s as int), ct.subrange(0, ct.len() - 16)));
    }
    // SP 800-38D §7.2 step 8
    proof {
        lemma_sel_verdict(key, nonce, w, lo, d, t@);
    }
    let (ne, Ghost(wn)) = tag_ne(&t, w, e);
    let ghost wt = wr + wh + w0 + w1 + w2 + w3 + ws + wn;
    proof {
        lemma_open_work_tag(w@.len() as int, lo as int, n as int, wr, wh, w0, w1, w2, w3, ws, wn);
    }
    // the verdict is a value, not a constant at each return (ct-check's MIR model has no tuple constants)
    let ok = !ne;
    if ne {
        wipe176(&mut rk);
        assert(rk@ == zeroed(176));
        return (ok, Ghost(wt));
    }
    // SP 800-38D §7.2 step 4: P = GCTR_K(inc32(J0), C), only after the tag matched; C then d zeros staged in out
    let Ghost(wx) = shift_sel(w, &m, Ghost(d), lo, e, out);
    let x = vstd::slice::slice_subrange(&*out, 0, n);
    proof {
        lemma_j0(nonce@);
        assert(x@ =~= out@.take(n as int));
    }
    let Ghost(wg) = gctr_write(&rk, Ghost(key@), nonce, 2, x, y);
    proof {
        lemma_gctr_len(key@, nonce@ + i2osp(2, 4), x@);
    }
    wipe176(&mut rk);
    assert(rk@ == zeroed(176));
    let ys = vstd::slice::slice_subrange(&*y, 0, n);
    let ghost c = w@.subrange(s as int, e as int);
    proof {
        lemma_gctr_len(key@, nonce@ + i2osp(2, 4), x@);
        assert(ys@ =~= gctr(key@, nonce@ + i2osp(2, 4), x@));
        assert(ys@ =~= gctr(key@, icb, c + zeros(d as nat)));
        lemma_gctr_prefix(key@, icb, c, zeros(d as nat));
        lemma_gctr_len(key@, icb, c);
    }
    let Ghost(wk) = keep_sel(ys, &m, Ghost(d), out);
    proof {
        assert(ys@.take(ys@.len() - d) == gctr(key@, icb, c));
        lemma_open_work(w@.len() as int, lo as int, n as int, wt, wx, wg, wk);
    }
    // y's buffer counts its n + 1 slots
    (ok, Ghost((wt + wx + (n as nat + 1) + wg + wk) as nat))
}

} // verus!
