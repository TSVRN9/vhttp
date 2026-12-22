//! HKDF-SHA256 (RFC 5869 §2.2-2.3): specs and verified exec code.
#[allow(unused_imports)]
use crate::bytes::*;
#[allow(unused_imports)]
use crate::hmac::*;
use byteq::wipe::*;
use vstd::prelude::*;

verus! {

/// RFC 5869 §2.2 HKDF-Extract: HMAC-Hash(salt, IKM). An absent salt is HashLen zeros, which equals the empty salt
/// (`lemma_hkdf_extract_absent_salt`).
pub open spec fn spec_hkdf_extract(salt: Seq<u8>, ikm: Seq<u8>) -> Seq<u8> {
    spec_hmac_sha256(salt, ikm)
}

/// HKDF-Extract with an absent salt (RFC 5869 §2.2: "a string of HashLen zeros", 32 here) equals HKDF-Extract with the empty salt: HMAC pads both keys
/// with zeros to the 64-octet block (RFC 2104 §2 step 1), so both K0 are 64 zeros.
proof fn lemma_hkdf_extract_absent_salt(m: Seq<u8>)
    ensures
        spec_hmac_sha256(Seq::empty(), m) == spec_hmac_sha256(Seq::new(32, |i: int| 0u8), m),
        spec_hkdf_extract(Seq::empty(), m) == spec_hkdf_extract(Seq::new(32, |i: int| 0u8), m),
{
    assert(hmac_k0(Seq::empty()) =~= hmac_k0(Seq::new(32, |i: int| 0u8)));
}

/// RFC 5869 §2.3: T(0) is empty; T(i) = HMAC-Hash(PRK, T(i-1) | info | i as one octet).
pub open spec fn hkdf_t(prk: Seq<u8>, info: Seq<u8>, i: nat) -> Seq<u8>
    decreases i,
{
    if i == 0 {
        Seq::empty()
    } else {
        spec_hmac_sha256(prk, hkdf_t(prk, info, (i - 1) as nat) + info + seq![i as u8])
    }
}

/// RFC 5869 §2.3: T(1) | T(2) | ... | T(n).
pub open spec fn hkdf_t_cat(prk: Seq<u8>, info: Seq<u8>, n: nat) -> Seq<u8>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        hkdf_t_cat(prk, info, (n - 1) as nat) + hkdf_t(prk, info, n)
    }
}

/// RFC 5869 §2.3 Expand: OKM = first L octets of T(1) | ... | T(N), N = ceil(L / HashLen).
pub open spec fn spec_hkdf_expand(prk: Seq<u8>, info: Seq<u8>, len: nat) -> Seq<u8> {
    hkdf_t_cat(prk, info, ((len + 31) / 32) as nat).take(len as int)
}

proof fn lemma_hkdf_t_len(prk: Seq<u8>, info: Seq<u8>, i: nat)
    requires
        i >= 1,
    ensures
        hkdf_t(prk, info, i).len() == 32,
{
    crate::sha256::lemma_spec_sha256_len(
        xor_bytes(hmac_k0(prk), Seq::new(64, |j: int| 0x5cu8)) + crate::sha256::spec_sha256(
            xor_bytes(hmac_k0(prk), Seq::new(64, |j: int| 0x36u8)) + (hkdf_t(prk, info, (i - 1) as nat) + info + seq![i as u8]),
        ),
    );
}

proof fn lemma_hkdf_t_cat_len(prk: Seq<u8>, info: Seq<u8>, n: nat)
    ensures
        hkdf_t_cat(prk, info, n).len() == 32 * n,
    decreases n,
{
    if n > 0 {
        lemma_hkdf_t_cat_len(prk, info, (n - 1) as nat);
        lemma_hkdf_t_len(prk, info, n);
    }
}

/// `spec_hkdf_expand` yields exactly `len` octets.
pub proof fn lemma_spec_hkdf_expand_len(prk: Seq<u8>, info: Seq<u8>, len: nat)
    ensures
        spec_hkdf_expand(prk, info, len).len() == len,
{
    lemma_hkdf_t_cat_len(prk, info, ((len + 31) / 32) as nat);
}

// buf[0..32] := t, the rest unchanged: writes T(i-1) into HKDF-Expand's reused buffer.
#[ct::secret(buf, t)]
fn copy_t(buf: &mut [u8], t: &[u8; 32]) -> (w: Ghost<nat>)
    requires
        old(buf)@.len() >= 32,
    ensures
        final(buf)@ == t@ + old(buf)@.skip(32),
        w@ == 32,
{
    let mut j: usize = 0;
    while j < 32
        invariant
            j <= 32,
            old(buf)@.len() >= 32,
            buf@.len() == old(buf)@.len(),
            forall|x: int| 0 <= x < j ==> #[trigger] buf@[x] == t@[x],
            forall|x: int| j <= x < buf@.len() ==> #[trigger] buf@[x] == old(buf)@[x],
        decreases 32 - j,
    {
        buf[j] = t[j];
        j += 1;
    }
    assert(buf@ =~= t@ + old(buf)@.skip(32));
    Ghost(j as nat)
}

// Block i (0-based) of ceil(len / 32) starts below len: the output so far is 32 * i octets, all of whole blocks.
proof fn lemma_block_below(len: nat, i: nat)
    requires
        i < (len + 31) / 32,
    ensures
        32 * i < len,
{
    assert(32 * i < len) by (nonlinear_arith)
        requires
            i < (len + 31) / 32,
    ;
}

// HKDF-Expand's buf after info is copied in at 32 and the counter 1 set: buf[32..info.len() + 33] is info | 1.
proof fn lemma_buf_init(z: Seq<u8>, b1: Seq<u8>, b2: Seq<u8>, info: Seq<u8>)
    requires
        z.len() >= info.len() + 33,
        b1 == z.take(32) + info + z.skip(32 + info.len() as int),
        b2 == b1.update(info.len() + 32 as int, 1u8),
    ensures
        b2.len() == z.len(),
        b2.subrange(32, info.len() + 33 as int) == info + seq![1u8],
        b2.subrange(32, info.len() + 32 as int) == info,
{
    assert(b2.subrange(32, info.len() + 33 as int) =~= info + seq![1u8]);
    assert(b2.subrange(32, info.len() + 32 as int) =~= info);
}

/// RFC 5869 §2.2; verified against spec_hkdf_extract.
#[ct::secret(salt, ikm)]
#[inline(never)]
pub fn hkdf_extract(salt: &[u8], ikm: &[u8]) -> (r: [u8; 32])
    requires
        salt@.len() <= MAX_INPUT_LEN,
        ikm@.len() <= MAX_INPUT_LEN,
    ensures
        r@ == spec_hkdf_extract(salt@, ikm@),
        // RFC 5869 §2.2: an empty salt is the absent salt, HashLen zeros
        salt@.len() == 0 ==> r@ == spec_hkdf_extract(Seq::new(32, |i: int| 0u8), ikm@),
{
    proof {
        lemma_hkdf_extract_absent_salt(ikm@);
        if salt@.len() == 0 {
            assert(salt@ =~= Seq::<u8>::empty());
        }
    }
    hmac_sha256(salt, ikm)
}

/// RFC 5869 §2.2, with its work.
#[ct::secret(salt, ikm)]
pub fn hkdf_extract_work(salt: &[u8], ikm: &[u8]) -> (r: ([u8; 32], Ghost<nat>))
    requires
        salt@.len() <= MAX_INPUT_LEN,
        ikm@.len() <= MAX_INPUT_LEN,
    ensures
        r.0@ == spec_hkdf_extract(salt@, ikm@),
        // RFC 5869 §2.2: an empty salt is the absent salt, HashLen zeros
        salt@.len() == 0 ==> r.0@ == spec_hkdf_extract(Seq::new(32, |i: int| 0u8), ikm@),
        // one HMAC (one unit per loop iteration)
        r.1@ <= 3 * (salt@.len() + ikm@.len()) + 1600,
{
    proof {
        lemma_hkdf_extract_absent_salt(ikm@);
        if salt@.len() == 0 {
            assert(salt@ =~= Seq::<u8>::empty());
        }
    }
    hmac_sha256_work(salt, ikm)
}

/// RFC 5869 §2.3; verified against spec_hkdf_expand. 8160 = 255 * HashLen is the output bound.
#[ct::secret(prk, info)] #[ct::public(len)]
pub fn hkdf_expand(prk: &[u8], info: &[u8], len: usize) -> (r: Vec<u8>)
    requires
        prk@.len() == 32,
        info@.len() <= MAX_INPUT_LEN,
        info@.len() + 33 <= usize::MAX,  // buf's length; implied by MAX_INPUT_LEN on 64-bit targets
        len <= 8160,
    ensures
        r@ == spec_hkdf_expand(prk@, info@, len as nat),
{
    hkdf_expand_work(prk, info, len).0
}

/// RFC 5869 §2.3, with its work: `out` and the scratch `buf` allocated at their public lengths, then
/// `hkdf_expand_into`.
#[ct::secret(prk, info)] #[ct::public(len)]
pub fn hkdf_expand_work(prk: &[u8], info: &[u8], len: usize) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        prk@.len() == 32,
        info@.len() <= MAX_INPUT_LEN,
        info@.len() + 33 <= usize::MAX,  // buf's length; implied by MAX_INPUT_LEN on 64-bit targets
        len <= 8160,
    ensures
        r.0@ == spec_hkdf_expand(prk@, info@, len as nat),
        // per output block one HMAC over T(i-1) | info | i and the copies; the buffers' allocations
        r.1@ <= ((len + 31) / 32) as nat * (3 * info@.len() + 1100) + 2 * info@.len() + len + 100,
{
    let mut out: Vec<u8> = vec![0u8; len];
    let mut buf: Vec<u8> = vec![0u8; info.len() + 33];
    let w = hkdf_expand_into(prk, info, buf.as_mut_slice(), out.as_mut_slice());
    (out, w)
}

/// RFC 5869 §2.3 into `out`, `out.len()` octets: a CT root that allocates nothing (CTASM-R17). `buf` is the caller's
/// scratch for T(i-1) | info | i, its first `info.len() + 33` octets rewritten in place. The work counts the two
/// buffers' octets as `hkdf_expand_work`'s allocations of them.
#[verifier::spinoff_prover]
#[ct::secret(prk, info, buf, out)]
#[inline(never)]
pub fn hkdf_expand_into(prk: &[u8], info: &[u8], buf: &mut [u8], out: &mut [u8]) -> (w: Ghost<nat>)
    requires
        prk@.len() == 32,
        info@.len() <= MAX_INPUT_LEN,
        old(buf)@.len() >= info@.len() + 33,
        old(out)@.len() <= 8160,
    ensures
        final(out)@ == spec_hkdf_expand(prk@, info@, old(out)@.len() as nat),
        // per output block one HMAC over T(i-1) | info | i and the copies; the buffers' octets
        w@ <= ((old(out)@.len() + 31) / 32) as nat * (3 * info@.len() + 1100) + 2 * info@.len() + old(out)@.len() + 100,
{
    hide(spec_hmac_sha256);
    hide(c_hmac);
    let len = out.len();
    let n = (len + 31) / 32;
    let ghost iln: nat = info@.len();
    let ghost k1: nat = 3 * iln + 1100;
    // out is len octets (filled to pos), buf[..info.len() + 33] is T(i-1) | info | i, rewritten in place.
    let ghost mut work: nat = len as nat + 1;
    if n == 0 {
        assert(out@ =~= spec_hkdf_expand(prk@, info@, len as nat));
        return Ghost(work);
    }
    // info is copied once into buf (TLS HkdfLabel is <= 520 bytes); a streaming HMAC would avoid the copy.
    // buf is T(i-1) | info | i; T(0) is empty, so T(1) hashes buf[32..info.len() + 33].
    // buf's length bounds info's: buf.len() is a usize
    let _bmax = buf.len();
    assert(info@.len() + 33 <= _bmax);
    let bl = info.len() + 33;
    let ghost z = buf@;
    let Ghost(wi) = copy_at(buf, 32, info);
    let ghost il = info@.len() as int;
    let ghost b1 = buf@;
    buf[info.len() + 32] = 1;
    proof {
        lemma_buf_init(z, b1, buf@, info@);
        assert(hkdf_t(prk@, info@, 0) + info@ + seq![1u8] =~= info@ + seq![1u8]);
        lemma_hkdf_t_len(prk@, info@, 1);
    }
    let (mut t0, Ghost(wh)) = hmac_sha256_core(prk, vstd::slice::slice_subrange(&*buf, 32, bl));
    let mut t = t0;
    wipe32(&mut t0);
    let k = if len < 32 {
        len
    } else {
        32
    };
    let ghost o = out@;
    let Ghost(wc) = copy_at(out, 0, vstd::slice::slice_subrange(t.as_slice(), 0, k));
    let mut pos: usize = k;
    proof {
        lemma_c_hmac32(iln + 1);
        work = work + (iln + 34) + wi + wh + wc;
        assert(work + 32 <= k1 + 2 * iln + len + 100);
        assert(o.take(0) =~= hkdf_t_cat(prk@, info@, 0));
        lemma_copy_at_prefix(o, out@, hkdf_t_cat(prk@, info@, 0), t@, 0, k as int);
    }
    let mut i: usize = 1;
    while i < n
        invariant
            prk@.len() == 32,
            info@.len() <= MAX_INPUT_LEN,
            len <= 8160,
            n == (len + 31) / 32,
            1 <= i <= n <= 255,
            out@.len() == len,
            len == old(out)@.len(),
            bl == il + 33,
            buf@.len() >= il + 33,
            il == info@.len(),
            iln == info@.len(),
            k1 == 3 * iln + 1100,
            // 32 of the bound is kept for buf's wipe
            work + 32 <= i as nat * k1 + 2 * iln + len + 100,
            buf@.subrange(32, il + 32) == info@,
            t@ == hkdf_t(prk@, info@, i as nat),
            pos == if len < 32 * i {
                len as int
            } else {
                32 * i
            },
            out@.take(pos as int) == hkdf_t_cat(prk@, info@, i as nat).take(pos as int),
        decreases n - i,
    {
        proof {
            lemma_block_below(len as nat, i as nat);
        }
        let Ghost(wt) = copy_t(buf, &t);
        i += 1;
        let last = bl - 1;
        proof {
            assert(buf@.subrange(32, il + 32) =~= info@);
        }
        buf[last] = i as u8;
        let bs = vstd::slice::slice_subrange(&*buf, 0, bl);
        proof {
            lemma_hkdf_t_cat_len(prk@, info@, (i - 1) as nat);
            lemma_hkdf_t_len(prk@, info@, i as nat);
            assert(bs@ =~= hkdf_t(prk@, info@, (i - 1) as nat) + info@ + seq![i as u8]);
        }
        let (mut t1, Ghost(wh)) = hmac_sha256_core(prk, bs);
        t = t1;
        wipe32(&mut t1);
        let k = if len - pos < 32 {
            len - pos
        } else {
            32
        };
        let ghost o = out@;
        let Ghost(wc) = copy_at(out, pos, vstd::slice::slice_subrange(t.as_slice(), 0, k));
        proof {
            lemma_c_hmac32(iln + 33);
            assert(work + 1 + wt + wh + wc + 32 <= i as nat * k1 + 2 * iln + len + 100) by (nonlinear_arith)
                requires
                    work + 32 <= (i - 1) as nat * k1 + 2 * iln + len + 100,
                    wt == 32,
                    wh <= 3 * (iln + 33) + 928,
                    wc <= 32,
                    k1 == 3 * iln + 1100,
                    i >= 1,
            ;
            work = work + 1 + wt + wh + wc;
            let pre = hkdf_t_cat(prk@, info@, (i - 1) as nat);
            assert(pre.take(pos as int) =~= pre);
            lemma_copy_at_prefix(o, out@, pre, t@, pos as int, k as int);
        }
        pos = pos + k;
    }
    proof {
        lemma_hkdf_t_cat_len(prk@, info@, n as nat);
    }
    assert(out@ =~= out@.take(pos as int));
    // T(n), T(n - 1) in buf (info is a public label and a hash), forgotten (tr-43); t's zeros wipe buf's 32 octets.
    wipe32(&mut t);
    let Ghost(wz) = copy_t(buf, &t);
    assert(t@ == zeroed(32) && buf@.take(32) =~= zeroed(32));
    Ghost(work + wz)
}

} // verus!
