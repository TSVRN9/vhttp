//! HKDF-SHA256 (RFC 5869 §2.2-2.3): specs and verified exec code.
#[allow(unused_imports)]
use crate::bytes::*;
#[allow(unused_imports)]
use crate::hmac::*;
use byteq::wipe::*;
use byteq::budget::{tick, Budget};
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
fn copy_t(buf: &mut Vec<u8>, t: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (w: Ghost<nat>)
    requires
        old(bud).n() >= 32,
        old(buf)@.len() >= 32,
    ensures
        final(buf)@ == t@ + old(buf)@.skip(32),
        w@ == 32,
        final(bud).n() == old(bud).n() - w@,
{
    let mut j: usize = 0;
    while j < 32
        invariant
            old(bud).n() >= 32,
            bud.n() + j == old(bud).n(),
            j <= 32,
            old(buf)@.len() >= 32,
            buf@.len() == old(buf)@.len(),
            forall|x: int| 0 <= x < j ==> #[trigger] buf@[x] == t@[x],
            forall|x: int| j <= x < buf@.len() ==> #[trigger] buf@[x] == old(buf)@[x],
        decreases 32 - j,
    {
        buf.set(j, t[j]);
        j += 1;
        tick(Tracked(bud), 1);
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

// HKDF-Expand's buf after info is copied in at 32 and the counter 1 set: buf[32..] is info | 1.
proof fn lemma_buf_init(z: Seq<u8>, b1: Seq<u8>, b2: Seq<u8>, info: Seq<u8>)
    requires
        z.len() == info.len() + 33,
        b1 == z.take(32) + info + z.skip(32 + info.len() as int),
        b2 == b1.update(info.len() + 32 as int, 1u8),
    ensures
        b2.len() == info.len() + 33,
        b2.subrange(32, b2.len() as int) == info + seq![1u8],
        b2.subrange(32, info.len() + 32 as int) == info,
{
    assert(b2.subrange(32, b2.len() as int) =~= info + seq![1u8]);
    assert(b2.subrange(32, info.len() + 32 as int) =~= info);
}

/// RFC 5869 §2.2; verified against spec_hkdf_extract.
#[ct::secret(salt, ikm)]
pub fn hkdf_extract(salt: &[u8], ikm: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: [u8; 32])
    requires
        old(bud).n() >= c_hmac(salt@.len(), ikm@.len()),
        salt@.len() <= MAX_INPUT_LEN,
        ikm@.len() <= MAX_INPUT_LEN,
    ensures
        r@ == spec_hkdf_extract(salt@, ikm@),
        // RFC 5869 §2.2: an empty salt is the absent salt, HashLen zeros
        salt@.len() == 0 ==> r@ == spec_hkdf_extract(Seq::new(32, |i: int| 0u8), ikm@),
        final(bud).n() == old(bud).n() - c_hmac(salt@.len(), ikm@.len()),
{
    proof {
        lemma_hkdf_extract_absent_salt(ikm@);
        if salt@.len() == 0 {
            assert(salt@ =~= Seq::<u8>::empty());
        }
    }
    hmac_sha256(salt, ikm, Tracked(bud))
}

/// RFC 5869 §2.2, with its work.
#[ct::secret(salt, ikm)]
pub fn hkdf_extract_work(salt: &[u8], ikm: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: ([u8; 32], Ghost<nat>))
    requires
        old(bud).n() >= 3 * (salt@.len() + ikm@.len()) + 1400,
        salt@.len() <= MAX_INPUT_LEN,
        ikm@.len() <= MAX_INPUT_LEN,
    ensures
        r.0@ == spec_hkdf_extract(salt@, ikm@),
        // RFC 5869 §2.2: an empty salt is the absent salt, HashLen zeros
        salt@.len() == 0 ==> r.0@ == spec_hkdf_extract(Seq::new(32, |i: int| 0u8), ikm@),
        // one HMAC (one unit per loop iteration)
        r.1@ <= 3 * (salt@.len() + ikm@.len()) + 1400,
        final(bud).n() == old(bud).n() - r.1@,
{
    proof {
        lemma_hkdf_extract_absent_salt(ikm@);
        if salt@.len() == 0 {
            assert(salt@ =~= Seq::<u8>::empty());
        }
    }
    hmac_sha256_work(salt, ikm, Tracked(bud))
}

/// RFC 5869 §2.3; verified against spec_hkdf_expand. 8160 = 255 * HashLen is the output bound.
#[ct::secret(prk, info)] #[ct::public(len)]
pub fn hkdf_expand(prk: &[u8], info: &[u8], len: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: Vec<u8>)
    requires
        old(bud).n() >= c_hkdf_expand(info@.len(), len as nat),
        prk@.len() == 32,
        info@.len() <= MAX_INPUT_LEN,
        info@.len() + 33 <= usize::MAX,  // buf's length; implied by MAX_INPUT_LEN on 64-bit targets
        len <= 8160,
    ensures
        r@ == spec_hkdf_expand(prk@, info@, len as nat),
        old(bud).n() - final(bud).n() <= c_hkdf_expand(info@.len(), len as nat),
{
    hkdf_expand_work(prk, info, len, Tracked(bud)).0
}

/// `hkdf_expand_work`'s bound for `il` octets of info and `len` of output: per output block one HMAC and the copies,
/// and the buffers' allocations.
pub open spec fn c_hkdf_expand(il: nat, len: nat) -> nat {
    ((len + 31) / 32) * (3 * il + 1000) + 2 * il + len + 100
}

/// RFC 5869 §2.3, with its work.
#[verifier::spinoff_prover]
#[ct::secret(prk, info)] #[ct::public(len)]
pub fn hkdf_expand_work(prk: &[u8], info: &[u8], len: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        old(bud).n() >= c_hkdf_expand(info@.len(), len as nat),
        prk@.len() == 32,
        info@.len() <= MAX_INPUT_LEN,
        info@.len() + 33 <= usize::MAX,  // buf's length; implied by MAX_INPUT_LEN on 64-bit targets
        len <= 8160,
    ensures
        r.0@ == spec_hkdf_expand(prk@, info@, len as nat),
        // per output block one HMAC over T(i-1) | info | i and the copies; the buffers' allocations
        r.1@ <= ((len + 31) / 32) as nat * (3 * info@.len() + 1000) + 2 * info@.len() + len + 100,
        final(bud).n() == old(bud).n() - r.1@,
{
    hide(spec_hmac_sha256);
    hide(c_hmac);
    let n = (len + 31) / 32;
    let ghost iln: nat = info@.len();
    let ghost k1: nat = 3 * iln + 1000;
    // Made at their final lengths: out is len octets (filled to pos), buf is T(i-1) | info | i, rewritten in place.
    let mut out: Vec<u8> = vec![0u8; len];
    tick(Tracked(bud), len as u64 + 1);
    let ghost mut work: nat = len as nat + 1;
    proof {
        if n > 0 {
            lemma_turn_fits(0, n as nat, k1);
        }
        lemma_c_hmac32(iln + 1);
    }
    if n == 0 {
        assert(out@ =~= spec_hkdf_expand(prk@, info@, len as nat));
        return (out, Ghost(work));
    }
    // info is copied once into buf (TLS HkdfLabel is <= 520 bytes); a streaming HMAC would avoid the copy.
    // buf is T(i-1) | info | i; T(0) is empty, so T(1) hashes buf[32..].
    let mut buf: Vec<u8> = vec![0u8; info.len() + 33];
    tick(Tracked(bud), info.len() as u64 + 34);
    let ghost z = buf@;
    let Ghost(wi) = copy_at(&mut buf, 32, info, Tracked(bud));
    let ghost il = info@.len() as int;
    let ghost b1 = buf@;
    buf.set(info.len() + 32, 1);
    proof {
        lemma_buf_init(z, b1, buf@, info@);
        assert(hkdf_t(prk@, info@, 0) + info@ + seq![1u8] =~= info@ + seq![1u8]);
        lemma_hkdf_t_len(prk@, info@, 1);
    }
    let (mut t0, Ghost(wh)) = hmac_sha256_core(prk, vstd::slice::slice_subrange(buf.as_slice(), 32, buf.len()), Tracked(bud));
    let mut t = t0;
    wipe32(&mut t0);
    let k = if len < 32 {
        len
    } else {
        32
    };
    let ghost o = out@;
    let Ghost(wc) = copy_at(&mut out, 0, vstd::slice::slice_subrange(t.as_slice(), 0, k), Tracked(bud));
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
            old(bud).n() >= n as nat * k1 + 2 * iln + len + 100,
            bud.n() + work == old(bud).n(),
            prk@.len() == 32,
            info@.len() <= MAX_INPUT_LEN,
            len <= 8160,
            n == (len + 31) / 32,
            1 <= i <= n <= 255,
            out@.len() == len,
            buf@.len() == il + 33,
            il == info@.len(),
            iln == info@.len(),
            k1 == 3 * iln + 1000,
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
            lemma_turn_fits(i as nat, n as nat, k1);
            lemma_c_hmac32(iln + 33);
        }
        let Ghost(wt) = copy_t(&mut buf, &t, Tracked(bud));
        i += 1;
        let last = buf.len() - 1;
        proof {
            assert(buf@.subrange(32, il + 32) =~= info@);
        }
        buf.set(last, i as u8);
        proof {
            lemma_hkdf_t_cat_len(prk@, info@, (i - 1) as nat);
            lemma_hkdf_t_len(prk@, info@, i as nat);
            assert(buf@ =~= hkdf_t(prk@, info@, (i - 1) as nat) + info@ + seq![i as u8]);
        }
        let (mut t1, Ghost(wh)) = hmac_sha256_core(prk, buf.as_slice(), Tracked(bud));
        t = t1;
        wipe32(&mut t1);
        let k = if len - pos < 32 {
            len - pos
        } else {
            32
        };
        let ghost o = out@;
        let Ghost(wc) = copy_at(&mut out, pos, vstd::slice::slice_subrange(t.as_slice(), 0, k), Tracked(bud));
        tick(Tracked(bud), 1);
        proof {
            lemma_c_hmac32(iln + 33);
            assert(work + 1 + wt + wh + wc + 32 <= i as nat * k1 + 2 * iln + len + 100) by (nonlinear_arith)
                requires
                    work + 32 <= (i - 1) as nat * k1 + 2 * iln + len + 100,
                    wt == 32,
                    wh <= 3 * (iln + 33) + 752,
                    wc <= 32,
                    k1 == 3 * iln + 1000,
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
    // T(n), T(n - 1) in buf (info is a public label and a hash), forgotten (tr-43).
    wipe32(&mut t);
    let Ghost(wz) = wipe_prefix(&mut buf, 32, Tracked(bud));
    assert(t@ == zeroed(32) && buf@.take(32) =~= zeroed(32));
    (out, Ghost(work + wz))
}

} // verus!
