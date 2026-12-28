//! `AdmissionApi`'s implementation: the Retry token key, the check of a token a client Initial carries, and
//! the Retry packet (RFC 9000 §8.1.2, §17.2.5; RFC 9001 §5.8). No state is kept per client: the token carries its expiry,
//! the original DCID and the client's address, authenticated under the key (quinn's and ngtcp2's tokens carry the
//! same three; quiche leaves the token to its application). The token does not bind the Retry's Source Connection ID, which
//! quinn's does (`retry_token`).
use vstd::prelude::*;
use byteq::budget::Meter;
use byteq::budget::Room;
use byteq::room::zeros_in;

#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{m_decide, m_retry, sized};
#[cfg(verus_keep_ghost)]
use crate::api::cost::{lemma_conn_cost_values, x_conn};
use crate::api::p10a::AdmissionApi;
use crate::api_spec::p10a::*;
use crate::conn::copy_tp;
use crate::header::{parse_long_header, put_slice, Header, LongType};
use crate::tp::TransportParams;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use crypto::gcm_sel::aes128_gcm_seal_sel;
use crypto::hmac::hmac_sha256_work;
#[cfg(verus_keep_ghost)]
use crypto::gcm::spec_gcm_seal;
#[cfg(verus_keep_ghost)]
use crypto::hmac::{hmac_k0, spec_hmac_sha256};
#[cfg(verus_keep_ghost)]
use crypto::bytes::xor_bytes;
#[cfg(verus_keep_ghost)]
use crypto::sha256::{lemma_spec_sha256_len, spec_sha256};

verus! {

/// A Retry token's bytes besides its DCID and address: the expiry, their lengths, the HMAC.
const TOKEN_FIXED: usize = 42;

/// The server's Retry token key.
pub struct RetryKey {
    key: [u8; 32],
}

/// `be64` by shifts.
proof fn lemma_be64(x: u64)
    ensures
        be64(x) == seq![
            (x >> 56u64) as u8,
            (x >> 48u64) as u8,
            (x >> 40u64) as u8,
            (x >> 32u64) as u8,
            (x >> 24u64) as u8,
            (x >> 16u64) as u8,
            (x >> 8u64) as u8,
            x as u8,
        ],
{
    reveal_with_fuel(pow256, 9);
    assert(x >> 56u64 == x / 0x100_0000_0000_0000 && x >> 48u64 == x / 0x1_0000_0000_0000 && x >> 40u64 == x
        / 0x100_0000_0000 && x >> 32u64 == x / 0x1_0000_0000 && x >> 24u64 == x / 0x100_0000 && x >> 16u64 == x
        / 0x1_0000 && x >> 8u64 == x / 0x100) by (bit_vector);
    assert forall|y: u64| (#[trigger] (y % 256) as u8) == y as u8 by {
        assert((y % 256) as u8 == y as u8) by (bit_vector);
    }
    let s = seq![
        ((x / 0x100_0000_0000_0000) % 256) as u8,
        ((x / 0x1_0000_0000_0000) % 256) as u8,
        ((x / 0x100_0000_0000) % 256) as u8,
        ((x / 0x1_0000_0000) % 256) as u8,
        ((x / 0x100_0000) % 256) as u8,
        ((x / 0x1_0000) % 256) as u8,
        ((x / 0x100) % 256) as u8,
        (x % 256) as u8,
    ];
    assert(pow256(0) == 1 && pow256(1) == 0x100 && pow256(2) == 0x1_0000 && pow256(3) == 0x100_0000 && pow256(4)
        == 0x1_0000_0000 && pow256(5) == 0x100_0000_0000 && pow256(6) == 0x1_0000_0000_0000 && pow256(7)
        == 0x100_0000_0000_0000);
    assert(be64(x) =~= s);
}

/// The expiry is the one its 8 bytes spell.
proof fn lemma_be64_inj(x: u64, y: u64)
    requires
        be64(x) == be64(y),
    ensures
        x == y,
{
    lemma_be64(x);
    lemma_be64(y);
    let a = be64(x);
    let b = be64(y);
    assert(a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3] && a[4] == b[4] && a[5] == b[5] && a[6] == b[6]
        && a[7] == b[7]);
    assert(x == y) by (bit_vector)
        requires
            (x >> 56u64) as u8 == (y >> 56u64) as u8,
            (x >> 48u64) as u8 == (y >> 48u64) as u8,
            (x >> 40u64) as u8 == (y >> 40u64) as u8,
            (x >> 32u64) as u8 == (y >> 32u64) as u8,
            (x >> 24u64) as u8 == (y >> 24u64) as u8,
            (x >> 16u64) as u8 == (y >> 16u64) as u8,
            (x >> 8u64) as u8 == (y >> 8u64) as u8,
            x as u8 == y as u8,
    ;
}

/// An HMAC-SHA256 is 32 bytes.
pub proof fn lemma_mac_len(key: Seq<u8>, m: Seq<u8>)
    ensures
        spec_hmac_sha256(key, m).len() == 32,
{
    let k0 = hmac_k0(key);
    let x = xor_bytes(k0, Seq::new(64, |i: int| 0x5cu8)) + spec_sha256(xor_bytes(k0, Seq::new(64, |i: int| 0x36u8)) + m);
    lemma_spec_sha256_len(x);
}

/// A MAC input determines its expiry, address and original DCID.
pub proof fn lemma_mac_input_inj(e1: u64, addr1: Seq<u8>, o1: Seq<u8>, e2: u64, addr2: Seq<u8>, o2: Seq<u8>)
    requires
        o1.len() <= 20,
        o2.len() <= 20,
        addr1.len() <= 255,
        addr2.len() <= 255,
        retry_mac_input(e1, addr1, o1) == retry_mac_input(e2, addr2, o2),
    ensures
        e1 == e2,
        addr1 == addr2,
        o1 == o2,
{
    let a = retry_mac_input(e1, addr1, o1);
    let b = retry_mac_input(e2, addr2, o2);
    assert(a.take(8) =~= be64(e1));
    assert(b.take(8) =~= be64(e2));
    lemma_be64_inj(e1, e2);
    assert(a[8] == o1.len() as u8 && b[8] == o2.len() as u8);
    let n = 9 + o1.len() as int;
    assert(a.subrange(9, n) =~= o1);
    assert(b.subrange(9, n) =~= o2);
    assert(a.skip(n + 1) =~= addr1);
    assert(b.skip(n + 1) =~= addr2);
}

/// The token bytes `t`: its MAC input `m` (`retry_mac_input` of `e`, `a`, `o`), then `h`.
spec fn parts(t: Seq<u8>, e: u64, a: Seq<u8>, o: Seq<u8>, h: Seq<u8>) -> bool {
    let n = 9 + o.len() as int;
    &&& t.len() == TOKEN_FIXED + o.len() + a.len()
    &&& t.take(8) == be64(e)
    &&& t[8] == o.len()
    &&& t.subrange(9, n) == o
    &&& t[n] == a.len()
    &&& t.subrange(n + 1, n + 1 + a.len()) == a
    &&& t.skip(n + 1 + a.len()) == h
}

/// The concatenation has its parts (split from `lemma_parts` for the rlimit).
proof fn lemma_parts_of(e: u64, a: Seq<u8>, o: Seq<u8>, h: Seq<u8>)
    requires
        o.len() <= 20,
        a.len() <= 32,
        h.len() == 32,
    ensures
        parts(retry_mac_input(e, a, o) + h, e, a, o, h),
{
    let n = 9 + o.len() as int;
    let u = retry_mac_input(e, a, o) + h;
    assert(be64(e).len() == 8);
    assert(u.take(8) =~= be64(e));
    assert(u.subrange(9, n) =~= o);
    assert(u.subrange(n + 1, n + 1 + a.len()) =~= a);
    assert(u.skip(n + 1 + a.len()) =~= h);
}

/// The parts give the bytes (split from `lemma_parts` for the rlimit).
proof fn lemma_parts_one(t: Seq<u8>, u: Seq<u8>, e: u64, a: Seq<u8>, o: Seq<u8>, h: Seq<u8>)
    requires
        o.len() <= 20,
        a.len() <= 32,
        h.len() == 32,
        parts(t, e, a, o, h),
        parts(u, e, a, o, h),
    ensures
        t == u,
{
    let n = 9 + o.len() as int;
    let m = n + 1 + a.len() as int;
    assert(t.len() == u.len());
    assert forall|i: int| 0 <= i < t.len() implies t[i] == u[i] by {
        if i < 8 {
            assert(t.take(8)[i] == u.take(8)[i]);
        } else if 9 <= i < n {
            assert(t.subrange(9, n)[i - 9] == u.subrange(9, n)[i - 9]);
        } else if n + 1 <= i < m {
            assert(t.subrange(n + 1, m)[i - n - 1] == u.subrange(n + 1, m)[i - n - 1]);
        } else if m <= i {
            assert(t.skip(m)[i - m] == u.skip(m)[i - m]);
        }
    }
    assert(t =~= u);
}

/// `parts` and the concatenation are the same.
proof fn lemma_parts(t: Seq<u8>, e: u64, a: Seq<u8>, o: Seq<u8>, h: Seq<u8>)
    requires
        o.len() <= 20,
        a.len() <= 32,
        h.len() == 32,
    ensures
        parts(t, e, a, o, h) <==> t == retry_mac_input(e, a, o) + h,
{
    lemma_parts_of(e, a, o, h);
    if parts(t, e, a, o, h) {
        lemma_parts_one(t, retry_mac_input(e, a, o) + h, e, a, o, h);
    }
}

/// A token of ours, read back.
proof fn lemma_token_parts(key: Seq<u8>, tok: Seq<u8>, e: u64, a: Seq<u8>, o: Seq<u8>)
    requires
        is_token(key, tok, e, a, o),
    ensures
        parts(tok, e, a, o, spec_hmac_sha256(key, retry_mac_input(e, a, o))),
{
    let m = retry_mac_input(e, a, o);
    lemma_mac_len(key, m);
    lemma_parts(tok, e, a, o, spec_hmac_sha256(key, m));
}

/// `tok` splits as `e`, `o`, `a` and a MAC: it is ours exactly when the MAC is, and is then the token of this expiry,
/// address and DCID and of no others.
proof fn lemma_token_check(key: Seq<u8>, tok: Seq<u8>, addr: Seq<u8>, now: u64, e: u64, a: Seq<u8>, o: Seq<u8>, h: Seq<u8>)
    requires
        o.len() <= 20,
        a.len() <= 32,
        h.len() == 32,
        parts(tok, e, a, o, h),
    ensures
        token_check(key, tok, addr, now) == (if h != spec_hmac_sha256(key, retry_mac_input(e, a, o)) {
            Token::NotOurs
        } else if now < e && a == addr {
            Token::Valid(o)
        } else {
            Token::Stale
        }),
{
    hide(spec_hmac_sha256);
    let good = h == spec_hmac_sha256(key, retry_mac_input(e, a, o));
    lemma_parts(tok, e, a, o, h);
    if good {
        assert(is_token(key, tok, e, a, o));
    }
    assert forall|e2: u64, a2: Seq<u8>, o2: Seq<u8>| #[trigger] is_token(key, tok, e2, a2, o2) implies good && e2 == e && a2 == a
        && o2 == o by {
        lemma_token_parts(key, tok, e2, a2, o2);
        let (m, m2) = (retry_mac_input(e, a, o), retry_mac_input(e2, a2, o2));
        assert(m.len() == tok.len() - 32 && m2.len() == tok.len() - 32);
        lemma_mac_len(key, m2);
        assert(m =~= tok.take(tok.len() - 32));
        assert(m2 =~= tok.take(tok.len() - 32));
        lemma_mac_input_inj(e2, a2, o2, e, a, o);
        assert(h =~= spec_hmac_sha256(key, m2));
    }
}

/// Bytes too short, or whose length disagrees with the length bytes, are no token of ours.
proof fn lemma_token_malformed(key: Seq<u8>, tok: Seq<u8>, addr: Seq<u8>, now: u64)
    requires
        tok.len() < TOKEN_FIXED || tok[8] > 20 || tok.len() < TOKEN_FIXED + tok[8] || tok[9 + tok[8] as int] > 32
            || tok.len() != TOKEN_FIXED + tok[8] + tok[9 + tok[8] as int],
    ensures
        token_check(key, tok, addr, now) is NotOurs,
{
    assert forall|e: u64, a: Seq<u8>, o: Seq<u8>| !#[trigger] is_token(key, tok, e, a, o) by {
        if is_token(key, tok, e, a, o) {
            lemma_token_parts(key, tok, e, a, o);
        }
    }
}

/// `x` appended big-endian.
fn put_be64(x: u64, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + be64(x),
{
    proof {
        lemma_be64(x);
    }
    let a = [
        (x >> 56u64) as u8,
        (x >> 48u64) as u8,
        (x >> 40u64) as u8,
        (x >> 32u64) as u8,
        (x >> 24u64) as u8,
        (x >> 16u64) as u8,
        (x >> 8u64) as u8,
        x as u8,
    ];
    assert(a@ =~= be64(x));
    put_slice(a.as_slice(), out);
}

/// The number the first 8 bytes of `t` spell.
fn get_be64(t: &[u8]) -> (x: u64)
    requires
        t@.len() >= 8,
    ensures
        be64(x) == t@.take(8),
{
    let (a, b, c, d) = (t[0], t[1], t[2], t[3]);
    let (e, f, g, h) = (t[4], t[5], t[6], t[7]);
    let x = ((a as u64) << 56u64) | ((b as u64) << 48u64) | ((c as u64) << 40u64) | ((d as u64) << 32u64) | ((e as u64)
        << 24u64) | ((f as u64) << 16u64) | ((g as u64) << 8u64) | (h as u64);
    proof {
        lemma_be64(x);
        assert((x >> 56u64) as u8 == a && (x >> 48u64) as u8 == b && (x >> 40u64) as u8 == c && (x >> 32u64) as u8 == d && (
        x >> 24u64) as u8 == e && (x >> 16u64) as u8 == f && (x >> 8u64) as u8 == g && x as u8 == h) by (bit_vector)
            requires
                x == ((a as u64) << 56u64) | ((b as u64) << 48u64) | ((c as u64) << 40u64) | ((d as u64) << 32u64) | ((
                e as u64) << 24u64) | ((f as u64) << 16u64) | ((g as u64) << 8u64) | (h as u64),
        ;
        assert(be64(x) =~= t@.take(8));
    }
    x
}

/// `a == b`: every byte is read, no early exit, so the time says nothing about how much of a forged MAC is right (a CT
/// root, tools/ct-driver/manifest-parsers.txt).
#[ct::secret(a, b)]
fn mac_eq(a: &[u8; 32], b: &[u8]) -> (r: bool)
    requires
        b@.len() == 32,
    ensures
        r == (a@ == b@),
{
    let mut diff: u8 = 0;
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            b@.len() == 32,
            diff == 0 <==> forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == b@[k],
        decreases 32 - i,
    {
        let (x, y) = (a[i], b[i]);
        let ghost d0 = diff;
        diff = diff | (x ^ y);
        proof {
            assert((d0 | (x ^ y)) == 0 <==> (d0 == 0 && x == y)) by (bit_vector);
        }
        i += 1;
    }
    proof {
        if diff == 0 {
            assert(a@ =~= b@);
        } else {
            let k = choose|k: int| 0 <= k < 32 && #[trigger] a@[k] != b@[k];
            assert(a@[k] != b@[k]);
        }
    }
    diff == 0
}

/// `a == b`, both public: an address in a token of ours and the client's.
fn same_bytes(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == b@[k],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// A connection ID or an address with its length byte, appended.
fn put_lv(c: &[u8], out: &mut Vec<u8>)
    requires
        c@.len() <= 32,
    ensures
        final(out)@ == old(out)@ + lv(c@),
{
    out.push(c.len() as u8);
    put_slice(c, out);
    assert(out@ =~= old(out)@ + lv(c@));
}

/// Appends `retry_mac_input(e, addr, odcid)`, at most 62 bytes (split from `pseudo_packet` for the rlimit).
fn put_mac_input(e: u64, addr: &[u8], odcid: &[u8], out: &mut Vec<u8>)
    requires
        addr@.len() <= 32,
        odcid@.len() <= 20,
    ensures
        final(out)@ == old(out)@ + retry_mac_input(e, addr@, odcid@),
        retry_mac_input(e, addr@, odcid@).len() <= 62,
{
    put_be64(e, out);
    put_lv(odcid, out);
    put_lv(addr, out);
    assert(be64(e).len() == 8);
    assert(out@ =~= old(out)@ + retry_mac_input(e, addr@, odcid@));
}

/// RFC 9001 §5.8's Retry pseudo-packet: the original DCID with its length, then the packet up to its tag, its token
/// for `addr` expiring at `e` with the MAC `m`.
fn pseudo_packet(dcid: &[u8], scid: &[u8], odcid: &[u8], addr: &[u8], e: u64, m: &[u8; 32]) -> (w: Vec<u8>)
    requires
        dcid@.len() <= 20,
        scid@.len() <= 20,
        odcid@.len() <= 20,
        addr@.len() <= 32,
    ensures
        w@ == lv(odcid@) + retry_head(dcid@, scid@, retry_mac_input(e, addr@, odcid@) + m@),
        8 <= w@.len() <= 162,
{
    let mut w: Vec<u8> = Vec::with_capacity(162);
    put_lv(odcid, &mut w);
    let first: [u8; 5] = [0xf0, 0, 0, 0, 1];
    assert(first@ =~= seq![0xf0u8, 0x00, 0x00, 0x00, 0x01]);
    put_slice(first.as_slice(), &mut w);
    put_lv(dcid, &mut w);
    put_lv(scid, &mut w);
    put_mac_input(e, addr, odcid, &mut w);
    put_slice(m.as_slice(), &mut w);
    assert(w@ =~= lv(odcid@) + retry_head(dcid@, scid@, retry_mac_input(e, addr@, odcid@) + m@));
    w
}

/// The Retry Integrity Tag of pseudo-packet `w` (RFC 9001 §5.8), with its work.
pub fn integrity_tag(w: &[u8], Tracked(rm): Tracked<&mut Room>) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        old(rm).bytes() >= 3 * w@.len() + 32,
        8 <= w@.len() <= 162,
    ensures
        final(rm).bytes() >= old(rm).bytes() - (3 * w@.len() + 32),
        r.0@ == spec_gcm_seal(retry_key(), retry_nonce(), w@, Seq::empty()),
        r.0@.len() == 16,
        r.1@ <= 0x7_0000,
{
    hide(spec_gcm_seal);
    let key: [u8; 16] = [
        0xbe, 0x0c, 0x69, 0x0b, 0x9f, 0x66, 0x57, 0x5a, 0x1d, 0x76, 0x6b, 0x54, 0xe3, 0x68, 0xc8, 0x4e,
    ];
    let nonce: [u8; 12] = [0x46, 0x15, 0x99, 0xd3, 0x5d, 0x63, 0x2b, 0xf2, 0x23, 0x98, 0x25, 0xbb];
    let n = w.len();
    proof {
        assert(key@ =~= retry_key());
        assert(nonce@ =~= retry_nonce());
        assert(w@.take(n as int) =~= w@);
        assert(w@.skip(n as int) =~= Seq::<u8>::empty());
    }
    let (s, Ghost(ws)) = aes128_gcm_seal_sel(key.as_slice(), nonce.as_slice(), w, n - 4, 3, Tracked(rm));
    let mut tag: Vec<u8> = zeros_in(16, Tracked(rm));
    let _ = crypto::bytes::copy_at(&mut tag, 0, vstd::slice::slice_subrange(s.as_slice(), n, s.len()));
    assert(tag@ =~= spec_gcm_seal(retry_key(), retry_nonce(), w@, Seq::empty()));
    (tag, Ghost(ws + 32))
}

/// A client Initial's header fields an admission reads (`initial_of`).
pub struct InitialParts {
    pub dcid: Vec<u8>,
    pub scid: Vec<u8>,
    pub token: Vec<u8>,
}

/// `initial_of`. With the cost of the header's parse, which the caller ticks; it reports the buffers, `d.len()` bytes at most.
pub fn initial_parts(d: &[u8], Tracked(m): Tracked<&mut Meter>) -> (r: (Option<InitialParts>, Ghost<nat>))
    ensures
        final(m).count() <= old(m).count() + d@.len(),
        match r.0 {
            Some(p) => initial_of(d@) == Some((p.dcid@, p.scid@, p.token@)) && p.dcid@.len() <= 20 && p.scid@.len() <= 20
                && p.token@.len() <= d@.len(),
            None => initial_of(d@) is None,
        },
        r.1@ <= crate::header::c_header(d@.len()),
{
    proof {
        crate::protect::lemma_header_bounds(d@);
    }
    let (h, w) = parse_long_header(d, Tracked(m));
    match h {
        Some(Header::Long { ty: LongType::Initial, dcid, scid, token, .. }) => (Some(InitialParts { dcid, scid, token }), w),
        _ => (None, w),
    }
}

/// `tp` for the connection of a client whose Retry token carried the original DCID `od` (`tp_for`).
pub fn retry_params(tp: &TransportParams, od: Vec<u8>) -> (r: TransportParams)
    ensures
        tp_for(r, *tp, Some(od@)),
{
    let mut r = copy_tp(tp);
    r.original_destination_connection_id = Some(od);
    r
}

impl RetryKey {
    /// The key `k`, 32 random bytes drawn at start.
    pub fn new(k: &[u8; 32]) -> (r: Self)
        ensures
            r.wf(),
            r.key() == k@,
    {
        RetryKey { key: *k }
    }

    /// The HMAC a token for `odcid` from `addr` expiring at `e` carries.
    fn mac(&self, e: u64, addr: &[u8], odcid: &[u8]) -> (r: ([u8; 32], Ghost<nat>))
        requires
            addr@.len() <= 32,
            odcid@.len() <= 20,
        ensures
            r.0@ == spec_hmac_sha256(self.key(), retry_mac_input(e, addr@, odcid@)),
            // 3 * (32 + 62) + 1400: the key and an input of at most 8 + 21 + 33 bytes
            r.1@ <= 1682,
    {
        let mut m: Vec<u8> = Vec::with_capacity(10 + odcid.len() + addr.len());
        put_be64(e, &mut m);
        put_lv(odcid, &mut m);
        put_lv(addr, &mut m);
        assert(m@ =~= retry_mac_input(e, addr@, odcid@));
        // the key's one read (bind-retry: where the secret-reach check can take it as a source)
        let k = self.key.as_slice();
        hmac_sha256_work(k, m.as_slice())
    }

    /// `token_check`: what `token` from `addr` is, by one MAC.
    fn check(&self, token: &[u8], addr: &[u8], now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: Token<Vec<u8>>)
        requires
            addr@.len() <= 32,
            old(b).n() >= 2048,
        ensures
            final(b).asked() <= old(b).asked() + m_decide(),
            token_view(r) == token_check(self.key(), token@, addr@, now),
            old(b).n() - final(b).n() <= 2048,
    {
        let n = token.len();
        let (ol, al) = if n >= TOKEN_FIXED && token[8] <= 20 && n >= TOKEN_FIXED + token[8] as usize {
            (token[8] as usize, token[9 + token[8] as usize] as usize)
        } else {
            (0, 33)
        };
        if al > 32 || n != TOKEN_FIXED + ol + al {
            proof {
                lemma_token_malformed(self.key(), token@, addr@, now);
            }
            return Token::NotOurs;
        }
        let e = get_be64(token);
        let o = crate::mem::exact_copy_in(vstd::slice::slice_subrange(token, 9, 9 + ol), Tracked(Budget::room(b, ol as nat)));
        let a = vstd::slice::slice_subrange(token, 10 + ol, 10 + ol + al);
        let h = vstd::slice::slice_subrange(token, 10 + ol + al, n);
        proof {
            assert(o@ =~= token@.subrange(9, 9 + ol));
            assert(h@ =~= token@.skip(10 + ol + al));
            lemma_token_check(self.key(), token@, addr@, now, e, a@, o@, h@);
        }
        proof { Budget::ask(b, 10 + ol as nat + al as nat); }
        let (m, Ghost(w)) = self.mac(e, a, o.as_slice());
        // the HMAC, the copies (its input's 62 bytes and the DCID's 20 at most) and the two compares' 64
        assert(w + 146 <= 2048);
        tick(Tracked(b), 2048);
        if !mac_eq(&m, h) {
            Token::NotOurs
        } else if now < e && same_bytes(a, addr) {
            Token::Valid(o)
        } else {
            Token::Stale
        }
    }
}

impl AdmissionApi for RetryKey {
    closed spec fn key(&self) -> Seq<u8> {
        self.key@
    }

    open spec fn wf(&self) -> bool {
        true
    }

    open spec fn capped() -> bool {
        sized()
    }

    proof fn lemma_capped() {
    }

    proof fn lemma_wf(&self) {
    }

    fn decide(
        &self,
        hs: u64,
        live: u64,
        cap: u64,
        token: &[u8],
        addr: &[u8],
        now: u64,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (Admission, Token<Vec<u8>>)) {
        proof {
            lemma_conn_cost_values();
        }
        let o = self.check(token, addr, now, Tracked(b));
        let a = if live >= cap {
            Admission::Refuse
        } else {
            match &o {
                Token::Stale => Admission::Refuse,
                Token::NotOurs if hs >= 8 => Admission::Retry,
                _ => Admission::New,
            }
        };
        (a, o)
    }

    fn retry(
        &self,
        dcid: &[u8],
        scid: &[u8],
        odcid: &[u8],
        addr: &[u8],
        now: u64,
        out: &mut CapVec<u8>,
        Tracked(b): Tracked<&mut Budget>,
    ) {
        hide(spec_gcm_seal);
        hide(spec_hmac_sha256);
        proof {
            lemma_conn_cost_values();
        }
        let e = now + 10_000_000;
        proof {
            // the MAC's input and the pseudo-packet
            Budget::ask(b, 62);
            Budget::ask(b, 162);
        }
        // the seal's three buffers (the shifted plaintext, the keystream's output, the result) and its tag
        let tracked mut rm;
        proof {
            rm = Budget::room(b, 3 * 162 + 32);
        }
        let (m, Ghost(wm)) = self.mac(e, addr, odcid);
        let w = pseudo_packet(dcid, scid, odcid, addr, e, &m);
        let ghost h = retry_head(dcid@, scid@, retry_token(self.key(), e, addr@, odcid@));
        let (tag, Ghost(ws)) = integrity_tag(w.as_slice(), Tracked(&mut rm));
        // the MAC, the seal, and the copies: the MAC's input (62 bytes at most), `w` (162) and the tag (16); the two into
        // `out` pay their own
        assert(wm + ws + 1024 <= 0x8_0000);
        tick(Tracked(b), 0x8_0000);
        proof {
            assert(w@.skip(1 + odcid@.len() as int) =~= h);
            assert(be64(e).len() == 8);
            lemma_mac_len(self.key(), retry_mac_input(e, addr@, odcid@));
        }
        let _ = out.push_slice_b(vstd::slice::slice_subrange(w.as_slice(), 1 + odcid.len(), w.len()), Tracked(b));
        let _ = out.push_slice_b(tag.as_slice(), Tracked(b));
        assert(out@ =~= old(out)@ + (h + tag@));
        assert(out@ == old(out)@ + rfc_retry_packet(
            dcid@,
            scid@,
            retry_token(self.key(), e, addr@, odcid@),
            odcid@,
        ));
    }
}

} // verus!

// The selftest vectors of mac_eq, a CT root (tools/ct-driver/selftest.txt), against the compiled fn.
#[cfg(test)]
mod mac_eq_test {
    #[test]
    fn mac_eq() {
        let a: [u8; 32] = core::array::from_fn(|i| i as u8);
        let mut b = a;
        assert!(super::mac_eq(&a, &b));
        b[31] ^= 1;
        assert!(!super::mac_eq(&a, &b));
        b = a;
        b[0] ^= 0x80;
        assert!(!super::mac_eq(&a, &b));
    }
}
