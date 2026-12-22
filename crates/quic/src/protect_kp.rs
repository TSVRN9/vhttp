//! P4D-PIPE: the datagram walk with the 1-RTT key phase (RFC 9001 §6, §6.6; `api_spec::p4d_pipe`). The walk is
//! `open_datagram_w`'s with the 1-RTT case through `KeyPhaseApi::open_1rtt`, every failed long-header packet counted
//! in `f`, and no packet opened once the failures across all keys pass the integrity limit (`rx_over`).
#![allow(unused_imports)]
use vstd::prelude::*;
use vstd::slice::slice_subrange;
use wire::varint::VARINT_MAX;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use byteq::list::List;
use crate::aead::*;
use crate::api::p4d::*;
use crate::api_spec::p4d::*;
use crate::api_spec::p4d_pipe::*;
use crate::cid::LOCAL_CID_LEN;
use crate::codes::*;
use crate::conn::*;
use crate::datagram::*;
use crate::frame::{Frame, SpecFrame};
use crate::header::*;
#[cfg(verus_keep_ghost)]
use crate::key_phase::sat_u64;
use crate::key_phase::KeyPhase;
#[cfg(verus_keep_ghost)]
use crate::payload::frames_view;
use crate::payload::PacketKind;
use crate::protect::*;
use crate::protect_b::*;

verus! {

broadcast use byteq::list::lemma_len;

/// `rx_over(kp, f)` from `f` and the key phase's saturated count `kpf` (0 without a key phase).
fn over(f: u64, kpf: u64) -> (r: bool)
    ensures
        r == (f as nat + kpf as nat > integ_limit()),
{
    kpf > 0x10_0000_0000_0000 || f > 0x10_0000_0000_0000 - kpf
}

/// The key phase's saturated failure count, 0 without one.
fn kp_failed(kp: &Option<KeyPhase>) -> (r: u64)
    requires
        opt_kp_wf(*kp),
    ensures
        r as nat == match opt_kp_view(*kp) {
            Some(k) => sat_u64(k.failed) as nat,
            None => 0nat,
        },
{
    match kp {
        Some(x) => x.failed(),
        None => 0,
    }
}

/// `rfc_unprotect_at_kp`'s key-phase case: the 1-RTT packet `pkt` opened through `KeyPhaseApi::open_1rtt`.
fn open_1rtt_kp(
    pkt: &[u8],
    dcid: Vec<u8>,
    scid: Vec<u8>,
    token: Vec<u8>,
    o: usize,
    k: &mut KeyPhase,
    largest: Option<u64>,
    nn: &KeyPair,
    now: u64,
    pto: u64,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: Result<(Option<PlainPacket>, usize), (u64, PlainPacket)>)
    requires
        old(k).wf(),
        1 <= o,
        o + 20 <= pkt.len() <= MAX_UDP_PAYLOAD,
        !pn_exhausted(largest),
        hp_same(old(k).view().next, nn@),
        dcid@.len() <= MAX_CID_LEN,
        scid@.len() <= MAX_CID_LEN,
        old(b).n() >= x_open_datagram(pkt.len() as nat),
    ensures
        r matches Err(e) ==> allowed_open_1rtt_err(
            e.0,
            open_1rtt_err_in(pkt@, o as nat, old(k).view(), largest).0,
            open_1rtt_err_in(pkt@, o as nat, old(k).view(), largest).1,
            open_1rtt_err_in(pkt@, o as nat, old(k).view(), largest).2,
        ),
        final(k).wf(),
        ({
            let s = rfc_open_1rtt(pkt@, o as nat, old(k).view(), largest);
            &&& unprotect_view(r) == match s {
                None => Ok((None, pkt.len() as nat)),
                Some((pn, Err(c), _)) => Err(
                    (
                        c,
                        SpecPlain {
                            kind: PacketKind::OneRtt,
                            dcid: dcid@,
                            scid: scid@,
                            token: token@,
                            pn,
                            frames: Seq::empty(),
                        },
                    ),
                ),
                Some((pn, Ok(fs), _)) => Ok(
                    (
                        Some(
                            SpecPlain {
                                kind: PacketKind::OneRtt,
                                dcid: dcid@,
                                scid: scid@,
                                token: token@,
                                pn,
                                frames: fs,
                            },
                        ),
                        pkt.len() as nat,
                    ),
                ),
            }
            &&& final(k).view() == kp_rx_next(old(k).view(), s, nn@, now, pto)
        }),
        r matches Ok((Some(p), _)) ==> plain_wf(p@),
        r matches Err((c, h)) ==> c <= VARINT_MAX && err_wf(h@),
        old(b).n() - final(b).n() <= x_open_datagram(pkt.len() as nat),
{
    let ghost v = k.view();
    let (res, sel) = k.open_1rtt(pkt, o, largest, nn, now, pto, Tracked(b));
    proof {
        let s = rfc_open_1rtt(pkt@, o as nat, v, largest);
        lemma_kp_rx_next(v, k.view(), s, nn@, now, pto);
        let ks = key_sel(v, kp_bit(pkt@, o as nat, v.cur.rx.hp), kp_pn(pkt@, o as nat, v.cur.rx.hp, largest));
        lemma_open_wf(pkt@, PacketKind::OneRtt, o as nat, sel_keys(v, ks), largest);
    }
    let end = pkt.len();
    match res {
        Ok(None) => Ok((None, end)),
        Ok(Some((pn, frames))) => Ok(
            (Some(PlainPacket { kind: PacketKind::OneRtt, dcid, scid, token, pn, frames }), end),
        ),
        Err((pn, c)) => {
            let frames = List::new();
            assert(frames_view(frames@) =~= Seq::<SpecFrame>::empty());
            Err((c, PlainPacket { kind: PacketKind::OneRtt, dcid, scid, token, pn, frames }))
        },
    }
}

/// `rfc_unprotect_at_kp`: `unprotect_at` with the key phase's 1-RTT case and the failed long-header count.
#[verifier::spinoff_prover]
fn unprotect_at_kp(
    pkt: &[u8],
    kind: PacketKind,
    dcid: Vec<u8>,
    scid: Vec<u8>,
    token: Vec<u8>,
    o: usize,
    keys: &[Option<KeyPair>; 3],
    largest: &[Option<u64>; 3],
    kp: &mut Option<KeyPhase>,
    f: &mut u64,
    nn: &KeyPair,
    now: u64,
    pto: u64,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: Result<(Option<PlainPacket>, usize), (u64, PlainPacket)>)
    requires
        1 <= o <= pkt.len() <= MAX_UDP_PAYLOAD,
        opt_kp_wf(*old(kp)),
        opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, nn@),
        *old(f) < u64::MAX,
        dcid@.len() <= MAX_CID_LEN,
        scid@.len() <= MAX_CID_LEN,
        old(b).n() >= x_open_datagram(pkt.len() as nat),
    ensures
        opt_kp_wf(*final(kp)),
        (unprotect_view(r), opt_kp_view(*final(kp)), *final(f) as nat) == rfc_unprotect_at_kp(
            pkt@,
            kind,
            dcid@,
            scid@,
            token@,
            o as nat,
            keys.deep_view(),
            opt_kp_view(*old(kp)),
            *old(f) as nat,
            largest@,
            nn@,
            now,
            pto,
        ),
        !(kind is OneRtt) ==> *final(kp) == *old(kp),
        *final(f) <= *old(f) + 1,
        r matches Err(e) ==> allowed_open_1rtt_err(
            e.0,
            at_kp_err_in(pkt@, kind, o as nat, keys.deep_view(), opt_kp_view(*old(kp)), largest@).0,
            at_kp_err_in(pkt@, kind, o as nat, keys.deep_view(), opt_kp_view(*old(kp)), largest@).1,
            at_kp_err_in(pkt@, kind, o as nat, keys.deep_view(), opt_kp_view(*old(kp)), largest@).2,
        ),
        r matches Ok((_, n)) ==> n == pkt.len(),
        r matches Ok((Some(p), _)) ==> plain_wf(p@) && pkt.len() >= 21 && (p.kind == kind),
        r matches Err((c, h)) ==> c <= VARINT_MAX && err_wf(h@),
        old(b).n() - final(b).n() <= c_open_byte() * pkt.len() + (if kind is OneRtt { 1nat } else { 0nat }),
{
    hide(rfc_open);
    hide(rfc_open_1rtt);
    proof {
        lemma_at_kp_err(pkt@, kind, dcid@, scid@, token@, o as nat, keys.deep_view(), opt_kp_view(*kp), *f as nat, largest@, nn@, now, pto);
    }
    let si = sidx(kind);
    assert(keys.deep_view()[si as int] == keys@[si as int].deep_view());
    let end = pkt.len();
    let k = match &keys[si] {
        None => return Ok((None, end)),
        Some(pair) => &pair.rx,
    };
    let exhausted = match largest[si] {
        Some(l) => l >= PN_MAX,
        None => false,
    };
    //= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.2
    //# An endpoint MUST discard packets that are not long enough to contain
    //# a complete sample.
    if end < o + 20 || exhausted {
        return Ok((None, end));
    }
    if let PacketKind::OneRtt = kind {
        if let Some(x) = kp {
            return open_1rtt_kp(pkt, dcid, scid, token, o, x, largest[si], nn, now, pto, Tracked(b));
        }
    }
    let opened = open_one(pkt, kind, o, k, largest[si], Tracked(b));
    proof {
        lemma_open_wf(pkt@, kind, o as nat, k@, largest@[si as int]);
    }
    match opened {
        //= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
        //# In addition to counting packets sent, endpoints MUST count the
        //# number of received packets that fail authentication during the
        //# lifetime of a connection.
        None => {
            *f = *f + 1;
            Ok((None, end))
        },
        Some((pn, Err(c))) => {
            let frames = List::new();
            assert(frames_view(frames@) =~= Seq::<SpecFrame>::empty());
            Err((c, PlainPacket { kind, dcid, scid, token, pn, frames }))
        },
        Some((pn, Ok(frames))) => Ok((Some(PlainPacket { kind, dcid, scid, token, pn, frames }), end)),
    }
}

/// `rfc_unprotect_kp`: `unprotect` with the key phase.
#[verifier::spinoff_prover]
fn unprotect_kp(
    b: &[u8],
    keys: &[Option<KeyPair>; 3],
    largest: &[Option<u64>; 3],
    kp: &mut Option<KeyPhase>,
    f: &mut u64,
    nn: &KeyPair,
    now: u64,
    pto: u64,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: Result<(Option<PlainPacket>, usize), (u64, PlainPacket)>)
    requires
        b.len() <= MAX_UDP_PAYLOAD,
        opt_kp_wf(*old(kp)),
        opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, nn@),
        *old(f) < u64::MAX,
        old(bud).n() >= x_open_datagram(b.len() as nat),
    ensures
        opt_kp_wf(*final(kp)),
        (unprotect_view(r), opt_kp_view(*final(kp)), *final(f) as nat) == rfc_unprotect_kp(
            b@,
            keys.deep_view(),
            opt_kp_view(*old(kp)),
            *old(f) as nat,
            largest@,
            nn@,
            now,
            pto,
        ),
        *final(f) <= *old(f) + 1,
        r matches Ok((_, n)) ==> (b.len() > 0 ==> 0 < n <= b.len()),
        r matches Ok((_, n)) ==> (n < b.len() ==> *final(kp) == *old(kp)),
        r matches Ok((Some(p), n)) ==> plain_wf(p@) && (p.kind is OneRtt ==> n == b.len()) && n >= 21,
        r matches Err((c, h)) ==> c <= VARINT_MAX && err_wf(h@),
        old(bud).n() - final(bud).n() <= c_open_byte() * b.len() + 1,
        r matches Err(e) ==> allowed_open_1rtt_err(
            e.0,
            unprotect_kp_err_in(b@, keys.deep_view(), opt_kp_view(*old(kp)), largest@).0,
            unprotect_kp_err_in(b@, keys.deep_view(), opt_kp_view(*old(kp)), largest@).1,
            unprotect_kp_err_in(b@, keys.deep_view(), opt_kp_view(*old(kp)), largest@).2,
        ),
        r matches Ok((_, n)) ==> (n < b.len() ==> old(bud).n() - final(bud).n() <= c_open_byte() * n),
{
    hide(rfc_unprotect_at_kp);
    hide(rfc_header);
    hide(at_kp_err_in);
    hide(unprotect_kp_err_in);
    proof {
        lemma_unprotect_kp_err(b@, keys.deep_view(), opt_kp_view(*kp), *f as nat, largest@, nn@, now, pto);
    }
    proof {
        lemma_header_bounds(b@);
    }
    match parse_header(b, LOCAL_CID_LEN) {
        Some(Header::Long { ty, dcid, scid, token, pn_offset, packet_end }) => {
            let kind = match ty {
                // 0-RTT is always rejected (RFC 9001 §4.6.2): dropped unprocessed.
                LongType::ZeroRtt => return Ok((None, packet_end)),
                LongType::Initial => PacketKind::Initial,
                LongType::Handshake => PacketKind::Handshake,
            };
            let pkt = slice_subrange(b, 0, packet_end);
            assert(pkt@ =~= b@.take(packet_end as int));
            unprotect_at_kp(pkt, kind, dcid, scid, token, pn_offset, keys, largest, kp, f, nn, now, pto, Tracked(bud))
        },
        Some(Header::Short { dcid, pn_offset }) => unprotect_at_kp(
            b,
            PacketKind::OneRtt,
            dcid,
            Vec::new(),
            Vec::new(),
            pn_offset,
            keys,
            largest,
            kp,
            f,
            nn,
            now,
            pto,
            Tracked(bud),
        ),
        _ => Ok((None, b.len())),
    }
}

/// The last 16 bytes of `d` when its first packet did not decrypt (`open_datagram_w`'s).
fn reset_tail_of(d: &[u8], first_dropped: bool) -> (t: Option<[u8; 16]>)
    ensures
        t matches Some(x) ==> x@ == d@.subrange(d.len() - RESET_TOKEN_LEN, d.len() as int),
        t is Some <==> first_dropped && d.len() >= MIN_SHORT_PACKET,
{
    if !first_dropped || d.len() < MIN_SHORT_PACKET {
        return None;
    }
    let s = d.len() - 16;
    let mut t = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            s + 16 == d.len(),
            forall|j: int| 0 <= j < i ==> t@[j] == d@[s + j],
        decreases 16 - i,
    {
        t[i] = d[s + i];
        i += 1;
    }
    assert(t@ =~= d@.subrange(s as int, d.len() as int));
    Some(t)
}

/// `open_datagram_b` with the key phase (`rfc_open_datagram_kp`): the walk stops before any packet once the failures
/// across all keys pass the integrity limit (RFC 9001 §6.6); a datagram's opening costs `x_open_datagram` as today's
/// (the 1-RTT packet ends the datagram, so `open_1rtt`'s allowance is the rest's bytes).
#[verifier::spinoff_prover]
pub fn open_datagram_kp_b(
    d: &[u8],
    keys: &[Option<KeyPair>; 3],
    kp: &mut Option<KeyPhase>,
    f: &mut u64,
    largest: &[Option<u64>; 3],
    nn: &KeyPair,
    now: u64,
    pto: u64,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: Rx)
    requires
        opt_kp_wf(*old(kp)),
        opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, nn@),
        old(bud).n() >= x_open_datagram(d@.len()),
    ensures
        opt_kp_wf(*final(kp)),
        (r@, opt_kp_view(*final(kp)), *final(f) as nat) == rfc_open_datagram_kp(
            d@,
            keys.deep_view(),
            opt_kp_view(*old(kp)),
            *old(f) as nat,
            largest@,
            nn@,
            now,
            pto,
        ),
        forall|i: int| 0 <= i < r.packets.len() ==> plain_wf(#[trigger] r.packets@[i]@),
        r.error matches Some((c, h)) ==> c <= VARINT_MAX && err_wf(h@),
        forall|i: int|
            0 <= i < r.packets.len() && (#[trigger] r.packets@[i]).kind is OneRtt ==> i == r.packets.len() - 1,
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()),
{
    hide(rfc_unprotect_kp);
    let ghost kd = keys.deep_view();
    let ghost lv = largest@;
    let ghost kv0 = opt_kp_view(*kp);
    let ghost f0 = *f as nat;
    let ghost n0 = bud.n();
    if d.len() > MAX_UDP_PAYLOAD {
        let r = Rx { packets: List::new(), error: None, reset_tail: None };
        assert(r@.packets =~= Seq::<SpecPlain>::empty());
        return r;
    }
    let kpf = kp_failed(kp);
    let ghost k0 = *kp;
    let mut packets: List<PlainPacket> = List::with_capacity(3);
    let mut first_dropped = false;
    let mut off: usize = 0;
    assert(d@.skip(0) =~= d@);
    proof {
        let w = open_from_kp(d@, 0, kd, kv0, f0, lv, nn@, now, pto);
        assert(plains_view(packets@) + w.0 =~= w.0);
    }
    while off < d.len() && !over(*f, kpf)
        invariant
            off <= d.len() <= MAX_UDP_PAYLOAD,
            21 * packets@.len() <= off,
            kd == keys.deep_view(),
            lv == largest@,
            d@.skip(0) == d@,
            opt_kp_wf(*kp),
            kv0 matches Some(k) ==> hp_same(k.next, nn@),
            off < d.len() ==> *kp == k0,
            k0 == *old(kp),
            kv0 == opt_kp_view(k0),
            kpf as nat == match kv0 {
                Some(k) => sat_u64(k.failed) as nat,
                None => 0nat,
            },
            open_from_kp(d@, 0, kd, kv0, f0, lv, nn@, now, pto) == (
                plains_view(packets@) + open_from_kp(d@, off as nat, kd, opt_kp_view(*kp), *f as nat, lv, nn@, now, pto).0,
                open_from_kp(d@, off as nat, kd, opt_kp_view(*kp), *f as nat, lv, nn@, now, pto).1,
                open_from_kp(d@, off as nat, kd, opt_kp_view(*kp), *f as nat, lv, nn@, now, pto).2,
                open_from_kp(d@, off as nat, kd, opt_kp_view(*kp), *f as nat, lv, nn@, now, pto).3,
            ),
            off == 0 ==> !first_dropped && packets@.len() == 0 && *f as nat == f0,
            off > 0 ==> !rx_over(kv0, f0) && first_dropped == (rfc_unprotect_kp(
                d@,
                kd,
                kv0,
                f0,
                lv,
                nn@,
                now,
                pto,
            ).0 matches Ok((None, _))),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            forall|i: int|
                0 <= i < packets@.len() && (#[trigger] packets@[i]).kind is OneRtt ==> i == packets@.len() - 1
                    && off == d.len(),
            n0 >= x_open_datagram(d@.len()),
            n0 == old(bud).n(),
            f0 == *old(f) as nat,
            off < d.len() ==> n0 - bud.n() <= c_open_byte() * off,
            n0 - bud.n() <= c_open_byte() * off + 1,
        decreases d.len() - off,
    {
        proof {
            lemma_rx_over_sat(kv0, *f as nat, kpf);
        }
        let rest = slice_subrange(d, off, d.len());
        assert(rest@ =~= d@.skip(off as int));
        let ghost acc = plains_view(packets@);
        let ghost before = off;
        let ghost prev = packets@;
        let ghost kb = opt_kp_view(*kp);
        let ghost fb = *f as nat;
        let ghost kpe = *kp;
        let ghost nb = bud.n();
        proof {
            assert(n0 - bud.n() <= c_open_byte() * off);
            assert(bud.n() >= x_open_datagram(rest@.len())) by (nonlinear_arith)
                requires
                    n0 >= c_open_byte() * d@.len() + 1,
                    n0 - bud.n() <= c_open_byte() * off,
                    rest@.len() == d@.len() - off,
                    x_open_datagram(rest@.len()) == c_open_byte() * rest@.len() + 1;
        }
        let res = unprotect_kp(rest, keys, largest, kp, f, nn, now, pto, Tracked(bud));
        match res {
            Err((c, h)) => {
                let reset_tail = reset_tail_of(d, first_dropped);
                let r = Rx { packets, error: Some((c, h)), reset_tail };
                proof {
                    let w = rfc_open_datagram_kp(d@, kd, kv0, f0, lv, nn@, now, pto);
                    assert(r@.packets =~= w.0.packets);
                    assert(r@.error == w.0.error);
                    assert(r@.reset_tail == w.0.reset_tail);
                    assert(opt_kp_view(*kp) == w.1);
                    assert(*f as nat == w.2);
                    assert(c_open_byte() * off + c_open_byte() * rest@.len() == c_open_byte() * d@.len());
                    assert(n0 - bud.n() <= c_open_byte() * d@.len() + 1);
                }
                return r;
            },
            Ok((p, n)) => {
                if off == 0 && p.is_none() {
                    first_dropped = true;
                }
                match p {
                    Some(q) => {
                        packets.push(q);
                        proof {
                            assert(packets@ =~= prev.push(q));
                            assert(plains_view(packets@) =~= acc.push(q@));
                            assert forall|i: int| 0 <= i < packets@.len() implies plain_wf(
                                #[trigger] packets@[i]@,
                            ) by {
                                if i < packets@.len() - 1 {
                                    assert(packets@[i] == prev[i]);
                                }
                            }
                        }
                    },
                    None => {},
                }
                assert(n < rest@.len() ==> *kp == kpe);
                assert(off + n < d.len() ==> *kp == k0);
                off = off + n;
                proof {
                    let r = open_from_kp(d@, off as nat, kd, opt_kp_view(*kp), *f as nat, lv, nn@, now, pto);
                    let r0 = open_from_kp(d@, before as nat, kd, kb, fb, lv, nn@, now, pto);
                    assert(r0.1 == r.1 && r0.2 == r.2 && r0.3 == r.3);
                    assert(plains_view(packets@) + r.0 =~= acc + r0.0);
                }
            },
        }
    }
    let reset_tail = reset_tail_of(d, first_dropped);
    let r = Rx { packets, error: None, reset_tail };
    proof {
        lemma_rx_over_sat(kv0, *f as nat, kpf);
        assert(r@.packets =~= rfc_open_datagram_kp(d@, kd, kv0, f0, lv, nn@, now, pto).0.packets);
        assert(r@.error == rfc_open_datagram_kp(d@, kd, kv0, f0, lv, nn@, now, pto).0.error);
        assert(r@.reset_tail == rfc_open_datagram_kp(d@, kd, kv0, f0, lv, nn@, now, pto).0.reset_tail);
        assert(opt_kp_view(*kp) == rfc_open_datagram_kp(d@, kd, kv0, f0, lv, nn@, now, pto).1);
        assert(*f as nat == rfc_open_datagram_kp(d@, kd, kv0, f0, lv, nn@, now, pto).2);
    }
    r
}

/// `over`'s reading of `rx_over`: the saturated count decides the comparison.
proof fn lemma_rx_over_sat(kv: Option<SpecKeyPhase>, f: nat, kpf: u64)
    requires
        kpf as nat == match kv {
            Some(k) => sat_u64(k.failed) as nat,
            None => 0nat,
        },
    ensures
        (f + kpf as nat > integ_limit()) == rx_over(kv, f),
{
}

// ---- transmit: the seal ---------------------------------------------------------------------------------------------

/// `count_1rtt` of the datagram's packets, a unit per packet.
fn count_1rtt_b(d: &OutDatagram, Tracked(bud): Tracked<&mut Budget>) -> (r: u64)
    requires
        old(bud).n() >= d@.packets.len(),
    ensures
        r as nat == count_1rtt(d@.packets),
        old(bud).n() - final(bud).n() == d@.packets.len(),
{
    let ghost ps = d@.packets;
    let ghost n0 = bud.n();
    assert(ps.take(0) =~= Seq::<SpecOutPacket>::empty());
    let mut c: u64 = 0;
    let mut i: usize = 0;
    while i < d.packets.len()
        invariant
            i <= d.packets.len() == ps.len(),
            ps == d@.packets,
            c <= i,
            c as nat == count_1rtt(ps.take(i as int)),
            n0 >= ps.len(),
            bud.n() + i == n0,
        decreases d.packets.len() - i,
    {
        proof {
            lemma_count_1rtt_step(ps, i as int);
        }
        let p = &d.packets[i];
        assert(ps[i as int] == p@);
        match p.kind {
            PacketKind::OneRtt => {
                c = c + 1;
            },
            _ => {},
        }
        tick(Tracked(bud), 1);
        i += 1;
    }
    assert(ps.take(ps.len() as int) =~= ps);
    c
}

/// A sealed 1-RTT packet's cost (`can_seal` and `seal_1rtt`) and a long-header packet's within the packet's share of
/// the seal's budget, with the scan's and count's 2 units and the step's own.
proof fn lemma_pkt_cost(p: SpecOutPacket)
    ensures
        p.kind is OneRtt ==> crate::api::cost::x_conn(0) + c_protect_pkt() + c_protect_byte() * plaintext_len(p) + 3
            <= c_protect_byte() * out_packet_len(p) + c_dgram_pkt(),
        c_protect_pkt() + 3 <= c_dgram_pkt(),
{
    crate::api::cost::lemma_conn_cost_values();
}

/// What packet `p`, its space's keys `kp`, adds to the datagram under key phase `k`, and the key phase after it
/// (`protect_keyed_kp`'s step).
spec fn sealed_kp(p: SpecOutPacket, kp: Option<SpecKeyPair>, k: SpecKeyPhase) -> (Seq<u8>, SpecKeyPhase) {
    match kp {
        None => (Seq::empty(), k),
        Some(kp) => if p.kind is OneRtt {
            if k.sent + 1 < conf_limit() {
                (rfc_protect_kp(p, k.cur.tx, k.phase), kp_tx_next(k, p))
            } else {
                (Seq::empty(), k)
            }
        } else {
            (rfc_protect(p, kp.tx), k)
        },
    }
}

proof fn lemma_keyed_kp_step(ps: Seq<SpecOutPacket>, kd: Seq<Option<SpecKeyPair>>, k0: SpecKeyPhase, i: int)
    requires
        0 <= i < ps.len(),
    ensures
        ({
            let r = protect_keyed_kp(ps.take(i), kd, k0);
            let n = sealed_kp(ps[i], kd[space_idx(ps[i].kind)], r.1);
            protect_keyed_kp(ps.take(i + 1), kd, k0) == (r.0 + n.0, n.1)
        }),
{
    hide(rfc_protect);
    hide(rfc_protect_kp);
    hide(kp_tx_next);
    assert(ps.take(i + 1).drop_last() =~= ps.take(i));
    let r = protect_keyed_kp(ps.take(i), kd, k0);
    assert(r.0 + Seq::<u8>::empty() =~= r.0);
}

/// One packet of the seal: protected with its space's keys, a 1-RTT one under the current keys and Key Phase bit while
/// one more stays under the confidentiality limit; nothing when its space has no keys.
#[verifier::spinoff_prover]
fn seal_pkt(p: &OutPacket, kp: &Option<KeyPair>, k: &mut KeyPhase, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        protect_ok(p@),
        out_packet_len(p@) <= MAX_DATAGRAM,
        old(k).wf(),
        old(out).wf(),
        old(out)@.len() + out_packet_len(p@) <= old(out).cap(),
        old(bud).n() >= c_protect_byte() * out_packet_len(p@) + c_dgram_pkt() - 2,
    ensures
        final(k).wf(),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + sealed_kp(p@, kp.deep_view(), old(k).view()).0,
        final(k).view() == sealed_kp(p@, kp.deep_view(), old(k).view()).1,
        old(bud).n() - final(bud).n() <= c_protect_byte() * out_packet_len(p@) + c_dgram_pkt() - 2,
{
    hide(rfc_protect);
    hide(rfc_protect_kp);
    let ghost kv = k.view();
    let ghost o0 = out@;
    proof {
        lemma_pkt_cost(p@);
        crate::api::cost::lemma_conn_cost_values();
        assert(o0 + Seq::<u8>::empty() =~= o0);
    }
    tick(Tracked(bud), 1);
    if let Some(kp) = kp {
        match p.kind {
            PacketKind::OneRtt => {
                if k.can_seal(Tracked(bud)) {
                    k.seal_1rtt(p, out, Tracked(bud));
                    proof {
                        lemma_kp_tx_next(kv, k.view(), p@);
                    }
                }
            },
            _ => {
                protect_c(p, &kp.tx, out, Tracked(bud));
            },
        }
    }
}

/// Pass 2 of the seal (`protect_kept_c` with the key phase): each keyed packet protected in order, a 1-RTT one under
/// the current keys and Key Phase bit while one more stays under the confidentiality limit (`KeyPhaseApi::can_seal`).
/// At most `c_protect_byte()` per byte and `c_dgram_pkt() - 2` a packet (the scan and count take the other 2).
#[verifier::spinoff_prover]
fn protect_kept_kp_c(
    d: &OutDatagram,
    keys: &[Option<KeyPair>; 3],
    k: &mut KeyPhase,
    out: &mut CapVec<u8>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
        out_datagram_len(d@) <= MAX_DATAGRAM,
        old(k).wf(),
        old(out).wf(),
        old(out)@.len() + out_datagram_len(d@) <= old(out).cap(),
        old(bud).n() >= c_protect_byte() * out_datagram_len(d@) + (c_dgram_pkt() - 2) * d@.packets.len(),
    ensures
        final(k).wf(),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + protect_keyed_kp(d@.packets, keys.deep_view(), old(k).view()).0,
        final(k).view() == protect_keyed_kp(d@.packets, keys.deep_view(), old(k).view()).1,
        final(out)@.len() <= old(out)@.len() + out_datagram_len(d@),
        old(bud).n() - final(bud).n() <= c_protect_byte() * out_datagram_len(d@) + (c_dgram_pkt() - 2)
            * d@.packets.len(),
{
    hide(rfc_protect);
    hide(rfc_protect_kp);
    hide(protect_ok);
    hide(packets_len);
    hide(sealed_kp);
    hide(protect_keyed_kp);
    let ghost kd = keys.deep_view();
    let ghost ps = d@.packets;
    let ghost start = out@;
    let ghost cap = out.cap();
    let ghost n0 = bud.n();
    let ghost k0 = k.view();
    proof {
        crate::api::cost::lemma_conn_cost_values();
    }
    assert(ps.take(0) =~= Seq::<SpecOutPacket>::empty());
    assert(protect_keyed_kp(ps.take(0), kd, k0) == (Seq::<u8>::empty(), k0)) by {
        reveal(protect_keyed_kp);
    }
    let mut i: usize = 0;
    while i < d.packets.len()
        invariant
            i <= d.packets.len() == ps.len(),
            ps == d@.packets,
            kd == keys.deep_view(),
            forall|j: int| 0 <= j < ps.len() ==> protect_ok(#[trigger] ps[j]),
            k.wf(),
            k.view() == protect_keyed_kp(ps.take(i as int), kd, k0).1,
            out.wf(),
            out.cap() == cap,
            start.len() + packets_len(ps) <= cap,
            out@ == start + protect_keyed_kp(ps.take(i as int), kd, k0).0,
            packets_len(ps) <= MAX_DATAGRAM,
            crate::api::cost::c_conn_call() == 0x1_0000,
            n0 >= c_protect_byte() * packets_len(ps) + (c_dgram_pkt() - 2) * ps.len(),
            n0 - bud.n() <= c_protect_byte() * packets_len(ps.take(i as int)) + (c_dgram_pkt() - 2) * i,
        decreases d.packets.len() - i,
    {
        let p = &d.packets[i];
        assert(ps[i as int] == p@);
        let si = sidx(p.kind);
        assert(kd[si as int] == keys@[si as int].deep_view());
        proof {
            lemma_kept_step(ps, kd, i as int);
            lemma_keyed_kp_le(ps.take(i as int), kd, k0);
        }
        let ghost kv = k.view();
        let ghost s0 = bud.n();
        proof {
            lemma_kept_budget(
                n0 as int,
                n0 - s0,
                packets_len(ps) as int,
                packets_len(ps.take(i as int)) as int,
                out_packet_len(p@) as int,
                ps.len() as int,
                i as int,
                c_dgram_pkt() - 2,
            );
        }
        seal_pkt(p, &keys[si], k, out, Tracked(bud));
        proof {
            lemma_keyed_kp_step(ps, kd, k0, i as int);
        }
        i += 1;
        assert(out@ =~= start + protect_keyed_kp(ps.take(i as int), kd, k0).0);
    }
    assert(ps.take(ps.len() as int) =~= ps);
    proof {
        lemma_keyed_kp_le(ps, kd, k0);
    }
}

/// `x_protect_datagram` as the seal spends it: the pass over the packets, then the scan's and the count's unit each.
proof fn lemma_dgram_split(d: SpecOutDatagram)
    ensures
        x_protect_datagram(d) == c_protect_byte() * out_datagram_len(d) + (c_dgram_pkt() - 2) * d.packets.len() + 2
            * d.packets.len() + 1,
        0 <= c_protect_byte() * out_datagram_len(d),
        0 <= (c_dgram_pkt() - 2) * d.packets.len(),
{
    let np = d.packets.len();
    assert((c_dgram_pkt() - 2) * np + 2 * np == c_dgram_pkt() * np && 0 <= (c_dgram_pkt() - 2) * np)
        by (nonlinear_arith);
}

/// The seal under a key phase `k`: today's Decision 4, the whole-datagram test reading the key phase's count.
#[verifier::spinoff_prover]
fn protect_some_kp(
    d: &OutDatagram,
    keys: &[Option<KeyPair>; 3],
    k: &mut KeyPhase,
    out: &mut CapVec<u8>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
        out_datagram_len(d@) <= MAX_DATAGRAM,
        old(out).wf(),
        old(out)@.len() + out_datagram_len(d@) <= old(out).cap(),
        old(k).wf(),
        old(bud).n() >= x_protect_datagram(d@),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + rfc_protect_datagram_kp(d@, keys.deep_view(), Some(old(k).view())).0,
        Some(final(k).view()) == rfc_protect_datagram_kp(d@, keys.deep_view(), Some(old(k).view())).1,
        final(k).wf(),
        final(out)@.len() <= old(out)@.len() + out_datagram_len(d@),
        old(bud).n() - final(bud).n() <= x_protect_datagram(d@),
{
    hide(protect_keyed_kp);
    hide(has_eliciting_initial);
    hide(all_keyed);
    hide(count_1rtt);
    hide(protect_ok);
    hide(packets_len);
    hide(x_protect_datagram);
    let ghost kd = keys.deep_view();
    proof {
        lemma_dgram_split(d@);
    }
    let (all, elic) = scan_b(d, keys, Tracked(bud));
    let c = count_1rtt_b(d, Tracked(bud));
    let s = k.sent();
    assert(kd[0] == keys@[0].deep_view());
    if elic && keys[0].is_some() && !(all && c < 0x80_0000 && s < 0x80_0000 - c) {
        assert(rfc_protect_datagram_kp(d@, kd, Some(k.view())).0 =~= Seq::<u8>::empty());
        assert(out@ =~= old(out)@ + rfc_protect_datagram_kp(d@, kd, Some(k.view())).0);
        return;
    }
    protect_kept_kp_c(d, keys, k, out, Tracked(bud));
}

/// `protect_datagram_b` with the key phase (`rfc_protect_datagram_kp`): today's seal with none; with one, a keyed
/// 1-RTT packet goes out under the current keys and Key Phase bit and steps it (`kp_tx_next`), only while one more
/// packet stays under the confidentiality limit (RFC 9001 §6.6).
pub fn protect_datagram_kp_b(
    d: &OutDatagram,
    keys: &[Option<KeyPair>; 3],
    kp: &mut Option<KeyPhase>,
    out: &mut CapVec<u8>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
        out_datagram_len(d@) <= MAX_DATAGRAM,
        old(out).wf(),
        old(out)@.len() + out_datagram_len(d@) <= old(out).cap(),
        opt_kp_wf(*old(kp)),
        old(bud).n() >= x_protect_datagram(d@),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + rfc_protect_datagram_kp(d@, keys.deep_view(), opt_kp_view(*old(kp))).0,
        opt_kp_view(*final(kp)) == rfc_protect_datagram_kp(d@, keys.deep_view(), opt_kp_view(*old(kp))).1,
        opt_kp_wf(*final(kp)),
        final(out)@.len() <= old(out)@.len() + out_datagram_len(d@),
        old(bud).n() - final(bud).n() <= x_protect_datagram(d@),
{
    hide(rfc_protect_datagram_kp);
    if let Some(k) = kp {
        protect_some_kp(d, keys, k, out, Tracked(bud));
    } else {
        protect_datagram_b(d, keys, out, Tracked(bud));
        proof {
            lemma_protect_kp_none(d@, keys.deep_view());
        }
    }
}

} // verus!
