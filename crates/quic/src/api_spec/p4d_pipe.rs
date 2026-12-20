//! P4D-IF3, Phase 4d's pipeline seam (spec only): the datagram walk and the datagram protection with the 1-RTT key
//! phase threaded through them (RFC 9001 §6), and the h3-glue relations `QuicServerG` composes. Before the key phase
//! is installed (`kp` None) every relation here is today's (`rfc_open_datagram`, `rfc_protect_datagram`,
//! `pipe_receive_step`, `refeed_step`) but for the authentication-failure count (`lemma_*_none`, fill P4D-PIPE).
//! RFC 9001 §6.6's integrity count runs across all keys: long-header failures (and any 1-RTT failure before the key
//! phase exists) count in `f`, 1-RTT failures under the key phase in `kp.failed` (`KeyPhaseApi::open_1rtt`); once
//! the total passes the integrity limit, the walk opens nothing more (§6.6: "not process any more packets").
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_step::*;
use super::conn_view::SpecConn;
#[allow(unused_imports)]
use super::conn_vocab::*;
use super::h3s_compose::*;
use super::h3s_view::SpecH3Server;
use super::p4d::*;
use super::pipe_step::*;
use crate::aead::{SpecKeyPair, SpecKeys, MAX_UDP_PAYLOAD};
use crate::cid::LOCAL_CID_LEN;
use crate::codes::*;
use crate::conn::*;
use crate::datagram::*;
use crate::frame::SpecFrame;
use crate::header::*;
use crate::payload::PacketKind;
use crate::pipeline::*;
use crate::protect::*;

verus! {

// ---- the key state's steps, as functions ----------------------------------------------------------------------------

/// `kp_rx_step`'s new state (it is a function of its other arguments; fill P4D-PIPE proves `lemma_kp_rx_next`:
/// `kp_rx_step(old, new, ..) <==> new == kp_rx_next(old, ..)`).
pub open spec fn kp_rx_next(
    old: SpecKeyPhase,
    r: Option<(u64, Result<Seq<SpecFrame>, u64>, KeySel)>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
) -> SpecKeyPhase {
    match r {
        None => SpecKeyPhase { failed: old.failed + 1, ..old },
        Some((pn, res, sel)) => match sel {
            KeySel::Cur => SpecKeyPhase {
                first_rx: Some(
                    match old.first_rx {
                        Some(f) => if pn < f {
                            pn
                        } else {
                            f
                        },
                        None => pn,
                    },
                ),
                ..old
            },
            KeySel::Prev => old,
            KeySel::Next => if old.unacked_update is Some {
                old
            } else {
                SpecKeyPhase { first_rx: Some(pn), unacked_update: Some(pn), ..rotated(old, nn, now, pto) }
            },
        },
    }
}

/// `kp_tx_step`'s new state (`lemma_kp_tx_next`, fill P4D-PIPE).
pub open spec fn kp_tx_next(old: SpecKeyPhase, p: SpecOutPacket) -> SpecKeyPhase {
    SpecKeyPhase {
        sent: old.sent + 1,
        first_tx: Some(
            match old.first_tx {
                Some(f) => f,
                None => p.pn,
            },
        ),
        unacked_update: match old.unacked_update {
            Some(t) => if acks_through(p.frames, t) {
                None
            } else {
                Some(t)
            },
            None => None,
        },
        ..old
    }
}

// ---- receive -------------------------------------------------------------------------------------------------------

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# In addition to counting packets sent, endpoints MUST count the number
//# of received packets that fail authentication during the lifetime of a
//# connection.
/// The received packets that failed authentication, all keys, the connection's lifetime: `f` (the walk's count) and
/// the key phase's.
pub open spec fn rx_failed(kp: Option<SpecKeyPhase>, f: nat) -> nat {
    f  // rfc-quantity: f: RFC 9001 §6.6's "received packets that fail authentication", the long-header (and pre-key-phase) ones, counted by the walk
     + match kp {  // rfc-quantity: kp: RFC 9001 §6.6's "across all keys": the 1-RTT key phase's own count joins
        Some(k) => k.failed,  // rfc-quantity: k.failed: RFC 9001 §6.6's failed 1-RTT packets, SpecKeyPhase::failed (KeyPhaseApi::open_1rtt counts them)
        None => 0nat,
    }
}

/// Past the integrity limit (§6.6): nothing more is opened.
pub open spec fn rx_over(kp: Option<SpecKeyPhase>, f: nat) -> bool {
    rx_failed(kp, f) > integ_limit()
}

/// `rfc_unprotect_at` with the key phase: a 1-RTT packet, once the key phase exists, is opened by `rfc_open_1rtt` and
/// steps the key phase (`kp_rx_next`); any other failed open counts in `f`. The result: the packet's
/// (`rfc_unprotect_at`'s shape), the key phase and the count after it.
pub open spec fn rfc_unprotect_at_kp(
    pkt: Seq<u8>,
    kind: PacketKind,
    dcid: Seq<u8>,
    scid: Seq<u8>,
    token: Seq<u8>,
    o: nat,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
) -> (Result<(Option<SpecPlain>, nat), (u64, SpecPlain)>, Option<SpecKeyPhase>, nat) {
    let end = pkt.len();
    let si = space_idx(kind);
    match keys[si] {
        None => (Ok((None, end)), kp, f),
        Some(k) => if end < o + 20 || pn_exhausted(largest[si]) {
            (Ok((None, end)), kp, f)
        } else if kind is OneRtt && kp is Some {
            let r = rfc_open_1rtt(pkt, o, kp->Some_0, largest[si]);
            (
                match r {
                    None => Ok((None, end)),
                    Some((pn, Err(c), _)) => Err(
                        (c, SpecPlain { kind, dcid, scid, token, pn, frames: Seq::empty() }),
                    ),
                    Some((pn, Ok(fs), _)) => Ok(
                        (Some(SpecPlain { kind, dcid, scid, token, pn, frames: fs }), end),
                    ),
                },
                Some(kp_rx_next(kp->Some_0, r, nn, now, pto)),
                f,
            )
        } else {
            match rfc_open(pkt, kind, o, k.rx, largest[si]) {
                None => (Ok((None, end)), kp, f + 1),
                Some((pn, Err(c))) => (
                    Err((c, SpecPlain { kind, dcid, scid, token, pn, frames: Seq::empty() })),
                    kp,
                    f,
                ),
                Some((pn, Ok(fs))) => (
                    Ok((Some(SpecPlain { kind, dcid, scid, token, pn, frames: fs }), end)),
                    kp,
                    f,
                ),
            }
        },
    }
}

/// `rfc_unprotect` with the key phase (same header walk; `rfc_unprotect_at_kp` per packet).
pub open spec fn rfc_unprotect_kp(
    b: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
) -> (Result<(Option<SpecPlain>, nat), (u64, SpecPlain)>, Option<SpecKeyPhase>, nat) {
    if b.len() > MAX_UDP_PAYLOAD {
        (Ok((None, b.len())), kp, f)
    } else {
        match rfc_header(b, LOCAL_CID_LEN as nat) {
            Some(SpecHeader::Long { ty, dcid, scid, token, pn_offset, packet_end }) => if ty is ZeroRtt {
                (Ok((None, packet_end)), kp, f)
            } else {
                rfc_unprotect_at_kp(
                    b.take(packet_end as int),
                    if ty is Initial {
                        PacketKind::Initial
                    } else {
                        PacketKind::Handshake
                    },
                    dcid,
                    scid,
                    token,
                    pn_offset,
                    keys,
                    kp,
                    f,
                    largest,
                    nn,
                    now,
                    pto,
                )
            },
            Some(SpecHeader::Short { dcid, pn_offset }) => rfc_unprotect_at_kp(
                b,
                PacketKind::OneRtt,
                dcid,
                Seq::empty(),
                Seq::empty(),
                pn_offset,
                keys,
                kp,
                f,
                largest,
                nn,
                now,
                pto,
            ),
            _ => (Ok((None, b.len())), kp, f),
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If the total number of received packets that fail
//# authentication within the connection, across all keys, exceeds the
//# integrity limit for the selected AEAD, the endpoint MUST immediately
//# close the connection with a connection error of type
//# AEAD_LIMIT_REACHED and not process any more packets.
/// `open_from` with the key phase: the packets of `d` from `off`, the first error, and the key phase and count after
/// the walk. Past the integrity limit the walk stops: no packet after the one that passed it is opened.
pub open spec fn open_from_kp(
    d: Seq<u8>,
    off: nat,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
) -> (Seq<SpecPlain>, Option<(u64, SpecPlain)>, Option<SpecKeyPhase>, nat)
    decreases d.len() - off,
{
    if off >= d.len() || rx_over(kp, f) {
        (Seq::empty(), None, kp, f)
    } else {
        let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
        match u.0 {
            Err(e) => (Seq::empty(), Some(e), u.1, u.2),
            Ok((p, n)) => if n == 0 || off + n > d.len() {
                (Seq::empty(), None, u.1, u.2)
            } else {
                let r = open_from_kp(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
                (
                    match p {
                        Some(q) => seq![q] + r.0,
                        None => r.0,
                    },
                    r.1,
                    r.2,
                    r.3,
                )
            },
        }
    }
}

/// `rfc_open_datagram` with the key phase: the opened datagram, then the key phase and count after it. The reset tail
/// is today's (the first packet a drop), read off the walk's first step; past the integrity limit nothing is opened,
/// so no tail either.
pub open spec fn rfc_open_datagram_kp(
    d: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
) -> (SpecRx, Option<SpecKeyPhase>, nat) {
    if d.len() > MAX_UDP_PAYLOAD {
        (SpecRx { packets: Seq::empty(), error: None, reset_tail: None }, kp, f)
    } else {
        let r = open_from_kp(d, 0, keys, kp, f, largest, nn, now, pto);
        (
            SpecRx {
                packets: r.0,
                error: r.1,
                reset_tail: if !rx_over(kp, f) && d.len() >= MIN_SHORT_PACKET && rfc_unprotect_kp(
                    d,
                    keys,
                    kp,
                    f,
                    largest,
                    nn,
                    now,
                    pto,
                ).0 matches Ok((None, _)) {
                    Some(d.subrange(d.len() - RESET_TOKEN_LEN, d.len() as int))
                } else {
                    None
                },
            },
            r.2,
            r.3,
        )
    }
}

/// `rx_of` with the key phase: the connection's gate (RFC 9001 §5.7), largest packet numbers and PTO (the previous
/// keys' 3 PTO, §6.5).
pub open spec fn rx_of_kp(
    c: SpecConn,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    nn: SpecKeyPair,
    d: Seq<u8>,
    now: u64,
) -> (SpecRx, Option<SpecKeyPhase>, nat) {
    rfc_open_datagram_kp(d, rx_keys(keys, c.v_live(PacketKind::OneRtt)), kp, f, largest3(c), nn, now, c.v_pto_spec())
}

/// The accepting datagram's authentication failures (Initial keys only, nothing received before; RFC 9001 §6.6
/// counts them: they are the connection's).
pub open spec fn accept_failed(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>) -> nat {
    rfc_open_datagram_kp(d, rx_keys(keys, false), None, 0, seq![None, None, None], keys[0]->Some_0, 0, 0).2
}

/// `pipe_receive_step` on an opened datagram `rx` (its body with `rx_of` factored out; fill P4D-PIPE proves
/// `pipe_receive_step(c0, keys, ..) <==> pipe_receive_rx(c0, rx_of(c0, keys, d), ..)`).
pub open spec fn pipe_receive_rx(
    c0: SpecConn,
    rx: SpecRx,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    c2: SpecConn,
) -> bool {
    d.len() <= usize::MAX && exists|c1: SpecConn| #[trigger] pipe_mid(c0, rx, d, path, now, rand, c1, c2)
}

/// `refeed_step` with the key phase: the 1-RTT packet opened under it (the key phase steps on every 1-RTT packet
/// opened, as in quinn's `decrypt_packet`, before §12.2's DCID check).
pub open spec fn refeed_kp_step(
    c: SpecConn,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    nn: SpecKeyPair,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    n: SpecConn,
    kp1: Option<SpecKeyPhase>,
    f1: nat,
) -> bool {
    if !c.v_live(PacketKind::OneRtt) || !(c.v_phase_spec() is Open) {
        n == c && kp1 == kp && f1 == f
    } else {
        match rfc_header(d, LOCAL_CID_LEN as nat) {
            None => n == c && kp1 == kp && f1 == f,
            Some(h) => {
                let o = rx_of_kp(c, seq![None, None, keys[2]], kp, f, nn, d, now);
                &&& kp1 == o.1
                &&& f1 == o.2
                &&& if all_to_spec(o.0, header_dcid(h)) {
                    conn_step_on_datagram(c, n, path, 0, o.0.packets, o.0.error, now, rand)
                } else {
                    n == c
                }
            },
        }
    }
}

/// `h3s_step_receive` with the key phase (`H3sKpApi::receive_kp`).
#[verifier::opaque]
pub open spec fn h3s_step_receive_kp(
    old: SpecH3Server,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    nn: SpecKeyPair,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    new: SpecH3Server,
    kp1: Option<SpecKeyPhase>,
    f1: nat,
) -> bool {
    let o = rx_of_kp(old.conn, keys, kp, f, nn, d, now);
    &&& pipe_receive_rx(old.conn, o.0, d, path, now, rand, new.conn)
    &&& h3s_conn_only(old, new)
    &&& kp1 == o.1
    &&& f1 == o.2
}

/// `h3s_step_refeed` with the key phase (`H3sKpApi::refeed_kp`).
#[verifier::opaque]
pub open spec fn h3s_step_refeed_kp(
    old: SpecH3Server,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    nn: SpecKeyPair,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    new: SpecH3Server,
    kp1: Option<SpecKeyPhase>,
    f1: nat,
) -> bool {
    &&& refeed_kp_step(old.conn, keys, kp, f, nn, d, path, now, rand, new.conn, kp1, f1)
    &&& h3s_conn_only(old, new)
}

// ---- transmit ------------------------------------------------------------------------------------------------------

/// The 1-RTT packets of `ps`.
pub open spec fn count_1rtt(ps: Seq<SpecOutPacket>) -> nat {
    ps.filter(|p: SpecOutPacket| p.kind is OneRtt).len()
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# Endpoints MUST count the number of encrypted packets for each set of
//# keys.  If the total number of encrypted packets with the same key
//# exceeds the confidentiality limit for the selected AEAD, the endpoint
//# MUST stop using those keys.
/// `protect_keyed` with the key phase: a keyed 1-RTT packet is protected under the current keys and Key Phase bit
/// and steps the key phase (`kp_tx_next`), only while one more packet stays under the confidentiality limit
/// (`KeyPhaseApi::can_seal`); one that does not is not on the wire, as an unkeyed packet.
pub open spec fn protect_keyed_kp(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase) -> (
    Seq<u8>,
    SpecKeyPhase,
)
    decreases ps.len(),
{
    if ps.len() == 0 {
        (Seq::empty(), k)
    } else {
        let r = protect_keyed_kp(ps.drop_last(), keys, k);
        let p = ps.last();
        match keys[space_idx(p.kind)] {
            None => r,
            Some(kp) => if p.kind is OneRtt {
                if r.1.sent + 1 < conf_limit() {
                    (r.0 + rfc_protect_kp(p, r.1.cur.tx, r.1.phase), kp_tx_next(r.1, p))
                } else {
                    r
                }
            } else {
                (r.0 + rfc_protect(p, kp.tx), r.1)
            },
        }
    }
}

/// `rfc_protect_datagram` with the key phase (Decision 4 unchanged, a 1-RTT packet past the confidentiality limit
/// counting as unkeyed); with no key phase, today's.
pub open spec fn rfc_protect_datagram_kp(
    d: SpecOutDatagram,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
) -> (Seq<u8>, Option<SpecKeyPhase>) {
    match kp {
        None => (rfc_protect_datagram(d, keys), None),
        Some(k) => if all_keyed(d.packets, keys) && k.sent + count_1rtt(d.packets) < conf_limit() {
            let r = protect_keyed_kp(d.packets, keys, k);
            (r.0, Some(r.1))
        } else if kept_eliciting_initial(d.packets, keys) {
            (Seq::empty(), Some(k))
        } else {
            let r = protect_keyed_kp(d.packets, keys, k);
            (r.0, Some(r.1))
        },
    }
}

/// Every opened `SpecKeyPhase` option is `None` or a wf key phase's view (`H3sKpApi`'s requires and ensures).
pub open spec fn opt_kp_inv(kp: Option<SpecKeyPhase>) -> bool {
    kp matches Some(k) ==> kp_inv(k)
}

/// `kp_rx_step` names one successor, `kp_rx_next` (the walk steps the key phase by it).
pub proof fn lemma_kp_rx_next(
    old: SpecKeyPhase,
    new: SpecKeyPhase,
    r: Option<(u64, Result<Seq<SpecFrame>, u64>, KeySel)>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    ensures
        kp_rx_step(old, new, r, nn, now, pto) <==> new == kp_rx_next(old, r, nn, now, pto),
{
}

/// `kp_tx_step` names one successor, `kp_tx_next` (the seal steps the key phase by it).
pub proof fn lemma_kp_tx_next(old: SpecKeyPhase, new: SpecKeyPhase, p: SpecOutPacket)
    ensures
        kp_tx_step(old, new, p) <==> new == kp_tx_next(old, p),
{
}

// ---- transmit: lemmas (fill P4D-PIPE) -----------------------------------------------------------------------------

/// `count_1rtt` of the first `i + 1` packets: the first `i`'s, plus one for a 1-RTT packet `ps[i]`.
pub proof fn lemma_count_1rtt_step(ps: Seq<SpecOutPacket>, i: int)
    requires
        0 <= i < ps.len(),
    ensures
        count_1rtt(ps.take(i + 1)) == count_1rtt(ps.take(i)) + if ps[i].kind is OneRtt {
            1nat
        } else {
            0nat
        },
{
    reveal(Seq::filter);
    assert(ps.take(i + 1).drop_last() =~= ps.take(i));
    assert(ps.take(i + 1).last() == ps[i]);
}

/// The last packet's share of `protect_keyed_kp`: at most its `out_packet_len` bytes, all of them when it is keyed and
/// (a 1-RTT one) under the confidentiality limit.
proof fn lemma_keyed_kp_last(p: SpecOutPacket, keys: Seq<Option<SpecKeyPair>>, r: (Seq<u8>, SpecKeyPhase))
    requires
        protect_ok(p),
    ensures
        ({
            let n = match keys[space_idx(p.kind)] {
                None => r,
                Some(kp) => if p.kind is OneRtt {
                    if r.1.sent + 1 < conf_limit() {
                        (r.0 + rfc_protect_kp(p, r.1.cur.tx, r.1.phase), kp_tx_next(r.1, p))
                    } else {
                        r
                    }
                } else {
                    (r.0 + rfc_protect(p, kp.tx), r.1)
                },
            };
            &&& n.0.len() <= r.0.len() + out_packet_len(p)
            &&& (keys[space_idx(p.kind)] is Some && (p.kind is OneRtt ==> r.1.sent + 1 < conf_limit())) ==> {
                &&& n.0.len() == r.0.len() + out_packet_len(p)
                &&& n.1.sent == r.1.sent + if p.kind is OneRtt { 1nat } else { 0nat }
            }
        }),
{
    hide(rfc_protect);
    hide(rfc_protect_kp);
    hide(rfc_protect_g);
    hide(protect_ok);
    hide(out_packet_len);
    if let Some(kp) = keys[space_idx(p.kind)] {
        if p.kind is OneRtt {
            lemma_protect_g(p, r.1.cur.tx, r.1.phase);
            lemma_rfc_protect_g_len(p, r.1.cur.tx, r.1.phase);
        } else {
            lemma_rfc_protect_len(p, kp.tx);
        }
    }
}

/// `protect_keyed_kp` writes at most the packets' bytes.
pub proof fn lemma_keyed_kp_le(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase)
    requires
        forall|i: int| 0 <= i < ps.len() ==> protect_ok(#[trigger] ps[i]),
    ensures
        protect_keyed_kp(ps, keys, k).0.len() <= packets_len(ps),
    decreases ps.len(),
{
    hide(rfc_protect);
    hide(rfc_protect_kp);
    hide(protect_ok);
    hide(out_packet_len);
    if ps.len() > 0 {
        let q = ps.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies protect_ok(#[trigger] q[i]) by {
            assert(q[i] == ps[i]);
        }
        lemma_keyed_kp_le(q, keys, k);
        assert(protect_ok(ps[ps.len() - 1]));
        lemma_keyed_kp_last(ps.last(), keys, protect_keyed_kp(q, keys, k));
    }
}

/// Every packet keyed and the 1-RTT ones under the confidentiality limit: `protect_keyed_kp` writes every byte and
/// counts every 1-RTT packet.
pub proof fn lemma_keyed_kp_eq(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase)
    requires
        forall|i: int| 0 <= i < ps.len() ==> protect_ok(#[trigger] ps[i]),
        all_keyed(ps, keys),
        k.sent + count_1rtt(ps) < conf_limit(),
    ensures
        protect_keyed_kp(ps, keys, k).0.len() == packets_len(ps),
        protect_keyed_kp(ps, keys, k).1.sent == k.sent + count_1rtt(ps),
    decreases ps.len(),
{
    hide(rfc_protect);
    hide(rfc_protect_kp);
    hide(protect_ok);
    hide(out_packet_len);
    if ps.len() > 0 {
        let q = ps.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies protect_ok(#[trigger] q[i]) by {
            assert(q[i] == ps[i]);
        }
        assert forall|i: int| 0 <= i < q.len() implies (#[trigger] keys[space_idx(q[i].kind)]) is Some by {
            assert(q[i] == ps[i]);
        }
        assert(ps.take(ps.len() as int) =~= ps);
        assert(ps.take(ps.len() - 1) =~= q);
        lemma_count_1rtt_step(ps, ps.len() - 1);
        lemma_keyed_kp_eq(q, keys, k);
        assert(protect_ok(ps[ps.len() - 1]));
        assert(keys[space_idx(ps[ps.len() - 1].kind)] is Some);
        lemma_keyed_kp_last(ps.last(), keys, protect_keyed_kp(q, keys, k));
    }
}

/// With no key phase the seal is today's (definitional).
pub proof fn lemma_protect_kp_none(d: SpecOutDatagram, keys: Seq<Option<SpecKeyPair>>)
    ensures
        rfc_protect_datagram_kp(d, keys, None) == (rfc_protect_datagram(d, keys), None::<SpecKeyPhase>),
{
}

/// The seal writes at most the datagram's bytes, and all of them when every packet is keyed and the 1-RTT ones stay
/// under the confidentiality limit (`protect_b.rs`'s facts with the key phase).
pub proof fn lemma_protect_kp_len(d: SpecOutDatagram, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>)
    requires
        forall|i: int| 0 <= i < d.packets.len() ==> protect_ok(#[trigger] d.packets[i]),
    ensures
        rfc_protect_datagram_kp(d, keys, kp).0.len() <= out_datagram_len(d),
        all_keyed(d.packets, keys) && (kp matches Some(k) ==> k.sent + count_1rtt(d.packets) < conf_limit())
            ==> rfc_protect_datagram_kp(d, keys, kp).0.len() == out_datagram_len(d),
{
    hide(protect_keyed_kp);
    hide(protect_keyed);
    hide(all_keyed);
    hide(kept_eliciting_initial);
    match kp {
        None => lemma_keyed_len(d.packets, keys),
        Some(k) => {
            lemma_keyed_kp_le(d.packets, keys, k);
            if all_keyed(d.packets, keys) && k.sent + count_1rtt(d.packets) < conf_limit() {
                lemma_keyed_kp_eq(d.packets, keys, k);
            }
        },
    }
}

} // verus!
