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
use super::passes::*;
use super::pipe_step::*;
#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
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
#[cfg(verus_keep_ghost)]
use crate::walk_own::*;
#[cfg(verus_keep_ghost)]
use crate::crypto_count::{
    frames_crypto, frames_load, plain_load, plains_crypto, plains_load, lemma_open_crypto, lemma_open_load,
    lemma_plains_crypto_prepend, lemma_plains_load_prepend,
};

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
        Some((pn, res, sel)) => if kp_refused(old, sel, pn) {
            old
        } else {
            match sel {
            KeySel::Cur => SpecKeyPhase {
                top: pn_max(old.top, pn),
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
                prev_until: if old.first_rx is None {
                    pto3_after(now, pto)
                } else {
                    old.prev_until
                },
                rx: old.rx.push((pn, old.gen)),
                ..old
            },
            KeySel::Prev => SpecKeyPhase {
                top: pn_max(old.top, pn),
                top_prev: pn_max(old.top_prev, pn),
                rx: old.rx.push((pn, (old.gen - 1) as nat)),
                ..old
            },
            KeySel::Next => SpecKeyPhase {
                first_rx: Some(pn),
                unacked_update: Some(pn),
                top: pn_max(old.top, pn),
                rx: old.rx.push((pn, old.gen + 1)),
                ..rotated(old, nn, now, pto)
            },
            }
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
            Some(t) => if old.first_rx matches Some(f) && acks_from(p.frames, f) {
                None
            } else {
                Some(t)
            },
            None => None,
        },
        tx: old.tx.push((p.pn, old.gen)),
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
/// `open_from` with the key phase: the packets of `d` from `off` up to the first in error, that error, the key phase and count after
/// the walk, and where it ended. Past the integrity limit the walk stops: no packet after the one that passed it is opened.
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
) -> (Seq<SpecPlain>, Option<(u64, SpecPlain)>, Option<SpecKeyPhase>, nat, nat)
    decreases d.len() - off,
{
    if off >= d.len() || rx_over(kp, f) {
        (Seq::empty(), None, kp, f, d.len())
    } else {
        let b = d.skip(off as int);
        let u = rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto);
        let (p, n, e) = walk_own(d, walk_step(b, u.0));
        if n == 0 || off + n > d.len() {
            (Seq::empty(), e, u.1, u.2, d.len())
        } else if e is Some {
            (Seq::empty(), e, u.1, u.2, off + n)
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
                r.4,
            )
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
        (SpecRx { packets: Seq::empty(), error: None, reset_tail: None, end: d.len() }, kp, f)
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
                end: r.4,
            },
            r.2,
            r.3,
        )
    }
}

/// `rx_of` with the key phase: the connection's gate (`opens_1rtt`), largest packet numbers and PTO (the previous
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
    rfc_open_datagram_kp(d, rx_keys(keys, opens_1rtt(c)), kp, f, largest3(c), nn, now, c.v_pto_spec())
}

/// The accepting datagram's authentication failures (Initial keys only, nothing received before) in its first pass, up to the first packet in error;
/// `accept_mid` counts on from there.
#[verifier::opaque]
pub open spec fn accept_failed(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>) -> nat {
    rfc_open_datagram_kp(d, rx_keys(keys, false), None, 0, seq![None, None, None], keys[0]->Some_0, 0, 0).2
}

/// The datagram `w.d`, opened up to its first packet in error as `rx`, received by the connection `c0` (`pipe_mid`), which is then `c2`; the key phase and the
/// failures went from `kp` and `f`, after that walk, to `kp1` and `f1`.
pub open spec fn pipe_receive_rx(
    w: PassCx,
    c0: SpecConn,
    rx: SpecRx,
    kp: Option<SpecKeyPhase>,
    f: nat,
    c2: SpecConn,
    kp1: Option<SpecKeyPhase>,
    f1: nat,
) -> bool {
    w.d.len() <= usize::MAX && exists|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, c0, rx, kp, f, m, c1, c2, kp1, f1)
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
                    conn_step_on_datagram(c, n, path, crate::api_spec::pipe_step::again_len(c, path, d), o.0.packets, o.0.error, now, rand)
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
    &&& pipe_receive_rx(pass_cx(old.conn, keys, nn, d, path, now, rand), old.conn, o.0, o.1, o.2, new.conn, kp1, f1)
    &&& h3s_conn_only(old, new)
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

// ---- packet numbers ------------------------------------------------------------------------------------------------

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If the total number of encrypted packets with the same key
//# exceeds the confidentiality limit for the selected AEAD, the endpoint
//# MUST stop using those keys.
/// Every packet ever sent took a number of its own, in order and below the next one, and no space is past its end
/// (`pn_end`: for Initial and Handshake their keys' confidentiality limit; a 1-RTT key's count is `ku_at`'s). A conjunct of `conn_inv`.
#[verifier::opaque]
pub open spec fn pn_inv(v: SpecConn) -> bool {
    forall|k: PacketKind| #[trigger] v.v_sent(k).next_pn_spec() <= pn_end(k) && pns_ok(
        log_pns(v.v_out_log(), k),
        v.v_sent(k).next_pn_spec(),
    )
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
/// For the 1-RTT keys only: the Initial and Handshake keys' count is their packet number, which ends at 2^23 (`pn_end`).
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
    if let Some(kp) = keys[space_idx(p.kind)] {
        if p.kind is OneRtt {
            assert(kp_tx_next(r.1, p).sent == r.1.sent + 1) by {
                reveal(kp_tx_next);
            }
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

// ---- receive: lemmas (fill P4D-PIPE) ------------------------------------------------------------------------------

/// A 1-RTT packet `rfc_open_1rtt` opens carries at most its bytes as CRYPTO data, and loads less than them.
proof fn lemma_open_1rtt_bounds(pkt: Seq<u8>, o: nat, v: SpecKeyPhase, largest: Option<u64>)
    requires
        o + 20 <= pkt.len(),
    ensures
        rfc_open_1rtt(pkt, o, v, largest) matches Some((_, Ok(fs), _)) ==> frames_crypto(fs) <= pkt.len() && 1
            + frames_load(fs) <= pkt.len(),
{
    hide(rfc_open);
    let sel = key_sel(v, kp_bit(pkt, o, v.cur.rx.hp), kp_pn(pkt, o, v.cur.rx.hp, largest));
    lemma_open_crypto(pkt, PacketKind::OneRtt, o, sel_keys(v, sel), largest);
    lemma_open_load(pkt, PacketKind::OneRtt, o, sel_keys(v, sel), largest);
}

/// A packet `rfc_unprotect_at_kp` opens carries at most its bytes, as CRYPTO data and as load.
proof fn lemma_unprotect_at_kp_bounds(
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
)
    ensures
        rfc_unprotect_at_kp(pkt, kind, dcid, scid, token, o, keys, kp, f, largest, nn, now, pto).0 matches Ok(
            (Some(p), n),
        ) ==> frames_crypto(p.frames) <= n && plain_load(p) <= n,
{
    let si = space_idx(kind);
    if let Some(k) = keys[si] {
        if !(pkt.len() < o + 20 || pn_exhausted(largest[si])) {
            if kind is OneRtt && kp is Some {
                lemma_open_1rtt_bounds(pkt, o, kp->Some_0, largest[si]);
            } else {
                lemma_open_crypto(pkt, kind, o, k.rx, largest[si]);
                lemma_open_load(pkt, kind, o, k.rx, largest[si]);
            }
        }
    }
}

/// A packet `rfc_unprotect_kp` opens carries at most the bytes it consumes, as CRYPTO data and as load
/// (`crypto_count.rs`'s `lemma_unprotect_crypto`/`_load` with the key phase).
pub(super) proof fn lemma_unprotect_kp_bounds(
    b: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    ensures
        rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto).0 matches Ok((Some(p), n)) ==> frames_crypto(p.frames)
            <= n && plain_load(p) <= n,
        rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto).2 <= f + 1,
{
    lemma_header_bounds(b);
    if b.len() <= MAX_UDP_PAYLOAD {
        match rfc_header(b, LOCAL_CID_LEN as nat) {
            Some(SpecHeader::Long { ty, dcid, scid, token, pn_offset, packet_end }) => {
                let kind = if ty is Initial {
                    PacketKind::Initial
                } else {
                    PacketKind::Handshake
                };
                lemma_unprotect_at_kp_bounds(
                    b.take(packet_end as int),
                    kind,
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
                );
            },
            Some(SpecHeader::Short { dcid, pn_offset }) => {
                lemma_unprotect_at_kp_bounds(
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
                );
            },
            _ => {},
        }
    }
}

/// A datagram's walk counts no more failures than the bytes it walked. Generic in the keys and the packet numbers: its own query.
pub proof fn lemma_walk_failed_bound(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>, nn: SpecKeyPair, now: u64, pto: u64)
    requires
        d.len() <= MAX_UDP_PAYLOAD,
    ensures
        rfc_open_datagram_kp(d, keys, None, 0, largest, nn, now, pto).2 <= rfc_open_datagram_kp(d, keys, None, 0, largest, nn, now, pto).0.end,
        rfc_open_datagram_kp(d, keys, None, 0, largest, nn, now, pto).0.end <= d.len(),
{
    lemma_open_from_kp_bounds(d, 0, keys, None, 0, largest, nn, now, pto);
}

/// The packets `open_from_kp` opens from `off` on carry at most the bytes it walked, as CRYPTO data and as load.
pub(crate) proof fn lemma_open_from_kp_bounds(
    d: Seq<u8>,
    off: nat,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    ensures
        ({
            let r = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto);
            &&& off < d.len() ==> off < r.4 <= d.len() && plains_crypto(r.0) <= r.4 - off && plains_load(r.0) <= r.4 - off
            &&& off >= d.len() ==> plains_crypto(r.0) == 0 && plains_load(r.0) == 0 && r.4 == d.len()
            &&& off < d.len() ==> r.3 <= f + (r.4 - off)
            &&& off >= d.len() ==> r.3 == f
        }),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    if off < d.len() && !rx_over(kp, f) {
        let b = d.skip(off as int);
        let u = rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto);
        let (p, n, _) = walk_own(d, walk_step(b, u.0));
        lemma_unprotect_kp_bounds(b, keys, kp, f, largest, nn, now, pto);
        if !(n == 0 || off + n > d.len()) {
            lemma_open_from_kp_bounds(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
            let r = open_from_kp(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
            if let Some(q) = p {
                lemma_unprotect_kp_bounds(b, keys, kp, f, largest, nn, now, pto);
                lemma_plains_crypto_prepend(q, r.0);
                lemma_plains_load_prepend(q, r.0);
            }
        }
    }
}

/// `lemma_open_datagram_crypto` with the key phase: a datagram's packets carry at most its bytes as CRYPTO data, and
/// none past `MAX_UDP_PAYLOAD`.
pub proof fn lemma_open_datagram_kp_crypto(
    d: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    ensures
        plains_crypto(rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto).0.packets) <= d.len(),
        d.len() > MAX_UDP_PAYLOAD ==> plains_crypto(rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto).0.packets)
            == 0,
        d.len() > MAX_UDP_PAYLOAD ==> rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto).0.packets.len() == 0
            && rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto).0.error is None,
{
    if d.len() <= MAX_UDP_PAYLOAD {
        lemma_open_from_kp_bounds(d, 0, keys, kp, f, largest, nn, now, pto);
    }
}

/// `lemma_open_datagram_load` with the key phase: a datagram's packets load at most its bytes.
pub proof fn lemma_open_datagram_kp_load(
    d: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    ensures
        plains_load(rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto).0.packets) <= d.len(),
{
    if d.len() <= MAX_UDP_PAYLOAD {
        lemma_open_from_kp_bounds(d, 0, keys, kp, f, largest, nn, now, pto);
    }
}

/// With no key phase, `rfc_unprotect_kp` is `rfc_unprotect`, adds at most one failure, and reads none of the key
/// phase's inputs (`nn`, `now`, `pto`).
pub(crate) proof fn lemma_unprotect_kp_none(
    b: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
    nn2: SpecKeyPair,
    now2: u64,
    pto2: u64,
)
    ensures
        rfc_unprotect_kp(b, keys, None, f, largest, nn, now, pto).0 == rfc_unprotect(b, keys, largest),
        rfc_unprotect_kp(b, keys, None, f, largest, nn, now, pto).1 is None,
        rfc_unprotect_kp(b, keys, None, f, largest, nn, now, pto).2 <= f + 1,
        rfc_unprotect_kp(b, keys, None, f, largest, nn, now, pto) == rfc_unprotect_kp(
            b,
            keys,
            None,
            f,
            largest,
            nn2,
            now2,
            pto2,
        ),
{
    hide(rfc_open);
    hide(rfc_header);
    hide(rfc_open_1rtt);
    hide(kp_rx_next);
}

/// With no key phase and room for one failure per byte below the integrity limit, `open_from_kp` is `open_from` and
/// the key phase stays absent.
pub(super) proof fn lemma_open_from_kp_none(
    d: Seq<u8>,
    off: nat,
    keys: Seq<Option<SpecKeyPair>>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    requires
        off < d.len() ==> f + (d.len() - off) <= integ_limit(),
    ensures
        open_from_kp(d, off, keys, None, f, largest, nn, now, pto).0 == open_from(d, off, keys, largest).0,
        open_from_kp(d, off, keys, None, f, largest, nn, now, pto).1 == open_from(d, off, keys, largest).1,
        open_from_kp(d, off, keys, None, f, largest, nn, now, pto).2 is None,
        open_from_kp(d, off, keys, None, f, largest, nn, now, pto).4 == open_from(d, off, keys, largest).2,
    decreases d.len() - off,
{
    if off < d.len() {
        let b = d.skip(off as int);
        lemma_unprotect_kp_none(b, keys, f, largest, nn, now, pto, nn, now, pto);
        let u = rfc_unprotect_kp(b, keys, None, f, largest, nn, now, pto);
        let (_, n, _) = walk_step(b, u.0);
        if !(n == 0 || off + n > d.len()) {
            lemma_open_from_kp_none(d, off + n, keys, u.2, largest, nn, now, pto);
        }
    }
}

/// With no key phase, `open_from_kp` reads none of the key phase's inputs.
proof fn lemma_open_from_kp_none_eq(
    d: Seq<u8>,
    off: nat,
    keys: Seq<Option<SpecKeyPair>>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
    nn2: SpecKeyPair,
    now2: u64,
    pto2: u64,
)
    ensures
        open_from_kp(d, off, keys, None, f, largest, nn, now, pto) == open_from_kp(
            d,
            off,
            keys,
            None,
            f,
            largest,
            nn2,
            now2,
            pto2,
        ),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    if off < d.len() && !rx_over(None, f) {
        let b = d.skip(off as int);
        lemma_unprotect_kp_none(b, keys, f, largest, nn, now, pto, nn2, now2, pto2);
        let u = rfc_unprotect_kp(b, keys, None, f, largest, nn, now, pto);
        let (_, n, _) = walk_step(b, u.0);
        if !(n == 0 || off + n > d.len()) {
            lemma_open_from_kp_none_eq(d, off + n, keys, u.2, largest, nn, now, pto, nn2, now2, pto2);
        }
    }
}

/// Before the key phase (RFC 9001 §6: none until the handshake completes), the walk opens what today's
/// `rfc_open_datagram` opens while the failures stay under the integrity limit.
pub proof fn lemma_open_datagram_kp_none(
    d: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    requires
        f + d.len() <= integ_limit(),
    ensures
        rfc_open_datagram_kp(d, keys, None, f, largest, nn, now, pto).0 == rfc_open_datagram(d, keys, largest),
        rfc_open_datagram_kp(d, keys, None, f, largest, nn, now, pto).1 is None,
{
    if d.len() <= MAX_UDP_PAYLOAD {
        lemma_open_from_kp_none(d, 0, keys, f, largest, nn, now, pto);
        lemma_unprotect_kp_none(d, keys, f, largest, nn, now, pto, nn, now, pto);
    }
}

/// `accept_failed`'s walk (no key phase) reads none of the key phase's inputs: any `nn`, `now`, `pto` give its
/// result (`accept_kp` passes whichever key pair it holds).
pub proof fn lemma_open_datagram_kp_none_eq(
    d: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
    nn2: SpecKeyPair,
    now2: u64,
    pto2: u64,
)
    ensures
        rfc_open_datagram_kp(d, keys, None, f, largest, nn, now, pto) == rfc_open_datagram_kp(
            d,
            keys,
            None,
            f,
            largest,
            nn2,
            now2,
            pto2,
        ),
{
    if d.len() <= MAX_UDP_PAYLOAD {
        lemma_open_from_kp_none_eq(d, 0, keys, f, largest, nn, now, pto, nn2, now2, pto2);
        lemma_unprotect_kp_none(d, keys, f, largest, nn, now, pto, nn2, now2, pto2);
    }
}

/// `rx_of_kp` before the key phase is today's `rx_of` (`lemma_open_datagram_kp_none` on the connection's inputs).
pub proof fn lemma_rx_kp_none(
    c: SpecConn,
    keys: Seq<Option<SpecKeyPair>>,
    f: nat,
    nn: SpecKeyPair,
    d: Seq<u8>,
    now: u64,
)
    requires
        f + d.len() <= integ_limit(),
    ensures
        rx_of_kp(c, keys, None, f, nn, d, now).0 == rx_of(c, keys, d),
        rx_of_kp(c, keys, None, f, nn, d, now).1 is None,
{
    lemma_open_datagram_kp_none(
        d,
        rx_keys(keys, opens_1rtt(c)),
        f,
        largest3(c),
        nn,
        now,
        c.v_pto_spec(),
    );
}

/// `pipe_receive_step` from the passes run with no key phase, whatever `nn` and `pto` they were given (`w2`).
pub proof fn lemma_pipe_none(w2: PassCx, c0: SpecConn, keys: Seq<Option<SpecKeyPair>>, c2: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        pipe_receive_rx(w2, c0, rx_of(c0, keys, w2.d), None, 0, c2, kp1, f1),
        w2.keys == rx_keys(keys, opens_1rtt(c0)),
        w2.largest == largest3(c0),
    ensures
        pipe_receive_step(c0, keys, w2.d, w2.path, w2.now, w2.rand, c2),
{
    hide(passes);
    hide(rfc_open_datagram);
    hide(conn_inv);
    let w = pass_cx(c0, keys, w2.nn, w2.d, w2.path, w2.now, w2.rand);
    let rx = rx_of(c0, keys, w2.d);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w2, c0, rx, None, 0, m, c1, c2, kp1, f1);
    lemma_passes_none(w2, w, m, rx.end, 0, c1, kp1, f1);
    assert(pipe_mid(w, c0, rx, None, 0, m, c1, c2, kp1, f1));
    assert(pipe_receive_rx(w, c0, rx, None, 0, c2, kp1, f1));
    reveal(pipe_receive_step);
}

// ---- receive: the walk's acceptance clauses (rule 5) ---------------------------------------------------------------

/// A 1-RTT packet's error inputs under the key phase `v` (`allowed_open_1rtt_err`'s): its own `rfc_open` error under
/// the key `key_sel` picks (RFC 9000 §12.4, §17.3.1), whether our update is unacknowledged, whether that key is the
/// next phase's (RFC 9001 §6.2), and whether its number is below one opened with older keys (§6.4).
pub open spec fn open_1rtt_err_in(pkt: Seq<u8>, o: nat, v: SpecKeyPhase, largest: Option<u64>) -> (
    Option<u64>,
    bool,
    bool,
    bool,
) {
    let pn = kp_pn(pkt, o, v.cur.rx.hp, largest);
    let sel = key_sel(v, kp_bit(pkt, o, v.cur.rx.hp), pn);
    (
        match rfc_open(pkt, PacketKind::OneRtt, o, sel_keys(v, sel), largest) {
            Some((_, Err(e))) => Some(e),
            _ => None,
        },
        v.unacked_update is Some,
        sel is Next,
        kp_late(v, sel, pn),
    )
}

/// `rfc_unprotect_at_kp`'s error inputs: the 1-RTT case's under the key phase, otherwise the packet's own `rfc_open`
/// error under its space's keys (no key update involved).
pub open spec fn at_kp_err_in(
    pkt: Seq<u8>,
    kind: PacketKind,
    o: nat,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    largest: Seq<Option<u64>>,
) -> (Option<u64>, bool, bool, bool) {
    let si = space_idx(kind);
    if kind is OneRtt && kp is Some {
        open_1rtt_err_in(pkt, o, kp->Some_0, largest[si])
    } else {
        match keys[si] {
            Some(k) => (
                match rfc_open(pkt, kind, o, k.rx, largest[si]) {
                    Some((_, Err(e))) => Some(e),
                    _ => None,
                },
                false,
                false,
                false,
            ),
            None => (None, false, false, false),
        }
    }
}

/// `rfc_unprotect_kp`'s error inputs: the front packet's (`at_kp_err_in` on what `rfc_header` frames).
pub open spec fn unprotect_kp_err_in(
    b: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    largest: Seq<Option<u64>>,
) -> (Option<u64>, bool, bool, bool) {
    if b.len() > MAX_UDP_PAYLOAD {
        (None, false, false, false)
    } else {
        match rfc_header(b, LOCAL_CID_LEN as nat) {
            Some(SpecHeader::Long { ty, pn_offset, packet_end, .. }) => at_kp_err_in(
                b.take(packet_end as int),
                if ty is Initial {
                    PacketKind::Initial
                } else {
                    PacketKind::Handshake
                },
                pn_offset,
                keys,
                kp,
                largest,
            ),
            Some(SpecHeader::Short { pn_offset, .. }) => at_kp_err_in(b, PacketKind::OneRtt, pn_offset, keys, kp, largest),
            _ => (None, false, false, false),
        }
    }
}

/// Every error `rfc_unprotect_at_kp` returns is accepted: the packet's own or a consecutive key update (§6.2).
pub proof fn lemma_at_kp_err(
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
)
    ensures
        rfc_unprotect_at_kp(pkt, kind, dcid, scid, token, o, keys, kp, f, largest, nn, now, pto).0 matches Err((c, _))
            ==> allowed_open_1rtt_err(
            c,
            at_kp_err_in(pkt, kind, o, keys, kp, largest).0,
            at_kp_err_in(pkt, kind, o, keys, kp, largest).1,
            at_kp_err_in(pkt, kind, o, keys, kp, largest).2,
            at_kp_err_in(pkt, kind, o, keys, kp, largest).3,
        ),
        // RFC 9001 §6: only 1-RTT keys are updated, so a long header's error is never judged with the key-update flags.
        !(kind is OneRtt) ==> !at_kp_err_in(pkt, kind, o, keys, kp, largest).1 && !at_kp_err_in(
            pkt,
            kind,
            o,
            keys,
            kp,
            largest,
        ).2,
{
    if let Some(k) = kp {
        let si = space_idx(kind);
        lemma_open_pn(pkt, kind, o, sel_keys(k, key_sel(k, kp_bit(pkt, o, k.cur.rx.hp), kp_pn(pkt, o, k.cur.rx.hp, largest[si]))),
            largest[si]);
    }
}

/// The number `rfc_open` gives is `kp_pn`'s.
pub(super) proof fn lemma_open_pn(pkt: Seq<u8>, kind: PacketKind, o: nat, k: SpecKeys, largest: Option<u64>)
    ensures
        rfc_open(pkt, kind, o, k, largest) matches Some((pn, _)) ==> pn == kp_pn(pkt, o, k.hp, largest),
{
}

/// Every error `rfc_unprotect_kp` returns is accepted (`lemma_at_kp_err` on the front packet).
pub proof fn lemma_unprotect_kp_err(
    b: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    ensures
        rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto).0 matches Err((c, _)) ==> allowed_open_1rtt_err(
            c,
            unprotect_kp_err_in(b, keys, kp, largest).0,
            unprotect_kp_err_in(b, keys, kp, largest).1,
            unprotect_kp_err_in(b, keys, kp, largest).2,
            unprotect_kp_err_in(b, keys, kp, largest).3,
        ),
        rfc_header(b, LOCAL_CID_LEN as nat) matches Some(SpecHeader::Long { .. }) ==> !unprotect_kp_err_in(
            b,
            keys,
            kp,
            largest,
        ).1 && !unprotect_kp_err_in(b, keys, kp, largest).2,
{
    if b.len() <= MAX_UDP_PAYLOAD {
        match rfc_header(b, LOCAL_CID_LEN as nat) {
            Some(SpecHeader::Long { ty, dcid, scid, token, pn_offset, packet_end }) => {
                let kind = if ty is Initial {
                    PacketKind::Initial
                } else {
                    PacketKind::Handshake
                };
                lemma_at_kp_err(b.take(packet_end as int), kind, dcid, scid, token, pn_offset, keys, kp, f, largest, nn, now, pto);
            },
            Some(SpecHeader::Short { dcid, pn_offset }) => {
                lemma_at_kp_err(b, PacketKind::OneRtt, dcid, Seq::empty(), Seq::empty(), pn_offset, keys, kp, f, largest, nn, now, pto);
            },
            _ => {},
        }
    }
}

} // verus!
