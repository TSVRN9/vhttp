//! The rest of what the log says of the packets it took or refused: each came to a connection ID that names this connection
//! (RFC 9000 §5.2), an Initial packet in a datagram of 1200 bytes or more (§14.1) and from the client's first connection ID (§7.2);
//! and of the 1-RTT packets, none came under older keys than a packet taken before it with a lower number (RFC 9001 §6.4).
//! `rest_logged` is one datagram's step, `rest_ok` the whole log's; quictls `rest_run.rs` carries it over every call.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_held::*;
use super::qs_view::*;
use crate::glue::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::walk_gen::rx_below;
use quic::codes::{KEY_UPDATE_ERROR, MIN_INITIAL_DATAGRAM};
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;

verus! {

/// `x` is a connection ID of `c`'s: the client's first Destination Connection ID, or one we issued.
pub open spec fn ours(c: SpecConn, x: Seq<u8>) -> bool {
    x == c.v_odcid_spec() || c.cids.issued_g.contains(x)
}

/// The packet `p` of the datagram `d` came to `c`, and if an Initial packet, in a datagram large enough, from the client's first ID.
pub open spec fn came_to(c: SpecConn, d: Seq<u8>, p: SpecPlain) -> bool {
    &&& ours(c, p.dcid)
    &&& p.kind is Initial ==> d.len() >= MIN_INITIAL_DATAGRAM && p.scid == c.hs.ids@.client_scid
}

/// The datagram, the number of the keys and the packet of an entry that took or refused one.
pub open spec fn pkt_of(e: TlsCall) -> Option<(Seq<u8>, nat, SpecPlain)> {
    match e {
        TlsCall::Got { d, gen, p, .. } => Some((d, gen, p)),
        TlsCall::Bad { d, gen, p, .. } => Some((d, gen, p)),
        _ => None,
    }
}

/// The number of a 1-RTT packet taken, and that of its keys.
pub open spec fn app_got(e: TlsCall) -> Option<(u64, nat)> {
    match e {
        TlsCall::Got { gen, p, .. } if p.kind is OneRtt => Some((p.pn, gen)),
        _ => None,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.2
//# An
//# endpoint MAY treat such consecutive key updates as a connection error
//# of type KEY_UPDATE_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# An endpoint that successfully removes protection with old
//# keys when newer keys were used for packets with lower packet numbers
//# MUST treat this as a connection error of type KEY_UPDATE_ERROR.
/// In the key phase `k`, the packet `pn` under the keys of number `g` is one of the phase after a client's update that we have not
/// acknowledged, or comes after one opened with older keys and numbered above it.
pub open spec fn early_of(k: SpecKeyPhase, g: nat, pn: u64) -> bool {
    k.unacked_update is Some && g == k.gen + 1 || exists|z: (u64, nat)| #[trigger] k.rx.contains(z) && z.1 < g && z.0 > pn
}

/// An entry refused with KEY_UPDATE_ERROR is one.
pub open spec fn early_entry(o: Option<SpecKeyPhase>, e: TlsCall) -> bool {
    e matches TlsCall::Bad { gen, code, p, .. } ==> code == KEY_UPDATE_ERROR ==> p.kind is OneRtt && (o matches Some(k) && early_of(k, gen, p.pn))
}

/// The entry `e` of a datagram that took the key phase from `o` to `n` and left the connection at `c`: it came to `c`, and a 1-RTT
/// packet's keys have the number `gn`, no packet opened before with newer ones is numbered below it, and once taken it is in `n`'s record;
/// one refused with KEY_UPDATE_ERROR is so by `o` (`early_of`).
pub open spec fn rest_entry(o: Option<SpecKeyPhase>, n: Option<SpecKeyPhase>, c: SpecConn, gn: nat, e: TlsCall) -> bool {
    &&& pkt_of(e) matches Some((d, gen, p)) ==> came_to(c, d, p) && (p.kind is OneRtt ==> gen == gn && (o matches Some(k) && rx_below(k.rx, gn, p.pn)))
    &&& app_got(e) matches Some(x) ==> (n matches Some(k) && k.rx.contains(x))
    &&& early_entry(o, e)
}

/// So is each entry that `b` adds to `a`: a datagram has one 1-RTT packet at most.
#[verifier::opaque]
pub open spec fn rest_logged(o: Option<SpecKeyPhase>, n: Option<SpecKeyPhase>, c: SpecConn, a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    exists|gn: nat| #[trigger] rest_new(o, n, c, gn, a, b)
}

pub open spec fn rest_new(o: Option<SpecKeyPhase>, n: Option<SpecKeyPhase>, c: SpecConn, gn: nat, a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    forall|i: int| a.len() <= i < b.len() ==> rest_entry(o, n, c, gn, #[trigger] b[i])
}

/// Every packet of the log came to `c`.
#[verifier::opaque]
pub open spec fn all_came(c: SpecConn, log: Seq<TlsCall>) -> bool {
    forall|i: int| 0 <= i < log.len() ==> (pkt_of(#[trigger] log[i]) matches Some((d, _, p)) ==> came_to(c, d, p))
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# Packets with higher packet numbers MUST be protected with either the
//# same or newer packet protection keys than packets with lower packet
//# numbers.
/// The 1-RTT packet `y`, taken or refused after `x` was taken, under older keys than `x`'s, has a lower number.
pub open spec fn rises(x: TlsCall, y: TlsCall) -> bool {
    app_got(x) matches Some((q, n)) ==> pkt_of(y) matches Some((_, g, p)) ==> p.kind is OneRtt && n > g ==> p.pn < q
}

#[verifier::opaque]
pub open spec fn all_rise(log: Seq<TlsCall>) -> bool {
    forall|i: int, j: int| 0 <= i < j < log.len() ==> rises(#[trigger] log[i], #[trigger] log[j])
}

/// Each 1-RTT packet the log took is in the record of the key phase held.
#[verifier::opaque]
pub open spec fn all_in(kp: Option<SpecKeyPhase>, log: Seq<TlsCall>) -> bool {
    kp matches Some(k) ==> forall|i: int| 0 <= i < log.len() ==> (app_got(#[trigger] log[i]) matches Some(x) ==> k.rx.contains(x))
}

/// The whole log, of the connection `c` with the key phase `kp`.
pub open spec fn rest_of(c: SpecConn, kp: Option<SpecKeyPhase>, log: Seq<TlsCall>) -> bool {
    &&& all_came(c, log)
    &&& all_rise(log)
    &&& all_in(kp, log)
}

pub open spec fn rest_ok(v: SpecQuicServer) -> bool {
    rest_of(v.h3s.conn, v.kp, v.log)
}

/// The log begins with the client's first Destination Connection ID, as the connection has it, which issued few IDs.
pub open spec fn named_ok(v: SpecQuicServer) -> bool {
    &&& v.log.len() > 0 && super::qs_acts::odcid_of(v.log) == v.h3s.conn.v_odcid_spec()
    &&& v.h3s.conn.cids.issued_g.len() <= quic::cid::ISSUE_CAP_LIFETIME
}

pub proof fn lemma_rest_none(o: Option<SpecKeyPhase>, n: Option<SpecKeyPhase>, c: SpecConn, a: Seq<TlsCall>)
    ensures
        rest_logged(o, n, c, a, a),
{
    reveal(rest_logged);
    assert(rest_new(o, n, c, 0, a, a));
}

} // verus!
