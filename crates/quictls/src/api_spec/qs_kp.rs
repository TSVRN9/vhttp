//! P4D-IF3, Phase 4d's glue seam (spec only): `SpecQuicServer`'s key phase (`kp`), the secrets of its next phase
//! (`sec`) and the failed-packet count the key phase does not hold (`failed_lh`), and the relations fill P4D-QSG puts
//! in place of today's: `receive_step` (`receive_mid_kp`), `transmit_step` (`transmit_step_kp`), `timeout_step`
//! (`timeout_step_kp`), `accepted_ok` (`accept_mid_kp`), `qs_h3s_only` (`qs_h3s_kp_only`), `next_timeout`'s
//! `next_timeout_ok` (`qs_next_timeout_kp`), and `qs_kp_inv` conjoined into `qs_inv`. With no key phase (before the
//! 1-RTT keys, `kp` None) each is today's relation but for the failed-packet count (RFC 9001 §6.6 counts every key).
//! See .superpowers ledger P4D-IF3 and the fill briefs for the swap and its lemmas.
#![allow(unused_imports)]
#[allow(unused_imports)]
use crate::glue::TlsCall;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::accept_counted;

use super::qs_ensures::*;
use super::qs_acts::*;
use super::qs_gen::*;
use super::qs_link::*;
use super::qs_taken::*;
use super::qs_held::*;
use super::qs_step::*;
use super::qs_view::*;
use crate::keys::*;
use quic::aead::{SpecKeyPair, SpecKeys, MAX_UDP_PAYLOAD};
use quic::api_spec::conn_api::*;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_order::*;
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::p9c::*;
use quic::api_spec::pipe_step::*;
use quic::codes::{AEAD_LIMIT_REACHED, INTERNAL_ERROR};
use quic::conn::*;
use quic::datagram::*;
use quic::h3_server_api::*;
use quic::h3s_event::*;
use quic::payload::PacketKind;
use quic::tp::TransportParams;
use tls::flight::Level;
use tls::rfc8446::SpecHsWire;

verus! {

// ---- the secrets and the key phase -----------------------------------------------------------------------------------

/// A phase's keys from its secrets `s` (client's, server's): key and IV from each secret, the header protection keys
/// `cur`'s (RFC 9001 §6.1, §6: "The header protection keys are not updated").
#[verifier::opaque]
pub open spec fn keys_of_sec(s: (Seq<u8>, Seq<u8>), cur: SpecKeyPair) -> SpecKeyPair {
    SpecKeyPair { rx: rfc_next_keys(s.0, cur.rx.hp), tx: rfc_next_keys(s.1, cur.tx.hp) }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# The endpoint creates a new write secret from the existing write secret as performed in
//# Section 7.2 of [TLS13]. This uses the KDF function provided by TLS with a label of "quic ku".
/// The secrets one phase on.
#[verifier::opaque]
pub open spec fn sec_next(s: (Seq<u8>, Seq<u8>)) -> (Seq<u8>, Seq<u8>) {
    (rfc_next_secret(s.0), rfc_next_secret(s.1))
}

/// The key phase at the 1-RTT keys' install: phase 0 under `k`, the next phase from `s`, the secrets TLS gave `k`
/// one phase on (`s == sec_next((client, server))`, which with `k` is TLS's: `qs_slots_ok`).
pub open spec fn kp_at_install(k: SpecKeyPair, s: (Seq<u8>, Seq<u8>)) -> SpecKeyPhase {
    kp_init(k, keys_of_sec(s, k))
}

/// The keys of the phase after next (`KeyPhaseApi::open_1rtt`'s and `initiate`'s `nn`), from the next phase's secrets.
pub open spec fn qs_nn(v: SpecQuicServer) -> SpecKeyPair {
    keys_of_sec(sec_next(v.sec->Some_0), v.kp->Some_0.cur)
}

/// The secrets after a step from key phase `k0` to `k1`: one phase on when the phase bit flipped (a rotation).
pub open spec fn sec_after(
    k0: Option<SpecKeyPhase>,
    k1: Option<SpecKeyPhase>,
    s: Option<(Seq<u8>, Seq<u8>)>,
) -> Option<(Seq<u8>, Seq<u8>)> {
    if k0 is Some && k1 is Some && s is Some && k0->Some_0.phase != k1->Some_0.phase {
        Some(sec_next(s->Some_0))
    } else {
        s
    }
}

/// The key phase forgotten with the 1-RTT keys (`sync_keys`; RFC 8446 §6, `v_one_rtt_forgotten`).
pub open spec fn kp_synced(keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>) -> Option<SpecKeyPhase> {
    if keys[2] is None {
        None
    } else {
        kp
    }
}

pub open spec fn sec_synced(keys: Seq<Option<SpecKeyPair>>, s: Option<(Seq<u8>, Seq<u8>)>) -> Option<
    (Seq<u8>, Seq<u8>),
> {
    if keys[2] is None {
        None
    } else {
        s
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.1
//# The keys used for packet protection are computed from the TLS secrets
//# using the KDF provided by TLS.
/// The keys of the secrets `s` (client's, server's): the server opens under the client's and seals under its own.
#[verifier::opaque]
pub open spec fn pair_of_sec(s: (Seq<u8>, Seq<u8>)) -> SpecKeyPair {
    SpecKeyPair { rx: rfc_packet_keys(s.0), tx: rfc_packet_keys(s.1) }
}

/// The secrets `g` key updates after `s` (RFC 9001 §6.1).
pub open spec fn sec_gen(s: (Seq<u8>, Seq<u8>), g: nat) -> (Seq<u8>, Seq<u8>)
    decreases g,
{
    if g == 0 {
        s
    } else {
        sec_next(sec_gen(s, (g - 1) as nat))
    }
}

/// The keys `g` key updates after those of `s`: the header protection keys stay those of `s` (RFC 9001 §6).
pub open spec fn pair_gen(s: (Seq<u8>, Seq<u8>), g: nat) -> SpecKeyPair {
    keys_of_sec(sec_gen(s, g), pair_of_sec(s))
}

/// `k`, with the secrets `sec` held for the update after next, is `g` key updates after the 1-RTT secrets `s`, `g` its
/// phase's number.
pub open spec fn kp_gen(k: SpecKeyPhase, sec: (Seq<u8>, Seq<u8>), s: (Seq<u8>, Seq<u8>), g: nat) -> bool {
    &&& g == k.gen
    &&& k.phase == (g % 2 == 1)
    &&& sec == sec_gen(s, g + 1)
    &&& k.cur == pair_gen(s, g)
    &&& k.next == pair_gen(s, g + 1)
    &&& k.prev_rx matches Some(p) ==> g > 0 && p == pair_gen(s, (g - 1) as nat).rx
}

/// Every Handshake and 1-RTT key held is of the secrets TLS gave (`w`: RFC 8446's record of the handshake), and the 1-RTT
/// keys in use some number of key updates after them.
#[verifier::opaque]
pub open spec fn qs_slots_ok(keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, sec: Option<(Seq<u8>, Seq<u8>)>,
    w: SpecHsWire) -> bool {
    &&& keys[1] matches Some(k) ==> w.hs is Some && k == pair_of_sec(w.hs->Some_0)
    &&& keys[2] matches Some(k) ==> w.ap is Some && k == pair_of_sec(w.ap->Some_0)
    &&& kp matches Some(k) ==> w.ap is Some && sec is Some && exists|g: nat| #[trigger]
        kp_gen(k, sec->Some_0, w.ap->Some_0, g)
}

/// The secrets TLS has given stay (`tls_next`: `lemma_next_secrets`).
#[verifier::opaque]
pub open spec fn secrets_kept(o: SpecHsWire, n: SpecHsWire) -> bool {
    &&& o.hs is Some ==> n.hs == o.hs
    &&& o.ap is Some ==> n.ap == o.ap
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# Packets with higher packet numbers MUST be protected with either the
//# same or newer packet protection keys than packets with lower packet
//# numbers.
/// Of the packets protected, a higher number went with the same or newer keys.
pub open spec fn tx_ordered(tx: Seq<(u64, nat)>) -> bool {
    forall|i: int, j: int| 0 <= i < tx.len() && 0 <= j < tx.len() && (#[trigger] tx[i]).0 < (#[trigger] tx[j]).0 ==> tx[i].1
        <= tx[j].1
}

/// RFC 9001 §5.5, §6.1, §6.4 over the connection's life so far. The packets sent and the packets opened are in the order of
/// keys the RFC asks for, whatever the network did to them. Phase `n`'s keys are those of TLS's 1-RTT secrets after `n` key
/// updates, so the numbers in the two lists name keys. Old receive keys are gone only once a packet of a newer phase came.
pub open spec fn v_keys_ordered(v: SpecQuicServer) -> bool {
    v.kp matches Some(k) ==> {
        &&& tx_ordered(k.tx)
        &&& forall|i: int| 0 <= i < k.tx.len() ==> (#[trigger] k.tx[i]).1 <= k.gen
        &&& forall|i: int| 0 <= i < k.tx.len() ==> quic::conn::log_pns(v.v_conn_spec().v_out_log(), PacketKind::OneRtt).contains(
            (#[trigger] k.tx[i]).0,
        )
        &&& rx_ordered(k.rx)
        &&& forall|n: nat| n <= k.gen && !#[trigger] rx_held(k.gen, k.prev_rx is Some, n) ==> rx_after(k.rx, n)
        &&& v.tls.wire.ap matches Some(s) && k.cur == pair_gen(s, k.gen) && k.next == pair_gen(s, k.gen + 1) && (
        k.prev_rx matches Some(p) ==> k.gen > 0 && p == pair_gen(s, (k.gen - 1) as nat).rx)
    }
}

/// RFC 9001 §5.1: the Handshake keys and the first 1-RTT keys held are those of the secrets RFC 8446's schedule gives for
/// this handshake (`wire.hs`, `wire.ap`, which `rfc8446_server` ties to the bytes exchanged).
pub open spec fn v_keys_tls(v: SpecQuicServer) -> bool {
    &&& v.keys[1] matches Some(k) ==> v.tls.wire.hs matches Some(s) && k == pair_of_sec(s)
    &&& v.keys[2] matches Some(k) ==> v.tls.wire.ap matches Some(s) && k == pair_of_sec(s)
}

/// `v_keys_ordered` and `v_keys_tls` from the invariant's parts.
pub proof fn lemma_keys_ordered(v: SpecQuicServer)
    requires
        qs_kp_inv(v),
    ensures
        v_keys_ordered(v),
        v_keys_tls(v),
{
    reveal(qs_slots_ok);
    reveal(kp_history);
    reveal(kp_logged);
}

/// The glue's key-phase invariant (fill P4D-QSG conjoins it into `qsg_inv` and `qs_inv`).
pub open spec fn qs_kp_inv(v: SpecQuicServer) -> bool {
    // each key held is of TLS's secrets
    &&& qs_slots_ok(v.keys, v.kp, v.sec, v.tls.wire)
    // installed with the 1-RTT keys, forgotten with them; its next phase from `sec`
    &&& v.kp is Some <==> v.keys[2] is Some
    &&& v.kp is Some <==> v.sec is Some
    &&& v.kp matches Some(k) ==> kp_inv(k) && hp_same(k.cur, v.keys[2]->Some_0) && k.next == keys_of_sec(
        v.sec->Some_0,
        k.cur,
    )
    // the packets protected are the log's
    &&& kp_logged(v.h3s.conn.v_out_log(), v.kp)
    // each level a packet may be built at has its keys, below their limits
    &&& super::qs_keyed::keyed(v)
    // once complete, only the 1-RTT keys are held (Initial and Handshake discarded, RFC 9001 §4.9), so a datagram's
    // KEY_UPDATE_ERROR packet is its only opened packet (9c's `error_closes` premise `n_packets == 0`)
    &&& v.h3s.conn.v_live(PacketKind::OneRtt) ==> v.keys[0] is None && v.keys[1] is None
    // §6.6: an open connection is within the integrity limit, and its keys within the confidentiality limit
    &&& v.h3s.conn.v_phase_spec() is Open ==> !rx_over(v.kp, v.failed_lh)
    &&& v.kp matches Some(k) ==> k.sent < conf_limit()
    // the keys held are those of the secrets TLS gave, each level's installed once
    &&& held_ok(v.log, v.keys, v.tls.cfg, v.tls.tp)
    // and are the secrets' after the key updates so far (RFC 9001 §6.1)
    &&& gen_ok(v.log, v.kp, v.sec)
    // the log's packets were taken as the RFC says, and are those the connection processed
    &&& link_ok(v)
    // an open connection keeps the 1-RTT keys it was given
    &&& v.h3s.conn.v_phase_spec() is Open && v.kp is None ==> !installed(v.log, Level::OneRtt)
}

/// A step that opens and seals nothing (TLS's step, a CRYPTO feed, `settle`): the count kept; the key phase kept but
/// forgotten with the 1-RTT keys, or installed with them: only for the connection's first 1-RTT secrets, and from those;
/// and the transport parameters TLS sends kept.
pub open spec fn qs_kp_glue(old: SpecQuicServer, new: SpecQuicServer) -> bool {
    &&& new.tls.tp == old.tls.tp
    &&& new.failed_lh == old.failed_lh
    &&& log_ext(old.log, new.log)
    // No packet is entered in the log.
    &&& no_rx(old.log, new.log)
    // The log is one the RFC allows.
    &&& acts_ok(new.tls.cfg, new.tls.tp, new.log)
    // Nothing opened, so no CRYPTO frame arrived.
    &&& new.h3s.conn.v_frames_same(old.h3s.conn)
    &&& new.h3s.conn.v_pns_keyed(old.h3s.conn)
    // A connection that ended does not open again.
    &&& new.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.v_phase_spec() is Open
    &&& new.h3s.conn.rx_log == old.h3s.conn.rx_log
    // The Initial keys are accept's (RFC 9001 §5.2), until they are discarded.
    &&& new.keys[0] == old.keys[0] || new.keys[0] is None
    &&& if old.kp is Some {
        new.kp == kp_synced(new.keys, old.kp) && new.sec == sec_synced(new.keys, old.sec)
    } else {
        ||| new.kp is None && new.sec is None
        ||| new.keys[2] is Some && new.sec is Some && new.kp == Some(kp_at_install(new.keys[2]->Some_0, new.sec->Some_0))
            && !installed(old.log, Level::OneRtt) && one_rtt_from(new.log, new.keys[2]->Some_0, new.sec->Some_0)
    }
}

// ---- AEAD limits (RFC 9001 §6.6) -------------------------------------------------------------------------------------

/// §6.1's permission at the glue: confirmed (a server's: complete, the 1-RTT gate), the 1-RTT space's largest
/// acknowledged packet number.
pub open spec fn qs_may(v: SpecQuicServer, k: SpecKeyPhase, now: u64) -> bool {
    may_initiate(
        k,
        v.h3s.conn.v_live(PacketKind::OneRtt),
        v.h3s.conn.v_sent(PacketKind::OneRtt).largest_acked,
        now,
    )
}

/// AEAD_LIMIT_REACHED is due: the integrity limit passed across all keys (`rx_over`), or the confidentiality limit
/// near with no key update possible (`aead_close_due`'s second half; ruling CONN-IF2-R2).
pub open spec fn qs_close_due(v: SpecQuicServer, now: u64) -> bool {
    ||| rx_over(v.kp, v.failed_lh)
    ||| v.kp is Some && v.kp->Some_0.sent >= ku_close_at() && !qs_may(v, v.kp->Some_0, now)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If a key update is not possible or
//# integrity limits are reached, the endpoint MUST stop using the
//# connection and only send stateless resets in response to receiving
//# packets.
/// AEAD_LIMIT_REACHED's acceptance clause at the glue (rule 5): `allowed_aead_limit_err` on the count across all keys.
pub open spec fn allowed_qs_aead_err(failed_lh: nat, kp: Option<SpecKeyPhase>, may: bool) -> bool {
    allowed_aead_limit_err(
        rx_failed(kp, failed_lh),
        match kp {  // rfc-quantity: kp: RFC 9001 §6's key phase: the current keys' count once 1-RTT keys exist
            Some(k) => k.sent,  // rfc-quantity: k.sent: RFC 9001 §6.6's "number of encrypted packets for each set of keys", the current keys' (SpecKeyPhase::sent)
            None => 0nat,
        },
        may,
    )
}

/// Non-vacuity witness (rule 5): no close of a connection that has seen no failure and sent nothing, one past the
/// integrity limit allowed.
pub proof fn lemma_allowed_qs_aead_err_rejects()
    ensures
        !allowed_qs_aead_err(0, None, false),
        allowed_qs_aead_err(integ_limit() + 1, None, true),
{
}

/// Every number that an ACK frame of a 1-RTT packet of the log names is below `f`.
pub open spec fn acks_before(log: Seq<TlsCall>, f: u64) -> bool {
    forall|i: int, a: quic::ack::SpecAck| 0 <= i < log.len() && log[i] is Got && log[i]->Got_p.kind is OneRtt
        && #[trigger] log[i]->Got_p.frames.contains(quic::frame::SpecFrame::Ack(a)) ==> a.largest < f
}

/// No packet of the key phase `k`, which is not the first, was opened.
pub open spec fn gen_unmet(k: SpecKeyPhase) -> bool {
    k.gen >= 1 && forall|z: (u64, nat)| #[trigger] k.rx.contains(z) ==> z.1 < k.gen
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a key update prior to having confirmed
//# the handshake (Section 4.1.2).  An endpoint MUST NOT initiate a
//# subsequent key update unless it has received an acknowledgment for a
//# packet that was sent protected with keys from the current key phase.
/// Why no update of the key phase `k` is possible: the handshake is not `done`; or the client has acknowledged no packet of the phase, by
/// what the log's packets say; or it has sent none, so that the old keys are still needed.
pub open spec fn gen_out(log: Seq<TlsCall>, done: bool, k: SpecKeyPhase) -> bool {
    ||| !done
    ||| gen_unmet(k)
    ||| k.first_tx is None
    ||| k.first_tx matches Some(f) && acks_before(log, f)
}

/// A key phase at its limit that cannot be followed by an update of ours is so for one of the RFC's reasons.
#[verifier::opaque]
pub open spec fn gen_told(v: SpecQuicServer, now: u64) -> bool {
    v.kp matches Some(k) ==> k.sent >= ku_close_at() && !qs_may(v, k, now) ==> gen_out(v.log, v.tls.hs.phase is Complete, k)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If the total number of received packets that fail
//# authentication within the connection, across all keys, exceeds the
//# integrity limit for the selected AEAD, the endpoint MUST immediately
//# close the connection with a connection error of type
//# AEAD_LIMIT_REACHED and not process any more packets.
/// The close step (rule 6's first fact, and its converse): when due on an open connection, the glue closes it with
/// AEAD_LIMIT_REACHED (`H3ServerApi::close`), allowed by the acceptance clause; otherwise nothing moves. Nothing is
/// processed after: the walk opens nothing past the limit (`open_from_kp`), and no 1-RTT packet is sealed past the
/// confidentiality limit (`protect_keyed_kp`).
pub open spec fn qs_aead_close(old: SpecQuicServer, new: SpecQuicServer, now: u64) -> bool {
    if qs_close_due(old, now) && old.h3s.conn.v_phase_spec() is Open {
        &&& conn_step_close(old.h3s.conn, new.h3s.conn, AEAD_LIMIT_REACHED, false, Seq::empty(), now)
        &&& closed_with(old.h3s.conn, new.h3s.conn, false, AEAD_LIMIT_REACHED)
        &&& h3s_conn_only(old.h3s, new.h3s)
        &&& new == (SpecQuicServer { h3s: new.h3s, ..old })
        &&& allowed_qs_aead_err(old.failed_lh, old.kp, old.kp is Some && qs_may(old, old.kp->Some_0, now))
        &&& gen_told(old, now)
    } else {
        new == old
    }
}

/// The glue's closes before a poll: AEAD_LIMIT_REACHED's (`qs_aead_close`), or else INTERNAL_ERROR's for a full table of packets sent with a
/// PATH_RESPONSE or HANDSHAKE_DONE owed (`conn_table_stuck`). RFC 9000 §8.2.2 lets only congestion control delay a response, and with
/// every record in flight none is free to send it in: the connection ends.
pub open spec fn qs_poll_close(old: SpecQuicServer, new: SpecQuicServer, now: u64) -> bool {
    if conn_table_stuck(old.h3s.conn) && !qs_close_due(old, now) {
        &&& conn_step_close(old.h3s.conn, new.h3s.conn, INTERNAL_ERROR, false, Seq::empty(), now)
        &&& closed_with(old.h3s.conn, new.h3s.conn, false, INTERNAL_ERROR)
        &&& h3s_conn_only(old.h3s, new.h3s)
        &&& new == (SpecQuicServer { h3s: new.h3s, ..old })
        &&& gen_told(old, now)
    } else {
        qs_aead_close(old, new, now)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# Endpoints MUST initiate a key update
//# before sending more protected packets than the confidentiality limit
//# for the selected AEAD permits.
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.3
//# An endpoint MUST initiate a key update (Section 6) prior to exceeding any limit set for the AEAD that is in use.
/// Our key update when due and permitted (`KeyPhaseApi::initiate`; ruling CONN-IF2-R2), the secrets one phase on. Only an open
/// connection updates: the packet that ends one is not processed, so no acknowledgment in it permits an update (§6.1), and a
/// connection that is over has only its close to send, which past the limit is not sealed (§6.6).
pub open spec fn qs_initiate(v: SpecQuicServer, now: u64) -> SpecQuicServer {
    if v.h3s.conn.v_phase_spec() is Open && v.kp is Some && ku_due(v.kp->Some_0) && qs_may(v, v.kp->Some_0, now) {
        SpecQuicServer {
            kp: Some(rotated(v.kp->Some_0, qs_nn(v), now, v.h3s.conn.v_pto_spec())),
            sec: Some(sec_next(v.sec->Some_0)),
            ..v
        }
    } else {
        v
    }
}

/// The keys `transmit` seals with: our update, when one is due, is made with the first datagram it protects, so that the
/// client can see it; a call that sends nothing updates nothing.
pub open spec fn qs_updated(v: SpecQuicServer, now: u64, sends: bool) -> SpecQuicServer {
    if sends {
        qs_initiate(v, now)
    } else {
        v
    }
}

// ---- timers ----------------------------------------------------------------------------------------------------------

/// The key phase's deadline (§6.5's previous keys).
pub open spec fn qs_kp_deadline(v: SpecQuicServer) -> Option<u64> {
    if v.kp is Some {
        kp_deadline(v.kp->Some_0)
    } else {
        None
    }
}

/// `kp_timeout_step`'s new state (`lemma_kp_timeout_next`, fill P4D-QSG).
pub open spec fn kp_timeout_next(k: SpecKeyPhase, now: u64) -> SpecKeyPhase {
    if k.prev_rx is Some && kp_prev_due(k, now) {
        SpecKeyPhase { prev_rx: None, ..k }
    } else {
        k
    }
}

/// `next_timeout`'s clause with the key phase (fill P4D-QSG puts it in place of `next_timeout_ok(conn, r)`):
/// `next_timeout_ok`'s three facts, the key phase's deadline covered too, and `r` later than `now` once the key
/// phase's deadline is; with no key-phase deadline, `next_timeout_ok` itself.
pub open spec fn qs_next_timeout_kp(v: SpecQuicServer, r: Option<u64>) -> bool {
    let c = v.h3s.conn;
    let kd = qs_kp_deadline(v);
    &&& c.v_timers_cover(r)
    &&& c.v_rec_armed(r)
    // a Closed connection has no deadline (`v_timers_cover`: `r` is None): its state is discarded, RFC 9000 §10.2
    &&& (!(c.v_phase_spec() is Closed) ==> (kd matches Some(t) ==> r matches Some(m) && m <= t))
    &&& forall|now: u64| #[trigger] c.v_timers_later(now) && c.v_acks_later(now) && later(kd, now) ==> later(r, now)
    &&& kd is None ==> next_timeout_ok(c, r)
}

/// `on_timeout`'s key-phase step: the previous keys dropped at their deadline (§6.5), so the deadline left is later
/// than `now`; then the key slots' sync.
pub open spec fn qs_kp_timeout(old: SpecQuicServer, new: SpecQuicServer, now: u64) -> bool {
    &&& new.kp == kp_synced(
        new.keys,
        if old.kp is Some {
            Some(kp_timeout_next(old.kp->Some_0, now))
        } else {
            None
        },
    )
    &&& new.sec == sec_synced(new.keys, old.sec)
    &&& later(qs_kp_deadline(new), now)
}

// ---- transmit --------------------------------------------------------------------------------------------------------

/// `qs_ensures_transmit` with the key phase: `out` is `rfc_protect_datagram_kp` of the logged datagram under the keys
/// and key phase held, and the key phase is its result (then the sync).
pub open spec fn qs_ensures_transmit_kp(
    old: SpecQuicServer,
    new: SpecQuicServer,
    now: u64,
    out1: Seq<u8>,
    r: Option<PathId>,
) -> bool {
    &&& v_crypto_held_ok(new.v_conn_spec())
    &&& new.v_one_rtt_forgotten()
    &&& (r matches Some(q) ==> {
        let l = new.v_conn_spec().v_out_log().last();
        let pr = rfc_protect_datagram_kp(l, old.keys, old.kp);
        &&& new.v_conn_spec().v_out_log() == old.v_conn_spec().v_out_log().push(l)
        &&& l.path == q
        &&& out1 == pr.0
        &&& new.kp == kp_synced(new.keys, pr.1)
        &&& out1.len() <= out_datagram_len(l) <= MAX_DATAGRAM
        &&& v_transmit_ok(old.v_conn_spec(), new.v_conn_spec(), l)
    })
    &&& r is None ==> out1 == Seq::<u8>::empty() && new.v_conn_spec().v_out_log() == old.v_conn_spec().v_out_log()
        && new.v_conn_spec().v_acks_later(now) && new.kp == kp_synced(new.keys, old.kp)
    &&& now < u64::MAX && old.v_conn_spec().v_timers_later(now) ==> new.v_conn_spec().v_timers_later(now)
    &&& v_drained_kept(new.v_conn_spec(), old.v_conn_spec())
}

/// `transmit_step`'s poll and protection from `m` (the state after the key update and the AEAD close).
#[verifier::opaque]
pub open spec fn qs_tx_kp(m: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>) -> bool {
    &&& qs_ensures_transmit_kp(m, new, now, out, r)
    &&& new == (SpecQuicServer { h3s: new.h3s, keys: new.keys, kp: new.kp, sec: new.sec, ..m })
    &&& new.sec == sec_synced(new.keys, m.sec)
    &&& exists|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (r is Some
        <==> dg is Some) && (dg matches Some(x) ==> r == Some(x.path))
}

// ---- receive and accept ----------------------------------------------------------------------------------------------

/// No packet of the datagram `d` opened under the keys `o` holds.
pub open spec fn opened_none(o: SpecQuicServer, d: Seq<u8>, now: u64) -> bool {
    let r = rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
    let w = quic::api_spec::pipe_step::pass_cx(o.h3s.conn, o.keys, qs_nn(o), d, 0, now, Seq::empty());
    r.0.packets.len() == 0 && quic::api_spec::passes_flat::all_bad(quic::api_spec::passes_flat::all_from(w, r.0.end, r.1, r.2))
}

/// Such a datagram brings the handshake no byte, so the datagram kept stays (`stash_after`, `qsg/stash.rs`).
pub open spec fn unopened_stood(o: SpecQuicServer, s: SpecQuicServer, d: Seq<u8>, now: u64) -> bool {
    o.stash is Some && hs_waits(s) && opened_none(o, d, now) ==> crypto_stood(o, s)
}

/// Without the 1-RTT keys before the datagram, its first pass left the handshake's path alone in the table of a connection
/// still open.
pub open spec fn young_first(old: SpecQuicServer, s1: SpecQuicServer) -> bool {
    !old.v_conn_spec().v_live(PacketKind::OneRtt) && s1.h3s.conn.v_phase_spec() is Open
        ==> forall|x: PathId| #[trigger] s1.h3s.conn.paths.paths.has(x) ==> x == old.h3s.conn.hs.hs_path
}

/// `receive_mid` with the key phase: the pipeline opens under the key phase (`h3s_step_receive_kp`), as does the
/// refeed; TLS's steps and `settle` open nothing (`qs_kp_glue`); AEAD_LIMIT_REACHED closes when due before `settle`
/// (`s3c`).
pub open spec fn receive_mid_kp(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
    s2b: SpecQuicServer,
    s3: SpecQuicServer,
    s3c: SpecQuicServer,
) -> bool {
    // the pipeline, under the keys and key phase held before the datagram
    &&& h3s_step_receive_kp(
        old.h3s,
        old.keys,
        old.kp,
        old.failed_lh,
        qs_nn(old),
        d,
        path,
        now,
        r.conn,
        s1.h3s,
        s1.kp,
        s1.failed_lh,
    )
    &&& s1.sec == sec_after(old.kp, s1.kp, old.sec)
    &&& s1 == (SpecQuicServer { h3s: s1.h3s, kp: s1.kp, sec: s1.sec, failed_lh: s1.failed_lh, log: s1.log, ..old })
    // each packet it processed is entered in the log
    &&& rx_logged(old, s1, d)
    // ... with what each made of loss recovery and the paths, one after another (row mm-rec-paths)
    &&& super::qs_ran::conn_moved(old.h3s.conn, s1.h3s.conn, old.log, s1.log, path)
    // RFC 9000 §9: before the handshake is complete the pass leaves the handshake's path alone in the table
    &&& young_first(old, s1)
    // RFC 9000 §12.3: the pipeline's records of packet numbers are those of the packets logged.
    &&& s1.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::refusals::rec_tied(s1.h3s.conn)
    // ... at the place in the datagram where the walk found it
    &&& super::qs_drops::rx_placed(old, s1, d, path, now, r.conn)
    // TLS's step on the CRYPTO bytes the datagram added; it keeps the stash
    &&& qs_ensures_tls_step(s1, s2, now, r, feed_max(d))
    &&& s2.stash == s1.stash
    &&& qs_kp_glue(s1, s2)
    // if TLS closed the connection, the log says why
    &&& super::tls_broke::tls_told(s1, s2)
    // the refeed, once TLS completed on this datagram
    &&& if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        &&& super::qs_second::mid_sound(s2)
        &&& qs_ensures_refeed(s2, s3, d, path, now, r, feed_max(d))
        &&& h3s_step_refeed_kp(
            s2.h3s,
            s2.keys,
            s2.kp,
            s2.failed_lh,
            qs_nn(s2),
            d,
            path,
            now,
            r.refeed,
            s2b.h3s,
            s2b.kp,
            s2b.failed_lh,
        )
        &&& s2b.sec == sec_after(s2.kp, s2b.kp, s2.sec)
        &&& s2b == (SpecQuicServer { h3s: s2b.h3s, kp: s2b.kp, sec: s2b.sec, failed_lh: s2b.failed_lh, log: s2b.log, ..s2 })
        &&& rx_logged(s2, s2b, d)
        &&& super::qs_ran::conn_moved(s2.h3s.conn, s2b.h3s.conn, s2.log, s2b.log, path)
        &&& s2b.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::refusals::rec_tied(s2b.h3s.conn)
        // under the 1-RTT keys alone
        &&& super::qs_late::only_app(s2.log, s2b.log)
        &&& exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(
            s2b,
            s3,
            Level::OneRtt,
            now,
            r,
            true,
            feed_max(d),
            ok,
            w,
            wb,
        )
        &&& qs_kp_glue(s2b, s3)
        &&& super::tls_broke::tls_told(s2b, s3)
        &&& s3.stash == s2.stash
    } else {
        s2b == s2 && s3 == s2
    }
    // §6.6: AEAD_LIMIT_REACHED when due
    &&& qs_aead_close(s3, s3c, now)
    // the stash (D13), which the server may also give up (RFC 9001 §5.7 leaves keeping it to us), then `settle`
    &&& new.stash == stash_after(old, s3c, d, path) || new.stash is None
    &&& unopened_stood(old, s3c, d, now)
    &&& qs_ensures_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev)
    &&& qs_kp_glue(s3c, new)
}

/// Whether a pump refeeds the stash (D13): its CRYPTO feed completed TLS (1-RTT not live before it, live after) on a
/// connection still open that holds one.
pub open spec fn pump_refeeds(old: SpecQuicServer, s2: SpecQuicServer) -> bool {
    &&& !old.v_conn_spec().v_live(PacketKind::OneRtt)
    &&& s2.v_conn_spec().v_live(PacketKind::OneRtt)
    &&& s2.v_conn_spec().v_phase_spec() is Open
    &&& old.stash is Some
}

/// The stash's refeed in a pump, from `s2` (the CRYPTO feed's state) to `s3c`: `receive_mid_kp`'s refeed half and
/// AEAD_LIMIT_REACHED's check, or nothing of the key phase.
pub open spec fn pump_refeed_kp(
    refed: bool,
    stash: Option<(Seq<u8>, PathId)>,
    s2: SpecQuicServer,
    now: u64,
    r: SpecRand,
    s2b: SpecQuicServer,
    s3: SpecQuicServer,
    s3c: SpecQuicServer,
) -> bool {
    if refed {
        &&& h3s_step_refeed_kp(
            s2.h3s,
            s2.keys,
            s2.kp,
            s2.failed_lh,
            qs_nn(s2),
            stash->Some_0.0,
            stash->Some_0.1,
            now,
            r.refeed,
            s2b.h3s,
            s2b.kp,
            s2b.failed_lh,
        )
        &&& s2b.sec == sec_after(s2.kp, s2b.kp, s2.sec)
        &&& s2b == (SpecQuicServer {
            h3s: s2b.h3s,
            kp: s2b.kp,
            sec: s2b.sec,
            failed_lh: s2b.failed_lh,
            log: s2b.log,
            stash: None,
            ..s2
        })
        &&& rx_logged(s2, s2b, stash->Some_0.0)
        &&& qs_kp_glue(s2b, s3)
        &&& quic::conn::conn_cids_by(s2b.h3s.conn, s3c.h3s.conn, qs_rand_cids(r))
        &&& super::tls_broke::tls_told(s2b, s3)
        &&& qs_aead_close(s3, s3c, now)
        // it is kept no longer
        &&& s3c.stash is None
    } else {
        s2b == s2 && s3 == s2 && s3c == (SpecQuicServer { stash: s3c.stash, ..s2 })
    }
}

/// `pump_step`'s key phase: `backlog_step`, the CRYPTO feed and `settle` open and seal nothing (`qs_kp_glue`); only the
/// stash's refeed, once TLS completes in this pump, opens packets under it.
pub open spec fn pump_mid_kp(
    old: SpecQuicServer,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    s2: SpecQuicServer,
    s2b: SpecQuicServer,
    s3: SpecQuicServer,
    s3c: SpecQuicServer,
) -> bool {
    &&& s2.stash == old.stash
    &&& qs_kp_glue(old, s2)
    &&& super::tls_broke::tls_told(old, s2)
    &&& pump_refeed_kp(pump_refeeds(old, s2), old.stash, s2, now, r, s2b, s3, s3c)
    &&& qs_kp_glue(s3c, new)
    &&& quic::conn::conn_cids_by(s3c.h3s.conn, new.h3s.conn, qs_rand_cids(r))
    // h3's pump closes for h3's reasons alone
    &&& super::tls_broke::aside_told(s3c, new) && !super::tls_broke::closes_aead(s3c, new)
    // no refeed: the key phase and its secrets kept, forgotten only with the 1-RTT keys (`kp_synced`, `sec_synced`), or
    // installed with them; always so once 1-RTT is complete
    &&& !pump_refeeds(old, s2) ==> qs_kp_glue(old, new)
    &&& new.stash == s3c.stash
}

/// What `accept_mid_kp` says of the states in the middle of the call, each fact at hand.
#[verifier::opaque]
pub open spec fn born_told(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    tp: TransportParams,
    q: SpecQuicServer,
    ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>,
    c: SpecConn,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
) -> bool {
    &&& quic::api_spec::pipe_step::accept_datagram_step(d, path, now, r.conn, tp, k, Some(c))
    &&& s1.h3s.conn == c
    &&& super::tls_broke::born_clean(s1)
    &&& born_logged(s1, d)
    &&& super::qs_ensures::qs_ensures_tls_step(s1, s2, now, r, d.len())
    &&& qs_kp_glue(s2, q)
    &&& super::qs_ensures::qs_ensures_settle(s2, q, Seq::empty(), ev)
}

/// `accept_mid` with the key phase: the accepting datagram's failures counted, in all its passes (`accept_counted`), no key phase until
/// TLS installs the 1-RTT keys.
#[verifier::opaque]
pub open spec fn accept_mid_kp(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    tp: TransportParams,
    q: SpecQuicServer,
    ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>,
    c: SpecConn,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
) -> bool {
    &&& super::qs_step::accept_mid(d, path, now, r, tp, q, ev, k, c, s1, s2)
    &&& s1.kp is None && s1.sec is None && accept_counted(d, path, now, r.conn, tp, k, c, s1.failed_lh)
    // the datagram's packets are entered in the log
    &&& born_logged(s1, d)
    &&& born_told(d, path, now, r, tp, q, ev, k, c, s1, s2)
    &&& qs_kp_glue(s1, s2)
    &&& super::tls_broke::tls_told(s1, s2)
    &&& qs_kp_glue(s2, q)
}

/// `kp_timeout_step` names one successor.
pub proof fn lemma_kp_timeout_next(o: SpecKeyPhase, n: SpecKeyPhase, now: u64)
    ensures
        kp_timeout_step(o, n, now) <==> n == kp_timeout_next(o, now),
{
}

} // verus!
