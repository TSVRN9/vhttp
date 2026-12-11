//! The QUIC-TLS glue (RFC 9001 §4): `ServerHandshake` drives a `Connection` inside an `H3Server`.
//! After the pipeline hands a datagram's packets to the connection, the CRYPTO bytes of each level
//! go to TLS, and TLS's events go back in order: `Send` to the CRYPTO streams, `Secrets` to the
//! key slots, `PeerParams` to the connection's transport parameters, `Complete` to the handshake's
//! end, an error to CONNECTION_CLOSE. A key slot is emptied in the same call in which the
//! connection discards its space.
use vstd::prelude::*;

mod accept;
mod app;
mod backlog;
mod glue;
mod parts;
mod receive;
mod refusal_eq;
mod test_support;

use parts::*;

use crate::keys::*;
use h3::message::Response;
use quic::aead::*;
use quic::codes::{INTERNAL_ERROR, MAX_CID_LEN, PROTOCOL_VIOLATION, TRANSPORT_PARAMETER_ERROR};
#[allow(unused_imports)]
use quic::crypto_stream::MAX_CRYPTO_BUFFER;
use quic::datagram::PathId;
use quic::CapVec;
#[allow(unused_imports)]
use quic::conn::*;
#[allow(unused_imports)]
use quic::datagram::*;
use quic::h3_server::*;
// Used only in contracts, which a plain `cargo build` erases.
#[allow(unused_imports)]
use quic::idq::IDQ_CAP;
#[allow(unused_imports)]
use quic::ring::MAX_RECV_WINDOW;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use quic::pipeline::{accept_datagram, initial_dcid, refeed_one_rtt};
use quic::pipeline::{accept_datagram_b, refeed_one_rtt_b};
use byteq::budget::{tick, Budget};
#[allow(unused_imports)]
use quic::protect::*;
use quic::route::CidUpdate;
use quic::tp::*;
use tls::codes::{CRYPTO_ERROR_BASE, TLS_RAND_LEN};
use tls::config::*;
use tls::flight::*;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use tls::flight_s::evs_view;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use tls::api::allowed_tls_err;
#[allow(unused_imports)]
use tls::server::*;

verus! {

broadcast use quic::conn::lemma_rs_kept_measure;

/// Fresh randomness for one `accept` or `receive`, filled by the shell: `conn` for the pipeline,
/// `refeed` for `refeed_one_rtt`, `complete` for `on_handshake_complete`, `tls` for `on_crypto`
/// (the ECDHE scalar and the PSS salt, so no derived `Debug`). No array goes to two `Connection`
/// calls, except in `accept`: `conn` goes through `accept_datagram` to both `Connection::accept`
/// and `Connection::on_datagram`, which draw disjoint parts of it (`accept` uses `[0..24]`; on the
/// accepting datagram `on_datagram` draws neither the PATH_CHALLENGE part nor the spin bit).
pub struct Rand {
    pub conn: [u8; RAND_LEN],
    pub refeed: [u8; RAND_LEN],
    pub complete: [u8; RAND_LEN],
    pub tls: [u8; TLS_RAND_LEN],
}

/// The glue's TLS calls, logged (ghost).
pub enum TlsCall {
    /// `on_crypto` was given bytes of `level` while TLS received at `current`.
    Fed { level: Level, current: Level },
    /// Keys above `lower` were installed with `unread` bytes left at `lower`.
    KeyChange { lower: Level, unread: nat },
}

/// The most CRYPTO bytes one `feed` hands TLS: at least a UDP payload, so a datagram's own bytes always fit.
pub const MAX_FEED: usize = 0x1_0000;

/// Every level holds at most `x` positions more than `crypto_held_ok` allows: what a datagram of `x` bytes may add.
spec fn held_ok_plus(c: Connection, x: nat) -> bool {
    forall|k: PacketKind| #[trigger] c.crypto_held(k) <= MAX_CRYPTO_BUFFER + x
}

/// Every level's positions held plus slot nodes within D6's slot bound (`crypto_held_ok`'s last clause).
spec fn loads_ok(c: Connection) -> bool {
    forall|k: PacketKind| #[trigger] c.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD
}

/// One level's discard: the CRYPTO store's retire (a join onto the slot, `avl::join2`, heights at most 126) and the
/// send context's (`SendStream::retire`, its queue's buffers, `c_sfree()`); a store's retire alone is within it.
pub open spec fn c_retire() -> nat {
    quic::avl::c_join2() * 127 + 1 + quic::send_stream::c_sfree()
}

/// The two retires of the call that completes the handshake (Initial's and Handshake's discard), else none.
spec fn c_done(c: Connection, o: Connection) -> nat {
    if !o.live(PacketKind::OneRtt) && c.live(PacketKind::OneRtt) {
        2 * c_retire()
    } else {
        0
    }
}

/// `c_done`'s input-only bound (T17-template (b)): the retires a call from `o` may still owe.
spec fn c_done_pre(o: Connection) -> nat {
    if !o.live(PacketKind::OneRtt) {
        2 * c_retire()
    } else {
        0
    }
}

/// One space's budgeted discard (`Connection::discard_b`): `c_retire` and the recovery state's discard
/// (`RecSpaces::discard_b`, RFC 9002 §6.4; QC-6a2).
pub open spec fn c_disc_b() -> nat {
    quic::conn::c_disc()
}

/// `c_done` on the budgeted chain: the two discards of the call that completes the handshake, else none.
spec fn c_done_b(c: Connection, o: Connection) -> nat {
    if !o.live(PacketKind::OneRtt) && c.live(PacketKind::OneRtt) {
        2 * c_disc_b()
    } else {
        0
    }
}

/// `c_done_b`'s input-only bound (T17-template (b)).
spec fn c_done_pre_b(o: Connection) -> nat {
    if !o.live(PacketKind::OneRtt) {
        2 * c_disc_b()
    } else {
        0
    }
}

/// A refeed of the stash (at most a UDP payload) costs at most its pipeline half and its 1-RTT read at that size.
proof fn lemma_refeed_cost(c: nat, n: nat)
    requires
        n <= MAX_UDP_PAYLOAD,
        c <= c_pipe(n) + 19 * n + 5609,
    ensures
        c <= c_pipe(MAX_UDP_PAYLOAD as nat) + 19 * MAX_UDP_PAYLOAD + 5609,
{
    lemma_pipe_mono(n, MAX_UDP_PAYLOAD as nat);
}

/// D6's step: from `o` within `crypto_held_ok`, at most `g <= MAX_UDP_PAYLOAD` more positions at each level still
/// taking frames (whose slot is empty), none elsewhere: every level within the slot bound.
proof fn lemma_loads_step(c: Connection, o: Connection, g: nat)
    requires
        o.wf(),
        crypto_held_ok(o),
        g <= MAX_UDP_PAYLOAD,
        forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k) + (if crypto_open_level(o, k) {
            g
        } else {
            0
        }),
    ensures
        loads_ok(c),
{
    Connection::lemma_held_facts(o);
    assert forall|k: PacketKind| #[trigger] c.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
        assert(o.crypto_held(k) <= MAX_CRYPTO_BUFFER);
        assert(o.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
        if crypto_open_level(o, k) {
            assert(o.crypto_td(k) == 0);
        }
    }
}

pub open spec fn level_rank(l: Level) -> nat {
    match l {
        Level::Initial => 0,
        Level::Handshake => 1,
        Level::OneRtt => 2,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# *  If the packet is from a previously installed encryption level, it
//# MUST NOT contain data that extends past the end of previously
//# received data in that flow.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# Implementations MUST treat any
//# violations of this requirement as a connection error of type
//# PROTOCOL_VIOLATION.
/// Some byte at or past `end` of level `k`'s CRYPTO stream arrived in a CRYPTO frame.
spec fn past_received(c: Connection, k: PacketKind, end: nat) -> bool {
    exists|p: nat| p >= end && #[trigger] c.crypto_received(k, p)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# *  If the packet is from a previously installed encryption level, it
//# MUST NOT contain data that extends past the end of previously
//# received data in that flow.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# Implementations MUST treat any
//# violations of this requirement as a connection error of type
//# PROTOCOL_VIOLATION.
/// `superseded`'s refusal: TLS has left Initial, and Initial CRYPTO data arrived at or past
/// `init_end`, the end of the Initial data received before the key change.
spec fn superseded_allowed_err(s: QuicServer) -> bool {
    !(s.level is Initial) && past_received(s.conn_spec(), PacketKind::Initial, s.init_end as nat)  // rfc-quantity: s.conn_spec(): the server's QUIC connection (QuicServer::conn_spec is h3.conn_spec()), whose CRYPTO receive history past_received reads: the flow of RFC 9001 §4.1.3
}

/// `superseded_allowed_err` is not vacuous: nothing received past `init_end`.
proof fn lemma_superseded_allowed_err_rejects(s: QuicServer)
    requires
        forall|p: nat| #[trigger] s.conn_spec().crypto_received(PacketKind::Initial, p) ==> p < s.init_end,
    ensures
        !superseded_allowed_err(s),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
//# An endpoint MUST treat receipt of a transport parameter with an
//# invalid value as a connection error of type
//# TRANSPORT_PARAMETER_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
//# An endpoint MUST treat the absence of the
//# initial_source_connection_id transport parameter from either endpoint
//# or the absence of the original_destination_connection_id transport
//# parameter from the server as a connection error of type
//# TRANSPORT_PARAMETER_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
//# An endpoint MUST treat the following as a connection error of type
//# TRANSPORT_PARAMETER_ERROR or PROTOCOL_VIOLATION:
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
//# a mismatch between values received from a peer in these transport
//# parameters and the value sent in the corresponding Destination or
//# Source Connection ID fields of Initial packets.
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2
//# Endpoints that receive a version 1 long header with a
//# value larger than 20 MUST drop the packet.
/// The client's transport parameters `b` are refusable on `c` with TRANSPORT_PARAMETER_ERROR: they
/// do not parse (`allowed_tp_err`), or their initial_source_connection_id is absent or not the
/// Source Connection ID of the client's first Initial. A parse error carries the §17.2 bound: `c`'s
/// ID is at most 20 bytes, so `allowed_tp_err`'s over-20 disjunct is a §7.3 mismatch
/// (`lemma_long_cid_mismatch`).
spec fn tp_allowed_err(c: Connection, b: Seq<u8>) -> bool {
    match rfc_transport_params(b, true) {
        Err(_) => allowed_tp_err(b) && c.client_scid_spec().len() <= MAX_CID_LEN,  // rfc-quantity: c.client_scid_spec(): the Source Connection ID field of the client's first Initial (RFC 9000 §7.3), tied by Connection::accept's ensures client_scid_spec() == first.scid@ (T5-M8' kills a re-anchor); its length bound <= 20 is §17.2's receiver rule via HandshakeIds::wf (Connection::client_scid_len)
        Ok(t) => t.initial_source_connection_id != Some(c.client_scid_spec()),  // rfc-quantity: c.client_scid_spec(): the Source Connection ID field of the client's first Initial (RFC 9000 §7.3), as on the Err arm
    }
}

/// The end of the Initial data `c` has received (RFC 9001 §4.1.3): every received byte is below
/// it, and the byte before it was received. `init_end` is set from it when TLS leaves Initial.
fn initial_end(c: &Connection) -> (r: u64)
    requires
        c.wf(),
    ensures
        r == c.crypto_end_spec(PacketKind::Initial),
        forall|p: nat| #[trigger] c.crypto_received(PacketKind::Initial, p) ==> p < r,
        r > 0 ==> c.crypto_received(PacketKind::Initial, (r - 1) as nat),
{
    c.crypto_end(PacketKind::Initial)
}

/// Under `tp_allowed_err`'s bound, a connection ID over 20 bytes is not the client's (§7.3 mismatch).
proof fn lemma_long_cid_mismatch(c: Connection, v: Seq<u8>)
    requires
        c.client_scid_spec().len() <= MAX_CID_LEN,
        v.len() > MAX_CID_LEN,
    ensures
        Some(v) != Some(c.client_scid_spec()),
{
}

/// `tp_allowed_err` is not vacuous: the client's own SCID as its initial_source_connection_id.
proof fn lemma_tp_allowed_err_rejects(c: Connection)
    requires
        c.client_scid_spec() == seq![0xabu8],
    ensures
        !tp_allowed_err(c, seq![0x0fu8, 0x01u8, 0xabu8]),
{
    lemma_allowed_tp_err_rejects();
}

fn rank(l: Level) -> (r: u8)
    ensures
        r == level_rank(l),
{
    match l {
        Level::Initial => 0,
        Level::Handshake => 1,
        Level::OneRtt => 2,
    }
}

/// The packet space of TLS level `l`.
pub open spec fn level_kind(l: Level) -> PacketKind {
    match l {
        Level::Initial => PacketKind::Initial,
        Level::Handshake => PacketKind::Handshake,
        Level::OneRtt => PacketKind::OneRtt,
    }
}

fn kind(l: Level) -> (k: PacketKind)
    ensures
        (k is OneRtt) == (l is OneRtt),
        k == level_kind(l),
{
    match l {
        Level::Initial => PacketKind::Initial,
        Level::Handshake => PacketKind::Handshake,
        Level::OneRtt => PacketKind::OneRtt,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-16
//# This means that integers are encoded on 1, 2, 4, or 8 bytes and can
//# encode 6-, 14-, 30-, or 62-bit values, respectively.
//= https://www.rfc-editor.org/rfc/rfc9000#section-20.1
//# INTERNAL_ERROR (0x01):  The endpoint encountered an internal error
//# and cannot continue with the connection.
/// The close code `report` passes to the connection.
spec fn report_code(code: u64) -> u64 {
    if code <= 0x3fff_ffff_ffff_ffff { code } else { INTERNAL_ERROR }  // rfc-quantity: code: the error code of the close, a 62-bit QUIC error code (RFC 9000 §20) or an alert's (RFC 9001 §4.8)
}

/// `close` with no reason.
#[verifier::spinoff_prover]
fn shut(c: &mut Connection, code: u64, now: u64)
    requires
        old(c).wf(),
        old(c).settled(),
        code <= 0x3fff_ffff_ffff_ffff,
    ensures
        final(c).budgeted() == old(c).budgeted(),
        Connection::rs_kept(*old(c), *final(c)),
        final(c).wf(),
        final(c).settled(),
        final(c).out_log() == old(c).out_log(),
        old(c).phase_spec() is Open ==> final(c).phase_spec() is Closing
            && final(c).close_spec() == Some((false, code, Seq::<u8>::empty())),
        !(old(c).phase_spec() is Open) ==> final(c).phase_spec() == old(c).phase_spec()
            && final(c).close_spec() == old(c).close_spec(),
        final(c).crypto_kept(*old(c)),
        final(c).rx_measure() <= old(c).rx_measure(),
{
    reveal(wf_stash);
    reveal(wf_phase);
    reveal(wf_fed);
    reveal(wf_init);
    reveal(wf_log);
    reveal(wf_hs);
    reveal(wf_h3);
    let none: Vec<u8> = Vec::new();
    c.close(code, false, none.as_slice(), now);
    proof {
        c.lemma_keeps_crypto(*old(c));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.8
//# A TLS alert is converted into a QUIC connection error.  The
//# AlertDescription value is added to 0x0100 to produce a QUIC error
//# code from the range reserved for CRYPTO_ERROR; see Section 20.1 of
//# [QUIC-TRANSPORT].  The resulting value is sent in a QUIC
//# CONNECTION_CLOSE frame of type 0x1c.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.8
//# As QUIC provides
//# alternative mechanisms for connection termination and the TLS
//# connection is only closed if an error is encountered, a QUIC endpoint
//# MUST treat any alert from TLS as if it were at the "fatal" level.
//= https://www.rfc-editor.org/rfc/rfc8446#section-6.2
//# Upon transmission or
//# receipt of a fatal alert message, both parties MUST immediately close
//# the connection.
//= https://www.rfc-editor.org/rfc/rfc8446#section-6.2
//# Whenever an implementation encounters a fatal error condition, it
//# SHOULD send an appropriate fatal alert and MUST close the connection
//# without sending or receiving any additional data.
//= https://www.rfc-editor.org/rfc/rfc8446#section-6.2
//# The phrases "terminate the connection with an X
//# alert" and "abort the handshake with an X alert" mean that the
//# implementation MUST send alert X if it sends any alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-6
//# Upon receiving an error alert, the TLS implementation
//# SHOULD indicate an error to the application and MUST NOT allow any
//# further data to be sent or received on the connection.
// Every TLS error is passed to a close, and the ensures pins its code: the alert as CRYPTO_ERROR_BASE + alert,
// which is how QUIC sends alert X; a transport code (0x0a, 0x0d) as it is; anything past VARINT_MAX as
// INTERNAL_ERROR. `tampered_finished_0x133`, `error_ranges` and `a2_closes_0x178` are regression checks.
// The closing state sends only CONNECTION_CLOSE (3d). The quoted sentence is about
// receiving an error alert, whose QUIC image is a peer CONNECTION_CLOSE: conn.rs enters draining,
// which sends and processes nothing (RFC 9000 §10.2.2). `on_crypto` also returns transport codes
// (0x0a, 0x0d), which close as they are.
//= https://www.rfc-editor.org/rfc/rfc8446#section-6
//= type=exception
//= reason=QUIC carries no TLS alert records (RFC 9001 §4.8): our alerts become CONNECTION_CLOSE codes, and the peer's close is a CONNECTION_CLOSE whatever its code.
//# All the alerts listed in Section 6.2 MUST be sent with
//# AlertLevel=fatal and MUST be treated as error alerts when received
//# regardless of the AlertLevel in the message.
//= https://www.rfc-editor.org/rfc/rfc8446#section-6
//= type=exception
//= reason=QUIC carries no TLS alert records (RFC 9001 §4.8): our alerts become CONNECTION_CLOSE codes, and the peer's close is a CONNECTION_CLOSE whatever its code.
//# Unknown Alert types
//# MUST be treated as error alerts.
/// TLS failed with `code`: close.
#[verifier::spinoff_prover]
fn report(c: &mut Connection, code: u64, now: u64)
    requires
        old(c).wf(),
        old(c).settled(),
    ensures
        final(c).budgeted() == old(c).budgeted(),
        Connection::rs_kept(*old(c), *final(c)),
        final(c).wf(),
        final(c).settled(),
        final(c).out_log() == old(c).out_log(),
        old(c).phase_spec() is Open ==> final(c).phase_spec() is Closing
            && final(c).close_spec() == Some((false, report_code(code), Seq::<u8>::empty())),
        !(old(c).phase_spec() is Open) ==> final(c).phase_spec() == old(c).phase_spec()
            && final(c).close_spec() == old(c).close_spec(),
        final(c).crypto_kept(*old(c)),
        final(c).rx_measure() <= old(c).rx_measure(),
{
    reveal(wf_stash);
    reveal(wf_phase);
    reveal(wf_fed);
    reveal(wf_init);
    reveal(wf_log);
    reveal(wf_hs);
    reveal(wf_h3);
    if CRYPTO_ERROR_BASE <= code && code <= CRYPTO_ERROR_BASE + 0xff {
        c.on_tls_alert((code - CRYPTO_ERROR_BASE) as u8, now);
    } else if code <= 0x3fff_ffff_ffff_ffff {
        shut(c, code, now);
    } else {
        shut(c, INTERNAL_ERROR, now);
    }
}

/// Whether `ev` holds `Secrets { Handshake }`, and whether it holds `Complete`.
spec fn spec_key_events(ev: Seq<SpecTlsEvent>) -> (bool, bool) {
    (
        exists|i: int| 0 <= i < ev.len() && #[trigger] spec_secrets_level(ev[i], Level::Handshake),
        exists|i: int| #![trigger ev[i]] 0 <= i < ev.len() && ev[i] is Complete,
    )
}

/// The CRYPTO bytes of level `l` handed to TLS so far.
spec fn tls_fed(s: QuicServer, l: Level) -> nat {
    match l {
        Level::Initial => s.fed_i as nat,
        Level::Handshake => s.fed_h as nat,
        Level::OneRtt => 0,
    }
}

/// RFC 9001 §4.1.3's "data from a previous encryption level that TLS has not consumed" at
/// level `l` (space `k`): bytes in TLS's reader, or bytes received at or past the end of what
/// was handed to TLS.
spec fn tls_unconsumed(s: QuicServer, l: Level, k: PacketKind) -> bool {
    spec_reader(s.hs@, l).len() > 0 || past_received(s.conn_spec(), k, tls_fed(s, l))  // rfc-quantity: s.conn_spec(): the server's QUIC connection (QuicServer::conn_spec is h3.conn_spec()), whose CRYPTO receive history past_received reads: the flow of RFC 9001 §4.1.3
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# When TLS
//# provides keys for a higher encryption level, if there is data from
//# a previous encryption level that TLS has not consumed, this MUST
//# be treated as a connection error of type PROTOCOL_VIOLATION.
/// `key_changes`' refusal: the batch `ev` gives keys above a level whose data TLS has not
/// consumed: Handshake keys (`Secrets { Handshake }`) above Initial, 1-RTT keys (`Complete`)
/// above Initial and Handshake.
spec fn key_changes_allowed_err(s: QuicServer, ev: Seq<SpecTlsEvent>) -> bool {
    ||| (spec_key_events(ev).0 || spec_key_events(ev).1) && tls_unconsumed(s, Level::Initial, PacketKind::Initial)
    ||| spec_key_events(ev).1 && tls_unconsumed(s, Level::Handshake, PacketKind::Handshake)
}

/// `tls_unconsumed` is not vacuous: an empty reader and nothing received past what TLS has.
proof fn lemma_tls_unconsumed_rejects(s: QuicServer, l: Level, k: PacketKind)
    requires
        spec_reader(s.hs@, l).len() == 0,
        forall|p: nat| #[trigger] s.conn_spec().crypto_received(k, p) ==> p < tls_fed(s, l),
    ensures
        !tls_unconsumed(s, l, k),
{
}

/// `key_changes_allowed_err` is not vacuous: whatever the batch, nothing unconsumed at either level.
proof fn lemma_key_changes_allowed_err_rejects(s: QuicServer, ev: Seq<SpecTlsEvent>)
    requires
        spec_reader(s.hs@, Level::Initial).len() == 0,
        spec_reader(s.hs@, Level::Handshake).len() == 0,
        forall|p: nat| #[trigger] s.conn_spec().crypto_received(PacketKind::Initial, p) ==> p < s.fed_i,
        forall|p: nat| #[trigger] s.conn_spec().crypto_received(PacketKind::Handshake, p) ==> p < s.fed_h,
    ensures
        !key_changes_allowed_err(s, ev),
{
    lemma_tls_unconsumed_rejects(s, Level::Initial, PacketKind::Initial);
    lemma_tls_unconsumed_rejects(s, Level::Handshake, PacketKind::Handshake);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-20.1
//# INTERNAL_ERROR (0x01):  The endpoint encountered an internal error
//# and cannot continue with the connection.
/// `on_complete`'s refusal, `quic::conn::complete_close_ok`'s INTERNAL_ERROR branch (the glue passes ALPN `h3`, so
/// its 0x0178 branch is never taken): TLS completed a connection that is not complete yet and lacks the client's
/// transport parameters or the stream table they install. That is our own state, not the peer's input: TLS delivers
/// `PeerParams` in the call that leaves its ClientHello phases, before any `Complete` (ruling QT2-R1).
spec fn complete_allowed_err(c: Connection) -> bool {
    &&& !c.live(PacketKind::OneRtt)  // rfc-quantity: c.live(PacketKind::OneRtt): whether the handshake is complete (RFC 9001 §4.1.1): Connection::live(OneRtt) is its `complete` flag, set only by on_handshake_complete
    &&& !(c.peer_tp_known_spec()  // rfc-quantity: c.peer_tp_known_spec(): whether the client's transport parameters (RFC 9000 §7.4, carried by TLS's quic_transport_parameters extension, RFC 9001 §8.2) were accepted
        && c.streams_known_spec())  // rfc-quantity: c.streams_known_spec(): whether the stream table those parameters' limits configure (RFC 9000 §4.6, §7.4.1) exists
}

/// `complete_allowed_err` is not vacuous: with the client's parameters and the stream table, no refusal.
proof fn lemma_complete_allowed_err_rejects(c: Connection)
    requires
        c.peer_tp_known_spec(),
        c.streams_known_spec(),
    ensures
        !complete_allowed_err(c),
{
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# When TLS
//# provides keys for a higher encryption level, if there is data from
//# a previous encryption level that TLS has not consumed, this MUST
//# be treated as a connection error of type PROTOCOL_VIOLATION.
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
//# An endpoint MUST treat receipt of a transport parameter with an
//# invalid value as a connection error of type
//# TRANSPORT_PARAMETER_ERROR.
/// `apply`'s refusals with their codes (the 9c lift): TLS's batch `ev`, applied to `s`, may close only with
/// PROTOCOL_VIOLATION for a key change over unconsumed data (`key_changes_allowed_err`), with TRANSPORT_PARAMETER_ERROR
/// for the client's refusable transport parameters (`tp_allowed_err`, on the connection `s` had: the batch keeps its
/// client Source Connection ID), or with INTERNAL_ERROR for a `Complete` no `PeerParams` precedes while `s` lacks
/// the parameters (`complete_allowed_err`).
spec fn apply_allowed_err(s: QuicServer, ev: Seq<SpecTlsEvent>, code: u64) -> bool {
    ||| code == PROTOCOL_VIOLATION && key_changes_allowed_err(s, ev)
    ||| code == TRANSPORT_PARAMETER_ERROR && exists|i: int|
        0 <= i < ev.len() && ev[i] is PeerParams
            && tp_allowed_err(s.conn_spec(), ev[i]->PeerParams_0)  // rfc-quantity: s.conn_spec(): the server's QUIC connection when TLS's batch arrived (QuicServer::conn_spec is h3.conn_spec()), whose client Source Connection ID tp_allowed_err compares (RFC 9000 §7.3)
    ||| code == INTERNAL_ERROR && exists|i: int|
        0 <= i < ev.len() && ev[i] is Complete && (forall|j: int| 0 <= j < i ==> !(ev[j] is PeerParams))
            && complete_allowed_err(s.conn_spec())  // rfc-quantity: s.conn_spec(): the server's QUIC connection when TLS's batch arrived, whose completion and transport parameters complete_allowed_err reads (RFC 9001 §4.1.1, RFC 9000 §7.4)
}

/// `apply`'s loop over a non-`PeerParams` event: whether a `PeerParams` came before is as before it.
proof fn lemma_pp_prefix(dv: Seq<SpecTlsEvent>, i: int)
    requires
        0 <= i < dv.len(),
        !(dv[i] is PeerParams),
    ensures
        (forall|j: int| 0 <= j < i + 1 ==> !(#[trigger] dv[j] is PeerParams)) == (forall|j: int| 0 <= j < i ==> !(#[trigger] dv[j] is PeerParams)),
        (exists|j: int| 0 <= j < i + 1 && #[trigger] dv[j] is PeerParams) == (exists|j: int| 0 <= j < i && #[trigger] dv[j] is PeerParams),
{
    if exists|j: int| 0 <= j < i + 1 && #[trigger] dv[j] is PeerParams {
        let j = choose|j: int| 0 <= j < i + 1 && #[trigger] dv[j] is PeerParams;
        assert(0 <= j < i);
    }
}

/// `apply`'s loop over a `PeerParams` event: one came before the next.
proof fn lemma_pp_at(dv: Seq<SpecTlsEvent>, i: int)
    requires
        0 <= i < dv.len(),
        dv[i] is PeerParams,
    ensures
        exists|j: int| 0 <= j < i + 1 && #[trigger] dv[j] is PeerParams,
        !(forall|j: int| 0 <= j < i + 1 ==> !(#[trigger] dv[j] is PeerParams)),
{
    assert(0 <= i < i + 1 && dv[i] is PeerParams);
}

/// `apply_allowed_err` reads only the handshake, the connection and the fed counts of the server.
proof fn lemma_apply_allowed_err_same(s: QuicServer, t: QuicServer, ev: Seq<SpecTlsEvent>)
    requires
        s.hs == t.hs,
        s.h3 == t.h3,
        s.fed_i == t.fed_i,
        s.fed_h == t.fed_h,
    ensures
        forall|code: u64| #[trigger] apply_allowed_err(s, ev, code) == apply_allowed_err(t, ev, code),
{
}

/// `apply_allowed_err` is not vacuous: an empty batch refuses nothing.
proof fn lemma_apply_allowed_err_rejects(s: QuicServer, code: u64)
    ensures
        !apply_allowed_err(s, Seq::empty(), code),
{
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.8
//# A TLS alert is converted into a QUIC connection error.  The
//# AlertDescription value is added to 0x0100 to produce a QUIC error
//# code from the range reserved for CRYPTO_ERROR; see Section 20.1 of
//# [QUIC-TRANSPORT].  The resulting value is sent in a QUIC
//# CONNECTION_CLOSE frame of type 0x1c.
/// `feed_tls`'s refusals with their codes (P7 at the glue): TLS's step on `data` at level `l` from
/// `s`'s handshake, with the server's certificate chains `cfg` and transport parameters `tp`, either fails with an alert `allowed_tls_err` allows (RFC 8446's alert for this input, or
/// internal_error where our key cannot sign), closed with `report_code` of it (the alert as 0x0100 + alert,
/// RFC 9001 §4.8; a transport code as it is); or it succeeds into `h` and its events' application may refuse
/// (`apply_allowed_err`, on `s` with TLS's new state).
spec fn feed_allowed_err(
    s: QuicServer,
    h: ServerHandshake,
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    l: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
    code: u64,
) -> bool {
    let step = spec_on_crypto(cfg, tp, s.hs@, l, data, rand);  // rfc-quantity: s.hs: TLS's handshake state before the step, the RFC 8446 handshake (RFC 8446 §2, §4) as spec_on_crypto transcribes it
    match step.1 {
        Err(e) => code == report_code(e)
            && allowed_tls_err(cfg, tp, s.hs@, l, data, rand, e),  // rfc-quantity: s.hs: TLS's handshake state before the step (RFC 8446 §2, §4), as above
        Ok(evs) => h@ == step.0
            && apply_allowed_err(QuicServer { hs: h, ..s }, evs, code),  // rfc-quantity: ..s: the server whose connection the batch's events are applied to (RFC 9001 §4.1.3, §8.2), its TLS state the step's
    }
}

/// `feed_allowed_err` is not vacuous: an alert TLS fails with closes only with its own code.
proof fn lemma_feed_allowed_err_rejects(
    s: QuicServer,
    h: ServerHandshake,
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    l: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
    e: u64,
)
    requires
        spec_on_crypto(cfg, tp, s.hs@, l, data, rand).1 == Err::<Seq<SpecTlsEvent>, u64>(e),
    ensures
        !feed_allowed_err(s, h, cfg, tp, l, data, rand, (report_code(e) + 1) as u64),
{
}

fn key_events(ev: &CapVec<TlsEvent>) -> (r: (bool, bool))
    requires
        ev.wf(),
    ensures
        r == spec_key_events(evs_view(ev@)),
{
    let mut hs = false;
    let mut done = false;
    let mut i: usize = 0;
    while i < ev.len()
        invariant
            ev.wf(),
            i <= ev@.len(),
            hs == exists|j: int| 0 <= j < i && #[trigger] spec_secrets_level(evs_view(ev@)[j], Level::Handshake),
            done == exists|j: int| #![trigger evs_view(ev@)[j]] 0 <= j < i && evs_view(ev@)[j] is Complete,
        decreases ev@.len() - i,
    {
        let ghost dv = evs_view(ev@);
        assert(dv[i as int] == ev@[i as int].deep_view());
        match ev.index(i) {
            TlsEvent::Secrets { level: Level::Handshake, .. } => hs = true,
            TlsEvent::Complete => done = true,
            _ => {},
        }
        i += 1;
        proof {
            let k = i - 1;
            if spec_secrets_level(dv[k], Level::Handshake) {
                assert(0 <= k < i && spec_secrets_level(dv[k], Level::Handshake));
            }
            if dv[k] is Complete {
                assert(0 <= k < i && dv[k] is Complete);
            }
        }
    }
    proof {
        assert(i == evs_view(ev@).len());
    }
    (hs, done)
}

/// From `o` to `c`: an open `c` was open in `o`, every level drained in `o` still is, and a
/// completed handshake stays completed.
/// The most `Connection::rx_measure` reaches (`Connection::lemma_rx_measure`): the STREAM backlog and the send side's
/// nodes, live and in teardown slots.
pub open spec fn rx_bound() -> nat {
    quic::conn::rx_cap()
}

spec fn fed_kept(c: Connection, o: Connection) -> bool {
    &&& c.phase_spec() is Open ==> o.phase_spec() is Open && drained_kept(c, o)
    &&& c.rx_measure() <= o.rx_measure()
    &&& o.live(PacketKind::OneRtt) ==> c.live(PacketKind::OneRtt)
    &&& forall|k: PacketKind| #[trigger] c.crypto_held(k) <= o.crypto_held(k)
    &&& forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k)
    &&& c.crypto_backlog() <= o.crypto_backlog()
}

pub struct QuicServer<'a> {
    h3: H3Server,
    hs: ServerHandshake<'a>,
    keys: [Option<KeyPair>; 3],
    /// TLS's receive level: Initial; Handshake at `Secrets { Handshake }`; OneRtt at `Complete`.
    level: Level,
    /// `crypto_end(Initial)` when `level` left Initial (`on_secrets`, or `on_complete`).
    init_end: u64,
    /// The Initial and Handshake CRYPTO bytes handed to TLS (`on_crypto`) so far.
    fed_i: u64,
    fed_h: u64,
    /// The connection when `level` left Initial: `init_end` is the end of what it had received.
    #[allow(dead_code)]
    init_rx: Ghost<Connection>,
    /// D13: the last datagram `receive` left CRYPTO backlog after while the handshake was incomplete, and its path;
    /// `pump_backlog` refeeds its 1-RTT packets once the handshake completes there.
    stash: Option<(CapVec<u8>, PathId)>,
    /// Only `wf` and `tls_log()` read it, which a plain `cargo build` erases.
    #[allow(dead_code)]
    log: Ghost<Seq<TlsCall>>,
}

impl<'a> QuicServer<'a> {
    pub closed spec fn conn_spec(&self) -> Connection {
        self.h3.conn_spec()
    }

    pub closed spec fn keys_spec(&self) -> Seq<Option<SpecKeyPair>> {
        self.keys.deep_view()
    }

    pub closed spec fn tls_log(&self) -> Seq<TlsCall> {
        self.log@
    }

    pub closed spec fn level_spec(&self) -> Level {
        self.level
    }

    /// `wf` but the key slots.
    spec fn core_ok(&self) -> bool {
        &&& wf_h3(self.h3)
        &&& wf_hs(self.hs)
        &&& wf_log(self.log@)
        &&& wf_init(self.h3, self.level, self.init_end, self.fed_i, self.init_rx@)
        &&& wf_fed(self.h3, self.fed_i, self.fed_h)
        &&& wf_phase(self.h3, self.hs)
        &&& wf_stash(self.stash)
    }

    /// No discarded keys (RFC 9001 §4.9.1, §4.9.2).
    spec fn keys_ok(&self) -> bool {
        &&& self.keys@[0] is Some ==> self.h3.conn_spec().live(PacketKind::Initial)
        &&& self.keys@[1] is Some ==> self.h3.conn_spec().live(PacketKind::Handshake)
    }

    /// Before completion, a connection that is no longer open holds no 1-RTT key (RFC 8446 §6).
    pub closed spec fn one_rtt_forgotten(&self) -> bool {
        !self.h3.conn_spec().live(PacketKind::OneRtt) && !(self.h3.conn_spec().phase_spec() is Open)
            ==> self.keys@[2] is None
    }

    /// Drops the 1-RTT keys of a connection that closed before completion.
    #[verifier::spinoff_prover]
    fn forget_failed(&mut self)
        requires
            old(self).core_ok(),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).stash == old(self).stash,
            final(self).core_ok(),
            final(self).one_rtt_forgotten(),
            final(self).h3 == old(self).h3,
            final(self).keys@[0] == old(self).keys@[0],
            final(self).keys@[1] == old(self).keys@[1],
    {
        reveal(wf_h3);
        if !self.h3.conn().is_live(PacketKind::OneRtt) && !matches!(self.h3.conn().phase(), Phase::Open) {
            self.keys[2] = None;
        }
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.core_ok()
        &&& self.keys_ok()
    }

    // The op relations: each pub op's contract, which its ensures states as `Self::f_ensures(..)`.
    pub open spec fn accept_ensures(app0: Seq<AppEvent>, app1: Seq<AppEvent>, d: Seq<u8>, res: (Option<QuicServer<'a>>, Ghost<nat>)) -> bool {
        &&& (res.0 matches Some(q) ==> q.wf() && q.one_rtt_forgotten())
        &&& app_grew(app0, app1)
        &&& (res.0 matches Some(q) ==> crypto_held_ok(q.conn_spec()))
        // The pipeline half (`accept_datagram`, `c_pipe(d)`), then TLS's first step on the datagram's
        // CRYPTO bytes (`accept_run`). Excluded: the connection's construction (`Connection::accept`'s tables,
        // the cost sweep's sites, 9b4), TLS's own step (D14, 9b5), `h3.pump` (9b4).
        &&& res.1@ <= c_pipe(d.len() as nat) + 2 * (19 * d.len() + 5609) + 5 * c_retire()
    }

    pub open spec fn receive_ensures(old: QuicServer<'a>, new: QuicServer<'a>, app0: Seq<AppEvent>, app1: Seq<AppEvent>, d: Seq<u8>, cost: Ghost<nat>) -> bool {
        &&& new.wf()
        &&& new.one_rtt_forgotten()
        &&& app_grew(app0, app1)
        // The memory bound after the datagram (D6): TLS was handed at least what it added at each level it
        // reads, or the level is drained, or the connection closed and dropped its CRYPTO bytes; a slot holds
        // one retired store.
        &&& crypto_held_ok(new.conn_spec())
        // The pipeline half (`pipeline::receive`, then `refeed_one_rtt` once TLS completes on this datagram;
        // `c_pipe(d)` each), the CRYPTO reads handing TLS its bytes (two levels, then the refed 1-RTT one,
        // each linear in `d`), the stash copy (`2d + 1`, only when there was no refeed), and the retires of
        // completion and of a close. Excluded: TLS's own step (D14, 9b5), `h3.pump` (9b4), and the free of the
        // stash this one replaces (one `CapVec<u8>` buffer, uncharged: cat-C15-semantic-cost, 9b4).
        &&& cost@ <= 2 * c_pipe(d.len() as nat) + 3 * (19 * d.len() + 5609) + 5 * c_retire()
    }

    pub open spec fn pump_backlog_ensures(old: QuicServer<'a>, new: QuicServer<'a>, app0: Seq<AppEvent>, app1: Seq<AppEvent>, res: (Ghost<nat>, Ghost<(nat, nat, nat)>)) -> bool {
        &&& new.wf()
        &&& new.one_rtt_forgotten()
        &&& app_grew(app0, app1)
        &&& crypto_held_ok(new.conn_spec())
        // Progress (D13, as built): it frees a teardown node, delivers from the stream queue's head (its STREAM
        // measure falls), takes at least one and at least `min(B_PUMP, pending_unread)` CRYPTO positions off the
        // backlog (the unread bytes at the one level it feeds: the lowest at or above TLS's with any), or the
        // connection leaves Open; the measure falls, so the shell's loop ends.
        &&& old.has_backlog_spec() ==> res.1@.1 >= 1 || res.1@.2 >= 1 || (res.1@.0 >= 1 && res.1@.0 >= (if old.pending_unread() < B_PUMP {
                old.pending_unread()
            } else {
                B_PUMP as nat
            })) || (old.conn_spec().phase_spec() is Open && !(new.conn_spec().phase_spec() is Open))
        &&& old.conn_spec().stream_backlog() ==> res.1@.2 >= 1
        &&& old.has_backlog_spec() ==> new.backlog_measure() < old.backlog_measure()
        // Its budgets: `B_PUMP` of STREAM delivery, `B_PUMP` of the popped stream's send-side slot reaping and
        // `B_PUMP` of teardown (`Connection::backlog_step`, `B_PUMP + c_dsome()`), `B_PUMP`
        // CRYPTO bytes read and the completing call's retires, the refed datagram's pipeline half
        // (`refeed_one_rtt`, `c_pipe`) and 1-RTT read, a close's retires. Excluded: TLS's own step (D14,
        // 9b5), `h3.pump` (9b4), and the drop of the refed stash (one `CapVec<u8>` buffer, uncharged:
        // cat-C15-semantic-cost, 9b4).
        &&& res.0@ <= (B_PUMP + c_dsome()) + (19 * B_PUMP + 5609 + 2 * c_retire()) + (c_pipe(MAX_UDP_PAYLOAD as nat)
                + 19 * MAX_UDP_PAYLOAD + 5609) + 3 * c_retire()
    }

    pub open spec fn retire_closed_ensures(old: QuicServer<'a>, new: QuicServer<'a>, cost: Ghost<nat>) -> bool {
        &&& new.wf()
        &&& crypto_held_ok(new.conn_spec())
        &&& new.one_rtt_forgotten()
        // The shell calls it before each pump of a Closed connection: it never raises the measure, so the pumps
        // still end (D13), and a Closed connection holds no stream, store or tree outside its teardown slots.
        &&& new.backlog_measure() <= old.backlog_measure()
        &&& new.conn_spec().phase_spec() == old.conn_spec().phase_spec()
        &&& new.conn_spec().phase_spec() is Closed ==> new.conn_spec().closed_retired()
        // The three stores' retires and the two spaces' discards. Excluded, as `Connection::discard` names them:
        // each space's in-flight drain (`drain_inflight`) and recovery reset (`on_space_discarded`), the old receive
        // state's drop and the CID update's push (Q27), the cost sweep's other sites (owner 9b4).
        &&& cost@ <= 5 * c_retire() + quic::conn::c_one_rtt_retire()
    }

    // The budgeted twins' relations (FD-7 lane quictls, L-PQ): each the parent's without its cost conjunct, which the
    // twin states on the budget.
    pub open spec fn accept_ensures_b(app0: Seq<AppEvent>, app1: Seq<AppEvent>, d: Seq<u8>, res: Option<QuicServer<'a>>) -> bool {
        &&& (res matches Some(q) ==> q.wf() && q.one_rtt_forgotten())
        &&& app_grew(app0, app1)
        &&& (res matches Some(q) ==> crypto_held_ok(q.conn_spec()))
    }

    pub open spec fn receive_ensures_b(old: QuicServer<'a>, new: QuicServer<'a>, app0: Seq<AppEvent>, app1: Seq<AppEvent>) -> bool {
        &&& new.wf()
        &&& new.one_rtt_forgotten()
        &&& app_grew(app0, app1)
        // The memory bound after the datagram (D6): TLS was handed at least what it added at each level it
        // reads, or the level is drained, or the connection closed and dropped its CRYPTO bytes; a slot holds
        // one retired store.
        &&& crypto_held_ok(new.conn_spec())
    }

    pub open spec fn pump_backlog_ensures_b(old: QuicServer<'a>, new: QuicServer<'a>, app0: Seq<AppEvent>, app1: Seq<AppEvent>, res: Ghost<(nat, nat, nat)>) -> bool {
        &&& new.wf()
        &&& new.one_rtt_forgotten()
        &&& app_grew(app0, app1)
        &&& crypto_held_ok(new.conn_spec())
        // Progress (D13, as built): it frees a teardown node, delivers from the stream queue's head (its STREAM
        // measure falls), takes at least one and at least `min(B_PUMP, pending_unread)` CRYPTO positions off the
        // backlog (the unread bytes at the one level it feeds: the lowest at or above TLS's with any), or the
        // connection leaves Open; the measure falls, so the shell's loop ends.
        &&& old.has_backlog_spec() ==> res@.1 >= 1 || res@.2 >= 1 || (res@.0 >= 1 && res@.0 >= (if old.pending_unread() < B_PUMP {
                old.pending_unread()
            } else {
                B_PUMP as nat
            })) || (old.conn_spec().phase_spec() is Open && !(new.conn_spec().phase_spec() is Open))
        &&& old.conn_spec().stream_backlog() ==> res@.2 >= 1
        &&& old.has_backlog_spec() ==> new.backlog_measure() < old.backlog_measure()
    }

    pub open spec fn retire_closed_ensures_b(old: QuicServer<'a>, new: QuicServer<'a>) -> bool {
        &&& new.wf()
        &&& crypto_held_ok(new.conn_spec())
        &&& new.one_rtt_forgotten()
        // The shell calls it before each pump of a Closed connection: it never raises the measure, so the pumps
        // still end (D13), and a Closed connection holds no stream, store or tree outside its teardown slots.
        &&& new.backlog_measure() <= old.backlog_measure()
        &&& new.conn_spec().phase_spec() == old.conn_spec().phase_spec()
        &&& new.conn_spec().phase_spec() is Closed ==> new.conn_spec().closed_retired()
    }

    pub open spec fn transmit_ensures(old: QuicServer<'a>, new: QuicServer<'a>, now: u64, out1: Seq<u8>, r: Option<PathId>) -> bool {
        &&& new.wf()
        &&& crypto_held_ok(new.conn_spec())
        &&& new.one_rtt_forgotten()
        &&& (r matches Some(q) ==> {
                let l = new.conn_spec().out_log().last();
                &&& new.conn_spec().out_log() == old.conn_spec().out_log().push(l)
                &&& l.path == q
                &&& out1 == rfc_protect_datagram(l, old.keys_spec())
                &&& out1.len() <= out_datagram_len(l) <= MAX_DATAGRAM
                &&& transmit_ok(old.conn_spec(), new.conn_spec(), l)
            })
        &&& r is None ==> out1 == Seq::<u8>::empty() && new.conn_spec().out_log()
                == old.conn_spec().out_log() && new.conn_spec().acks_later(now)
        &&& now < u64::MAX && old.conn_spec().timers_later(now) ==> new.conn_spec().timers_later(now)
        &&& drained_kept(new.conn_spec(), old.conn_spec())
    }

    pub open spec fn on_timeout_ensures(old: QuicServer<'a>, new: QuicServer<'a>, now: u64, app0: Seq<AppEvent>, app1: Seq<AppEvent>) -> bool {
        &&& new.wf()
        &&& crypto_held_ok(new.conn_spec())
        &&& new.one_rtt_forgotten()
        &&& app_grew(app0, app1)
        &&& now < u64::MAX ==> new.conn_spec().timers_later(now)
        &&& now <= new.conn_spec().now_spec()
        &&& drained_kept(new.conn_spec(), old.conn_spec())
    }

    pub open spec fn poll_cid_updates_ensures(old: QuicServer<'a>, new: QuicServer<'a>) -> bool {
        &&& new.wf()
        &&& crypto_held_ok(new.conn_spec())
        &&& new.one_rtt_forgotten()
        &&& new.conn_spec().keeps_later(old.conn_spec())
        &&& drained_kept(new.conn_spec(), old.conn_spec())
    }

    pub open spec fn on_reset_candidate_ensures(old: QuicServer<'a>, new: QuicServer<'a>, app0: Seq<AppEvent>, app1: Seq<AppEvent>) -> bool {
        &&& new.wf()
        &&& crypto_held_ok(new.conn_spec())
        &&& new.one_rtt_forgotten()
        &&& app_grew(app0, app1)
        &&& drained_kept(new.conn_spec(), old.conn_spec())
    }

    pub open spec fn send_response_ensures(old: QuicServer<'a>, new: QuicServer<'a>, app0: Seq<AppEvent>, app1: Seq<AppEvent>, r: Result<(), SendError>) -> bool {
        &&& new.wf()
        &&& crypto_held_ok(new.conn_spec())
        &&& new.one_rtt_forgotten()
        &&& app_grew(app0, app1)
        &&& drained_kept(new.conn_spec(), old.conn_spec())
    }

    /// D13's backlog: unread CRYPTO bytes at a level TLS expects while open, a stream with bytes or its FIN left to
    /// deliver while open, a non-empty teardown slot, or (D18, CONN-IF) the recovery pump's backlog.
    pub closed spec fn has_backlog_spec(&self) -> bool {
        let c = self.h3.conn_spec();
        ||| c.phase_spec() is Open && self.crypto_pending_spec()
        ||| c.phase_spec() is Open && c.stream_backlog()
        ||| c.td_pending()
        ||| c.rec_backlog_spec()
    }

    /// Unread CRYPTO bytes at a level at or above TLS's.
    spec fn crypto_pending_spec(&self) -> bool {
        let c = self.h3.conn_spec();
        ||| level_rank(self.level) == 0 && c.crypto_contiguous_spec(PacketKind::Initial) > c.crypto_base_spec(
            PacketKind::Initial,
        )
        ||| level_rank(self.level) <= 1 && c.crypto_contiguous_spec(PacketKind::Handshake) > c.crypto_base_spec(
            PacketKind::Handshake,
        )
        ||| c.crypto_contiguous_spec(PacketKind::OneRtt) > c.crypto_base_spec(PacketKind::OneRtt)
    }

    /// `pump_backlog`'s progress measure (D13): the CRYPTO positions held and teardown nodes, the STREAM backlog and
    /// the send side's nodes (`Connection::rx_measure`), one while open, and a stashed datagram's room, which its
    /// refeed spends: at most `MAX_UDP_PAYLOAD` CRYPTO bytes, and an `rx_measure` of at most `rx_bound()`.
    pub closed spec fn backlog_measure(&self) -> nat {
        self.h3.conn_spec().crypto_backlog() + self.h3.conn_spec().rx_measure() + self.h3.conn_spec().rec_measure_spec() + (if self.h3.conn_spec().phase_spec()
            is Open {
            1nat
        } else {
            0nat
        }) + (if self.stash is Some {
            (2 * (MAX_UDP_PAYLOAD + 1) + rx_bound()) as nat
        } else {
            0nat
        })
    }

    proof fn lemma_push(&self, c: TlsCall)
        requires
            self.core_ok(),
            c matches TlsCall::Fed { level, current } ==> level_rank(level) >= level_rank(current),
            c matches TlsCall::KeyChange { unread, .. } ==> unread == 0,
        ensures
            ({
                let s = QuicServer { log: Ghost(self.log@.push(c)), ..*self };
                s.core_ok()
            }),
    {
        reveal(wf_log);
        let l = self.log@.push(c);
        assert forall|i: int| 0 <= i < l.len() implies (#[trigger] l[i] matches TlsCall::Fed { level, current }
            ==> level_rank(level) >= level_rank(current)) by {
            if i < self.log@.len() {
                assert(l[i] == self.log@[i]);
            }
        }
        assert forall|i: int| 0 <= i < l.len() implies (#[trigger] l[i] matches TlsCall::KeyChange { unread, .. }
            ==> unread == 0) by {
            if i < self.log@.len() {
                assert(l[i] == self.log@[i]);
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
    //# Thus, a client MUST discard Initial keys when it first sends a
    //# Handshake packet and a server MUST discard Initial keys when it first
    //# successfully processes a Handshake packet.
    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
    //# Endpoints MUST NOT send
    //# Initial packets after this point.
    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.2
    //# An endpoint MUST discard its Handshake keys when the TLS handshake is
    //# confirmed (Section 4.1.2).
    // The connection discards the space (3d: Initial on the first Handshake packet, Handshake at
    // completion, when a server's handshake is confirmed); this empties its slot after every
    // connection call, so no packet is protected or opened with discarded keys, and an Initial
    // packet has no key once Initial is discarded. The client's half binds clients.
    /// Empties each key slot whose space the connection has discarded.
    #[verifier::spinoff_prover]
    fn sync_keys(&mut self)
        requires
            old(self).core_ok(),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).stash == old(self).stash,
            final(self).wf(),
            final(self).h3 == old(self).h3,
            final(self).hs == old(self).hs,
            final(self).level == old(self).level,
            final(self).init_end == old(self).init_end,
            final(self).fed_i == old(self).fed_i,
            final(self).fed_h == old(self).fed_h,
            final(self).log == old(self).log,
            final(self).keys@[2] == old(self).keys@[2],
            final(self).keys@[0] == old(self).keys@[0] || final(self).keys@[0] is None,
            final(self).keys@[1] == old(self).keys@[1] || final(self).keys@[1] is None,
    {
        reveal(wf_h3);
        if !self.h3.conn().is_live(PacketKind::Initial) {
            self.keys[0] = None;
        }
        if !self.h3.conn().is_live(PacketKind::Handshake) {
            self.keys[1] = None;
        }
    }

    pub fn conn(&self) -> (r: &Connection)
        requires
            self.wf(),
        ensures
            *r == self.conn_spec(),
            r.wf(),
    {
        reveal(wf_h3);
        self.h3.conn()
    }
}

/// What a successful `on_crypto` on non-empty `data` gives `feed`: the level was not OneRtt
/// (never expected), a handshake not `Failed` stays so, and no event is `Send { OneRtt }`.
proof fn lemma_fed(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    l: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    requires
        data.len() > 0,
    ensures
        ({
            let (s2, res) = spec_on_crypto(cfg, tp, s, l, data, rand);
            &&& spec_rank(s2.phase) <= spec_rank(s.phase)
            &&& res matches Ok(evs) ==> {
                &&& !(l is OneRtt)
                &&& !(s.phase is Failed) ==> !(s2.phase is Failed)
                &&& forall|i: int| 0 <= i < evs.len() ==> !spec_send_level(#[trigger] evs[i], Level::OneRtt)
                &&& forall|i: int| 0 <= i < evs.len() && #[trigger] evs[i] is PeerParams ==> (s.phase is Start
                    || s.phase is HrrSent) && s2.phase is WaitFinished
                &&& forall|i: int, j: int|
                    0 <= i < evs.len() && 0 <= j < evs.len() && #[trigger] evs[i] is PeerParams
                        && #[trigger] evs[j] is PeerParams ==> i == j
            }
        }),
{
    hide(spec_drain);
    if !(s.phase is Failed) {
        lemma_ok_not_failed(cfg, tp, s, l, data, rand);
    }
    theorem_event_discipline(cfg, tp, s, l, data, rand);
}

/// Within `MAX_CRYPTO_BUFFER` at every level in `o`, and no level holds more in `c`: so in `c`.
proof fn lemma_held_ok_kept(c: Connection, o: Connection)
    requires
        crypto_held_ok(o),
        c.wf(),
        forall|k: PacketKind| #[trigger] c.crypto_held(k) <= o.crypto_held(k),
        forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k),
    ensures
        crypto_held_ok(c),
{
    lemma_held_ok_of(c);
    assert forall|k: PacketKind| #[trigger] c.crypto_held(k) <= MAX_CRYPTO_BUFFER by {
        assert(o.crypto_held(k) <= MAX_CRYPTO_BUFFER);
    }
    assert forall|k: PacketKind| #[trigger] c.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
        assert(o.crypto_held(k) <= MAX_CRYPTO_BUFFER);
        assert(o.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
    }
}

/// `crypto_held_ok` from its parts: held positions within `MAX_CRYPTO_BUFFER` and `loads_ok`.
proof fn lemma_held_ok_of(c: Connection)
    requires
        c.wf(),
    ensures
        (forall|k: PacketKind| #[trigger] c.crypto_held(k) <= MAX_CRYPTO_BUFFER) && loads_ok(c) ==> crypto_held_ok(c),
        crypto_held_ok(c) ==> loads_ok(c),
{
    Connection::lemma_held_facts(c);
}

/// TLS's answer to non-empty 1-RTT CRYPTO data does not depend on its randomness: no phase
/// expects OneRtt, so it is the unexpected_message failure (or the earlier failure) either way.
/// `receive`'s second OneRtt feed therefore draws nothing from `r.tls`.
proof fn lemma_one_rtt_rand_free(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    data: Seq<u8>,
    r1: Seq<u8>,
    r2: Seq<u8>,
)
    requires
        data.len() > 0,
    ensures
        spec_on_crypto(cfg, tp, s, Level::OneRtt, data, r1) == spec_on_crypto(cfg, tp, s, Level::OneRtt, data, r2),
        spec_on_crypto(cfg, tp, s, Level::OneRtt, data, r1).1 is Err,
{
    hide(spec_drain);
    reveal(wf_h3);
    reveal(wf_hs);
    reveal(wf_log);
    reveal(wf_init);
    reveal(wf_fed);
    reveal(wf_phase);
    reveal(wf_stash);
}

} // verus!


// Requirements on clients, on specification authors, and on TLS records, which QUIC replaces
//
// RFC 9001 §4.6.2, §4.9.3, §5.3, §5.6, §8.3: 0-RTT and the cipher suite. 4b negotiates only
// TLS_AES_128_GCM_SHA256 (0x1301), whose header protection is 3e's `quic::hp`; a cipher suite
// outside 4a's parser is skipped, never rejected, and 4b's `negotiate` picks 0x1301 from those
// that remain. No 0-RTT keys are ever derived (`Level` has no 0-RTT) and HTTP/3 0-RTT is declined.

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.3
//# A cipher suite MUST NOT be
//# negotiated unless a header protection scheme is defined for the
//# cipher suite.
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.3
//# An endpoint MUST NOT reject a ClientHello that offers a cipher suite
//# that it does not support, or it would be impossible to deploy a new
//# cipher suite.
// 0-RTT packets are dropped unopened by quic::protect::rfc_unprotect (3e); no 0-RTT keys exist.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.6.2
//# When rejecting 0-RTT, a server MUST NOT
//# process any 0-RTT packets, even if it could.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.6.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# The client therefore MUST reset the state of all
//# streams, including application state bound to those streams.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.3
//= type=exception
//= reason=Vacuous: no 0-RTT keys are ever derived, and `Level` has no 0-RTT, so there are none to discard.
//# After receiving
//# a 1-RTT packet, servers MUST discard 0-RTT keys within a short time;
//# the RECOMMENDED time period is three times the Probe Timeout (PTO,
//# see [QUIC-RECOVERY]).
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.6
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client
//# therefore MUST NOT use 0-RTT for application data unless specifically
//# requested by the application that is in use.
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.6
//= type=exception
//= reason=The application profile is HTTP/3 (RFC 9114), which declines 0-RTT here: 0-RTT packets are dropped unopened (3e) and no early_data is accepted.
//# An application protocol that uses QUIC MUST include a profile that
//# defines acceptable use of 0-RTT; otherwise, 0-RTT can only be used to
//# carry QUIC frames that do not carry application data.
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.6
//= type=exception
//= reason=Vacuous: no 0-RTT keys are ever derived; every packet is protected with Initial, Handshake or 1-RTT keys.
//# A server MUST NOT use 0-RTT keys to protect packets; it uses 1-RTT
//# keys to protect acknowledgments of 0-RTT packets.
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.6
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST NOT
//# attempt to decrypt 0-RTT packets it receives and instead MUST discard
//# them.
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.6
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Once a client has installed 1-RTT keys, it MUST NOT send any more
//# 0-RTT packets.
//= https://www.rfc-editor.org/rfc/rfc9001#section-8.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Clients MUST NOT send the EndOfEarlyData message.
//= https://www.rfc-editor.org/rfc/rfc9001#section-8.3
//= type=exception
//= reason=Vacuous: 0-RTT packets are never decrypted (3e), so no frame in one is ever received.
//# A server MUST
//# treat receipt of a CRYPTO frame in a 0-RTT packet as a connection
//# error of type PROTOCOL_VIOLATION.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# An implementation may receive an unencrypted record of type
//# change_cipher_spec consisting of the single byte value 0x01 at any
//# time after the first ClientHello message has been sent or received
//# and before the peer's Finished message has been received and MUST
//# simply drop it without further processing.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# An
//# implementation which receives any other change_cipher_spec value or
//# which receives a protected change_cipher_spec record MUST abort the
//# handshake with an "unexpected_message" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# If an implementation
//# detects a change_cipher_spec record received before the first
//# ClientHello message or after the peer's Finished message, it MUST be
//# treated as an unexpected record type (though stateless servers may
//# not be able to distinguish these cases from allowed cases).
//= https://www.rfc-editor.org/rfc/rfc8446#section-5
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# Implementations MUST NOT send record types not defined in this
//# document unless negotiated by some extension.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# If a TLS
//# implementation receives an unexpected record type, it MUST terminate
//# the connection with an "unexpected_message" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# Any future content types MUST specify appropriate
//# rules.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# - Handshake messages MUST NOT be interleaved with other record
//# types.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# That is, if a handshake message is split over two or more
//# records, there MUST NOT be any other records between them.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# Implementations MUST NOT send zero-length fragments of Handshake
//# types, even if those fragments contain padding.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# Alert messages (Section 6) MUST NOT be fragmented across records, and
//# multiple alert messages MUST NOT be coalesced into a single
//# TLSPlaintext record.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# In other words, a record with an Alert type
//# MUST contain exactly one message.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# legacy_record_version: MUST be set to 0x0303 for all records
//# generated by a TLS 1.3 implementation other than an initial
//# ClientHello (i.e., one not generated after a HelloRetryRequest),
//# where it MAY also be 0x0301 for compatibility purposes.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# This
//# field is deprecated and MUST be ignored for all purposes.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# The length MUST NOT exceed 2^14 bytes.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# An
//# endpoint that receives a record that exceeds this length MUST
//# terminate the connection with a "record_overflow" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# In order to maximize backward
//# compatibility, a record containing an initial ClientHello SHOULD have
//# version 0x0301 (reflecting TLS 1.0) and a record containing a second
//# ClientHello or a ServerHello MUST have version 0x0303 (reflecting
//# TLS 1.2).
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# Note that Application Data
//# records MUST NOT be written to the wire unprotected (see Section 2
//# for details).
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.2
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# The length
//# MUST NOT exceed 2^14 + 256 bytes.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.2
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# An
//# endpoint that receives a record that exceeds this length MUST
//# terminate the connection with a "record_overflow" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.2
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# If the decryption fails, the receiver MUST terminate the connection
//# with a "bad_record_mac" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.2
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# An AEAD algorithm used in TLS 1.3 MUST NOT produce an expansion
//# greater than 255 octets.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.2
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# An endpoint that receives a record from its
//# peer with TLSCiphertext.length larger than 2^14 + 256 octets MUST
//# terminate the connection with a "record_overflow" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.3
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# Each sequence number is
//# set to zero at the beginning of a connection and whenever the key is
//# changed; the first record transmitted under a particular traffic key
//# MUST use sequence number 0.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.3
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# If a TLS implementation would need to wrap a sequence number, it MUST
//# either rekey (Section 4.6.3) or terminate the connection.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.3
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# An AEAD algorithm where N_MAX is less than 8 bytes
//# MUST NOT be used with TLS.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.4
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# Implementations MUST set the
//# padding octets to all zeros before encrypting.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.4
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# Implementations
//# MUST NOT send Handshake and Alert records that have a zero-length
//# TLSInnerPlaintext.content; if such a message is received, the
//# receiving implementation MUST terminate the connection with an
//# "unexpected_message" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.4
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# Implementations MUST limit their scanning to the cleartext returned
//# from the AEAD decryption.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.4
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# If a receiving implementation does not
//# find a non-zero octet in the cleartext, it MUST terminate the
//# connection with an "unexpected_message" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.4
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): CRYPTO frames carry handshake bytes, packet protection is RFC 9001 §5 (quic::protect), and no change_cipher_spec is sent or accepted (RFC 9001 §8.4).
//# The presence of padding does not change the overall record size
//# limitations: the full encoded TLSInnerPlaintext MUST NOT exceed 2^14
//# + 1 octets.
//= https://www.rfc-editor.org/rfc/rfc8446#section-6.1
//= type=exception
//= reason=Replaced by QUIC: closure is CONNECTION_CLOSE (RFC 9001 §4.8, RFC 9000 §10.2); no close_notify is sent or read.
//# Any data received
//# after a closure alert has been received MUST be ignored.
//= https://www.rfc-editor.org/rfc/rfc8446#section-6.1
//= type=exception
//= reason=Replaced by QUIC: closure is CONNECTION_CLOSE (RFC 9001 §4.8, RFC 9000 §10.2); no close_notify is sent or read.
//# Any data received
//# after a closure alert has been received MUST be ignored.
//= https://www.rfc-editor.org/rfc/rfc8446#section-6.1
//= type=exception
//= reason=Replaced by QUIC: closure is CONNECTION_CLOSE (RFC 9001 §4.8, RFC 9000 §10.2); no close_notify is sent or read.
//# Each party MUST send a "close_notify" alert before closing its write
//# side of the connection, unless it has already sent some error alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-6.1
//= type=exception
//= reason=Replaced by QUIC: closure is CONNECTION_CLOSE (RFC 9001 §4.8, RFC 9000 §10.2); no close_notify is sent or read.
//# If the application protocol using TLS provides that any data may be
//# carried over the underlying transport after the TLS connection is
//# closed, the TLS implementation MUST receive a "close_notify" alert
//# before indicating end-of-data to the application layer.

// The glue passes `h3` to `on_handshake_complete` as a literal (Verus does not read a byte-string constant): it is
// tls's `H3_ALPN`, checked by rustc.
const _: () = assert!(H3_ALPN.len() == 2 && H3_ALPN[0] == 0x68 && H3_ALPN[1] == 0x33);
