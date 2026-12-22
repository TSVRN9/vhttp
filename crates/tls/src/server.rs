//! The server handshake state machine: RFC 8446 Appendix A.2 restricted to our features,
//! `START → RECVD_CH → NEGOTIATED → WAIT_FINISHED → CONNECTED` with the HelloRetryRequest
//! loop back to `START`. `WAIT_EOED`, `WAIT_FLIGHT2`'s client-certificate branch, `WAIT_CERT`
//! and `WAIT_CV` are never entered (no 0-RTT, no client authentication).
//!
//! `on_crypto` takes CRYPTO data at one level, frames handshake messages from it and runs
//! each through `spec_step`; the events of a call are returned only when the call succeeds.
//! There is no 0-RTT level and no client_early_traffic_secret (or binder key) is derived:
//! 0-RTT is never accepted.
use crate::client_hello::*;
use crate::codes::*;
use crate::config::*;
#[allow(unused_imports)]
use crate::ext::*;
use crate::flight::*;
use crate::handshake::*;
use crate::negotiate::*;
use crate::schedule::*;
use crate::server_msgs::*;
#[allow(unused_imports)] // spec-only under plain cargo
use crate::ch_ext::*;
#[allow(unused_imports)]
use crate::hkdf_label::*;
#[allow(unused_imports)]
use crate::pl::*;
#[allow(unused_imports)]
use crate::sign::*;
#[allow(unused_imports)]
use crypto::hmac::*;
#[allow(unused_imports)]
use crypto::p256::*;
#[allow(unused_imports)]
use crypto::sha256::*;
use byteq::capvec::CapVec;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// The most CRYPTO bytes one `on_crypto` call is given (D8): quictls hands over at most its `MAX_FEED`, the same 2^16.
pub const MAX_TLS_FEED: usize = 0x1_0000;

//= https://www.rfc-editor.org/rfc/rfc8446#appendix-E.5
//# In addition, to avoid accidental misuse, TLS implementations MUST NOT
//# enable 0-RTT (either sending or accepting) unless specifically
//# requested by the application and MUST NOT automatically resend 0-RTT
//# data if it is rejected by the server unless instructed by the
//# application.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4.2
//# If the
//# server cannot determine that the settings remembered by a client are
//# compatible with its current settings, it MUST NOT accept 0-RTT data.
// No 0-RTT level exists (`Level`), early_data is ignored (4a) and no client_early_traffic_secret
// (or binder key) is derived.
pub enum SpecPhase {
    Start,
    HrrSent,
    WaitFinished,
    Complete,
    Failed,
}

/// Every step lowers the rank; `Failed` and `Complete` are terminal.
pub open spec fn spec_rank(p: SpecPhase) -> nat {
    match p {
        SpecPhase::Start => 3,
        SpecPhase::HrrSent => 2,
        SpecPhase::WaitFinished => 1,
        _ => 0,
    }
}

pub struct SpecServerHs {
    pub phase: SpecPhase,
    pub initial: Seq<u8>,
    pub handshake: Seq<u8>,
    pub transcript: Seq<u8>,
    pub ch1: Option<SpecClientHello>,
    /// CH1's extensions, once a HelloRetryRequest is sent.
    pub ch1_exts: Seq<SpecExt>,
    pub client_vd: Seq<u8>,
    pub err: u64,
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4
//# A peer which receives a
//# handshake message in an unexpected order MUST abort the handshake
//# with an "unexpected_message" alert.
/// The one message (level, type) each phase accepts; bytes at any other level, or of any
/// other type, are unexpected_message.
pub open spec fn spec_expected(p: SpecPhase) -> Option<(Level, u8)> {
    match p {
        SpecPhase::Start => Some((Level::Initial, HT_CLIENT_HELLO)),
        SpecPhase::HrrSent => Some((Level::Initial, HT_CLIENT_HELLO)),
        SpecPhase::WaitFinished => Some((Level::Handshake, HT_FINISHED)),
        _ => None,
    }
}

pub open spec fn spec_reader(s: SpecServerHs, l: Level) -> Seq<u8> {
    match l {
        Level::Initial => s.initial,
        Level::Handshake => s.handshake,
        Level::OneRtt => Seq::empty(),
    }
}

pub open spec fn spec_with_reader(s: SpecServerHs, l: Level, b: Seq<u8>) -> SpecServerHs {
    match l {
        Level::Initial => SpecServerHs { initial: b, ..s },
        Level::Handshake => SpecServerHs { handshake: b, ..s },
        Level::OneRtt => s,
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# In that case, the client MUST send the same
//# ClientHello without modification, except as follows:
/// Every typed field but `key_shares` (Decision 4). `spec_ch2_same` adds the extension list itself.
pub open spec fn spec_same_except_shares(a: SpecClientHello, b: SpecClientHello) -> bool {
    &&& a.random == b.random
    &&& a.legacy_session_id == b.legacy_session_id
    &&& a.cipher_suites == b.cipher_suites
    &&& a.versions == b.versions
    &&& a.groups == b.groups
    &&& a.sig_algs == b.sig_algs
    &&& a.sig_algs_cert == b.sig_algs_cert
    &&& a.alpn == b.alpn
    &&& a.server_name == b.server_name
    &&& a.transport_params == b.transport_params
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# -  If a "key_share" extension was supplied in the HelloRetryRequest,
//# replacing the list of shares with a list containing a single
//# KeyShareEntry from the indicated group.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# -  Removing the "early_data" extension (Section 4.2.10) if one was
//# present.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# -  Including a "cookie" extension if one was provided in the
//# HelloRetryRequest.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# -  Updating the "pre_shared_key" extension if present by recomputing
//# the "obfuscated_ticket_age" and binder values and (optionally)
//# removing any PSKs which are incompatible with the server's
//# indicated cipher suite.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# -  Optionally adding, removing, or changing the length of the
//# "padding" extension [RFC7685].
/// The extension types the second ClientHello may change. Our HelloRetryRequest always names a group, so key_share
/// may change; it carries no cookie and no future extension, but a cookie the client adds anyway is left to the
/// field checks (`rfc_client_hello` refuses it).
pub open spec fn ch2_may_change(t: u16) -> bool {
    t == EXT_KEY_SHARE || t == EXT_EARLY_DATA || t == EXT_COOKIE || t == EXT_PRE_SHARED_KEY || t == EXT_PADDING
}

/// The extensions the second ClientHello must repeat unchanged and in order: all but `ch2_may_change`'s.
pub open spec fn ch2_kept(x: Seq<SpecExt>) -> Seq<SpecExt>
    decreases x.len(),
{
    if x.len() == 0 {
        seq![]
    } else if ch2_may_change(x.last().ty) {
        ch2_kept(x.drop_last())
    } else {
        ch2_kept(x.drop_last()).push(x.last())
    }
}

/// A ClientHello body's extensions (none when the block is absent).
pub open spec fn spec_ch_exts(body: Seq<u8>) -> Seq<SpecExt> {
    rfc_ch_exts(rfc_ch_fields(body)->Some_0)
}

/// CH2 (`c2`, extensions `x2`) repeats CH1 (`c1`, `x1`) as RFC 8446 §4.1.2 requires.
pub open spec fn spec_ch2_same(c1: SpecClientHello, x1: Seq<SpecExt>, c2: SpecClientHello, x2: Seq<SpecExt>) -> bool {
    spec_same_except_shares(c1, c2) && ch2_kept(x1) == ch2_kept(x2)
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# In that case, the client MUST send the same
//# ClientHello without modification, except as follows:
/// The second ClientHello is refused only for a change §4.1.2's list does not allow, and only with illegal_parameter
/// (RFC 8446 §6: semantically invalid).
pub open spec fn ch2_allowed_err(c1: SpecClientHello, x1: Seq<SpecExt>, c2: SpecClientHello, x2: Seq<SpecExt>, e: u64) -> bool {
    e == ALERT_ILLEGAL_PARAMETER && !spec_ch2_same(c1, x1, c2, x2)
}

/// `ch2_allowed_err` is not vacuous: adding one of the five types is never refused, adding any other type always is.
proof fn lemma_ch2_allowed_err_rejects(c: SpecClientHello, x: Seq<SpecExt>, ent: SpecExt)
    ensures
        ch2_may_change(ent.ty) ==> !ch2_allowed_err(c, x, c, x.push(ent), ALERT_ILLEGAL_PARAMETER),
        !ch2_may_change(ent.ty) ==> ch2_allowed_err(c, x, c, x.push(ent), ALERT_ILLEGAL_PARAMETER),
        !ch2_allowed_err(c, x, c, x.push(ent), ALERT_DECODE_ERROR),
{
    assert(x.push(ent).drop_last() =~= x);
    assert(ch2_kept(x).push(ent).len() != ch2_kept(x).len());
}

/// The secrets (transcript, CH1, expected Finished) are dropped; the readers are kept.
pub open spec fn spec_failed(s: SpecServerHs, e: u64) -> SpecServerHs {
    SpecServerHs {
        phase: SpecPhase::Failed,
        err: e,
        transcript: seq![],
        ch1: None,
        client_vd: zeros32(),
        ..s
    }
}

/// One complete message `m` (header included) of the type `spec_expected(s.phase)` names.
pub open spec fn spec_step(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    m: Seq<u8>,
    rand: Seq<u8>,
) -> Result<(SpecServerHs, Seq<SpecTlsEvent>), u64> {
    match s.phase {
        SpecPhase::Start => match rfc_client_hello(m.skip(4)) {
            Err(e) => Err(e),
            Ok(ch) => match rfc_negotiate(ch, cfg, false) {
                Err(e) => Err(e),
                Ok(Choice::Retry) => {
                    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.4
                    //# The value of selected_version in the HelloRetryRequest
                    //# "supported_versions" extension MUST be retained in the ServerHello,
                    //# and a client MUST abort the handshake with an "illegal_parameter"
                    //# alert if the value changes.
                    // by construction: the HelloRetryRequest and ServerHello both carry spec_sh_versions_bytes() (0x0304); the client-side abort is N/A (client-only)
                    let hrr = spec_hello_retry_request_bytes(ch.legacy_session_id, SECP256R1);
                    Ok(
                        (
                            SpecServerHs {
                                phase: SpecPhase::HrrSent,
                                transcript: spec_message_hash(m) + hrr,
                                ch1: Some(ch),
                                ch1_exts: spec_ch_exts(m.skip(4)),
                                ..s
                            },
                            seq![SpecTlsEvent::Send { level: Level::Initial, data: hrr }],
                        ),
                    )
                },
                Ok(Choice::Proceed { chain, scheme, share }) => match spec_flight(
                    cfg,
                    tp,
                    m,
                    ch,
                    chain as nat,
                    scheme,
                    share as nat,
                    rand,
                ) {
                    Err(e) => Err(e),
                    Ok(f) => Ok(
                        (
                            SpecServerHs {
                                phase: SpecPhase::WaitFinished,
                                transcript: seq![],
                                ch1: None,
                                client_vd: f.client_vd,
                                ..s
                            },
                            f.events,
                        ),
                    ),
                },
            },
        },
        SpecPhase::HrrSent => match rfc_client_hello(m.skip(4)) {
            Err(e) => Err(e),
            Ok(ch) => if !spec_ch2_same(s.ch1->Some_0, s.ch1_exts, ch, spec_ch_exts(m.skip(4))) {
                Err(ALERT_ILLEGAL_PARAMETER)
            } else {
                match rfc_negotiate(ch, cfg, true) {
                    Err(e) => Err(e),
                    // unreachable (negotiate::theorem_no_second_hrr)
                    Ok(Choice::Retry) => Err(ALERT_ILLEGAL_PARAMETER),
                    Ok(Choice::Proceed { chain, scheme, share }) => match spec_flight(
                        cfg,
                        tp,
                        s.transcript + m,
                        ch,
                        chain as nat,
                        scheme,
                        share as nat,
                        rand,
                    ) {
                        Err(e) => Err(e),
                        Ok(f) => Ok(
                            (
                                SpecServerHs {
                                    phase: SpecPhase::WaitFinished,
                                    transcript: seq![],
                                    ch1: None,
                                    client_vd: f.client_vd,
                                    ..s
                                },
                                f.events,
                            ),
                        ),
                    },
                }
            },
        },
        //= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.1
        //# At any time after the server has received the client Finished
        //# message, it MAY send a NewSessionTicket message.
        // not taken: no NewSessionTicket is sent (PSK/resumption declined)
        //= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.4
        //# Any records following a Finished message MUST be encrypted under the
        //# appropriate application traffic key as described in Section 7.2.
        // by construction: Secrets{OneRtt} is the flight's last event, after the server Finished (theorem_flight_order); nothing is sent after it, and QUIC applies the keys
        SpecPhase::WaitFinished => match rfc_finished(m.skip(4)) {
            Err(e) => Err(e),
            Ok(vd) => if vd != s.client_vd {
                Err(ALERT_DECRYPT_ERROR)
            } else {
                Ok(
                    (
                        SpecServerHs { phase: SpecPhase::Complete, client_vd: zeros32(), ..s },
                        seq![SpecTlsEvent::Complete],
                    ),
                )
            },
        },
        // never reached: the drain steps only a phase with an expected message
        _ => Err(ALERT_UNEXPECTED_MESSAGE),
    }
}

/// Frames and steps messages at `level` while the phase expects one there.
pub open spec fn spec_drain(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
) -> (SpecServerHs, Result<Seq<SpecTlsEvent>, u64>)
    decreases spec_rank(s.phase),
    via lemma_drain_decreases
{
    match spec_expected(s.phase) {
        None => (s, Ok(acc)),
        Some((l, ty)) => if l != level {
            (s, Ok(acc))
        } else {
            let buf = spec_reader(s, level);
            match rfc_next_message(buf, ty) {
                Err(e) => (spec_failed(s, e), Err(e)),
                Ok(None) => (s, Ok(acc)),
                Ok(Some(n)) => {
                    let s1 = spec_with_reader(s, level, buf.skip(n as int));
                    match spec_step(cfg, tp, s1, buf.take(n as int), rand) {
                        Err(e) => (spec_failed(s1, e), Err(e)),
                        Ok((s2, evs)) => spec_drain(cfg, tp, s2, level, rand, acc + evs),
                    }
                },
            }
        },
    }
}

#[via_fn]
proof fn lemma_drain_decreases(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
) {
    hide(spec_step);
    if let Some((l, ty)) = spec_expected(s.phase) {
        let buf = spec_reader(s, level);
        if let Ok(Some(n)) = rfc_next_message(buf, ty) {
            let s1 = spec_with_reader(s, level, buf.skip(n as int));
            lemma_step_facts(cfg, tp, s1, buf.take(n as int), rand);
        }
    }
}

pub open spec fn spec_on_crypto(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
) -> (SpecServerHs, Result<Seq<SpecTlsEvent>, u64>) {
    if s.phase is Failed {
        (s, Err(s.err))
    } else if data.len() > 0 && !(spec_expected(s.phase) matches Some((l, _)) && l == level) {
        //= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
        //# Because TLS 1.3 forbids renegotiation, if a server has negotiated
        //# TLS 1.3 and receives a ClientHello at any other time, it MUST
        //# terminate the connection with an "unexpected_message" alert.
        // Any Initial byte after the ServerHello, any byte after Complete, any OneRtt byte.
        //= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.3
        //# Implementations
        //# that receive a KeyUpdate message prior to receiving a Finished
        //# message MUST terminate the connection with an "unexpected_message"
        //# alert.
        //= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.3
        //# After sending a KeyUpdate message, the sender SHALL send all
        //# its traffic using the next generation of keys, computed as described
        //# in Section 7.2.
        // vacuous: TLS KeyUpdate is replaced by QUIC key update (RFC 9001 §6); any KeyUpdate is unexpected_message
        //= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.3
        //# Upon receiving a KeyUpdate, the receiver MUST update
        //# its receiving keys.
        // vacuous: TLS KeyUpdate is replaced by QUIC key update (RFC 9001 §6); any KeyUpdate is unexpected_message
        //= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.3
        //# If an implementation
        //# receives any other value, it MUST terminate the connection with an
        //# "illegal_parameter" alert.
        // vacuous: TLS KeyUpdate is replaced by QUIC key update (RFC 9001 §6); any KeyUpdate is unexpected_message
        //= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.3
        //# If the request_update field is set to "update_requested", then the
        //# receiver MUST send a KeyUpdate of its own with request_update set to
        //# "update_not_requested" prior to sending its next Application Data
        //# record.
        // vacuous: TLS KeyUpdate is replaced by QUIC key update (RFC 9001 §6); any KeyUpdate is unexpected_message
        //= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.3
        //# Both sender and receiver MUST encrypt their KeyUpdate messages with
        //# the old keys.
        // vacuous: TLS KeyUpdate is replaced by QUIC key update (RFC 9001 §6); any KeyUpdate is unexpected_message
        //= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.3
        //# Additionally, both sides MUST enforce that a KeyUpdate
        //# with the old key is received before accepting any messages encrypted
        //# with the new key.
        // vacuous: TLS KeyUpdate is replaced by QUIC key update (RFC 9001 §6); any KeyUpdate is unexpected_message
        //= https://www.rfc-editor.org/rfc/rfc9001#section-6
        //# Endpoints
        //# MUST NOT send a TLS KeyUpdate message.
        // by construction: no KeyUpdate serializer exists
        //= https://www.rfc-editor.org/rfc/rfc9001#section-6
        //# Endpoints MUST treat the
        //# receipt of a TLS KeyUpdate message as a connection error of type
        //# 0x010a, equivalent to a fatal TLS alert of unexpected_message; see
        //# Section 4.8.
        // A KeyUpdate (type 24) at Handshake is not a Finished (rfc_next_message), and at OneRtt
        // nothing is ever expected: both are 0x10a.
        (spec_failed(s, ALERT_UNEXPECTED_MESSAGE), Err(ALERT_UNEXPECTED_MESSAGE))
    } else {
        spec_drain(cfg, tp, spec_with_reader(s, level, spec_reader(s, level) + data), level, rand, seq![])
    }
}

/// The M7 reader bound (and what keeps it inductive): the reader at the expected level holds
/// less than one maximal message, and nothing is buffered at Handshake before the flight.
pub open spec fn spec_readers_ok(s: SpecServerHs) -> bool {
    &&& (s.phase is Start || s.phase is HrrSent) ==> s.handshake.len() == 0
    &&& spec_expected(s.phase) matches Some((l, _)) ==> spec_reader(s, l).len() < 4 + MAX_HS_BODY
}

/// The state invariant beyond the brief's `wf` list: the transcript is kept only between the
/// HelloRetryRequest and ClientHello2, and is then short.
pub open spec fn spec_hs_inv(s: SpecServerHs) -> bool {
    &&& s.phase is HrrSent ==> s.transcript.len() <= 0x1000
    &&& !(s.phase is HrrSent) ==> s.transcript.len() == 0
    &&& (s.phase is HrrSent <==> s.ch1 is Some)
    &&& spec_readers_ok(s)
}

// =============================================================================
// Theorems
// =============================================================================

pub open spec fn spec_flight_shaped(f: Seq<SpecTlsEvent>) -> bool {
    &&& f.len() == 5
    &&& f[0] is PeerParams
    &&& f[1] matches SpecTlsEvent::Send { level: Level::Initial, .. }
    &&& f[2] matches SpecTlsEvent::Secrets { level: Level::Handshake, .. }
    &&& f[3] matches SpecTlsEvent::Send { level: Level::Handshake, .. }
    &&& f[4] matches SpecTlsEvent::Secrets { level: Level::OneRtt, .. }
}

/// `f` is the events of a server flight on certificates `cfg` and transport parameters `tp`.
pub open spec fn flight_events(cfg: Seq<SpecCertChain>, tp: Seq<u8>, f: Seq<SpecTlsEvent>) -> bool {
    exists|t0: Seq<u8>, ch: SpecClientHello, chain: nat, scheme: u16, share: nat, rand: Seq<u8>|
        (#[trigger] spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand)) matches Ok(r) && r.events == f
}

/// `client` and `server` are the traffic secrets a server flight on `cfg` and `tp` gives level `l` (RFC 8446 §7.1).
pub open spec fn secrets_of_flight(cfg: Seq<SpecCertChain>, tp: Seq<u8>, l: Level, client: Seq<u8>, server: Seq<u8>) -> bool {
    exists|f: Seq<SpecTlsEvent>, i: int| #[trigger] flight_events(cfg, tp, f) && 0 <= i < f.len()
        && #[trigger] f[i] == (SpecTlsEvent::Secrets { level: l, client, server })
}

#[verifier::spinoff_prover]
proof fn lemma_flight_shape(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    t0: Seq<u8>,
    ch: SpecClientHello,
    chain: nat,
    scheme: u16,
    share: nat,
    rand: Seq<u8>,
)
    requires
        spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand) is Ok,
    ensures
        ({
            let f = spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand)->Ok_0;
            &&& spec_flight_shaped(f.events)
            &&& f.events[0] == SpecTlsEvent::PeerParams(ch.transport_params)
            &&& flight_events(cfg, tp, f.events)
        }),
{
    hide(spec_sha256);
    hide(spec_hkdf_expand_label);
    hide(spec_hmac_sha256);
    hide(spec_finished_key);
    hide(spec_handshake_secret);
    hide(spec_master_secret);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_encrypted_extensions_bytes);
    hide(spec_certificate_bytes);
    hide(spec_certificate_verify_bytes);
    hide(spec_finished_bytes);
    hide(spec_cv_signature);
    hide(spec_server_hello_bytes);
    assert(flight_events(cfg, tp, spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand)->Ok_0.events));
    reveal(spec_flight);
}

/// The phase moves only forward, a step to `WaitFinished` comes from a ClientHello phase,
/// and a step keeps the readers.
pub proof fn lemma_step_facts(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    m: Seq<u8>,
    rand: Seq<u8>,
)
    ensures
        spec_step(cfg, tp, s, m, rand) matches Ok((s2, evs)) ==> {
            &&& spec_rank(s2.phase) < spec_rank(s.phase)
            &&& s2.initial == s.initial
            &&& s2.handshake == s.handshake
            &&& s2.err == s.err
            &&& s2.phase is HrrSent ==> s.phase is Start && s2.ch1 is Some
            &&& s2.phase is WaitFinished ==> (s.phase is Start || s.phase is HrrSent)
            &&& s2.phase is Complete ==> s.phase is WaitFinished
            &&& !(s2.phase is Failed)
        },
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(spec_message_hash);
    hide(spec_hello_retry_request_bytes);
}

/// The events of one step: the HelloRetryRequest, the five-event flight, or `Complete`.
pub proof fn lemma_step_events(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    m: Seq<u8>,
    rand: Seq<u8>,
)
    ensures
        spec_step(cfg, tp, s, m, rand) matches Ok((s2, evs)) ==> {
            ||| s.phase is Start && s2.phase is HrrSent && evs.len() == 1
                && (evs[0] matches SpecTlsEvent::Send { level: Level::Initial, .. })
            ||| (s.phase is Start || s.phase is HrrSent) && s2.phase is WaitFinished
                && spec_flight_shaped(evs) && flight_events(cfg, tp, evs) && rfc_client_hello(m.skip(4)) is Ok
                && evs[0] == SpecTlsEvent::PeerParams(rfc_client_hello(m.skip(4))->Ok_0.transport_params)
            ||| s.phase is WaitFinished && s2.phase is Complete && evs == seq![SpecTlsEvent::Complete]
        },
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(spec_message_hash);
    hide(spec_hello_retry_request_bytes);
    if let Ok((s2, evs)) = spec_step(cfg, tp, s, m, rand) {
        let ch = rfc_client_hello(m.skip(4))->Ok_0;
        if s2.phase is WaitFinished {
            if s.phase is Start {
                if let Ok(Choice::Proceed { chain, scheme, share }) = rfc_negotiate(ch, cfg, false) {
                    lemma_flight_shape(cfg, tp, m, ch, chain as nat, scheme, share as nat, rand);
                }
            } else {
                if let Ok(Choice::Proceed { chain, scheme, share }) = rfc_negotiate(ch, cfg, true) {
                    lemma_flight_shape(
                        cfg,
                        tp,
                        s.transcript + m,
                        ch,
                        chain as nat,
                        scheme,
                        share as nat,
                        rand,
                    );
                }
            }
        }
    }
}

/// What one call's events look like, after `acc`.
spec fn spec_call_shape(cfg: Seq<SpecCertChain>, tp: Seq<u8>, x: Seq<SpecTlsEvent>, p: SpecPhase, p2: SpecPhase) -> bool {
    ||| x.len() == 0 && p2 == p
    ||| x == seq![SpecTlsEvent::Complete] && p is WaitFinished && p2 is Complete
    ||| x.len() == 1 && (x[0] matches SpecTlsEvent::Send { level: Level::Initial, .. }) && p is Start
        && p2 is HrrSent
    ||| spec_flight_shaped(x) && flight_events(cfg, tp, x) && (p is Start || p is HrrSent) && p2 is WaitFinished
    ||| x.len() == 6 && (x[0] matches SpecTlsEvent::Send { level: Level::Initial, .. })
        && spec_flight_shaped(x.subrange(1, 6)) && flight_events(cfg, tp, x.subrange(1, 6)) && p is Start
        && p2 is WaitFinished
}

#[verifier::spinoff_prover]
proof fn lemma_drain_events(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
)
    requires
        !(s.phase is Failed),
    ensures
        match spec_drain(cfg, tp, s, level, rand, acc) {
            (s2, Ok(evs)) => evs.len() >= acc.len() && evs.subrange(0, acc.len() as int) == acc
                && spec_call_shape(cfg, tp, evs.subrange(acc.len() as int, evs.len() as int), s.phase, s2.phase),
            (s2, Err(_)) => s2.phase is Failed,
        },
    decreases spec_rank(s.phase),
{
    hide(spec_step);
    if let Some((l, ty)) = spec_expected(s.phase) {
        if l == level {
            let buf = spec_reader(s, level);
            if let Ok(Some(n)) = rfc_next_message(buf, ty) {
                let s1 = spec_with_reader(s, level, buf.skip(n as int));
                let m = buf.take(n as int);
                lemma_step_facts(cfg, tp, s1, m, rand);
                lemma_step_events(cfg, tp, s1, m, rand);
                if let Ok((s2, evs)) = spec_step(cfg, tp, s1, m, rand) {
                    let acc2 = acc + evs;
                    lemma_drain_events(cfg, tp, s2, level, rand, acc2);
                    let (s3, r) = spec_drain(cfg, tp, s2, level, rand, acc2);
                    if let Ok(all) = r {
                        assert(all.subrange(0, acc.len() as int) =~= acc2.subrange(0, acc.len() as int));
                        assert(acc2.subrange(0, acc.len() as int) =~= acc);
                        let rest = all.subrange(acc2.len() as int, all.len() as int);
                        let x = all.subrange(acc.len() as int, all.len() as int);
                        assert(x =~= evs + rest) by {
                            assert forall|k: int| 0 <= k < evs.len() implies x[k] == evs[k] by {
                                assert(all.subrange(0, acc2.len() as int)[acc.len() + k] == acc2[acc.len() + k]);
                            }
                        }
                        if s2.phase is HrrSent {
                            // The flight (or nothing) can follow the HelloRetryRequest.
                            if rest.len() == 0 {
                                assert(x =~= evs);
                            } else {
                                assert(spec_flight_shaped(rest));
                                assert(x.subrange(1, 6) =~= rest);
                            }
                        } else {
                            // After the flight or Finished nothing more is expected at `level`.
                            assert(s3 == s2 && all == acc2);
                            assert(rest.len() == 0);
                            assert(x =~= evs);
                        }
                    }
                }
            } else {
                assert(acc.subrange(0, acc.len() as int) =~= acc);
            }
        } else {
            assert(acc.subrange(0, acc.len() as int) =~= acc);
        }
    } else {
        assert(acc.subrange(0, acc.len() as int) =~= acc);
    }
}

/// The per-call event bound: a successful call returns at most six events, a HelloRetryRequest and then a
/// five-event flight (`spec_call_shape`, through the drain's message loop). `on_crypto` returns them in
/// `EV_CAP` (six) slots made once, at that length (design §6.6).
pub proof fn theorem_events_bound(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    ensures
        spec_on_crypto(cfg, tp, s, level, data, rand).1 matches Ok(evs) ==> evs.len() <= 6,
{
    hide(spec_step);
    if !(s.phase is Failed) && !(data.len() > 0 && !(spec_expected(s.phase) matches Some((l, _))
        && l == level)) {
        let s0 = spec_with_reader(s, level, spec_reader(s, level) + data);
        lemma_drain_events(cfg, tp, s0, level, rand, seq![]);
        if let (_, Ok(evs)) = spec_drain(cfg, tp, s0, level, rand, seq![]) {
            assert(evs.subrange(0, evs.len() as int) =~= evs);
        }
    }
}

/// A call that succeeds leaves the handshake not `Failed` (4c: the glue's 1-RTT key slot).
pub proof fn lemma_ok_not_failed(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    requires
        !(s.phase is Failed),
    ensures
        spec_on_crypto(cfg, tp, s, level, data, rand).1 is Ok ==> !(spec_on_crypto(cfg, tp, s, level, data, rand).0.phase is Failed),
{
    hide(spec_step);
    lemma_drain_events(cfg, tp, spec_with_reader(s, level, spec_reader(s, level) + data), level, rand, seq![]);
}

/// No `Send` ever follows `Failed`: it is absorbing.
pub proof fn theorem_failed_absorbing(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    requires
        s.phase is Failed,
    ensures
        spec_on_crypto(cfg, tp, s, level, data, rand) == (s, Err::<Seq<SpecTlsEvent>, u64>(s.err)),
{
}

/// `Complete` is emitted exactly for the expected client Finished.
pub proof fn theorem_complete_iff_finished(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    m: Seq<u8>,
    rand: Seq<u8>,
)
    requires
        spec_step(cfg, tp, s, m, rand) is Ok,
        spec_expected(s.phase) matches Some((_, ty)) && rfc_next_message(m, ty) == Ok::<
            Option<nat>,
            u64,
        >(Some(m.len())),
    ensures
        spec_step(cfg, tp, s, m, rand)->Ok_0.1.contains(SpecTlsEvent::Complete) <==> (s.phase is WaitFinished
            && m == spec_finished_bytes(s.client_vd)),
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(spec_message_hash);
    hide(spec_hello_retry_request_bytes);
    lemma_step_events(cfg, tp, s, m, rand);
    let evs = spec_step(cfg, tp, s, m, rand)->Ok_0.1;
    if s.phase is WaitFinished {
        assert(evs[0] == SpecTlsEvent::Complete);
        theorem_hs_canonical(m, HT_FINISHED);
        assert(m.take(m.len() as int) =~= m);
        assert(m.subrange(4, m.len() as int) =~= m.skip(4));
    } else if evs.contains(SpecTlsEvent::Complete) {
        let i = choose|i: int| 0 <= i < evs.len() && evs[i] == SpecTlsEvent::Complete;
        assert(evs[i] == SpecTlsEvent::Complete);
    }
}

/// A step from `HrrSent` never reaches `HrrSent` again, and never sends a message carrying the HelloRetryRequest
/// random (a drawn ServerHello random equal to it is refused, `spec_flight`).
pub proof fn theorem_server_no_second_hrr(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    m: Seq<u8>,
    rand: Seq<u8>,
)
    requires
        s.phase is HrrSent,
        spec_step(cfg, tp, s, m, rand) is Ok,
    ensures
        ({
            let (s2, evs) = spec_step(cfg, tp, s, m, rand)->Ok_0;
            &&& !(s2.phase is HrrSent)
            &&& rand.len() == TLS_RAND_LEN ==> forall|i: int|
                0 <= i < evs.len() ==> !(#[trigger] evs[i] matches SpecTlsEvent::Send {
                    level: Level::Initial,
                    data,
                } && data.subrange(6, 38) == HRR_RANDOM@)
        }),
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(spec_message_hash);
    hide(spec_hello_retry_request_bytes);
    lemma_step_facts(cfg, tp, s, m, rand);
    lemma_step_events(cfg, tp, s, m, rand);
    let ch = rfc_client_hello(m.skip(4))->Ok_0;
    crate::negotiate::theorem_no_second_hrr(ch, cfg);
    if rand.len() == TLS_RAND_LEN {
        if let Ok(Choice::Proceed { chain, scheme, share }) = rfc_negotiate(ch, cfg, true) {
            lemma_after_hrr(ch, cfg);
            let t0 = s.transcript + m;
            theorem_flight_order(cfg, tp, t0, ch, chain as nat, scheme, share as nat, rand);
        }
    }
}

/// `rfc_negotiate` after a HelloRetryRequest proceeds only on CH2's single secp256r1 share.
proof fn lemma_after_hrr(ch: SpecClientHello, cfg: Seq<SpecCertChain>)
    ensures
        rfc_negotiate(ch, cfg, true) matches Ok(Choice::Proceed { share, .. }) ==> share == 0
            && (ch.key_shares matches Some(ks) && ks.len() == 1 && ks[0].group == SECP256R1),
{
}

pub open spec fn spec_send_level(e: SpecTlsEvent, l: Level) -> bool {
    e matches SpecTlsEvent::Send { level, .. } && level == l
}

pub open spec fn spec_secrets_level(e: SpecTlsEvent, l: Level) -> bool {
    e matches SpecTlsEvent::Secrets { level, .. } && level == l
}

/// In every successful call: no `Send { OneRtt }`; every `Send { Handshake }` follows a
/// `Secrets { Handshake }`; at most one `PeerParams`, and only in the call that reaches
/// `WaitFinished` from a ClientHello phase. The phase never moves back, so `PeerParams`
/// appears at most once per connection.
pub proof fn theorem_event_discipline(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    ensures
        ({
            let (s2, res) = spec_on_crypto(cfg, tp, s, level, data, rand);
            &&& spec_rank(s2.phase) <= spec_rank(s.phase)
            &&& res matches Ok(evs) ==> {
                &&& forall|i: int| 0 <= i < evs.len() ==> !spec_send_level(#[trigger] evs[i], Level::OneRtt)
                &&& forall|i: int|
                    0 <= i < evs.len() && spec_send_level(#[trigger] evs[i], Level::Handshake) ==> exists|
                        j: int,
                    |
                        0 <= j < i && spec_secrets_level(#[trigger] evs[j], Level::Handshake)
                &&& forall|i: int, j: int|
                    0 <= i < evs.len() && 0 <= j < evs.len() && #[trigger] evs[i] is PeerParams
                        && #[trigger] evs[j] is PeerParams ==> i == j
                &&& forall|i: int|
                    0 <= i < evs.len() && #[trigger] evs[i] is PeerParams ==> (s.phase is Start
                        || s.phase is HrrSent) && s2.phase is WaitFinished
            }
        }),
{
    hide(spec_step);
    if !(s.phase is Failed) && !(data.len() > 0 && !(spec_expected(s.phase) matches Some((l, _))
        && l == level)) {
        let s0 = spec_with_reader(s, level, spec_reader(s, level) + data);
        lemma_drain_events(cfg, tp, s0, level, rand, seq![]);
        let (s2, res) = spec_drain(cfg, tp, s0, level, rand, seq![]);
        if let Ok(evs) = res {
            assert(evs.subrange(0, evs.len() as int) =~= evs);
            if evs.len() == 6 {
                assert(evs.subrange(1, 6)[2] == evs[3]);
                assert forall|i: int|
                    0 <= i < evs.len() && spec_send_level(#[trigger] evs[i], Level::Handshake) implies exists|
                        j: int,
                    |
                        0 <= j < i && spec_secrets_level(#[trigger] evs[j], Level::Handshake) by {
                    assert(evs.subrange(1, 6)[i - 2] == evs[i - 1]);
                    assert(spec_secrets_level(evs[i - 1], Level::Handshake));
                }
                assert forall|i: int| 0 <= i < evs.len() implies !spec_send_level(
                    #[trigger] evs[i],
                    Level::OneRtt,
                ) by {
                    if i > 0 {
                        assert(evs.subrange(1, 6)[i - 1] == evs[i]);
                    }
                }
                assert forall|i: int| 0 <= i < evs.len() && #[trigger] evs[i] is PeerParams implies i
                    == 1 by {
                    if i > 0 {
                        assert(evs.subrange(1, 6)[i - 1] == evs[i]);
                    }
                }
            } else if evs.len() == 5 {
                assert forall|i: int|
                    0 <= i < evs.len() && spec_send_level(#[trigger] evs[i], Level::Handshake) implies exists|
                        j: int,
                    |
                        0 <= j < i && spec_secrets_level(#[trigger] evs[j], Level::Handshake) by {
                    assert(spec_secrets_level(evs[2], Level::Handshake));
                }
            }
        }
    }
}

/// Each level's traffic secrets come once in a connection (RFC 9001 §4.1.4): only from the call that leaves the ClientHello
/// phases, which the phase never re-enters, once there, for Handshake and 1-RTT, and they are those of a flight on the
/// server's own certificates and transport parameters.
pub proof fn theorem_secrets_once(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    ensures
        ({
            let (s2, res) = spec_on_crypto(cfg, tp, s, level, data, rand);
            res matches Ok(evs) ==> {
                &&& forall|i: int|
                    0 <= i < evs.len() ==> (#[trigger] evs[i] matches SpecTlsEvent::Secrets { level: l, client, server } ==> {
                        &&& s.phase is Start || s.phase is HrrSent
                        &&& s2.phase is WaitFinished
                        &&& !(l is Initial)
                        &&& secrets_of_flight(cfg, tp, l, client, server)
                    })
                &&& forall|i: int, j: int, l: Level|
                    0 <= i < evs.len() && 0 <= j < evs.len() && #[trigger] spec_secrets_level(evs[i], l)
                        && #[trigger] spec_secrets_level(evs[j], l) ==> i == j
            }
        }),
{
    hide(spec_step);
    if !(s.phase is Failed) && !(data.len() > 0 && !(spec_expected(s.phase) matches Some((l, _)) && l == level)) {
        let s0 = spec_with_reader(s, level, spec_reader(s, level) + data);
        lemma_drain_events(cfg, tp, s0, level, rand, seq![]);
        let (s2, res) = spec_drain(cfg, tp, s0, level, rand, seq![]);
        if let Ok(evs) = res {
            assert(evs.subrange(0, evs.len() as int) =~= evs);
            // The flight, after a HelloRetryRequest or on its own: its events 2 and 4.
            let o: int = if evs.len() == 6 { 1 } else { 0 };
            if evs.len() >= 5 {
                let f = evs.subrange(o, evs.len() as int);
                assert(o == 0 ==> f =~= evs);
                assert forall|i: int| o <= i < evs.len() implies evs[i] == #[trigger] f[i - o] by {}
                assert forall|i: int| 0 <= i < evs.len() implies (#[trigger] evs[i] is Secrets ==> i == o + 2 || i == o + 4) by {
                    if i >= o {
                        assert(evs[i] == f[i - o]);
                    }
                }
                assert(evs[o + 2] == f[2] && evs[o + 4] == f[4]);
            }
        }
    }
}

/// The order of the levels.
pub open spec fn spec_level_rank(l: Level) -> nat {
    match l {
        Level::Initial => 0,
        Level::Handshake => 1,
        Level::OneRtt => 2,
    }
}

/// The level of the keys `e` installs.
pub open spec fn spec_secrets_of(e: SpecTlsEvent) -> Option<Level> {
    match e {
        SpecTlsEvent::Secrets { level, .. } => Some(level),
        _ => None,
    }
}

/// The level `e` sends at.
pub open spec fn spec_send_of(e: SpecTlsEvent) -> Option<Level> {
    match e {
        SpecTlsEvent::Send { level, .. } => Some(level),
        _ => None,
    }
}

/// New data goes at the highest level whose keys came before it (`theorem_new_data_level`): no `Send` after a higher
/// level's `Secrets`, and above Initial only after its own level's.
pub open spec fn spec_sends_highest(evs: Seq<SpecTlsEvent>) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < j < evs.len() ==> (#[trigger] spec_secrets_of(evs[i]) matches Some(a) ==> (#[trigger] spec_send_of(evs[j]) matches Some(b)
            ==> spec_level_rank(a) <= spec_level_rank(b)))
    &&& forall|j: int|
        0 <= j < evs.len() ==> (#[trigger] spec_send_of(evs[j]) matches Some(b) ==> b is Initial || exists|i: int|
            0 <= i < j && #[trigger] spec_secrets_of(evs[i]) == Some(b))
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9
//# Though an endpoint might retain older keys, new data MUST be sent at
//# the highest currently available encryption level.
/// In every successful call, new data goes at the highest level whose keys TLS has given: within the call
/// (`spec_sends_highest`), and against every earlier one, since a call that sends or gives keys begins in a ClientHello
/// phase and one that gives keys leaves them for good (`spec_rank` never rises).
#[verifier::spinoff_prover]
pub proof fn theorem_new_data_level(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    ensures
        ({
            let (s2, res) = spec_on_crypto(cfg, tp, s, level, data, rand);
            res matches Ok(evs) ==> {
                &&& spec_sends_highest(evs)
                &&& forall|i: int|
                    0 <= i < evs.len() && (#[trigger] spec_send_of(evs[i]) is Some) ==> s.phase is Start || s.phase is HrrSent
                &&& forall|i: int|
                    0 <= i < evs.len() && (#[trigger] spec_secrets_of(evs[i]) is Some) ==> spec_rank(s2.phase) <= 1
            }
        }),
{
    hide(spec_step);
    if !(s.phase is Failed) && !(data.len() > 0 && !(spec_expected(s.phase) matches Some((l, _))
        && l == level)) {
        let s0 = spec_with_reader(s, level, spec_reader(s, level) + data);
        lemma_drain_events(cfg, tp, s0, level, rand, seq![]);
        let (s2, res) = spec_drain(cfg, tp, s0, level, rand, seq![]);
        if let Ok(evs) = res {
            assert(evs.subrange(0, evs.len() as int) =~= evs);
            lemma_shape_highest(cfg, tp, evs, s0.phase, s2.phase);
        }
    }
}

/// `spec_sends_highest` of each shape a call has.
#[verifier::spinoff_prover]
proof fn lemma_shape_highest(cfg: Seq<SpecCertChain>, tp: Seq<u8>, x: Seq<SpecTlsEvent>, p: SpecPhase, p2: SpecPhase)
    requires
        spec_call_shape(cfg, tp, x, p, p2),
    ensures
        spec_sends_highest(x),
{
    if x.len() == 6 {
        let f = x.subrange(1, 6);
        assert(f[0] == x[1] && f[1] == x[2] && f[2] == x[3] && f[3] == x[4] && f[4] == x[5]);
        assert(spec_secrets_of(x[3]) == Some(Level::Handshake));
    } else if x.len() == 5 {
        assert(spec_secrets_of(x[2]) == Some(Level::Handshake));
    }
}

/// The `PeerParams` of a step are that step's ClientHello's quic_transport_parameters (CH2's
/// after a HelloRetryRequest), and the step reaches `WaitFinished`.
pub proof fn theorem_peer_params(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    m: Seq<u8>,
    rand: Seq<u8>,
)
    ensures
        spec_step(cfg, tp, s, m, rand) matches Ok((s2, evs)) ==> forall|i: int|
            0 <= i < evs.len() && #[trigger] evs[i] is PeerParams ==> s2.phase is WaitFinished
                && rfc_client_hello(m.skip(4)) is Ok
                && evs[i] == SpecTlsEvent::PeerParams(rfc_client_hello(m.skip(4))->Ok_0.transport_params),
{
    hide(spec_step);
    lemma_step_events(cfg, tp, s, m, rand);
}

/// The M7 obligation: after any call the reader at the expected level holds less than
/// `4 + MAX_HS_BODY` bytes (an inductive invariant: `spec_readers_ok` is kept).
pub proof fn theorem_reader_bound(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    requires
        spec_readers_ok(s),
    ensures
        spec_readers_ok(spec_on_crypto(cfg, tp, s, level, data, rand).0),
{
    hide(spec_step);
    if !(s.phase is Failed) && !(data.len() > 0 && !(spec_expected(s.phase) matches Some((l, _))
        && l == level)) {
        let s0 = spec_with_reader(s, level, spec_reader(s, level) + data);
        if data.len() == 0 {
            assert(s0.initial =~= s.initial);
            assert(s0.handshake =~= s.handshake);
        }
        lemma_drain_readers(cfg, tp, s0, level, rand, seq![]);
    }
}

proof fn lemma_drain_readers(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
)
    requires
        (s.phase is Start || s.phase is HrrSent) ==> s.handshake.len() == 0,
        spec_expected(s.phase) matches Some((l, _)) ==> (l != level ==> spec_reader(s, l).len() < 4
            + MAX_HS_BODY),
    ensures
        spec_readers_ok(spec_drain(cfg, tp, s, level, rand, acc).0),
    decreases spec_rank(s.phase),
{
    hide(spec_step);
    if let Some((l, ty)) = spec_expected(s.phase) {
        if l == level {
            let buf = spec_reader(s, level);
            if let Ok(Some(n)) = rfc_next_message(buf, ty) {
                let s1 = spec_with_reader(s, level, buf.skip(n as int));
                let m = buf.take(n as int);
                lemma_step_facts(cfg, tp, s1, m, rand);
                if let Ok((s2, evs)) = spec_step(cfg, tp, s1, m, rand) {
                    lemma_drain_readers(cfg, tp, s2, level, rand, acc + evs);
                }
            }
        }
    }
}

// =============================================================================
// The drain one message at a time (the incremental exec's view of `spec_drain`)
// =============================================================================

/// Nothing is expected at `level`: the drain stops.
pub proof fn lemma_drain_off(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
)
    requires
        !(spec_expected(s.phase) matches Some((l, _)) && l == level),
    ensures
        spec_drain(cfg, tp, s, level, rand, acc) == (s, Ok::<Seq<SpecTlsEvent>, u64>(acc)),
{
}

/// The reader at `level` holds no whole message yet: the drain stops.
pub proof fn lemma_drain_none(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    ty: u8,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
)
    requires
        spec_expected(s.phase) == Some((level, ty)),
        rfc_next_message(spec_reader(s, level), ty) == Ok::<Option<nat>, u64>(None),
    ensures
        spec_drain(cfg, tp, s, level, rand, acc) == (s, Ok::<Seq<SpecTlsEvent>, u64>(acc)),
{
}

/// `spec_with_reader` twice is the second.
pub proof fn lemma_with_reader2(s: SpecServerHs, l: Level, x: Seq<u8>, y: Seq<u8>)
    ensures
        spec_with_reader(spec_with_reader(s, l, x), l, y) == spec_with_reader(s, l, y),
        !(l is OneRtt) ==> spec_reader(spec_with_reader(s, l, x), l) == x,
        spec_with_reader(s, l, x).phase == s.phase,
{
}

/// The reader begins with the whole message `r`: the drain steps it, the rest staying in the reader.
pub proof fn lemma_drain_msg(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    ty: u8,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
    r: Seq<u8>,
    rest: Seq<u8>,
)
    requires
        spec_expected(s.phase) == Some((level, ty)),
        rfc_next_message(r, ty) == Ok::<Option<nat>, u64>(Some(r.len())),
    ensures
        spec_drain(cfg, tp, spec_with_reader(s, level, r + rest), level, rand, acc) == (match spec_step(
            cfg,
            tp,
            spec_with_reader(s, level, rest),
            r,
            rand,
        ) {
            Err(e) => (spec_failed(spec_with_reader(s, level, rest), e), Err(e)),
            Ok((s2, evs)) => spec_drain(cfg, tp, s2, level, rand, acc + evs),
        }),
{
    hide(spec_step);
    theorem_next_message_extend(r, rest, ty);
    assert((r + rest).take(r.len() as int) =~= r);
    assert((r + rest).skip(r.len() as int) =~= rest);
    lemma_with_reader2(s, level, r + rest, rest);
}

/// The reader begins with a refused message: the drain fails with its alert.
pub proof fn lemma_drain_err(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    ty: u8,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
    r: Seq<u8>,
    rest: Seq<u8>,
    e: u64,
)
    requires
        spec_expected(s.phase) == Some((level, ty)),
        rfc_next_message(r, ty) == Err::<Option<nat>, u64>(e),
    ensures
        spec_drain(cfg, tp, spec_with_reader(s, level, r + rest), level, rand, acc) == (spec_failed(
            spec_with_reader(s, level, r + rest),
            e,
        ), Err::<Seq<SpecTlsEvent>, u64>(e)),
{
    hide(spec_step);
    theorem_next_message_extend(r, rest, ty);
    lemma_with_reader2(s, level, r + rest, rest);
}

} // verus!

pub use crate::hs_exec::{ServerHandshake, EV_CAP};
