//! `QuicServerG<'a, C, T, H, S>` (fill QT-7, `impl QuicServerApi`): one QUIC+TLS+HTTP/3 connection over any
//! `H3ServerApi` (the connection's and h3's only door) and any `TlsApi`. `C` and `H` are the connection and h3 types
//! `S` is built over; the glue never names them (ruling QSG-R1: they stay as parameters, so the shell's
//! instantiation reads `QuicServerG<Connection, TlsServer, H3Conn, H3ServerG<Connection, H3Conn>>`).
//!
//! The fields are legacy `QuicServer`'s, with `S` for `H3Server` and `T` for `TlsServer`; the view is
//! `SpecQuicServer`, and `wf` is the callees' `wf` with the glue's invariant over the view (`inv::qsg_inv`).
#![allow(unused_imports)]
use vstd::prelude::*;
#[allow(unused_imports)]
use quic::api::p4d::{H3sKpApi};
#[allow(unused_imports)]
use self::kp::*;

use crate::api::*;
use crate::api_spec::qs_view::*;
use crate::glue::TlsCall;
use byteq::capvec::CapVec;
use core::marker::PhantomData;
use quic::aead::{KeyPair, MAX_UDP_PAYLOAD};
use quic::api::conn::ConnApi;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::PathId;
use quic::h3_server_api::*;
use h3::api::H3Api;
use tls::api::TlsApi;
use tls::flight::Level;
#[cfg(verus_keep_ghost)]
use tls::api::mem_tls;
#[cfg(verus_keep_ghost)]
use crate::compose::lemma_qs_mem_parts;

pub mod accept;
pub mod api_impl;
pub mod apply;
pub mod cost;
pub mod events;
pub mod feed;
#[cfg(verus_keep_ghost)]
pub mod given;
pub mod got;
pub mod hello;
pub mod inv;
pub mod keychg;
pub mod keys;
pub mod kp;
pub mod logrx;
pub mod ops;
/// The bytes TLS sent are the bytes QUIC was given.
#[cfg(verus_keep_ghost)]
pub mod out;
/// N7 (COORD-R3).
pub mod paths;
pub mod stash;
pub mod reads;
pub mod sends;
#[cfg(verus_keep_ghost)]
pub mod feds;
#[cfg(verus_keep_ghost)]
pub mod recs;
pub mod acked;
#[cfg(verus_keep_ghost)]
pub mod polls;
pub mod limit;

pub mod gen_why;
pub mod worn;
pub mod rans;
#[cfg(verus_keep_ghost)]
pub mod cuts;
#[cfg(verus_keep_ghost)]
pub mod idled;
#[cfg(verus_keep_ghost)]
pub mod went;
#[cfg(verus_keep_ghost)]
pub mod newpath;
#[cfg(verus_keep_ghost)]
pub mod stamps;
pub mod pipe;
pub mod pump;
pub mod receive;
#[cfg(verus_keep_ghost)]
pub mod rx;
pub mod seal_all;
pub mod settle;
pub mod steps;
pub mod tls_step;
#[cfg(verus_keep_ghost)]
pub mod turned;
#[cfg(verus_keep_ghost)]
pub mod heard_one;
#[cfg(verus_keep_ghost)]
pub mod unheard;
pub mod tls_tp;

use inv::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_kp::{lemma_keys_ordered, v_keys_ordered, v_keys_tls};

verus! {

/// T7: `QuicServerG`'s own fields, its glue and TLS not included (each counts itself; rustc checks it, at the end of this
/// file): the key slots, the key phase, the next secrets, and the transport parameters' parser and its result, whose heap
/// buffers `TlsTp::mem_len` counts.
pub const QSG_OWN_BYTES: usize = 2048;

/// D13's stash: a well-formed buffer reserved for at most one UDP payload.
pub open spec fn stash_wf(s: Option<(CapVec<u8>, PathId)>) -> bool {
    s matches Some((v, _)) ==> v.wf() && v.cap() <= MAX_UDP_PAYLOAD
}

/// The bytes the stash reserves.
pub open spec fn stash_bytes(s: Option<(CapVec<u8>, PathId)>) -> nat {
    match s {
        Some((v, _)) => v.cap(),
        None => 0,
    }
}

pub struct QuicServerG<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> {
    pub s: S,
    /// TLS, and the client's transport parameters parsed as they arrive.
    pub tls: tls_tp::TlsTp<T>,
    pub keys: [Option<KeyPair>; 3],
    /// TLS's receive level: Initial; Handshake at `Secrets { Handshake }`; OneRtt at `Complete`.
    pub level: Level,
    /// `crypto_end(Initial)` when `level` left Initial.
    pub init_end: u64,
    /// The Initial and Handshake CRYPTO bytes handed to TLS so far.
    pub fed_i: u64,
    pub fed_h: u64,
    /// The connection when `level` left Initial.
    pub init_rx: Ghost<SpecConn>,
    /// D13: the datagram `receive` left CRYPTO backlog after while the handshake was incomplete, and its path.
    pub stash: Option<(CapVec<u8>, PathId)>,
    pub log: Ghost<Seq<TlsCall>>,
    /// P4D-IF3: the 1-RTT key phase, its next phase's secrets, the failed packets it does not count (`SpecQuicServer`).
    pub kp: Option<quic::key_phase::KeyPhase>,
    pub sec: Option<([u8; 32], [u8; 32])>,
    pub failed_lh: u64,
    pub _p: PhantomData<(C, H, &'a ())>,
}

pub open spec fn stash_view(s: Option<(CapVec<u8>, PathId)>) -> Option<(Seq<u8>, PathId)> {
    match s {
        Some((v, p)) => Some((v@, p)),
        None => None,
    }
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    pub open spec fn view(&self) -> SpecQuicServer {
        SpecQuicServer {
            h3s: self.s.view(),
            tls: self.tls.view(),
            keys: self.keys.deep_view(),
            level: self.level,
            init_end: self.init_end,
            fed_i: self.fed_i,
            fed_h: self.fed_h,
            init_rx: self.init_rx@,
            stash: stash_view(self.stash),
            log: self.log@,
            kp: quic::api::p4d::opt_kp_view(self.kp),
            sec: match self.sec {
                Some((c, s)) => Some((c@, s@)),
                None => None,
            },
            failed_lh: self.failed_lh as nat,
        }
    }

    pub open spec fn wf(&self) -> bool {
        &&& self.wf_mid()
        &&& qsg_inv(self.view())
    }

    /// `wf`, but that HTTP/3 may still have to start.
    pub open spec fn wf_mid(&self) -> bool {
        &&& self.s.wf()
        &&& self.tls.wf()
        &&& quic::api::p4d::opt_kp_wf(self.kp)
        &&& stash_wf(self.stash)
        &&& inv::qsg_mid(self.view())
    }

    /// T7: the glue's, TLS's, the stash's and the struct's own bytes.
    pub open spec fn mem_len(&self) -> nat {
        self.s.mem_len() + self.tls.mem_len() + QSG_OWN_BYTES as nat + stash_bytes(self.stash)
    }

    /// The streams the client allows it are those its log says.
    #[verifier::spinoff_prover]
    pub proof fn lemma_few(&self)
        requires
            self.wf(),
        ensures
            crate::api_spec::qs_credit::few_told(self.view()),
            quic::conn::conn_ld_ok(self.view().h3s.conn),
    {
        let v = self.view();
        self.lemma_wf();
        assert(crate::api_spec::qs_link::link_ok(v));
        assert(crate::api_spec::qs_tls::told(v));
        reveal(inv::qsg_done_ok);
        crate::api_spec::qs_credit::lemma_few_told(v);
    }

    /// HTTP/3 has started once the handshake is complete, by the log.
    #[verifier::spinoff_prover]
    pub proof fn lemma_on(&self)
        requires
            self.wf(),
        ensures
            self.view().h3s.conn.v_phase_spec() is Open && crate::api_spec::qs_credit::log_done(self.view().tls.cfg, self.view().tls.tp, self.view().log)
                ==> self.view().h3s.started,
    {
        let v = self.view();
        assert(crate::api_spec::qs_link::link_ok(v));
        assert(crate::api_spec::qs_tls::told(v));
        reveal(inv::qsg_done_ok);
        crate::api_spec::qs_credit::lemma_on_told(v);
    }

    /// While it is open, nothing received must have ended it; and `lemma_few`.
    pub proof fn lemma_unbroken(&self)
        requires
            self.wf(),
        ensures
            crate::api_spec::tls_broke::unbroken(self.view()),
            crate::api_spec::qs_credit::few_told(self.view()),
            crate::api_spec::qs_keyed::keyed(self.view()),
    {
        self.lemma_few();
        self.lemma_wf();
        self.tls.lemma_wf();
        reveal(inv::qsg_known_ok);
        out::lemma_out_wf(self.view());
        crate::unbroken::lemma_unbroken(self.view());
    }

    /// Of `wf` it asks all but `h3_on`, which does not hold between the two passes over a datagram (`receive.rs`, `lemma_mid_sound`).
    pub proof fn lemma_wf(&self)
        requires
            self.s.wf(),
            self.tls.wf(),
            quic::api::p4d::opt_kp_wf(self.kp),
            stash_wf(self.stash),
            inv::qsg_conn_ok(self.view()),
            inv::qsg_keys_ok(self.view()),
            crate::api_spec::qs_kp::qs_kp_inv(self.view()),
        ensures
            qs_inv(self.view()),
            self.mem_len() <= mem_qs(),
            qs_events(self.view()) <= qs_events_cap(),
            self.view().v_conn_spec().v_updates_spec().len() <= quic::conn::CID_UPDATES_CAP as nat,
            quic::api::conn::conn_inv(self.view().v_conn_spec()),
            // Clause C (`TlsApi::lemma_wf`).
            tls::rfc8446::rfc8446_server(self.view().tls.cfg, self.view().tls.tp, self.view().tls.wire),
            v_tls_fed(self.view()),
            v_tls_sent(self.view()),
            // Both sides' transport parameters are those of the handshake (RFC 9001 §8.2).
            tp_told(self.view().v_conn_spec(), self.view().tls),
            // The alert TLS failed with is the code the connection closed with (RFC 9001 §4.8).
            v_tls_failed(self.view()),
            // The keys of a level that ended are gone (RFC 9001 §4.9.1, §4.9.2).
            v_keys_dropped(self.view()),
            // Higher packet numbers go with the same or newer keys, each phase's of TLS's secrets (RFC 9001 §5.5, §6.1, §6.4).
            v_keys_ordered(self.view()),
            v_keys_tls(self.view()),
            // An open connection has installed every key TLS gave (RFC 9001 §4.1.4).
            crate::api_spec::qs_opens::keys_given(self.view()),
            self.view().v_conn_spec().v_phase_spec() is Open ==> v_tls_going(self.view()),
    {
        self.lemma_mid();
    }

    /// So of the state between `receive`'s two passes.
    #[verifier::spinoff_prover]
    pub proof fn lemma_mid(&self)
        requires
            self.wf_mid(),
        ensures
            qs_inv(self.view()),
            self.mem_len() <= mem_qs(),
            qs_events(self.view()) <= qs_events_cap(),
            self.view().v_conn_spec().v_updates_spec().len() <= quic::conn::CID_UPDATES_CAP as nat,
            quic::api::conn::conn_inv(self.view().v_conn_spec()),
            // Clause C (`TlsApi::lemma_wf`).
            tls::rfc8446::rfc8446_server(self.view().tls.cfg, self.view().tls.tp, self.view().tls.wire),
            v_tls_fed(self.view()),
            v_tls_sent(self.view()),
            // Both sides' transport parameters are those of the handshake (RFC 9001 §8.2).
            tp_told(self.view().v_conn_spec(), self.view().tls),
            // The alert TLS failed with is the code the connection closed with (RFC 9001 §4.8).
            v_tls_failed(self.view()),
            // The keys of a level that ended are gone (RFC 9001 §4.9.1, §4.9.2).
            v_keys_dropped(self.view()),
            // Higher packet numbers go with the same or newer keys, each phase's of TLS's secrets (RFC 9001 §5.5, §6.1, §6.4).
            v_keys_ordered(self.view()),
            v_keys_tls(self.view()),
            // An open connection has installed every key TLS gave (RFC 9001 §4.1.4).
            crate::api_spec::qs_opens::keys_given(self.view()),
            self.view().v_conn_spec().v_phase_spec() is Open ==> v_tls_going(self.view()),
    {
        self.s.lemma_wf();
        reveal(inv::qsg_done_ok);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(self.s.view().conn);
        let ev = self.s.view().conn.v_events_spec();
        quic::streams::lemma_events_load_eq(quic::recv_stream::event_views(ev));
        assert(quic::recv_stream::event_views(ev).len() == ev.len());
        self.tls.lemma_wf();
        reveal(rx::qsg_rx_ok);
        reveal(inv::qsg_known_ok);
        reveal(inv::ended_ok);
        out::lemma_out_wf(self.view());
        lemma_keys_ordered(self.view());
        inv::lemma_keys_given(self.view());
        crate::ate::lemma_all_ate(self.view());
        crate::ate::lemma_all_waits(self.view());
        assert(crate::api_spec::qs_tls::told(self.view()));
        crate::api_spec::qs_ate::lemma_all_queued(self.view());
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_tp_known_spec(self.s.view().conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(self.s.view().conn, quic::payload::PacketKind::Initial);
        tls::rfc8446_run::lemma_alert_code(self.view().tls.cfg, self.view().tls.tp, self.view().tls.wire);
        lemma_qs_mem_parts();
        if crate::qsg::tls_tp::tp_open(self.tls.view().hs) {
            // No streams yet, so the parser's bytes are in their share.
            assert(!self.s.view().conn.v_peer_tp_known_spec()) by { reveal(crate::qsg::inv::qsg_phase_ok); }
            self.s.lemma_mem_early();
        }
    }
}

} // verus!

type OwnProbe = QuicServerG<'static, quic::conn::Connection, tls::recorded::TlsServer<'static>, h3::conn::H3Conn,
    quic::h3s_glue::H3ServerG<quic::conn::Connection, h3::conn::H3Conn>>;
const _: () = assert!(
    core::mem::size_of::<OwnProbe>() <= core::mem::size_of::<quic::h3s_glue::H3ServerG<quic::conn::Connection, h3::conn::H3Conn>>()
        + core::mem::size_of::<tls::recorded::TlsServer<'static>>() + QSG_OWN_BYTES
);

// Duvet exceptions the old `quictls::server` carried (moved here by the cutover, unchanged): what RFC 8446 and RFC 9001
// leave to a TLS record layer, to 0-RTT, or to a client, none of which the glue has.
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

// Duvet exceptions: the MUSTs of RFC 9000, 9001 and 9002 (and RFC 8446 §5.1, §6) that bind a client, IANA or a
// specification, or that name a feature this server does not offer.
//= https://www.rfc-editor.org/rfc/rfc9000#section-5.2.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If a client receives a packet that uses a different version than it initially selected, it MUST discard that
//# packet.
//= https://www.rfc-editor.org/rfc/rfc9000#section-6.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client that supports only this version of QUIC MUST abandon the current connection attempt if it receives a
//# Version Negotiation packet, with the following two exceptions. A client MUST discard any Version Negotiation
//# packet if it has received and successfully processed any other packet, including an earlier Version Negotiation
//# packet. A client MUST discard a Version Negotiation packet that lists the QUIC version selected by the client.
//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# This token MUST be repeated by the client in all Initial packets it sends for that connection after it receives
//# the Retry packet.
//= https://www.rfc-editor.org/rfc/rfc9000#section-9.6.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If path validation fails, the client MUST continue sending all future packets to the server's original IP
//# address.
//= https://www.rfc-editor.org/rfc/rfc9000#section-9.6.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client that migrates to a preferred address MUST validate the address it chooses before migrating; see Section
//# 21.5.3.
//= https://www.rfc-editor.org/rfc/rfc9000#section-9.6.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST NOT use these for other connections, including connections that are resumed from the current
//# connection.
//= https://www.rfc-editor.org/rfc/rfc9000#section-9.6.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If path validation of the server's preferred address succeeds, the client MUST abandon validation of the
//# original address and migrate to using the server's preferred address.
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.5
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# The value in the Unused field is set to an arbitrary value by the server; a client MUST ignore these bits.
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.5.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST discard a Retry packet that contains a Source Connection ID field that is identical to the
//# Destination Connection ID field of its Initial packet. The client MUST use the value from the Source Connection
//# ID field of the Retry packet in the Destination Connection ID field of subsequent packets that it sends.
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.5.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST accept and process at most one Retry packet for each connection attempt. After the client has
//# received and processed an Initial or Retry packet from the server, it MUST discard any subsequent Retry packets
//# that it receives. Clients MUST discard Retry packets that have a Retry Integrity Tag that cannot be validated;
//# see Section 5.8 of [QUIC-TLS].
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.5.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST discard a Retry packet with a zero-length Retry Token field.
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.5.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# The client MUST NOT change the Source Connection ID because the server could include the connection ID as part
//# of its token validation logic; see Section 8.1.4.
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.5.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST use the same cryptographic handshake message it included in this packet.
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.5.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST NOT reset the packet number for any packet number space after processing a Retry packet.
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST treat a violation of these requirements as a connection error of type TRANSPORT_PARAMETER_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.7
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST treat receipt of a NEW_TOKEN frame with an empty Token field as a connection error of type
//# FRAME_ENCODING_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.7
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Clients MUST NOT send NEW_TOKEN frames.
//= https://www.rfc-editor.org/rfc/rfc9000#section-21.5.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST NOT send non-probing frames to a preferred address prior to validating that address; see Section
//# 8.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Clients MUST NOT offer TLS versions older than 1.3.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST authenticate the identity of the server.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.6.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST treat receipt of a NewSessionTicket that contains an early_data extension with any other value as
//# a connection error of type PROTOCOL_VIOLATION.
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.7
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Even if it has 1-RTT secrets, a client MUST NOT process incoming 1-RTT protected packets before the TLS
//# handshake is complete.
//= https://www.rfc-editor.org/rfc/rfc9001#section-8.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# While [ALPN] only specifies that servers use this alert, QUIC clients MUST use error 0x0178 to terminate a
//# connection when ALPN negotiation fails.
//= https://www.rfc-editor.org/rfc/rfc9001#section-8.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Similarly, a client MUST treat the selection of an incompatible application protocol by a server as a connection
//# error of type 0x0178.
//= https://www.rfc-editor.org/rfc/rfc9001#section-8.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST NOT request the use of the TLS 1.3 compatibility mode.
//= https://www.rfc-editor.org/rfc/rfc9001#section-9.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# First, the packet containing a ClientHello MUST be padded to a minimum size.
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.2.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# That is, the client MUST set the PTO timer if the client has not received an acknowledgment for any of its
//# Handshake packets and the handshake is not confirmed (see Section 4.1.2 of [QUIC-TLS]), even if there are no
//# packets in flight. When the PTO fires, the client MUST send a Handshake packet if it has Handshake keys,
//# otherwise it MUST send an Initial packet in a UDP datagram with a payload of at least 1200 bytes.
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//= type=exception
//= reason=This server never initiates migration and never sends from another local address.
//# An endpoint that receives this transport parameter MUST NOT use a new local address when sending to the address
//# that the peer used during the handshake.
//= https://www.rfc-editor.org/rfc/rfc9000#section-9.6.2
//= type=exception
//= reason=Vacuous: this server never sends preferred_address (`SpecTp`, which `spec_server_tp_bytes` writes, has no such field), so nobody migrates to one.
//# The server MUST send non- probing packets from its original address until it receives a non- probing packet from
//# the client at its preferred address and until the server has validated the new path. The server MUST probe on
//# the path toward the client from its preferred address.
//= https://www.rfc-editor.org/rfc/rfc9000#section-9.6.3
//= type=exception
//= reason=Vacuous: this server never sends preferred_address (`SpecTp`, which `spec_server_tp_bytes` writes, has no such field), so nobody migrates to one.
//# If packets received at the server's preferred address have a different source address than observed from the
//# client during the handshake, the server MUST protect against potential attacks as described in Sections 9.3.1
//# and 9.3.2.
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//= type=exception
//= reason=Vacuous: this server never sends preferred_address (`SpecTp`, which `spec_server_tp_bytes` writes, has no such field), so nobody migrates to one.
//# A server that chooses a zero-length connection ID MUST NOT provide a preferred address. Similarly, a server MUST
//# NOT include a zero- length connection ID in this transport parameter.
//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.4
//= type=exception
//= reason=Vacuous: this server sends no NEW_TOKEN frame and no NewSessionTicket (docs/requirements.md, "Declined").
//# Tokens sent in NEW_TOKEN frames MUST include information that allows the server to verify that the client IP
//# address has not changed from when the token was issued.
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.7
//= type=exception
//= reason=Vacuous: this server sends no NEW_TOKEN frame and no NewSessionTicket (docs/requirements.md, "Declined").
//# The token MUST NOT be empty.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.6.1
//= type=exception
//= reason=Vacuous: this server sends no NEW_TOKEN frame and no NewSessionTicket (docs/requirements.md, "Declined").
//# Servers MUST NOT send the early_data extension with a max_early_data_size field set to any value other than
//# 0xffffffff.
//= https://www.rfc-editor.org/rfc/rfc9001#section-9.2
//= type=exception
//= reason=Vacuous: this server sends no NEW_TOKEN frame and no NewSessionTicket (docs/requirements.md, "Declined").
//# These MUST NOT be used to communicate application semantics between endpoints; clients MUST treat them as opaque
//# values.
//= https://www.rfc-editor.org/rfc/rfc9001#section-9.2
//= type=exception
//= reason=0-RTT is declined: 0-RTT packets are dropped unopened (`rfc_unprotect`), so no early data can be replayed.
//# Endpoints MUST implement and use the replay protections described in [TLS13], however it is recognized that
//# these protections are imperfect.
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.21
//= type=exception
//= reason=No QUIC extension frame is implemented: `serialize_payload` writes RFC 9000 frames only.
//# An extension to QUIC that wishes to use a new type of frame MUST first ensure that a peer is able to understand
//# the frame.
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.21
//= type=exception
//= reason=No QUIC extension frame is implemented: `serialize_payload` writes RFC 9000 frames only.
//# Extension frames MUST be congestion controlled and MUST cause an ACK frame to be sent.
//= https://www.rfc-editor.org/rfc/rfc9000#section-21.5
//= type=exception
//= reason=Binds whoever specifies a TLS version, cipher suite, header protection, extension or application protocol for QUIC, not an endpoint.
//# Any future extension that allows server migration MUST also define countermeasures for forgery attacks.
//= https://www.rfc-editor.org/rfc/rfc9000#section-21.12
//= type=exception
//= reason=Binds whoever specifies a TLS version, cipher suite, header protection, extension or application protocol for QUIC, not an endpoint.
//# Future versions of QUIC that use Version Negotiation packets MUST define a mechanism that is robust against
//# version downgrade attacks.
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.1
//= type=exception
//= reason=Binds whoever specifies a TLS version, cipher suite, header protection, extension or application protocol for QUIC, not an endpoint.
//# Other versions of TLS MUST provide a similar function in order to be used with QUIC.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//= type=exception
//= reason=Binds whoever specifies a TLS version, cipher suite, header protection, extension or application protocol for QUIC, not an endpoint.
//# Any TLS cipher suite that is specified for use with QUIC MUST define limits on the use of the associated AEAD
//# function that preserves margins for confidentiality and integrity. That is, limits MUST be specified for the
//# number of packets that can be authenticated and for the number of packets that can fail authentication.
//= https://www.rfc-editor.org/rfc/rfc9001#section-9.2
//= type=exception
//= reason=Binds whoever specifies a TLS version, cipher suite, header protection, extension or application protocol for QUIC, not an endpoint.
//# An application protocol that uses QUIC MUST describe how the protocol uses 0-RTT and the measures that are
//# employed to protect against replay attack.
//= https://www.rfc-editor.org/rfc/rfc9001#section-9.2
//= type=exception
//= reason=Binds whoever specifies a TLS version, cipher suite, header protection, extension or application protocol for QUIC, not an endpoint.
//# QUIC extensions MUST either describe how replay attacks affect their operation or prohibit the use of the
//# extension in 0-RTT. Application protocols MUST either prohibit the use of extensions that carry application
//# semantics in 0-RTT or provide replay mitigation strategies.
//= https://www.rfc-editor.org/rfc/rfc9001#section-9.4
//= type=exception
//= reason=Binds whoever specifies a TLS version, cipher suite, header protection, extension or application protocol for QUIC, not an endpoint.
//# Future header protection variants based on this construction MUST use a PRF to ensure equivalent security
//# guarantees.
//= https://www.rfc-editor.org/rfc/rfc9000#section-22.1.2
//= type=exception
//= reason=IANA registry procedure, not endpoint behaviour.
//# IANA MUST allocate the selected codepoint if the codepoint is unassigned and the requirements of the
//# registration policy are met.
//= https://www.rfc-editor.org/rfc/rfc9000#section-22.1.3
//= type=exception
//= reason=IANA registry procedure, not endpoint behaviour.
//# A request to remove a codepoint MUST be reviewed by the designated experts. The experts MUST attempt to
//# determine whether the codepoint is still in use.
//= https://www.rfc-editor.org/rfc/rfc9000#section-22.1.3
//= type=exception
//= reason=IANA registry procedure, not endpoint behaviour.
//# If any use of the codepoints is identified by this search or a request to update the registration is made, the
//# codepoint MUST NOT be reclaimed.
//= https://www.rfc-editor.org/rfc/rfc9000#section-22.1.4
//= type=exception
//= reason=IANA registry procedure, not endpoint behaviour.
//# All registrations made by Standards Track publications MUST be permanent.
//= https://www.rfc-editor.org/rfc/rfc9000#section-22.2
//= type=exception
//= reason=IANA registry procedure, not endpoint behaviour.
//# All codepoints that follow the pattern 0x?a?a?a?a are reserved, MUST NOT be assigned by IANA, and MUST NOT
//# appear in the listing of assigned values.
//= https://www.rfc-editor.org/rfc/rfc9000#section-22.3
//= type=exception
//= reason=IANA registry procedure, not endpoint behaviour.
//# In addition to the fields listed in Section 22.1.1, permanent registrations in this registry MUST include the
//# following field:
//= https://www.rfc-editor.org/rfc/rfc9000#section-22.3
//= type=exception
//= reason=IANA registry procedure, not endpoint behaviour.
//# Each value of the form "31 * N + 27" for integer values of N (that is, 27, 58, 89, ...) are reserved; these
//# values MUST NOT be assigned by IANA and MUST NOT appear in the listing of assigned values.
//= https://www.rfc-editor.org/rfc/rfc9000#section-22.4
//= type=exception
//= reason=IANA registry procedure, not endpoint behaviour.
//# In addition to the fields listed in Section 22.1.1, permanent registrations in this registry MUST include the
//# following field:
//= https://www.rfc-editor.org/rfc/rfc9000#section-22.5
//= type=exception
//= reason=IANA registry procedure, not endpoint behaviour.
//# In addition to the fields listed in Section 22.1.1, permanent registrations in this registry MUST include the
//# following fields:
//= https://www.rfc-editor.org/rfc/rfc9001#section-8.2
//= type=exception
//= reason=Vacuous: this TLS runs only in QUIC CRYPTO frames; there is no other transport.
//# A fatal unsupported_extension alert MUST be sent by an implementation that supports this extension if the
//# extension is received when the transport is not QUIC.
//= https://www.rfc-editor.org/rfc/rfc9002#section-7
//= type=exception
//= reason=Vacuous: the controller is the NewReno of RFC 9002 §7 (`cc_on_acked`, `cc_on_lost`), not a different one.
//# If a sender uses a different controller than that specified in this document, the chosen controller MUST conform
//# to the congestion control guidelines specified in Section 3.1 of [RFC8085].
//= https://www.rfc-editor.org/rfc/rfc8446#section-6
//= type=exception
//= reason=QUIC carries no TLS alert records (RFC 9001 §4.8), so none is received; the peer's error is a CONNECTION_CLOSE.
//# Upon receiving an error alert, the TLS implementation SHOULD indicate an error to the application and MUST NOT
//# allow any further data to be sent or received on the connection.
//= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4), so there is no record boundary; RFC 9001 §4.1.3 replaces the check and its code (`allowed_qs_key_changes_err`).
//# Implementations MUST verify that all messages immediately preceding a key change align with a record boundary;
//# if not, then they MUST terminate the connection with an "unexpected_message" alert. Because the ClientHello,
//# EndOfEarlyData, ServerHello, Finished, and KeyUpdate messages can immediately precede a key change,
//# implementations MUST send these messages in alignment with a record boundary.