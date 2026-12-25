//! The keys a connection must hold: while it is open or closing, each packet number space that is live has its keys once TLS gave
//! them, and what needs a level's keys (bytes TLS wrote there, a packet processed there, the handshake's end) came after them.
//! So no packet is built at a level without keys, nor one the 1-RTT keys' confidentiality limit leaves out: what the connection
//! logs as sent is sent (docs/rca/2026-12-24-logged-not-sent.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_held::*;
use super::qs_view::*;
use crate::glue::*;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::p4d::*;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use tls::flight::Level;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.4
//# As keys at a given encryption level become available to TLS, TLS
//# indicates to QUIC that reading or writing keys at that encryption
//# level are available.
/// TLS wrote at the Handshake level only after it gave that level's keys, and the handshake completed only after the 1-RTT ones.
#[verifier::opaque]
pub open spec fn wrote_ok(c: SpecConn, log: Seq<TlsCall>) -> bool {
    &&& c.v_tls_out().h.len() > 0 ==> installed(log, Level::Handshake)
    &&& c.v_live(PacketKind::OneRtt) ==> installed(log, Level::OneRtt)
}

/// The most packets one key phase has sealed on an open connection: past `ku_close_at` the next datagram, three packets at most,
/// is under new keys, or the connection closes (RFC 9001 §6.6).
pub open spec fn open_seals() -> nat {
    ku_close_at() + 2
}

/// Open or Closing: it may send.
pub open spec fn sends(c: SpecConn) -> bool {
    c.v_phase_spec() is Open || c.v_phase_spec() is Closing
}

/// The packets sealed under `kp` leave room for the closes there may still be (RFC 9001 §6.6).
pub open spec fn seals_in(c: SpecConn, kp: Option<SpecKeyPhase>) -> bool {
    sends(c) ==> (kp matches Some(k) ==> k.sent <= open_seals() + (if c.v_phase_spec() is Open { 0 } else { c.v_closes() }))
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# Endpoints MUST initiate a key update
//# before sending more protected packets than the confidentiality limit
//# for the selected AEAD permits.
/// The keys of each live space are held once TLS gave them; a Handshake packet was processed only with keys to open it; and the
/// packets sealed under the 1-RTT keys leave room for every close there may still be.
#[verifier::opaque]
pub open spec fn keyed(v: SpecQuicServer) -> bool {
    let c = v.h3s.conn;
    sends(c) ==> {
        &&& c.v_live(PacketKind::Initial) ==> v.keys[0] is Some
        &&& c.v_live(PacketKind::Handshake) && installed(v.log, Level::Handshake) ==> v.keys[1] is Some
        &&& c.v_live(PacketKind::OneRtt) && installed(v.log, Level::OneRtt) ==> v.kp is Some
        &&& c.v_phase_spec() is Open && installed(v.log, Level::OneRtt) ==> v.kp is Some
        &&& c.v_recv(PacketKind::Handshake).received_pns() != Set::<u64>::empty() ==> installed(v.log, Level::Handshake)
        // the packet that took the Initial space, even one that ended the connection
        &&& c.v_live(PacketKind::Handshake) && !c.v_live(PacketKind::Initial) ==> installed(v.log, Level::Handshake)
        &&& seals_in(c, v.kp)
    }
}

/// A connection step that begins nothing keys are needed for (`v_pns_same`), the keys held as they were.
pub proof fn lemma_keyed_kept(o: SpecQuicServer, n: SpecQuicServer)
    requires
        keyed(o),
        n.h3s.conn.v_pns_keyed(o.h3s.conn),
        n.h3s.conn.v_phase_spec() is Open ==> o.h3s.conn.v_phase_spec() is Open,
        n.keys == o.keys,
        n.kp == o.kp || (n.kp is Some <==> o.kp is Some) && seals_in(n.h3s.conn, n.kp),
        installed(n.log, Level::Handshake) == installed(o.log, Level::Handshake),
        installed(n.log, Level::OneRtt) == installed(o.log, Level::OneRtt),
    ensures
        keyed(n),
{
    reveal(keyed);
    let (c, b) = (n.h3s.conn, o.h3s.conn);
    lemma_unfold_v_pns_same(c, b);
    lemma_unfold_v_keyed_same(c, b);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_phase_spec(b);
    lemma_unfold_v_recv(c, PacketKind::Handshake);
    lemma_unfold_v_recv(b, PacketKind::Handshake);
    lemma_live3(c);
    lemma_live3(b);
}

/// `v_live` by level.
pub proof fn lemma_live3(c: SpecConn)
    ensures
        c.v_live(PacketKind::Initial) == c.live.live_i,
        c.v_live(PacketKind::Handshake) == c.live.live_h,
        c.v_live(PacketKind::OneRtt) == c.live.complete,
{
    lemma_unfold_v_live(c, PacketKind::Initial);
    lemma_unfold_v_live(c, PacketKind::Handshake);
    lemma_unfold_v_live(c, PacketKind::OneRtt);
}

/// No Handshake packet was processed in a step that processed no packet (`v_pns_same`).
pub proof fn lemma_none_kept(c: SpecConn, o: SpecConn)
    requires
        c.v_pns_keyed(o),
    ensures
        hs_none_kept(c, o),
        sends(c) ==> sends(o) && (c.v_live(PacketKind::Handshake) ==> o.v_live(PacketKind::Handshake)),
{
    lemma_unfold_v_pns_same(c, o);
    lemma_unfold_v_keyed_same(c, o);
    lemma_unfold_v_phase_spec(o);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_recv(c, PacketKind::Handshake);
    lemma_unfold_v_recv(o, PacketKind::Handshake);
    lemma_live3(c);
    lemma_live3(o);
}

/// `keyed` reads the log's installs alone.
pub proof fn lemma_keyed_log(o: SpecQuicServer, n: SpecQuicServer)
    requires
        keyed(o),
        n.h3s.conn == o.h3s.conn,
        n.keys == o.keys,
        n.kp == o.kp,
        installed(n.log, Level::Handshake) == installed(o.log, Level::Handshake),
        installed(n.log, Level::OneRtt) == installed(o.log, Level::OneRtt),
    ensures
        keyed(n),
{
    reveal(keyed);
}

/// Keys forgotten, each with its space (`QuicServerG::sync_keys`).
pub proof fn lemma_keyed_forget(o: SpecQuicServer, n: SpecQuicServer)
    requires
        keyed(o),
        n.h3s.conn == o.h3s.conn,
        n.log == o.log,
        o.h3s.conn.v_live(PacketKind::Initial) ==> n.keys[0] == o.keys[0],
        o.h3s.conn.v_live(PacketKind::Handshake) ==> n.keys[1] == o.keys[1],
        o.h3s.conn.v_live(PacketKind::OneRtt) || o.h3s.conn.v_phase_spec() is Open ==> n.kp == o.kp,
        n.kp is None || n.kp == o.kp,
    ensures
        keyed(n),
{
    reveal(keyed);
}

/// TLS's keys installed.
pub proof fn lemma_keyed_install(o: SpecQuicServer, n: SpecQuicServer, l: Level)
    requires
        keyed(o),
        n.h3s.conn == o.h3s.conn,
        forall|m: Level| #[trigger] installed(n.log, m) <==> m == l || installed(o.log, m),
        n.keys[0] == o.keys[0],
        if l is Handshake { n.keys[1] is Some } else { n.keys[1] == o.keys[1] },
        if l is OneRtt { n.kp matches Some(k) && k.sent == 0 } else { n.kp == o.kp },
    ensures
        keyed(n),
{
    reveal(keyed);
}

/// The packets of one datagram processed from `o` to `n`: none at Handshake without its keys, which TLS gave (`held_ok`).
pub proof fn lemma_keyed_rx(o: SpecQuicServer, n: SpecQuicServer)
    requires
        keyed(o),
        held_ok(o.log, o.keys, o.tls.cfg, o.tls.tp),
        sends(n.h3s.conn) ==> sends(o.h3s.conn),
        n.h3s.conn.v_phase_spec() is Open ==> o.h3s.conn.v_phase_spec() is Open,
        o.h3s.conn.v_phase_spec() is Closing ==> o.h3s.conn.v_closes() <= n.h3s.conn.v_closes(),
        n.h3s.conn.v_live(PacketKind::Initial) ==> o.h3s.conn.v_live(PacketKind::Initial),
        n.h3s.conn.v_live(PacketKind::Handshake) ==> o.h3s.conn.v_live(PacketKind::Handshake),
        n.h3s.conn.v_live(PacketKind::OneRtt) ==> o.h3s.conn.v_live(PacketKind::OneRtt),
        o.keys[1] is None ==> hs_none_kept(n.h3s.conn, o.h3s.conn),
        n.keys == o.keys,
        n.log == o.log,
        n.kp is None ==> o.kp is None,
        n.kp matches Some(b) ==> o.kp matches Some(a) && b.sent <= a.sent,
    ensures
        keyed(n),
{
    reveal(keyed);
    reveal(installed);
    if o.keys[1] is Some {
        reveal(held_ok);
        let i = choose|i: int| #[trigger] installs(o.log, i, Level::Handshake) && o.keys[1]->Some_0 == entry_keys(o.log[i]);
        assert(installs(n.log, i, Level::Handshake));
    }
}

/// No Handshake packet processed from `o` to `c`, if there was none yet and `c` may send: none is recorded, and none took the Initial
/// space.
pub open spec fn hs_none_kept(c: SpecConn, o: SpecConn) -> bool {
    sends(c) ==> {
        &&& o.v_recv(PacketKind::Handshake).received_pns() == Set::<u64>::empty() ==> c.v_recv(PacketKind::Handshake).received_pns()
            == Set::<u64>::empty()
        &&& c.v_live(PacketKind::Handshake) && !c.v_live(PacketKind::Initial) ==> !o.v_live(PacketKind::Initial)
    }
}

/// `wrote_ok` over a step that wrote nothing and completed no handshake.
pub proof fn lemma_wrote_kept(c: SpecConn, o: SpecConn, log: Seq<TlsCall>)
    requires
        wrote_ok(o, log),
        c.v_tls_out() == o.v_tls_out(),
        c.v_live(PacketKind::OneRtt) ==> o.v_live(PacketKind::OneRtt) || installed(log, Level::OneRtt),
    ensures
        wrote_ok(c, log),
{
    reveal(wrote_ok);
}

/// `wrote_ok` as the log grows: an install stays.
pub proof fn lemma_wrote_log(c: SpecConn, a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        wrote_ok(c, a),
        log_ext(a, b),
    ensures
        wrote_ok(c, b),
{
    reveal(wrote_ok);
    if installed(a, Level::Handshake) {
        lemma_ext_installed(a, b, Level::Handshake);
    }
    if installed(a, Level::OneRtt) {
        lemma_ext_installed(a, b, Level::OneRtt);
    }
}

// Whether each clause can fail.

/// A connection that wrote at Handshake with no key given, and one that completed the handshake so, are refused.
pub proof fn lemma_wrote_ok_rejects(c: SpecConn)
    requires
        c.v_tls_out().h.len() > 0 || c.v_live(PacketKind::OneRtt),
    ensures
        !wrote_ok(c, Seq::empty()),
{
    reveal(wrote_ok);
    reveal(installed);
}

/// A connection open with its Initial space live and no Initial keys is refused, as is one that sealed past the limit.
pub proof fn lemma_keyed_rejects(v: SpecQuicServer, k: SpecKeyPhase)
    requires
        v.h3s.conn.v_phase_spec() is Open,
        v.h3s.conn.v_live(PacketKind::Initial),
        k.sent > open_seals(),
    ensures
        v.keys[0] is None ==> !keyed(v),
        v.kp == Some(k) ==> !keyed(v),
{
    reveal(keyed);
}

} // verus!
