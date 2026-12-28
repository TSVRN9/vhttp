//! The connection against its log (`qs_acts`): while it is open, the packet numbers it has processed and the CRYPTO bytes it holds
//! are those of the packets the log took, and its keys are the log's. So a packet its pipeline opens is one the log may take
//! (`lemma_takes`, `lemma_refuses`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
use super::qs_gen::*;
use super::qs_held::*;
use super::qs_kp::*;
use super::qs_taken::*;
use super::qs_tls::*;
use super::qs_view::*;
use super::qs_walk::*;
use crate::glue::*;
use crate::keys::*;
use quic::aead::{SpecKeyPair, SpecKeys};
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_client_scid_spec, lemma_unfold_v_out_log};
use quic::api_spec::opened::*;
use quic::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::walk_gen::{lemma_short_gen, short_gen};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::{is_top, largest3, largest_ok};
use quic::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::reassembly::{rfc_carries, rfc_received};
use tls::flight::Level;
use tls::server::*;

verus! {

/// The packets the connection processed, in order (`rx_log`).
pub open spec fn rx_pkts(c: SpecConn) -> Seq<SpecPlain> {
    c.rx_log.map_values(|x: RxPkt| x.p)
}

/// The packets the connection processed are those the log took, in order.
#[verifier::opaque]
pub open spec fn pkts_told(v: SpecQuicServer) -> bool {
    rx_pkts(v.h3s.conn) == got_pkts(v.log)
}

/// No packet of the log was refused.
#[verifier::opaque]
pub open spec fn none_refused(log: Seq<TlsCall>) -> bool {
    forall|i: int| 0 <= i < log.len() ==> !(#[trigger] log[i] is Bad)
}

/// Nor was an Initial packet refused after a Handshake one was taken (RFC 9001 §4.9.1).
pub open spec fn refused_early(log: Seq<TlsCall>) -> bool {
    forall|i: int| 0 <= i < log.len() && #[trigger] log[i] is Bad && log[i]->Bad_p.kind is Initial ==> !hs_among(log.take(i))
}

/// Nor was any refused after one with the client's CONNECTION_CLOSE was taken (RFC 9000 §10.2.2).
pub open spec fn refused_unclosed(log: Seq<TlsCall>) -> bool {
    forall|i: int| 0 <= i < log.len() && #[trigger] log[i] is Bad ==> unclosed_pkts(got_pkts(log.take(i)))
}

/// None of the packets `ps` has a CONNECTION_CLOSE.
pub open spec fn unclosed_pkts(ps: Seq<SpecPlain>) -> bool {
    forall|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() ==> !(#[trigger] ps[m].frames[x] is ConnectionClose)
}

/// So of those a connection processed.
pub proof fn lemma_unclosed_rx(c: SpecConn)
    requires
        quic::rfc_conn::none_closes(c.rx_log),
    ensures
        unclosed_pkts(rx_pkts(c)),
{
    assert forall|m: int, x: int| 0 <= m < rx_pkts(c).len() && 0 <= x < rx_pkts(c)[m].frames.len() implies !(#[trigger] rx_pkts(c)[m].frames[x]
        is ConnectionClose) by {
        assert(!quic::rfc_conn::pkt_closes(c.rx_log[m]));
    }
}

/// A Handshake packet is among those taken.
pub open spec fn hs_among(log: Seq<TlsCall>) -> bool {
    exists|pn: u64| #[trigger] was_got(log, PacketKind::Handshake, pn)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-11
//# An endpoint that detects an error SHOULD signal the existence of that
//# error to its peer.
/// No frame the connection processed had to end it, nor was one the peer's CONNECTION_CLOSE.
#[verifier::opaque]
pub open spec fn judged_clean(c: SpecConn) -> bool {
    quic::rfc_conn::all_judged(quic::rfc_conn::ends_of(c), c.rx_log, c.out_log)
}

/// It says so of the connection as long as it processes no packet.
pub proof fn lemma_judged_on(c: SpecConn, o: SpecConn)
    requires
        c.hs.local_tp == o.hs.local_tp,
        c.v_client_scid_spec() == o.v_client_scid_spec(),
        c.rx_log == o.rx_log,
        quic::conn::log_grown(o.v_out_log(), c.v_out_log()),
    ensures
        judged_clean(o) ==> judged_clean(c),
{
    reveal(judged_clean);
    lemma_unfold_v_client_scid_spec(c);
    lemma_unfold_v_client_scid_spec(o);
    lemma_unfold_v_out_log(c);
    lemma_unfold_v_out_log(o);
    if judged_clean(o) {
        assert(c.out_log.take(o.out_log.len() as int) =~= o.out_log);
        quic::rfc_conn::lemma_judged_longer(quic::rfc_conn::ends_of(o), o.rx_log, o.out_log, c.out_log);
    }
}

/// The connection closed with the code of every packet refused in the log: no other reason came before it, or in its place, no
/// frame processed either (`judged_clean`). And it refused
/// one at most, no Initial one after a Handshake one was taken, and none after the client's own close.
#[verifier::opaque]
pub open spec fn refused_said(c: SpecConn, log: Seq<TlsCall>) -> bool {
    &&& forall|i: int| 0 <= i < log.len() ==> (#[trigger] log[i] matches TlsCall::Bad { code, .. } ==> (c.v_close_spec() matches Some((app, x, _)) && !app && x == code)
        && judged_clean(c))
    &&& forall|i: int, j: int| 0 <= i < j < log.len() && #[trigger] log[i] is Bad ==> !(#[trigger] log[j] is Bad)
    &&& refused_early(log)
    &&& refused_unclosed(log)
}

/// A log without one, whatever the connection.
pub proof fn lemma_none_said(c: SpecConn, log: Seq<TlsCall>)
    requires
        none_refused(log),
    ensures
        refused_said(c, log),
{
    reveal(refused_said);
    reveal(none_refused);
}

/// One entry more: TLS's, a packet taken, or the one refused.
pub proof fn lemma_said_push(c: SpecConn, log: Seq<TlsCall>, e: TlsCall)
    requires
        refused_said(c, log),
        e matches TlsCall::Bad { code, .. } ==> none_refused(log) && (c.v_close_spec() matches Some((app, x, _)) && !app && x == code) && judged_clean(c),
        e is Bad && e->Bad_p.kind is Initial ==> !hs_among(log),
        e is Bad ==> unclosed_pkts(got_pkts(log)),
    ensures
        refused_said(c, log.push(e)),
{
    reveal(refused_said);
    reveal(none_refused);
    let n = log.push(e);
    assert forall|i: int| 0 <= i < n.len() && #[trigger] n[i] is Bad && n[i]->Bad_p.kind is Initial implies !hs_among(n.take(i)) by {
        assert(n.take(i) =~= log.take(i));
        if i < log.len() {
            assert(n[i] == log[i]);
        } else {
            assert(log.take(i) =~= log);
        }
    }
    assert forall|i: int| 0 <= i < n.len() && #[trigger] n[i] is Bad implies unclosed_pkts(got_pkts(n.take(i))) by {
        assert(n.take(i) =~= log.take(i));
        if i < log.len() {
            assert(n[i] == log[i]);
        } else {
            assert(log.take(i) =~= log);
        }
    }
}

/// The close is kept.
pub proof fn lemma_said_kept(c: SpecConn, o: SpecConn, log: Seq<TlsCall>)
    requires
        refused_said(o, log),
        c.v_close_spec() == o.v_close_spec() && (judged_clean(o) ==> judged_clean(c)) || none_refused(log),
    ensures
        refused_said(c, log),
{
    reveal(refused_said);
    reveal(none_refused);
}

/// An entry that is no refusal leaves it.
pub proof fn lemma_none_push(log: Seq<TlsCall>, e: TlsCall)
    requires
        !(e is Bad),
    ensures
        none_refused(log) ==> none_refused(log.push(e)),
{
    reveal(none_refused);
}

/// No packet of `ps` but the last is a Handshake packet.
pub open spec fn hs_final(ps: Seq<SpecPlain>) -> bool {
    forall|i: int| 0 <= i < ps.len() - 1 ==> !((#[trigger] ps[i]).kind is Handshake)
}

/// No Initial packet comes after a Handshake one (RFC 9001 §4.9.1: the Initial keys are discarded with the first of these).
#[verifier::opaque]
pub open spec fn initials_early(ps: Seq<SpecPlain>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ps.len() && (#[trigger] ps[i]).kind is Handshake ==> !((#[trigger] ps[j]).kind is Initial)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
//# Thus, a client MUST discard Initial keys when it first sends a
//# Handshake packet and a server MUST discard Initial keys when it first
//# successfully processes a Handshake packet.
/// While the handshake runs, a connection open or closing that has no Initial space left took a Handshake packet.
pub open spec fn initial_taken(c: SpecConn, log: Seq<TlsCall>) -> bool {
    (c.v_phase_spec() is Open || c.v_phase_spec() is Closing) && c.v_live(PacketKind::Handshake) && !c.v_live(PacketKind::Initial)
        ==> exists|pn: u64| #[trigger] was_got(log, PacketKind::Handshake, pn)
}

/// The packets the connection processed are those the log took, in order, whatever became of it; while it is open, so are the packet
/// numbers it holds and the CRYPTO bytes. An ended connection's record holds no number the log has not; the log may have one more, the
/// packet that ended it. And the client's first connection ID is the one the log begins with. No Initial packet was processed after a
/// Handshake one.
#[verifier::opaque]
pub open spec fn taken_same(c: SpecConn, log: Seq<TlsCall>) -> bool {
    // a packet refused ended the connection
    &&& c.v_phase_spec() is Open ==> none_refused(log)
    &&& refused_said(c, log)
    // Initial is not live once a Handshake packet was taken, whatever that one did to the connection
    &&& c.v_live(PacketKind::Initial) ==> forall|pn: u64| !#[trigger] was_got(log, PacketKind::Handshake, pn)
    // and nothing else took it: a Handshake packet did, one that ended the connection too
    &&& initial_taken(c, log)
    &&& rx_pkts(c) == got_pkts(log)
    &&& initials_early(got_pkts(log))
    &&& c.v_odcid_spec() == odcid_of(log)
    &&& forall|k: PacketKind, pn: u64| #[trigger] c.v_recv(k).received_pns().contains(pn) ==> was_got(log, k, pn)
    &&& c.v_recv(PacketKind::Handshake).received_pns() == Set::<u64>::empty() ==> hs_final(got_pkts(log))
    &&& c.v_phase_spec() is Open ==> {
        &&& forall|k: PacketKind, pn: u64| #[trigger] was_got(log, k, pn) <==> c.v_recv(k).received_pns().contains(pn)
        &&& forall|k: PacketKind| rfc_received(#[trigger] c.v_crypto_frames(k)) == rfc_received(got_crypto(log, k))
    }
}

/// The log is a valid one, and the connection's.
pub open spec fn link_ok(v: SpecQuicServer) -> bool {
    &&& acts_ok(v.tls.cfg, v.tls.tp, v.log)
    &&& v.keys[0] matches Some(k) ==> k == rfc_initial_keys(odcid_of(v.log))
    &&& taken_same(v.h3s.conn, v.log)
}

/// What the handshake fixes (`rfc_conn::Ends`) is what the log and TLS have: the client's connection ID, and the transport parameters we
/// sent. Apart from `link_ok`, which already holds before the first packet is entered.
#[verifier::opaque]
pub open spec fn ends_told(v: SpecQuicServer) -> bool {
    let e = quic::rfc_conn::ends_of(v.h3s.conn);
    &&& v.log.len() > 1 && e.cs == scid_of(v.log)
    &&& quic::tp::rfc_transport_params(v.tls.tp, false) == Ok::<quic::tp::SpecTp, u64>(e.us)
}

/// A step keeps both, and the log only grows.
pub proof fn lemma_ends_kept(o: SpecQuicServer, n: SpecQuicServer)
    requires
        ends_told(o),
        log_ext(o.log, n.log),
        n.tls.tp == o.tls.tp,
        quic::conn::conn_why_kept(o.h3s.conn, n.h3s.conn),
    ensures
        ends_told(n),
{
    reveal(ends_told);
    reveal(log_ext);
    assert(n.log[1] == o.log[1]);
}

/// The log gained an entry: what it took stays taken.
pub proof fn lemma_initial_push(c: SpecConn, log: Seq<TlsCall>, e: TlsCall)
    requires
        initial_taken(c, log),
    ensures
        initial_taken(c, log.push(e)),
{
    let h = PacketKind::Handshake;
    if exists|pn: u64| #[trigger] was_got(log, h, pn) {
        let pn = choose|pn: u64| #[trigger] was_got(log, h, pn);
        lemma_got_push(log, e);
        assert(was_got(log.push(e), h, pn));
    }
}

/// No Handshake packet arrived.
pub proof fn lemma_initial_kept(c: SpecConn, o: SpecConn, log: Seq<TlsCall>)
    requires
        initial_taken(o, log),
        c.v_keyed_same(o),
    ensures
        initial_taken(c, log),
{
    unfold::lemma_unfold_v_keyed_same(c, o);
    unfold::lemma_unfold_v_phase_spec(c);
    unfold::lemma_unfold_v_phase_spec(o);
    super::qs_keyed::lemma_live3(c);
    super::qs_keyed::lemma_live3(o);
}

/// Nothing arrived, and the connection did not reopen: the log is still the connection's.
pub proof fn lemma_taken_kept(c: SpecConn, o: SpecConn, log: Seq<TlsCall>)
    requires
        taken_same(o, log),
        c.v_frames_same(o),
        c.v_pns_same(o),
        c.rx_log == o.rx_log,
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        c.v_live(PacketKind::Initial) ==> o.v_live(PacketKind::Initial),
        c.v_keyed_same(o),
        !(o.v_phase_spec() is Open) ==> c.v_close_spec() == o.v_close_spec(),
        !(o.v_phase_spec() is Open) ==> quic::conn::log_grown(o.v_out_log(), c.v_out_log()),
        c.hs.local_tp == o.hs.local_tp,
    ensures
        taken_same(c, log),
{
    reveal(taken_same);
    if !(o.v_phase_spec() is Open) {
        unfold::lemma_unfold_v_pns_same(c, o);
        lemma_unfold_v_client_scid_spec(c);
        lemma_unfold_v_client_scid_spec(o);
        lemma_judged_on(c, o);
    }
    lemma_said_kept(c, o, log);
    lemma_initial_kept(c, o, log);
    unfold::lemma_unfold_v_pns_same(c, o);
    unfold::lemma_unfold_v_odcid_spec(c);
    unfold::lemma_unfold_v_odcid_spec(o);
    unfold::lemma_unfold_v_frames_same(c, o);
    unfold::lemma_unfold_v_phase_spec(c);
    assert forall|k: PacketKind| (#[trigger] c.v_recv(k)).received_pns() == o.v_recv(k).received_pns() by {
        unfold::lemma_unfold_v_recv(c, k);
        unfold::lemma_unfold_v_recv(o, k);
    }
    if c.v_phase_spec() is Open {
        assert forall|k: PacketKind| #[trigger] c.v_crypto_frames(k) == o.v_crypto_frames(k) by {
            unfold::lemma_unfold_v_crypto_frames(c, k);
            unfold::lemma_unfold_v_crypto_frames(o, k);
            unfold::lemma_unfold_v_crx_spec(c, k);
            unfold::lemma_unfold_v_crx_spec(o, k);
        }
    }
}

/// An entry of TLS's takes no packet.
pub proof fn lemma_link_tls(o: SpecQuicServer, n: SpecQuicServer, e: TlsCall)
    requires
        link_ok(o),
        is_tls(e),
        may_follow(o.tls.cfg, o.tls.tp, o.log, e),
        n.log == o.log.push(e),
        n.tls.cfg == o.tls.cfg,
        n.tls.tp == o.tls.tp,
        n.h3s.conn == o.h3s.conn,
        n.keys[0] == o.keys[0] || n.keys[0] is None,
    ensures
        link_ok(n),
{
    hide(may_follow);
    lemma_acts_push(o.tls.cfg, o.tls.tp, o.log, e);
    lemma_got_push(o.log, e);
    lemma_none_push(o.log, e);
    reveal(taken_same);
    lemma_said_push(o.h3s.conn, o.log, e);
    lemma_initial_push(o.h3s.conn, o.log, e);
    assert(odcid_of(n.log) == odcid_of(o.log)) by {
        reveal(acts_ok);
    }
}

/// The bytes read at `l` for TLS are the next of the client's, as the packets taken carried them.
#[verifier::spinoff_prover]
pub proof fn lemma_fed_next(v: SpecQuicServer, l: Level, data: Seq<u8>, m: int)
    requires
        link_ok(v),
        v.h3s.conn.v_phase_spec() is Open,
        told_upto(v, l, data, m),
    ensures
        next_ok(v.log, l, data),
{
    reveal(taken_same);
    reveal(arrived_ok);
    reveal(next_ok);
    let k = level_kind(l);
    assert(rfc_received(v.h3s.conn.v_crypto_frames(k)) == rfc_received(got_crypto(v.log, k)));
    assert(rfc_carries(v.h3s.conn.v_crypto_frames(k), read_of(v.log, l) + data));
}

/// The keys `ks` the pipeline opens with are those held; the 1-RTT ones only once the handshake completed.
pub open spec fn keys_from(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>) -> bool {
    &&& ks.len() == 3
    &&& forall|i: int| 0 <= i < 3 && #[trigger] ks[i] is Some ==> ks[i] == v.keys[i]
    &&& ks[2] is Some ==> v.h3s.conn.v_live(PacketKind::OneRtt)
}

/// Opening reads only the receive half.
pub(super) proof fn lemma_unprotected_rx(d: Seq<u8>, off: nat, k: PacketKind, a: SpecKeyPair, b: SpecKeyPair, lg: Option<u64>)
    requires
        a.rx == b.rx,
    ensures
        unprotected_at(d, off, k, a, lg) == unprotected_at(d, off, k, b, lg),
{
    hide(quic::protect::rfc_open);
    hide(quic::header::rfc_header);
}

proof fn lemma_gen_keys_hp(c: Seq<u8>, s: Seq<u8>, g: nat)
    ensures
        gen_keys(c, s, g).rx.hp == rfc_packet_keys(c).hp,
{
    hide(rfc_packet_keys);
    hide(nth_secret);
}

/// `gen_of`'s receive keys under each selection.
pub(super) proof fn lemma_sel_rx(e: TlsCall, k: SpecKeyPhase, s: (Seq<u8>, Seq<u8>), g: nat, sel: KeySel)
    requires
        gen_of(e, k, s, g),
        sel is Prev ==> k.prev_rx is Some,
    ensures
        gen_keys(e->client, e->server, gen_sel(g, sel)).rx == sel_keys(k, sel),
{
    hide(gen_keys);
    hide(nth_secret);
    let (c, t) = (e->client, e->server);
    lemma_gen_keys_hp(c, t, g);
    lemma_gen_keys_hp(c, t, gen_sel(g, sel));
}

proof fn lemma_sel_parity(e: TlsCall, k: SpecKeyPhase, s: (Seq<u8>, Seq<u8>), g: nat, bit: bool, pn: u64)
    requires
        gen_of(e, k, s, g),
    ensures
        bit == (gen_sel(g, key_sel(k, bit, pn)) % 2 == 1),
{
    hide(gen_keys);
    hide(nth_secret);
}

/// The keys a 1-RTT packet is opened with are the log's of one generation, and its Key Phase bit is that generation's parity.
#[verifier::spinoff_prover]
proof fn lemma_sel_gen(log: Seq<TlsCall>, k: SpecKeyPhase, s: (Seq<u8>, Seq<u8>), bit: bool, pn: u64) -> (r: (nat, SpecKeyPair))
    requires
        gen_at(log, k, s, k.gen),
    ensures
        key_is(log, PacketKind::OneRtt, r.0, r.1),
        r.1.rx == sel_keys(k, key_sel(k, bit, pn)),
        bit == (r.0 % 2 == 1),
        r.0 == gen_sel(k.gen, key_sel(k, bit, pn)),
{
    hide(gen_keys);
    hide(gen_of);
    hide(nth_secret);
    hide(sel_keys);
    reveal(gen_at);
    let g = k.gen;
    let i = choose|i: int| #[trigger] installs(log, i, Level::OneRtt) && gen_of(log[i], k, s, g);
    let sel = key_sel(k, bit, pn);
    lemma_sel_rx(log[i], k, s, g, sel);
    lemma_sel_parity(log[i], k, s, g, bit, pn);
    (gen_sel(g, sel), gen_keys(log[i]->client, log[i]->server, gen_sel(g, sel)))
}

/// What `lemma_takes` reads of the state.
#[verifier::opaque]
pub open spec fn rx_ready(v: SpecQuicServer) -> bool {
    &&& link_ok(v)
    &&& largest_ok(v.h3s.conn)
    &&& v.h3s.conn.v_live(PacketKind::OneRtt) ==> !v.h3s.conn.v_live(PacketKind::Handshake)
    &&& v.h3s.conn.v_live(PacketKind::Initial) ==> v.h3s.conn.v_recv(PacketKind::Handshake).received_pns() == Set::<u64>::empty()
    &&& v.h3s.conn.v_phase_spec() is Open
    &&& held_ok(v.log, v.keys, v.tls.cfg, v.tls.tp)
    &&& gen_ok(v.log, v.kp, v.sec)
    &&& v.kp matches Some(k) ==> kp_inv(k)
    &&& v.kp is Some <==> v.keys[2] is Some
    &&& v.keys.len() == 3
    &&& ran_ok(v.log, v.tls)
    &&& v.h3s.conn.v_live(PacketKind::OneRtt) <==> v.tls.hs.phase is Complete
}

/// The number decoded against is the largest the log took.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_largest(v: SpecQuicServer, k: PacketKind)
    requires
        rx_ready(v),
        v.h3s.conn.v_live(k),
    ensures
        largest3(v.h3s.conn)[space_idx(k)] == largest_got(v.log, k),
{
    hide(rfc_initial_keys);
    reveal(rx_ready);
    reveal(largest_ok);
    reveal(taken_same);
    let c = v.h3s.conn;
    assert(is_top(c.v_recv(k).received_pns(), c.v_recv(k).largest_spec()));
    let x = c.v_recv(k).largest_spec();
    assert(top_got(v.log, k, x)) by {
        assert forall|pn: u64| #[trigger] was_got(v.log, k, pn) <==> c.v_recv(k).received_pns().contains(pn) by {}
    }
    lemma_top_unique(v.log, k, x);
}

proof fn lemma_not_got(v: SpecQuicServer, k: PacketKind, pn: u64)
    requires
        taken_same(v.h3s.conn, v.log),
        v.h3s.conn.v_phase_spec() is Open,
        !v.h3s.conn.v_recv(k).received_pns().contains(pn),
    ensures
        !was_got(v.log, k, pn),
{
    reveal(taken_same);
}

/// `may_take` from its parts, `d` just taken up.
proof fn lemma_may_take_now(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, off: nat, g: nat, p: SpecPlain,
    key: SpecKeyPair)
    requires
        packet_at(d, off),
        key_is(a, p.kind, g, key),
        !gone(cfg, tp, a, p.kind),
        !was_got(a, p.kind, p.pn),
        p.kind is OneRtt ==> done_at(cfg, tp, a) && kp_bit(d.skip(off as int), 1 + LOCAL_CID_LEN as nat, key.rx.hp) == (g % 2 == 1),
    ensures
        may_take(cfg, tp, a, d, off, g, a.len(), p, key),
{
    hide(gone);
    hide(done_at);
    hide(key_is);
    hide(kp_bit);
    reveal(may_take);
    assert(a.take(a.len() as int) =~= a);
}

/// TLS's state is the log's run.
#[verifier::spinoff_prover]
pub proof fn lemma_ran_done(v: SpecQuicServer)
    requires
        ran_ok(v.log, v.tls),
    ensures
        done_at(v.tls.cfg, v.tls.tp, v.log) == (v.tls.hs.phase is Complete),
{
    hide(tls_fold);
    hide(ran_by);
    hide(answers);
    reveal(ran_ok);
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_not_gone(v: SpecQuicServer, k: PacketKind)
    requires
        rx_ready(v),
        v.h3s.conn.v_live(k),
    ensures
        !gone(v.tls.cfg, v.tls.tp, v.log, k),
        k is OneRtt ==> done_at(v.tls.cfg, v.tls.tp, v.log),
{
    hide(done_at);
    hide(rfc_initial_keys);
    reveal(rx_ready);
    lemma_ran_done(v);
    if k is Initial {
        assert forall|pn: u64| !#[trigger] was_got(v.log, PacketKind::Handshake, pn) by {
            lemma_not_got(v, PacketKind::Handshake, pn);
        }
    }
}

/// `r`, a generation and its keys, is what the pipeline tries on the packet at `off`.
#[verifier::opaque]
pub open spec fn key_fits(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, off: nat, k: PacketKind, r: (nat, SpecKeyPair)) -> bool {
    let lg = largest3(v.h3s.conn)[space_idx(k)];
    &&& key_is(v.log, k, r.0, r.1)
    &&& r.1.rx == keys_at(ks, v.kp, d, off, k, lg).rx
    &&& k is OneRtt ==> kp_bit(d.skip(off as int), 1 + LOCAL_CID_LEN as nat, r.1.rx.hp) == (r.0 % 2 == 1)
    &&& k is OneRtt && v.kp is Some ==> gen_opens(v.kp->Some_0, sel_at(v.kp->Some_0, d, off, lg), r.0)
}

/// `g` is the generation `sel` names, and what is refused under it (RFC 9001 §6.2, §6.4) is past the first.
pub open spec fn gen_opens(k: SpecKeyPhase, sel: KeySel, g: nat) -> bool {
    &&& g == gen_sel(k.gen, sel)
    &&& sel is Prev ==> k.gen > 0
    &&& forall|pn: u64| #[trigger] kp_refused(k, sel, pn) ==> g > 0
}

/// In the first phase no older one has a packet, so nothing is late there.
proof fn lemma_gen_opens(k: SpecKeyPhase, sel: KeySel)
    requires
        kp_inv(k),
        sel is Prev ==> k.gen > 0,
    ensures
        gen_opens(k, sel, gen_sel(k.gen, sel)),
{
    reveal(kp_history);
    reveal(top_of);
    let g = gen_sel(k.gen, sel);
    assert forall|pn: u64| #[trigger] kp_refused(k, sel, pn) implies g > 0 by {
        if g == 0 {
            assert(sel is Cur ==> k.top_prev == 0);
            assert(sel is Prev ==> k.top_older == 0);
        }
    }
}

proof fn lemma_gen_opens_at(k: SpecKeyPhase, bit: bool, pn: u64)
    requires
        kp_inv(k),
    ensures
        ({
            let sel = key_sel(k, bit, pn);
            gen_opens(k, sel, gen_sel(k.gen, sel))
        }),
{
    let sel = key_sel(k, bit, pn);
    assert(sel is Prev ==> k.prev_rx is Some);
    assert(k.prev_rx is Some ==> k.gen > 0) by {
        reveal(kp_history);
    }
    lemma_gen_opens(k, sel);
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_key_long(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, off: nat, k: PacketKind) -> (r: (nat, SpecKeyPair))
    requires
        rx_ready(v),
        keys_from(v, ks),
        ks[space_idx(k)] is Some,
        !(k is OneRtt),
    ensures
        key_fits(v, ks, d, off, k, r),
{
    hide(entry_keys);
    hide(rfc_initial_keys);
    reveal(rx_ready);
    reveal(key_fits);
    reveal(held_ok);
    assert(ks[space_idx(k)] == v.keys[space_idx(k)]);
    (0, v.keys[space_idx(k)]->Some_0)
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_key_short(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, off: nat) -> (r: (nat, SpecKeyPair))
    requires
        rx_ready(v),
        keys_from(v, ks),
        ks[2] is Some,
    ensures
        key_fits(v, ks, d, off, PacketKind::OneRtt, r),
{
    hide(rfc_initial_keys);
    hide(key_sel);
    hide(kp_bit);
    hide(kp_pn);
    hide(gen_keys);
    hide(key_is);
    reveal(rx_ready);
    reveal(key_fits);
    assert(ks[2] == v.keys[2]);
    let lg = largest3(v.h3s.conn)[2];
    let (b, o, hp) = (d.skip(off as int), 1 + LOCAL_CID_LEN as nat, v.kp->Some_0.cur.rx.hp);
    lemma_gen_opens_at(v.kp->Some_0, kp_bit(b, o, hp), kp_pn(b, o, hp, lg));
    lemma_sel_gen(v.log, v.kp->Some_0, v.sec->Some_0, kp_bit(b, o, hp), kp_pn(b, o, hp, lg))
}

/// The keys the pipeline tries on the packet at `off` are the log's, of some generation, and give what they give.
#[verifier::spinoff_prover]
proof fn lemma_key_at(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, off: nat, k: PacketKind, pn: u64) -> (r: (nat, SpecKeyPair))
    requires
        rx_ready(v),
        keys_from(v, ks),
        ks[space_idx(k)] is Some,
        v.h3s.conn.v_live(k),
        packet_at(d, off),
        !v.h3s.conn.v_recv(k).received_pns().contains(pn),
    ensures
        ({
            let lg = largest3(v.h3s.conn)[space_idx(k)];
            &&& removed(v.log, d, off, v.log.len(), k, r.1) == unprotected_at(d, off, k, keys_at(ks, v.kp, d, off, k, lg), lg)
            &&& forall|p: SpecPlain| p.kind == k && p.pn == pn ==> #[trigger] may_take(v.tls.cfg, v.tls.tp, v.log, d, off, r.0, v.log.len(), p, r.1)
            &&& k is OneRtt && v.kp is Some ==> gen_opens(v.kp->Some_0, sel_at(v.kp->Some_0, d, off, lg), r.0)
            &&& !was_got(v.log, k, pn)
        }),
{
    let lg = largest3(v.h3s.conn)[space_idx(k)];
    lemma_largest(v, k);
    lemma_not_gone(v, k);
    assert(v.log.take(v.log.len() as int) =~= v.log);
    assert(!was_got(v.log, k, pn)) by {
        reveal(rx_ready);
        lemma_not_got(v, k, pn);
    }
    let r = if k is OneRtt { lemma_key_short(v, ks, d, off) } else { lemma_key_long(v, ks, d, off, k) };
    reveal(key_fits);
    lemma_unprotected_rx(d, off, k, r.1, keys_at(ks, v.kp, d, off, k, lg), lg);
    assert forall|p: SpecPlain| p.kind == k && p.pn == pn implies #[trigger] may_take(v.tls.cfg, v.tls.tp, v.log, d, off, r.0, v.log.len(), p, r.1) by {
        lemma_may_take_now(v.tls.cfg, v.tls.tp, v.log, d, off, r.0, p, r.1);
    }
    r
}

/// The number of the keys that `d`'s 1-RTT packet is opened with.
pub open spec fn dgram_gen(v: SpecQuicServer, d: Seq<u8>) -> nat {
    short_gen(v.kp->Some_0, d, largest3(v.h3s.conn)[2])
}

/// What the walk did to the key phase, against the log.
#[verifier::spinoff_prover]
pub proof fn lemma_led(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, kp2: Option<SpecKeyPhase>)
    requires
        rx_ready(v),
        keys_from(v, ks),
        walked(d, ks, v.kp, largest3(v.h3s.conn), kp2),
    ensures
        kp_led(v.kp, kp2, v.log, d),
{
    reveal(walked);
    if let (Some(a), Some(b)) = (v.kp, kp2) {
        if !kp_same(a, b) {
            let off = choose|off: nat| #[trigger] turns(d, off, ks, a, largest3(v.h3s.conn));
            lemma_turn_began(v, ks, d, off);
        }
        if b.rx != a.rx {
            let off = choose|off: nat| #[trigger] notes_at(d, off, ks, a, largest3(v.h3s.conn), b.rx);
            lemma_note_came(v, ks, d, off, b.rx);
        }
    }
}

/// A packet that the key phase recorded.
#[verifier::spinoff_prover]
proof fn lemma_note_came(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, off: nat, y: Seq<(u64, nat)>)
    requires
        rx_ready(v),
        keys_from(v, ks),
        v.kp is Some,
        notes_at(d, off, ks, v.kp->Some_0, largest3(v.h3s.conn), y),
    ensures
        came_as(v.log, d, y.last().1, y.last().0),
{
    hide(key_is);
    hide(kp_bit);
    hide(sel_at);
    hide(keys_at);
    let k = PacketKind::OneRtt;
    let lg = largest3(v.h3s.conn)[space_idx(k)];
    lemma_largest(v, k);
    assert(v.log.take(v.log.len() as int) =~= v.log);
    let r = lemma_key_short(v, ks, d, off);
    reveal(key_fits);
    lemma_unprotected_rx(d, off, k, r.1, keys_at(ks, v.kp, d, off, k, lg), lg);
    reveal(came_as);
    assert(came_at(v.log, d, y.last().1, y.last().0, off, v.log.len(), r.1));
}

/// A packet that opens under the next keys.
#[verifier::spinoff_prover]
proof fn lemma_turn_began(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, off: nat)
    requires
        rx_ready(v),
        keys_from(v, ks),
        v.kp is Some,
        turns(d, off, ks, v.kp->Some_0, largest3(v.h3s.conn)),
    ensures
        began(v.log, d, v.kp->Some_0.gen + 1),
{
    hide(key_is);
    hide(kp_bit);
    hide(sel_at);
    hide(keys_at);
    let k = PacketKind::OneRtt;
    let lg = largest3(v.h3s.conn)[space_idx(k)];
    lemma_largest(v, k);
    assert(v.log.take(v.log.len() as int) =~= v.log);
    let r = lemma_key_short(v, ks, d, off);
    reveal(key_fits);
    lemma_unprotected_rx(d, off, k, r.1, keys_at(ks, v.kp, d, off, k, lg), lg);
    reveal(began);
    assert(began_at(v.log, d, v.kp->Some_0.gen + 1, off, v.log.len(), r.1));
}

/// The datagram's keys are no newer than those the walk ended with.
#[verifier::spinoff_prover]
proof fn lemma_dgram_gen(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, kp2: Option<SpecKeyPhase>, p: SpecPlain)
    requires
        rx_ready(v),
        keys_from(v, ks),
        v.kp is Some,
        p.kind is OneRtt,
        ks[space_idx(p.kind)] is Some,
        v.h3s.conn.v_live(p.kind),
        !v.h3s.conn.v_recv(p.kind).received_pns().contains(p.pn),
        opened_to(d, ks, v.kp, largest3(v.h3s.conn), kp2, p),
    ensures
        dgram_gen(v, d) <= top_gen(kp2),
{
    hide(unprotected_at);
    hide(sel_at);
    let off = choose|off: nat| opened_under(d, off, ks, v.kp, largest3(v.h3s.conn), kp2, p);
    assert(packet_at(d, off));
    let r = lemma_key_at(v, ks, d, off, p.kind, p.pn);
    lemma_short_gen(d, off, ks, v.kp->Some_0, largest3(v.h3s.conn), 0, p);
}

/// A packet the pipeline opened, whose space is live and has not seen its number, may be taken.
pub proof fn lemma_takes(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, off: nat, p: SpecPlain, kp2: Option<SpecKeyPhase>)
    requires
        rx_ready(v),
        keys_from(v, ks),
        opened_at(d, off, ks, v.kp, largest3(v.h3s.conn), p),
        opened_to(d, ks, v.kp, largest3(v.h3s.conn), kp2, p),
        v.h3s.conn.v_live(p.kind),
        !v.h3s.conn.v_recv(p.kind).received_pns().contains(p.pn),
    ensures
        takes(top_gen(kp2), v.tls.cfg, v.tls.tp, v.log, d, off, dgram_gen(v, d), p),
        !was_got(v.log, p.kind, p.pn),
{
    reveal(takes);
    reveal(got_ok);
    if p.kind is OneRtt {
        assert(v.kp is Some) by {
            reveal(rx_ready);
            assert(ks[2] == v.keys[2]);
        }
    }
    let r = lemma_key_at(v, ks, d, off, p.kind, p.pn);
    assert(may_take(v.tls.cfg, v.tls.tp, v.log, d, off, r.0, v.log.len(), p, r.1));
    if p.kind is OneRtt {
        assert(v.kp is Some) by {
            reveal(rx_ready);
        }
        lemma_short_gen(d, off, ks, v.kp->Some_0, largest3(v.h3s.conn), 0, p);
        lemma_dgram_gen(v, ks, d, kp2, p);
    }
    assert(got_ok(v.tls.cfg, v.tls.tp, v.log, d, off, r.0, v.log.len(), p));
}

/// While Initial is live, no Handshake packet was taken (`taken_same`).
proof fn lemma_initial_there(v: SpecQuicServer)
    requires
        rx_ready(v),
        v.h3s.conn.v_live(PacketKind::Initial),
    ensures
        !gone(v.tls.cfg, v.tls.tp, v.log, PacketKind::Initial),
{
    reveal(rx_ready);
    reveal(taken_same);
}

/// The one it stopped at, likewise, is an error of its own.
pub proof fn lemma_refuses(v: SpecQuicServer, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, code: u64, p: SpecPlain)
    requires
        rx_ready(v),
        keys_from(v, ks),
        refused_in(d, ks, v.kp, largest3(v.h3s.conn), code, p),
        v.h3s.conn.v_live(p.kind),
        !v.h3s.conn.v_recv(p.kind).received_pns().contains(p.pn),
    ensures
        refuses(v.tls.cfg, v.tls.tp, v.log, d, dgram_gen(v, d), code, p),
        !was_got(v.log, p.kind, p.pn),
{
    if p.kind is Initial {
        lemma_initial_there(v);
    }
    reveal(refuses);
    reveal(bad_ok);
    let off = choose|off: nat| refused_at(d, off, ks, v.kp, largest3(v.h3s.conn), code, p);
    let r = lemma_key_at(v, ks, d, off, p.kind, p.pn);
    assert(may_take(v.tls.cfg, v.tls.tp, v.log, d, off, r.0, v.log.len(), p, r.1));
    if p.kind is OneRtt {
        assert(v.kp is Some) by {
            reveal(rx_ready);
        }
        lemma_short_gen(d, off, ks, v.kp->Some_0, largest3(v.h3s.conn), code, p);
    }
    assert(bad_ok(v.tls.cfg, v.tls.tp, v.log, d, off, r.0, v.log.len(), code, p));
}

} // verus!
