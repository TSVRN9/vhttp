//! Why a connection drains (RFC 9000 §10.2.2, §10.3.1): the peer closed it, or a datagram ended in the Stateless Reset token of a
//! connection ID of the peer's that we have used and that is not retired. Read off `receive`'s and the reset's relations.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{qs_reset_at, qs_reset_step};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::cids::{lemma_pipe_cids, lemma_pump_cids, lemma_refeed_cids, lemma_settle_cids};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::conn::{conn_inv, conn_step_crypto_drop};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_step::{conn_reset_at, conn_step_on_datagram, conn_step_on_reset_candidate, conn_step_pass};
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_pns_keyed, lemma_unfold_v_pns_same, lemma_unfold_v_recv};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_closes::{h3_reports, h3s_pump_closes, h3s_run, h3s_run_by};
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::pipe_step::{accept_cx, pass_cx};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quic::api_spec::passes::{lemma_passes_ended, lemma_passes_keep, open_next_kp, pass_at, passes, PassCx};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d::SpecKeyPhase;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::{conn_close_kept, conn_cids_by, conn_ended_less, conn_rx_ended, conn_stranded, conn_why_kept};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::{conn_counted, conn_marked, marks_from, marks_run, packet_runs, packet_taken};
use quic::datagram::{PathId, SpecPlain};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::h3_server_api::h3s_start_ok;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::recv_stream::event_views;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::rfc_conn::{lemma_closed_retires, lemma_drained_closed, lemma_logged_between, pkt_closes, pkt_retires, pkt_retires_again};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::rfc_resets::{reset_told, told_alone, reset_told_on, told_alone_on, token_held};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::rfc_tokens::token_told;
use tls::flight::Level;

verus! {

/// The connection drains though it had not closed: the peer ended it.
pub open spec fn quiet(c: SpecConn) -> bool {
    c.v_phase_spec() is Draining && c.v_close_spec() is None
}

/// A packet received from `o` to `n`, the last, has the peer's CONNECTION_CLOSE.
pub open spec fn peer_closed(o: SpecConn, n: SpecConn) -> bool {
    n.rx_log.len() > o.rx_log.len() && pkt_closes(n.rx_log.last())
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# If the last 16 bytes of the datagram are identical in value to a
//# stateless reset token, the endpoint MUST enter the draining period
//# and not send any further packets on this connection.
/// An open connection `o` drains, as `n`, only by the peer's CONNECTION_CLOSE or by the token `t`, the end of the datagram
/// received, that is one to take (`reset_told`); one that was closing drains only if `t` is a token the client gave; and it ends without a word
/// only as `last_retires` says. Transitive (`lemma_drained_trans`).
pub open spec fn drained_by(o: SpecConn, n: SpecConn, t: Option<Seq<u8>>) -> bool {
    &&& n.out_log == o.out_log
    &&& n.hs.ids@.client_scid == o.hs.ids@.client_scid
    &&& o.rx_log.len() <= n.rx_log.len()
    &&& !(o.v_phase_spec() is Open) ==> n.rx_log == o.rx_log
    &&& conn_close_kept(o, n)
    &&& n.v_phase_spec() is Closed ==> o.v_phase_spec() is Closed || o.v_phase_spec() is Open
    &&& conn_ended_less(o, n)
    // RFC 9000 §10: a call that hears ends a connection with no word only when it has nowhere left to send
    &&& n.v_phase_spec() is Closed && (o.v_phase_spec() is Closed ==> conn_stranded(o)) ==> conn_stranded(n)
    &&& n.v_phase_spec() is Draining && !(o.v_phase_spec() is Draining) ==> peer_closed(o, n) || (t matches Some(x) && token_told(n.rx_log, x)
        && token_held(n, x))
    // RFC 9000 §12.3: what keeps a closing connection that can number nothing unable to
    &&& quic::api_spec::numbered::shut_kept(o, n)
    &&& o.v_phase_spec() is Open ==> {
        &&& n.v_phase_spec() is Closing ==> n.v_close_spec() is Some
        &&& quiet(n) ==> peer_closed(o, n) || (t matches Some(x) && reset_told(n, x))
        &&& n.v_phase_spec() is Closed ==> last_retires(o, n)
    }
}

/// A packet received from `o` to `n`, the last, has us retire connection IDs of the peer's, and repeats a number or an ID.
pub open spec fn last_retires(o: SpecConn, n: SpecConn) -> bool {
    n.rx_log.len() > o.rx_log.len() && pkt_retires(n.rx_log.last()) && pkt_retires_again(n.hs.ids@.client_scid, n.rx_log)
}

pub proof fn lemma_drained_trans(a: SpecConn, b: SpecConn, c: SpecConn, t: Option<Seq<u8>>)
    requires
        drained_by(a, b, t),
        drained_by(b, c, t),
    ensures
        drained_by(a, c, t),
{
    if b.v_phase_spec() is Draining && !(a.v_phase_spec() is Draining) && !peer_closed(a, b) {
        lemma_unfold_v_out_log(b);
        lemma_unfold_v_out_log(c);
        quic::rfc_resets::lemma_token_held_logs(b, c, t->Some_0);
    }
    quic::api_spec::numbered::lemma_shut_trans(a, b, c);
}

pub(crate) proof fn lemma_drained_more(a: SpecConn, b: SpecConn, t: Option<Seq<u8>>)
    requires
        drained_by(a, b, None),
    ensures
        drained_by(a, b, t),
{
}

/// A step that sends nothing and drains nothing open.
pub(crate) proof fn lemma_drained_not(o: SpecConn, n: SpecConn)
    requires
        n.v_out_log() == o.v_out_log(),
        conn_why_kept(o, n),
        conn_rx_ended(o, n),
        o.v_phase_spec() is Open && !(n.v_phase_spec() is Open) ==> n.v_phase_spec() is Closing && n.v_close_spec() is Some,
        quic::api_spec::numbered::shut_kept(o, n),
    ensures
        drained_by(o, n, None),
{
    lemma_unfold_v_out_log(o);
    lemma_unfold_v_out_log(n);
}

/// What one pass over a datagram, the first or a further one, keeps.
proof fn lemma_pass_why(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>, first: bool)
    requires
        conn_step_pass(a, b, path, len, ps, e, now, rand, first),
    ensures
        conn_why_kept(a, b),
{
    reveal(quic::rfc_conn::conn_ends_last);
    lemma_logged_between(a, b, path, len, now, ps, e);
}

/// The passes behind the first (RFC 9000 §12.2): only the peer's CONNECTION_CLOSE.
proof fn lemma_drained_passes(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>,
    f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
    ensures
        drained_by(m, n, None),
{
    let inv = |x: SpecConn| drained_by(m, x, None);
    assert(inv(m)) by {
        reveal(quic::api_spec::numbered::shut_kept);
        assert(conn_close_kept(m, m));
        assert(conn_ended_less(m, m));
    }
    assert forall|a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, k, g, b) implies inv(b) by {
        let r = open_next_kp(w, z, k, g);
        let rx = quic::protect::SpecRx { packets: r.0, error: r.1, reset_tail: None, end: r.4 };
        lemma_pass_why(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
        lemma_drained_packets(a, b, w.path, w.d.len() as usize, rx, w.now, w.rand, false);
        lemma_drained_trans(m, a, b, None);
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

/// Before the token at the datagram's end: the passes drain an open connection by the peer's CONNECTION_CLOSE alone, and one they leave
/// open has no close recorded.
pub(crate) proof fn lemma_passes_unpended(w: PassCx, a: SpecConn, m: SpecConn, path: PathId, len: usize, rx: quic::protect::SpecRx, now: u64,
    rand: Seq<u8>, off: nat, kp: Option<SpecKeyPhase>, f: nat, c1: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        conn_step_on_datagram(a, m, path, len, rx.packets, rx.error, now, rand),
        passes(w, m, off, kp, f, c1, kp1, f1),
    ensures
        drained_by(a, c1, None),
        c1.v_phase_spec() is Open ==> c1.v_close_spec() is None,
{
    lemma_pass_why(a, m, path, len, rx.packets, rx.error, now, rand, true);
    lemma_drained_packets(a, m, path, len, rx, now, rand, true);
    lemma_drained_passes(w, m, off, kp, f, c1, kp1, f1);
    lemma_drained_trans(a, m, c1, None);
    let inv = |x: SpecConn| x.v_phase_spec() is Open ==> x.v_close_spec() is None;
    assert forall|x: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, y: SpecConn| inv(x) && #[trigger] pass_at(w, x, z, k, g, y) implies inv(y) by {
        reveal(pass_at);
    }
    lemma_passes_keep(w, m, off, kp, f, c1, kp1, f1, inv);
}

/// A walk that met no error ran to the end of the datagram.
proof fn lemma_no_error_ends(d: Seq<u8>, off: nat, keys: Seq<Option<quic::aead::SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat,
    largest: Seq<Option<u64>>, nn: quic::aead::SpecKeyPair, now: u64, pto: u64)
    ensures
        open_from_kp(d, off, keys, kp, f, largest, nn, now, pto).1 is None ==> open_from_kp(d, off, keys, kp, f, largest, nn, now, pto).4
            == d.len(),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    if off < d.len() && !rx_over(kp, f) {
        let b = d.skip(off as int);
        let u = rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto);
        let (p, n, e) = quic::walk_own::walk_own(d, quic::protect::walk_step(b, u.0));
        if !(n == 0 || off + n > d.len()) && e is None {
            lemma_no_error_ends(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
        }
    }
}

/// A datagram's packets: only the peer's CONNECTION_CLOSE.
proof fn lemma_drained_packets(o: SpecConn, n: SpecConn, path: PathId, len: usize, rx: quic::protect::SpecRx, now: u64, rand: Seq<u8>, first: bool)
    requires
        conn_step_pass(o, n, path, len, rx.packets, rx.error, now, rand, first),
        conn_why_kept(o, n),
    ensures
        drained_by(o, n, None),
{
    quic::api_spec::numbered::lemma_shut_kept(o, n);
    lemma_unfold_v_out_log(o);
    lemma_unfold_v_out_log(n);
    if o.v_phase_spec() is Open && n.v_phase_spec() is Draining {
        lemma_drained_closed(o, n, path, len, now, rx.packets, rx.error);
    }
    if o.v_phase_spec() is Open && n.v_phase_spec() is Closed {
        lemma_closed_retires(o, n, path, len, now, rx.packets, rx.error);
        reveal(quic::rfc_conn::conn_ends_last);
    }
}

/// The token at the end: only one to take.
pub(crate) proof fn lemma_drained_tail(o: SpecConn, n: SpecConn, t: Seq<u8>, now: u64)
    requires
        conn_step_on_reset_candidate(o, n, t, now),
    ensures
        drained_by(o, n, Some(t)),
{
    quic::api_spec::numbered::lemma_shut_kept(o, n);
    lemma_unfold_v_out_log(o);
    lemma_unfold_v_out_log(n);
}

/// h3's pump closes an open connection, or leaves it open.
pub proof fn lemma_drained_pump(o: SpecH3Server, n: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        h3s_step_pump(o, n, a0, a1),
    ensures
        drained_by(o.conn, n.conn, None),
        o.conn.v_phase_spec() is Open && !(n.conn.v_phase_spec() is Open) ==> n.conn.v_phase_spec() is Closing,
        conn_rx_ended(o.conn, n.conn),
{
    assert(quic::api_spec::numbered::shut_kept(o.conn, n.conn)) by {
        reveal(h3s_step_pump);
        quic::api_spec::numbered::lemma_shut_kept(o.conn, n.conn);
    }
    lemma_pump_cids(o, n, a0, a1);
    reveal(h3s_step_pump);
    reveal(h3s_pump_closes);
    if o.conn.v_phase_spec() is Open && n.started {
        reveal(h3s_run);
        let evs = event_views(o.conn.v_events_spec());
        let h = choose|h: h3::api_spec::h3_view::SpecH3| #[trigger] quic::api_spec::h3s_closes::h3s_pump_from(o, h) && h3s_run(h, evs, n.h3, o.conn, n.conn);
        let (hs, os) = choose|hs: Seq<h3::api_spec::h3_view::SpecH3>, os: Seq<Seq<h3::conn::Output>>| #[trigger] h3s_run_by(h, evs, n.h3, o.conn, n.conn, hs, os);
        if exists|c: u64| #[trigger] h3_reports(os, c) {
            let c = choose|c: u64| #[trigger] h3_reports(os, c);
            assert(quic::api_spec::p9c::closed_with(o.conn, n.conn, true, c));
        }
    }
    lemma_drained_not(o.conn, n.conn);
}

pub(crate) proof fn lemma_drained_settle(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        drained_by(o.h3s.conn, n.h3s.conn, None),
{
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(o.h3s, m, a0, a1) && h3s_start_ok(o.h3s, m) && (n.h3s == m
        || !(m.conn.v_phase_spec() is Open) && conn_step_crypto_drop(m.conn, n.h3s.conn) && h3s_conn_only(m, n.h3s));
    lemma_drained_pump(o.h3s, m, a0, a1);
    if n.h3s != m {
        lemma_unfold_v_out_log(m.conn);
        lemma_unfold_v_out_log(n.h3s.conn);
        quic::api_spec::numbered::lemma_shut_kept(m.conn, n.h3s.conn);
        assert(drained_by(m.conn, n.h3s.conn, None));
        lemma_drained_trans(o.h3s.conn, m.conn, n.h3s.conn, None);
    }
}

pub(crate) proof fn lemma_drained_aead(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_aead_close(o, n, now),
    ensures
        drained_by(o.h3s.conn, n.h3s.conn, None),
{
    crate::qsg::kp::lemma_aead_close_kept(o, n, now);
    if n.h3s.conn != o.h3s.conn {
        quic::api_spec::numbered::lemma_shut_kept(o.h3s.conn, n.h3s.conn);
    }
    lemma_drained_not(o.h3s.conn, n.h3s.conn);
}

/// TLS's step closes with a code.
pub proof fn lemma_drained_tls(o: SpecQuicServer, n: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        qs_ensures_tls_step(o, n, now, r, max),
    ensures
        drained_by(o.h3s.conn, n.h3s.conn, None),
{
    let (a, b) = (o.v_conn_spec(), n.v_conn_spec());
    assert(a.v_phase_spec() is Open && !(b.v_phase_spec() is Open) ==> b.v_phase_spec() is Closing && b.v_close_spec() is Some);
    lemma_drained_not(o.h3s.conn, n.h3s.conn);
}

/// The 1-RTT packets opened again, and TLS on what they brought: the end of the datagram is not looked at twice.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_drained_refed(s2: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, s2b: SpecQuicServer, s3: SpecQuicServer, max: nat)
    requires
        h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh),
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, max, ok, w, wb),
    ensures
        drained_by(s2.h3s.conn, s3.h3s.conn, None),
{
    lemma_refeed_cids(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh);
    let (a, b, c) = (s2.h3s.conn, s2b.h3s.conn, s3.h3s.conn);
    lemma_drained_refeed_rx(s2, d, path, now, r.refeed, s2b);
    lemma_drained_not(b, c);
    lemma_drained_trans(a, b, c, None);
}

/// The refeed's pass: it drains an open connection by the peer's CONNECTION_CLOSE alone (it looks at no token).
pub(crate) proof fn lemma_drained_refeed_rx(s2: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s2b: SpecQuicServer)
    requires
        h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, rand, s2b.h3s, s2b.kp, s2b.failed_lh),
    ensures
        drained_by(s2.h3s.conn, s2b.h3s.conn, None),
{
    lemma_refeed_cids(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, rand, s2b.h3s, s2b.kp, s2b.failed_lh);
    let (a, b) = (s2.h3s.conn, s2b.h3s.conn);
    assert(drained_by(a, b, None)) by {
        reveal(quic::api_spec::numbered::shut_kept);
        reveal(h3s_step_refeed_kp);
        let rx = rx_of_kp(a, seq![None, None, s2.keys[2]], s2.kp, s2.failed_lh, qs_nn(s2), d, now).0;
        if conn_step_on_datagram(a, b, path, quic::api_spec::pipe_step::again_len(a, path, d), rx.packets, rx.error, now, rand) {
            lemma_drained_packets(a, b, path, quic::api_spec::pipe_step::again_len(a, path, d), rx, now, rand, true);
        }
    }
}

/// The end of `d` as `receive` looks at it: 16 bytes of a datagram long enough to be a Stateless Reset (RFC 9000 §10.3).
pub open spec fn tail_of(d: Seq<u8>) -> Option<Seq<u8>> {
    if d.len() >= 21 {
        Some(d.subrange(d.len() - 16, d.len() as int))
    } else {
        None
    }
}

/// The pipeline's pass over `d`.
pub proof fn lemma_drained_pass(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer)
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
    ensures
        drained_by(old.h3s.conn, s1.h3s.conn, tail_of(d)),
        // And it does drain: nothing of `d` opened, its first packet did not, and it ends in a token looked for.
        ({
            let rx = rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).0;
            &&& rx.packets.len() == 0 && rx.error is None && old.h3s.conn.v_phase_spec() is Open
            &&& rx.reset_tail matches Some(x) && old.h3s.conn.v_reset_matches_on(x, path)
        }) ==> s1.h3s.conn.v_phase_spec() is Draining,
{
    let rx0 = rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).0;
    if rx0.packets.len() == 0 && rx0.error is None && old.h3s.conn.v_phase_spec() is Open && (rx0.reset_tail matches Some(x) && old.h3s.conn.v_reset_matches_on(x, path)) {
        lemma_untaken_resets(old, d, path, now, rand, s1);
    }
    let t = tail_of(d);
    let (a, b) = (old.h3s.conn, s1.h3s.conn);
    let x = rx_of_kp(a, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
    let rx = x.0;
    let w = pass_cx(a, old.keys, qs_nn(old), d, path, now, rand);
    let (m, c1) = crate::closing::lemma_pipe_states(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp,
        s1.failed_lh);
    crate::cids::lemma_mid_cids(w, a, rx, x.1, x.2, m, c1, b, s1.kp, s1.failed_lh);
    lemma_pass_why(a, m, path, d.len() as usize, rx.packets, rx.error, now, rand, true);
    lemma_drained_packets(a, m, path, d.len() as usize, rx, now, rand, true);
    lemma_drained_passes(w, m, rx.end, x.1, x.2, c1, s1.kp, s1.failed_lh);
    lemma_drained_trans(a, m, c1, None);
    lemma_drained_more(a, c1, t);
    if rx.reset_tail is Some {
        assert(rx.reset_tail == t);
        lemma_drained_tail(c1, b, t->Some_0, now);
        lemma_drained_trans(a, c1, b, t);
    }
}

/// Packets of which none is marked leave the state as it was.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_marks_none(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, v2: SpecConn)
    requires
        marks_run(v, path, len, first, ps, took, v2),
        forall|i: int| 0 <= i < took.len() ==> !#[trigger] took[i],
    ensures
        v2 == v,
    decreases ps.len(),
{
    reveal(marks_run);
    if ps.len() > 0 {
        let m = choose|m: SpecConn| marks_run(v, path, len, first, ps.drop_last(), took.drop_last(), m) && #[trigger] packet_runs(m, path, len, first,
            ps.last(), v2) && took.last() == packet_taken(m, path, len, first, ps.last());
        assert forall|i: int| 0 <= i < took.drop_last().len() implies !#[trigger] took.drop_last()[i] by {
            assert(!took[i]);
        }
        lemma_marks_none(v, path, len, first, ps.drop_last(), took.drop_last(), m);
        assert(!took[took.len() - 1]);
        reveal(packet_runs);
    }
}

/// A datagram of which no packet was taken and none was in error leaves an open connection open, looking for the tokens it looked for.
#[verifier::spinoff_prover]
proof fn lemma_untaken_kept(a: SpecConn, c: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, now: u64, rand: Seq<u8>, t: Seq<u8>)
    requires
        conn_step_on_datagram(a, c, path, len, ps, None, now, rand),
        a.v_phase_spec() is Open,
        ps.len() == 0 || c.rx_log.len() == a.rx_log.len(),
    ensures
        c.v_phase_spec() is Open,
        c.v_reset_matches(t) == a.v_reset_matches(t),
        c.v_reset_matches_on(t, path) == a.v_reset_matches_on(t, path),
        c.rx_log == a.rx_log,
        c.v_close_spec() is None,
{
    let took = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] c.v_dgram_in(a, ps, took, None) && (c.v_phase_spec() is Open
        ==> c.v_dgram_took(a, path, ps, took)) && quic::rfc_conn::conn_took_logged(a, c, path, len, now, ps, None, took);
    let got = quic::rfc_conn::marked_pkts(path, quic::rfc_conn::rx_time(a, now), a.out_log.len(), ps, took);
    quic::rfc_conn::lemma_marked_some(path, quic::rfc_conn::rx_time(a, now), a.out_log.len(), ps, took);
    assert(c.rx_log == a.rx_log + got && conn_marked(a, c, path, len, ps, None, took)) by {
        reveal(quic::rfc_conn::conn_took_logged);
    }
    if ps.len() == 0 {
        assert(took.len() == 0 && !took.contains(true));
    }
    assert(got.len() == 0);
    assert(c.rx_log =~= a.rx_log);
    assert forall|i: int| 0 <= i < took.len() implies !#[trigger] took[i] by {
        if took[i] {
            assert(took.contains(true));
        }
    }
    if ps.len() == 0 {
        assert(c.cids.peer_cids == a.cids.peer_cids) by {
            reveal(quic::conn::conn_frames_judged);
            assert(quic::conn::rxq_of(c) == quic::conn::rxq_of(a));
        }
    } else {
        reveal(conn_marked);
        let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(a, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, n, v, c,
            None, took);
        assert forall|i: int| 0 <= i < took.take(n).len() implies !#[trigger] took.take(n)[i] by {
            assert(!took[i]);
        }
        lemma_marks_none(v0, path, len, ps[0].dcid, ps.take(n), took.take(n), v);
        if n < ps.len() {
            assert(!took[n]);
        }
        assert(c.v_phase_spec() is Open);
        if n < ps.len() {
            reveal(quic::conn::packet_stops);
        }
        assert(quic::conn::rxq_of(c) == quic::conn::rxq_of(v));
        assert(c.cids.peer_cids == a.cids.peer_cids) by {
            assert(quic::conn::rxq_of(v0) == quic::conn::rxq_of(a));
        }
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_reset_matches(a, t);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_reset_matches(c, t);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_reset_matches_on(a, t, path);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_reset_matches_on(c, t, path);
}

/// The first pass of such a datagram: an open connection stays open, has taken no token and looks for the ones it did, or has logged a packet.
#[verifier::spinoff_prover]
proof fn lemma_untaken_mid(a: SpecConn, m: SpecConn, path: PathId, len: usize, rx: quic::protect::SpecRx, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(a, m, path, len, rx.packets, rx.error, now, rand),
        rx.error is None,
        rx.reset_tail is Some,
        a.v_phase_spec() is Open,
    ensures
        drained_by(a, m, None),
        rx.packets.len() == 0 || m.rx_log.len() == a.rx_log.len() ==> {
            &&& m.v_phase_spec() is Open
            &&& m.v_reset_matches(rx.reset_tail->Some_0) == a.v_reset_matches(rx.reset_tail->Some_0)
            &&& m.v_reset_matches_on(rx.reset_tail->Some_0, path) == a.v_reset_matches_on(rx.reset_tail->Some_0, path)
            &&& m.rx_log == a.rx_log
            &&& m.v_close_spec() is None
        },
{
    lemma_pass_why(a, m, path, len, rx.packets, rx.error, now, rand, true);
    lemma_drained_packets(a, m, path, len, rx, now, rand, true);
    if rx.packets.len() == 0 {
        assert(rx.packets =~= Seq::empty());
    }
    if rx.packets.len() == 0 || m.rx_log.len() == a.rx_log.len() {
        lemma_untaken_kept(a, m, path, len, rx.packets, now, rand, rx.reset_tail->Some_0);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# However, the comparison MUST be performed
//# when the first packet in an incoming datagram either cannot be
//# associated with a connection or cannot be decrypted.
/// The other way round from `lemma_drained_pass`: where nothing in `d` is taken and none of its packets is in error, an open connection that looks
/// for its last 16 bytes drains in the pipeline's pass, whether no packet opened or one did and was not processed.
#[verifier::spinoff_prover]
pub proof fn lemma_untaken_resets(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer)
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
        ({
            let rx = rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).0;
            &&& rx.error is None
            &&& rx.reset_tail matches Some(t) && old.h3s.conn.v_reset_matches_on(t, path)
        }),
        old.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let rx = rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).0;
            rx.packets.len() > 0 && s1.h3s.conn.rx_log.len() > old.h3s.conn.rx_log.len() || {
                &&& s1.h3s.conn.v_phase_spec() is Draining
                &&& s1.h3s.conn.rx_log == old.h3s.conn.rx_log
                &&& s1.h3s.conn.v_close_spec() is None
            }
        }),
{
    let (a, b) = (old.h3s.conn, s1.h3s.conn);
    let x = rx_of_kp(a, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
    let rx = x.0;
    let w = pass_cx(a, old.keys, qs_nn(old), d, path, now, rand);
    let (m, c1) = crate::closing::lemma_pipe_states(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp,
        s1.failed_lh);
    // No error, so the walk ran to the end: no pass behind it.
    lemma_no_error_ends(d, 0, w.keys, old.kp, old.failed_lh, w.largest, w.nn, w.now, w.pto);
    assert(rx.end == d.len());
    lemma_passes_ended(w, m, rx.end, x.1, x.2, c1, s1.kp, s1.failed_lh);
    crate::cids::lemma_mid_cids(w, a, rx, x.1, x.2, m, c1, b, s1.kp, s1.failed_lh);
    lemma_untaken_mid(a, m, path, d.len() as usize, rx, now, rand);
    lemma_drained_tail(c1, b, rx.reset_tail->Some_0, now);
}

/// The rest of `receive`, behind the pipeline's pass (`s1`): TLS, the refeed, AEAD_LIMIT_REACHED and `settle` take no token and end nothing for
/// the peer but by a CONNECTION_CLOSE, which none of them reads again.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_receive_rest(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        drained_by(s1.h3s.conn, new.h3s.conn, None),
{
    let b = s1.h3s.conn;
    lemma_drained_tls(s1, s2, now, r, feed_max(d));
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_drained_refed(s2, d, path, now, r, s2b, s3, feed_max(d));
        lemma_drained_trans(b, s2.h3s.conn, s3.h3s.conn, None);
    }
    lemma_drained_aead(s3, s3c, now);
    lemma_drained_trans(b, s3.h3s.conn, s3c.h3s.conn, None);
    lemma_drained_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    lemma_drained_trans(b, s3c.h3s.conn, new.h3s.conn, None);
}

/// `receive`: whatever ended the connection, it drains only for the peer's close or a token to take.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_drained(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        drained_by(old.h3s.conn, new.h3s.conn, tail_of(d)),
        // And it does reset: nothing of `d` opened, its first packet did not, and it ends in a token looked for.
        ({
            let rx = rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).0;
            &&& conn_inv(old.h3s.conn) && old.h3s.conn.v_phase_spec() is Open
            &&& rx.packets.len() == 0 && rx.error is None
            &&& rx.reset_tail matches Some(x) && old.h3s.conn.v_reset_matches_on(x, path)
        }) ==> quiet(new.h3s.conn) && !peer_closed(old.h3s.conn, new.h3s.conn),
{
    let rx0 = rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).0;
    if conn_inv(old.h3s.conn) && old.h3s.conn.v_phase_spec() is Open && rx0.packets.len() == 0 && rx0.error is None && (rx0.reset_tail matches Some(x)
        && old.h3s.conn.v_reset_matches_on(x, path)) {
        lemma_receive_resets(old, d, path, now, r, new, ev);
    }
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let t = tail_of(d);
    let (a, b) = (old.h3s.conn, s1.h3s.conn);
    lemma_drained_pass(old, d, path, now, r.conn, s1);
    lemma_receive_rest(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_drained_more(b, new.h3s.conn, t);
    lemma_drained_trans(a, b, new.h3s.conn, t);
}

/// A pass that takes no packet leaves the tokens the connection looks for, whatever its error; and an open connection's packet numbers.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_untaken_cids(a: SpecConn, c: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>, first: bool)
    requires
        conn_step_pass(a, c, path, len, ps, e, now, rand, first),
        c.rx_log.len() == a.rx_log.len(),
    ensures
        c.cids.peer_cids == a.cids.peer_cids,
        a.v_phase_spec() is Open ==> crate::told_marks::pns_eq(a, c),
{
    reveal(crate::told_marks::pns_eq);
    let took = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] c.v_dgram_in(a, ps, took, e) && (c.v_phase_spec() is Open
        ==> c.v_dgram_took(a, path, ps, took)) && quic::rfc_conn::conn_took_logged(a, c, path, len, now, ps, e, took);
    let got = quic::rfc_conn::marked_pkts(path, quic::rfc_conn::rx_time(a, now), a.out_log.len(), ps, took);
    quic::rfc_conn::lemma_marked_some(path, quic::rfc_conn::rx_time(a, now), a.out_log.len(), ps, took);
    assert(c.rx_log == a.rx_log + got && conn_marked(a, c, path, len, ps, e, took)) by {
        reveal(quic::rfc_conn::conn_took_logged);
    }
    assert(!took.contains(true));
    assert forall|i: int| 0 <= i < took.len() implies !#[trigger] took[i] by {
        if took[i] {
            assert(took.contains(true));
        }
    }
    if ps.len() == 0 || !(a.v_phase_spec() is Open) {
        assert(c.cids.peer_cids == a.cids.peer_cids) by {
            reveal(quic::conn::conn_frames_judged);
        }
        if a.v_phase_spec() is Open {
            assert(c.v_pns_same(a)) by {
                reveal(quic::conn::conn_frames_judged);
                lemma_unfold_v_pns_keyed(c, a);
            }
            lemma_pns_kept(a, c);
        }
    } else {
        reveal(conn_marked);
        let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(a, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, n, v, c,
            e, took);
        assert forall|i: int| 0 <= i < took.take(n).len() implies !#[trigger] took.take(n)[i] by {
            assert(!took[i]);
        }
        lemma_marks_none(v0, path, len, ps[0].dcid, ps.take(n), took.take(n), v);
        assert(v0.v_pns_same(a)) by {
            lemma_unfold_v_pns_keyed(v0, a);
        }
        lemma_pns_kept(a, v0);
        if n < ps.len() {
            assert(!took[n]);
            assert(c.v_phase_spec() is Open);
            reveal(quic::conn::packet_stops);
        }
        if c.v_phase_spec() is Open {
            assert(quic::conn::rxq_of(c) == quic::conn::rxq_of(v));
        }
        assert(c.cids.peer_cids == v0.cids.peer_cids);
        assert(v0.cids.peer_cids == a.cids.peer_cids) by {
            assert(quic::conn::rxq_of(v0) == quic::conn::rxq_of(a));
        }
        // ... nor a packet number: it is as `v0`, or closing for an error
        assert(c.v_pns_same(v)) by {
            if c.v_phase_spec() is Open {
                lemma_unfold_v_pns_keyed(c, v);
            }
        }
        lemma_pns_kept(v0, c);
    }
}

/// The same numbers processed, by `v_pns_same`.
#[verifier::spinoff_prover]
proof fn lemma_pns_kept(a: SpecConn, c: SpecConn)
    requires
        c.v_pns_same(a),
    ensures
        crate::told_marks::pns_eq(a, c),
{
    reveal(crate::told_marks::pns_eq);
    lemma_unfold_v_pns_same(c, a);
    assert forall|k: PacketKind| (#[trigger] c.v_recv(k)).received_pns() == a.v_recv(k).received_pns() by {
        lemma_unfold_v_recv(a, k);
        lemma_unfold_v_recv(c, k);
    }
}

/// A datagram of which no packet is taken drains only a connection that looked for its last 16 bytes on the path it came by.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_token(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        !(old.h3s.conn.v_phase_spec() is Draining),
        new.h3s.conn.v_phase_spec() is Draining,
        new.h3s.conn.rx_log.len() <= old.h3s.conn.rx_log.len(),
    ensures
        tail_of(d) matches Some(x) && old.h3s.conn.v_reset_matches_on(x, path),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_receive_rest(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_drained_pass(old, d, path, now, r.conn, s1);
    lemma_pass_token(old, d, path, now, r.conn, s1);
}

/// ... the pipeline's pass.
#[verifier::spinoff_prover]
proof fn lemma_pass_token(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer)
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
        !(old.h3s.conn.v_phase_spec() is Draining),
        s1.h3s.conn.v_phase_spec() is Draining,
        s1.h3s.conn.rx_log.len() <= old.h3s.conn.rx_log.len(),
    ensures
        tail_of(d) matches Some(x) && old.h3s.conn.v_reset_matches_on(x, path),
{
    let (a, b) = (old.h3s.conn, s1.h3s.conn);
    let x = rx_of_kp(a, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
    let rx = x.0;
    let w = pass_cx(a, old.keys, qs_nn(old), d, path, now, rand);
    let (m, c1) = crate::closing::lemma_pipe_states(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp,
        s1.failed_lh);
    crate::cids::lemma_mid_cids(w, a, rx, x.1, x.2, m, c1, b, s1.kp, s1.failed_lh);
    lemma_pass_why(a, m, path, d.len() as usize, rx.packets, rx.error, now, rand, true);
    lemma_drained_packets(a, m, path, d.len() as usize, rx, now, rand, true);
    lemma_drained_passes(w, m, rx.end, x.1, x.2, c1, s1.kp, s1.failed_lh);
    lemma_drained_trans(a, m, c1, None);
    assert(rx.reset_tail is Some && b.v_reset_matches_on(rx.reset_tail->Some_0, path) == b.v_reset_matches_on(rx.reset_tail->Some_0, path));
    let t = rx.reset_tail->Some_0;
    assert(c1.v_reset_matches_on(t, path));
    assert(rx.reset_tail == tail_of(d));
    // no packet was taken, so it looked for the token before any pass
    lemma_untaken_cids(a, m, path, d.len() as usize, rx.packets, rx.error, now, rand, true);
    let inv = |z: SpecConn| m.rx_log.len() <= z.rx_log.len() && (z.rx_log.len() == m.rx_log.len() ==> z.cids.peer_cids == m.cids.peer_cids);
    assert forall|p: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, q: SpecConn| inv(p) && #[trigger] pass_at(w, p, z, k, g, q) implies inv(q) by {
        let r = open_next_kp(w, z, k, g);
        let rx = quic::protect::SpecRx { packets: r.0, error: r.1, reset_tail: None, end: r.4 };
        lemma_pass_why(p, q, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
        lemma_drained_packets(p, q, w.path, w.d.len() as usize, rx, w.now, w.rand, false);
        if q.rx_log.len() == m.rx_log.len() {
            lemma_untaken_cids(p, q, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
        }
    }
    lemma_passes_keep(w, m, rx.end, x.1, x.2, c1, s1.kp, s1.failed_lh, inv);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_reset_matches_on(a, t, path);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_reset_matches_on(c1, t, path);
}

/// And it does reset: a datagram of which no packet is taken and none is in error, ending in a token that an open connection looks for, leaves
/// it draining with no close, its own or the client's (RFC 9000 §10.3.1).
#[verifier::spinoff_prover]
pub proof fn lemma_receive_resets(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        conn_inv(old.h3s.conn),
        old.h3s.conn.v_phase_spec() is Open,
        ({
            let rx = rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).0;
            &&& rx.error is None
            &&& rx.reset_tail matches Some(t) && old.h3s.conn.v_reset_matches_on(t, path)
        }),
    ensures
        ({
            let rx = rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).0;
            rx.packets.len() > 0 && new.h3s.conn.rx_log.len() > old.h3s.conn.rx_log.len() || quiet(new.h3s.conn) && !peer_closed(old.h3s.conn,
                new.h3s.conn)
        }),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_untaken_resets(old, d, path, now, r.conn, s1);
    lemma_receive_rest(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

/// An open connection that is given a token it looks for is reset: it drains with no close, its own or the client's (RFC 9000 §10.3.1).
#[verifier::spinoff_prover]
pub proof fn lemma_reset_quiet(old: SpecQuicServer, tail: Seq<u8>, path: PathId, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_at(old, tail, path, now, new, ev),
        conn_inv(old.h3s.conn),
        old.h3s.conn.v_phase_spec() is Open,
        old.h3s.conn.v_reset_matches_on(tail, path),
    ensures
        quiet(new.h3s.conn),
        !peer_closed(old.h3s.conn, new.h3s.conn),
{
    lemma_reset_heard_on(old, tail, path, now, new, ev);
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && conn_reset_at(old.h3s.conn, m.conn, tail, path) && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_drained_tail(old.h3s.conn, m.conn, tail, now);
    lemma_drained_pump(m, new.h3s, Seq::empty(), ev);
}

/// `on_reset_candidate`: a datagram that the server's table brought here by its last 16 bytes.
pub proof fn lemma_reset_drained(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        drained_by(old.h3s.conn, new.h3s.conn, Some(tail)),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_drained_tail(old.h3s.conn, m.conn, tail, now);
    lemma_drained_pump(m, new.h3s, Seq::empty(), ev);
    lemma_drained_more(m.conn, new.h3s.conn, Some(tail));
    lemma_drained_trans(old.h3s.conn, m.conn, new.h3s.conn, Some(tail));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# The endpoint
//# identifies a received datagram as a Stateless Reset by comparing the
//# last 16 bytes of the datagram with all stateless reset tokens
//# associated with the remote address on which the datagram was
//# received.
/// And where it came by `path`: a token looked for on it ends an open connection, and no token of an ID in use that went under on it is passed over.
pub proof fn lemma_reset_heard_on(old: SpecQuicServer, tail: Seq<u8>, path: PathId, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_at(old, tail, path, now, new, ev),
    ensures
        old.h3s.conn.v_phase_spec() is Open && old.h3s.conn.v_reset_matches_on(tail, path) ==> !(new.h3s.conn.v_phase_spec() is Open),
        // It drains only for a token it looks for on the path ...
        conn_inv(old.h3s.conn) && old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Draining
            ==> old.h3s.conn.v_reset_matches_on(tail, path),
        // ... and only for a token of an ID that went under on the path's slot.
        conn_inv(old.h3s.conn) && old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Draining ==> reset_told_on(
            old.h3s.conn,
            tail,
            path,
        ),
        // Said of the logs.
        conn_inv(old.h3s.conn) && old.h3s.conn.v_phase_spec() is Open && told_alone_on(old.h3s.conn, tail, path) ==> !(new.h3s.conn.v_phase_spec() is Open),
{
    if conn_inv(old.h3s.conn) && old.h3s.conn.v_phase_spec() is Open && told_alone_on(old.h3s.conn, tail, path) {
        quic::rfc_resets::lemma_told_matches_on(old.h3s.conn, tail, path);
    }
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && conn_reset_at(old.h3s.conn, m.conn, tail, path) && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_drained_pump(m, new.h3s, Seq::empty(), ev);
    if conn_inv(old.h3s.conn) && old.h3s.conn.v_phase_spec() is Open && old.h3s.conn.v_reset_matches_on(tail, path) {
        quic::rfc_resets::lemma_reset_told_on(old.h3s.conn, tail, path);
    }
}

/// `accept`: a connection that its first datagram ended, too, was ended by the peer's close (`c0`, as it was before that datagram).
#[verifier::spinoff_prover]
pub proof fn lemma_accept_drained(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams, new: SpecQuicServer,
    ev: Seq<AppEvent>) -> (c0: SpecConn)
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        c0.v_phase_spec() is Open,
        c0.v_closes() == 0,
        c0.now == now,
        c0.rx_log.len() == 0,
        c0.out_log.len() == 0,
        drained_by(c0, new.h3s.conn, None),
        crate::shut::conn_shut(c0, new.h3s.conn, now),
{
    hide(qs_ensures_settle);
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<quic::aead::SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, new, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    let x = crate::cids::lemma_accept_by(d, path, now, r.conn, tp, k, c);
    crate::cids::lemma_accept_passed(d, path, now, r.conn, tp, k, c, x);
    let c0 = x.c0;
    let rx = crate::cids::accept_rx(d, k);
    let w = accept_cx(d, path, now, r.conn, k, x.nn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_hs_dl_spec(c0);
    lemma_unfold_v_out_log(c0);
    lemma_unfold_v_out_log(x.m);
    lemma_unfold_v_out_log(c);
    lemma_pass_why(c0, x.m, path, d.len() as usize, rx.packets, rx.error, now, r.conn, true);
    lemma_drained_packets(c0, x.m, path, d.len() as usize, rx, now, r.conn, true);
    lemma_drained_passes(w, x.m, rx.end, None, quic::api_spec::p4d_pipe::accept_failed(d, k), c, x.kp, x.f);
    lemma_drained_trans(c0, x.m, c, None);
    crate::shut::lemma_shut_first(c0, x.m, path, d.len() as usize, rx.packets, rx.error, now, r.conn);
    crate::shut::lemma_shut_passes(c0, w, x.m, rx.end, None, quic::api_spec::p4d_pipe::accept_failed(d, k), c, x.kp, x.f);
    lemma_drained_tls(s1, s2, now, r, d.len());
    lemma_drained_settle(s2, new, Seq::empty(), ev);
    lemma_drained_trans(c0, c, s2.h3s.conn, None);
    lemma_drained_trans(c0, s2.h3s.conn, new.h3s.conn, None);
    crate::shut::lemma_shut_born(c0, c, s1, s2, new, now, r, d.len(), ev);
    c0
}

/// TLS's feed in `pump_backlog` closes with a code.
proof fn lemma_drained_fed(v1: SpecQuicServer, v2: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_feed(v1, v2, now, r),
    ensures
        drained_by(v1.h3s.conn, v2.h3s.conn, None),
{
    reveal(pump_feed);
    reveal(quic::api_spec::numbered::shut_kept);
    if v2 != v1 {
        let (l, ok, w, wb) = choose|l: Level, ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(v1, v2, l, now, r, v1.v_conn_spec().v_live(PacketKind::OneRtt), quic::conn::B_PUMP as nat, ok, w, wb)
                && crate::api_spec::qs_step::pump_level(v1, l);
        assert(v_fed_kept(v2.v_conn_spec(), v1.v_conn_spec()));
        lemma_drained_not(v1.h3s.conn, v2.h3s.conn);
    }
}

/// `pump_backlog`'s refeed.
#[verifier::spinoff_prover]
proof fn lemma_drained_stash(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_refeed(v2, v3, now, r),
    ensures
        drained_by(v2.h3s.conn, v3.h3s.conn, None),
{
    reveal(pump_refeed);
    reveal(quic::api_spec::numbered::shut_kept);
    if v3 != (SpecQuicServer { stash: v3.stash, ..v2 }) {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_drained_refed(v2, d, p, now, r, s2b, s3, d.len());
        lemma_drained_aead(s3, v3, now);
        lemma_drained_trans(v2.h3s.conn, s3.h3s.conn, v3.h3s.conn, None);
    }
}

/// A pump's steps keep a connection that is not open (`shut_kept`).
pub proof fn lemma_pump_shut(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer,
    v4: SpecQuicServer, drained: bool, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        crate::qsg::pump::drain_post(v0, va, drained),
        crate::qsg::pump::step_post(va, v1),
        pump_feed(v1, v2, now, r),
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        quic::api_spec::numbered::shut_kept(v0.h3s.conn, v4.h3s.conn),
{
    assert(quic::api_spec::numbered::shut_kept(v0.h3s.conn, v1.h3s.conn)) by {
        reveal(crate::qsg::pump::drain_post);
        reveal(crate::qsg::pump::step_post);
        quic::api_spec::numbered::lemma_shut_backlog(va.h3s.conn, v1.h3s.conn);
    }
    lemma_drained_fed(v1, v2, now, r);
    lemma_drained_stash(v2, v3, now, r);
    lemma_drained_settle(v3, v4, Seq::empty(), ev);
    quic::api_spec::numbered::lemma_shut_trans(v0.h3s.conn, v1.h3s.conn, v2.h3s.conn);
    quic::api_spec::numbered::lemma_shut_trans(v0.h3s.conn, v2.h3s.conn, v3.h3s.conn);
    quic::api_spec::numbered::lemma_shut_trans(v0.h3s.conn, v3.h3s.conn, v4.h3s.conn);
}

/// `pump_backlog`: only the packets of the datagram kept, opened again, end the connection for the peer.
#[verifier::spinoff_prover]
pub proof fn lemma_pump_drained(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        drained_by(old.h3s.conn, new.h3s.conn, None),
{
    reveal(pump_step);
    let (a, c) = (old.h3s.conn, new.h3s.conn);
    if a.v_phase_spec() is Open {
        let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
            pump_mid(old, now, r, new, ev, v1, v2, v3);
        let b = v1.h3s.conn;
        assert(drained_by(a, b, None)) by {
            quic::api_spec::numbered::lemma_shut_backlog(a, b);
            lemma_unfold_v_out_log(a);
            lemma_unfold_v_out_log(b);
        }
        lemma_drained_fed(v1, v2, now, r);
        lemma_drained_stash(v2, v3, now, r);
        lemma_drained_settle(v3, new, Seq::empty(), ev);
        lemma_drained_trans(a, b, v2.h3s.conn, None);
        lemma_drained_trans(a, v2.h3s.conn, v3.h3s.conn, None);
        lemma_drained_trans(a, v3.h3s.conn, c, None);
    } else {
        lemma_drained_not(a, c);
    }
}

/// `on_timeout`: nothing drains, and what it ends in silence the connection's own timers ended.
pub proof fn lemma_timeout_drained(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        quic::api_spec::numbered::shut_kept(old.h3s.conn, new.h3s.conn),
        new.h3s.conn.v_phase_spec() is Draining ==> old.h3s.conn.v_phase_spec() is Draining,
        new.h3s.conn.v_phase_spec() is Closed && old.h3s.conn.v_phase_spec() is Open ==> exists|m: SpecConn| #[trigger]
            quic::api_spec::conn_step::conn_step_on_timeout(old.h3s.conn, m, now, rand) && m.v_phase_spec() is Closed,
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] quic::api_spec::conn_step::conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_drained_pump(m, new.h3s, Seq::empty(), ev);
    quic::api_spec::numbered::lemma_shut_kept(old.h3s.conn, m.conn);
    quic::api_spec::numbered::lemma_shut_trans(old.h3s.conn, m.conn, new.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_timed_out(m.conn, old.h3s.conn, now);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(old.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(m.conn);
    if new.h3s.conn.v_phase_spec() is Closed && old.h3s.conn.v_phase_spec() is Open {
        assert(conn_ended_less(old.h3s.conn, m.conn));
    }
}

// ---- What the statement refuses.

/// Neither the peer's close nor a token to take: the connection does not drain.
pub proof fn lemma_untold_rejects(o: SpecConn, n: SpecConn, t: Seq<u8>)
    requires
        o.v_phase_spec() is Open,
        quiet(n),
        !peer_closed(o, n),
        !reset_told(n, t),
    ensures
        !drained_by(o, n, Some(t)),
        !drained_by(o, n, None),
{
}

} // verus!
