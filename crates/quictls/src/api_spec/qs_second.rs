//! The second pass of `receive` over its datagram (D13): once TLS completed on it, its 1-RTT packet is opened under the keys TLS just gave. The state
//! there, `s2` of `receive_mid_kp`, is no view that a call returns; `mid_sound` is what the glue's invariant says of it.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::got_pkts;
use super::qs_kp::*;
#[cfg(verus_keep_ghost)]
use super::qs_late::{lemma_app_refl, lemma_app_tls};
use super::qs_tls::ran_ok;
use super::qs_acts::*;
use super::qs_drops::*;
use super::qs_ensures::*;
use super::qs_heard::*;
use super::qs_held::*;
use super::qs_keyed::keyed;
use super::qs_tls::tls_fold;
use super::qs_link::*;
use super::qs_met::*;
use super::qs_opens::*;
use super::qs_step::*;
use super::qs_taken::*;
use super::qs_view::*;
use super::qs_where::*;
use super::tls_broke::*;
use crate::updates::{kp_rx, kp_sum};
use crate::why_known::*;
use crate::glue::*;
use crate::qsg::feds::*;
use crate::qsg::limit::*;
use crate::qsg::reads::*;
use crate::qsg::worn::*;
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::*;
use quic::api_spec::opened::*;
use quic::api_spec::pipe_step::*;
use quic::api_spec::refusals::*;
use quic::api_spec::walk_order::*;
use quic::aead::SpecKeyPair;
use quic::api_spec::p4d::SpecKeyPhase;
use quic::cid::LOCAL_CID_LEN;
use quic::datagram::{PathId, SpecPlain};
use quic::h3s_event::AppEvent;
use quic::header::*;
use quic::payload::PacketKind;
use quic::pipeline::rx_keys;
use quic::rfc_conn::{marked_pkts, rx_time};
use tls::flight::Level;
use crate::api::qs_inv;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::p4d_pipe::*;

verus! {

/// A connection's own invariants (`QuicServerApi::lemma_wf`), and with them what its log is of.
#[verifier::opaque]
pub open spec fn sound_here(v: SpecQuicServer) -> bool {
    &&& qs_inv(v) && conn_inv(v.v_conn_spec())
    &&& keys_given(v)
    &&& tp_told(v.v_conn_spec(), v.tls)
    &&& tls::rfc8446::rfc8446_server(v.tls.cfg, v.tls.tp, v.tls.wire)
    &&& v.v_conn_spec().v_phase_spec() is Open ==> v_tls_going(v)
    &&& ran_ok(v.log, v.tls)
    &&& rx_pkts(v.v_conn_spec()) == got_pkts(v.log)
}

/// Once 1-RTT is live, the client's transport parameters that an open connection goes by are those TLS answered with: what `pump_backlog`
/// says of the state between its feed and its refeed.
#[verifier::opaque]
pub open spec fn mid_told(v: SpecQuicServer) -> bool {
    v.v_conn_spec().v_phase_spec() is Open && v.v_conn_spec().v_live(PacketKind::OneRtt) ==> {
        &&& v.h3s.conn.hs.peer_tp is Some
        &&& tp_told(v.v_conn_spec(), v.tls)
        &&& crate::api_spec::qs_tls::params_ok(v.log, v.tls)
    }
}

/// So of the state between the two passes, unless the connection closed there or its keys are past the integrity limit, for which it closes after
/// the second pass (RFC 9001 §6.6).
#[verifier::opaque]
pub open spec fn mid_sound(v: SpecQuicServer) -> bool {
    v.v_conn_spec().v_phase_spec() is Open && !rx_over(v.kp, v.failed_lh) ==> sound_here(v)
}


//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# Receivers SHOULD ignore any subsequent packets with a different
//# Destination Connection ID than the first packet in the datagram.
/// The datagram's 1-RTT packet, the last of it, is to another connection ID than its first packet.
#[verifier::opaque]
pub open spec fn other_dcid(v: SpecQuicServer, d: Seq<u8>) -> bool {
    exists|x: nat, q: SpecPlain, b: bool| #[trigger] lies_at(v, d, x, q, b) && q.kind is OneRtt && (rfc_header(d, LOCAL_CID_LEN as nat) matches Some(h) ==> q.dcid
        != header_dcid(h))
}

/// `receive` took `old` to `new` over the datagram `d`, and 1-RTT keys came on the way: `v` is the connection when they were there. It has its
/// invariants, its log is `old`'s and the first pass's entries, and what the datagram has under these keys was taken or dropped with a reason.
#[verifier::opaque]
pub open spec fn second_told(old: SpecQuicServer, v: SpecQuicServer, new: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rt: Seq<u8>) -> bool {
    &&& v.h3s.conn.v_phase_spec() is Open && v.h3s.conn.v_live(PacketKind::OneRtt)
    &&& sound_here(v)
    &&& log_by(old.log, v.log, Some(d), rt) && log_ext(v.log, new.log)
    &&& v.h3s.conn.out_log == old.h3s.conn.out_log
    &&& conn_fed(old.h3s.conn, v.h3s.conn, Some(path), d.len())
    &&& v.h3s.conn.hs.hs_path == old.h3s.conn.hs.hs_path
    &&& v.tls.cfg == old.tls.cfg && v.tls.tp == old.tls.tp
    &&& ends_told(v)
    &&& other_dcid(v, d) || drops_told(v, new, d, path, now)
}

/// No 1-RTT packet was taken by the log.
pub open spec fn no_app(log: Seq<crate::glue::TlsCall>) -> bool {
    forall|i: int| 0 <= i < got_pkts(log).len() ==> !((#[trigger] got_pkts(log)[i]).kind is OneRtt)
}

/// What `v` of `second_told` had then: no 1-RTT packet, the key phase the keys came with and its record of packets, and it stays within the integrity limit (RFC 9001 §6.6).
#[verifier::opaque]
pub open spec fn second_had(old: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, now: u64) -> bool {
    &&& no_app(v.log)
    &&& v.kp is Some ==> kp_sum(v.kp).0 == kp_sum(old.kp).0 && kp_rx(v.kp) == kp_rx(old.kp) && (old.kp is Some || !installed(old.log, Level::OneRtt))
    &&& !past_limit(v, d, now)
}

// ---- the pass --------------------------------------------------------------------------------------------------------

/// The keys the second pass opens with are all there are.
proof fn lemma_keys_left(v: SpecQuicServer, d: Seq<u8>, now: u64)
    requires
        qs_keys_discarded(v),
        v.keys.len() == 3,
        v.h3s.conn.v_live(PacketKind::OneRtt),
    ensures
        rx_of_kp(v.h3s.conn, seq![None, None, v.keys[2]], v.kp, v.failed_lh, qs_nn(v), d, now) == rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, qs_nn(v), d, now),
{
    assert(seq![None, None, v.keys[2]] =~= v.keys);
}

/// What it opened is all 1-RTT.
#[verifier::spinoff_prover]
proof fn lemma_all_app(v: SpecQuicServer, d: Seq<u8>, now: u64, offs: Seq<nat>, stop: nat)
    requires
        qs_keys_discarded(v),
        v.keys.len() == 3,
        v.h3s.conn.v_live(PacketKind::OneRtt),
        walked(v, d, now, offs, stop),
    ensures
        offs.len() == opened_by(v, d, now).len(),
        forall|i: int| 0 <= i < opened_by(v, d, now).len() ==> (#[trigger] opened_by(v, d, now)[i]).kind is OneRtt && opened_at(d, offs[i], rx_keys(v.keys, opens_1rtt(v.h3s.conn)), v.kp, largest3(
            v.h3s.conn,
        ), opened_by(v, d, now)[i]),
        error_by(v, d, now) matches Some((c, h)) ==> h.kind is OneRtt && refused_at(d, stop, rx_keys(v.keys, opens_1rtt(v.h3s.conn)), v.kp, largest3(v.h3s.conn), c, h),
{
    hide(unprotected_at);
    hide(keys_at);
    reveal(walked);
    reveal(walk_placed);
    reveal(placed);
    reveal(stops_at);
    let ks = rx_keys(v.keys, opens_1rtt(v.h3s.conn));
    let ps = opened_by(v, d, now);
    assert forall|i: int| 0 <= i < ps.len() implies (#[trigger] ps[i]).kind is OneRtt && opened_at(d, offs[i], ks, v.kp, largest3(v.h3s.conn), ps[i]) by {
        assert(ks[quic::conn::space_idx(ps[i].kind)] is Some);
    }
}

/// None opened where the first header has another connection ID.
#[verifier::spinoff_prover]
proof fn lemma_other_dcid(v: SpecQuicServer, d: Seq<u8>, now: u64)
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        v.keys.len() == 3,
        v.h3s.conn.v_live(PacketKind::OneRtt),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        rfc_header(d, LOCAL_CID_LEN as nat) matches Some(h) && !all_to_spec(rx_of_kp(v.h3s.conn, v.keys, v.kp, v.failed_lh, qs_nn(v), d, now).0, header_dcid(h)),
    ensures
        other_dcid(v, d),
{
    hide(opened_at);
    hide(refused_at);
    hide(rx_of_kp);
    reveal(other_dcid);
    let (offs, stop) = lemma_walked(v, d, now);
    lemma_all_app(v, d, now, offs, stop);
    let ps = opened_by(v, d, now);
    let x = header_dcid(rfc_header(d, LOCAL_CID_LEN as nat)->0);
    if exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).dcid != x {
        let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).dcid != x;
        lemma_opened_lies(v, d, offs[i], ps[i]);
    } else {
        let (c, h) = error_by(v, d, now)->0;
        lemma_refused_head(v, d, stop, c, h);
    }
}

/// The size of the datagram is asked of no 1-RTT packet (RFC 9000 §14.1).
proof fn lemma_no_size(c: SpecConn, n: SpecConn, path: PathId, now: u64, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>, m: usize, len: usize)
    requires
        dropped_all(c, n, path, m, now, ps, e, took),
        forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i]).kind is OneRtt,
        e matches Some((_, h)) ==> h.kind is OneRtt,
    ensures
        dropped_all(c, n, path, len, now, ps, e, took),
{
    let t = rx_time(c, now);
    reveal(dropped_for);
    assert forall|i: int| 0 <= i < ps.len() && !#[trigger] took[i] implies dropped_for(c, n, path, len, t, ps, took, i) by {
        assert(dropped_for(c, n, path, m, t, ps, took, i));
        assert(ps[i].kind is OneRtt);
    }
    if n.v_phase_spec() is Open {
        if let Some((_, h)) = e {
            assert(ps.push(h)[ps.len() as int] == h);
            assert(dropped_for(c, n, path, m, t, ps.push(h), took.push(false), ps.len() as int));
        }
    }
}

/// The second pass, from `v` to `m`.
proof fn lemma_second_pass(v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecQuicServer) -> (took: Seq<bool>)
    requires
        v.h3s.conn.v_phase_spec() is Open,
        v.h3s.conn.v_live(PacketKind::OneRtt),
        opens_ready(v),
        qs_keys_discarded(v),
        rx_logged(v, m, d),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        rfc_header(d, LOCAL_CID_LEN as nat) is Some,
        h3s_step_refeed_kp(v.h3s, v.keys, v.kp, v.failed_lh, qs_nn(v), d, path, now, rand, m.h3s, m.kp, m.failed_lh),
    ensures
        v.keys.len() == 3,
        other_dcid(v, d) || dropped_all(v.h3s.conn, m.h3s.conn, path, d.len() as usize, now, opened_by(v, d, now), error_by(v, d, now), took),
{
    hide(rx_of_kp);
    let c = v.h3s.conn;
    assert(v.keys.len() == 3 && rec_tied(c) && recs_plain(c)) by {
        reveal(rx_logged);
        reveal(recs_told);
    }
    lemma_keys_left(v, d, now);
    let o = rx_of_kp(c, v.keys, v.kp, v.failed_lh, qs_nn(v), d, now);
    let h = rfc_header(d, LOCAL_CID_LEN as nat)->0;
    if all_to_spec(o.0, header_dcid(h)) {
        let again = quic::api_spec::pipe_step::again_len(c, path, d);
        assert(conn_step_on_datagram(c, m.h3s.conn, path, again, o.0.packets, o.0.error, now, rand)) by {
            reveal(h3s_step_refeed_kp);
        }
        lemma_walk_by(v, d, now);
        let took = lemma_dgram_drops(c, m.h3s.conn, rx_keys(v.keys, opens_1rtt(c)), v.kp, d, path, again, now, rand, opened_by(v, d, now), error_by(v, d, now));
        let (offs, stop) = lemma_walked(v, d, now);
        lemma_all_app(v, d, now, offs, stop);
        lemma_no_size(c, m.h3s.conn, path, now, opened_by(v, d, now), error_by(v, d, now), took, again, d.len() as usize);
        took
    } else {
        lemma_other_dcid(v, d, now);
        Seq::empty()
    }
}

// ---- the call --------------------------------------------------------------------------------------------------------

/// `receive` from its middle, open to its end.
#[verifier::opaque]
spec fn mids(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer) -> bool {
    receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)
}

/// 1-RTT keys that the call leaves were there before its end.
#[verifier::spinoff_prover]
proof fn lemma_live_there(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        mids(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        new.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_live(PacketKind::OneRtt),
    ensures
        s3c.h3s.conn.v_phase_spec() is Open,
        s3c == s3,
        s2.h3s.conn.v_live(PacketKind::OneRtt),
        old.h3s.conn.v_live(PacketKind::OneRtt) || s3.h3s.conn.v_phase_spec() is Open,
{
    reveal(mids);
    let s4 = SpecQuicServer { stash: new.stash, ..s3c };
    lemma_pump_live(s4, new, ev);
    crate::qsg::kp::lemma_aead_close_kept(s3, s3c, now);
    if !(old.h3s.conn.v_live(PacketKind::OneRtt)) && !s2.h3s.conn.v_live(PacketKind::OneRtt) {
        assert(s3 == s2);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(s3.h3s.conn, PacketKind::OneRtt);
    }
}

proof fn lemma_pump_live(o: SpecQuicServer, n: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, Seq::empty(), ev),
        n.h3s.conn.v_phase_spec() is Open,
    ensures
        o.h3s.conn.v_phase_spec() is Open,
        n.h3s.conn.v_live(PacketKind::OneRtt) ==> o.h3s.conn.v_live(PacketKind::OneRtt),
{
    let m = choose|m: quic::api_spec::h3s_view::SpecH3Server| #[trigger] quic::api_spec::h3s_compose::h3s_step_pump(o.h3s, m, Seq::empty(), ev) && quic::h3_server_api::h3s_start_ok(o.h3s, m)
        && (n.h3s == m || !(m.conn.v_phase_spec() is Open) && quic::api::conn::conn_step_crypto_drop(m.conn, n.h3s.conn) && quic::api_spec::h3s_compose::h3s_conn_only(m, n.h3s));
    reveal(quic::api_spec::h3s_compose::h3s_step_pump);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(m.conn, PacketKind::OneRtt);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(o.h3s.conn, PacketKind::OneRtt);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(m.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(n.h3s.conn);
}

/// A datagram that begins with no packet has none.
proof fn lemma_no_header(v: SpecQuicServer, d: Seq<u8>, now: u64)
    requires
        rfc_header(d, LOCAL_CID_LEN as nat) is None,
    ensures
        opened_by(v, d, now).len() == 0,
        error_by(v, d, now) is None,
        !rx_over(v.kp, v.failed_lh) ==> !past_limit(v, d, now),
{
    assert(d.skip(0) =~= d);
    let c = v.h3s.conn;
    let (ks, lg, nn, pto) = (rx_keys(v.keys, opens_1rtt(c)), largest3(c), qs_nn(v), c.v_pto_spec());
    reveal_with_fuel(open_from_kp, 2);
    let u = rfc_unprotect_kp(d, ks, v.kp, v.failed_lh, lg, nn, now, pto);
    if d.len() > 0 && !rx_over(v.kp, v.failed_lh) {
        assert(u.0 == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((None, d.len())));
    }
}

/// The two passes' limits: past it, the connection does not stay open.
#[verifier::spinoff_prover]
proof fn lemma_within(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        mids(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !old.h3s.conn.v_live(PacketKind::OneRtt) && s2.h3s.conn.v_live(PacketKind::OneRtt),
        s3c.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Open,
        kept_of(old),
        keyed(new),
    ensures
        !rx_over(s2.kp, s2.failed_lh),
{
    reveal(mids);
    lemma_worn_received(old, s1, d, path, now, r.conn);
    lemma_fails_glue(s1, s2);
    assert(kept_of(s2)) by {
        reveal(worn_on);
        reveal(fails_on);
    }
    lemma_fails_refed(s2, s2b, d, path, now, r.refeed);
    lemma_fails_glue(s2b, s3);
    lemma_fails_trans(s2, s2b, s3);
    lemma_fails_glue(s3c, new);
    assert(fails_on(s3, new)) by {
        reveal(fails_on);
        assert(s3c.kp == s3.kp && s3c.log == s3.log && s3c.failed_lh == s3.failed_lh);
    }
    if rx_over(s2.kp, s2.failed_lh) {
        lemma_limit_ends(s2, s3, s3c, new, now);
    }
}

/// What the first pass and TLS's step left of the connection: the log.
proof fn lemma_to_mid_log(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        mids(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        log_by(old.log, s2.log, Some(d), r.tls),
        s2.tls.cfg == old.tls.cfg && s2.tls.tp == old.tls.tp,
{
    reveal(mids);
    assert(rx_ext(old.log, s1.log, d)) by {
        reveal(rx_logged);
    }
    lemma_rx_by(old.log, s1.log, d, r.tls);
    lemma_by_trans(old.log, s1.log, s2.log, Some(d), r.tls);
    assert(tls::rfc8446_run::tls_fed_by(s1.tls, s2.tls, r.tls));
    tls::rfc8446_run::lemma_fed_same(s1.tls, s2.tls, r.tls);
}

/// ... what it sent, and why it ended if it did.
#[verifier::spinoff_prover]
proof fn lemma_to_mid_ends(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        mids(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        ends_told(old),
    ensures
        s2.h3s.conn.out_log == old.h3s.conn.out_log,
        s2.h3s.conn.hs.hs_path == old.h3s.conn.hs.hs_path,
        ends_told(s2),
{
    reveal(mids);
    crate::cids::lemma_pipe_cids(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh);
    crate::resets::lemma_drained_pass(old, d, path, now, r.conn, s1);
    crate::resets::lemma_drained_tls(s1, s2, now, r, feed_max(d));
    assert(log_ext(old.log, s1.log)) by {
        reveal(rx_logged);
        reveal(rx_ext);
    }
    lemma_ends_kept(old, s1);
    lemma_step_kept(s1, s2, now, r, feed_max(d));
    lemma_ends_kept(s1, s2);
}

proof fn lemma_step_kept(o: SpecQuicServer, n: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        qs_ensures_tls_step(o, n, now, r, max),
        qs_kp_glue(o, n),
    ensures
        quic::conn::conn_why_kept(o.h3s.conn, n.h3s.conn),
        log_ext(o.log, n.log),
        n.tls.tp == o.tls.tp,
{
}

/// ... what its paths took.
proof fn lemma_to_mid_fed(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        mids(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        old.h3s.conn.rs is Some,
    ensures
        conn_fed(old.h3s.conn, s2.h3s.conn, Some(path), d.len()),
{
    reveal(mids);
    let (a, b, c) = (old.h3s.conn, s1.h3s.conn, s2.h3s.conn);
    lemma_pass_fed(old, d, path, now, r.conn, s1);
    assert(conn_fed(b, c, None, 0));
    lemma_feds_then(a, b, c, Some(path), d.len());
}

proof fn lemma_pass_fed(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer)
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
        old.h3s.conn.rs is Some,
    ensures
        conn_fed(old.h3s.conn, s1.h3s.conn, Some(path), d.len()),
{
    let (a, b) = (old.h3s.conn, s1.h3s.conn);
    reveal(quic::api_spec::p4d_pipe::h3s_step_receive_kp);
    let rx = rx_of_kp(a, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).0;
    lemma_fed_pipe(a, rx, d, path, now, rand, b);
}

/// The second pass, seen from the end.
#[verifier::spinoff_prover]
proof fn lemma_from_mid(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        mids(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !old.h3s.conn.v_live(PacketKind::OneRtt) && s2.h3s.conn.v_live(PacketKind::OneRtt),
        s2.h3s.conn.v_phase_spec() is Open,
        s2b.h3s.conn.v_phase_spec() is Open,
        opens_ready(s2),
        qs_keys_discarded(s2),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
    ensures
        log_ext(s2.log, new.log),
        other_dcid(s2, d) || drops_told(s2, new, d, path, now),
{
    hide(rx_of_kp);
    reveal(mids);
    assert(rx_logged(s2, s2b, d));
    assert(new.log == s3.log);
    lemma_log_of(s2b.log, s3.log, None, r.tls);
    assert(log_ext(s2.log, s2b.log)) by {
        reveal(rx_logged);
        reveal(rx_ext);
    }
    lemma_ext_trans(s2.log, s2b.log, s3.log);
    let took = if rfc_header(d, LOCAL_CID_LEN as nat) is Some {
        lemma_second_pass(s2, d, path, now, r.refeed, s2b)
    } else {
        lemma_no_header(s2, d, now);
        assert(s2b.h3s.conn == s2.h3s.conn) by {
            reveal(quic::api_spec::p4d_pipe::h3s_step_refeed_kp);
        }
        let e = Seq::<bool>::empty();
        assert(s2.h3s.conn.rx_log + marked_pkts(path, rx_time(s2.h3s.conn, now), s2.h3s.conn.out_log.len(), opened_by(s2, d, now), e) =~= s2.h3s.conn.rx_log);
        e
    };
    if !other_dcid(s2, d) {
        assert(s2.keys.len() == 3) by {
            reveal(opens_ready);
            reveal(rx_ready);
        }
        // TLS completed, so the handshake's keys are gone: the second pass owes no places
        assert(places_by(s2, s2b, d, now, took)) by {
            reveal(super::qs_drops::places_by);
            reveal(qs_keys_discarded);
        }
        lemma_app_refl(s2b.log);
        lemma_app_tls(s2b.log, s2b.log, s3.log, r.tls);
        lemma_drops_seen(s2, s2b, new, d, path, now, took);
        lemma_drops_are(s2, new, d, path, now, took);
    }
}

/// The 1-RTT packet of the datagram on which the handshake completed (`second_told`).
#[verifier::spinoff_prover]
pub proof fn lemma_second(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>) -> (v: SpecQuicServer)
    requires
        receive_step(old, d, path, now, r, new, ev),
        !old.h3s.conn.v_live(PacketKind::OneRtt),
        new.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_live(PacketKind::OneRtt),
        ends_told(old) && kept_of(old) && old.h3s.conn.rs is Some,
        old.h3s.conn.v_phase_spec() is Open && opens_ready(old) && pkts_told(old) && !(old.tls.hs.phase is Failed),
        keyed(new),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
    ensures
        second_told(old, v, new, d, path, now, r.tls),
        second_had(old, v, d, now),
{
    hide(receive_mid_kp);
    assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
        reveal(receive_step);
    }
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    assert(mids(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
        reveal(mids);
    }
    lemma_live_there(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_within(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_mid_open(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_to_mid_log(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_to_mid_ends(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_to_mid_fed(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_from_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_had(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    assert(s2.keys.len() == 3) by {
        reveal(opens_ready);
        reveal(rx_ready);
    }
    lemma_within_two(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    reveal(second_told);
    reveal(second_had);
    s2
}

proof fn lemma_mid_open(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        mids(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !old.h3s.conn.v_live(PacketKind::OneRtt) && s2.h3s.conn.v_live(PacketKind::OneRtt),
        s3.h3s.conn.v_phase_spec() is Open,
        !rx_over(s2.kp, s2.failed_lh),
    ensures
        s2.h3s.conn.v_phase_spec() is Open && s2b.h3s.conn.v_phase_spec() is Open,
        sound_here(s2) && opens_ready(s2) && qs_keys_discarded(s2),
{
    reveal(mids);
    assert(s2b.h3s.conn.v_phase_spec() is Open ==> s2.h3s.conn.v_phase_spec() is Open) by {
        reveal(rx_logged);
    }
    reveal(mid_sound);
    lemma_sound_ready(s2);
}

// ---- what it had then --------------------------------------------------------------------------------------------------

/// Without 1-RTT keys to open with, a datagram moves no key phase.
#[verifier::spinoff_prover]
proof fn lemma_walk_same(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair, now: u64, pto: u64)
    requires
        keys.len() == 3 && keys[2] is None,
    ensures
        open_from_kp(d, off, keys, kp, f, largest, nn, now, pto).2 == kp,
    decreases d.len() - off,
{
    hide(quic::protect::rfc_open);
    if off < d.len() && !rx_over(kp, f) {
        let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
        assert(u.1 == kp);
        let n = quic::protect::walk_step(d.skip(off as int), u.0).1;
        if n != 0 && off + n <= d.len() {
            lemma_walk_same(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
        }
    }
}

/// Before the handshake is complete the log has no 1-RTT packet.
proof fn lemma_none_yet(v: SpecQuicServer)
    requires
        opens_ready(v),
        !(v.tls.hs.phase is Failed),
        !v.h3s.conn.v_live(PacketKind::OneRtt),
    ensures
        no_app(v.log),
{
    hide(tls_fold);
    let log = v.log;
    assert(!done_at(v.tls.cfg, v.tls.tp, log)) by {
        reveal(opens_ready);
        reveal(rx_ready);
        lemma_ran_done(v);
    }
    assert(acts_ok(v.tls.cfg, v.tls.tp, log)) by {
        reveal(opens_ready);
        reveal(rx_ready);
        reveal(link_ok);
    }
    assert(tls_fold(v.tls.cfg, v.tls.tp, log).2 is None) by {
        reveal(opens_ready);
        reveal(rx_ready);
        reveal(ran_ok);
    }
    assert forall|j: int| 0 <= j < got_pkts(log).len() implies !((#[trigger] got_pkts(log)[j]).kind is OneRtt) by {
        let i = super::qs_sealed::lemma_got_at(log, j);
        if got_pkts(log)[j].kind is OneRtt {
            assert(was_got(log, PacketKind::OneRtt, got_pkts(log)[j].pn)) by {
                reveal(was_got);
                assert(got_is(log[i], PacketKind::OneRtt, got_pkts(log)[j].pn));
            }
            super::qs_fed::lemma_app_done(v.tls.cfg, v.tls.tp, log, got_pkts(log)[j].pn);
        }
    }
}

/// Nor does the pass over a datagram bring one.
proof fn lemma_none_brought(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer)
    requires
        old.h3s.conn.v_phase_spec() is Open,
        !old.h3s.conn.v_live(PacketKind::OneRtt),
        no_app(old.log),
        pkts_told(old),
        rx_logged(old, s1, d),
        rx_placed(old, s1, d, path, now, rand),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
    ensures
        forall|i: int| 0 <= i < s1.h3s.conn.rx_log.len() ==> !((#[trigger] s1.h3s.conn.rx_log[i]).p.kind is OneRtt),
        s1.kp == old.kp,
{
    let took = lemma_pass_drops(old, d, path, now, rand, s1);
    let (c, ps) = (old.h3s.conn, opened_by(old, d, now));
    let (offs, stop) = lemma_walked(old, d, now);
    let ks = rx_keys(old.keys, opens_1rtt(c));
    assert(forall|i: int| 0 <= i < ps.len() ==> !((#[trigger] ps[i]).kind is OneRtt)) by {
        lemma_not_app(old, d, now, offs, stop);
    }
    lemma_marked_none(path, rx_time(c, now), c.out_log.len(), ps, took);
    let (a, x) = (c.rx_log, marked_pkts(path, rx_time(c, now), c.out_log.len(), ps, took));
    assert forall|i: int| 0 <= i < s1.h3s.conn.rx_log.len() implies !((#[trigger] s1.h3s.conn.rx_log[i]).p.kind is OneRtt) by {
        reveal(pkts_told);
        if i < a.len() {
            assert(rx_pkts(c)[i] == a[i].p);
        } else {
            assert((a + x)[i] == x[i - a.len()]);
        }
    }
    assert(s1.kp == old.kp) by {
        reveal(quic::api_spec::p4d_pipe::h3s_step_receive_kp);
        lemma_walk_same(d, 0, ks, old.kp, old.failed_lh, largest3(c), qs_nn(old), now, c.v_pto_spec());
    }
}

proof fn lemma_not_app(v: SpecQuicServer, d: Seq<u8>, now: u64, offs: Seq<nat>, stop: nat)
    requires
        v.keys.len() == 3,
        !v.h3s.conn.v_live(PacketKind::OneRtt),
        walked(v, d, now, offs, stop),
    ensures
        forall|i: int| 0 <= i < opened_by(v, d, now).len() ==> !((#[trigger] opened_by(v, d, now)[i]).kind is OneRtt),
{
    reveal(walked);
    reveal(walk_placed);
    reveal(placed);
    let ps = opened_by(v, d, now);
    assert forall|i: int| 0 <= i < ps.len() implies !((#[trigger] ps[i]).kind is OneRtt) by {
        assert(rx_keys(v.keys, opens_1rtt(v.h3s.conn))[quic::conn::space_idx(ps[i].kind)] is Some);
    }
}

proof fn lemma_marked_none(path: PathId, t: u64, n: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() <= ps.len(),
        forall|i: int| 0 <= i < ps.len() ==> !((#[trigger] ps[i]).kind is OneRtt),
    ensures
        forall|i: int| 0 <= i < marked_pkts(path, t, n, ps, took).len() ==> !((#[trigger] marked_pkts(path, t, n, ps, took)[i]).p.kind is OneRtt),
    decreases took.len(),
{
    if took.len() > 0 {
        lemma_marked_none(path, t, n, ps, took.drop_last());
    }
}

/// What the first pass and TLS's step left, for the lemma below.
#[verifier::spinoff_prover]
proof fn lemma_first_pass(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        mids(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        rx_logged(old, s1, d),
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh),
        s2.h3s.conn.rx_log == s1.h3s.conn.rx_log,
        s1.kp is Some ==> s2.kp is None || s2.kp == s1.kp,
        s1.kp is None && s2.kp is Some ==> kp_sum(s2.kp).0 == 0 && kp_rx(s2.kp) == Seq::<(u64, nat)>::empty() && !installed(s1.log, Level::OneRtt),
{
    reveal(mids);
}

/// The connection when its 1-RTT keys were there.
proof fn lemma_had(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        mids(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        old.h3s.conn.v_phase_spec() is Open,
        !old.h3s.conn.v_live(PacketKind::OneRtt),
        opens_ready(old) && !(old.tls.hs.phase is Failed),
        pkts_told(old),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        sound_here(s2),
    ensures
        no_app(s2.log),
        s2.kp is Some ==> kp_sum(s2.kp).0 == kp_sum(old.kp).0 && kp_rx(s2.kp) == kp_rx(old.kp) && (old.kp is Some || !installed(old.log, Level::OneRtt)),
{
    lemma_first_pass(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_none_yet(old);
    assert(rx_placed(old, s1, d, path, now, r.conn)) by {
        reveal(mids);
    }
    lemma_none_brought(old, d, path, now, r.conn, s1);
    lemma_no_app_log(s2);
    if s2.kp is Some && old.kp is None {
        lemma_not_yet(old, s1, d);
    }
}

proof fn lemma_no_app_log(v: SpecQuicServer)
    requires
        sound_here(v),
        forall|i: int| 0 <= i < v.h3s.conn.rx_log.len() ==> !((#[trigger] v.h3s.conn.rx_log[i]).p.kind is OneRtt),
    ensures
        no_app(v.log),
{
    let (x, y) = (v.h3s.conn.rx_log, got_pkts(v.log));
    assert(rx_pkts(v.h3s.conn) == y) by {
        reveal(sound_here);
    }
    assert forall|i: int| 0 <= i < y.len() implies !((#[trigger] y[i]).kind is OneRtt) by {
        assert(rx_pkts(v.h3s.conn)[i] == x[i].p);
    }
}

proof fn lemma_not_yet(old: SpecQuicServer, s1: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(old, s1, d),
        !installed(s1.log, Level::OneRtt),
    ensures
        !installed(old.log, Level::OneRtt),
{
    assert(log_ext(old.log, s1.log)) by {
        reveal(rx_logged);
        reveal(rx_ext);
    }
    reveal(log_ext);
    reveal(installed);
    if installed(old.log, Level::OneRtt) {
        let i = choose|i: int| #[trigger] installs(old.log, i, Level::OneRtt);
        assert(installs(s1.log, i, Level::OneRtt));
    }
}

/// Past the limit by the second pass, the connection would not be open.
#[verifier::spinoff_prover]
proof fn lemma_within_two(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        mids(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !old.h3s.conn.v_live(PacketKind::OneRtt) && s2.h3s.conn.v_live(PacketKind::OneRtt),
        s2.h3s.conn.v_phase_spec() is Open,
        s3c.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Open,
        kept_of(old),
        keyed(new),
        qs_keys_discarded(s2),
        s2.keys.len() == 3,
        !rx_over(s2.kp, s2.failed_lh),
    ensures
        !past_limit(s2, d, now),
{
    hide(rx_of_kp);
    reveal(mids);
    lemma_keys_left(s2, d, now);
    if rfc_header(d, LOCAL_CID_LEN as nat) is None {
        lemma_no_header(s2, d, now);
        return;
    }
    assert(past_limit(s2, d, now) == rx_over(s2b.kp, s2b.failed_lh)) by {
        reveal(quic::api_spec::p4d_pipe::h3s_step_refeed_kp);
    }
    lemma_worn_received(old, s1, d, path, now, r.conn);
    lemma_fails_glue(s1, s2);
    lemma_fails_refed(s2, s2b, d, path, now, r.refeed);
    assert(kept_of(s2b)) by {
        reveal(worn_on);
        reveal(fails_on);
    }
    lemma_fails_glue(s2b, s3);
    lemma_fails_glue(s3c, new);
    assert(fails_on(s3, new)) by {
        reveal(fails_on);
        assert(s3c.kp == s3.kp && s3c.log == s3.log && s3c.failed_lh == s3.failed_lh);
    }
    if rx_over(s2b.kp, s2b.failed_lh) {
        lemma_limit_ends(s2b, s3, s3c, new, now);
    }
}

/// `sound_here`, for the reader of a datagram.
pub proof fn lemma_sound_ready(v: SpecQuicServer)
    requires
        sound_here(v),
        v.h3s.conn.v_phase_spec() is Open,
    ensures
        opens_ready(v) && qs_keys_discarded(v) && keys_given(v),
{
    reveal(sound_here);
    lemma_opens_ready(v);
}

} // verus!
