//! `rest_ok` (api_spec/qs_rest.rs) over a connection's life: `accept` starts it (`lemma_accept_rest`) and every `QuicServerApi`
//! step carries it (`lemma_rest_step`). The IDs a connection names itself by only grow, so what came to it once came to it still.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_gen::*;
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_rest::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::*;
use crate::api_spec::qs_view::*;
use crate::cids::drew;
use crate::glue::TlsCall;
use crate::keys_run::*;
use h3::message::SpecResponse;
use quic::aead::SpecKeyPair;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_odcid_spec;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::p4d::*;
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::walk_gen::rx_below;
use quic::conn::{conn_cids_by, issued_from};
use quic::datagram::{PathId, SpecPlain};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::CidUpdate;
use quic::tp::TransportParams;
use tls::flight::Level;

verus! {

/// `b` names itself by every ID that `a` did, and has the client's first ones.
pub open spec fn ids_grown(a: SpecConn, b: SpecConn) -> bool {
    &&& b.hs.ids == a.hs.ids
    &&& a.cids.issued_g.len() <= b.cids.issued_g.len()
    &&& forall|i: int| 0 <= i < a.cids.issued_g.len() ==> #[trigger] b.cids.issued_g[i] == a.cids.issued_g[i]
}

proof fn lemma_grown_by(a: SpecConn, b: SpecConn, ks: Seq<Seq<u8>>)
    requires
        conn_cids_by(a, b, ks),
    ensures
        ids_grown(a, b),
{
}

proof fn lemma_ids_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        ids_grown(a, b),
        ids_grown(b, c),
    ensures
        ids_grown(a, c),
{
    assert forall|i: int| 0 <= i < a.cids.issued_g.len() implies #[trigger] c.cids.issued_g[i] == a.cids.issued_g[i] by {
        assert(b.cids.issued_g[i] == a.cids.issued_g[i]);
    }
}

/// What came to a connection came to it still.
proof fn lemma_came_grown(a: SpecConn, b: SpecConn, d: Seq<u8>, p: SpecPlain)
    requires
        ids_grown(a, b),
        came_to(a, d, p),
    ensures
        came_to(b, d, p),
{
    lemma_unfold_v_odcid_spec(a);
    lemma_unfold_v_odcid_spec(b);
    if a.cids.issued_g.contains(p.dcid) {
        let i = choose|i: int| 0 <= i < a.cids.issued_g.len() && a.cids.issued_g[i] == p.dcid;
        assert(b.cids.issued_g[i] == p.dcid);
    }
}

proof fn lemma_all_grown(a: SpecConn, b: SpecConn, log: Seq<TlsCall>)
    requires
        ids_grown(a, b),
        all_came(a, log),
    ensures
        all_came(b, log),
{
    reveal(all_came);
    assert forall|i: int| 0 <= i < log.len() implies (pkt_of(#[trigger] log[i]) matches Some((d, _, p)) ==> came_to(b, d, p)) by {
        if let Some((d, _, p)) = pkt_of(log[i]) {
            lemma_came_grown(a, b, d, p);
        }
    }
}

/// Before the 1-RTT keys were installed no 1-RTT packet was taken.
#[verifier::spinoff_prover]
proof fn lemma_none_yet(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
        acts_ok(cfg, tp, b),
        !installed(a, Level::OneRtt),
    ensures
        forall|i: int| 0 <= i < a.len() ==> app_got(#[trigger] a[i]) is None,
{
    reveal(log_ext);
    reveal(acts_ok);
    assert forall|i: int| 0 <= i < a.len() implies app_got(#[trigger] a[i]) is None by {
        assert(b[i] == a[i]);
        if let TlsCall::Got { d, off, gen, seen, p } = a[i] {
            if p.kind is OneRtt {
                let c = b.take(i);
                assert(may_follow(cfg, tp, c, b[i]));
                reveal(got_ok);
                reveal(may_take);
                let j = choose|j: int| #[trigger] installs(c, j, Level::OneRtt);
                assert(installs(a, j, Level::OneRtt)) by {
                    assert(c[j] == b[j] && a[j] == b[j]);
                }
                reveal(installed);
            }
        }
    }
}

/// TLS's calls enter no packet, and keep the key phase, forget it, or start it.
proof fn lemma_rest_glue(cf: SpecConn, a: SpecQuicServer, b: SpecQuicServer)
    requires
        rest_of(cf, a.kp, a.log),
        qs_kp_glue(a, b),
    ensures
        rest_of(cf, b.kp, b.log),
{
    reveal(no_rx);
    reveal(log_ext);
    let (l, m) = (a.log, b.log);
    assert forall|i: int| 0 <= i < m.len() implies (i < l.len() && m[i] == l[i]) || pkt_of(#[trigger] m[i]) is None && app_got(m[i]) is None by {
        if i < l.len() {
            assert(m[i] == l[i]);
        }
    }
    assert(all_came(cf, m)) by {
        reveal(all_came);
    }
    assert(all_rise(m)) by {
        reveal(all_rise);
        assert forall|i: int, j: int| 0 <= i < j < m.len() implies rises(#[trigger] m[i], #[trigger] m[j]) by {
            if j < l.len() {
                assert(rises(l[i], l[j]));
            }
        }
    }
    if a.kp is None && b.kp is Some {
        lemma_none_yet(b.tls.cfg, b.tls.tp, l, m);
    }
    assert(all_in(b.kp, m)) by {
        reveal(all_in);
    }
}

/// `lemma_rest_glue`'s last conjunct alone: the 1-RTT packets taken are in the key phase's record.
pub proof fn lemma_in_glue(a: SpecQuicServer, b: SpecQuicServer)
    requires
        all_in(a.kp, a.log),
        qs_kp_glue(a, b),
    ensures
        all_in(b.kp, b.log),
{
    reveal(no_rx);
    reveal(log_ext);
    reveal(all_in);
    let (l, m) = (a.log, b.log);
    assert forall|i: int| 0 <= i < m.len() implies (i < l.len() && m[i] == l[i]) || app_got(#[trigger] m[i]) is None by {
        if i < l.len() {
            assert(m[i] == l[i]);
        }
    }
    if a.kp is None && b.kp is Some {
        lemma_none_yet(b.tls.cfg, b.tls.tp, l, m);
    }
}

/// ... and after a datagram's packets.
pub proof fn lemma_in_rx(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        all_in(o.kp, o.log),
        rx_logged(o, n, d),
        kp_grown(o.kp, n.kp),
        o.kp is None ==> n.kp is None,
    ensures
        all_in(n.kp, n.log),
{
    crate::qsg::logrx::lemma_rx_ext(o, n, d);
    reveal(rx_logged);
    reveal(rest_logged);
    reveal(log_ext);
    let (l, m, c) = (o.log, n.log, n.h3s.conn);
    let gn = choose|gn: nat| #[trigger] rest_new(o.kp, n.kp, c, gn, l, m);
    reveal(all_in);
    if let (Some(x), Some(y)) = (o.kp, n.kp) {
        assert forall|i: int| 0 <= i < m.len() implies (app_got(#[trigger] m[i]) matches Some(z) ==> y.rx.contains(z)) by {
            if i < l.len() {
                assert(m[i] == l[i]);
                if let Some(z) = app_got(l[i]) {
                    lemma_prefix_has(x.rx, y.rx, z);
                }
            } else {
                assert(rest_entry(o.kp, n.kp, c, gn, m[i]));
            }
        }
    }
}

/// A datagram's packets.
proof fn lemma_rest_rx(cf: SpecConn, o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        rest_of(cf, o.kp, o.log),
        rx_logged(o, n, d),
        kp_grown(o.kp, n.kp),
        ids_grown(n.h3s.conn, cf),
        o.kp is None ==> n.kp is None,
    ensures
        rest_of(cf, n.kp, n.log),
{
    crate::qsg::logrx::lemma_rx_ext(o, n, d);
    reveal(rx_logged);
    reveal(rest_logged);
    reveal(log_ext);
    let (l, m, c) = (o.log, n.log, n.h3s.conn);
    let gn = choose|gn: nat| #[trigger] rest_new(o.kp, n.kp, c, gn, l, m);
    assert forall|i: int| 0 <= i < m.len() implies (i < l.len() && m[i] == l[i]) || i >= l.len() && rest_entry(o.kp, n.kp, c, gn, #[trigger] m[i]) by {
        if i < l.len() {
            assert(m[i] == l[i]);
        }
    }
    assert(all_came(cf, m)) by {
        reveal(all_came);
        assert forall|i: int| 0 <= i < m.len() implies (pkt_of(#[trigger] m[i]) matches Some((x, _, p)) ==> came_to(cf, x, p)) by {
            if i >= l.len() {
                if let Some((x, _, p)) = pkt_of(m[i]) {
                    lemma_came_grown(c, cf, x, p);
                }
            }
        }
    }
    assert(all_rise(m)) by {
        reveal(all_rise);
        assert forall|i: int, j: int| 0 <= i < j < m.len() implies rises(#[trigger] m[i], #[trigger] m[j]) by {
            if j < l.len() {
                assert(rises(l[i], l[j]));
            } else if i < l.len() {
                lemma_rise_new(o.kp, n.kp, c, gn, l, i, m[j]);
            }
        }
    }
    assert(all_in(n.kp, m)) by {
        reveal(all_in);
        if let (Some(x), Some(y)) = (o.kp, n.kp) {
            assert forall|i: int| 0 <= i < m.len() implies (app_got(#[trigger] m[i]) matches Some(z) ==> y.rx.contains(z)) by {
                if i < l.len() {
                    if let Some(z) = app_got(l[i]) {
                        lemma_prefix_has(x.rx, y.rx, z);
                    }
                }
            }
        }
    }
}

proof fn lemma_prefix_has(a: Seq<(u64, nat)>, b: Seq<(u64, nat)>, z: (u64, nat))
    requires
        a.is_prefix_of(b),
        a.contains(z),
    ensures
        b.contains(z),
{
    let i = choose|i: int| 0 <= i < a.len() && a[i] == z;
    assert(b[i] == a[i]);
}

/// A new packet against one the log took before.
proof fn lemma_rise_new(o: Option<SpecKeyPhase>, n: Option<SpecKeyPhase>, c: SpecConn, gn: nat, l: Seq<TlsCall>, i: int, e: TlsCall)
    requires
        all_in(o, l),
        0 <= i < l.len(),
        rest_entry(o, n, c, gn, e),
    ensures
        rises(l[i], e),
{
    reveal(all_in);
    if let Some((q, g0)) = app_got(l[i]) {
        if let Some((_, _, p)) = pkt_of(e) {
            if p.kind is OneRtt {
                let rx = o->Some_0.rx;
                assert(rx.contains((q, g0)));
                let j = choose|j: int| 0 <= j < rx.len() && rx[j] == (q, g0);
                assert(rx[j].1 == g0);
            }
        }
    }
}

/// A call that logs nothing: the key phase's record grew, or went.
proof fn lemma_rest_quiet(a: SpecQuicServer, b: SpecQuicServer)
    requires
        rest_ok(a),
        kp_installed(a),
        key_carried(a, b),
        b.log == a.log,
        ids_grown(a.h3s.conn, b.h3s.conn),
    ensures
        rest_ok(b),
{
    lemma_all_grown(a.h3s.conn, b.h3s.conn, a.log);
    reveal(all_in);
    if let (Some(x), Some(y)) = (a.kp, b.kp) {
        assert forall|i: int| 0 <= i < a.log.len() implies (app_got(#[trigger] a.log[i]) matches Some(z) ==> y.rx.contains(z)) by {
            if let Some(z) = app_got(a.log[i]) {
                lemma_prefix_has(x.rx, y.rx, z);
            }
        }
    }
}

/// What a step keeps: what the log says of its packets.
pub open spec fn rest_carried(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    kp_installed(a) && rest_ok(a) && named_ok(a) ==> rest_ok(b) && named_ok(b)
}

/// The pipeline's half of `receive`, and of a refeed: the key phase only gains the packets opened.
proof fn lemma_refeed_kp(s2: SpecQuicServer, s2b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rr: Seq<u8>)
    requires
        h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, rr, s2b.h3s, s2b.kp, s2b.failed_lh),
    ensures
        kp_grown(s2.kp, s2b.kp),
        s2.kp is None ==> s2b.kp is None,
{
    lemma_refeed_later(s2, s2b, d, path, now, rr);
}

/// `tail_mid`, and what the refeed logged.
spec fn rest_tail(refed: bool, d: Seq<u8>, path: PathId, now: u64, rr: Seq<u8>, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer, new: SpecQuicServer) -> bool {
    &&& tail_mid(refed, d, path, now, rr, s2, s2b, s3, s3c, new)
    &&& refed ==> rx_logged(s2, s2b, d) && ids_grown(s2b.h3s.conn, new.h3s.conn)
}

proof fn lemma_rest_tail(refed: bool, d: Seq<u8>, path: PathId, now: u64, rr: Seq<u8>, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer, new: SpecQuicServer)
    requires
        rest_of(new.h3s.conn, s2.kp, s2.log),
        rest_tail(refed, d, path, now, rr, s2, s2b, s3, s3c, new),
    ensures
        rest_ok(new),
{
    let cf = new.h3s.conn;
    if refed {
        lemma_refeed_kp(s2, s2b, d, path, now, rr);
        lemma_rest_rx(cf, s2, s2b, d);
        lemma_rest_glue(cf, s2b, s3);
    }
    lemma_rest_glue(cf, s3c, new);
}

/// What `receive` logged: the datagram's packets, and once more those of the refeed.
proof fn lemma_receive_logged(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        rx_logged(old, s1, d),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) ==> rx_logged(s2, s2b, d),
{
}

proof fn lemma_pump_logged(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c),
        pump_refeeds(old, s2),
    ensures
        rx_logged(s2, s2b, old.stash->Some_0.0),
        conn_cids_by(s2b.h3s.conn, s3c.h3s.conn, qs_rand_cids(r)),
        conn_cids_by(s3c.h3s.conn, new.h3s.conn, qs_rand_cids(r)),
{
}

/// `receive`'s pipeline.
proof fn lemma_receive_open(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        rx_logged(old, s1, d),
        kp_grown(old.kp, s1.kp),
        old.kp is None ==> s1.kp is None,
        qs_kp_glue(s1, s2),
{
    lemma_receive_front(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_receive_logged(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

/// What follows it.
proof fn lemma_receive_tail(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) ==> ids_grown(s2b.h3s.conn, new.h3s.conn),
    ensures
        rest_tail(!old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt), d, path, now, r.refeed, s2, s2b,
            s3, s3c, new),
{
    lemma_receive_back(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_receive_logged(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

/// The client's first IDs and ours, over a call that drew `ks`.
proof fn lemma_drew_grown(a: SpecQuicServer, b: SpecQuicServer, ks: Seq<Seq<u8>>)
    requires
        drew(a, b, ks),
    ensures
        ids_grown(a.h3s.conn, b.h3s.conn),
{
}

/// `receive`: the pipeline, TLS's step, the refeed, `settle`, by its steps.
#[verifier::spinoff_prover]
proof fn lemma_receive_through(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        rest_of(new.h3s.conn, old.kp, old.log),
        ids_grown(s1.h3s.conn, new.h3s.conn),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) ==> ids_grown(s2b.h3s.conn, new.h3s.conn),
    ensures
        rest_ok(new),
{
    let cf = new.h3s.conn;
    let refed = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt);
    lemma_receive_open(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_receive_tail(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_rest_rx(cf, old, s1, d);
    lemma_rest_glue(cf, s1, s2);
    lemma_rest_tail(refed, d, path, now, r.refeed, s2, s2b, s3, s3c, new);
}

#[verifier::spinoff_prover]
proof fn lemma_receive_rest(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        rest_ok(old),
    ensures
        rest_ok(new),
{
    crate::cids::lemma_issues_receive(old, d, path, now, r, new, ev);
    lemma_drew_grown(old, new, qs_rand_cids(r));
    lemma_rest_to(old.h3s.conn, new.h3s.conn, old.kp, old.log);
    let (s1, s2, s2b, s3, s3c) = crate::cids::lemma_receive_ids(old, d, path, now, r, new, ev);
    lemma_grown_by(s1.h3s.conn, new.h3s.conn, qs_rand_cids(r));
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_grown_by(s2b.h3s.conn, new.h3s.conn, qs_rand_cids(r));
    }
    lemma_receive_through(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

proof fn lemma_rest_to(a: SpecConn, b: SpecConn, kp: Option<SpecKeyPhase>, log: Seq<TlsCall>)
    requires
        rest_of(a, kp, log),
        ids_grown(a, b),
    ensures
        rest_of(b, kp, log),
{
    lemma_all_grown(a, b, log);
}

/// `pump_backlog`'s steps: up to TLS's, then the tail.
#[verifier::spinoff_prover]
proof fn lemma_pump_parts(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    -> (s: (SpecQuicServer, bool, SpecQuicServer, SpecQuicServer, SpecQuicServer))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        ids_grown(old.h3s.conn, new.h3s.conn),
        qs_kp_glue(old, s.0),
        rest_tail(s.1, old.stash->Some_0.0, old.stash->Some_0.1, now, r.refeed, s.0, s.2, s.3, s.4, new),
{
    let (s2, s2b, s3, s3c) = lemma_pump_find(old, now, r, new, ev, p);
    lemma_grown_by(old.h3s.conn, new.h3s.conn, qs_rand_cids(r));
    lemma_pump_tail(old, now, r, new, s2, s2b, s3, s3c);
    if pump_refeeds(old, s2) {
        lemma_pump_logged(old, now, r, new, s2, s2b, s3, s3c);
        lemma_grown_by(s2b.h3s.conn, s3c.h3s.conn, qs_rand_cids(r));
        lemma_grown_by(s3c.h3s.conn, new.h3s.conn, qs_rand_cids(r));
        lemma_ids_trans(s2b.h3s.conn, s3c.h3s.conn, new.h3s.conn);
    }
    (s2, pump_refeeds(old, s2), s2b, s3, s3c)
}

proof fn lemma_pump_find(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    -> (s: (SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        pump_mid_kp(old, now, r, new, s.0, s.1, s.2, s.3),
        conn_cids_by(old.h3s.conn, new.h3s.conn, qs_rand_cids(r)),
{
    reveal(pump_step);
    choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer| #[trigger]
        pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c)
}

/// `pump_backlog`: only the stash's refeed enters packets.
proof fn lemma_pump_rest(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
        rest_ok(old),
    ensures
        rest_ok(new),
{
    let (s2, refed, s2b, s3, s3c) = lemma_pump_parts(old, now, r, new, ev, p);
    lemma_rest_to(old.h3s.conn, new.h3s.conn, old.kp, old.log);
    lemma_rest_glue(new.h3s.conn, old, s2);
    lemma_rest_tail(refed, old.stash->Some_0.0, old.stash->Some_0.1, now, r.refeed, s2, s2b, s3, s3c, new);
}

/// `accept`: the client's first datagram.
pub proof fn lemma_accept_rest(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        rest_ok(new),
        named_ok(new),
{
    crate::cids::lemma_accept_state(d, path, now, r, tp, new, ev);
    let (s1, s2) = crate::cids::lemma_accept_ids(d, path, now, r, tp, new, ev);
    let cf = new.h3s.conn;
    lemma_grown_by(s1.h3s.conn, cf, qs_rand_cids(r));
    lemma_born_rest(cf, s1, d);
    lemma_rest_glue(cf, s1, s2);
    lemma_rest_glue(cf, s2, new);
    lemma_born_first(s1, d);
    reveal(log_ext);
    let a = seq![TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 }];
    assert(a[0] == TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 });
    assert(s1.log[0] == a[0]);
    assert(s2.log[0] == s1.log[0] && new.log[0] == s2.log[0]);
}

proof fn lemma_born_rest(cf: SpecConn, s1: SpecQuicServer, d: Seq<u8>)
    requires
        born_logged(s1, d),
        s1.kp is None,
        ids_grown(s1.h3s.conn, cf),
    ensures
        rest_of(cf, s1.kp, s1.log),
{
    let a = seq![TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 }];
    let (c, m) = (s1.h3s.conn, s1.log);
    lemma_born_first(s1, d);
    lemma_born_entries(cf, c, a, m);
    assert(all_came(cf, m)) by {
        reveal(all_came);
    }
    assert(all_rise(m)) by {
        reveal(all_rise);
    }
    assert(all_in(s1.kp, m)) by {
        reveal(all_in);
    }
}

proof fn lemma_born_first(s1: SpecQuicServer, d: Seq<u8>)
    requires
        born_logged(s1, d),
    ensures
        log_ext(seq![TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 }], s1.log),
        rest_logged(None, None, s1.h3s.conn, seq![TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 }], s1.log),
{
    reveal(born_logged);
    reveal(rx_ext);
}

proof fn lemma_born_entries(cf: SpecConn, c: SpecConn, a: Seq<TlsCall>, m: Seq<TlsCall>)
    requires
        a.len() == 1,
        a[0] is Born,
        log_ext(a, m),
        rest_logged(None, None, c, a, m),
        ids_grown(c, cf),
    ensures
        forall|i: int| 0 <= i < m.len() ==> app_got(#[trigger] m[i]) is None,
        forall|i: int| 0 <= i < m.len() ==> (pkt_of(#[trigger] m[i]) matches Some((x, _, p)) ==> came_to(cf, x, p)),
{
    reveal(log_ext);
    reveal(rest_logged);
    let gn = choose|gn: nat| #[trigger] rest_new(None, None, c, gn, a, m);
    assert(m[0] == a[0]);
    assert forall|i: int| 0 <= i < m.len() implies app_got(#[trigger] m[i]) is None && (pkt_of(m[i]) matches Some((x, _, p)) ==> came_to(cf, x, p)) by {
        if i == 0 {
        } else {
            assert(rest_entry(None, None, c, gn, m[i]));
            lemma_born_entry(cf, c, gn, m[i]);
        }
    }
}

proof fn lemma_born_entry(cf: SpecConn, c: SpecConn, gn: nat, e: TlsCall)
    requires
        rest_entry(None, None, c, gn, e),
        ids_grown(c, cf),
    ensures
        app_got(e) is None,
        pkt_of(e) matches Some((x, _, p)) ==> came_to(cf, x, p),
{
    if let Some((x, _, p)) = pkt_of(e) {
        lemma_came_grown(c, cf, x, p);
    }
}

/// The first entry stays, and so do the first IDs.
proof fn lemma_named(a: SpecQuicServer, b: SpecQuicServer, ks: Seq<Seq<u8>>)
    requires
        drew(a, b, ks),
        key_carried(a, b),
        kp_installed(a),
        named_ok(a),
    ensures
        named_ok(b),
{
    reveal(log_ext);
    lemma_unfold_v_odcid_spec(a.h3s.conn);
    lemma_unfold_v_odcid_spec(b.h3s.conn);
    assert(b.log[0] == a.log[0]);
}

/// `lemma_rest_quiet` of a call that issued IDs by `ks` only.
proof fn lemma_drew_rest(a: SpecQuicServer, b: SpecQuicServer, ks: Seq<Seq<u8>>)
    requires
        drew(a, b, ks),
        key_carried(a, b),
        b.log == a.log,
    ensures
        rest_carried(a, b),
{
    if kp_installed(a) && rest_ok(a) && named_ok(a) {
        lemma_rest_quiet(a, b);
        lemma_named(a, b, ks);
    }
}

proof fn lemma_pump_drew(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        drew(old, new, qs_rand_cids(r)),
{
    reveal(pump_step);
    crate::cids::lemma_issues_of(old, new, qs_rand_cids(r), qs_rand_cids(r));
}

/// Every `QuicServerApi` step carries it.
#[verifier::spinoff_prover]
pub proof fn lemma_rest_step(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev) ==> rest_carried(old, new),
        forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) ==> rest_carried(old, new),
        forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p) ==> rest_carried(old, new),
        forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) ==> rest_carried(old, new),
        forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) ==> rest_carried(old, new),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> rest_carried(old, new),
        qs_retire_step(old, new) ==> rest_carried(old, new),
        crate::api::qs_count_step(old, new) ==> rest_carried(old, new),
        forall|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) ==> rest_carried(old, new),
        forall|now: u64| #[trigger] qs_end_step(old, new, now) ==> rest_carried(old, new),
        crate::api::qs_count_step(old, new) ==> rest_carried(old, new),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> rest_carried(old, new),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> rest_carried(old, new),
{
    lemma_key_step(old, new);
    let none = Seq::<Seq<u8>>::empty();
    if crate::api::qs_count_step(old, new) {
        crate::cids::lemma_issues_count(old, new);
        assert(new.log == old.log);
        lemma_drew_rest(old, new, none);
    }
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
        receive_step(old, d, path, now, r, new, ev) implies rest_carried(old, new) by {
        if rest_ok(old) && kp_installed(old) && named_ok(old) {
            lemma_receive_rest(old, d, path, now, r, new, ev);
            crate::cids::lemma_issues_receive(old, d, path, now, r, new, ev);
            lemma_named(old, new, qs_rand_cids(r));
        }
    }
    assert forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) implies rest_carried(old, new) by {
        crate::cids::lemma_issues_timeout(old, now, rand, new, ev);
        assert(new.log == old.log) by {
            reveal(timeout_step);
        }
        lemma_drew_rest(old, new, quic::conn::rand_cids(rand));
    }
    assert forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
        pump_step(old, now, r, new, ev, p) implies rest_carried(old, new) by {
        if rest_ok(old) && kp_installed(old) && named_ok(old) {
            lemma_pump_rest(old, now, r, new, ev, p);
            lemma_pump_drew(old, now, r, new, ev, p);
            lemma_named(old, new, qs_rand_cids(r));
        }
    }
    assert forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) implies rest_carried(old, new) by {
        crate::cids::lemma_issues_reset(old, d, now, new, ev);
        assert(new.log == old.log) by {
            reveal(qs_reset_step);
        }
        lemma_drew_rest(old, new, none);
    }
    assert forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) implies rest_carried(old, new) by {
        crate::cids::lemma_issues_transmit(old, now, new, p, o);
        lemma_tx_kept(old, now, new, p, o);
        lemma_drew_rest(old, new, none);
    }
    assert forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) implies rest_carried(old, new) by {
        assert(drew(old, new, none)) by {
            reveal(drew);
        }
        lemma_drew_rest(old, new, none);
    }
    if qs_retire_step(old, new) {
        crate::cids::lemma_issues_retire(old, new);
        lemma_drew_rest(old, new, none);
    }
    if crate::api::qs_count_step(old, new) {
        crate::cids::lemma_issues_count(old, new);
        lemma_drew_rest(old, new, none);
    }
    assert forall|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) implies rest_carried(old, new) by {
        crate::cids::lemma_issues_goaway(old, new, ev);
        lemma_drew_rest(old, new, none);
    }
    assert forall|now: u64| #[trigger] qs_end_step(old, new, now) implies rest_carried(old, new) by {
        crate::cids::lemma_issues_end(old, new, now);
        lemma_drew_rest(old, new, none);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies rest_carried(old, new) by {
        crate::cids::lemma_issues_respond(old, id, resp, fin, new, e, x);
        assert(new.log == old.log) by {
            reveal(respond_step);
        }
        lemma_drew_rest(old, new, none);
    }
    assert forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x) implies rest_carried(old, new) by {
        crate::cids::lemma_issues_body(old, id, data, fin, new, e, x);
        assert(new.log == old.log) by {
            reveal(send_body_step);
        }
        lemma_drew_rest(old, new, none);
    }
    if crate::api::qs_count_step(old, new) {
        crate::cids::lemma_issues_count(old, new);
        lemma_drew_rest(old, new, Seq::empty());
    }
}

} // verus!
