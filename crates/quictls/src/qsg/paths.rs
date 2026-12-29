//! N7 (rulings COORD-R3, COORD-R3b): `qs_paths` across the glue's steps. Every step keeps the connection's paths
//! (`conn_paths_kept`) and the stash, but the stash's refeed, which holds at most the stash's path more and empties
//! the stash, so `qs_paths` never grows outside `receive` and `accept`. And none is ever lost: the stash's path is one of
//! the connection's (`stash_on_path`), which forgets none.
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use super::receive::refeed_post;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use super::pump::{crypto_post, drain_post, refeed_post2, step_post};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_view::*;
#[allow(unused_imports)]
use crate::api_spec::qs_view::SpecRand;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_paths::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::{h3s_step_pump};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::{conn_step_on_datagram, conn_step_on_reset_candidate, conn_step_on_timeout};
use quic::datagram::PathId;
use tls::flight::Level;
#[allow(unused_imports)]
use crate::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::{h3s_step_on_timeout, h3s_step_send_body, h3s_step_send_response,
    h3s_step_transmit};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::{accept_datagram_step, pipe_mid};
#[allow(unused_imports)]
use quic::api_spec::h3s_view::SpecH3Server;
#[allow(unused_imports)]
use quic::aead::SpecKeyPair;
#[allow(unused_imports)]
use quic::tp::TransportParams;
#[allow(unused_imports)]
use quic::route::CidUpdate;
#[allow(unused_imports)]
use quic::datagram::SpecOutDatagram;
#[allow(unused_imports)]
use quic::h3_server_api::SendError;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use h3::message::SpecResponse;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{lemma_passes_keep, open_next_kp, pass_at, passes, PassCx};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::rfc_unprotect_kp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::pass_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::accept_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::accept_failed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_pass;
#[cfg(verus_keep_ghost)]
use crate::cids::{accept_rx, lemma_accept_by};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::SpecKeyPhase;

#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_begun::{lemma_begun_datagram, lemma_begun_grew, lemma_begun_pass, slot_begun};

verus! {

pub proof fn lemma_kept_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        conn_paths_kept(a, b),
        conn_paths_kept(b, c),
    ensures
        conn_paths_kept(a, c),
{
    assert forall|q: PathId| #[trigger] c.paths.paths.has(q) == a.paths.paths.has(q) by {
        assert(b.paths.paths.has(q) == a.paths.paths.has(q));
    }
    assert forall|q: PathId| #[trigger] c.paths.paths.chals(q) == a.paths.paths.chals(q) by {
        assert(b.paths.paths.chals(q) == a.paths.paths.chals(q));
    }
}

/// `qs_paths` of a step that kept the connection's paths and the stash.
pub proof fn lemma_qs_paths_same(o: SpecQuicServer, n: SpecQuicServer)
    requires
        forall|q: PathId| #[trigger] n.h3s.conn.paths.paths.has(q) == o.h3s.conn.paths.paths.has(q),
        n.stash == o.stash,
    ensures
        qs_paths_same(o, n),
{
    lemma_conn_paths(o.h3s.conn);
    lemma_conn_paths(n.h3s.conn);
    assert(conn_paths(n.v_conn_spec()) =~= conn_paths(o.v_conn_spec()));
}

/// `qs_paths` of the stash's refeed: at most the stash's path more, and the stash emptied.
pub proof fn lemma_qs_paths_refeed(o: SpecQuicServer, n: SpecQuicServer, p: PathId)
    requires
        o.stash is Some,
        o.stash->Some_0.1 == p,
        n.stash is None,
        forall|q: PathId| #[trigger] n.h3s.conn.paths.paths.has(q) ==> o.h3s.conn.paths.paths.has(q) || q == p,
    ensures
        qs_paths(n).subset_of(qs_paths(o)),
{
    lemma_conn_paths(o.h3s.conn);
    lemma_conn_paths(n.h3s.conn);
    assert forall|q: PathId| #[trigger] qs_paths(n).contains(q) implies qs_paths(o).contains(q) by {
        assert(conn_paths(n.v_conn_spec()).contains(q));
        if q == p {
            assert(set![p].contains(q));
        } else {
            assert(conn_paths(o.v_conn_spec()).contains(q));
        }
    }
}

/// `qs_paths` of a step that only took the stash away.
pub proof fn lemma_qs_paths_unstash(o: SpecQuicServer, n: SpecQuicServer)
    requires
        n.h3s.conn == o.h3s.conn,
        n.stash is None || n.stash == o.stash,
    ensures
        qs_paths(n).subset_of(qs_paths(o)),
{
}

/// `refeed`'s pipeline pass holds at most the refed datagram's path more; its 1-RTT feed keeps the paths.
pub proof fn lemma_refeed_paths(v0: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64,
    r: SpecRand, max: nat, s2b: SpecQuicServer)
    requires
        refeed_post(v0, v, d, path, now, r, max, s2b),
    ensures
        forall|q: PathId| #[trigger] v.h3s.conn.paths.paths.has(q) ==> v0.h3s.conn.paths.paths.has(q) || q == path,
{
    reveal(refeed_post);
    reveal(h3s_step_refeed_kp);
    let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(s2b, v, Level::OneRtt, now, r, true, max, ok, w, wb);
    assert(v_fed_kept(v.h3s.conn, s2b.h3s.conn));
}

/// `settle` keeps the connection's paths and the stash: h3's pump, then at most `crypto_drop`.
pub proof fn lemma_settle_paths(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<quic::h3s_event::AppEvent>,
    a1: Seq<quic::h3s_event::AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        conn_paths_kept(o.h3s.conn, n.h3s.conn),
        n.stash == o.stash,
{
    reveal(h3s_step_pump);
    let m = choose|m: quic::api_spec::h3s_view::SpecH3Server| #[trigger] h3s_step_pump(o.h3s, m, a0, a1)
        && quic::h3_server_api::h3s_start_ok(o.h3s, m) && (n.h3s == m || !(m.conn.v_phase_spec() is Open)
        && quic::api::conn::conn_step_crypto_drop(m.conn, n.h3s.conn) && quic::api_spec::h3s_compose::h3s_conn_only(
        m, n.h3s));
    if n.h3s != m {
        assert(n.h3s.conn.paths == m.conn.paths);
    }
    lemma_kept_trans(o.h3s.conn, m.conn, n.h3s.conn);
}

/// `pump_backlog`'s steps (drain, `backlog_step`, the CRYPTO feed, the refeed, `settle`): only the refeed moves
/// `qs_paths`, and never outside it.
#[verifier::spinoff_prover]
pub proof fn lemma_pump_paths(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer,
    v3: SpecQuicServer, v4: SpecQuicServer, drained: bool, refed: bool, ev: Seq<quic::h3s_event::AppEvent>)
    requires
        drain_post(v0, va, drained),
        step_post(va, v1),
        crypto_post(v1, v2),
        refeed_post2(v2, v3, refed),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        conn_paths_kept(v0.h3s.conn, v2.h3s.conn),
        conn_paths_kept(v3.h3s.conn, v4.h3s.conn),
        qs_paths(v4).subset_of(qs_paths(v0)),
{
    reveal(drain_post);
    reveal(step_post);
    reveal(crypto_post);
    reveal(refeed_post2);
    assert(va.h3s.conn == v0.h3s.conn && va.stash == v0.stash);
    lemma_qs_paths_same(v0, va);
    assert(v1.h3s.conn.paths == va.h3s.conn.paths);
    lemma_qs_paths_same(va, v1);
    lemma_qs_paths_same(v1, v2);
    lemma_kept_trans(v0.h3s.conn, v1.h3s.conn, v2.h3s.conn);
    lemma_settle_paths(v3, v4, Seq::empty(), ev);
    lemma_qs_paths_same(v3, v4);
}


// N7's clauses (`shell::units_g::needs::QsNeeds::lemma_paths`), one per `QuicServerApi` relation the shell drives.

/// `accept`: the client Initial's path only.
pub proof fn lemma_paths_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams,
    q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        qs_paths(q) == set![path],
        stash_on_path(q),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] crate::api_spec::qs_kp::accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(crate::api_spec::qs_kp::accept_mid_kp);
    let x = lemma_accept_by(d, path, now, r.conn, tp, k, c);
    let c0 = x.c0;
    reveal(accept_datagram_step);
    lemma_passes_within(c0, accept_cx(d, path, now, r.conn, k, x.nn), x.m, accept_rx(d, k).end, None, accept_failed(d, k), c, x.kp, x.f);
    assert(v_fed_kept(s2.h3s.conn, s1.h3s.conn));
    lemma_settle_paths(s2, q, Seq::empty(), ev);
    lemma_conn_paths(q.h3s.conn);
    assert forall|x: PathId| #[trigger] qs_paths(q).contains(x) implies set![path].contains(x) by {
        assert(conn_paths(q.v_conn_spec()).contains(x));
        assert(s2.h3s.conn.paths.paths.has(x));
        assert(c.paths.paths.has(x));
        assert(c0.paths.paths.has(x) || x == path);
    }
    assert(conn_paths(q.v_conn_spec()).contains(path)) by {
        assert(c0.paths.paths.has(path));
        assert(c.paths.paths.has(path));
        assert(s1.h3s.conn.paths.paths.has(path));
        assert(s2.h3s.conn.paths.paths.has(path));
        assert(q.h3s.conn.paths.paths.has(path));
    }
    assert(qs_paths(q) =~= set![path]);
    assert(conn_paths(q.v_conn_spec()) =~= set![path]);
}

/// The passes over the packets behind the first in error add no path but the datagram's.
proof fn lemma_passes_within(o: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        conn_paths_within(o, m, w.path),
    ensures
        conn_paths_within(o, n, w.path),
{
    let inv = |x: SpecConn| conn_paths_within(o, x, w.path);
    assert forall|a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, k, g, b) implies inv(b) by {
        let r = open_next_kp(w, z, k, g);
        assert(conn_step_pass(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false));
        assert forall|q: PathId| #[trigger] b.paths.paths.has(q) implies o.paths.paths.has(q) || q == w.path by {
            assert(a.paths.paths.has(q) || q == w.path);
        }
        assert forall|q: PathId| #[trigger] o.paths.paths.has(q) implies b.paths.paths.has(q) by {
            assert(a.paths.paths.has(q));
        }
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

/// `receive`'s pipeline pass (`h3s_step_receive_kp`): at most its path more.
proof fn lemma_paths_receive_pass(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>,
    s1: SpecQuicServer)
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp,
            s1.failed_lh),
    ensures
        conn_paths_within(old.h3s.conn, s1.h3s.conn, path),
{
    reveal(h3s_step_receive_kp);
    let c0 = old.h3s.conn;
    let x = rx_of_kp(c0, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
    let w = pass_cx(c0, old.keys, qs_nn(old), d, path, now, rand);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, c0, x.0, x.1, x.2, m, c1, s1.h3s.conn, s1.kp, s1.failed_lh);
    lemma_passes_within(c0, w, m, x.0.end, x.1, x.2, c1, s1.kp, s1.failed_lh);
    assert forall|q: PathId| #[trigger] s1.h3s.conn.paths.paths.has(q) implies c0.paths.paths.has(q) || q == path by {
        assert(c1.paths.paths.has(q));
    }
    assert forall|q: PathId| #[trigger] c0.paths.paths.has(q) implies s1.h3s.conn.paths.paths.has(q) by {
        assert(c1.paths.paths.has(q));
    }
}

/// `receive`'s end, from the state `s3` its feeds left: AEAD_LIMIT_REACHED's check, the stash, `settle`.
#[verifier::spinoff_prover]
proof fn lemma_paths_receive_end(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, new: SpecQuicServer,
    ev: Seq<AppEvent>, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        conn_paths_within(old.h3s.conn, s3.h3s.conn, path),
        s3.stash == old.stash,
        qs_aead_close(s3, s3c, now),
        new.stash == stash_after(old, s3c, d, path),
        qs_ensures_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev),
    ensures
        qs_paths(new).subset_of(qs_paths(old).insert(path)),
        conn_paths_within(old.h3s.conn, new.h3s.conn, path),
        stash_on_path(old) ==> stash_on_path(new),
{
    crate::qsg::kp::lemma_aead_close_kept(s3, s3c, now);
    let m = SpecQuicServer { stash: new.stash, ..s3c };
    lemma_settle_paths(m, new, Seq::empty(), ev);
    lemma_conn_paths(old.h3s.conn);
    lemma_conn_paths(new.h3s.conn);
    assert forall|x: PathId| #[trigger] qs_paths(new).contains(x) implies qs_paths(old).insert(path).contains(x) by {
        if conn_paths(new.v_conn_spec()).contains(x) {
            assert(m.h3s.conn.paths.paths.has(x));
            assert(s3c.h3s.conn.paths.paths.has(x));
            assert(s3.h3s.conn.paths.paths.has(x));
            if x != path {
                assert(conn_paths(old.v_conn_spec()).contains(x));
            }
        }
    }
    assert forall|x: PathId| #[trigger] new.h3s.conn.paths.paths.has(x) == s3.h3s.conn.paths.paths.has(x) by {
        assert(m.h3s.conn.paths.paths.has(x) == s3c.h3s.conn.paths.paths.has(x));
    }
    if stash_on_path(old) {
        if new.stash is Some {
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(s3c.h3s.conn, path);
            let p = new.stash->Some_0.1;
            if p != path {
                assert(conn_paths(old.v_conn_spec()).contains(p));
                assert(old.h3s.conn.paths.paths.has(p));
                assert(s3.h3s.conn.paths.paths.has(p));
            }
            assert(new.h3s.conn.paths.paths.has(p));
            assert(conn_paths(new.v_conn_spec()).contains(p));
        }
        assert(qs_paths(new) =~= conn_paths(new.v_conn_spec()));
    }
}

/// `receive`'s refeed and the feed after it, from a state within `path` of `c0`.
#[verifier::spinoff_prover]
proof fn lemma_paths_receive_refeed(c0: SpecConn, s2: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    s2b: SpecQuicServer, s3: SpecQuicServer)
    requires
        conn_paths_within(c0, s2.h3s.conn, path),
        h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp,
            s2b.failed_lh),
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true,
            feed_max(d), ok, w, wb),
    ensures
        conn_paths_within(c0, s3.h3s.conn, path),
{
    reveal(h3s_step_refeed_kp);
    let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3,
        Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
    assert(v_fed_kept(s3.h3s.conn, s2b.h3s.conn));
    assert forall|x: PathId| #[trigger] s3.h3s.conn.paths.paths.has(x) implies c0.paths.paths.has(x) || x == path by {
        assert(s2b.h3s.conn.paths.paths.has(x));
    }
}

/// `receive` up to TLS's step.
#[verifier::spinoff_prover]
proof fn lemma_paths_receive_tls(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        conn_paths_within(old.h3s.conn, s2.h3s.conn, path),
{
    lemma_paths_receive_pass(old, d, path, now, r.conn, s1);
    assert(v_fed_kept(s2.h3s.conn, s1.h3s.conn));
    assert forall|x: PathId| #[trigger] s2.h3s.conn.paths.paths.has(x) implies old.h3s.conn.paths.paths.has(x)
        || x == path by {
        assert(s1.h3s.conn.paths.paths.has(x));
    }
    assert forall|x: PathId| #[trigger] old.h3s.conn.paths.paths.has(x) implies s2.h3s.conn.paths.paths.has(x) by {
        assert(s1.h3s.conn.paths.paths.has(x));
    }
}

/// And its refeed.
proof fn lemma_paths_receive_fed(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        conn_paths_within(old.h3s.conn, s2.h3s.conn, path),
    ensures
        conn_paths_within(old.h3s.conn, s3.h3s.conn, path),
{
    if !old.v_conn_spec().v_live(quic::payload::PacketKind::OneRtt) && s2.v_conn_spec().v_live(
        quic::payload::PacketKind::OneRtt) {
        lemma_paths_receive_refeed(old.h3s.conn, s2, d, path, now, r, s2b, s3);
    }
}

/// A `receive` that completes the handshake keeps every path of the state between its two passes (RFC 9000 §9: no path is
/// forgotten in the handshake).
#[verifier::spinoff_prover]
pub proof fn lemma_paths_kept_refed(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !old.v_conn_spec().v_live(quic::payload::PacketKind::OneRtt) && s2.v_conn_spec().v_live(quic::payload::PacketKind::OneRtt),
    ensures
        forall|x: PathId| #[trigger] s2.h3s.conn.paths.paths.has(x) ==> new.h3s.conn.paths.paths.has(x),
{
    assert(conn_paths_within(s2.h3s.conn, s2.h3s.conn, path));
    lemma_paths_receive_refeed(s2.h3s.conn, s2, d, path, now, r, s2b, s3);
    crate::qsg::kp::lemma_aead_close_kept(s3, s3c, now);
    let m = SpecQuicServer { stash: new.stash, ..s3c };
    lemma_settle_paths(m, new, Seq::empty(), ev);
    assert forall|x: PathId| #[trigger] s2.h3s.conn.paths.paths.has(x) implies new.h3s.conn.paths.paths.has(x) by {
        assert(s3.h3s.conn.paths.paths.has(x));
        assert(s3c.h3s.conn.paths.paths.has(x));
        assert(m.h3s.conn.paths.paths.has(x));
    }
}

/// A datagram that `receive` keeps came on a path the connection has after it.
#[verifier::spinoff_prover]
pub proof fn lemma_kept_on_path(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        new.stash is Some,
        new.stash != old.stash,
    ensures
        conn_paths(new.v_conn_spec()).contains(path),
{
    let m = SpecQuicServer { stash: new.stash, ..s3c };
    lemma_settle_paths(m, new, Seq::empty(), ev);
    lemma_conn_paths(new.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(s3c.h3s.conn, path);
    assert(new.h3s.conn.paths.paths.has(path) == m.h3s.conn.paths.paths.has(path));
}

/// `receive`: at most its path more; and what is kept after it came on a path held, if what was kept before did.
#[verifier::spinoff_prover]
pub proof fn lemma_paths_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        qs_paths(new).subset_of(qs_paths(old).insert(path)),
        conn_paths_within(old.h3s.conn, new.h3s.conn, path),
        stash_on_path(old) ==> stash_on_path(new),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_paths_receive_tls(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_paths_receive_fed(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_paths_receive_end(old, d, path, now, new, ev, s3, s3c);
}

/// `transmit`: on a path received on; none moves.
pub proof fn lemma_paths_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>,
    out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        p matches Some(q) ==> qs_paths(old).contains(q),
        qs_paths_same(old, new),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    lemma_qs_paths_same(old, m);
    lemma_qs_paths_same(m, new);
    lemma_conn_paths(m.h3s.conn);
}

/// `on_timeout`: none added.
pub proof fn lemma_paths_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        qs_paths_same(old, new),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && quic::api_spec::h3s_compose::h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    assert forall|q: PathId| #[trigger] new.h3s.conn.paths.paths.has(q) == old.h3s.conn.paths.paths.has(q) by {
        assert(new.h3s.conn.paths.paths.has(q) == m.conn.paths.paths.has(q));
    }
    lemma_qs_paths_same(old, new);
}

/// `pump_backlog`: none added but the stash's.
pub proof fn lemma_paths_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        qs_paths(new).subset_of(qs_paths(old)),
        stash_on_path(old) ==> stash_on_path(new) && qs_paths_same(old, new),
{
    reveal(pump_step);
    let (v2, v3) = choose|v2: SpecQuicServer, v3: SpecQuicServer| #[trigger] pump_chals(old, now, r, new, v2, v3);
    lemma_pump_refeed_kept(v2, v3, now, r);
    lemma_conn_paths(old.h3s.conn);
    lemma_conn_paths(new.h3s.conn);
    assert forall|x: PathId| #[trigger] conn_paths(old.v_conn_spec()).contains(x) implies conn_paths(new.v_conn_spec()).contains(x) by {
        assert(old.h3s.conn.paths.paths.has(x));
        assert(v2.h3s.conn.paths.paths.has(x));
        assert(v3.h3s.conn.paths.paths.has(x));
        assert(new.h3s.conn.paths.paths.has(x));
    }
    if stash_on_path(old) {
        assert(conn_paths(new.v_conn_spec()).subset_of(qs_paths(new)));
        assert(qs_paths(new) =~= qs_paths(old));
        assert(conn_paths(new.v_conn_spec()) =~= conn_paths(old.v_conn_spec()));
    }
}

/// The stash's refeed in a pump loses no path.
#[verifier::spinoff_prover]
proof fn lemma_pump_refeed_kept(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_refeed(v2, v3, now, r),
    ensures
        forall|x: PathId| #[trigger] v2.h3s.conn.paths.paths.has(x) ==> v3.h3s.conn.paths.paths.has(x),
{
    reveal(pump_refeed);
    if v3 != (SpecQuicServer { stash: v3.stash, ..v2 }) {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        reveal(h3s_step_refeed_kp);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb);
        assert(v_fed_kept(s3.h3s.conn, s2b.h3s.conn));
        crate::qsg::kp::lemma_aead_close_kept(s3, v3, now);
        assert forall|x: PathId| #[trigger] v2.h3s.conn.paths.paths.has(x) implies v3.h3s.conn.paths.paths.has(x) by {
            assert(s2b.h3s.conn.paths.paths.has(x));
            assert(s3.h3s.conn.paths.paths.has(x));
        }
    }
}

/// `on_reset_candidate`: none moves.
pub proof fn lemma_paths_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        qs_paths_same(old, new),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && quic::api_spec::h3s_compose::h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    lemma_kept_trans(old.h3s.conn, m.conn, new.h3s.conn);
    lemma_qs_paths_same(old, new);
}

/// The shell's own calls (`poll_cid_updates`, `retire`, `send_response`, `send_body`, `goaway`, `end`): none moves.
pub proof fn lemma_paths_shell(old: SpecQuicServer, new: SpecQuicServer, out: Seq<CidUpdate>, id: u64,
    resp: SpecResponse, data: Seq<u8>, fin: bool, ev: Seq<AppEvent>, rr: Result<(), SendError>,
    rb: Result<usize, SendError>)
    ensures
        qs_poll_cids_step(old, new, out) ==> qs_paths_same(old, new),
        qs_retire_step(old, new) ==> qs_paths_same(old, new),
        crate::api::qs_count_step(old, new) ==> qs_paths_same(old, new),
        respond_step(old, id, resp, fin, new, ev, rr) ==> qs_paths_same(old, new),
        send_body_step(old, id, data, fin, new, ev, rb) ==> qs_paths_same(old, new),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> qs_paths_same(old, new),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> qs_paths_same(old, new),
{
    reveal(respond_step);
    reveal(send_body_step);
    reveal(h3s_step_send_response);
    reveal(h3s_step_send_body);
    if qs_poll_cids_step(old, new, out) || qs_retire_step(old, new) || crate::api::qs_count_step(old, new) || respond_step(old, id, resp, fin, new, ev, rr)
        || send_body_step(old, id, data, fin, new, ev, rb) {
        lemma_qs_paths_same(old, new);
    }
    assert forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) implies qs_paths_same(old, new) by {
        lemma_qs_paths_same(old, new);
    }
    assert forall|t: u64| #[trigger] qs_end_step(old, new, t) implies qs_paths_same(old, new) by {
        lemma_qs_paths_same(old, new);
    }
}

// ---- a path added has its recovery slot (row mm-rec-paths) -----------------------------------------------------------

/// `receive`'s refeed added its path: loss recovery began its slot, and nothing after forgets it.
#[verifier::spinoff_prover]
proof fn lemma_begun_refeed(s2: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, s2b: SpecQuicServer, s3: SpecQuicServer)
    requires
        s2.h3s.conn.rs is Some,
        !s2.h3s.conn.paths.paths.has(path),
        h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp,
            s2b.failed_lh),
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true,
            feed_max(d), ok, w, wb),
        s3.h3s.conn.paths.paths.has(path),
    ensures
        slot_begun(s3.h3s.conn.ld, path_slot(path)),
{
    let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3,
        Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
    assert(v_fed_kept(s3.h3s.conn, s2b.h3s.conn));
    assert(s2b.h3s.conn.paths.paths.has(path));
    let (c0, c1) = (s2.h3s.conn, s2b.h3s.conn);
    reveal(h3s_step_refeed_kp);
    let rx = rx_of_kp(c0, seq![None, None, s2.keys[2]], s2.kp, s2.failed_lh, qs_nn(s2), d, now).0;
    assert(c1 != c0);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(c0, path);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(c1, path);
    lemma_begun_datagram(c0, c1, path, quic::api_spec::pipe_step::again_len(c0, path, d), rx.packets, rx.error, now, r.refeed);
    crate::qsg::recs::lemma_recs_feed(s2b, s3, now, r, feed_max(d));
    crate::qsg::recs::lemma_on_grew(c1, s3.h3s.conn);
    lemma_begun_grew(c1.ld, s3.h3s.conn.ld, path_slot(path));
}

/// `receive`'s end forgets no slot, and adds no path.
#[verifier::spinoff_prover]
proof fn lemma_begun_end(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        old.h3s.conn.rs is Some,
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        new.h3s.conn.paths.paths.has(path),
    ensures
        s3.h3s.conn.paths.paths.has(path),
        new.h3s.conn.ld.grew(s3.h3s.conn.ld),
{
    crate::qsg::kp::lemma_aead_close_kept(s3, s3c, now);
    let m = SpecQuicServer { stash: new.stash, ..s3c };
    lemma_settle_paths(m, new, Seq::empty(), ev);
    assert(new.h3s.conn.paths.paths.has(path) == m.h3s.conn.paths.paths.has(path));
    assert(m.h3s.conn.paths.paths.has(path) == s3c.h3s.conn.paths.paths.has(path));
    crate::qsg::recs::lemma_recs_closed(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    crate::qsg::recs::lemma_on_grew(s3.h3s.conn, new.h3s.conn);
}

/// A datagram that `receive` added its path for left that path a recovery slot.
#[verifier::spinoff_prover]
pub proof fn lemma_begun_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        old.h3s.conn.rs is Some,
        receive_step(old, d, path, now, r, new, ev),
        !old.h3s.conn.paths.paths.has(path),
        new.h3s.conn.paths.paths.has(path),
    ensures
        slot_begun(new.h3s.conn.ld, path_slot(path)),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_begun_end(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    crate::qsg::recs::lemma_recs_piped(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    quic::api_spec::conn_on::lemma_on_some(old.h3s.conn, s2.h3s.conn);
    crate::qsg::recs::lemma_recs_refed(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let z = path_slot(path);
    if s1.h3s.conn.paths.paths.has(path) {
        lemma_begun_first(old, d, path, now, r.conn, s1);
        assert(v_fed_kept(s2.h3s.conn, s1.h3s.conn));
        assert(crate::qsg::recs::recs_on(s1, s2));
        crate::qsg::recs::lemma_on_grew(s1.h3s.conn, s2.h3s.conn);
        crate::qsg::recs::lemma_on_grew(s2.h3s.conn, s3.h3s.conn);
        lemma_begun_grew(s1.h3s.conn.ld, s2.h3s.conn.ld, z);
        lemma_begun_grew(s2.h3s.conn.ld, s3.h3s.conn.ld, z);
    } else {
        assert(v_fed_kept(s2.h3s.conn, s1.h3s.conn));
        assert(!s2.h3s.conn.paths.paths.has(path));
        if !old.v_conn_spec().v_live(quic::payload::PacketKind::OneRtt) && s2.v_conn_spec().v_live(
            quic::payload::PacketKind::OneRtt) {
            lemma_begun_refeed(s2, d, path, now, r, s2b, s3);
        } else {
            assert(s3 == s2);
        }
    }
    lemma_begun_grew(s3.h3s.conn.ld, new.h3s.conn.ld, z);
}

/// One further pass keeps an added path begun, and one that adds it begins it.
#[verifier::spinoff_prover]
proof fn lemma_begun_one(w: PassCx, a: SpecConn, y: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn)
    requires
        pass_at(w, a, y, k, g, b),
        a.rs is Some,
        a.paths.paths.has(w.path) ==> slot_begun(a.ld, path_slot(w.path)),
    ensures
        b.rs is Some,
        b.paths.paths.has(w.path) ==> slot_begun(b.ld, path_slot(w.path)),
{
    hide(rfc_unprotect_kp);
    let r = open_next_kp(w, y, k, g);
    let z = path_slot(w.path);
    quic::api_spec::ld_marks::lemma_rs_pass(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
    quic::api_spec::conn_on::lemma_on_pass(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
    crate::qsg::recs::lemma_on_grew(a, b);
    if a.paths.paths.has(w.path) {
        lemma_begun_grew(a.ld, b.ld, z);
    } else if b.paths.paths.has(w.path) {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(a, w.path);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(b, w.path);
        lemma_begun_pass(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
    }
}

/// The datagram's first pass added its path, and the passes and the reset after it keep it.
#[verifier::spinoff_prover]
proof fn lemma_begun_passes(c0: SpecConn, w: PassCx, m: SpecConn, ps: Seq<quic::datagram::SpecPlain>, error: Option<(u64, quic::datagram::SpecPlain)>, off: nat,
    kp: Option<SpecKeyPhase>, f: nat, c1: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat, c2: SpecConn, tail: Option<Seq<u8>>)
    requires
        c0.rs is Some,
        conn_step_on_datagram(c0, m, w.path, w.d.len() as usize, ps, error, w.now, w.rand),
        passes(w, m, off, kp, f, c1, kp1, f1),
        match tail {
            Some(t) => quic::api_spec::conn_step::conn_step_on_reset_candidate(c1, c2, t, w.now),
            None => c2 == c1,
        },
        !c0.paths.paths.has(w.path),
        c2.paths.paths.has(w.path),
    ensures
        slot_begun(c2.ld, path_slot(w.path)),
{
    hide(passes);
    hide(pass_at);
    hide(rfc_unprotect_kp);
    let z = path_slot(w.path);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(c0, w.path);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(m, w.path);
    quic::api_spec::ld_path::lemma_on_datagram_path(c0, m, w.path, w.d.len() as usize, ps, error, w.now, w.rand);
    if m.paths.paths.has(w.path) {
        lemma_begun_datagram(c0, m, w.path, w.d.len() as usize, ps, error, w.now, w.rand);
    }
    let inv = |x: SpecConn| x.rs is Some && (x.paths.paths.has(w.path) ==> slot_begun(x.ld, z));
    assert forall|a: SpecConn, y: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, y, k, g, b) implies inv(b) by {
        lemma_begun_one(w, a, y, k, g, b);
    }
    lemma_passes_keep(w, m, off, kp, f, c1, kp1, f1, inv);
    if tail is Some {
        quic::api_spec::conn_on::lemma_on_kept(c1, c2);
        crate::qsg::recs::lemma_on_grew(c1, c2);
        lemma_begun_grew(c1.ld, c2.ld, path_slot(w.path));
    }
}

/// `receive`'s pipeline pass added its path.
#[verifier::spinoff_prover]
proof fn lemma_begun_first(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer)
    requires
        old.h3s.conn.rs is Some,
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp,
            s1.failed_lh),
        !old.h3s.conn.paths.paths.has(path),
        s1.h3s.conn.paths.paths.has(path),
    ensures
        slot_begun(s1.h3s.conn.ld, path_slot(path)),
{
    hide(rx_of_kp);
    hide(passes);
    reveal(h3s_step_receive_kp);
    let (c0, c2) = (old.h3s.conn, s1.h3s.conn);
    let x = rx_of_kp(c0, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
    let w = pass_cx(c0, old.keys, qs_nn(old), d, path, now, rand);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, c0, x.0, x.1, x.2, m, c1, c2, s1.kp, s1.failed_lh);
    lemma_begun_passes(c0, w, m, x.0.packets, x.0.error, x.0.end, x.1, x.2, c1, s1.kp, s1.failed_lh, c2, x.0.reset_tail);
}

} // verus!
