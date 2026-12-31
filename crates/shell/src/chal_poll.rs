//! What one poll of `transmit` is to a connection, as far as a challenge's deadline goes (row mm-rec-paths): the poll is of
//! the connection the key update and the AEAD's limit left, a datagram with a challenge comes only of the connection as it
//! was, and no sample is taken.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_wait::{asks_one, chal_told, lemma_chal_kept, lemma_chal_send, lemma_chal_wait};
use crate::chal_went::*;
use crate::gone_paths::rtt_as;
use crate::master::*;
use crate::theorem::*;
use crate::woven::*;
use crate::ConnId;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::{PathId, SpecOutDatagram};
use quic::frame::SpecFrame;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_chal_pto, conn_paths_sent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_step_transmit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::{lemma_rtt_like, rtt_like};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{paths_sent, tr, tr_same};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::{qs_aead_close, qs_close_due, qs_tx_kp, qs_updated};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;

verus! {

/// What the sends before chain state `q` leave of the connection the unit started from, `q0`, while it is open: its path, the
/// peer's `max_ack_delay` and each table path's smoothed round trip and variation.
pub open spec fn kept_on(q0: SpecQuicServer, q: SpecQuicServer, m: Map<PathId, Addr>, now: u64) -> bool {
    let (a, b) = (q0.h3s.conn, q.h3s.conn);
    &&& b.now <= now
    &&& quic::conn::conn_ld_ok(b)
    &&& b.paths.paths.active_spec() == a.paths.paths.active_spec()
    &&& b.v_peer_mad_spec() == a.v_peer_mad_spec()
    &&& forall|p: PathId| #[trigger] m.contains_key(p) ==> rtt_like(a.ld.now_state().v, b.ld.now_state().v, path_slot(p))
}

/// What a send is to the connection: the poll of the connection `s` that the key update and the AEAD's limit left, and where it
/// asks a challenge that is the connection as it was.
#[verifier::spinoff_prover]
pub proof fn lemma_send_open(c: SpecQuicServer, now: u64, d: SpecQuicServer, p: PathId, bytes: Seq<u8>) -> (r: (SpecConn, SpecOutDatagram))
    requires
        transmit_step(c, now, d, Some(p), bytes),
    ensures
        ({
            let (s, dg) = r;
            &&& conn_paths_sent(s, d.h3s.conn, Some(dg))
            &&& quic::api_spec::conn_paths::conn_paths_kept(s, d.h3s.conn)
            &&& dg.path == p
            &&& d.h3s.conn.v_out_log().last() == dg
            &&& s.paths.paths == c.h3s.conn.paths.paths
            &&& forall|q: PathId| #[trigger] d.h3s.conn.paths.paths.has(q) == s.paths.paths.has(q)
            &&& asks_one(dg) ==> s == c.h3s.conn && c.h3s.conn.v_phase_spec() is Open
            &&& d.h3s.conn.v_phase_spec() is Open ==> c.h3s.conn.v_phase_spec() is Open && s == c.h3s.conn
            &&& s == c.h3s.conn ==> d.h3s.conn.now == quic::api_spec::ld_run::clamped(now, c.h3s.conn.now)
                && d.h3s.conn.v_peer_mad_spec() == c.h3s.conn.v_peer_mad_spec()
        }),
{
    let v = qs_updated(c, now, true);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(v, m, now) && qs_tx_kp(m, now, d, Some(p), bytes);
    reveal(transmit_step);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, d.h3s, now, dg) && (Some(p) is Some <==> dg is Some) && (dg matches Some(x)
        ==> Some(p) == Some(x.path));
    reveal(h3s_step_transmit);
    let dg = dg->0;
    quictls::qsg::recs::lemma_polled_last(m.h3s.conn, d.h3s.conn, now, Some(dg));
    assert(v.h3s == c.h3s);
    if m != v {
        assert(v.h3s.conn.v_phase_spec() is Open && m.h3s.conn.v_phase_spec() is Closing);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_paths_kept(m.h3s.conn, v.h3s.conn);
    } else {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(m.h3s.conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(d.h3s.conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_mad_spec(m.h3s.conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_mad_spec(d.h3s.conn);
    }
    if asks_one(dg) {
        let i = choose|i: int| 0 <= i < dg.packets[0].frames.len() && (#[trigger] dg.packets[0].frames[i]) is PathChallenge;
        assert(!quic::conn::only_close(dg)) by {
            if quic::conn::only_close(dg) {
                assert(dg.packets[0].frames[i] is ConnectionClose);
            }
        }
    }
    (m.h3s.conn, dg)
}

/// The poll that found nothing more to send asks nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_send_none(c: SpecQuicServer, now: u64, d: SpecQuicServer)
    requires
        transmit_step(c, now, d, None, Seq::empty()),
    ensures
        tr_same(c.h3s.conn.paths.paths, d.h3s.conn.paths.paths),
        forall|q: PathId| #[trigger] d.h3s.conn.paths.paths.has(q) == c.h3s.conn.paths.paths.has(q),
{
    let v = qs_updated(c, now, false);
    reveal(transmit_step);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(v, m, now) && qs_tx_kp(m, now, d, None, Seq::empty());
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, d.h3s, now, dg) && (None::<PathId> is Some <==> dg is Some) && (dg matches Some(x)
        ==> None::<PathId> == Some(x.path));
    reveal(h3s_step_transmit);
    assert(v == c);
    if m != v {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_paths_kept(m.h3s.conn, v.h3s.conn);
    }
    reveal(paths_sent);
    assert forall|q: PathId| #[trigger] d.h3s.conn.paths.paths.has(q) == c.h3s.conn.paths.paths.has(q) by {
        reveal(h3s_step_transmit);
        quictls::qsg::recs::lemma_polled_last(m.h3s.conn, d.h3s.conn, now, dg);
    }
}

/// A poll's steps take no sample: smoothed round trips and variations stay.
#[verifier::spinoff_prover]
pub proof fn lemma_polled_like(o: LdRun, n: LdRun, mad: u64, none: bool, z: PathId)
    requires
        quic::api_spec::ld_run::ld_polled(o, n, mad, none),
        quic::api_spec::ld_run::ld_ok(o),
        quic::api_spec::ld_run::ld_ok(n),
        o.now_state().v.cc.contains_key(z) && o.now_state().v.rtt.contains_key(z),
    ensures
        rtt_like(o.now_state().v, n.now_state().v, z),
{
    reveal(quic::api_spec::ld_run::ld_polled);
    reveal(LdRun::grew);
    let i = o.steps.len() as int;
    assert(n.at(i) == o.now_state()) by {
        if i > 0 {
            assert(n.steps[i - 1] == o.steps[i - 1]);
        }
    }
    assert forall|v: int| i <= v < n.steps.len() implies !((#[trigger] n.steps[v]).act is Sample) && !(n.steps[v].act is Reset) by {
        assert(quic::api_spec::ld_run::send_act(n.steps[v].act, mad) || none && (n.steps[v].act is Lapse || n.steps[v].act is Limited && v
            == n.steps.len() - 1));
    }
    lemma_rtt_like(n, i, n.steps.len() as int, z);
    assert(n.at(n.steps.len() as int) == n.now_state());
}

/// The state after a send that leaves the connection open keeps what `kept_on` says.
#[verifier::spinoff_prover]
pub proof fn lemma_kept_on_send(q0: SpecQuicServer, c: SpecQuicServer, now: u64, d: SpecQuicServer, p: PathId, bytes: Seq<u8>, m: Map<PathId, Addr>)
    requires
        transmit_step(c, now, d, Some(p), bytes),
        d.h3s.conn.v_phase_spec() is Open,
        kept_on(q0, c, m, now),
        forall|x: PathId| #[trigger] m.contains_key(x) ==> q0.h3s.conn.ld.now_state().v.cc.contains_key(path_slot(x))
            && q0.h3s.conn.ld.now_state().v.rtt.contains_key(path_slot(x)),
    ensures
        kept_on(q0, d, m, now),
{
    let (s, dg) = lemma_send_open(c, now, d, p, bytes);
    reveal(paths_sent);
    assert(quic::conn::conn_ld_ok(d.h3s.conn)) by {
        reveal(transmit_step);
    }
    assert(quic::api_spec::ld_run::ld_ok(c.h3s.conn.ld) && quic::api_spec::ld_run::ld_ok(d.h3s.conn.ld)) by {
        reveal(quic::conn::conn_ld_ok);
    }
    quictls::qsg::polls::lemma_polls_transmit(c, now, d, Some(p), bytes);
    assert forall|x: PathId| #[trigger] m.contains_key(x) implies rtt_like(q0.h3s.conn.ld.now_state().v, d.h3s.conn.ld.now_state().v, path_slot(x)) by {
        assert(rtt_like(q0.h3s.conn.ld.now_state().v, c.h3s.conn.ld.now_state().v, path_slot(x)));
        lemma_polled_like(c.h3s.conn.ld, d.h3s.conn.ld, c.h3s.conn.v_peer_mad_spec(), false, path_slot(x));
    }
}

} // verus!
