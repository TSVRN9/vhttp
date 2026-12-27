//! What a unit does to the PATH_CHALLENGEs that a connection waits on, and to the answers its paths' histories have (RFC 9000 §8.2.3): an
//! answer that a path's history gains is to the challenge that the connection waited on before the unit (`lemma_answer_was`), and a
//! challenge that it waits on after a transmit was waited on before, or went out in it (`lemma_sends_asked`). `waited.rs` takes it to the acts.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::outs::lemma_chain_log;
use crate::master::{ev_data, ev_peer};
use crate::theorem::*;
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::echoes::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{frame_out, path_frames, paths_sent, tr, tr_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::*;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::path::path_ok;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::lemma_sent_transmit;

verus! {

// =====================================================================================================================
// One path's history
// =====================================================================================================================

/// The path's history has an answer to a challenge.
pub open spec fn has_answer(t: Seq<AmpEv>) -> bool {
    exists|n: int| 0 <= n < t.len() && #[trigger] t[n] is Answered
}

/// What asks, answers or gives up nothing leaves the challenge as it was.
pub proof fn lemma_challenge_still(t: Seq<AmpEv>, n: int)
    requires
        0 <= n <= t.len(),
        forall|i: int| n <= i < t.len() ==> !(#[trigger] t[i] is Started) && !(t[i] is Asked) && !(t[i] is Answered) && !(t[i] is Expired),
    ensures
        val_run(t).challenge == val_run(t.take(n)).challenge,
        val_run(t).owed == val_run(t.take(n)).owed,
    decreases t.len(),
{
    if n == t.len() {
        assert(t.take(n) =~= t);
    } else {
        let d = t.drop_last();
        assert forall|i: int| n <= i < d.len() implies !(#[trigger] d[i] is Started) && !(d[i] is Asked) && !(d[i] is Answered) && !(d[i] is Expired) by {
            assert(d[i] == t[i]);
        }
        assert(t[t.len() - 1] == t.last());
        lemma_challenge_still(d, n);
        assert(d.take(n) =~= t.take(n));
    }
}

/// Of the events that came after the first `lo`, none sent: an answer among them is to the challenge that the path waited on then.
pub proof fn lemma_answer_was(t: Seq<AmpEv>, lo: int, n: int)
    requires
        run_may(t),
        0 <= lo <= n < t.len(),
        t[n] is Answered,
        forall|i: int| lo <= i < t.len() ==> !(#[trigger] t[i] is Asked),
    ensures
        val_run(t.take(lo)).challenge matches Some(c) && c.0 == t[n]->Answered_0,
        !val_run(t.take(lo)).owed,
        val_run(t.take(n)).challenge == val_run(t.take(lo)).challenge,
{
    lemma_run_prefix(t, n);
    let u = t.take(n);
    let i = lemma_asked(u);
    assert(u[i] == t[i]);
    assert(i < lo);
    assert forall|j: int| lo <= j < u.len() implies !(#[trigger] u[j] is Started) && !(u[j] is Asked) && !(u[j] is Answered) && !(u[j] is Expired) by {
        assert(u[j] == t[j]);
    }
    lemma_challenge_still(u, lo);
    assert(u.take(lo) =~= t.take(lo));
}

// =====================================================================================================================
// A unit that sends nothing
// =====================================================================================================================

/// A path with no history gains no answer: nothing was asked.
pub proof fn lemma_answer_born(a: SpecConn, b: SpecConn, path: Option<PathId>, len: nat, p: PathId)
    requires
        conn_fed(a, b, path, len),
        trs_lawful(b),
        tr(a.paths.paths, p).len() == 0,
    ensures
        !has_answer(tr(b.paths.paths, p)),
{
    let u = tr(b.paths.paths, p);
    if has_answer(u) {
        let n = choose|n: int| 0 <= n < u.len() && #[trigger] u[n] is Answered;
        assert(run_may(u)) by {
            reveal(trs_lawful);
        }
        reveal(conn_fed);
        assert forall|i: int| 0 <= i < u.len() implies !(#[trigger] u[i] is Asked) by {
            assert(!quic::api_spec::conn_on::of_send(u[i]));
        }
        lemma_answer_was(u, 0, n);
        assert(u.take(0) =~= Seq::<AmpEv>::empty());
    }
}

/// An answer that path `p`'s history gained is in a packet that the connection processed, and to a challenge it waited on.
#[verifier::spinoff_prover]
pub proof fn lemma_answer_new(a: SpecConn, b: SpecConn, path: Option<PathId>, len: nat, p: PathId) -> (r: (int, [u8; 8]))
    requires
        conn_fed(a, b, path, len),
        trs_lawful(b),
        a.paths.paths.wf(),
        a.paths.paths.ever(p) ==> a.paths.paths.has(p),
        has_answer(tr(b.paths.paths, p)),
        !has_answer(tr(a.paths.paths, p)),
    ensures
        a.rx_log.len() <= r.0 < b.rx_log.len(),
        answers(b.rx_log[r.0], r.1@),
        asked_out(a, p, r.1),
{
    let (t, u) = (tr(a.paths.paths, p), tr(b.paths.paths, p));
    reveal(conn_fed);
    assert(tr_grew(t, u));
    let n = choose|n: int| 0 <= n < u.len() && #[trigger] u[n] is Answered;
    let lo = t.len() as int;
    assert(u.take(lo) =~= t);
    if n < lo {
        assert(t[n] == u[n]);
    }
    let d = u[n]->Answered_0;
    assert(run_may(u)) by {
        reveal(trs_lawful);
    }
    assert forall|i: int| lo <= i < u.len() implies !(#[trigger] u[i] is Asked) by {
        assert(!quic::api_spec::conn_on::of_send(u[i]));
    }
    lemma_answer_was(u, lo, n);
    let m = b.rx_log.skip(a.rx_log.len() as int);
    assert(backed(m, p, u[n]));
    let k = choose|k: int| 0 <= k < m.len() && #[trigger] answers(m[k], d@);
    assert(m[k] == b.rx_log[a.rx_log.len() + k]);
    assert(t.len() > 0) by {
        if t.len() == 0 {
            assert(t =~= Seq::<AmpEv>::empty());
        }
    }
    a.paths.paths.lemma_wf();
    let x = a.paths.paths.path(p);
    assert(path_ok(x));
    reveal(path_ran);
    assert(val_of(x) == val_run(t));
    (a.rx_log.len() + k, d)
}

/// A unit without a packet gives no history an answer.
pub proof fn lemma_answer_none(a: SpecConn, b: SpecConn, path: Option<PathId>, len: nat, p: PathId)
    requires
        conn_fed(a, b, path, len),
        b.rx_log.len() == a.rx_log.len(),
        has_answer(tr(b.paths.paths, p)),
    ensures
        has_answer(tr(a.paths.paths, p)),
{
    let (t, u) = (tr(a.paths.paths, p), tr(b.paths.paths, p));
    reveal(conn_fed);
    assert(tr_grew(t, u));
    let n = choose|n: int| 0 <= n < u.len() && #[trigger] u[n] is Answered;
    if n < t.len() {
        assert(t[n] == u[n]);
    } else {
        assert(backed(b.rx_log.skip(a.rx_log.len() as int), p, u[n]));
    }
}

// =====================================================================================================================
// A transmit
// =====================================================================================================================

/// The `i`th datagram that a transmit from `s0` sent, by the log `out` of the connection after it, asked on path `p` with the data `d`.
pub open spec fn went_asking(s0: SpecSlot, out: Seq<SpecOutDatagram>, paths: Seq<PathId>, y: int, p: PathId, d: [u8; 8]) -> bool {
    let m = s0.q.h3s.conn.v_out_log().len() as int;
    paths[y] == p && path_frames(out[m + y]).contains(SpecFrame::PathChallenge(d@))
}

/// The sends of a transmit unit, the first `i` of `k`.
#[verifier::opaque]
pub open spec fn asked_since(s0: SpecSlot, q: SpecQuicServer, paths: Seq<PathId>, i: int) -> bool {
    let (a, b) = (s0.q.h3s.conn, q.h3s.conn);
    &&& forall|p: PathId| #[trigger] has_answer(tr(b.paths.paths, p)) ==> has_answer(tr(a.paths.paths, p))
    &&& b.v_phase_spec() is Open ==> a.v_phase_spec() is Open && forall|p: PathId, d: [u8; 8]| #[trigger] asked_out(b, p, d) ==> asked_out(a, p, d) || exists|y: int|
        0 <= y < i && #[trigger] went_asking(s0, b.v_out_log(), paths, y, p, d)
}

/// One poll.
#[verifier::spinoff_prover]
proof fn lemma_poll_asked(q: SpecQuicServer, now: u64, q2: SpecQuicServer, path: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(q, now, q2, path, out),
    ensures
        ({
            let (a, b) = (q.h3s.conn, q2.h3s.conn);
            &&& forall|p: PathId| #[trigger] has_answer(tr(b.paths.paths, p)) ==> has_answer(tr(a.paths.paths, p))
            &&& b.v_phase_spec() is Open ==> a.v_phase_spec() is Open && forall|p: PathId, d: [u8; 8]| #[trigger] asked_out(b, p, d) ==> asked_out(a, p, d) || path
                == Some(p) && path_frames(b.v_out_log().last()).contains(SpecFrame::PathChallenge(d@))
        }),
{
    let (a, b) = (q.h3s.conn, q2.h3s.conn);
    let (m, dg) = lemma_feds_transmit(q, now, q2, path, out);
    assert forall|p: PathId| #[trigger] has_answer(tr(b.paths.paths, p)) implies has_answer(tr(a.paths.paths, p)) by {
        let (t, u) = (tr(m.paths.paths, p), tr(b.paths.paths, p));
        assert(has_answer(t)) by {
            reveal(paths_sent);
            reveal(quic::api_spec::path_heard::tr_same);
            let n = choose|n: int| 0 <= n < u.len() && #[trigger] u[n] is Answered;
            if let Some(d) = dg {
                if p == d.path {
                    if n < t.len() {
                        assert(t[n] == u[n]);
                    } else if n < u.len() - 1 {
                        let i = n - t.len();
                        assert(frame_out(u[t.len() + i], path_frames(d)[i], b.now, quic::datagram::out_datagram_len(d)));
                    }
                }
            }
        }
        assert(m.rx_log.len() == a.rx_log.len()) by {
            reveal(conn_fed);
            if m.rx_log.len() > a.rx_log.len() {
                assert(None == Some(m.rx_log[a.rx_log.len() as int].path));
            }
        }
        lemma_answer_none(a, m, None, 0, p);
    }
    if b.v_phase_spec() is Open {
        assert(a.v_phase_spec() is Open && asks_fed(a, m)) by {
            reveal(conn_fed);
            reveal(echoes_fed);
        }
        assert forall|p: PathId, d: [u8; 8]| #[trigger] asked_out(b, p, d) implies asked_out(a, p, d) || path == Some(p) && path_frames(b.v_out_log().last()).contains(
            SpecFrame::PathChallenge(d@),
        ) by {
            reveal(echoes_out);
            reveal(asks_out);
            reveal(asks_fed);
            if asked_out(m, p, d) {
                assert(asked_out(a, p, d));
            }
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_chain_asked(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, i: int)
    requires
        0 <= i <= k,
        chain[0] == s0.q,
        forall|x: int| 0 <= x < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, x),
    ensures
        asked_since(s0, chain[i], paths, i),
    decreases i,
{
    reveal(asked_since);
    if i > 0 {
        let y = i - 1;
        lemma_chain_asked(h, n0, s0, now, paths, chain, k, y);
        assert(sent_at(h, n0, s0, now, paths, chain, y));
        lemma_poll_asked(chain[y], now, chain[i], Some(paths[y]), ev_data(h[n0 + y]));
        lemma_sent_transmit(chain[y], now, chain[i], Some(paths[y]), ev_data(h[n0 + y]));
        lemma_chain_log(h, n0, s0, now, paths, chain, k, y);
        let (a, b, c) = (s0.q.h3s.conn, chain[y].h3s.conn, chain[i].h3s.conn);
        let (l, g) = (b.v_out_log(), c.v_out_log());
        let m = a.v_out_log().len() as int;
        if c.v_phase_spec() is Open {
            assert forall|p: PathId, d: [u8; 8]| #[trigger] asked_out(c, p, d) implies asked_out(a, p, d) || exists|x: int|
                0 <= x < i && #[trigger] went_asking(s0, g, paths, x, p, d) by {
                if asked_out(b, p, d) {
                    if !asked_out(a, p, d) {
                        let x = choose|x: int| 0 <= x < y && #[trigger] went_asking(s0, l, paths, x, p, d);
                        assert(g[m + x] == l[m + x]);
                        assert(went_asking(s0, g, paths, x, p, d));
                    }
                } else {
                    assert(g[m + y] == g.last());
                    assert(went_asking(s0, g, paths, y, p, d));
                }
            }
        }
    }
}

/// The `y`th datagram went to the address of its path.
pub open spec fn sent_asked(old: SpecServer, c: quic::route::ConnId, new: SpecServer, paths: Seq<PathId>, y: int) -> bool {
    old.slots[c].addrs.contains_key(paths[y]) && ev_peer(new.hist[old.hist.len() + y]) == old.slots[c].addrs[paths[y]]
}

/// The whole unit.
#[verifier::spinoff_prover]
pub proof fn lemma_sends_asked(old: SpecServer, c: quic::route::ConnId, now: u64, new: SpecServer) -> (paths: Seq<PathId>)
    requires
        sent_ok(old, c, now, new),
    ensures
        asked_since(old.slots[c], new.slots[c].q, paths, new.hist.len() - old.hist.len()),
        forall|y: int| 0 <= y < new.hist.len() - old.hist.len() ==> #[trigger] sent_asked(old, c, new, paths, y),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    let (s0, n0) = (old.slots[c], old.hist.len() as int);
    lemma_chain_asked(new.hist, n0, s0, now, paths, chain, k, k);
    assert forall|y: int| 0 <= y < k implies #[trigger] sent_asked(old, c, new, paths, y) by {
        assert(sent_at(new.hist, n0, s0, now, paths, chain, y));
    }
    if chain[k + 1] != chain[k] {
        lemma_poll_asked(chain[k], now, chain[k + 1], None, Seq::empty());
        lemma_sent_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        reveal(asked_since);
    }
    paths
}

} // verus!
