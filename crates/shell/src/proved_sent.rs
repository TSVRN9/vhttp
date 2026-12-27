//! `proved::conn_proved` after a transmit: each PATH_CHALLENGE that went out is what its path waits on, and by how large its datagram was the
//! path is judged (RFC 9000 §8.2.1, §14.2; carryover mm-path-act).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::answered::*;
use crate::asked_from::lemma_asks_challenged;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::proved::*;
use crate::proved_fed::unasked;
use crate::strip::*;
use crate::theorem::*;
use crate::waited::*;
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_on::of_send;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{ahead, frame_out, path_frame, path_frames, paths_sent, tr, tr_grew};
use quic::api_spec::path_run::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::out_datagram_len;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::frame::SpecFrame;
use quic::path::PathState;
use quic::route::ConnId;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::lemma_sent_transmit;

verus! {

// =====================================================================================================================
// One poll
// =====================================================================================================================

/// Some packet of the datagram has a PATH_CHALLENGE with the data `d`.
pub open spec fn dg_asks(x: SpecOutDatagram, d: Seq<u8>) -> bool {
    exists|j: int| 0 <= j < x.packets.len() && (#[trigger] x.packets[j]).frames.contains(SpecFrame::PathChallenge(d))
}

/// Event `e` is the challenge that the datagram `x` asked with.
pub open spec fn asked_by(e: AmpEv, x: SpecOutDatagram) -> bool {
    e matches AmpEv::Asked { data, padded, .. } && dg_asks(x, data@) && padded == (out_datagram_len(x) == 1200)
}

/// From `a` to `b` one datagram, `x`, went out on path `p`, if any did.
#[verifier::opaque]
pub open spec fn polled_paths(a: SpecConn, b: SpecConn, x: Option<SpecOutDatagram>) -> bool {
    let (o, n) = (a.paths.paths, b.paths.paths);
    &&& n.active_spec() == o.active_spec() && n.hist_spec() == o.hist_spec()
    &&& forall|p: PathId| tr_grew(#[trigger] tr(o, p), tr(n, p))
    &&& forall|p: PathId, i: int| tr(o, p).len() <= i < tr(n, p).len() ==> of_send(#[trigger] tr(n, p)[i]) && (x matches Some(d) && p == d.path && (tr(
        n,
        p,
    )[i] is Asked ==> asked_by(tr(n, p)[i], d)))
    &&& x is Some ==> all_asked(o, n, x->0)
}

/// The datagram's path has an event for each challenge in it.
pub open spec fn all_asked(o: quic::path::Paths, n: quic::path::Paths, x: SpecOutDatagram) -> bool {
    forall|y: Seq<u8>| #[trigger] dg_asks(x, y) ==> asked_on(o, n, x.path, x, y)
}

#[verifier::spinoff_prover]
proof fn lemma_poll_paths(q: SpecQuicServer, now: u64, q2: SpecQuicServer, path: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(q, now, q2, path, out),
    ensures
        polled_paths(q.h3s.conn, q2.h3s.conn, if path is Some { Some(q2.h3s.conn.v_out_log().last()) } else { None }),
        path matches Some(p) ==> q2.h3s.conn.v_out_log().last().path == p,
{
    let (m, dg) = lemma_feds_transmit(q, now, q2, path, out);
    let (o, n) = (q.h3s.conn.paths.paths, q2.h3s.conn.paths.paths);
    assert(m.paths.paths == o);
    reveal(paths_sent);
    if let Some(d) = dg {
        let (t, u, fs) = (tr(o, d.path), tr(n, d.path), path_frames(d));
        let z = out_datagram_len(d);
        assert forall|p: PathId, i: int| tr(o, p).len() <= i < tr(n, p).len() implies of_send(#[trigger] tr(n, p)[i]) && p == d.path && (tr(n, p)[i] is Asked
            ==> asked_by(tr(n, p)[i], d)) by {
            if i < u.len() - 1 {
                let j = i - t.len();
                assert(frame_out(u[t.len() + j], fs[j], q2.h3s.conn.now, z));
                if u[i] is Asked {
                    assert(d.packets[0].frames.contains(SpecFrame::PathChallenge(u[i]->Asked_data@))) by {
                        assert(d.packets[0].frames[j] == fs[j]);
                    }
                }
            }
        }
        assert forall|y: Seq<u8>| #[trigger] dg_asks(d, y) implies asked_on(o, n, d.path, d, y) by {
            let j = choose|j: int| 0 <= j < d.packets.len() && (#[trigger] d.packets[j]).frames.contains(SpecFrame::PathChallenge(y));
            let f = d.packets[j].frames;
            let v = choose|v: int| 0 <= v < f.len() && f[v] == SpecFrame::PathChallenge(y);
            assert(path_frame(d.packets[j].frames[v]));
            assert(fs.len() > 0);
            assert(j == 0 && fs == f);
            assert(frame_out(u[t.len() + v], fs[v], q2.h3s.conn.now, z));
            assert(asked_by(u[t.len() + v], d));
        }
    } else {
        reveal(quic::api_spec::path_heard::tr_same);
    }
    reveal(polled_paths);
}

// =====================================================================================================================
// The unit
// =====================================================================================================================

/// What the first `i` sends of a transmit from `a` to `b` did to the paths: `out` is the log after them, from its entry `m` on, on the paths
/// `ps`; `h[n0 + y]` is the `y`th on the wire.
#[verifier::opaque]
pub open spec fn sent_vals(h: Seq<Ev>, n0: int, a: SpecConn, b: SpecConn, ps: Seq<PathId>, i: int) -> bool {
    let (o, n, m, out) = (a.paths.paths, b.paths.paths, a.v_out_log().len() as int, b.v_out_log());
    &&& n.active_spec() == o.active_spec() && n.hist_spec() == o.hist_spec()
    &&& forall|p: PathId| tr_grew(#[trigger] tr(o, p), tr(n, p))
    &&& forall|p: PathId, k: int| tr(o, p).len() <= k < tr(n, p).len() ==> of_send(#[trigger] tr(n, p)[k])
    &&& out.len() == m + i
    &&& forall|y: int| 0 <= y < i ==> #[trigger] sent_len(h, n0, out, m, y)
    &&& forall|p: PathId, k: int| tr(o, p).len() <= k < tr(n, p).len() && #[trigger] tr(n, p)[k] is Asked ==> exists|y: int|
        0 <= y < i && #[trigger] ps[y] == p && asked_by(tr(n, p)[k], out[m + y])
    &&& forall|y: int, d: Seq<u8>| 0 <= y < i && #[trigger] dg_asks(out[m + y], d) ==> asked_on(o, n, ps[y], out[m + y], d)
}

/// The datagram's length is what the log says.
pub open spec fn sent_len(h: Seq<Ev>, n0: int, out: Seq<SpecOutDatagram>, m: int, y: int) -> bool {
    ev_data(h[n0 + y]).len() == out_datagram_len(out[m + y]) && ev_data(h[n0 + y]).len() <= 1200
}

/// Path `p` has the event of the challenge with the data `d` that `x` asked with.
pub open spec fn asked_on(o: quic::path::Paths, n: quic::path::Paths, p: PathId, x: SpecOutDatagram, d: Seq<u8>) -> bool {
    exists|k: int| tr(o, p).len() <= k < tr(n, p).len() && asked_by(#[trigger] tr(n, p)[k], x) && tr(n, p)[k]->Asked_data@ == d
}

/// One send more.
#[verifier::spinoff_prover]
proof fn lemma_vals_more(h: Seq<Ev>, n0: int, a: SpecConn, b: SpecConn, c: SpecConn, ps: Seq<PathId>, i: int)
    requires
        0 <= i,
        sent_vals(h, n0, a, b, ps, i),
        polled_paths(b, c, Some(c.v_out_log().last())),
        c.v_out_log().len() == b.v_out_log().len() + 1,
        c.v_out_log().drop_last() == b.v_out_log(),
        c.v_out_log().last().path == ps[i],
        sent_len(h, n0, c.v_out_log(), a.v_out_log().len() as int, i),
    ensures
        sent_vals(h, n0, a, c, ps, i + 1),
{
    reveal(sent_vals);
    reveal(polled_paths);
    let (o, n, z, m) = (a.paths.paths, b.paths.paths, c.paths.paths, a.v_out_log().len() as int);
    let (l, g) = (b.v_out_log(), c.v_out_log());
    assert(forall|y: int| 0 <= y < i ==> #[trigger] g[m + y] == l[m + y]) by {
        assert forall|y: int| 0 <= y < i implies #[trigger] g[m + y] == l[m + y] by {
            assert(g.drop_last()[m + y] == g[m + y]);
        }
    }
    assert forall|p: PathId| tr_grew(#[trigger] tr(o, p), tr(z, p)) by {
        assert(tr_grew(tr(n, p), tr(z, p)));
    }
    assert forall|p: PathId, k: int| tr(o, p).len() <= k < tr(z, p).len() implies of_send(#[trigger] tr(z, p)[k]) by {
        if k < tr(n, p).len() {
            assert(tr(n, p)[k] == tr(z, p)[k]);
        }
    }
    assert forall|y: int| 0 <= y < i + 1 implies #[trigger] sent_len(h, n0, g, m, y) by {
        if y < i {
            assert(sent_len(h, n0, l, m, y));
        }
    }
    assert forall|p: PathId, k: int| tr(o, p).len() <= k < tr(z, p).len() && #[trigger] tr(z, p)[k] is Asked implies exists|y: int|
        0 <= y < i + 1 && #[trigger] ps[y] == p && asked_by(tr(z, p)[k], g[m + y]) by {
        if k < tr(n, p).len() {
            assert(tr(n, p)[k] == tr(z, p)[k]);
            let y = choose|y: int| 0 <= y < i && #[trigger] ps[y] == p && asked_by(tr(n, p)[k], l[m + y]);
            assert(ps[y] == p && asked_by(tr(z, p)[k], g[m + y]));
        } else {
            assert(ps[i] == p && g[m + i] == g.last());
        }
    }
    assert forall|y: int, d: Seq<u8>| 0 <= y < i + 1 && #[trigger] dg_asks(g[m + y], d) implies asked_on(o, z, ps[y], g[m + y], d) by {
        let p = ps[y];
        assert(tr_grew(tr(o, p), tr(n, p)) && tr_grew(tr(n, p), tr(z, p)));
        if y < i {
            assert(dg_asks(l[m + y], d));
            lemma_asked_on(o, n, z, p, l[m + y], d);
        } else {
            assert(y == i && g[m + y] == g.last());
            lemma_asked_now(b, c, g.last(), d);
            lemma_asked_from(o, n, z, p, g.last(), d);
        }
    }
}

/// The path still has the event later.
proof fn lemma_asked_on(o: quic::path::Paths, n: quic::path::Paths, z: quic::path::Paths, p: PathId, x: SpecOutDatagram, d: Seq<u8>)
    requires
        asked_on(o, n, p, x, d),
        tr_grew(tr(n, p), tr(z, p)),
    ensures
        asked_on(o, z, p, x, d),
{
    let k = choose|k: int| tr(o, p).len() <= k < tr(n, p).len() && asked_by(#[trigger] tr(n, p)[k], x) && tr(n, p)[k]->Asked_data@ == d;
    assert(tr(z, p)[k] == tr(n, p)[k]);
}

/// ... and had it not before an earlier state either.
proof fn lemma_asked_from(o: quic::path::Paths, n: quic::path::Paths, z: quic::path::Paths, p: PathId, x: SpecOutDatagram, d: Seq<u8>)
    requires
        asked_on(n, z, p, x, d),
        tr_grew(tr(o, p), tr(n, p)),
    ensures
        asked_on(o, z, p, x, d),
{
    let k = choose|k: int| tr(n, p).len() <= k < tr(z, p).len() && asked_by(#[trigger] tr(z, p)[k], x) && tr(z, p)[k]->Asked_data@ == d;
    assert(tr(o, p).len() <= k);
}

/// One poll's.
proof fn lemma_asked_now(b: SpecConn, c: SpecConn, x: SpecOutDatagram, d: Seq<u8>)
    requires
        polled_paths(b, c, Some(x)),
        dg_asks(x, d),
    ensures
        asked_on(b.paths.paths, c.paths.paths, x.path, x, d),
{
    reveal(polled_paths);
    let (o, n) = (b.paths.paths, c.paths.paths);
    assert(all_asked(o, n, x));
    assert(asked_on(o, n, x.path, x, d));
}

/// The first `i` sends.
#[verifier::spinoff_prover]
proof fn lemma_chain_vals(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, ps: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, i: int)
    requires
        0 <= i <= k,
        chain[0] == s0.q,
        forall|x: int| 0 <= x < k ==> #[trigger] sent_at(h, n0, s0, now, ps, chain, x),
    ensures
        sent_vals(h, n0, s0.q.h3s.conn, chain[i].h3s.conn, ps, i),
    decreases i,
{
    let a = s0.q.h3s.conn;
    if i == 0 {
        reveal(sent_vals);
    } else {
        let y = i - 1;
        lemma_chain_vals(h, n0, s0, now, ps, chain, k, y);
        assert(sent_at(h, n0, s0, now, ps, chain, y));
        let d = ev_data(h[n0 + y]);
        lemma_poll_paths(chain[y], now, chain[i], Some(ps[y]), d);
        lemma_sent_transmit(chain[y], now, chain[i], Some(ps[y]), d);
        crate::sent_known::lemma_step_len(chain[y], now, chain[i], ps[y], d);
        let (l, g) = (chain[y].h3s.conn.v_out_log(), chain[i].h3s.conn.v_out_log());
        assert(g.drop_last() =~= l);
        assert(l.len() == a.v_out_log().len() + y) by {
            reveal(sent_vals);
        }
        assert(g[a.v_out_log().len() + y] == g.last());
        lemma_vals_more(h, n0, a, chain[y].h3s.conn, chain[i].h3s.conn, ps, y);
    }
}

/// The whole unit: `ps` as `answered::lemma_sends_asked` has them.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_vals(old: SpecServer, c: ConnId, now: u64, new: SpecServer) -> (ps: Seq<PathId>)
    requires
        sent_ok(old, c, now, new),
    ensures
        sent_vals(new.hist, old.hist.len() as int, old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, ps, new.hist.len() - old.hist.len()),
        forall|y: int| 0 <= y < new.hist.len() - old.hist.len() ==> #[trigger] sent_asked(old, c, new, ps, y),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open ==> old.slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    let (chain, ps) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    let (s0, n0) = (old.slots[c], old.hist.len() as int);
    lemma_chain_vals(new.hist, n0, s0, now, ps, chain, k, k);
    lemma_chain_asked(new.hist, n0, s0, now, ps, chain, k, k);
    assert forall|y: int| 0 <= y < k implies #[trigger] sent_asked(old, c, new, ps, y) by {
        assert(sent_at(new.hist, n0, s0, now, ps, chain, y));
    }
    if chain[k + 1] != chain[k] {
        lemma_poll_paths(chain[k], now, chain[k + 1], None, Seq::empty());
        lemma_sent_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        lemma_vals_quiet(new.hist, n0, s0.q.h3s.conn, chain[k].h3s.conn, chain[k + 1].h3s.conn, ps, k);
        quictls::path_still::lemma_still_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
    }
    assert(old.slots[c].q.h3s.conn.v_phase_spec() is Open || !(new.slots[c].q.h3s.conn.v_phase_spec() is Open)) by {
        reveal(asked_since);
    }
    ps
}

/// The call that sent nothing.
#[verifier::spinoff_prover]
proof fn lemma_vals_quiet(h: Seq<Ev>, n0: int, a: SpecConn, b: SpecConn, c: SpecConn, ps: Seq<PathId>, i: int)
    requires
        sent_vals(h, n0, a, b, ps, i),
        polled_paths(b, c, None),
        c.v_out_log() == b.v_out_log(),
    ensures
        sent_vals(h, n0, a, c, ps, i),
{
    reveal(sent_vals);
    reveal(polled_paths);
    let (n, z) = (b.paths.paths, c.paths.paths);
    assert forall|p: PathId| #[trigger] tr(z, p) == tr(n, p) by {
        assert(tr_grew(tr(n, p), tr(z, p)));
        if tr(z, p).len() > tr(n, p).len() {
            assert(of_send(tr(z, p)[tr(n, p).len() as int]));
        }
        assert(tr(z, p) =~= tr(n, p));
    }
    let (o, m, out) = (a.paths.paths, a.v_out_log().len() as int, b.v_out_log());
    assert forall|y: int, d: Seq<u8>| 0 <= y < i && #[trigger] dg_asks(out[m + y], d) implies asked_on(o, z, ps[y], out[m + y], d) by {
        assert(asked_on(o, n, ps[y], out[m + y], d));
    }
}

// =====================================================================================================================
// One path
// =====================================================================================================================

/// Sends leave of a path all but what it owed; and what it waited on, it waits on.
proof fn lemma_sends_val(t: Seq<AmpEv>, u: Seq<AmpEv>)
    requires
        tr_grew(t, u),
        run_may(u),
        forall|k: int| t.len() <= k < u.len() ==> of_send(#[trigger] u[k]),
    ensures
        ({
            let (v, w) = (val_run(t), val_run(u));
            &&& w.state == v.state && w.mtu_ok == v.mtu_ok && w.mtu_failed == v.mtu_failed
            &&& v.challenge is Some && !v.owed ==> w.challenge == v.challenge && !w.owed
            &&& !(v.challenge is Some && !v.owed) && w.challenge is Some && !w.owed ==> exists|k: int| t.len() <= k < u.len() && (#[trigger] u[k]) is Asked
        }),
    decreases u.len(),
{
    if u.len() == t.len() {
        assert(u =~= t);
    } else {
        let x = u.drop_last();
        lemma_run_prefix(u, x.len() as int);
        assert(u.take(x.len() as int) =~= x);
        assert forall|k: int| t.len() <= k < x.len() implies of_send(#[trigger] x[k]) by {
            assert(x[k] == u[k]);
        }
        lemma_sends_val(t, x);
        assert(of_send(u[u.len() - 1]));
        assert(val_may(val_run(x), u.last()));
        let (v, w) = (val_run(t), val_run(u));
        if !(v.challenge is Some && !v.owed) && w.challenge is Some && !w.owed && !(u.last() is Asked) {
            let k = choose|k: int| t.len() <= k < x.len() && (#[trigger] x[k]) is Asked;
            assert(u[k] is Asked);
        }
    }
}

/// Of what one asked with, it waits on.
proof fn lemma_asks_val(t: Seq<AmpEv>, u: Seq<AmpEv>, k: int)
    requires
        tr_grew(t, u),
        run_may(u),
        forall|k: int| t.len() <= k < u.len() ==> of_send(#[trigger] u[k]),
        t.len() <= k < u.len(),
        u[k] is Asked,
    ensures
        !val_run(u).owed,
        val_run(u).challenge == Some((u[k]->Asked_data, u[k]->Asked_now, u[k]->Asked_padded)),
{
    let x = u.take(k + 1);
    lemma_run_prefix(u, k + 1);
    assert(x.drop_last() =~= u.take(k));
    assert(x.last() == u[k]);
    assert(tr_grew(x, u));
    lemma_sends_val(x, u);
}

// =====================================================================================================================
// The clauses
// =====================================================================================================================

/// A transmit of a slot: its connection went from `x` to `y`, its addresses are `m`, its life went from `b` to `g`; it sent `k` datagrams, on
/// the paths `ps`, `h[n0]` the first.
pub struct Sends {
    pub x: SpecConn,
    pub y: SpecConn,
    pub m: Map<PathId, Addr>,
    pub b: Seq<Act>,
    pub g: Seq<Act>,
    pub ps: Seq<PathId>,
    pub n0: int,
    pub k: int,
}

impl Sends {
    /// The `i`th datagram.
    pub open spec fn dg(self, i: int) -> SpecOutDatagram {
        self.y.v_out_log()[self.x.v_out_log().len() + i]
    }

    /// Act `y` sent it.
    pub open spec fn sent_as(self, y: Act, i: int) -> bool {
        y matches Act::Sent { at, ps, .. } && at == self.n0 + i && ps == self.dg(i).packets
    }

    /// Some act did, of those the transmit added.
    pub open spec fn has_act(self, i: int) -> bool {
        exists|n: int| self.b.len() <= n < self.g.len() && #[trigger] self.sent_as(self.g[n], i)
    }

    /// It went to the address of its path.
    pub open spec fn there(self, h: Seq<Ev>, i: int) -> bool {
        on_addr(self.m, self.ps[i], ev_peer(h[self.n0 + i]))
    }
}

/// The acts from the `n`th on opened nothing and say nothing of a path.
pub open spec fn still_from(g: Seq<Act>, n: int) -> bool {
    forall|i: int| n <= i < g.len() ==> !((#[trigger] g[i]) is Opened) && !(g[i] is Dropped) && !(g[i] is Path) && !(g[i] is Lapsed)
}

#[verifier::opaque]
pub open spec fn transmit_told(h: Seq<Ev>, f: Sends) -> bool {
    &&& sent_vals(h, f.n0, f.x, f.y, f.ps, f.k)
    &&& trs_lawful(f.x) && trs_lawful(f.y)
    &&& f.b.is_prefix_of(f.g) && still_from(f.g, f.b.len() as int)
    &&& forall|i: int| 0 <= i < f.k ==> #[trigger] f.there(h, i)
    &&& forall|i: int| 0 <= i < f.k ==> #[trigger] f.has_act(i)
    &&& forall|n: int| f.b.len() <= n < f.g.len() && (#[trigger] f.g[n]) is Sent ==> exists|i: int| 0 <= i < f.k && #[trigger] f.sent_as(f.g[n], i)
}

/// What of the paths' values the clauses use.
#[verifier::spinoff_prover]
proof fn lemma_sends_path(h: Seq<Ev>, f: Sends, p: PathId)
    requires
        transmit_told(h, f),
    ensures
        ({
            let (v, w) = (val(f.x, p), val(f.y, p));
            &&& w.state == v.state && w.mtu_ok == v.mtu_ok && w.mtu_failed == v.mtu_failed
            &&& v.challenge is Some && !v.owed ==> w.challenge == v.challenge && !w.owed
        }),
        tr_grew(tr(f.x.paths.paths, p), tr(f.y.paths.paths, p)),
        forall|k: int| tr(f.x.paths.paths, p).len() <= k < tr(f.y.paths.paths, p).len() ==> of_send(#[trigger] tr(f.y.paths.paths, p)[k]),
        run_may(tr(f.y.paths.paths, p)),
{
    reveal(transmit_told);
    assert(run_may(tr(f.y.paths.paths, p))) by {
        reveal(trs_lawful);
    }
    reveal(sent_vals);
    lemma_sends_val(tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
}

/// A challenge that the server has to wait for: it did before, or act `i` sent it just now.
#[verifier::spinoff_prover]
proof fn lemma_sends_wait(h: Seq<Ev>, f: Sends, i: int, d: Seq<u8>, x: Addr) -> (p: PathId)
    requires
        transmit_told(h, f),
        sure_waits(h, f.x, f.m, f.b),
        sure_out(h, f.g, i, d, x),
    ensures
        on_addr(f.m, p, x) && waits_for(val(f.y, p), d, full_dgram(h, f.g[i])),
{
    let (b, g) = (f.b, f.g);
    assert(b.is_prefix_of(g)) by {
        reveal(transmit_told);
    }
    if i < b.len() {
        lemma_sure_cut(h, b, g, i, d, x);
        assert(exists|p: PathId| #[trigger] on_addr(f.m, p, x) && waits_for(val(f.x, p), d, full_dgram(h, b[i]))) by {
            reveal(sure_waits);
        }
        let p = choose|p: PathId| #[trigger] on_addr(f.m, p, x) && waits_for(val(f.x, p), d, full_dgram(h, b[i]));
        lemma_sends_path(h, f, p);
        p
    } else {
        assert(asks_at(h, g, i, d, x));
        assert(exists|z: int| 0 <= z < f.k && #[trigger] f.sent_as(g[i], z)) by {
            reveal(transmit_told);
        }
        let z = choose|z: int| 0 <= z < f.k && #[trigger] f.sent_as(g[i], z);
        let p = f.ps[z];
        assert(f.there(h, z)) by {
            reveal(transmit_told);
        }
        assert(dg_asks(f.dg(z), d));
        lemma_sends_path(h, f, p);
        let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
        assert(asked_on(f.x.paths.paths, f.y.paths.paths, p, f.dg(z), d) && sent_len(h, f.n0, f.y.v_out_log(), f.x.v_out_log().len() as int, z)) by {
            reveal(transmit_told);
            reveal(sent_vals);
            assert(dg_asks(f.y.v_out_log()[f.x.v_out_log().len() as int + z], d));
        }
        let k = choose|k: int| t.len() <= k < u.len() && asked_by(#[trigger] u[k], f.dg(z)) && u[k]->Asked_data@ == d;
        lemma_asks_val(t, u, k);
        p
    }
}

/// A challenge in 1200 bytes that a path waits on: it did before, or some act sent it just now.
#[verifier::spinoff_prover]
proof fn lemma_sends_full(h: Seq<Ev>, f: Sends, p: PathId)
    requires
        transmit_told(h, f),
        full_waits(h, f.x, f.m, f.b),
        f.m.contains_key(p),
        !val(f.y, p).owed,
        val(f.y, p).challenge matches Some(c) && c.2,
    ensures
        full_out(h, f.g, (val(f.y, p).challenge->0).0@, f.m[p]),
{
    let (b, g, x) = (f.b, f.g, f.m[p]);
    let c = val(f.y, p).challenge->0;
    assert(b.is_prefix_of(g) && still_from(g, b.len() as int)) by {
        reveal(transmit_told);
    }
    lemma_sends_path(h, f, p);
    let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
    if val(f.x, p).challenge is Some && !val(f.x, p).owed {
        assert(full_out(h, b, c.0@, x)) by {
            reveal(full_waits);
        }
        reveal(full_out);
        let i = choose|i: int| #[trigger] out_at(h, b, i, c.0@, x) && full_dgram(h, b[i]);
        lemma_cut(b, g, i);
        lemma_out_grows(h, b, g, i, c.0@, x);
    } else {
        lemma_sends_val(t, u);
        let k = choose|k: int| t.len() <= k < u.len() && (#[trigger] u[k]) is Asked;
        lemma_asks_val(t, u, k);
        assert(exists|z: int| 0 <= z < f.k && #[trigger] f.ps[z] == p && asked_by(u[k], f.dg(z))) by {
            reveal(transmit_told);
            reveal(sent_vals);
        }
        let z = choose|z: int| 0 <= z < f.k && #[trigger] f.ps[z] == p && asked_by(u[k], f.dg(z));
        assert(f.there(h, z) && sent_len(h, f.n0, f.y.v_out_log(), f.x.v_out_log().len() as int, z) && f.has_act(z)) by {
            reveal(transmit_told);
            reveal(sent_vals);
        }
        let n = choose|n: int| b.len() <= n < g.len() && #[trigger] f.sent_as(g[n], z);
        assert(asks_at(h, g, n, c.0@, x));
        assert(out_at(h, g, n, c.0@, x));
        reveal(full_out);
    }
}

/// What a transmit leaves as it was: what was proved, and what of the sizes is known.
#[verifier::spinoff_prover]
proof fn lemma_sends_known(h: Seq<Ev>, f: Sends)
    requires
        transmit_told(h, f),
        conn_proved(h, f.x, f.m, f.b),
    ensures
        valid_told(h, f.y, f.m, f.g),
        full_told(h, f.y, f.m, f.g),
        small_told(h, f.y, f.m, f.g),
{
    hide(proven);
    hide(carried_full);
    hide(small_at);
    let (b, g) = (f.b, f.g);
    assert(b.is_prefix_of(g) && still_from(g, b.len() as int)) by {
        reveal(transmit_told);
    }
    assert forall|p: PathId| #[trigger] f.m.contains_key(p) implies {
        &&& val(f.y, p).state is Validated ==> proven(h, g, f.m[p])
        &&& val(f.y, p).mtu_ok ==> carried_full(h, g, f.m[p])
        &&& val(f.y, p).mtu_failed ==> exists|n: int| #[trigger] small_at(h, g, n, f.m[p])
    } by {
        lemma_sends_path(h, f, p);
        reveal(valid_told);
        reveal(full_told);
        reveal(small_told);
        if val(f.y, p).state is Validated {
            lemma_proven_more(h, b, g, f.m[p]);
        }
        if val(f.y, p).mtu_ok {
            lemma_full_grows(h, b, g, f.m[p]);
        }
        if val(f.y, p).mtu_failed {
            let n = choose|n: int| #[trigger] small_at(h, b, n, f.m[p]);
            lemma_small_grows(h, b, g, n, f.m[p]);
        }
    }
    reveal(valid_told);
    reveal(full_told);
    reveal(small_told);
}

/// Only an act that opened a packet proves an address.
proof fn lemma_proof_old(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, n: int, x: Addr)
    requires
        b.is_prefix_of(g),
        still_from(g, b.len() as int),
        proves_sure(h, g, n, x),
    ensures
        n < b.len() && proves_sure(h, b, n, x),
{
    assert(g[n] is Opened);
    lemma_proof_cut(h, b, g, n, x);
}

#[verifier::spinoff_prover]
proof fn lemma_sends_sure(h: Seq<Ev>, f: Sends)
    requires
        transmit_told(h, f),
        conn_proved(h, f.x, f.m, f.b),
    ensures
        sure_proved(h, f.y, f.m, f.g),
        in_order(h, f.y, f.m, f.g),
{
    hide(proves_sure);
    hide(proves_at);
    let (b, g) = (f.b, f.g);
    assert(b.is_prefix_of(g) && still_from(g, b.len() as int) && f.y.paths.paths.hist_spec() == f.x.paths.paths.hist_spec()) by {
        reveal(transmit_told);
        reveal(sent_vals);
    }
    assert forall|x: Addr| #[trigger] proven_sure(h, g, x) implies exists|p: PathId| #[trigger] on_addr(f.m, p, x) && val(f.y, p).state is Validated by {
        let n = choose|n: int| #[trigger] proves_sure(h, g, n, x);
        lemma_proof_old(h, b, g, n, x);
        assert(proven_sure(h, b, x));
        reveal(sure_proved);
        let p = choose|p: PathId| #[trigger] on_addr(f.m, p, x) && val(f.x, p).state is Validated;
        lemma_sends_path(h, f, p);
    }
    reveal(sure_proved);
    let s = f.y.paths.paths.hist_spec();
    assert forall|p: PathId, q: PathId| #[trigger] ahead(s, p, q) implies f.m.contains_key(p) && f.m.contains_key(q) && proved_by(h, g, f.m[p], f.m[q]) by {
        reveal(in_order);
        reveal(proved_by);
        assert(proved_by(h, b, f.m[p], f.m[q]));
        assert forall|n: int| #[trigger] proves_sure(h, g, n, f.m[p]) implies exists|i: int| i >= n && #[trigger] proves_at(h, g, i, f.m[q]) by {
            lemma_proof_old(h, b, g, n, f.m[p]);
            let i = choose|i: int| i >= n && #[trigger] proves_at(h, b, i, f.m[q]);
            assert(i < b.len()) by {
                reveal(proves_at);
            }
            lemma_proves_grows(h, b, g, i, f.m[q]);
        }
    }
    reveal(in_order);
}

#[verifier::spinoff_prover]
proof fn lemma_sends_size(h: Seq<Ev>, f: Sends)
    requires
        transmit_told(h, f),
        conn_proved(h, f.x, f.m, f.b),
    ensures
        sure_full(h, f.y, f.m, f.g),
        small_known(h, f.y, f.m, f.g),
{
    hide(sure_answer);
    let (b, g) = (f.b, f.g);
    assert(b.is_prefix_of(g) && still_from(g, b.len() as int)) by {
        reveal(transmit_told);
    }
    assert forall|x: Addr| #[trigger] carried_sure(h, g, x) implies exists|p: PathId| #[trigger] on_addr(f.m, p, x) && val(f.y, p).mtu_ok by {
        let n = choose|n: int| #[trigger] proves_sure(h, g, n, x) && crate::proved_step::carries_at(h, g, n, x);
        lemma_carries_old(h, b, g, n, x);
        assert(carried_sure(h, b, x));
        reveal(sure_full);
        let p = choose|p: PathId| #[trigger] on_addr(f.m, p, x) && val(f.x, p).mtu_ok;
        lemma_sends_path(h, f, p);
    }
    reveal(sure_full);
    assert forall|x: Addr| #[trigger] small_sure(h, g, x) implies exists|p: PathId| #[trigger] on_addr(f.m, p, x) && val(f.y, p).mtu_failed by {
        let n = choose|n: int| #[trigger] small_sure_at(h, g, n, x);
        assert(g[n] is Lapsed);
        lemma_small_cut(h, b, g, n, x);
        assert(small_sure(h, b, x));
        reveal(small_known);
        let p = choose|p: PathId| #[trigger] on_addr(f.m, p, x) && val(f.x, p).mtu_failed;
        lemma_sends_path(h, f, p);
    }
    reveal(small_known);
}

/// The proof of a size was one before.
#[verifier::spinoff_prover]
proof fn lemma_carries_old(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, n: int, x: Addr)
    requires
        b.is_prefix_of(g),
        still_from(g, b.len() as int),
        proves_sure(h, g, n, x) && crate::proved_step::carries_at(h, g, n, x),
    ensures
        carried_sure(h, b, x),
{
    hide(sure_answer);
    lemma_proof_old(h, b, g, n, x);
    lemma_cut(b, g, n);
    if !(g[n]->Opened_p.kind is Handshake && ev_peer(h[g[n]->Opened_at]) == x) {
        let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] sure_answer(h, g, n, i, d, x) && full_dgram(h, g[i]);
        lemma_answer_cut(h, b, g, n, i, d, x);
        assert(sure_answer(h, b, n, i, d, x) && full_dgram(h, b[i]));
    }
    assert(proves_sure(h, b, n, x));
}

/// All of it.
#[verifier::spinoff_prover]
pub proof fn lemma_sends_proved(h: Seq<Ev>, f: Sends)
    requires
        transmit_told(h, f),
        conn_proved(h, f.x, f.m, f.b),
    ensures
        conn_proved(h, f.y, f.m, f.g),
{
    hide(sure_out);
    lemma_sends_known(h, f);
    lemma_sends_sure(h, f);
    lemma_sends_size(h, f);
    assert(sure_waits(h, f.y, f.m, f.g)) by {
        assert forall|i: int, d: Seq<u8>, x: Addr| #[trigger] sure_out(h, f.g, i, d, x) implies exists|p: PathId| #[trigger] on_addr(f.m, p, x) && waits_for(
            val(f.y, p),
            d,
            full_dgram(h, f.g[i]),
        ) by {
            let p = lemma_sends_wait(h, f, i, d, x);
            assert(on_addr(f.m, p, x));
        }
        reveal(sure_waits);
    }
    assert(full_waits(h, f.y, f.m, f.g)) by {
        assert forall|p: PathId| #[trigger] f.m.contains_key(p) && !val(f.y, p).owed && (val(f.y, p).challenge matches Some(c) && c.2) implies full_out(
            h,
            f.g,
            (val(f.y, p).challenge->0).0@,
            f.m[p],
        ) by {
            lemma_sends_full(h, f, p);
        }
        reveal(full_waits);
    }
    assert(starts_two(f.y, f.m)) by {
        reveal(starts_two);
        assert forall|p: PathId, n: int| 0 <= n < tr(f.y.paths.paths, p).len() && #[trigger] tr(f.y.paths.paths, p)[n] is Started implies two_known(f.m) by {
            lemma_sends_path(h, f, p);
            assert(tr(f.x.paths.paths, p)[n] == tr(f.y.paths.paths, p)[n]);
        }
    }
}

} // verus!
