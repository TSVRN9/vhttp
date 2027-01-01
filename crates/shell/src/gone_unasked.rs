//! A connection whose client stayed at one address never sent a PATH_CHALLENGE (`master::asked_ever`): it has one path, the client
//! answered nothing there, and quic starts no validation on such a path (`Paths::lemma_lone_unasked`; RFC 9000 §8.2.1, §14.1: the
//! handshake that validated it showed its 1200 bytes). So no drop of its state is excused by a path that failed (`master::failed_shut`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{addrs_apart, amp_told, ev_at};
use crate::asks::asks_told;
use crate::echoes::hits;
use crate::exact::*;
use crate::gone_home::{all_at, lemma_addrs_home, lemma_stayed_to};
use crate::gone_told::run_told;
use crate::stand::lemma_sent_in;
use crate::home::*;
use crate::home_rtt::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::chals_by::asked_n;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
use quic::datagram::{PathId, SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::trs_lawful;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_credit::plain_frames;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{answers as answers_to, backed};
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::rx_told;
use crate::credit::bare;
use quic::frame::SpecFrame;
use quic::route::ConnId;

verus! {

/// Asks that never were: a history without one has sent none.
proof fn lemma_asked_none(t: Seq<quic::amp::AmpEv>, y: Seq<u8>)
    requires
        forall|i: int| 0 <= i < t.len() ==> !(#[trigger] t[i] is Asked),
    ensures
        asked_n(t, y) == 0,
    decreases t.len(),
{
    if t.len() > 0 {
        let d = t.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies !(#[trigger] d[i] is Asked) by {
            assert(d[i] == t[i]);
        }
        lemma_asked_none(d, y);
        assert(!(t[t.len() - 1] is Asked));
    }
}

/// A frame there is counted.
proof fn lemma_hit_there(fs: Seq<Fr>, i: int)
    requires
        0 <= i < fs.len(),
    ensures
        hits(fs, fs[i].f, fs[i].peer) > 0,
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        assert(fs.drop_last()[i] == fs[i]);
        lemma_hit_there(fs.drop_last(), i);
    }
}

/// A frame of a packet is among the packets' frames.
proof fn lemma_frame_in(ps: Seq<SpecPlain>, n: int, f: SpecFrame)
    requires
        0 <= n < ps.len(),
        ps[n].frames.contains(f),
    ensures
        plain_frames(ps).contains(f),
    decreases ps.len(),
{
    let (b, u) = (plain_frames(ps.drop_last()), ps.last().frames);
    if n < ps.len() - 1 {
        assert(ps.drop_last()[n] == ps[n]);
        lemma_frame_in(ps.drop_last(), n, f);
        let i = choose|i: int| 0 <= i < b.len() && b[i] == f;
        assert((b + u)[i] == f);
    } else {
        let i = choose|i: int| 0 <= i < u.len() && u[i] == f;
        assert((b + u)[b.len() + i] == f);
    }
}

/// The one path of a slot whose client stayed at `x` asked nothing.
#[verifier::spinoff_prover]
proof fn lemma_path_unasked(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, x: Addr, p: PathId, y: Seq<u8>)
    requires
        q.h3s.conn.paths.paths.wf(),
        amp_told(h, o, j, n, a, q, m),
        homebody(h, a, x),
        q.h3s.conn.paths.paths.has(p),
        forall|r: PathId| #[trigger] q.h3s.conn.paths.paths.ever(r) ==> r == p,
    ensures
        asked_n(tr(q.h3s.conn.paths.paths, p), y) == 0,
{
    let c = q.h3s.conn;
    let ps = c.paths.paths;
    assert(rx_told(q) && bare(frames_in(h, a)) == plain_frames(rx_pkts(c))) by {
        reveal(amp_told);
    }
    let t = tr(ps, p);
    assert(ps.ever(p));
    assert(t == ps.amp_trace(p));
    assert forall|e: int| 0 <= e < t.len() implies !(#[trigger] t[e] is Answered) by {
        assert(ev_at(h, a, c.rx_log, p, t[e], m)) by {
            reveal(amp_told);
        }
        if t[e] is Answered {
            assert(backed(c.rx_log, p, t[e]));
            let d = t[e]->Answered_0@;
            let f = SpecFrame::PathResponse(d);
            let v = choose|v: int| 0 <= v < c.rx_log.len() && #[trigger] answers_to(c.rx_log[v], d);
            assert(rx_pkts(c)[v].frames.contains(f));
            lemma_frame_in(rx_pkts(c), v, f);
            let u = choose|u: int| 0 <= u < plain_frames(rx_pkts(c)).len() && plain_frames(rx_pkts(c))[u] == f;
            assert(bare(frames_in(h, a))[u] == f);
            let z = crate::answers::lemma_frame_from(h, a, u);
            assert(home_act(h, a[z.0], x)) by {
                reveal(homebody);
            }
            assert(false);
        }
    }
    ps.lemma_lone_unasked(p);
    lemma_asked_none(t, y);
}

/// A state whose slot's addresses are all `x`, of a life that stayed there: its acts `a` sent no PATH_CHALLENGE.
#[verifier::spinoff_prover]
proof fn lemma_none_sent(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, x: Addr)
    requires
        q.h3s.conn.paths.paths.wf(),
        amp_told(h, o, j, n, a, q, m),
        homebody(h, a, x),
        forall|p: PathId| #[trigger] m.contains_key(p) ==> m[p] == x,
    ensures
        !asked_ever(h, a),
{
    let ps = q.h3s.conn.paths.paths;
    // one address, so one path: the active one
    let z = ps.active_spec();
    ps.lemma_wf();
    assert(ps.has(z) && ps.ever(z));
    assert forall|p: PathId| #[trigger] ps.ever(p) implies p == z by {
        assert(m.contains_key(p) && m.contains_key(z) && addrs_apart(m)) by {
            reveal(amp_told);
        }
    }
    assert forall|i: int| 0 <= i < frames_out(h, a).len() implies !((#[trigger] frames_out(h, a)[i]).f is PathChallenge) by {
        if frames_out(h, a)[i].f is PathChallenge {
            let y = frames_out(h, a)[i].f->PathChallenge_0;
            let to = frames_out(h, a)[i].peer;
            let f = SpecFrame::PathChallenge(y);
            assert(frames_out(h, a)[i].f == f);
            lemma_hit_there(frames_out(h, a), i);
            assert(asks_told(h, a, q.h3s.conn, m)) by {
                reveal(amp_told);
            }
            reveal(asks_told);
            if forall|p: PathId| #[trigger] m.contains_key(p) ==> m[p] != to {
                assert(hits(frames_out(h, a), f, to) == 0);
            } else {
                let p = choose|p: PathId| #[trigger] m.contains_key(p) && m[p] == to;
                assert(hits(frames_out(h, a), f, m[p]) <= asked_n(tr(ps, p), y));
                if ps.ever(p) {
                    lemma_path_unasked(h, o, j, n, a, q, m, x, p, y);
                } else {
                    assert(tr(ps, p).len() == 0);
                }
                assert(false);
            }
        }
    }
}

/// Which slot's transmit the send `i` of unit `k` was.
#[verifier::spinoff_prover]
proof fn lemma_sender(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, j: int, n: int, k: int, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        crate::stand::sent_in(run, units, l, j, n, k, i),
    ensures
        ({
            let (c, w) = (units[k]->Transmit_slot, led_of(run, units, k).0);
            &&& 0 <= k < units.len() && run[k].slots.contains_key(c)
            &&& w.who.contains_key(c) && w.who[c] == j && 0 <= j < w.ls.len()
        }),
{
    hide(server_ok_run);
    reveal(crate::stand::sent_in);
    lemma_led_heard(h, cfg, run, units, k);
    let (c, w) = (units[k]->Transmit_slot, led_of(run, units, k).0);
    assert(w.who.dom().contains(c));
}

#[verifier::spinoff_prover]
proof fn lemma_stayed_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
    ensures
        stayed(h, led_of(run, units, k).0, j, x),
{
    hide(server_ok_run);
    lemma_stayed_to(h, cfg, run, units, k, units.len() as int, j, x);
}

/// At a view, a slot of a life that stayed at `x` to the end holds no other address.
#[verifier::spinoff_prover]
proof fn lemma_addrs_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
    ensures
        crate::gone_home::all_at(run[k].slots[c], x),
{
    hide(led_of);
    hide(server_ok_run);
    hide(run_ok);
    lemma_stayed_then(h, cfg, run, units, k, j, x);
    lemma_addrs_home(h, cfg, run, units, k, c, x);
}

/// Send `i` of unit `k` left a state that tells the acts up to the `n`th, which is that send: from a slot whose addresses
/// are all `x`, those acts sent no PATH_CHALLENGE.
#[verifier::spinoff_prover]
proof fn lemma_after_send(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, j: int, n: int, k: int, i: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        crate::stand::sent_in(run, units, l, j, n, k, i),
        0 <= n < l.acts.len(),
        homebody(h, l.acts.take(n + 1), x),
        all_at(run[k].slots[units[k]->Transmit_slot], x),
    ensures
        !asked_ever(h, l.acts.take(n + 1)),
{
    hide(server_ok_run);
    crate::asks::lemma_amp_after(h, cfg, run, units, l, j, n, k, i);
    let (c, now) = (units[k]->Transmit_slot, units[k]->Transmit_now);
    let q = crate::recovered::chain_of(run[k], c, now, run[k + 1]).0[i + 1];
    assert(q.h3s.conn.paths.paths.wf()) by {
        reveal(trs_lawful);
    }
    assert(l.acts.take(n).push(l.acts[n]) =~= l.acts.take(n + 1));
    let m = run[k].slots[c].addrs;
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies m[p] == x by {}
    lemma_none_sent(h, led_of(run, units, k).0.owner, j, run[k].hist.len() as int, l.acts.take(n + 1), q, m, x);
}

/// The acts of a life that stayed at `x`, up to a datagram sent in unit `k`, sent no PATH_CHALLENGE.
#[verifier::spinoff_prover]
proof fn lemma_unasked_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int, x: Addr, k: int, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        crate::stand::sent_in(run, units, ls[j], j, n, k, i),
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        homebody(h, ls[j].acts.take(n + 1), x),
    ensures
        !asked_ever(h, ls[j].acts.take(n + 1)),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    lemma_sender(h, cfg, run, units, ls[j], j, n, k, i);
    lemma_addrs_then(h, cfg, run, units, k, j, units[k]->Transmit_slot, x);
    lemma_after_send(h, cfg, run, units, ls[j], j, n, k, i, x);
}

/// The acts of a life that stayed at `x` sent no PATH_CHALLENGE, the first `m` of them for any `m`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unasked_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, m: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        0 <= m <= ls[j].acts.len(),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        homebody(h, ls[j].acts, x),
    ensures
        !asked_ever(h, ls[j].acts.take(m)),
    decreases m,
{
    hide(server_ok_run);
    hide(run_ok);
    let a = ls[j].acts.take(m);
    if m == 0 {
        assert(frames_out(h, a) =~= Seq::<Fr>::empty());
    } else if ls[j].acts[m - 1] is Sent {
        let (k, i) = lemma_sent_in(h, cfg, run, units, ls, j, m - 1);
        lemma_home_take(h, a, ls[j].acts, x);
        lemma_unasked_at(h, cfg, run, units, ls, j, m - 1, x, k, i);
    } else {
        lemma_unasked_first(h, cfg, run, units, ls, j, m - 1, x);
        assert(a.drop_last() =~= ls[j].acts.take(m - 1));
        assert(a.last() == ls[j].acts[m - 1]);
        assert(frames_out(h, a) =~= frames_out(h, a.drop_last()));
    }
}

/// So before its state was dropped no path of it had failed.
pub proof fn lemma_unfailed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ls),
        ls == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ls.len(),
        ls[j].acts.len() > 0,
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
    ensures
        !failed_shut(h, cfg, ls[j], ls[j].acts.drop_last()),
        !asked_ever(h, ls[j].acts.drop_last()),
{
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert(homebody(h, ls[j].acts, x)) by {
        reveal(stayed);
    }
    lemma_unasked_first(h, cfg, run, units, ls, j, ls[j].acts.len() - 1, x);
    assert(ls[j].acts.drop_last() =~= ls[j].acts.take(ls[j].acts.len() - 1));
    reveal(failed_shut);
}

/// A frame of one packet of `ps` is one of the frames that `ps` sent.
proof fn lemma_frame_sent(now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int, f: SpecFrame) -> (n: int)
    requires
        0 <= j < ps.len(),
        ps[j].frames.contains(f),
    ensures
        0 <= n < frames_of(now, to, ps).len() && frames_of(now, to, ps)[n].f == f,
    decreases ps.len(),
{
    let head = frames_of(now, to, ps.drop_last());
    let tail = frs(ps.last().kind, ps.last().pn, now, to, ps.last().frames);
    assert(frames_of(now, to, ps) == head + tail);
    if j == ps.len() - 1 {
        let k = choose|k: int| 0 <= k < ps[j].frames.len() && ps[j].frames[k] == f;
        assert(tail[k].f == f);
        assert((head + tail)[head.len() + k] == tail[k]);
        head.len() + k
    } else {
        assert(ps.drop_last()[j] == ps[j]);
        let n = lemma_frame_sent(now, to, ps.drop_last(), j, f);
        assert((head + tail)[n] == head[n]);
        n
    }
}

/// A challenge that an act sent is one the life sent.
proof fn lemma_ask_sent(h: Seq<Ev>, a: Seq<Act>, i: int, d: Seq<u8>, x: Addr) -> (n: int)
    requires
        asks_at(h, a, i, d, x),
    ensures
        0 <= n < frames_out(h, a).len() && frames_out(h, a)[n].f == SpecFrame::PathChallenge(d),
    decreases a.len(),
{
    let head = frames_out(h, a.drop_last());
    let tail = match a.last() {
        Act::Sent { at, ps, .. } => frames_of(ev_now(h[at]), ev_peer(h[at]), ps),
        _ => Seq::empty(),
    };
    assert(frames_out(h, a) == head + tail);
    if i == a.len() - 1 {
        let (at, ps) = (a[i]->Sent_at, a[i]->Sent_ps);
        let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).frames.contains(SpecFrame::PathChallenge(d));
        let n = lemma_frame_sent(ev_now(h[at]), ev_peer(h[at]), ps, j, SpecFrame::PathChallenge(d));
        assert((head + tail)[head.len() + n] == tail[n]);
        head.len() + n
    } else {
        assert(a.drop_last()[i] == a[i]);
        let n = lemma_ask_sent(h, a.drop_last(), i, d, x);
        assert((head + tail)[n] == head[n]);
        n
    }
}

/// Acts that sent no PATH_CHALLENGE have none without an answer.
pub proof fn lemma_unsent_unasked(h: Seq<Ev>, a: Seq<Act>)
    requires
        !asked_ever(h, a),
    ensures
        !asked_path(h, a),
{
    if asked_path(h, a) {
        let (i, d, x) = choose|i: int, d: Seq<u8>, x: Addr| #[trigger] asks_open(h, a, i, d, x) && newest_ask(h, a, i, x);
        let n = lemma_ask_sent(h, a, i, d, x);
        assert(frames_out(h, a)[n].f is PathChallenge);
    }
}

} // verus!
