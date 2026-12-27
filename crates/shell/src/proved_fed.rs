//! `proved::conn_proved` over a unit that sends nothing: a packet that proved an address, the timer that gave up waits, or neither (RFC 9000
//! §8.2.3, §8.2.4, §9.3.2, §14.2; carryover mm-path-act).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::answered::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::proved::*;
use crate::roads::{lemma_plains_take, plains};
use crate::slot_paths::addrs_apart;
use crate::waited::*;
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::echoes::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{ahead, asked_of, hist_ran, is_note, noted, restarts, size_open, starts_by, tr, tr_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_left::{paths_left, unexpired};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_out::*;
use quic::api_spec::path_run::*;
use quic::datagram::{PathId, SpecPlain};
use quic::frame::SpecFrame;
use quic::path::PathState;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::followed::rx_ends;

verus! {

// =====================================================================================================================
// The history of one path
// =====================================================================================================================

/// Of the events `u` none from the `lo`th on sent a challenge.
pub open spec fn unasked(u: Seq<AmpEv>, lo: int) -> bool {
    forall|n: int| lo <= n < u.len() ==> !((#[trigger] u[n]) is Asked)
}

/// A challenge that waits after `u` waited before, if none was sent since.
pub proof fn lemma_out_was(u: Seq<AmpEv>, lo: int)
    requires
        run_may(u),
        0 <= lo <= u.len(),
        unasked(u, lo),
        val_run(u).challenge is Some && !val_run(u).owed,
    ensures
        val_run(u.take(lo)).challenge == val_run(u).challenge,
        !val_run(u.take(lo)).owed,
{
    let i = lemma_asked(u);
    assert(i < lo);
    lemma_challenge_still(u, lo);
}

/// A path found too small stays so until the client proves it again.
pub proof fn lemma_failed_kept(t: Seq<AmpEv>, u: Seq<AmpEv>)
    requires
        tr_grew(t, u),
        val_run(t).mtu_failed,
        forall|n: int| t.len() <= n < u.len() ==> !is_note(#[trigger] u[n]),
    ensures
        val_run(u).mtu_failed,
    decreases u.len(),
{
    if u.len() == t.len() {
        assert(u =~= t);
    } else {
        let v = u.drop_last();
        assert forall|n: int| t.len() <= n < v.len() implies !is_note(#[trigger] v[n]) by {
            assert(v[n] == u[n]);
        }
        lemma_failed_kept(t, v);
        assert(!is_note(u[u.len() - 1]));
    }
}

/// The timer gave up a wait on a validated path that did not carry 1200 bytes: it is too small.
pub proof fn lemma_failed_by(t: Seq<AmpEv>, u: Seq<AmpEv>, n: int)
    requires
        tr_grew(t, u),
        t.len() <= n < u.len(),
        u[n] is Expired,
        forall|n: int| t.len() <= n < u.len() ==> !is_note(#[trigger] u[n]),
        val_run(t).state is Validated && !val_run(t).mtu_ok,
    ensures
        val_run(u).mtu_failed,
{
    let v = u.take(n);
    assert(tr_grew(t, v));
    lemma_proved_kept(t, v);
    lemma_unfull(t, v);
    let w = u.take(n + 1);
    assert(w.drop_last() =~= v);
    assert(tr_grew(w, u));
    lemma_failed_kept(w, u);
}

/// A path is validated, and carries 1200 bytes, only once the client proves it.
pub proof fn lemma_unfull(t: Seq<AmpEv>, u: Seq<AmpEv>)
    requires
        tr_grew(t, u),
        forall|n: int| t.len() <= n < u.len() ==> !is_note(#[trigger] u[n]),
    ensures
        val_run(u).mtu_ok ==> val_run(t).mtu_ok,
        val_run(u).state is Validated ==> val_run(t).state is Validated,
    decreases u.len(),
{
    if u.len() == t.len() {
        assert(u =~= t);
    } else {
        let v = u.drop_last();
        assert forall|n: int| t.len() <= n < v.len() implies !is_note(#[trigger] v[n]) by {
            assert(v[n] == u[n]);
        }
        lemma_unfull(t, v);
        assert(!is_note(u[u.len() - 1]));
    }
}

/// A path that asked, or that an answer proved without its size, had a validation begun.
pub proof fn lemma_begun(t: Seq<AmpEv>) -> (n: int)
    requires
        run_may(t),
        val_run(t).challenge is Some || val_run(t).state is Validated && !val_run(t).mtu_ok,
    ensures
        0 <= n < t.len(),
        t[n] is Started,
    decreases t.len(),
{
    let v = t.drop_last();
    if t.last() is Started {
        t.len() - 1
    } else {
        let n = lemma_begun(v);
        assert(v[n] == t[n]);
        n
    }
}

// =====================================================================================================================
// What a unit is to its slot, once more
// =====================================================================================================================

/// The timer gave up a wait on path `p`.
pub open spec fn gave_up(f: Fed, p: PathId) -> bool {
    exists|n: int| tr(f.x.paths.paths, p).len() <= n < tr(f.y.paths.paths, p).len() && (#[trigger] tr(f.y.paths.paths, p)[n]) is Expired
}

/// The packet has no answer to a challenge.
pub open spec fn answerless(p: SpecPlain) -> bool {
    forall|i: int| 0 <= i < p.frames.len() ==> !((#[trigger] p.frames[i]) is PathResponse)
}

/// Act `n` of the unit: it sent nothing; a packet came from the address of the unit's path, and only a 1-RTT packet has an answer (RFC 9000
/// §12.4); the act that says where the connection is follows a packet or the timer's act, and that one is the unit's first.
pub open spec fn act_by(h: Seq<Ev>, f: Fed, n: int) -> bool {
    let (y, lo) = (f.g[n], f.b.len());
    &&& !(y is Sent)
    &&& y matches Act::Opened { at, p, .. } ==> (f.path matches Some(q) && on_addr(f.m2, q, ev_peer(h[at]))) && (p.kind is OneRtt || answerless(p))
    &&& y is Path ==> n > lo && (f.g[n - 1] is Opened || f.of != ISet::<Addr>::empty())
    &&& y is Lapsed ==> n == lo && f.of != ISet::<Addr>::empty()
}

#[verifier::opaque]
pub open spec fn acts_by(h: Seq<Ev>, f: Fed) -> bool {
    forall|n: int| f.b.len() <= n < f.g.len() ==> #[trigger] act_by(h, f, n)
}

/// The acts name the path that the connection is on.
#[verifier::opaque]
pub open spec fn ends_named(h: Seq<Ev>, f: Fed) -> bool {
    let (p, q) = (f.x.paths.paths.active_spec(), f.y.paths.paths.active_spec());
    &&& f.m.contains_key(p) && f.m2.contains_key(q)
    &&& f.b.len() > 0 ==> on_path(h, f.b) == f.m[p]
    &&& on_path(h, f.g) == f.m2[q]
}

/// The timer's act names the addresses of the waits it gave up, and a unit with that act did nothing else to a path.
#[verifier::opaque]
pub open spec fn waits_over(f: Fed) -> bool {
    &&& forall|p: PathId| #[trigger] gave_up(f, p) && two_known(f.m) ==> f.m.contains_key(p) && f.of.contains(f.m[p])
    &&& f.of != ISet::<Addr>::empty() ==> {
        &&& 0 < f.b.len() < f.g.len() && f.g[f.b.len() as int] == (Act::Lapsed { of: f.of })
        &&& forall|p: PathId, n: int| tr(f.x.paths.paths, p).len() <= n < tr(f.y.paths.paths, p).len() ==> (#[trigger] tr(f.y.paths.paths, p)[n]) is Expired
    }
    &&& forall|z: Addr| #[trigger] f.of.contains(z) ==> exists|p: PathId| #[trigger] on_addr(f.m, p, z) && gave_up(f, p)
}

/// The slot has an address for each path there ever was.
pub open spec fn all_held(k: SpecConn, m: Map<PathId, Addr>) -> bool {
    forall|p: PathId| #[trigger] k.paths.paths.ever(p) ==> m.contains_key(p) && k.paths.paths.has(p)
}

pub open spec fn fed_more(h: Seq<Ev>, f: Fed) -> bool {
    &&& fed_told(h, f)
    &&& conn_waited(h, f.x, f.m, f.b)
    &&& addrs_apart(f.m2)
    // (a new connection's first datagram answers nothing)
    &&& f.b.len() > 0 ==> rx_ends(f.x, f.y)
    &&& all_held(f.x, f.m) && all_held(f.y, f.m2)
    &&& acts_by(h, f)
    &&& ends_named(h, f)
    &&& waits_over(f)
}

// ---- what follows at once

/// The basics of `f`.
pub proof fn lemma_basics(h: Seq<Ev>, f: Fed)
    requires
        fed_more(h, f),
    ensures
        f.b.is_prefix_of(f.g),
        undropped(f.g, f.b.len() as int),
        addrs_apart(f.m) && addrs_apart(f.m2),
        forall|p: PathId| #[trigger] f.m.contains_key(p) ==> f.m2.contains_key(p) && f.m2[p] == f.m[p],
        trs_lawful(f.x) && trs_lawful(f.y),
        conn_fed(f.x, f.y, f.path, f.len),
        asks_fed(f.x, f.y),
        plains(f.b) == f.x.rx_log.map_values(|x: RxPkt| x.p),
        plains(f.g) == f.y.rx_log.map_values(|x: RxPkt| x.p),
        f.x.rx_log.len() <= f.y.rx_log.len(),
        f.y.v_phase_spec() is Open,
{
    reveal(fed_told);
    reveal(new_said);
    reveal(conn_fed);
}

/// ... and of path `p`.
pub proof fn lemma_trace(h: Seq<Ev>, f: Fed, p: PathId)
    requires
        fed_more(h, f),
    ensures
        tr_grew(tr(f.x.paths.paths, p), tr(f.y.paths.paths, p)),
        tr(f.y.paths.paths, p).take(tr(f.x.paths.paths, p).len() as int) == tr(f.x.paths.paths, p),
        run_may(tr(f.x.paths.paths, p)) && run_may(tr(f.y.paths.paths, p)),
        unasked(tr(f.y.paths.paths, p), tr(f.x.paths.paths, p).len() as int),
        tr(f.x.paths.paths, p).len() > 0 ==> f.m.contains_key(p),
        tr(f.y.paths.paths, p).len() > 0 ==> f.m2.contains_key(p),
        forall|n: int| tr(f.x.paths.paths, p).len() <= n < tr(f.y.paths.paths, p).len() && #[trigger] restarts(tr(f.y.paths.paths, p), n) ==> p
            == f.x.paths.paths.active_spec() && p != f.y.paths.paths.active_spec(),
{
    lemma_basics(h, f);
    let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
    assert(tr_grew(t, u) && unasked(u, t.len() as int)) by {
        reveal(conn_fed);
        assert forall|n: int| t.len() <= n < u.len() implies !((#[trigger] u[n]) is Asked) by {
            assert(!quic::api_spec::conn_on::of_send(u[n]));
        }
    }
    assert(u.take(t.len() as int) =~= t);
    assert(run_may(t) && run_may(u)) by {
        reveal(trs_lawful);
    }
    assert forall|n: int| t.len() <= n < u.len() && #[trigger] restarts(u, n) implies p == f.x.paths.paths.active_spec() && p != f.y.paths.paths.active_spec() by {
        reveal(conn_fed);
        reveal(paths_left);
        assert(asked_of(f.x.paths.paths, f.y.paths.paths) == Some(p));
    }
}

/// A path's own word for the challenge it waits on.
pub proof fn lemma_as_path(k: SpecConn, p: PathId, d: [u8; 8])
    requires
        trs_lawful(k),
        k.paths.paths.has(p),
    ensures
        asked_out(k, p, d) == waits_for(val(k, p), d@, false),
        val_of(k.paths.paths.path(p)) == val(k, p),
{
    let ps = k.paths.paths;
    assert(path_ran(ps.path(p))) by {
        reveal(trs_lawful);
        ps.lemma_wf();
        assert(quic::path::path_ok(ps.path(p)));
    }
    reveal(path_ran);
    if waits_for(val(k, p), d@, false) {
        assert((val(k, p).challenge->0).0 =~= d);
    }
}

// =====================================================================================================================
// The packets of the unit
// =====================================================================================================================

/// Act `n` of the unit opened the packet `k` of the log.
#[verifier::spinoff_prover]
pub proof fn lemma_opened_in(h: Seq<Ev>, f: Fed, n: int) -> (k: int)
    requires
        fed_more(h, f),
        f.b.len() <= n < f.g.len(),
        f.g[n] is Opened,
    ensures
        f.x.rx_log.len() <= k < f.y.rx_log.len(),
        f.y.rx_log[k].p == f.g[n]->Opened_p,
        f.path == Some(f.y.rx_log[k].path),
        on_addr(f.m2, f.y.rx_log[k].path, ev_peer(h[f.g[n]->Opened_at])),
        f.of == ISet::<Addr>::empty(),
        f.g[n]->Opened_p.kind is OneRtt || answerless(f.g[n]->Opened_p),
{
    lemma_basics(h, f);
    let k = lemma_act_logged(f.b, f.g, f.x.rx_log, f.y.rx_log, n);
    assert(f.path == Some(f.y.rx_log[k].path)) by {
        reveal(conn_fed);
    }
    assert(act_by(h, f, n)) by {
        reveal(acts_by);
    }
    assert(f.of == ISet::<Addr>::empty()) by {
        reveal(fed_told);
        reveal(new_said);
    }
    k
}

/// Packet `k` of the log, new, is that of act `n`.
#[verifier::spinoff_prover]
proof fn lemma_logged_in(h: Seq<Ev>, f: Fed, k: int) -> (n: int)
    requires
        fed_more(h, f),
        f.x.rx_log.len() <= k < f.y.rx_log.len(),
    ensures
        f.b.len() <= n < f.g.len(),
        f.g[n] is Opened,
        f.y.rx_log[k].p == f.g[n]->Opened_p,
        f.path == Some(f.y.rx_log[k].path),
        on_addr(f.m2, f.y.rx_log[k].path, ev_peer(h[f.g[n]->Opened_at])),
        f.of == ISet::<Addr>::empty(),
        f.g[n]->Opened_p.kind is OneRtt || answerless(f.g[n]->Opened_p),
{
    lemma_basics(h, f);
    let n = lemma_logged_act(f.b, f.g, f.x.rx_log, f.y.rx_log, k);
    let j = lemma_opened_in(h, f, n);
    assert(f.path == Some(f.y.rx_log[k].path)) by {
        reveal(conn_fed);
    }
    n
}

/// A packet with an answer is the unit's last.
#[verifier::spinoff_prover]
pub proof fn lemma_answer_last(h: Seq<Ev>, f: Fed, n: int, d: Seq<u8>)
    requires
        fed_more(h, f),
        0 < f.b.len() <= n < f.g.len(),
        answered_by(f.g[n], d),
    ensures
        f.g[n]->Opened_p.kind is OneRtt,
        f.of == ISet::<Addr>::empty(),
        forall|i: int| n < i < f.g.len() ==> !((#[trigger] f.g[i]) is Opened),
{
    lemma_basics(h, f);
    let k0 = lemma_opened_in(h, f, n);
    let (b, g, l, l2) = (f.b, f.g, f.x.rx_log, f.y.rx_log);
    let p = g[n]->Opened_p;
    let j = choose|j: int| 0 <= j < p.frames.len() && p.frames[j] == SpecFrame::PathResponse(d);
    assert(p.kind is OneRtt) by {
        if !(p.kind is OneRtt) {
            assert(answerless(p));
            assert(!(p.frames[j] is PathResponse));
        }
    }
    lemma_plains_take(g, n + 1);
    lemma_plains_take(g.take(n), b.len() as int);
    assert(g.take(n).take(b.len() as int) =~= b);
    assert(g.take(n + 1).take(n) =~= g.take(n));
    lemma_plains_take(g, n);
    let c = plains(g.take(n + 1));
    let k = c.len() - 1;
    assert(plains(g).take(c.len() as int)[k] == plains(g)[k]);
    assert(plains(g)[k] == p);
    assert(plains(g)[k] == l2[k].p);
    assert(plains(b).len() == l.len());
    assert(k == l2.len() - 1) by {
        reveal(rx_ends);
        assert(l.len() <= k);
        if k < l2.len() - 1 {
            assert(!(l2[k].p.kind is OneRtt));
        }
    }
}

/// A Handshake packet of the unit: its path, the only one there was, is proved, and carried 1200 bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_handshake_in(h: Seq<Ev>, f: Fed, n: int, x: Addr) -> (p: PathId)
    requires
        fed_more(h, f),
        f.b.len() <= n < f.g.len(),
        f.g[n] matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x,
    ensures
        on_addr(f.m2, p, x),
        val(f.y, p).state is Validated && val(f.y, p).mtu_ok,
        forall|q: PathId| #[trigger] f.x.paths.paths.has(q) ==> q == p,
        f.path == Some(p),
{
    lemma_basics(h, f);
    let k = lemma_opened_in(h, f, n);
    let p = f.y.rx_log[k].path;
    assert(hs_there(f.x.paths.paths, f.y.paths.paths, f.y.rx_log[k])) by {
        reveal(conn_fed);
    }
    p
}

// =====================================================================================================================
// Answers
// =====================================================================================================================

/// The connection was on the path to `x`, and an answer that the server had to take is the last packet of the unit: it still is.
#[verifier::spinoff_prover]
proof fn lemma_answer_stays(h: Seq<Ev>, f: Fed, n: int, i: int, d: Seq<u8>, x: Addr)
    requires
        fed_more(h, f),
        f.b.len() <= n < f.g.len(),
        0 <= i < f.b.len(),
        sure_answer(h, f.g, n, i, d, x),
        on_path(h, f.b) == x,
    ensures
        on_path(h, f.g) == x,
{
    lemma_basics(h, f);
    lemma_answer_last(h, f, n, d);
    let (b, g) = (f.b, f.g);
    let lo = b.len() as int;
    assert(g.take(lo) =~= b);
    assert forall|m: int| lo <= m < n implies !#[trigger] moves_off(h, g, m, x) by {
        let c = g.take(n);
        assert(c.take(m) =~= g.take(m) && c.take(m + 1) =~= g.take(m + 1));
        assert(!moves_off(h, c, m, x));
    }
    lemma_never_off(h, g, lo, n, x);
    assert(!moves_off(h, g, n, x));
    let j = if n + 1 < g.len() && g[n + 1] is Path { n + 2 } else { n + 1 };
    assert(on_path(h, g.take(j)) == x);
    assert forall|m: int| j <= m < g.len() implies !((#[trigger] g[m]) is Opened) && !(g[m] is Path) by {
        assert(act_by(h, f, m)) by {
            reveal(acts_by);
        }
        if g[m] is Path {
            assert(g[m - 1] is Opened);
        }
    }
    lemma_on_still(h, g, j, g.len() as int);
    assert(g.take(g.len() as int) =~= g);
}

/// The timer does nothing where a packet came.
pub proof fn lemma_unlapsed_in(h: Seq<Ev>, f: Fed, p: PathId, n: int)
    requires
        fed_more(h, f),
        starts_two(f.x, f.m),
        tr(f.x.paths.paths, p).len() <= n < tr(f.y.paths.paths, p).len(),
        tr(f.y.paths.paths, p)[n] is Expired,
        val(f.x, p).challenge is Some,
    ensures
        f.of != ISet::<Addr>::empty(),
        f.m.contains_key(p) && f.of.contains(f.m[p]),
{
    lemma_basics(h, f);
    lemma_trace(h, f, p);
    let e = lemma_begun(tr(f.x.paths.paths, p));
    assert(two_known(f.m)) by {
        reveal(starts_two);
    }
    assert(gave_up(f, p));
    reveal(waits_over);
}

/// Act `n` answers what the server had to wait for, and the unit did not take the connection from `x`.
pub open spec fn due_answer(h: Seq<Ev>, f: Fed, n: int, i: int, d: Seq<u8>, x: Addr) -> bool {
    &&& answered_by(f.g[n], d) && sure_out(h, f.g.take(n), i, d, x)
    &&& on_path(h, f.b) == x ==> on_path(h, f.g) == x
}

/// An answer that the server had to take, in a packet of the unit: path `p` of its address had asked, and took it, at event `j`.
#[verifier::spinoff_prover]
pub proof fn lemma_sure_new(h: Seq<Ev>, f: Fed, n: int, i: int, d: Seq<u8>, x: Addr) -> (r: (PathId, int))
    requires
        fed_more(h, f),
        sure_waits(h, f.x, f.m, f.b),
        starts_two(f.x, f.m),
        f.b.len() <= n < f.g.len(),
        sure_answer(h, f.g, n, i, d, x),
    ensures
        i < f.b.len(),
        on_addr(f.m, r.0, x) && on_addr(f.m2, r.0, x),
        waits_for(val(f.x, r.0), d, full_dgram(h, f.g[i])),
        tr(f.x.paths.paths, r.0).len() <= r.1 < tr(f.y.paths.paths, r.0).len(),
        tr(f.y.paths.paths, r.0)[r.1] is Answered,
        val_run(tr(f.y.paths.paths, r.0).take(r.1)).challenge == val(f.x, r.0).challenge,
{
    if on_path(h, f.b) == x {
        assert(i < f.b.len()) by {
            if i >= f.b.len() {
                assert(f.g.take(n)[i] == f.g[i]);
                assert(act_by(h, f, i)) by {
                    reveal(acts_by);
                }
            }
        }
        lemma_answer_stays(h, f, n, i, d, x);
    }
    lemma_due_new(h, f, n, i, d, x)
}

#[verifier::spinoff_prover]
pub proof fn lemma_due_new(h: Seq<Ev>, f: Fed, n: int, i: int, d: Seq<u8>, x: Addr) -> (r: (PathId, int))
    requires
        fed_more(h, f),
        sure_waits(h, f.x, f.m, f.b),
        starts_two(f.x, f.m),
        f.b.len() <= n < f.g.len(),
        due_answer(h, f, n, i, d, x),
    ensures
        i < f.b.len(),
        on_addr(f.m, r.0, x) && on_addr(f.m2, r.0, x),
        waits_for(val(f.x, r.0), d, full_dgram(h, f.g[i])),
        tr(f.x.paths.paths, r.0).len() <= r.1 < tr(f.y.paths.paths, r.0).len(),
        tr(f.y.paths.paths, r.0)[r.1] is Answered,
        val_run(tr(f.y.paths.paths, r.0).take(r.1)).challenge == val(f.x, r.0).challenge,
{
    hide(sure_out);
    lemma_basics(h, f);
    let (b, g) = (f.b, f.g);
    let c = g.take(n);
    assert(0 <= i < n && c[i] is Sent && !asks_else(h, c, d, x)) by {
        reveal(sure_out);
    }
    assert(i < b.len()) by {
        if i >= b.len() {
            assert(act_by(h, f, i)) by {
                reveal(acts_by);
            }
        }
    }
    lemma_answer_last(h, f, n, d);
    assert(b.is_prefix_of(c)) by {
        assert(c.take(b.len() as int) =~= g.take(b.len() as int));
    }
    lemma_sure_cut(h, b, c, i, d, x);
    assert(b[i] == g[i]);
    let p = choose|p: PathId| #[trigger] on_addr(f.m, p, x) && waits_for(val(f.x, p), d, full_dgram(h, b[i]));
    assert(on_addr(f.m, p, x) && waits_for(val(f.x, p), d, full_dgram(h, b[i]))) by {
        reveal(sure_waits);
        let z = choose|p: PathId| #[trigger] on_addr(f.m, p, x) && waits_for(val(f.x, p), d, full_dgram(h, b[i]));
        assert(on_addr(f.m, z, x));
    }
    lemma_trace(h, f, p);
    let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
    let q = val(f.x, p).challenge->0;
    if forall|j: int| t.len() <= j < u.len() ==> !((#[trigger] u[j]) is Answered) {
        lemma_unanswered_new(h, f, n, i, x, p);
        lemma_still_asks(h, f, n, x, p, q.0);
        assert(asks_else(h, b, d, x));
        lemma_else_grows(h, b, c, d, x);
    }
    let j = choose|j: int| t.len() <= j < u.len() && (#[trigger] u[j]) is Answered;
    lemma_answer_was(u, t.len() as int, j);
    (p, j)
}

/// If path `p`, which waited, took no answer, it waits still.
#[verifier::spinoff_prover]
proof fn lemma_unanswered_new(h: Seq<Ev>, f: Fed, n: int, i: int, x: Addr, p: PathId)
    requires
        fed_more(h, f),
        starts_two(f.x, f.m),
        f.b.len() <= n < f.g.len(),
        f.b.len() > 0,
        val(f.x, p).challenge is Some && !val(f.x, p).owed,
        due_answer(h, f, n, i, (val(f.x, p).challenge->0).0@, x),
        on_addr(f.m, p, x),
        forall|j: int| tr(f.x.paths.paths, p).len() <= j < tr(f.y.paths.paths, p).len() ==> !((#[trigger] tr(f.y.paths.paths, p)[j]) is Answered),
    ensures
        val(f.y, p).challenge == val(f.x, p).challenge && !val(f.y, p).owed,
{
    lemma_basics(h, f);
    lemma_trace(h, f, p);
    let q = val(f.x, p).challenge->0;
    lemma_answer_last(h, f, n, q.0@);
    let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
    assert forall|j: int| t.len() <= j < u.len() implies !ends_out(#[trigger] u[j], q.0) && !restarts(u, j) by {
        if u[j] is Expired {
            lemma_unlapsed_in(h, f, p, j);
        }
        if restarts(u, j) {
            reveal(ends_named);
        }
    }
    lemma_out_kept(t, u, q);
}

/// Act `n` answers what path `p` waits on still: another path asked with the same data.
#[verifier::spinoff_prover]
pub proof fn lemma_still_asks(h: Seq<Ev>, f: Fed, n: int, x: Addr, p: PathId, d: [u8; 8])
    requires
        fed_more(h, f),
        f.b.len() <= n < f.g.len(),
        answered_by(f.g[n], d@),
        on_addr(f.m, p, x),
        val(f.y, p).challenge matches Some(c) && c.0 == d,
        !val(f.y, p).owed,
        tr(f.y.paths.paths, p).len() > 0,
    ensures
        asks_else(h, f.b, d@, x),
{
    lemma_basics(h, f);
    let k = lemma_opened_in(h, f, n);
    assert(f.y.paths.paths.has(p)) by {
        assert(f.y.paths.paths.ever(p));
    }
    lemma_as_path(f.y, p, d);
    assert(answers(f.y.rx_log[k], d@));
    assert(asked_too(f.x, p, d)) by {
        reveal(asks_fed);
    }
    let r = choose|r: PathId| r != p && #[trigger] asked_out(f.x, r, d);
    assert(f.m.contains_key(r) && waiting(h, f.b, d@, f.m[r])) by {
        reveal(conn_waited);
    }
    assert(f.b.take(f.b.len() as int) =~= f.b);
    lemma_waiting_else(h, f.b, f.b, d@, x, f.m[r]);
}

/// Path `p` was proved in the unit, at its event `j`: act `n` did it, a Handshake packet on the only path there was, or the answer, the
/// unit's last packet.
#[verifier::spinoff_prover]
pub proof fn lemma_note_act(h: Seq<Ev>, f: Fed, p: PathId, j: int) -> (n: int)
    requires
        fed_more(h, f),
        tr(f.x.paths.paths, p).len() <= j < tr(f.y.paths.paths, p).len(),
        is_note(tr(f.y.paths.paths, p)[j]),
    ensures
        f.b.len() <= n < f.g.len(),
        f.m2.contains_key(p) && proves_at(h, f.g, n, f.m2[p]),
        f.g[n] is Opened,
        tr(f.y.paths.paths, p)[j] is Validated ==> f.g[n]->Opened_p.kind is Handshake && ev_peer(h[f.g[n]->Opened_at]) == f.m2[p],
        tr(f.y.paths.paths, p)[j] matches AmpEv::Answered(e) ==> answered_by(f.g[n], e@) && f.m.contains_key(p) && val(f.x, p).challenge is Some
            && !val(f.x, p).owed && (val(f.x, p).challenge->0).0 == e && val_run(tr(f.y.paths.paths, p).take(j)).challenge == val(f.x, p).challenge,
{
    lemma_basics(h, f);
    lemma_trace(h, f, p);
    let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
    let lo = f.x.rx_log.len() as int;
    let l = f.y.rx_log.skip(lo);
    assert(backed(l, p, u[j])) by {
        reveal(conn_fed);
    }
    match u[j] {
        AmpEv::Answered(e) => {
            let k = choose|k: int| 0 <= k < l.len() && #[trigger] answers(l[k], e@);
            assert(l[k] == f.y.rx_log[lo + k]);
            let n = lemma_logged_in(h, f, lo + k);
            lemma_answer_was(u, t.len() as int, j);
            lemma_answers_wait(h, f, p, e, n);
            n
        },
        _ => {
            let k = choose|k: int| 0 <= k < l.len() && #[trigger] hs_on(l[k], p);
            assert(l[k] == f.y.rx_log[lo + k]);
            lemma_logged_in(h, f, lo + k)
        },
    }
}

/// The answer to what path `p` waited on proves its address.
#[verifier::spinoff_prover]
proof fn lemma_answers_wait(h: Seq<Ev>, f: Fed, p: PathId, e: [u8; 8], n: int)
    requires
        fed_more(h, f),
        waits_for(val(f.x, p), e@, false),
        tr(f.x.paths.paths, p).len() > 0 || val(f.x, p).challenge is Some,
        f.b.len() <= n < f.g.len(),
        answered_by(f.g[n], e@),
    ensures
        f.m.contains_key(p) && f.m2.contains_key(p) && proves_at(h, f.g, n, f.m2[p]),
{
    lemma_basics(h, f);
    let (b, g) = (f.b, f.g);
    assert(f.x.paths.paths.has(p)) by {
        assert(tr(f.x.paths.paths, p).len() > 0);
        assert(f.x.paths.paths.ever(p));
    }
    lemma_as_path(f.x, p, e);
    assert(f.m.contains_key(p) && waiting(h, b, e@, f.m[p])) by {
        reveal(conn_waited);
    }
    let x = f.m[p];
    assert(b.len() > 0) by {
        reveal(waiting);
        reveal(out_at);
    }
    lemma_answer_last(h, f, n, e@);
    let c = g.take(n);
    assert(b.is_prefix_of(c)) by {
        assert(c.take(b.len() as int) =~= g.take(b.len() as int));
    }
    assert forall|m: int| b.len() <= m < c.len() implies !ends_wait(#[trigger] c[m], x) by {
        assert(c[m] == g[m]);
        reveal(fed_told);
        reveal(new_said);
    }
    assert(!(exists|m: int| b.len() <= m < c.len() && answered_by(#[trigger] c[m], e@))) by {
        if exists|m: int| b.len() <= m < c.len() && answered_by(#[trigger] c[m], e@) {
            let m = choose|m: int| b.len() <= m < c.len() && answered_by(#[trigger] c[m], e@);
            assert(c[m] == g[m]);
            lemma_answer_last(h, f, m, e@);
        }
    }
    lemma_waiting_more(h, b, c, e@, x);
    reveal(waiting);
    let i = choose|i: int| #[trigger] out_at(h, c, i, e@, x);
    assert(out_at(h, g.take(n), i, e@, x));
}

} // verus!
