//! `proved::conn_proved` after a unit that sends nothing, clause by clause (`proved_fed.rs` has the packets and the waits; carryover
//! mm-path-act).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::answered::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::proved::*;
use crate::proved_fed::*;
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

/// `p` and `q` are one path, if they have one address.
pub proof fn lemma_one_path(m: Map<PathId, Addr>, p: PathId, q: PathId, x: Addr)
    requires
        addrs_apart(m),
        on_addr(m, p, x) && on_addr(m, q, x),
    ensures
        p == q,
{
}

/// A path that waits is one the connection has.
proof fn lemma_waits_held(h: Seq<Ev>, f: Fed, p: PathId)
    requires
        fed_more(h, f),
        val(f.x, p).challenge is Some,
    ensures
        f.x.paths.paths.has(p),
{
    assert(tr(f.x.paths.paths, p).len() > 0);
    assert(f.x.paths.paths.ever(p));
}

// ---- two addresses

#[verifier::spinoff_prover]
proof fn lemma_two_at(h: Seq<Ev>, f: Fed, p: PathId, n: int)
    requires
        fed_more(h, f),
        starts_two(f.x, f.m),
        0 <= n < tr(f.y.paths.paths, p).len(),
        tr(f.y.paths.paths, p)[n] is Started,
    ensures
        two_known(f.m2),
    decreases n,
{
    lemma_basics(h, f);
    lemma_trace(h, f, p);
    let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
    let (a, c) = (f.x.paths.paths.active_spec(), f.y.paths.paths.active_spec());
    if n < t.len() {
        assert(t[n] == u[n]);
        assert(two_known(f.m)) by {
            reveal(starts_two);
        }
        let (r, s) = choose|r: PathId, s: PathId| #[trigger] f.m.contains_key(r) && #[trigger] f.m.contains_key(s) && f.m[r] != f.m[s];
        assert(f.m2.contains_key(r) && f.m2.contains_key(s) && f.m2[r] != f.m2[s]);
    } else {
        assert(starts_by(f.x.paths.paths, f.y.paths.paths, asked_of(f.x.paths.paths, f.y.paths.paths) is Some)) by {
            reveal(conn_fed);
            reveal(paths_left);
        }
        if c != a {
            reveal(ends_named);
            assert(f.m.contains_key(a));
            assert(f.m2.contains_key(a) && f.m2.contains_key(c) && f.m2[a] != f.m2[c]);
        } else {
            assert(size_open(u, n));
            let v = u.take(n);
            lemma_run_prefix(u, n);
            let e = lemma_begun(v);
            assert(v[e] == u[e]);
            lemma_two_at(h, f, p, e);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_two(h: Seq<Ev>, f: Fed)
    requires
        fed_more(h, f),
        starts_two(f.x, f.m),
    ensures
        starts_two(f.y, f.m2),
{
    assert forall|p: PathId, n: int| 0 <= n < tr(f.y.paths.paths, p).len() && #[trigger] tr(f.y.paths.paths, p)[n] is Started implies two_known(f.m2) by {
        lemma_two_at(h, f, p, n);
    }
    reveal(starts_two);
}

// ---- the waits

/// A challenge that the server has to wait for still.
#[verifier::spinoff_prover]
proof fn lemma_waits_at(h: Seq<Ev>, f: Fed, i: int, d: Seq<u8>, x: Addr) -> (p: PathId)
    requires
        fed_more(h, f),
        sure_waits(h, f.x, f.m, f.b),
        starts_two(f.x, f.m),
        sure_out(h, f.g, i, d, x),
    ensures
        on_addr(f.m2, p, x) && waits_for(val(f.y, p), d, full_dgram(h, f.g[i])),
{
    lemma_basics(h, f);
    let (b, g) = (f.b, f.g);
    assert(i < b.len()) by {
        if i >= b.len() {
            assert(act_by(h, f, i)) by {
                reveal(acts_by);
            }
        }
    }
    lemma_sure_cut(h, b, g, i, d, x);
    assert(exists|p: PathId| #[trigger] on_addr(f.m, p, x) && waits_for(val(f.x, p), d, full_dgram(h, b[i]))) by {
        reveal(sure_waits);
    }
    let p = choose|p: PathId| #[trigger] on_addr(f.m, p, x) && waits_for(val(f.x, p), d, full_dgram(h, b[i]));
    lemma_trace(h, f, p);
    let q = val(f.x, p).challenge->0;
    let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
    assert forall|j: int| t.len() <= j < u.len() implies !ends_out(#[trigger] u[j], q.0) && !restarts(u, j) by {
        if u[j] == AmpEv::Answered(q.0) {
            let n = lemma_note_act(h, f, p, j);
            assert(answered_since(g, i, d));
        } else if u[j] is Expired {
            lemma_unlapsed_in(h, f, p, j);
            assert(g[b.len() as int] == (Act::Lapsed { of: f.of }) && b.len() < g.len()) by {
                reveal(waits_over);
            }
            assert(ends_wait(g[b.len() as int], x));
        }
        if restarts(u, j) {
            reveal(ends_named);
            assert(g.take(b.len() as int) =~= b);
            assert(g.take(g.len() as int) =~= g);
            lemma_never_off(h, g, b.len() as int, g.len() as int, x);
        }
    }
    lemma_out_kept(t, u, q);
    p
}

#[verifier::spinoff_prover]
proof fn lemma_step_waits(h: Seq<Ev>, f: Fed)
    requires
        fed_more(h, f),
        sure_waits(h, f.x, f.m, f.b),
        starts_two(f.x, f.m),
    ensures
        sure_waits(h, f.y, f.m2, f.g),
{
    hide(sure_out);
    assert forall|i: int, d: Seq<u8>, x: Addr| #[trigger] sure_out(h, f.g, i, d, x) implies exists|p: PathId| #[trigger] on_addr(f.m2, p, x) && waits_for(
        val(f.y, p),
        d,
        full_dgram(h, f.g[i]),
    ) by {
        let p = lemma_waits_at(h, f, i, d, x);
        assert(on_addr(f.m2, p, x));
    }
    reveal(sure_waits);
}

/// A challenge in 1200 bytes that a path waits on still.
#[verifier::spinoff_prover]
proof fn lemma_full_at(h: Seq<Ev>, f: Fed, p: PathId)
    requires
        fed_more(h, f),
        full_waits(h, f.x, f.m, f.b),
        !val(f.y, p).owed,
        val(f.y, p).challenge matches Some(c) && c.2,
    ensures
        f.m2.contains_key(p) && full_out(h, f.g, (val(f.y, p).challenge->0).0@, f.m2[p]),
{
    lemma_basics(h, f);
    lemma_trace(h, f, p);
    let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
    lemma_out_was(u, t.len() as int);
    let e = (val(f.x, p).challenge->0).0;
    let (b, g, x) = (f.b, f.g, f.m[p]);
    assert(t.len() > 0 && u.len() > 0);
    assert(full_out(h, b, e@, x)) by {
        reveal(full_waits);
    }
    reveal(full_out);
    let i = choose|i: int| #[trigger] out_at(h, b, i, e@, x) && full_dgram(h, b[i]);
    lemma_cut(b, g, i);
    assert(f.y.paths.paths.has(p)) by {
        assert(f.y.paths.paths.ever(p));
    }
    lemma_as_path(f.y, p, e);
    assert forall|n: int| b.len() <= n < g.len() implies !ends_wait(#[trigger] g[n], x) by {
        reveal(fed_told);
        reveal(new_said);
        assert(!f.of.contains(f.m[p]));
    }
    if exists|n: int| b.len() <= n < g.len() && answered_by(#[trigger] g[n], e@) {
        let n = choose|n: int| b.len() <= n < g.len() && answered_by(#[trigger] g[n], e@);
        lemma_still_asks(h, f, n, x, p, e);
        lemma_else_grows(h, b, g, e@, x);
    }
    lemma_out_grows(h, b, g, i, e@, x);
}

#[verifier::spinoff_prover]
proof fn lemma_step_full_waits(h: Seq<Ev>, f: Fed)
    requires
        fed_more(h, f),
        full_waits(h, f.x, f.m, f.b),
    ensures
        full_waits(h, f.y, f.m2, f.g),
{
    assert forall|p: PathId| #[trigger] f.m2.contains_key(p) && !val(f.y, p).owed && (val(f.y, p).challenge matches Some(c) && c.2) implies full_out(
        h,
        f.g,
        (val(f.y, p).challenge->0).0@,
        f.m2[p],
    ) by {
        lemma_full_at(h, f, p);
    }
    reveal(full_waits);
}

// ---- the proofs

/// If nothing proved path `p` in the unit, it is as validated as it was.
proof fn lemma_newly(h: Seq<Ev>, f: Fed, p: PathId) -> (j: int)
    requires
        fed_more(h, f),
        val(f.y, p).state is Validated && !(val(f.x, p).state is Validated) || val(f.y, p).mtu_ok && !val(f.x, p).mtu_ok,
    ensures
        tr(f.x.paths.paths, p).len() <= j < tr(f.y.paths.paths, p).len(),
        is_note(tr(f.y.paths.paths, p)[j]),
{
    lemma_trace(h, f, p);
    let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
    if forall|j: int| t.len() <= j < u.len() ==> !is_note(#[trigger] u[j]) {
        lemma_unfull(t, u);
    }
    choose|j: int| t.len() <= j < u.len() && is_note(#[trigger] u[j])
}

#[verifier::spinoff_prover]
proof fn lemma_step_valid(h: Seq<Ev>, f: Fed)
    requires
        fed_more(h, f),
        valid_told(h, f.x, f.m, f.b),
    ensures
        valid_told(h, f.y, f.m2, f.g),
{
    hide(proves_at);
    lemma_basics(h, f);
    assert forall|p: PathId| #[trigger] f.m2.contains_key(p) && val(f.y, p).state is Validated implies proven(h, f.g, f.m2[p]) by {
        if val(f.x, p).state is Validated {
            lemma_trace(h, f, p);
            assert(tr(f.x.paths.paths, p).len() > 0);
            assert(proven(h, f.b, f.m[p])) by {
                reveal(valid_told);
            }
            lemma_proven_more(h, f.b, f.g, f.m[p]);
        } else {
            let j = lemma_newly(h, f, p);
            let n = lemma_note_act(h, f, p, j);
        }
    }
    reveal(valid_told);
}

/// An address that the server has to take for proved is that of a validated path.
#[verifier::spinoff_prover]
proof fn lemma_sure_path(h: Seq<Ev>, f: Fed, n: int, x: Addr) -> (p: PathId)
    requires
        fed_more(h, f),
        sure_waits(h, f.x, f.m, f.b),
        sure_proved(h, f.x, f.m, f.b),
        starts_two(f.x, f.m),
        proves_sure(h, f.g, n, x),
    ensures
        on_addr(f.m2, p, x) && val(f.y, p).state is Validated,
{
    hide(sure_answer);
    lemma_basics(h, f);
    let (b, g) = (f.b, f.g);
    if n < b.len() {
        lemma_proof_cut(h, b, g, n, x);
        assert(proven_sure(h, b, x));
        assert(exists|p: PathId| #[trigger] on_addr(f.m, p, x) && val(f.x, p).state is Validated) by {
            reveal(sure_proved);
        }
        let p = choose|p: PathId| #[trigger] on_addr(f.m, p, x) && val(f.x, p).state is Validated;
        lemma_trace(h, f, p);
        lemma_proved_kept(tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
        p
    } else if g[n] matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x {
        lemma_handshake_in(h, f, n, x)
    } else {
        let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] sure_answer(h, g, n, i, d, x);
        let (p, j) = lemma_sure_new(h, f, n, i, d, x);
        lemma_trace(h, f, p);
        lemma_answer_proves(tr(f.y.paths.paths, p), j);
        p
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_proved(h: Seq<Ev>, f: Fed)
    requires
        fed_more(h, f),
        sure_waits(h, f.x, f.m, f.b),
        sure_proved(h, f.x, f.m, f.b),
        starts_two(f.x, f.m),
    ensures
        sure_proved(h, f.y, f.m2, f.g),
{
    hide(proves_sure);
    assert forall|x: Addr| #[trigger] proven_sure(h, f.g, x) implies exists|p: PathId| #[trigger] on_addr(f.m2, p, x) && val(f.y, p).state is Validated by {
        let n = choose|n: int| #[trigger] proves_sure(h, f.g, n, x);
        let p = lemma_sure_path(h, f, n, x);
        assert(on_addr(f.m2, p, x));
    }
    reveal(sure_proved);
}

/// Act `n` has shown the server that 1200 bytes go to `x`: `carried_sure` of that act.
pub open spec fn carries_at(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr) -> bool {
    a[n]->Opened_p.kind is Handshake && ev_peer(h[a[n]->Opened_at]) == x || exists|i: int, d: Seq<u8>| #[trigger]
        sure_answer(h, a, n, i, d, x) && full_dgram(h, a[i])
}

/// One that the server has to know to carry 1200 bytes is that of a path that did.
#[verifier::spinoff_prover]
proof fn lemma_size_path(h: Seq<Ev>, f: Fed, n: int, x: Addr) -> (p: PathId)
    requires
        fed_more(h, f),
        sure_waits(h, f.x, f.m, f.b),
        sure_full(h, f.x, f.m, f.b),
        starts_two(f.x, f.m),
        proves_sure(h, f.g, n, x) && carries_at(h, f.g, n, x),
    ensures
        on_addr(f.m2, p, x) && val(f.y, p).mtu_ok,
{
    hide(sure_answer);
    lemma_basics(h, f);
    let (b, g) = (f.b, f.g);
    assert(g[n] is Opened) by {
        reveal(sure_answer);
    }
    if n < b.len() {
        lemma_proof_cut(h, b, g, n, x);
        lemma_cut(b, g, n);
        if !(g[n]->Opened_p.kind is Handshake && ev_peer(h[g[n]->Opened_at]) == x) {
            let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] sure_answer(h, g, n, i, d, x) && full_dgram(h, g[i]);
            lemma_answer_cut(h, b, g, n, i, d, x);
            assert(sure_answer(h, b, n, i, d, x) && full_dgram(h, b[i]));
        }
        assert(carried_sure(h, b, x));
        assert(exists|p: PathId| #[trigger] on_addr(f.m, p, x) && val(f.x, p).mtu_ok) by {
            reveal(sure_full);
        }
        let p = choose|p: PathId| #[trigger] on_addr(f.m, p, x) && val(f.x, p).mtu_ok;
        lemma_trace(h, f, p);
        lemma_proved_kept(tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
        p
    } else if g[n]->Opened_p.kind is Handshake && ev_peer(h[g[n]->Opened_at]) == x {
        lemma_handshake_in(h, f, n, x)
    } else {
        let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] sure_answer(h, g, n, i, d, x) && full_dgram(h, g[i]);
        let (p, j) = lemma_sure_new(h, f, n, i, d, x);
        lemma_trace(h, f, p);
        lemma_answer_proves(tr(f.y.paths.paths, p), j);
        p
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_size(h: Seq<Ev>, f: Fed)
    requires
        fed_more(h, f),
        sure_waits(h, f.x, f.m, f.b),
        sure_full(h, f.x, f.m, f.b),
        starts_two(f.x, f.m),
    ensures
        sure_full(h, f.y, f.m2, f.g),
{
    hide(proves_sure);
    hide(sure_answer);
    assert forall|x: Addr| #[trigger] carried_sure(h, f.g, x) implies exists|p: PathId| #[trigger] on_addr(f.m2, p, x) && val(f.y, p).mtu_ok by {
        let n = choose|n: int| #[trigger] proves_sure(h, f.g, n, x) && carries_at(h, f.g, n, x);
        let p = lemma_size_path(h, f, n, x);
        assert(on_addr(f.m2, p, x));
    }
    reveal(sure_full);
}

/// A path that carries 1200 bytes since the unit.
#[verifier::spinoff_prover]
proof fn lemma_carried_new(h: Seq<Ev>, f: Fed, p: PathId)
    requires
        fed_more(h, f),
        full_waits(h, f.x, f.m, f.b),
        val(f.y, p).mtu_ok && !val(f.x, p).mtu_ok,
    ensures
        f.m2.contains_key(p) && carried_full(h, f.g, f.m2[p]),
{
    lemma_basics(h, f);
    lemma_trace(h, f, p);
    let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
    let (b, g) = (f.b, f.g);
    let j = lemma_full_from(u);
    if j < t.len() {
        assert(t[j] == u[j]);
        assert(t.take(j) =~= u.take(j));
        lemma_answer_proves(t, j);
    }
    let n = lemma_note_act(h, f, p, j);
    if !(u[j] is Validated) {
        let c = val(f.x, p).challenge->0;
        let x = f.m[p];
        assert(full_out(h, b, c.0@, x)) by {
            reveal(full_waits);
        }
        reveal(full_out);
        let i = choose|i: int| #[trigger] out_at(h, b, i, c.0@, x) && full_dgram(h, b[i]);
        lemma_cut(b, g, i);
        assert(asks_at(h, g, i, c.0@, x));
        crate::asked_from::lemma_asks_challenged(h, g, i, c.0@, x);
        lemma_answer_in(h, g, n, c.0@);
        assert forall|m: int| i < m < g.len() implies #[trigger] g[m] != (Act::Dropped { to: x }) by {
            if m < b.len() {
                lemma_cut(b, g, m);
                assert(!ends_wait(b[m], x));
            }
        }
        assert(challenged(h, g, i, x, true));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_full(h: Seq<Ev>, f: Fed)
    requires
        fed_more(h, f),
        full_waits(h, f.x, f.m, f.b),
        full_told(h, f.x, f.m, f.b),
    ensures
        full_told(h, f.y, f.m2, f.g),
{
    hide(carried_full);
    lemma_basics(h, f);
    assert forall|p: PathId| #[trigger] f.m2.contains_key(p) && val(f.y, p).mtu_ok implies carried_full(h, f.g, f.m2[p]) by {
        if val(f.x, p).mtu_ok {
            lemma_trace(h, f, p);
            assert(tr(f.x.paths.paths, p).len() > 0);
            assert(carried_full(h, f.b, f.m[p])) by {
                reveal(full_told);
            }
            lemma_full_grows(h, f.b, f.g, f.m[p]);
        } else {
            lemma_carried_new(h, f, p);
        }
    }
    reveal(full_told);
}

// ---- the size

/// A path found too small in the unit.
#[verifier::spinoff_prover]
proof fn lemma_small_new(h: Seq<Ev>, f: Fed, p: PathId)
    requires
        fed_more(h, f),
        full_waits(h, f.x, f.m, f.b),
        valid_told(h, f.x, f.m, f.b),
        starts_two(f.x, f.m),
        val(f.y, p).mtu_failed && !val(f.x, p).mtu_failed,
    ensures
        f.m2.contains_key(p) && small_at(h, f.g, f.b.len() as int, f.m2[p]),
{
    lemma_basics(h, f);
    lemma_trace(h, f, p);
    let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
    let (b, g) = (f.b, f.g);
    let lo = b.len() as int;
    let n = lemma_small_from(u);
    let v = u.take(n);
    if n < t.len() {
        assert(t.take(n) =~= v);
        assert(t[n] == u[n]);
        assert forall|k: int| v.len() <= k < t.len() implies !is_note(#[trigger] t[k]) by {
            assert(t[k] == u[k]);
        }
        lemma_failed_by(v, t, n);
    }
    lemma_run_prefix(u, n);
    assert(v.take(t.len() as int) =~= t);
    assert(unasked(v, t.len() as int)) by {
        assert forall|k: int| t.len() <= k < v.len() implies !((#[trigger] v[k]) is Asked) by {
            assert(v[k] == u[k]);
        }
    }
    lemma_out_was(v, t.len() as int);
    lemma_sized(v);
    lemma_unlapsed_in(h, f, p, n);
    assert(lo < g.len() && g[lo] == (Act::Lapsed { of: f.of }) && forall|k: int| t.len() <= k < u.len() ==> (#[trigger] u[k]) is Expired) by {
        reveal(waits_over);
    }
    assert(tr_grew(t, v));
    assert forall|k: int| t.len() <= k < v.len() implies !is_note(#[trigger] v[k]) by {
        assert(v[k] == u[k]);
    }
    lemma_unfull(t, v);
    let (c, x) = (val(f.x, p).challenge->0, f.m[p]);
    assert(proven(h, b, x) && full_out(h, b, c.0@, x)) by {
        reveal(valid_told);
        reveal(full_waits);
    }
    assert(g.take(lo) =~= b);
    reveal(full_out);
    let i = choose|i: int| #[trigger] out_at(h, b, i, c.0@, x) && full_dgram(h, b[i]);
    lemma_cut(b, g, i);
    assert(out_at(h, g.take(lo), i, c.0@, x));
}

#[verifier::spinoff_prover]
proof fn lemma_step_small(h: Seq<Ev>, f: Fed)
    requires
        fed_more(h, f),
        full_waits(h, f.x, f.m, f.b),
        valid_told(h, f.x, f.m, f.b),
        small_told(h, f.x, f.m, f.b),
        starts_two(f.x, f.m),
    ensures
        small_told(h, f.y, f.m2, f.g),
{
    hide(small_at);
    lemma_basics(h, f);
    assert forall|p: PathId| #[trigger] f.m2.contains_key(p) && val(f.y, p).mtu_failed implies exists|n: int| #[trigger] small_at(h, f.g, n, f.m2[p]) by {
        if val(f.x, p).mtu_failed {
            lemma_trace(h, f, p);
            assert(tr(f.x.paths.paths, p).len() > 0);
            assert(exists|n: int| #[trigger] small_at(h, f.b, n, f.m[p])) by {
                reveal(small_told);
            }
            let n = choose|n: int| #[trigger] small_at(h, f.b, n, f.m[p]);
            lemma_small_grows(h, f.b, f.g, n, f.m[p]);
        } else {
            lemma_small_new(h, f, p);
        }
    }
    reveal(small_told);
}

/// The timer's act that gave up the wait for 1200 bytes at `x`.
#[verifier::spinoff_prover]
proof fn lemma_small_lapse(h: Seq<Ev>, f: Fed, n: int, x: Addr) -> (p: PathId)
    requires
        fed_more(h, f),
        sure_waits(h, f.x, f.m, f.b),
        sure_proved(h, f.x, f.m, f.b),
        full_told(h, f.x, f.m, f.b),
        f.b.len() <= n < f.g.len(),
        small_sure_at(h, f.g, n, x),
    ensures
        on_addr(f.m2, p, x) && val(f.y, p).mtu_failed,
{
    lemma_basics(h, f);
    let (b, g) = (f.b, f.g);
    assert(act_by(h, f, n)) by {
        reveal(acts_by);
    }
    assert(g.take(n) =~= b);
    let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] sure_out(h, g.take(n), i, d, x) && full_dgram(h, g[i]);
    lemma_cut(b, g, i);
    assert(sure_out(h, b, i, d, x) && full_dgram(h, b[i]) && proven_sure(h, b, x));
    assert(exists|p: PathId| #[trigger] on_addr(f.m, p, x) && val(f.x, p).state is Validated) by {
        reveal(sure_proved);
    }
    let p = choose|p: PathId| #[trigger] on_addr(f.m, p, x) && val(f.x, p).state is Validated;
    assert(!val(f.x, p).mtu_ok) by {
        if val(f.x, p).mtu_ok {
            assert(carried_full(h, b, x)) by {
                reveal(full_told);
            }
            lemma_full_grows(h, b, g, x);
        }
    }
    let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
    assert(gave_up(f, p) && forall|k: int| t.len() <= k < u.len() ==> (#[trigger] u[k]) is Expired) by {
        reveal(waits_over);
        let q = choose|q: PathId| #[trigger] on_addr(f.m, q, x) && gave_up(f, q);
        lemma_one_path(f.m, p, q, x);
    }
    let e = choose|e: int| t.len() <= e < u.len() && (#[trigger] u[e]) is Expired;
    lemma_trace(h, f, p);
    assert forall|k: int| t.len() <= k < u.len() implies !is_note(#[trigger] u[k]) by {
        assert(u[k] is Expired);
    }
    lemma_failed_by(t, u, e);
    p
}

#[verifier::spinoff_prover]
proof fn lemma_small_path(h: Seq<Ev>, f: Fed, n: int, x: Addr) -> (p: PathId)
    requires
        fed_more(h, f),
        small_known(h, f.x, f.m, f.b),
        n < f.b.len(),
        small_sure_at(h, f.g, n, x),
    ensures
        on_addr(f.m2, p, x) && val(f.y, p).mtu_failed,
{
    lemma_basics(h, f);
    let (b, g) = (f.b, f.g);
    lemma_small_cut(h, b, g, n, x);
    assert(small_sure(h, b, x));
    assert(exists|p: PathId| #[trigger] on_addr(f.m, p, x) && val(f.x, p).mtu_failed) by {
        reveal(small_known);
    }
    let p = choose|p: PathId| #[trigger] on_addr(f.m, p, x) && val(f.x, p).mtu_failed;
    let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
    lemma_trace(h, f, p);
    assert forall|j: int| t.len() <= j < u.len() implies !is_note(#[trigger] u[j]) by {
        if is_note(u[j]) {
            let e = lemma_note_act(h, f, p, j);
            assert(proves_at(h, g, e, x));
        }
    }
    lemma_failed_kept(t, u);
    p
}

#[verifier::spinoff_prover]
proof fn lemma_step_known(h: Seq<Ev>, f: Fed)
    requires
        fed_more(h, f),
        sure_waits(h, f.x, f.m, f.b),
        sure_proved(h, f.x, f.m, f.b),
        full_told(h, f.x, f.m, f.b),
        small_known(h, f.x, f.m, f.b),
    ensures
        small_known(h, f.y, f.m2, f.g),
{
    assert forall|x: Addr| #[trigger] small_sure(h, f.g, x) implies exists|p: PathId| #[trigger] on_addr(f.m2, p, x) && val(f.y, p).mtu_failed by {
        let n = choose|n: int| #[trigger] small_sure_at(h, f.g, n, x);
        assert(0 <= n < f.g.len());
        let p = if n < f.b.len() {
            lemma_small_path(h, f, n, x)
        } else {
            lemma_small_lapse(h, f, n, x)
        };
        assert(on_addr(f.m2, p, x));
    }
    reveal(small_known);
}

// ---- the order

/// Paths `p` and `q`, both proved in the unit: act `n` that proved the one stands no later than act `i` that did the other.
#[verifier::spinoff_prover]
proof fn lemma_no_later(h: Seq<Ev>, f: Fed, p: PathId, q: PathId, j: int, n: int, i: int)
    requires
        fed_more(h, f),
        sure_waits(h, f.x, f.m, f.b),
        starts_two(f.x, f.m),
        p != q,
        f.m2.contains_key(p) && f.m2.contains_key(q),
        f.b.len() <= n < f.g.len(),
        proves_sure(h, f.g, n, f.m2[p]),
        tr(f.x.paths.paths, q).len() <= j < tr(f.y.paths.paths, q).len(),
        is_note(tr(f.y.paths.paths, q)[j]),
        f.b.len() <= i < f.g.len(),
        f.g[i] is Opened,
        tr(f.y.paths.paths, q)[j] is Validated ==> f.g[i]->Opened_p.kind is Handshake && ev_peer(h[f.g[i]->Opened_at]) == f.m2[q],
        tr(f.y.paths.paths, q)[j] matches AmpEv::Answered(e) ==> answered_by(f.g[i], e@) && val(f.x, q).challenge is Some,
    ensures
        n <= i,
{
    lemma_basics(h, f);
    let g = f.g;
    let (x, y) = (f.m2[p], f.m2[q]);
    let hs = g[n] matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x;
    let e = tr(f.y.paths.paths, q)[j];
    if hs {
        let r = lemma_handshake_in(h, f, n, x);
        lemma_one_path(f.m2, r, p, x);
        if e is Validated {
            let s = lemma_handshake_in(h, f, i, y);
            lemma_one_path(f.m2, s, q, y);
        } else {
            lemma_waits_held(h, f, q);
        }
    } else {
        assert(exists|v: int, d: Seq<u8>| #[trigger] sure_answer(h, g, n, v, d, x));
        let (v, d) = choose|v: int, d: Seq<u8>| #[trigger] sure_answer(h, g, n, v, d, x);
        if e is Validated {
            let s = lemma_handshake_in(h, f, i, y);
            lemma_one_path(f.m2, s, q, y);
            let r = lemma_sure_new(h, f, n, v, d, x).0;
            lemma_one_path(f.m2, r, p, x);
            lemma_waits_held(h, f, p);
        } else if n > i {
            let r = lemma_sure_new(h, f, n, v, d, x);
            lemma_answer_last(h, f, i, e->Answered_0@);
            assert(g[n] is Opened);
        }
    }
}

/// Neither was proved since: act `n`, that proved `p`, is not the unit's.
#[verifier::spinoff_prover]
proof fn lemma_not_since(h: Seq<Ev>, f: Fed, p: PathId, q: PathId, n: int)
    requires
        fed_more(h, f),
        sure_waits(h, f.x, f.m, f.b),
        starts_two(f.x, f.m),
        p != q,
        f.m2.contains_key(p),
        f.x.paths.paths.has(q),
        !noted(f.x.paths.paths, f.y.paths.paths, p),
        proves_sure(h, f.g, n, f.m2[p]),
    ensures
        n < f.b.len(),
{
    lemma_basics(h, f);
    let (g, x) = (f.g, f.m2[p]);
    if n >= f.b.len() {
        let hs = g[n] matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x;
        if hs {
            let r = lemma_handshake_in(h, f, n, x);
            lemma_one_path(f.m2, r, p, x);
        } else {
            assert(exists|v: int, d: Seq<u8>| #[trigger] sure_answer(h, g, n, v, d, x));
            let (v, d) = choose|v: int, d: Seq<u8>| #[trigger] sure_answer(h, g, n, v, d, x);
            let r = lemma_sure_new(h, f, n, v, d, x);
            lemma_one_path(f.m2, r.0, p, x);
            assert(is_note(tr(f.y.paths.paths, p)[r.1]));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_order_at(h: Seq<Ev>, f: Fed, p: PathId, q: PathId, n: int) -> (i: int)
    requires
        fed_more(h, f),
        sure_waits(h, f.x, f.m, f.b),
        starts_two(f.x, f.m),
        in_order(h, f.x, f.m, f.b),
        ahead(f.y.paths.paths.hist_spec(), p, q),
        f.m2.contains_key(p) && f.m2.contains_key(q),
        p != q,
        proves_sure(h, f.g, n, f.m2[p]),
    ensures
        i >= n && proves_at(h, f.g, i, f.m2[q]),
{
    lemma_basics(h, f);
    let (a, c) = (f.x.paths.paths, f.y.paths.paths);
    let (b, g) = (f.b, f.g);
    assert(noted(a, c, q) || !noted(a, c, p) && ahead(a.hist_spec(), p, q)) by {
        reveal(conn_fed);
        reveal(paths_left);
        reveal(hist_ran);
    }
    if noted(a, c, q) {
        let j = choose|j: int| tr(a, q).len() <= j < tr(c, q).len() && is_note(#[trigger] tr(c, q)[j]);
        let i = lemma_note_act(h, f, q, j);
        if n >= b.len() {
            assert(n < g.len());
            lemma_no_later(h, f, p, q, j, n, i);
        }
        i
    } else {
        assert(a.has(q)) by {
            reveal(trs_lawful);
            a.lemma_wf();
            assert(a.hist_spec().contains(q));
        }
        lemma_not_since(h, f, p, q, n);
        assert(f.m.contains_key(p) && f.m.contains_key(q) && proved_by(h, b, f.m[p], f.m[q])) by {
            reveal(in_order);
        }
        lemma_proof_cut(h, b, g, n, f.m[p]);
        assert(exists|i: int| i >= n && #[trigger] proves_at(h, b, i, f.m[q])) by {
            reveal(proved_by);
        }
        let i = choose|i: int| i >= n && #[trigger] proves_at(h, b, i, f.m[q]);
        lemma_proves_grows(h, b, g, i, f.m[q]);
        i
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_order(h: Seq<Ev>, f: Fed)
    requires
        fed_more(h, f),
        sure_waits(h, f.x, f.m, f.b),
        starts_two(f.x, f.m),
        in_order(h, f.x, f.m, f.b),
    ensures
        in_order(h, f.y, f.m2, f.g),
{
    hide(proves_sure);
    hide(proves_at);
    lemma_basics(h, f);
    let c = f.y.paths.paths;
    let s = c.hist_spec();
    assert forall|p: PathId, q: PathId| #[trigger] ahead(s, p, q) implies f.m2.contains_key(p) && f.m2.contains_key(q) && proved_by(h, f.g, f.m2[p], f.m2[q]) by {
        assert(c.has(p) && c.has(q) && p != q) by {
            reveal(trs_lawful);
            c.lemma_wf();
            assert(s.contains(p) && s.contains(q));
        }
        assert(c.ever(p) && c.ever(q));
        assert forall|n: int| #[trigger] proves_sure(h, f.g, n, f.m2[p]) implies exists|i: int| i >= n && #[trigger] proves_at(h, f.g, i, f.m2[q]) by {
            let i = lemma_order_at(h, f, p, q, n);
        }
        reveal(proved_by);
    }
    reveal(in_order);
}

// ---- all of it

#[verifier::spinoff_prover]
pub proof fn lemma_fed_proved(h: Seq<Ev>, f: Fed)
    requires
        fed_more(h, f),
        conn_proved(h, f.x, f.m, f.b),
    ensures
        conn_proved(h, f.y, f.m2, f.g),
{
    hide(fed_more);
    lemma_step_two(h, f);
    lemma_step_waits(h, f);
    lemma_step_full_waits(h, f);
    lemma_step_valid(h, f);
    lemma_step_proved(h, f);
    lemma_step_size(h, f);
    lemma_step_full(h, f);
    lemma_step_small(h, f);
    lemma_step_known(h, f);
    lemma_step_order(h, f);
}

} // verus!
