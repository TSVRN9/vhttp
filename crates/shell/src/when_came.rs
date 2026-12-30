//! When and from where the packets of a connection came (master clause B: the delay an ACK names, the addresses sent to). The connection
//! logs each packet it processed with its path and the time (`rx_log`, quic `api_spec/stamp.rs`), and takes up a path by such a packet alone
//! (`path_by::path_held`). Here each entry is an act of the life, `Opened`, at that time and from that path's address; so every path of the
//! connection has an address a packet of the life came from. The datagram kept for a refeed is the last equal one, and came from its path's
//! address. By induction over the run (docs/areas/cl-actok.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::*;
use crate::amps::rest_kept;
use crate::came::lemma_no_ticks;
use crate::credit::*;
use crate::exact::*;
use crate::h3_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recs::{addrs_grew, conn_rec, recs_told};
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::p10a::tp_for;
use quic::api_spec::path_heard::{paths_sent, tr, tr_grew};
use quic::api_spec::rec_at::rec_at;
use quic::api_spec::stamp::stamped;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_acts::got_pkts;
use quictls::api_spec::qs_heard::stashed;
use quictls::api_spec::qs_link::rx_pkts;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::glue::TlsCall;
use quictls::qsg::feds::*;
use quictls::qsg::newpath::lemma_stash_held;
use quictls::qsg::stamps::*;

verus! {

// =====================================================================================================================
// The clauses
// =====================================================================================================================

/// Act `i` opened the packet `x` of the connection's log, when it says and from its path's address.
pub open spec fn came_as(h: Seq<Ev>, a: Seq<Act>, x: RxPkt, m: Map<PathId, Addr>, i: int) -> bool {
    &&& 0 <= i < a.len()
    &&& a[i] matches Act::Opened { at, p, .. } && p == x.p && 0 <= at < h.len() && ev_peer(h[at]) == m[x.path]
    &&& m.contains_key(x.path) && time_of(h, a.take(i + 1)) == x.now
}

pub open spec fn has_come(h: Seq<Ev>, a: Seq<Act>, x: RxPkt, m: Map<PathId, Addr>) -> bool {
    exists|i: int| #[trigger] came_as(h, a, x, m, i)
}

/// Act `x` took a packet from the address `to`.
pub open spec fn from_there(h: Seq<Ev>, x: Act, to: Addr) -> bool {
    x matches Act::Opened { at: b, .. } && ev_peer(h[b]) == to || x is Refused && ev_peer(h[x->Refused_at]) == to
}

/// A packet came from the address `to` (`sent_allowed`: the client has used it).
pub open spec fn used(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> bool {
    exists|i: int| 0 <= i < a.len() && from_there(h, #[trigger] a[i], to)
}

/// The datagram kept is one of life `j`'s, and came from its path's address.
pub open spec fn stash_came(h0: Seq<Ev>, o: Map<int, int>, j: int, q: SpecQuicServer, m: Map<PathId, Addr>) -> bool {
    q.stash matches Some((d, p)) ==> m.contains_key(p) && exists|at: int| #[trigger] held_at(h0, o, j, d, at) && ev_peer(h0[at]) == m[p]
}

/// Of the connection `q`, whose life `j` did `a` in the history so far, `h0`, its paths' addresses `m`.
#[verifier::opaque]
pub open spec fn came_told(h: Seq<Ev>, h0: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>) -> bool {
    let c = q.h3s.conn;
    &&& forall|k: int| 0 <= k < c.rx_log.len() ==> has_come(h, a, #[trigger] c.rx_log[k], m)
    &&& forall|p: PathId| #[trigger] c.paths.paths.ever(p) ==> m.contains_key(p) && used(h, a, m[p])
    &&& stash_came(h0, o, j, q, m)
}

pub open spec fn slot_came(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId) -> bool {
    came_told(h, s.hist, w.owner, w.who[c], w.ls[w.who[c]].acts, s.slots[c].q, s.slots[c].addrs)
}

/// Every connection has it at the view `s`, and its life the clock's time.
#[verifier::opaque]
pub open spec fn all_come(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> slot_came(h, s, w, c)
}

#[verifier::opaque]
pub open spec fn all_timed(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> w.ls[w.who[c]].acts.len() > 0 && time_of(h, w.ls[w.who[c]].acts) == s.last_now
}

// =====================================================================================================================
// As the acts go on
// =====================================================================================================================

pub proof fn lemma_come_on(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: RxPkt, m: Map<PathId, Addr>, m2: Map<PathId, Addr>)
    requires
        has_come(h, a, x, m),
        a.is_prefix_of(b),
        addrs_grew(m, m2),
    ensures
        has_come(h, b, x, m2),
{
    let i = choose|i: int| #[trigger] came_as(h, a, x, m, i);
    assert(b[i] == a[i]);
    assert(b.take(i + 1) =~= a.take(i + 1));
    assert(came_as(h, b, x, m2, i));
}

pub proof fn lemma_used_on(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, to: Addr)
    requires
        used(h, a, to),
        a.is_prefix_of(b),
    ensures
        used(h, b, to),
{
    let i = choose|i: int| 0 <= i < a.len() && from_there(h, #[trigger] a[i], to);
    assert(b[i] == a[i]);
}

/// Time does not move but by a clock read.
pub proof fn lemma_time_still(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        a.len() > 0,
        forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Tick),
    ensures
        time_of(h, b) == time_of(h, a),
    decreases b.len(),
{
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let e = b.drop_last();
        assert(a.is_prefix_of(e)) by {
            assert(e.take(a.len() as int) =~= b.take(a.len() as int));
        }
        assert forall|i: int| a.len() <= i < e.len() implies !(#[trigger] e[i] is Tick) by {
            assert(e[i] == b[i]);
        }
        lemma_time_still(h, a, e);
        assert(!(b[b.len() - 1] is Tick));
    }
}

/// The datagrams life `j` was given by `h1` are those it had by `h0`.
pub open spec fn none_given(h0: Seq<Ev>, h1: Seq<Ev>, o: Map<int, int>, o1: Map<int, int>, j: int) -> bool {
    &&& h0.is_prefix_of(h1)
    &&& o.submap_of(o1)
    &&& forall|y: int| 0 <= y < h1.len() && h1[y] is Recv && #[trigger] o1.contains_key(y) && o1[y] == j ==> y < h0.len() && o.contains_key(y)
}

/// The datagram kept is the last one.
proof fn lemma_stash_new(h1: Seq<Ev>, o1: Map<int, int>, j: int, q2: SpecQuicServer, m2: Map<PathId, Addr>, d: Seq<u8>, path: PathId, n: int)
    requires
        q2.stash == Some((d, path)),
        held_at(h1, o1, j, d, n),
        m2.contains_key(path) && ev_peer(h1[n]) == m2[path],
    ensures
        stash_came(h1, o1, j, q2, m2),
{
    if let Some((x, p)) = q2.stash {
        assert(x == d && p == path);
        assert(held_at(h1, o1, j, x, n) && ev_peer(h1[n]) == m2[p]);
    }
}

/// The datagram kept stays where the life goes on.
proof fn lemma_stash_older(h0: Seq<Ev>, h1: Seq<Ev>, o: Map<int, int>, o1: Map<int, int>, j: int, q: SpecQuicServer, q2: SpecQuicServer, m: Map<PathId, Addr>,
    m2: Map<PathId, Addr>)
    requires
        stash_came(h0, o, j, q, m),
        q2.stash == q.stash,
        h0.is_prefix_of(h1),
        o.submap_of(o1),
        addrs_grew(m, m2),
    ensures
        stash_came(h1, o1, j, q2, m2),
{
    if let Some((x, p)) = q.stash {
        let at = choose|at: int| #[trigger] held_at(h0, o, j, x, at) && ev_peer(h0[at]) == m[p];
        assert(o.dom().contains(at) && o1.contains_key(at) && o1[at] == o[at]);
        assert(h1[at] == h0[at]);
        assert(held_at(h1, o1, j, x, at));
    }
}

proof fn lemma_stash_still(h0: Seq<Ev>, h1: Seq<Ev>, o: Map<int, int>, o1: Map<int, int>, j: int, q: SpecQuicServer, q2: SpecQuicServer, m: Map<PathId, Addr>,
    m2: Map<PathId, Addr>)
    requires
        stash_came(h0, o, j, q, m),
        none_given(h0, h1, o, o1, j),
        q2.stash == q.stash || q2.stash is None,
        addrs_grew(m, m2),
    ensures
        stash_came(h1, o1, j, q2, m2),
{
    if let Some((d, p)) = q2.stash {
        let at = choose|at: int| #[trigger] held_at(h0, o, j, d, at) && ev_peer(h0[at]) == m[p];
        assert(h1[at] == h0[at]);
        assert(held_at(h1, o1, j, d, at));
    }
}

/// A step that takes up no packet.
#[verifier::spinoff_prover]
pub proof fn lemma_come_quiet(h: Seq<Ev>, h0: Seq<Ev>, h1: Seq<Ev>, o: Map<int, int>, o1: Map<int, int>, j: int, a: Seq<Act>, b: Seq<Act>, q: SpecQuicServer,
    q2: SpecQuicServer, m: Map<PathId, Addr>)
    requires
        came_told(h, h0, o, j, a, q, m),
        none_given(h0, h1, o, o1, j),
        a.is_prefix_of(b),
        conn_fed(q.h3s.conn, q2.h3s.conn, None, 0),
        q2.stash == q.stash,
    ensures
        came_told(h, h1, o1, j, b, q2, m),
{
    reveal(came_told);
    let (c, c2) = (q.h3s.conn, q2.h3s.conn);
    lemma_stash_still(h0, h1, o, o1, j, q, q2, m, m);
    assert(c2.rx_log =~= c.rx_log && forall|p: PathId| #[trigger] c2.paths.paths.ever(p) ==> c.paths.paths.ever(p)) by {
        reveal(conn_fed);
        if c2.rx_log.len() > c.rx_log.len() {
            assert(None == Some(c2.rx_log[c.rx_log.len() as int].path));
        }
        assert(c2.rx_log.take(c.rx_log.len() as int) =~= c2.rx_log);
    }
    assert forall|k: int| 0 <= k < c2.rx_log.len() implies has_come(h, b, #[trigger] c2.rx_log[k], m) by {
        lemma_come_on(h, a, b, c.rx_log[k], m, m);
    }
    assert forall|p: PathId| #[trigger] c2.paths.paths.ever(p) implies m.contains_key(p) && used(h, b, m[p]) by {
        lemma_used_on(h, a, b, m[p]);
    }
}

// =====================================================================================================================
// Packets taken
// =====================================================================================================================

/// The acts of a log are of the datagram `h[at]`, and none is a clock read.
pub proof fn lemma_log_at(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= k <= log.len(),
    ensures
        forall|i: int| 0 <= i < log_acts(log, n, k, at, r, m).len() ==> {
            let x = #[trigger] log_acts(log, n, k, at, r, m)[i];
            &&& !(x is Tick)
            &&& x matches Act::Opened { at: b, .. } ==> b == at
            &&& x matches Act::Refused { at: b, .. } ==> b == at
        },
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_at(log, n, k - 1, at, r, m);
    }
}

/// From `c` to `q2` a call at `t` took packets of the datagram `h[at]` of `path`: `log` is the log it began with.
pub open spec fn call_took(h: Seq<Ev>, c: SpecConn, q2: SpecQuicServer, log: Seq<TlsCall>, path: Option<PathId>, len: nat, at: int, t: u64, m2: Map<PathId, Addr>)
    -> bool {
    let c2 = q2.h3s.conn;
    &&& conn_fed(c, c2, path, len)
    &&& rx_pkts(c) == got_pkts(log) && rx_told(q2) && log.is_prefix_of(q2.log)
    &&& c2.rx_log.len() > c.rx_log.len() ==> 0 <= at < h.len() && (path matches Some(p) ==> m2.contains_key(p) && ev_peer(h[at]) == m2[p])
    &&& forall|k: int| c.rx_log.len() <= k < c2.rx_log.len() ==> (#[trigger] c2.rx_log[k]).now == t
}

/// ... each is an act.
#[verifier::spinoff_prover]
proof fn lemma_took_come(h: Seq<Ev>, c: SpecConn, q2: SpecQuicServer, log: Seq<TlsCall>, path: Option<PathId>, len: nat, at: int, t: u64, m2: Map<PathId, Addr>,
    a: Seq<Act>, r: int, k0: nat, k: int)
    requires
        call_took(h, c, q2, log, path, len, at, t, m2),
        c.rx_log.len() <= k < q2.h3s.conn.rx_log.len(),
        a.len() > 0 && time_of(h, a) == t || a.len() == 0 && ev_now(h[at]) == t && {
            let xs = log_acts(q2.log, log.len() as int, q2.log.len() as int, at, r, k0);
            xs.len() > 0 && (xs[0] is Opened || xs[0] is Refused)
        },
    ensures
        has_come(h, a + log_acts(q2.log, log.len() as int, q2.log.len() as int, at, r, k0), q2.h3s.conn.rx_log[k], m2),
        path == Some(q2.h3s.conn.rx_log[k].path),
{
    let (n, z) = (log.len() as int, q2.log.len() as int);
    let xs = log_acts(q2.log, n, z, at, r, k0);
    let b = a + xs;
    let x = q2.h3s.conn.rx_log[k];
    reveal(conn_fed);
    assert(rx_pkts(c).len() == c.rx_log.len() && rx_pkts(q2.h3s.conn).len() == q2.h3s.conn.rx_log.len());
    assert(rx_pkts(q2.h3s.conn)[k] == x.p);
    let e = lemma_got_new(log, q2.log, k);
    let i = lemma_got_act(q2.log, n, z, at, r, k0, e);
    lemma_log_at(q2.log, n, z, at, r, k0);
    let y = a.len() + i;
    assert(b[y] == xs[i]);
    let f = b.take(y + 1);
    assert forall|v: int| a.len() <= v < f.len() implies !(#[trigger] f[v] is Tick) by {
        assert(f[v] == xs[v - a.len()]);
    }
    if a.len() > 0 {
        assert(a.is_prefix_of(f)) by {
            assert(f.take(a.len() as int) =~= a);
        }
        lemma_time_still(h, a, f);
    } else {
        let g = f.take(1);
        assert(g[0] == xs[0]);
        assert(g.drop_last() =~= Seq::<Act>::empty());
        assert(g.is_prefix_of(f)) by {
            assert(f.take(1) =~= g);
        }
        assert(g.last() == xs[0]);
        assert(time_of(h, g) == ev_now(h[at]));
        lemma_time_still(h, g, f);
    }
    assert(came_as(h, b, x, m2, y));
}

/// A call that gave the connection a datagram.
#[verifier::spinoff_prover]
proof fn lemma_come_heard(h: Seq<Ev>, h0: Seq<Ev>, h1: Seq<Ev>, o: Map<int, int>, o1: Map<int, int>, j: int, a: Seq<Act>, q: SpecQuicServer, q2: SpecQuicServer,
    m: Map<PathId, Addr>, m2: Map<PathId, Addr>, path: Option<PathId>, len: nat, at: int, r: int, k0: nat, t: u64)
    requires
        came_told(h, h0, o, j, a, q, m),
        a.len() > 0 && time_of(h, a) == t,
        addrs_grew(m, m2),
        call_took(h, q.h3s.conn, q2, q.log, path, len, at, t, m2),
        stash_came(h1, o1, j, q2, m2),
    ensures
        came_told(h, h1, o1, j, a + log_acts(q2.log, q.log.len() as int, q2.log.len() as int, at, r, k0), q2, m2),
{
    let b = a + log_acts(q2.log, q.log.len() as int, q2.log.len() as int, at, r, k0);
    let (c, c2) = (q.h3s.conn, q2.h3s.conn);
    assert(a.is_prefix_of(b)) by {
        assert(b.take(a.len() as int) =~= a);
    }
    reveal(came_told);
    assert(forall|k: int| 0 <= k < c.rx_log.len() ==> #[trigger] c2.rx_log[k] == c.rx_log[k]) by {
        reveal(conn_fed);
        assert forall|k: int| 0 <= k < c.rx_log.len() implies #[trigger] c2.rx_log[k] == c.rx_log[k] by {
            assert(c2.rx_log.take(c.rx_log.len() as int)[k] == c2.rx_log[k]);
        }
    }
    assert forall|k: int| 0 <= k < c2.rx_log.len() implies has_come(h, b, #[trigger] c2.rx_log[k], m2) by {
        if k < c.rx_log.len() {
            assert(has_come(h, a, c.rx_log[k], m));
            lemma_come_on(h, a, b, c.rx_log[k], m, m2);
        } else {
            lemma_took_come(h, c, q2, q.log, path, len, at, t, m2, a, r, k0, k);
        }
    }
    assert forall|p: PathId| #[trigger] c2.paths.paths.ever(p) implies m2.contains_key(p) && used(h, b, m2[p]) by {
        if c.paths.paths.ever(p) {
            assert(m.contains_key(p));
            lemma_used_on(h, a, b, m[p]);
        } else {
            assert(path == Some(p) && c2.rx_log.len() > c.rx_log.len()) by {
                reveal(conn_fed);
            }
            let k = c.rx_log.len() as int;
            assert(has_come(h, b, c2.rx_log[k], m2));
            lemma_took_come(h, c, q2, q.log, path, len, at, t, m2, a, r, k0, k);
            let i = choose|i: int| #[trigger] came_as(h, b, c2.rx_log[k], m2, i);
            assert(from_there(h, b[i], m2[p]));
        }
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// The connection of slot `c` is as at `old`, of a life that stands; what the run says of it.
#[verifier::opaque]
pub open spec fn turn_at(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World) -> bool {
    &&& unit_at(h, cfg, old, u, new, w, w2)
    &&& world_ok(new, w2)
    &&& unit_turn(old, u)
    &&& recs_told(old, w)
    &&& amps_told(h, new, w2)
    &&& all_timed(h, old, w)
    &&& all_come(h, old, w)
}

/// The slots but `e`'s took no packets.
#[verifier::spinoff_prover]
proof fn lemma_come_rest(h: Seq<Ev>, old: SpecServer, new: SpecServer, w: World, w2: World, e: Option<ConnId>)
    requires
        all_come(h, old, w),
        rest_kept(old, new, w, w2, e),
        old.hist.is_prefix_of(new.hist),
        forall|c: ConnId| #[trigger] w2.who.contains_key(c) && e != Some(c) ==> none_given(old.hist, new.hist, w.owner, w2.owner, w.who[c]),
        e matches Some(c) ==> w2.who.contains_key(c) ==> slot_came(h, new, w2, c),
    ensures
        all_come(h, new, w2),
{
    reveal(all_come);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies slot_came(h, new, w2, c) by {
        if e != Some(c) {
            let j = w.who[c];
            assert(slot_came(h, old, w, c));
            lemma_come_quiet(h, old.hist, new.hist, w.owner, w2.owner, j, w.ls[j].acts, w2.ls[j].acts, old.slots[c].q, new.slots[c].q, old.slots[c].addrs);
        }
    }
}

/// `touched` gives the new events to slot `c`'s life alone.
pub proof fn lemma_touched_given(old: SpecServer, new: SpecServer, w: World, w2: World, c: ConnId, xs: Seq<Act>)
    requires
        world_ok(old, w),
        w.who.contains_key(c),
        acts_as(w2, touched(old, new, w, c, xs)),
        old.hist.is_prefix_of(new.hist),
    ensures
        forall|e: ConnId| #[trigger] w2.who.contains_key(e) && e != c ==> none_given(old.hist, new.hist, w.owner, w2.owner, w.who[e]),
        old.hist.len() == new.hist.len() || (forall|y: int| old.hist.len() <= y < new.hist.len() ==> !(#[trigger] new.hist[y] is Recv)) ==> none_given(
            old.hist,
            new.hist,
            w.owner,
            w2.owner,
            w.who[c],
        ),
{
    let n = old.hist.len() as int;
    assert(w2.owner == owned(w.owner, n, new.hist.len() as int, w.who[c]));
    assert forall|y: int| #[trigger] w2.owner.contains_key(y) implies w.owner.contains_key(y) && w2.owner[y] == w.owner[y] || n <= y < new.hist.len()
        && w2.owner[y] == w.who[c] by {
        if !w.owner.contains_key(y) {
            assert(vstd::set_lib::set_int_range(n, new.hist.len() as int).contains(y));
        }
    }
    assert(w.owner.submap_of(w2.owner));
    assert forall|e: ConnId| #[trigger] w2.who.contains_key(e) && e != c implies none_given(old.hist, new.hist, w.owner, w2.owner, w.who[e]) by {
        assert(w.who.contains_key(e) && w.who[e] != w.who[c]);
    }
}

/// Slot `c` was given a datagram, or read the one it kept: `h[at]`.
#[verifier::spinoff_prover]
proof fn lemma_heard_come(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, at: int, r: int,
    path: Option<PathId>, len: nat)
    requires
        turn_at(h, cfg, old, u, new, w, w2),
        w.who.contains_key(c),
        units_frame(old, new, Some(c)),
        old.hist.is_prefix_of(new.hist),
        acts_as(w2, heard_next(old, new, w, c, at, r)),
        addrs_grew(old.slots[c].addrs, new.slots[c].addrs),
        call_took(h, old.slots[c].q.h3s.conn, new.slots[c].q, old.slots[c].q.log, path, len, at, old.last_now, new.slots[c].addrs),
        stash_came(new.hist, w2.owner, w.who[c], new.slots[c].q, new.slots[c].addrs),
    ensures
        all_come(h, new, w2),
{
    let j = w.who[c];
    let xs = heard_more(w.ls[j], old.slots[c].q.log, new.slots[c].q.log, at, r);
    assert(world_ok(old, w) && all_come(h, old, w)) by {
        reveal(turn_at);
        reveal(unit_at);
    }
    lemma_touched_rest(old, new, w, w2, c, xs);
    lemma_touched_given(old, new, w, w2, c, xs);
    assert(slot_came(h, old, w, c)) by {
        reveal(all_come);
    }
    assert(w.ls[j].acts.len() > 0 && time_of(h, w.ls[j].acts) == old.last_now) by {
        reveal(turn_at);
        reveal(all_timed);
    }
    lemma_come_heard(h, old.hist, new.hist, w.owner, w2.owner, j, w.ls[j].acts, old.slots[c].q, new.slots[c].q, old.slots[c].addrs, new.slots[c].addrs, path,
        len, at, r, w.ls[j].acts.len(), old.last_now);
    assert(slot_came(h, new, w2, c));
    lemma_come_rest(h, old, new, w, w2, Some(c));
}

/// What a call at the time `t` logged is of `t`.
proof fn lemma_stamps_new(h0: Seq<Ev>, a: Seq<Act>, c: SpecConn, c2: SpecConn, m: Map<PathId, Addr>, t: u64)
    requires
        stamped(c, c2, t),
        conn_rec(h0, a, c, m, t),
    ensures
        forall|k: int| c.rx_log.len() <= k < c2.rx_log.len() ==> (#[trigger] c2.rx_log[k]).now == t,
{
    reveal(stamped);
    reveal(conn_rec);
}

/// A slot of `old`, as the run has it.
pub proof fn lemma_slot_at(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        turn_at(h, cfg, old, u, new, w, w2),
        old.slots.contains_key(c),
    ensures
        w.who.contains_key(c),
        old.slots[c].q.h3s.conn.rs is Some,
        rx_told(old.slots[c].q),
        addrs_apart(old.slots[c].addrs),
        conn_rec(old.hist, w.ls[w.who[c]].acts, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now),
        slot_came(h, old, w, c),
{
    reveal(turn_at);
    reveal(unit_at);
    assert(old.slots.dom().contains(c));
    assert(w.who.dom().contains(c));
    reveal(amps_told);
    assert(slot_amp(h, old, w, c));
    reveal(amp_told);
    reveal(all_come);
}

/// Every path of a connection has its address.
proof fn lemma_ever_addr(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId, p: PathId)
    requires
        amps_told(h, s, w),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.paths.paths.ever(p),
    ensures
        s.slots[c].addrs.contains_key(p),
{
    reveal(amps_told);
    assert(slot_amp(h, s, w, c));
    reveal(amp_told);
}

/// A path that a packet was logged on is one the connection had.
proof fn lemma_logged_ever(a: SpecConn, b: SpecConn, path: PathId, n: nat)
    requires
        conn_fed(a, b, Some(path), n),
        b.rx_log.len() > a.rx_log.len(),
    ensures
        b.paths.paths.has(path),
{
    reveal(conn_fed);
}

/// The datagram kept, after one was received.
#[verifier::spinoff_prover]
proof fn lemma_stash_next(h0: Seq<Ev>, h1: Seq<Ev>, o: Map<int, int>, o1: Map<int, int>, j: int, q: SpecQuicServer, q2: SpecQuicServer, m: Map<PathId, Addr>,
    m2: Map<PathId, Addr>, d: Seq<u8>, path: PathId, now: u64, rnd: SpecRand, ev: Seq<AppEvent>, n: int)
    requires
        receive_step(q, d, path, now, rnd, q2, ev),
        stash_came(h0, o, j, q, m),
        h0.is_prefix_of(h1),
        o.submap_of(o1),
        addrs_grew(m, m2),
        held_at(h1, o1, j, d, n),
        q2.h3s.conn.paths.paths.has(path) ==> m2.contains_key(path) && ev_peer(h1[n]) == m2[path],
    ensures
        stash_came(h1, o1, j, q2, m2),
{
    lemma_stash_held(q, d, path, now, rnd, q2, ev);
    if q2.stash is Some && q2.stash == q.stash {
        lemma_stash_older(h0, h1, o, o1, j, q, q2, m, m2);
    } else if q2.stash is Some {
        lemma_stash_new(h1, o1, j, q2, m2, d, path, n);
    } else {
        reveal(stash_came);
    }
}

/// Such a call, of a datagram delivered.
#[verifier::spinoff_prover]
proof fn lemma_took_dgram(h: Seq<Ev>, h0: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, q2: SpecQuicServer, m: Map<PathId, Addr>, m2: Map<PathId, Addr>, d: Seq<u8>,
    path: PathId, now: u64, rnd: SpecRand, ev: Seq<AppEvent>, n: int)
    requires
        q.h3s.conn.rs is Some,
        receive_step(q, d, path, now, rnd, q2, ev),
        rx_pkts(q.h3s.conn) == got_pkts(q.log),
        conn_rec(h0, a, q.h3s.conn, m, now),
        q2.h3s.conn.paths.paths.has(path) ==> 0 <= n < h.len() && m2.contains_key(path) && ev_peer(h[n]) == m2[path],
    ensures
        call_took(h, q.h3s.conn, q2, q.log, Some(path), d.len(), n, now, m2),
{
    lemma_feds_receive(q, d, path, now, rnd, q2, ev);
    lemma_told_steps(q, d, path, now, rnd, q2, ev, arbitrary(), arbitrary(), Seq::empty());
    lemma_receive_rx(q, d, path, now, rnd, q2, ev);
    lemma_by_prefix(q.log, q2.log, Some(d), rnd.tls);
    lemma_stamp_receive(q, d, path, now, rnd, q2, ev);
    lemma_stamps_new(h0, a, q.h3s.conn, q2.h3s.conn, m, now);
    if q2.h3s.conn.rx_log.len() > q.h3s.conn.rx_log.len() {
        lemma_logged_ever(q.h3s.conn, q2.h3s.conn, path, d.len());
    }
}

/// Whose the datagram just received is.
#[verifier::spinoff_prover]
proof fn lemma_dgram_owned(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, d: Seq<u8>, from: Addr, now: u64)
    requires
        turn_at(h, cfg, old, u, new, w, w2),
        u is Datagram && u->Datagram_now == now,
        new.hist == old.hist.push(Ev::Recv { now, from, bytes: d }),
        w.who.contains_key(c),
        acts_as(w2, heard_next(old, new, w, c, old.hist.len() as int, draw_ix(old.hist))),
    ensures
        ({
            let n = old.hist.len() as int;
            &&& w2.who.contains_key(c)
            &&& w.owner.submap_of(w2.owner)
            &&& held_at(new.hist, w2.owner, w.who[c], d, n)
            &&& old.hist.is_prefix_of(new.hist)
            &&& amps_told(h, new, w2) && now == old.last_now && h[n] == new.hist[n] && n < h.len() && ev_peer(h[n]) == from && ev_peer(new.hist[n]) == from
        }),
{
    let n = old.hist.len() as int;
    assert(new.hist.take(n) =~= old.hist);
    assert(amps_told(h, new, w2) && now == old.last_now && h[n] == new.hist[n] && n < h.len() && world_ok(new, w2) && !w.owner.contains_key(n)) by {
        reveal(turn_at);
        reveal(unit_at);
    }
    assert(vstd::set_lib::set_int_range(n, n + 1).contains(n));
}

#[verifier::spinoff_prover]
proof fn lemma_delivered_come(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        turn_at(h, cfg, old, u, new, w, w2),
        u matches Unit::Datagram { d, from, now, rnd } && delivered(old, c, d, from, now, rnd, new) && new.hist == old.hist.push(
            Ev::Recv { now, from, bytes: d },
        ),
        acts_as(w2, heard_next(old, new, w, c, old.hist.len() as int, draw_ix(old.hist))),
    ensures
        all_come(h, new, w2),
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (q, q2, n) = (old.slots[c].q, new.slots[c].q, old.hist.len() as int);
    let m2 = new.slots[c].addrs;
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_slot_at(h, cfg, old, u, new, w, w2, c);
    let j = w.who[c];
    lemma_dgram_owned(h, cfg, old, u, new, w, w2, c, d, from, now);
    lemma_path_apart(old.slots[c], from, path, new.slots[c]);
    if q2.h3s.conn.paths.paths.has(path) {
        assert(q2.h3s.conn.paths.paths.ever(path));
        lemma_ever_addr(h, new, w2, c, path);
        assert(m2[path] == from);
    }
    lemma_took_dgram(h, old.hist, w.ls[j].acts, q, q2, old.slots[c].addrs, m2, d, path, now, rnd, ev, n);
    assert(stash_came(new.hist, w2.owner, j, q2, m2)) by {
        assert(stash_came(old.hist, w.owner, j, q, old.slots[c].addrs)) by {
            reveal(came_told);
        }
        lemma_stash_next(old.hist, new.hist, w.owner, w2.owner, j, q, q2, old.slots[c].addrs, m2, d, path, now, rnd, ev, n);
    }
    lemma_heard_come(h, cfg, old, u, new, w, w2, c, n, draw_ix(old.hist), Some(path), d.len());
}

/// Datagram `at` came where the one kept did.
pub open spec fn kept_there(h0: Seq<Ev>, q: SpecQuicServer, m: Map<PathId, Addr>, at: int) -> bool {
    q.stash is Some ==> 0 <= at < h0.len() && (stash_path(q) matches Some(p) ==> m.contains_key(p) && ev_peer(h0[at]) == m[p])
}

/// The last such datagram is where `stash_ix` has it.
proof fn lemma_stash_at(h0: Seq<Ev>, o: Map<int, int>, j: int, s: SpecSlot)
    requires
        stash_came(h0, o, j, s.q, s.addrs),
    ensures
        kept_there(h0, s.q, s.addrs, stash_ix(h0, o, j, s)),
{
    if let Some((d, p)) = s.q.stash {
        let at = choose|at: int| #[trigger] held_at(h0, o, j, d, at) && ev_peer(h0[at]) == s.addrs[p];
        assert(kept_at(h0, o, j, s, at));
        lemma_stash_ix(h0, o, j, s);
    }
}

/// What a pump takes up is of the datagram kept.
#[verifier::spinoff_prover]
proof fn lemma_pump_took(h: Seq<Ev>, h0: Seq<Ev>, h1: Seq<Ev>, o: Map<int, int>, o1: Map<int, int>, j: int, a: Seq<Act>, q: SpecQuicServer, now: u64,
    rnd: SpecRand, q2: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat), m: Map<PathId, Addr>, at: int)
    requires
        kept_there(h0, q, m, at),
        pump_step(q, now, rnd, q2, ev, prog),
        came_told(h, h0, o, j, a, q, m),
        conn_rec(h0, a, q.h3s.conn, m, now),
        rx_told(q),
        h0.is_prefix_of(h),
        none_given(h0, h1, o, o1, j),
        quictls::api_spec::qs_view::stash_on_path(q),
    ensures
        call_took(h, q.h3s.conn, q2, q.log, stash_path(q), 0, at, now, m),
        stash_came(h1, o1, j, q2, m),
{
    lemma_feds_pump(q, now, rnd, q2, ev, prog);
    lemma_told_steps(q, Seq::empty(), 0, now, rnd, q2, ev, prog, arbitrary(), Seq::empty());
    lemma_pump_rx(q, now, rnd, q2, ev, prog);
    lemma_by_prefix(q.log, q2.log, stashed(q), rnd.tls);
    assert(stamped(q.h3s.conn, q2.h3s.conn, now)) by {
        reveal(pump_step);
    }
    lemma_stamps_new(h0, a, q.h3s.conn, q2.h3s.conn, m, now);
    assert(stash_came(h0, o, j, q, m)) by {
        reveal(came_told);
    }
    lemma_stash_still(h0, h1, o, o1, j, q, q2, m, m);
    if q.stash is Some {
        assert(h0[at] == h[at]);
    } else {
        assert(q2.h3s.conn.rx_log.len() == q.h3s.conn.rx_log.len()) by {
            reveal(conn_fed);
            if q2.h3s.conn.rx_log.len() > q.h3s.conn.rx_log.len() {
                assert(None == Some(q2.h3s.conn.rx_log[q.h3s.conn.rx_log.len() as int].path));
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_pump_come(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        u is Pump,
        turn_at(h, cfg, old, u, new, w, w2),
    ensures
        all_come(h, new, w2),
{
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    assert(unit_ok(old, u, new) && now == old.last_now && acts_as(w2, moved_next(old, u, new, w)) && amps_told(h, new, w2) && world_ok(old, w)
        && new.hist.is_prefix_of(h)) by {
        reveal(turn_at);
        reveal(unit_at);
    }
    crate::fed_once::lemma_pumped(old, u, new);
    let (c, ev, prog) = pumped(old, u, new);
    let (c0, ev0, prog0) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        old.backlog.contains(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
            old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) && units_frame(old, new, Some(c)) && new.hist == old.hist && new.slots[c].addrs
            == old.slots[c].addrs;
    let x0 = (c0, ev0, prog0);
    assert(pump_step(old.slots[x0.0].q, now, rnd, new.slots[x0.0].q, x0.1, x0.2));
    let (q, q2) = (old.slots[c].q, new.slots[c].q);
    assert(pump_step(q, now, rnd, q2, ev, prog) && units_frame(old, new, Some(c)) && new.slots.contains_key(c));
    let m = old.slots[c].addrs;
    assert(new.slots[c].addrs == m) by {
        if c != c0 {
            assert(new.slots[c] == old.slots[c]);
        }
    }
    lemma_slot_at(h, cfg, old, u, new, w, w2, c);
    let j = w.who[c];
    let at = stash_ix(old.hist, w.owner, j, old.slots[c]);
    let xs = heard_more(w.ls[j], q.log, q2.log, at, draw_ix(old.hist));
    assert(acts_as(w2, heard_next(old, new, w, c, at, draw_ix(old.hist)))) by {
        reveal(moved_next);
    }
    assert(old.hist.is_prefix_of(new.hist)) by {
        assert(new.hist.take(old.hist.len() as int) =~= old.hist);
    }
    lemma_touched_given(old, new, w, w2, c, xs);
    assert(stash_came(old.hist, w.owner, j, q, m)) by {
        reveal(came_told);
    }
    lemma_stash_at(old.hist, w.owner, j, old.slots[c]);
    assert(quictls::api_spec::qs_view::stash_on_path(q)) by {
        reveal(turn_at);
        reveal(unit_at);
        reveal(crate::slot_paths::slots_on_paths);
    }
    lemma_pump_took(h, old.hist, new.hist, w.owner, w2.owner, j, w.ls[j].acts, q, now, rnd, q2, ev, prog, m, at);
    lemma_heard_come(h, cfg, old, u, new, w, w2, c, at, draw_ix(old.hist), stash_path(q), 0);
}

/// The connection that the datagram `h[n]` made.
#[verifier::spinoff_prover]
proof fn lemma_born_here(h: Seq<Ev>, h1: Seq<Ev>, o: Map<int, int>, j: int, n: int, d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams,
    q: SpecQuicServer, ev: Seq<AppEvent>, from: Addr, a: Seq<Act>, rx: int)
    requires
        accepted_ok(d, 0, now, r, tp, Some(q), ev),
        0 <= n < h.len(),
        h[n] == (Ev::Recv { now, from, bytes: d }),
        a == log_acts(q.log, 1, q.log.len() as int, n, rx, 0),
        a.len() > 0 && (a[0] is Opened || a[0] is Refused),
    ensures
        came_told(h, h1, o, j, a, q, Map::empty().insert(0, from)),
{
    let m: Map<PathId, Addr> = Map::empty().insert(0, from);
    let c0 = lemma_feds_accept(d, 0, now, r, tp, q, ev);
    lemma_accept_rx(d, 0, now, r, tp, q, ev);
    lemma_told_steps(q, d, 0, now, r, q, ev, arbitrary(), tp, Seq::empty());
    lemma_stamp_accept(d, 0, now, r, tp, q, ev);
    let od = quictls::cids::initial_od(d)->0;
    let born = seq![TlsCall::Born { odcid: od }];
    assert(born.is_prefix_of(q.log)) by {
        reveal(quictls::api_spec::qs_heard::born_by);
        lemma_by_prefix(born, q.log, Some(d), r.tls);
    }
    assert(got_pkts(born) =~= Seq::empty()) by {
        assert(born.drop_last() =~= Seq::<TlsCall>::empty());
        assert(got_pkts(born.drop_last()) =~= Seq::empty());
    }
    assert(rx_pkts(c0) =~= Seq::empty());
    let e = Seq::<Act>::empty();
    let (n1, z) = (born.len() as int, q.log.len() as int);
    lemma_log_at(q.log, 1, z, n, rx, 0);
    assert(from_there(h, a[0], from));
    assert(used(h, a, from));
    assert(call_took(h, c0, q, born, Some(0), d.len(), n, now, m));
    assert(e + a =~= a);
    reveal(came_told);
    assert forall|k: int| 0 <= k < q.h3s.conn.rx_log.len() implies has_come(h, a, #[trigger] q.h3s.conn.rx_log[k], m) by {
        lemma_took_come(h, c0, q, born, Some(0), d.len(), n, now, m, e, rx, 0, k);
    }
    assert forall|p: PathId| #[trigger] q.h3s.conn.paths.paths.ever(p) implies m.contains_key(p) && used(h, a, m[p]) by {
        reveal(conn_fed);
        assert(p == 0);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_born_come(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        turn_at(h, cfg, old, u, new, w, w2),
        u matches Unit::Datagram { d, from, now, rnd } && accepted(old, d, from, now, rnd, new),
        acts_as(w2, born_next(old, w, new_slot(old, new), life_of(new.slots[new_slot(old, new)].q, u->Datagram_d, old.hist.len() as int, draw_ix(old.hist)))),
    ensures
        all_come(h, new, w2),
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (n, rx) = (old.hist.len() as int, draw_ix(old.hist));
    let r = rand_keyed(rnd, old.cfg.reset_key);
    let (c1, tp, ev) = choose|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
        new.slots.contains_key(c) && !old.slots.contains_key(c) && tp_for(tp, old.cfg.params, token_od(old, d, from, now))
            && #[trigger] accepted_ok(d, 0, now, r, tp, Some(new.slots[c].q), ev)
            && new.slots[c].q.tls.cfg == old.cfg.chains && new.slots[c].addrs == Map::empty().insert(0, from) && new.slots[c].started == now
            && units_frame(old, new, Some(c));
    let c = new_slot(old, new);
    assert(new.slots.contains_key(c) && !old.slots.contains_key(c));
    assert(c == c1);
    assert(old.hist.is_prefix_of(new.hist)) by {
        assert(new.hist.take(n) =~= old.hist);
    }
    assert(world_ok(old, w) && world_ok(new, w2) && all_come(h, old, w) && new.hist.is_prefix_of(h)) by {
        reveal(turn_at);
        reveal(unit_at);
    }
    assert(h[n] == new.hist[n]);
    let j = w.ls.len() as int;
    let q = new.slots[c].q;
    assert(w2.who[c] == j && w2.who.contains_key(c));
    let a = w2.ls[j].acts;
    assert(ticks_ok(new.hist, w2.ls[j]));
    lemma_born_here(h, new.hist, w2.owner, j, n, d, now, r, tp, q, ev, from, a, rx);
    assert(slot_came(h, new, w2, c));
    assert(rest_kept(old, new, w, w2, Some(c)) && forall|e: ConnId| #[trigger] w2.who.contains_key(e) && Some(c) != Some(e) ==> none_given(
        old.hist,
        new.hist,
        w.owner,
        w2.owner,
        w.who[e],
    )) by {
        assert(!w.owner.contains_key(n));
        assert forall|e: ConnId| #[trigger] w2.who.contains_key(e) && Some(c) != Some(e) implies {
            &&& w.who.contains_key(e) && w2.who[e] == w.who[e]
            &&& slot_still(old, new, e)
            &&& acts_idle(w.ls[w.who[e]].acts, w2.ls[w.who[e]].acts)
            &&& unsent_from(w2.ls[w.who[e]].acts, w.ls[w.who[e]].acts.len() as int)
            &&& none_given(old.hist, new.hist, w.owner, w2.owner, w.who[e])
        } by {
            assert(w.who.contains_key(e));
            assert(old.slots.dom().contains(e));
            assert(old.slots.contains_key(e));
            lemma_same_still(old, new, e);
            let a = w.ls[w.who[e]].acts;
            assert(a.take(a.len() as int) =~= a);
        }
    }
    lemma_come_rest(h, old, new, w, w2, Some(c));
}

/// `i` transmits of a chain: nothing taken up.
#[verifier::spinoff_prover]
pub proof fn lemma_chain_come(h: Seq<Ev>, h0: Seq<Ev>, o: Map<int, int>, j: int, h1: Seq<Ev>, n: int, s0: SpecSlot, now: u64, paths: Seq<PathId>,
    chain: Seq<SpecQuicServer>, k: int, a: Seq<Act>, i: int)
    requires
        0 <= i <= k,
        chain[0] == s0.q,
        forall|x: int| 0 <= x < k ==> #[trigger] sent_at(h1, n, s0, now, paths, chain, x),
        came_told(h, h0, o, j, a, s0.q, s0.addrs),
        s0.q.h3s.conn.rs is Some,
    ensures
        came_told(h, h0, o, j, a, chain[i], s0.addrs),
        chain[i].h3s.conn.rs is Some,
    decreases i,
{
    if i > 0 {
        let y = i - 1;
        lemma_chain_come(h, h0, o, j, h1, n, s0, now, paths, chain, k, a, y);
        assert(sent_at(h1, n, s0, now, paths, chain, y));
        lemma_one_sent(h, h0, o, j, a, chain[y], now, chain[i], paths[y], ev_data(h1[n + y]), s0.addrs);
    }
}

/// A poll processes nothing and takes up no path.
#[verifier::spinoff_prover]
pub proof fn lemma_poll_same(q: SpecQuicServer, now: u64, q2: SpecQuicServer, p: PathId, out: Seq<u8>) -> (z: SpecConn)
    requires
        transmit_step(q, now, q2, Some(p), out),
        q.h3s.conn.rs is Some,
    ensures
        conn_fed(q.h3s.conn, z, None, 0),
        q2.h3s.conn.rs is Some,
        q2.h3s.conn.rx_log == z.rx_log,
        forall|i: PathId| #[trigger] q2.h3s.conn.paths.paths.ever(i) == z.paths.paths.ever(i),
        q2.h3s.conn.paths.paths.ever(p),
{
    let (z, dg) = lemma_feds_transmit(q, now, q2, Some(p), out);
    lemma_fed_some(q.h3s.conn, z, None, 0);
    assert(q2.h3s.conn.rs is Some) by {
        reveal(trs_lawful);
    }
    reveal(paths_sent);
    z
}

#[verifier::spinoff_prover]
proof fn lemma_one_sent(h: Seq<Ev>, h0: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, q: SpecQuicServer, now: u64, q2: SpecQuicServer, p: PathId, out: Seq<u8>,
    m: Map<PathId, Addr>)
    requires
        transmit_step(q, now, q2, Some(p), out),
        came_told(h, h0, o, j, a, q, m),
        q.h3s.conn.rs is Some,
    ensures
        came_told(h, h0, o, j, a, q2, m),
        q2.h3s.conn.rs is Some,
{
    lemma_transmit_rx(q, now, q2, Some(p), out);
    let z = lemma_poll_same(q, now, q2, p, out);
    let y = SpecQuicServer { h3s: quic::api_spec::h3s_view::SpecH3Server { conn: z, ..q.h3s }, ..q };
    lemma_come_quiet(h, h0, h0, o, o, j, a, a, q, y, m);
    reveal(came_told);
    assert(stash_came(h0, o, j, y, m));
}

#[verifier::spinoff_prover]
proof fn lemma_transmit_come(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        u is Transmit,
        turn_at(h, cfg, old, u, new, w, w2),
    ensures
        all_come(h, new, w2),
{
    let (c, now, n) = (u->Transmit_slot, u->Transmit_now, old.hist.len() as int);
    let k = new.hist.len() - n;
    assert(unit_ok(old, u, new) && acts_as(w2, moved_next(old, u, new, w)) && world_ok(old, w)) by {
        reveal(turn_at);
        reveal(unit_at);
    }
    let gs = crate::sealed::unit_gens(old, c, now, new);
    let (q0, q, m) = (old.slots[c].q, new.slots[c].q, old.slots[c].addrs);
    let xs = sent_acts(n, q0, q, k, gs);
    assert(sent_ok(old, c, now, new));
    lemma_slot_at(h, cfg, old, u, new, w, w2, c);
    assert(acts_as(w2, touched(old, new, w, c, xs))) by {
        reveal(moved_next);
    }
    lemma_touched_rest(old, new, w, w2, c, xs);
    let j = w.who[c];
    let a = w.ls[j].acts;
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    assert forall|y: int| n <= y < new.hist.len() implies !(#[trigger] new.hist[y] is Recv) by {
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, y - n));
    }
    lemma_touched_given(old, new, w, w2, c, xs);
    lemma_chain_come(h, old.hist, w.owner, j, new.hist, n, old.slots[c], now, paths, chain, k, a, k);
    let p = chain[k];
    assert(q == chain[k + 1]);
    if q != p {
        lemma_no_poll(p, now, q);
    } else {
        lemma_fed_kept(p.h3s.conn, q.h3s.conn, None, 0);
    }
    assert(a.is_prefix_of(w2.ls[j].acts)) by {
        assert(w2.ls[j].acts.take(a.len() as int) =~= a);
    }
    lemma_come_quiet(h, old.hist, new.hist, w.owner, w2.owner, j, a, w2.ls[j].acts, p, q, m);
    assert(slot_came(h, new, w2, c));
    assert(all_come(h, old, w)) by {
        reveal(turn_at);
    }
    lemma_come_rest(h, old, new, w, w2, Some(c));
}

/// A unit that took no packet and sent nothing.
#[verifier::spinoff_prover]
proof fn lemma_still_come(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        turn_at(h, cfg, old, u, new, w, w2),
        !(u is Transmit) && !(u is Pump),
        old.hist.is_prefix_of(new.hist),
        u is Datagram ==> new.slots.dom() == old.slots.dom() && acts_as(w2, w),
        u matches Unit::Datagram { d, from, now, rnd } ==> !(route_spec(old.route, d) matches SpecRoute::Existing(e) && old.slots.contains_key(e)
            && delivered(old, e, d, from, now, rnd, new)),
    ensures
        all_come(h, new, w2),
{
    assert(unit_at(h, cfg, old, u, new, w, w2) && all_come(h, old, w)) by {
        reveal(turn_at);
    }
    reveal(unit_at);
    assert(rest_kept(old, new, w, w2, None) && forall|c: ConnId| #[trigger] w2.who.contains_key(c) ==> none_given(
        old.hist,
        new.hist,
        w.owner,
        w2.owner,
        w.who[c],
    )) by {
        reveal(moved_next);
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies {
            &&& w.who.contains_key(c) && w2.who[c] == w.who[c]
            &&& slot_still(old, new, c)
            &&& acts_idle(w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts)
            &&& unsent_from(w2.ls[w.who[c]].acts, w.ls[w.who[c]].acts.len() as int)
            &&& no_drop(w.ls[w.who[c]].acts) ==> no_drop(w2.ls[w.who[c]].acts)
            &&& none_given(old.hist, new.hist, w.owner, w2.owner, w.who[c])
        } by {
            assert(w.who.contains_key(c));
            assert(old.slots.dom().contains(c));
            assert(new.slots.dom().contains(c));
            assert(old.slots.contains_key(c) && new.slots.contains_key(c));
            lemma_unit_still(old, u, new, c);
            let (a, b) = (w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts);
            assert(a.take(a.len() as int) =~= a);
            assert(b.take(a.len() as int) =~= a);
            assert(w2.owner == w.owner);
        }
    }
    lemma_come_rest(h, old, new, w, w2, None);
}

/// One unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_come(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        turn_at(h, cfg, old, u, new, w, w2),
        old.hist.is_prefix_of(new.hist),
    ensures
        all_come(h, new, w2),
{
    if u is Transmit {
        lemma_transmit_come(h, cfg, old, u, new, w, w2);
    } else if u is Pump {
        lemma_pump_come(h, cfg, old, u, new, w, w2);
    } else if let Unit::Datagram { d, from, now, rnd } = u {
        assert(dispatch_ok(old, d, from, now, rnd, new) && acts_as(w2, dgram_next(old, u, new, w))) by {
            reveal(turn_at);
            reveal(unit_at);
            reveal(moved_next);
        }
        match crate::theorem::shell_route(old, d, from) {
            SpecRoute::Existing(c) if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) => {
                lemma_delivered_come(h, cfg, old, u, new, w, w2, c);
            },
            SpecRoute::NewInitial if new.slots != old.slots => {
                assert(initial_ok(old, d, from, now, rnd, new));
                assert(accepted(old, d, from, now, rnd, new));
                lemma_born_come(h, cfg, old, u, new, w, w2);
            },
            _ => {
                assert(new.slots.dom() =~= old.slots.dom());
                lemma_still_come(h, cfg, old, u, new, w, w2);
            },
        }
    } else {
        lemma_still_come(h, cfg, old, u, new, w, w2);
    }
}

// =====================================================================================================================
// Time
// =====================================================================================================================

/// A unit that reads no clock adds no clock read to a life.
#[verifier::spinoff_prover]
proof fn lemma_moved_plain(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        world_ok(old, w),
        0 <= j < w.ls.len(),
        !(u is Observe && u->e is Clock),
    ensures
        ({
            let (a, b) = (w.ls[j].acts, moved_next(old, u, new, w).ls[j].acts);
            a.is_prefix_of(b) && forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Tick)
        }),
{
    hide(world_ok);
    reveal(moved_next);
    let (a, b) = (w.ls[j].acts, moved_next(old, u, new, w).ls[j].acts);
    if u is Pump {
        let e = pumped(old, u, new).0;
        let (o, z) = (old.slots[e].q.log, new.slots[e].q.log);
        lemma_log_at(z, o.len() as int, z.len() as int, stash_ix(old.hist, w.owner, w.who[e], old.slots[e]), draw_ix(old.hist), w.ls[w.who[e]].acts.len());
    } else if let Unit::Datagram { d, .. } = u {
        if let SpecRoute::Existing(e) = crate::theorem::shell_route(old, d, u->Datagram_from) {
            let (o, z) = (old.slots[e].q.log, new.slots[e].q.log);
            lemma_log_at(z, o.len() as int, z.len() as int, old.hist.len() as int, draw_ix(old.hist), w.ls[w.who[e]].acts.len());
        }
    }
    assert(b.take(a.len() as int) =~= a);
}

/// A unit adds a clock read to each life if it is one, and none if it is not.
#[verifier::spinoff_prover]
proof fn lemma_moved_time(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        new.hist.is_prefix_of(h),
        w.who.contains_key(c),
        w.ls[w.who[c]].acts.len() > 0,
        time_of(h, w.ls[w.who[c]].acts) == old.last_now,
        moved_next(old, u, new, w).who.contains_key(c),
        moved_next(old, u, new, w).who[c] == w.who[c],
    ensures
        ({
            let b = moved_next(old, u, new, w).ls[w.who[c]].acts;
            b.len() > 0 && time_of(h, b) == new.last_now
        }),
{
    let j = w.who[c];
    let (a, b) = (w.ls[j].acts, moved_next(old, u, new, w).ls[j].acts);
    crate::home_rtt::lemma_quiet_now(old, u, new);
    if u is Observe && u->e is Clock {
        let n = old.hist.len() as int;
        assert(h[n] == new.hist[n]);
        reveal(moved_next);
        assert(b =~= a.push(Act::Tick { at: n }));
        assert(b.last() == (Act::Tick { at: n }));
    } else {
        lemma_moved_plain(old, u, new, w, j);
        lemma_time_still(h, a, b);
    }
}

/// Each life has the clock's time after the unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_timed(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        turn_at(h, cfg, old, u, new, w, w2),
        who_kept(w, w2),
        w2 == moved_next(old, u, new, w),
    ensures
        all_timed(h, new, w2),
{
    assert(world_ok(old, w) && world_ok(new, w2) && unit_ok(old, u, new) && new.hist.is_prefix_of(h) && all_timed(h, old, w)) by {
        reveal(turn_at);
        reveal(unit_at);
    }
    reveal(all_timed);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies w2.ls[w2.who[c]].acts.len() > 0 && time_of(h, w2.ls[w2.who[c]].acts)
        == new.last_now by {
        if w.who.contains_key(c) {
            lemma_moved_time(h, old, u, new, w, c);
        } else {
            lemma_born_time(h, cfg, old, u, new, w, w2, c);
        }
    }
}

/// A slot that is new is the one a datagram made.
#[verifier::spinoff_prover]
proof fn lemma_born_acts(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        moved_next(old, u, new, w).who.contains_key(c),
        !w.who.contains_key(c),
    ensures
        u is Datagram,
        new.hist == old.hist.push(Ev::Recv { now: u->Datagram_now, from: u->Datagram_from, bytes: u->Datagram_d }),
        ({
            let v = moved_next(old, u, new, w);
            v.who[c] == w.ls.len() && v.ls.len() == w.ls.len() + 1 && v.ls[w.ls.len() as int].acts == {
                let log = new.slots[new_slot(old, new)].q.log;
                log_acts(log, 1, log.len() as int, old.hist.len() as int, draw_ix(old.hist), 0)
            }
        }),
{
    reveal(moved_next);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(u is Datagram && new.slots != old.slots && crate::theorem::shell_route(old, d, from) is NewInitial);
    assert(dispatch_ok(old, d, from, now, rnd, new));
    assert(initial_ok(old, d, from, now, rnd, new));
    assert(accepted(old, d, from, now, rnd, new));
}

/// A life begins at the time of the datagram it begins with.
proof fn lemma_first_time(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        a.len() > 0,
        (a[0] matches Act::Opened { at, .. } && at == n) || (a[0] matches Act::Refused { at, .. } && at == n),
        forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i] is Tick),
    ensures
        time_of(h, a) == ev_now(h[n]),
{
    let g = a.take(1);
    assert(g.drop_last() =~= Seq::<Act>::empty());
    assert(g.last() == a[0]);
    assert(time_of(h, g) == ev_now(h[n]));
    lemma_time_still(h, g, a);
}

/// The first of the acts born in a unit is of the event at `n`.
#[verifier::spinoff_prover]
proof fn lemma_born_first(h: Seq<Ev>, hist: Seq<Ev>, log: Seq<TlsCall>, l: Life, n: int, d: int)
    requires
        ticks_ok(hist, l),
        l.acts == log_acts(log, 1, log.len() as int, n, d, 0),
    ensures
        l.acts.len() > 0,
        time_of(h, l.acts) == ev_now(h[n]),
{
    lemma_log_at(log, 1, log.len() as int, n, d, 0);
    lemma_first_time(h, l.acts, n);
}

#[verifier::spinoff_prover]
proof fn lemma_born_time(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        turn_at(h, cfg, old, u, new, w, w2),
        w2 == moved_next(old, u, new, w),
        w2.who.contains_key(c),
        !w.who.contains_key(c),
    ensures
        w2.ls[w2.who[c]].acts.len() > 0,
        time_of(h, w2.ls[w2.who[c]].acts) == new.last_now,
{
    hide(unit_ok);
    assert(world_ok(new, w2) && unit_ok(old, u, new) && new.hist.is_prefix_of(h) && unit_turn(old, u)) by {
        reveal(turn_at);
        reveal(unit_at);
    }
    crate::home_rtt::lemma_quiet_now(old, u, new);
    lemma_born_acts(old, u, new, w, c);
    let (j, n) = (w2.who[c], old.hist.len() as int);
    let a = w2.ls[j].acts;
    assert(ticks_ok(new.hist, w2.ls[j]));
    assert(h[n] == new.hist[n]);
    assert(ev_now(h[n]) == new.last_now);
    lemma_born_first(h, new.hist, new.slots[new_slot(old, new)].q.log, w2.ls[j], n, draw_ix(old.hist));
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// What HTTP/3 read and answered in the unit takes no packet and no time.
#[verifier::spinoff_prover]
proof fn lemma_said_come(h: Seq<Ev>, s: SpecServer, v: World, w: World)
    requires
        all_come(h, s, v),
        all_timed(h, s, v),
        world_ok(s, v),
        w.who == v.who && w.owner == v.owner,
        says(v.ls, w.ls),
    ensures
        all_come(h, s, w),
        all_timed(h, s, w),
{
    assert(s.hist.take(s.hist.len() as int) =~= s.hist);
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies {
        &&& acts_idle(v.ls[v.who[c]].acts, w.ls[v.who[c]].acts)
        &&& unsent_from(w.ls[v.who[c]].acts, v.ls[v.who[c]].acts.len() as int)
        &&& no_drop(v.ls[v.who[c]].acts) ==> no_drop(w.ls[v.who[c]].acts)
        &&& time_of(h, w.ls[w.who[c]].acts) == s.last_now && w.ls[w.who[c]].acts.len() > 0
        &&& slot_still(s, s, c)
    } by {
        reveal(all_timed);
        let j = v.who[c];
        assert(v.who.contains_key(c));
        assert(said_on(v.ls[j], w.ls[j]));
        lemma_said_idle(v.ls[j], w.ls[j]);
        lemma_same_still(s, s, c);
        assert forall|i: int| v.ls[j].acts.len() <= i < w.ls[j].acts.len() implies !(#[trigger] w.ls[j].acts[i] is Tick) by {
            assert(is_said(w.ls[j].acts[i]));
        }
        lemma_time_still(h, v.ls[j].acts, w.ls[j].acts);
    }
    reveal(all_timed);
    lemma_come_rest(h, s, s, v, w, None);
}

proof fn lemma_come_same(h: Seq<Ev>, s: SpecServer, v: World, w: World)
    requires
        all_come(h, s, v),
        all_timed(h, s, v),
        forall|c: ConnId| #[trigger] v.who.contains_key(c) ==> 0 <= v.who[c] < v.ls.len(),
        acts_as(w, v),
    ensures
        all_come(h, s, w),
        all_timed(h, s, w),
{
    reveal(all_come);
    reveal(all_timed);
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies slot_came(h, s, w, c) by {
        assert(slot_came(h, s, v, c));
        assert(w.ls[w.who[c]].acts == v.ls[v.who[c]].acts);
    }
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies w.ls[w.who[c]].acts.len() > 0 && time_of(h, w.ls[w.who[c]].acts) == s.last_now by {
        assert(v.who.contains_key(c));
        assert(w.ls[w.who[c]].acts == v.ls[v.who[c]].acts);
    }
}

/// `v` is `w` and what the unit did, `w2` the lives of the next view.
#[verifier::spinoff_prover]
proof fn lemma_come_step(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, v: World, w2: World)
    requires
        v == moved_next(old, u, new, w),
        unit_at(h, cfg, old, u, new, w, v),
        acts_as(w2, acts_next(old, u, new, w)),
        old.hist.is_prefix_of(new.hist),
        unit_turn(old, u),
        recs_told(old, w),
        who_kept(w, w2),
        all_come(h, old, w),
        all_timed(h, old, w),
    ensures
        all_come(h, new, w2),
        all_timed(h, new, w2),
{
    lemma_amps_moved(h, cfg, old, u, new, w, v);
    assert(world_ok(new, v)) by {
        reveal(unit_at);
    }
    assert(turn_at(h, cfg, old, u, new, w, v)) by {
        reveal(turn_at);
    }
    let b = acts_next(old, u, new, w);
    lemma_moved(old, u, new, w);
    lemma_unit_come(h, cfg, old, u, new, w, v);
    lemma_unit_timed(h, cfg, old, u, new, w, v);
    lemma_said_come(h, new, v, b);
    lemma_come_same(h, new, b, w2);
}

/// The next world has the acts that the unit writes.
#[verifier::spinoff_prover]
pub proof fn lemma_led_as(run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        0 <= i,
    ensures
        acts_as(led_of(run, units, i + 1).0, acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0)),
{
    reveal(led_next);
}

/// A view's history is where the history was.
pub proof fn lemma_hist_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 < k <= units.len(),
    ensures
        run[k].hist.len() <= h.len() && run[k].hist == h.take(run[k].hist.len() as int) && run[k - 1].hist.is_prefix_of(run[k].hist),
{
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    let i = k - 1;
    assert(run[i + 1].hist.take(run[i].hist.len() as int) == run[i].hist && run[i].hist.len() <= run[i + 1].hist.len());
    assert(run[i].hist.is_prefix_of(run[k].hist));
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_come_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_come(h, run[k], led_of(run, units, k).0),
        all_timed(h, run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_come_upto(h, cfg, run, units, i);
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        lemma_amps_upto(h, cfg, run, units, i);
        lemma_amps_upto(h, cfg, run, units, k);
        let v = lemma_moved_at(h, cfg, run, units, i);
        lemma_led_as(run, units, i);
        lemma_led_recs(h, cfg, run, units, i);
        lemma_hist_at(h, cfg, run, units, k);
        lemma_come_step(h, cfg, run[i], units[i], run[k], w, v, w2);
    } else {
        reveal(all_come);
        reveal(all_timed);
    }
}

} // verus!
