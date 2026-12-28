//! RFC 9000 §9: the addresses a connection holds are those it opened a packet from, at every view of a run (master clause E4, `takes_from`;
//! docs/rca/2026-12-24-slot-before-open.md). `heard_from` is said of one connection and its life's acts, and `amps.rs` carries it over each
//! unit: a path new to a connection still open came with a packet processed (`conn_fed`), and a packet processed came on a path held. So when
//! the shell drops a datagram for want of a path (`paths_full`), the acts themselves name `MAX_PATHS` other addresses (`lemma_full_shut`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{hs_from, is_hs_from, lemma_got_act, lemma_got_new, no_drop};
use crate::exact::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::acts_idle;
use crate::master::at_home;
use crate::master::progress::{addrs, takes_from};
use crate::master::*;
use crate::recs::addrs_grew;
use crate::theorem::*;
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::hs_home::{hs_fed, hs_in};
use quic::datagram::PathId;
use quic::path::MAX_PATHS;
use quictls::api_spec::qs_acts::{got_pkts, lemma_got_push};
use quictls::api_spec::qs_link::rx_pkts;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;

verus! {

pub open spec fn is_from(h: Seq<Ev>, x: Act, to: Addr) -> bool {
    x matches Act::Opened { at, .. } && ev_peer(h[at]) == to
}

/// A packet from `to` opened.
pub open spec fn came(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> bool {
    exists|i: int| 0 <= i < a.len() && is_from(h, #[trigger] a[i], to)
}

pub open spec fn addr_held(m: Map<PathId, Addr>, to: Addr) -> bool {
    exists|p: PathId| #[trigger] m.contains_key(p) && m[p] == to
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# Once an endpoint has successfully processed a Handshake packet from
//# the peer, it can consider the peer address to have been validated.
/// While `c` is open, every Handshake packet opened came from the address of the handshake's path, and `c` logged one.
#[verifier::opaque]
pub open spec fn hs_at_home(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>) -> bool {
    c.v_phase_spec() is Open ==> forall|to: Addr| #[trigger] hs_from(h, a, to) ==> m.contains_key(c.hs.hs_path) && m[c.hs.hs_path] == to && hs_in(c.rx_log)
}

/// An open connection `c` with the addresses `m` holds no path, but its first, that no packet opened from; and every packet opened came from
/// an address held.
#[verifier::opaque]
pub open spec fn heard_from(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>) -> bool {
    &&& c.v_phase_spec() is Open ==> forall|p: PathId| #[trigger] c.paths.paths.has(p) && p != 0 ==> m.contains_key(p) && came(h, a, m[p])
    &&& forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Opened ==> addr_held(m, ev_peer(h[a[i]->Opened_at]))
    &&& hs_at_home(h, a, c, m)
}

/// A step's new Handshake packets are of its datagram's `path`, the handshake's.
#[verifier::opaque]
pub open spec fn hs_fresh(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c2: SpecConn, path: Option<PathId>) -> bool {
    c2.v_phase_spec() is Open ==> forall|i: int| a.len() <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { p, .. } && p.kind is Handshake) ==> path == Some(
        c2.hs.hs_path,
    ) && hs_in(c2.rx_log)
}

/// What a step's new acts `a`..`b` say of its datagram's `path`.
#[verifier::opaque]
pub open spec fn fresh_from(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: SpecConn, c2: SpecConn, path: Option<PathId>, m2: Map<PathId, Addr>) -> bool {
    &&& a.is_prefix_of(b)
    &&& c2.rx_log.len() > c.rx_log.len() ==> (path matches Some(p) && m2.contains_key(p) && came(h, b, m2[p]))
    &&& forall|i: int| a.len() <= i < b.len() && (#[trigger] b[i]) is Opened ==> (path matches Some(p) && m2.contains_key(p) && m2[p] == ev_peer(h[b[i]->Opened_at]))
    &&& hs_fresh(h, a, b, c2, path)
}

/// The log goes on: what it had, it has.
proof fn lemma_in_more(c: SpecConn, c2: SpecConn, path: Option<PathId>, len: nat)
    requires
        conn_fed(c, c2, path, len),
        hs_in(c.rx_log),
    ensures
        hs_in(c2.rx_log),
{
    reveal(conn_fed);
    let k = choose|k: int| 0 <= k < c.rx_log.len() && (#[trigger] c.rx_log[k]).p.kind is Handshake;
    assert(c2.rx_log.take(c.rx_log.len() as int)[k] == c2.rx_log[k]);
}

/// A step that sends nothing keeps the Handshake packets where they came from.
#[verifier::spinoff_prover]
proof fn lemma_home_fed(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: SpecConn, c2: SpecConn, path: Option<PathId>, len: nat, m: Map<PathId, Addr>, m2: Map<PathId, Addr>)
    requires
        hs_at_home(h, a, c, m),
        conn_fed(c, c2, path, len),
        fresh_from(h, a, b, c, c2, path, m2),
        addrs_grew(m, m2),
    ensures
        hs_at_home(h, b, c2, m2),
{
    reveal(hs_at_home);
    reveal(fresh_from);
    reveal(hs_fresh);
    if c2.v_phase_spec() is Open {
        assert(c.v_phase_spec() is Open && c2.hs.hs_path == c.hs.hs_path) by {
            reveal(conn_fed);
            reveal(quic::api_spec::echoes::echoes_fed);
            reveal(hs_fed);
        }
        assert forall|to: Addr| #[trigger] hs_from(h, b, to) implies m2.contains_key(c2.hs.hs_path) && m2[c2.hs.hs_path] == to && hs_in(c2.rx_log) by {
            let i = choose|i: int| 0 <= i < b.len() && is_hs_from(h, #[trigger] b[i], to);
            if i < a.len() {
                assert(b[i] == a[i]);
                assert(is_hs_from(h, a[i], to));
                assert(hs_from(h, a, to));
                lemma_in_more(c, c2, path, len);
            } else {
                assert(b[i] is Opened && path == Some(c2.hs.hs_path));
            }
        }
    }
}

/// Nor does a datagram sent move them.
pub proof fn lemma_home_sent(h: Seq<Ev>, a: Seq<Act>, x: Act, c: SpecConn, c2: SpecConn, m: Map<PathId, Addr>)
    requires
        hs_at_home(h, a, c, m),
        x is Sent,
        c2.v_phase_spec() is Open ==> c.v_phase_spec() is Open && c2.hs.hs_path == c.hs.hs_path,
        c2.rx_log == c.rx_log,
    ensures
        hs_at_home(h, a.push(x), c2, m),
{
    reveal(hs_at_home);
    let b = a.push(x);
    assert forall|to: Addr| #[trigger] hs_from(h, b, to) implies hs_from(h, a, to) by {
        let i = choose|i: int| 0 <= i < b.len() && is_hs_from(h, #[trigger] b[i], to);
        assert(is_hs_from(h, a[i], to));
    }
}

pub proof fn lemma_from_none(h: Seq<Ev>, c: SpecConn, m: Map<PathId, Addr>)
    requires
        forall|p: PathId| #[trigger] c.paths.paths.ever(p) ==> p == 0,
    ensures
        heard_from(h, Seq::empty(), c, m),
{
    reveal(heard_from);
    reveal(hs_at_home);
    assert forall|p: PathId| #[trigger] c.paths.paths.has(p) implies p == 0 by {
        assert(c.paths.paths.ever(p));
    }
}

proof fn lemma_came_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, to: Addr)
    requires
        a.is_prefix_of(b),
        came(h, a, to),
    ensures
        came(h, b, to),
{
    let i = choose|i: int| 0 <= i < a.len() && is_from(h, #[trigger] a[i], to);
    assert(b[i] == a[i]);
}

/// A step that sends nothing.
pub proof fn lemma_from_fed(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: SpecConn, c2: SpecConn, path: Option<PathId>, len: nat, m: Map<PathId, Addr>, m2: Map<PathId, Addr>)
    requires
        heard_from(h, a, c, m),
        conn_fed(c, c2, path, len),
        fresh_from(h, a, b, c, c2, path, m2),
        addrs_grew(m, m2),
    ensures
        heard_from(h, b, c2, m2),
{
    reveal(heard_from);
    lemma_home_fed(h, a, b, c, c2, path, len, m, m2);
    reveal(fresh_from);
    if c2.v_phase_spec() is Open {
        assert(c.v_phase_spec() is Open) by {
            reveal(conn_fed);
            reveal(quic::api_spec::echoes::echoes_fed);
        }
        assert forall|p: PathId| #[trigger] c2.paths.paths.has(p) && p != 0 implies m2.contains_key(p) && came(h, b, m2[p]) by {
            if c.paths.paths.has(p) {
                assert(m.contains_key(p));
                lemma_came_more(h, a, b, m[p]);
            } else {
                reveal(conn_fed);
                assert(path == Some(p));
            }
        }
    }
    assert forall|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Opened implies addr_held(m2, ev_peer(h[b[i]->Opened_at])) by {
        if i < a.len() {
            assert(b[i] == a[i]);
            let p = choose|p: PathId| #[trigger] m.contains_key(p) && m[p] == ev_peer(h[a[i]->Opened_at]);
            assert(m2.contains_key(p) && m2[p] == m[p]);
        } else {
            assert(m2.contains_key(path->0));
        }
    }
}

/// A step that opened nothing.
pub proof fn lemma_fresh_idle(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: SpecConn, c2: SpecConn, path: Option<PathId>, m2: Map<PathId, Addr>)
    requires
        acts_idle(a, b),
        c2.rx_log.len() == c.rx_log.len(),
    ensures
        fresh_from(h, a, b, c, c2, path, m2),
{
    reveal(fresh_from);
    reveal(hs_fresh);
}

/// A datagram sent.
pub proof fn lemma_from_sent(h: Seq<Ev>, a: Seq<Act>, x: Act, c: SpecConn, c2: SpecConn, m: Map<PathId, Addr>)
    requires
        heard_from(h, a, c, m),
        x is Sent,
        c2.v_phase_spec() is Open ==> c.v_phase_spec() is Open && c2.hs.hs_path == c.hs.hs_path,
        c2.rx_log == c.rx_log,
        forall|p: PathId| #[trigger] c2.paths.paths.has(p) == c.paths.paths.has(p),
    ensures
        heard_from(h, a.push(x), c2, m),
{
    reveal(heard_from);
    lemma_home_sent(h, a, x, c, c2, m);
    let b = a.push(x);
    assert(a.is_prefix_of(b)) by {
        assert(b.take(a.len() as int) =~= a);
    }
    assert forall|p: PathId| c2.v_phase_spec() is Open && #[trigger] c2.paths.paths.has(p) && p != 0 implies m.contains_key(p) && came(h, b, m[p]) by {
        assert(c.paths.paths.has(p));
        lemma_came_more(h, a, b, m[p]);
    }
    assert forall|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Opened implies addr_held(m, ev_peer(h[b[i]->Opened_at])) by {
        assert(b[i] == a[i]);
    }
}

/// An act `Opened` of the log's entries is of the datagram `h[at]`, and the packets of the log grew.
pub proof fn lemma_act_log(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat, i: int)
    requires
        0 <= n,
        k <= log.len(),
        0 <= i < log_acts(log, n, k, at, r, m).len(),
        log_acts(log, n, k, at, r, m)[i] is Opened,
    ensures
        log_acts(log, n, k, at, r, m)[i]->Opened_at == at,
        n < k && got_pkts(log.take(k)).len() > got_pkts(log.take(n)).len(),
    decreases k,
{
    let xs = log_acts(log, n, k - 1, at, r, m);
    assert(log.take(k).drop_last() =~= log.take(k - 1));
    assert(log.take(k).last() == log[k - 1]);
    if i < xs.len() {
        lemma_act_log(log, n, k - 1, at, r, m, i);
    } else {
        lemma_got_len(log, n, k - 1);
    }
}

proof fn lemma_got_len(log: Seq<TlsCall>, n: int, k: int)
    requires
        0 <= n <= k <= log.len(),
    ensures
        got_pkts(log.take(n)).len() <= got_pkts(log.take(k)).len(),
    decreases k - n,
{
    if n < k {
        lemma_got_len(log, n, k - 1);
        assert(log.take(k).drop_last() =~= log.take(k - 1));
    }
}

/// A Handshake packet among the acts of the log's entries after the first `n` is one of the packets it took since.
proof fn lemma_act_got(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat, i: int) -> (x: int)
    requires
        0 <= n,
        k <= log.len(),
        0 <= i < log_acts(log, n, k, at, r, m).len(),
        log_acts(log, n, k, at, r, m)[i] is Opened,
    ensures
        n <= k,
        got_pkts(log.take(n)).len() <= x < got_pkts(log.take(k)).len(),
        got_pkts(log.take(k))[x] == log_acts(log, n, k, at, r, m)[i]->Opened_p,
    decreases k,
{
    let xs = log_acts(log, n, k - 1, at, r, m);
    assert(log.take(k).drop_last() =~= log.take(k - 1));
    assert(log.take(k).last() == log[k - 1]);
    if i < xs.len() {
        lemma_act_got(log, n, k - 1, at, r, m, i)
    } else {
        lemma_got_len(log, n, k - 1);
        got_pkts(log.take(k - 1)).len() as int
    }
}

/// So the connection logged it, on the handshake's path.
#[verifier::spinoff_prover]
proof fn lemma_fresh_hs(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, q: SpecQuicServer, q2: SpecQuicServer, log: Seq<TlsCall>, path: Option<PathId>, len: nat,
    at: int, r: int, k0: nat)
    requires
        rx_pkts(q.h3s.conn) == got_pkts(log),
        rx_pkts(q2.h3s.conn) == got_pkts(q2.log),
        log.is_prefix_of(q2.log),
        conn_fed(q.h3s.conn, q2.h3s.conn, path, len),
        b == a + log_acts(q2.log, log.len() as int, q2.log.len() as int, at, r, k0),
    ensures
        hs_fresh(h, a, b, q2.h3s.conn, path),
{
    reveal(hs_fresh);
    let (c, c2) = (q.h3s.conn, q2.h3s.conn);
    let (n, k) = (log.len() as int, q2.log.len() as int);
    let xs = log_acts(q2.log, n, k, at, r, k0);
    assert(q2.log.take(n) =~= log && q2.log.take(k) =~= q2.log);
    assert(c.rx_log.len() == got_pkts(log).len() && c2.rx_log.len() == got_pkts(q2.log).len());
    if c2.v_phase_spec() is Open {
        assert forall|i: int| a.len() <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { p, .. } && p.kind is Handshake) implies path == Some(
            c2.hs.hs_path,
        ) && hs_in(c2.rx_log) by {
            assert(b[i] == xs[i - a.len()]);
            let x = lemma_act_got(q2.log, n, k, at, r, k0, i - a.len());
            assert(rx_pkts(c2)[x] == c2.rx_log[x].p);
            assert(c2.rx_log[x].p.kind is Handshake);
            reveal(conn_fed);
            reveal(hs_fed);
        }
    }
}

/// What a step heard, by the log.
pub proof fn lemma_fresh_heard(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, q: SpecQuicServer, q2: SpecQuicServer, log: Seq<TlsCall>, m2: Map<PathId, Addr>, path: Option<PathId>,
    len: nat, at: int, r: int, k0: nat)
    requires
        rx_pkts(q.h3s.conn) == got_pkts(log),
        rx_pkts(q2.h3s.conn) == got_pkts(q2.log),
        log.is_prefix_of(q2.log),
        conn_fed(q.h3s.conn, q2.h3s.conn, path, len),
        b == a + log_acts(q2.log, log.len() as int, q2.log.len() as int, at, r, k0),
        ({
            ||| path matches Some(p) && m2.contains_key(p) && m2[p] == ev_peer(h[at])
            ||| q2.h3s.conn.rx_log.len() == q.h3s.conn.rx_log.len()
        }),
    ensures
        fresh_from(h, a, b, q.h3s.conn, q2.h3s.conn, path, m2),
{
    let (x, y) = (q.h3s.conn.rx_log, q2.h3s.conn.rx_log);
    let (n, k) = (log.len() as int, q2.log.len() as int);
    let xs = log_acts(q2.log, n, k, at, r, k0);
    assert(x.len() == got_pkts(log).len() && y.len() == got_pkts(q2.log).len());
    assert(b.take(a.len() as int) =~= a);
    assert(q2.log.take(n) =~= log && q2.log.take(k) =~= q2.log);
    assert forall|i: int| a.len() <= i < b.len() && (#[trigger] b[i]) is Opened implies (path matches Some(p) && m2.contains_key(p) && m2[p] == ev_peer(h[b[i]->Opened_at])) by {
        assert(b[i] == xs[i - a.len()]);
        lemma_act_log(q2.log, n, k, at, r, k0, i - a.len());
        assert(m2.contains_key(path->0));
    }
    if y.len() > x.len() {
        let e = lemma_got_new(log, q2.log, x.len() as int);
        let i = lemma_got_act(q2.log, n, k, at, r, k0, e);
        assert(b[a.len() + i] == xs[i]);
        assert(is_from(h, b[a.len() + i], m2[path->0]));
    }
    lemma_fresh_hs(h, a, b, q, q2, log, path, len, at, r, k0);
    reveal(fresh_from);
}

// ---- Read off the acts.

/// Where nothing was forgotten, `addrs` is where packets opened from.
pub proof fn lemma_addrs_came(h: Seq<Ev>, a: Seq<Act>)
    requires
        no_drop(a),
    ensures
        forall|x: Addr| #[trigger] addrs(h, a).contains(x) <==> came(h, a, x),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert(no_drop(b)) by {
            assert forall|i: int| 0 <= i < b.len() implies !((#[trigger] b[i]) is Dropped) by {
                assert(b[i] == a[i]);
            }
        }
        lemma_addrs_came(h, b);
        assert(!(a[a.len() - 1] is Dropped));
        assert(b.is_prefix_of(a));
        assert(a.last() == a[a.len() - 1]);
        assert forall|x: Addr| #[trigger] addrs(h, a).contains(x) <==> came(h, a, x) by {
            assert(addrs(h, b).contains(x) <==> came(h, b, x));
            if came(h, b, x) {
                lemma_came_more(h, b, a, x);
            }
            if came(h, a, x) {
                let i = choose|i: int| 0 <= i < a.len() && is_from(h, #[trigger] a[i], x);
                if i < b.len() {
                    assert(is_from(h, b[i], x));
                }
            }
            if a.last() is Opened && ev_peer(h[a.last()->Opened_at]) == x {
                assert(is_from(h, a[a.len() - 1], x));
            }
        }
    }
}

/// The addresses of the paths below `n`, each another, are `n` at least.
proof fn lemma_apart_len(s: Set<Addr>, m: Map<PathId, Addr>, n: u64)
    requires
        forall|p: PathId| p < n ==> #[trigger] m.contains_key(p) && s.contains(m[p]),
        forall|p: PathId, q: PathId| #[trigger] m.contains_key(p) && #[trigger] m.contains_key(q) && p != q ==> m[p] != m[q],
    ensures
        s.len() >= n,
    decreases n,
{
    if n > 0 {
        let q = (n - 1) as u64;
        assert(m.contains_key(q));
        let t = s.remove(m[q]);
        assert forall|p: PathId| p < q implies #[trigger] m.contains_key(p) && t.contains(m[p]) by {}
        lemma_apart_len(t, m, q);
    }
}

/// The shell finds no path for a datagram from `from`: nor does the connection take from there by its acts.
pub proof fn lemma_full_shut(h: Seq<Ev>, a: Seq<Act>, s: SpecSlot, from: Addr)
    requires
        heard_from(h, a, s.q.h3s.conn, s.addrs),
        no_drop(a),
        a.len() > 0 && a[0] is Opened,
        s.addrs.contains_key(0) && s.addrs[0] == ev_peer(h[a[0]->Opened_at]),
        s.q.h3s.conn.v_phase_spec() is Open,
        crate::slot_paths::slot_on_paths(s),
        crate::slot_paths::addrs_apart(s.addrs),
        shut_out(s, from),
    ensures
        !takes_from(h, a, from),
{
    if elsewhere(s, from) {
        assert(!at_home(h, a, from));
        return;
    }
    lemma_addrs_came(h, a);
    reveal(heard_from);
    let c = s.q.h3s.conn;
    quic::api_spec::conn_paths::lemma_conn_paths(s.q.v_conn_spec());
    assert forall|p: PathId| p < MAX_PATHS implies #[trigger] s.addrs.contains_key(p) && addrs(h, a).contains(s.addrs[p]) by {
        assert(s.addrs.contains_key(p));
        assert(s.addrs.dom().contains(p));
        assert(c.paths.paths.has(p));
        if p == 0 {
            assert(is_from(h, a[0], s.addrs[0]));
        }
    }
    lemma_apart_len(addrs(h, a), s.addrs, MAX_PATHS as u64);
    if addrs(h, a).contains(from) {
        let i = choose|i: int| 0 <= i < a.len() && is_from(h, #[trigger] a[i], from);
        let p = choose|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == from;
        assert(p < MAX_PATHS);
    }
}

} // verus!
