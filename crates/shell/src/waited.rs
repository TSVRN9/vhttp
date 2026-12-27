//! The PATH_CHALLENGEs that a connection waits on, and those that were answered, by the acts of its whole life (`woven::whole_of`; RFC 9000
//! §8.2.3, §8.2.4; carryover mm-path-act). While a connection is open, each challenge it waits on is out by its acts (`master::out_at`): it
//! went to the path's address, no packet since answers it, and the server gave up no wait there since. And each path whose history has an
//! answer was `proven` by the packet that brought it. So an `Act::Lapsed` names only addresses that a challenge is out to, and a connection
//! that stays on a path whose challenge it gave up has shown before that the client is there (`Act::Lapsed`, `master::left_stranded`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{addrs_apart, amp_told, amps_told, slot_amp, slot_still};
use crate::answered::*;
use crate::asked_from::{lemma_asks_frame, lemma_open_more};
use crate::exact::*;
use crate::heard_step::heard_ok;
use crate::home_unit::{acts_as, hears};
use crate::judged_run::*;
use crate::lawful::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::pathed::*;
use crate::roads::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::echoes::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{path_frames, tr};
use quic::datagram::{PathId, SpecPlain};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::path::timed;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::*;

verus! {

// =====================================================================================================================
// The acts
// =====================================================================================================================

/// A challenge with the data `d` is out to `x`.
#[verifier::opaque]
pub open spec fn waiting(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, x: Addr) -> bool {
    exists|i: int| #[trigger] out_at(h, a, i, d, x)
}

pub proof fn lemma_proven_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        a.is_prefix_of(b),
        proven(h, a, x),
    ensures
        proven(h, b, x),
{
    let n = choose|n: int| #[trigger] proves_at(h, a, n, x);
    assert(b.take(a.len() as int) == a);
    assert(b[n] == a[n]);
    assert(b.take(n) =~= a.take(n));
    assert(proves_at(h, b, n, x));
}

/// ... the one that act `i` sent.
pub proof fn lemma_out_grows(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, i: int, d: Seq<u8>, x: Addr)
    requires
        a.is_prefix_of(b),
        out_at(h, a, i, d, x),
        forall|n: int| a.len() <= n < b.len() ==> !ends_wait(#[trigger] b[n], x),
        (exists|n: int| a.len() <= n < b.len() && answered_by(#[trigger] b[n], d)) ==> asks_else(h, b, d, x),
    ensures
        out_at(h, b, i, d, x),
{
    lemma_open_more(h, a, b, i, d, x);
    assert forall|m: int| i < m < b.len() implies !ends_wait(#[trigger] b[m], x) by {
        if m < a.len() {
            assert(b.take(a.len() as int)[m] == b[m]);
            assert(a[m] == b[m]);
        }
    }
}

/// It is out still after acts that give up no wait there, and open no answer.
pub proof fn lemma_waiting_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, x: Addr)
    requires
        a.is_prefix_of(b),
        waiting(h, a, d, x),
        forall|n: int| a.len() <= n < b.len() ==> !ends_wait(#[trigger] b[n], x),
        (exists|n: int| a.len() <= n < b.len() && answered_by(#[trigger] b[n], d)) ==> asks_else(h, b, d, x),
    ensures
        waiting(h, b, d, x),
{
    reveal(waiting);
    let i = choose|i: int| #[trigger] out_at(h, a, i, d, x);
    lemma_open_more(h, a, b, i, d, x);
    assert forall|m: int| i < m < b.len() implies !ends_wait(#[trigger] b[m], x) by {
        if m < a.len() {
            assert(b.take(a.len() as int)[m] == b[m]);
            assert(a[m] == b[m]);
        }
    }
    assert(out_at(h, b, i, d, x));
}

/// One of the acts since opens an answer to it: the first that does proves the address.
pub proof fn lemma_waiting_proven(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, x: Addr, n: int)
    requires
        a.is_prefix_of(b),
        waiting(h, a, d, x),
        forall|n: int| a.len() <= n < b.len() ==> !ends_wait(#[trigger] b[n], x),
        a.len() <= n < b.len(),
        answered_by(b[n], d),
    ensures
        proven(h, b, x),
    decreases n,
{
    if exists|m: int| a.len() <= m < n && answered_by(#[trigger] b[m], d) {
        let m = choose|m: int| a.len() <= m < n && answered_by(#[trigger] b[m], d);
        lemma_waiting_proven(h, a, b, d, x, m);
    } else {
        let c = b.take(n);
        assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        assert forall|m: int| a.len() <= m < c.len() implies !ends_wait(#[trigger] c[m], x) by {
            assert(c[m] == b[m]);
        }
        assert(!(exists|m: int| a.len() <= m < c.len() && answered_by(#[trigger] c[m], d))) by {
            if exists|m: int| a.len() <= m < c.len() && answered_by(#[trigger] c[m], d) {
                let m = choose|m: int| a.len() <= m < c.len() && answered_by(#[trigger] c[m], d);
                assert(c[m] == b[m]);
            }
        }
        lemma_waiting_more(h, a, c, d, x);
        reveal(waiting);
        let i = choose|i: int| #[trigger] out_at(h, c, i, d, x);
        assert(out_at(h, b.take(n), i, d, x));
        assert(proves_at(h, b, n, x));
    }
}

// =====================================================================================================================
// What a unit puts into a life
// =====================================================================================================================

/// Of the acts from the `n`th on: none forgets a path, one that gives up waits gives up `of`, and none opened a packet unless `on`.
#[verifier::opaque]
pub open spec fn new_said(a: Seq<Act>, n: int, of: ISet<Addr>, on: bool) -> bool {
    forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Dropped) && (a[i] matches Act::Lapsed { of: s } ==> s == of) && (a[i] is Opened ==> on)
}

proof fn lemma_turned_said(a: Seq<Act>, i: int, y: Act, n: int, of: ISet<Addr>, on: bool)
    requires
        new_said(a, n, of, on),
        0 <= n <= i <= a.len(),
        y is Path || y == (Act::Lapsed { of }),
    ensures
        new_said(turned(a, i, y), n, of, on),
{
    reveal(new_said);
    let g = turned(a, i, y);
    assert forall|v: int| n <= v < g.len() implies !((#[trigger] g[v]) is Dropped) && (g[v] matches Act::Lapsed { of: s } ==> s == of) && (g[v] is Opened ==> on) by {
        if v < i {
            assert(g[v] == a[v]);
        } else if v == i {
            assert(g[v] == y);
        } else {
            assert(g[v] == a[v - 1]);
        }
    }
}

proof fn lemma_pathed_said(h: Seq<Ev>, a: Seq<Act>, n: int, of: ISet<Addr>, from: Addr, to: Addr, on: bool)
    requires
        0 <= n <= a.len(),
        new_said(a, n, of, on),
    ensures
        new_said(pathed(h, a, n, of, from, to), n, of, on),
{
    reveal(pathed);
    reveal(followed);
    if of != ISet::<Addr>::empty() {
        if n > 0 {
            let b = turned(a, n, Act::Lapsed { of });
            lemma_turned_said(a, n, Act::Lapsed { of }, n, of, on);
            lemma_turned_said(b, n + 1, Act::Path { to }, n, of, on);
        }
    } else {
        lemma_last_opened(a, n);
        if last_opened(a, n) > 0 {
            lemma_turned_said(a, last_opened(a, n), Act::Path { to }, n, of, on);
        }
    }
}

/// No life has a `Dropped`: the lives without recovery's acts have none.
proof fn lemma_no_dropped(h: Seq<Ev>, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        world_ok(s, w),
        w.who.contains_key(c),
        amps_told(h, s, w),
        wholes(w.ls, fs),
    ensures
        forall|i: int| 0 <= i < fs[w.who[c]].len() ==> !((#[trigger] fs[w.who[c]][i]) is Dropped),
{
    let j = w.who[c];
    let (a, f) = (w.ls[j].acts, fs[j]);
    assert(strip(f) == strip(a)) by {
        reveal(wholes);
    }
    assert(crate::amps::no_drop(a)) by {
        reveal(amps_told);
        assert(slot_amp(h, s, w, c));
        reveal(amp_told);
    }
    assert forall|i: int| 0 <= i < f.len() implies !((#[trigger] f[i]) is Dropped) by {
        if f[i] is Dropped {
            let n = lemma_place(a, f, i);
            assert(blank(a[n]) == blank(f[i]));
            assert(a[n] is Dropped);
        }
    }
}

/// What the lemmas of one unit go by.
#[verifier::opaque]
pub open spec fn wait_facts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>) -> bool {
    &&& road_facts(h, old, u, new, w, w2, fs)
    &&& crate::slot_paths::slots_on_paths(old) && crate::slot_paths::slots_on_paths(new)
    &&& crate::kept_paths::paths_kept(old)
    &&& laws(old) && laws(new)
}

#[verifier::spinoff_prover]
pub proof fn lemma_new_said(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (b, g) = (fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]]);
            &&& w2.who[c] == w.who[c]
            &&& b.is_prefix_of(g)
            &&& new_said(g, b.len() as int, lapses(old, u, new, c), hears(old, u, new, c))
        }),
{
    reveal(road_facts);
    let j = w.who[c];
    let gs = whole_next(old, u, new, w, w2, fs);
    let (b, g) = (fs[j], gs[j]);
    let n = b.len() as int;
    let (of, on) = (lapses(old, u, new, c), hears(old, u, new, c));
    let a = unpathed(old, u, new, w, w2, fs, c);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_new_woven(old, u, new, w, w2, fs, h, c);
    assert(world_ok(new, w2)) by {
        reveal(unit_at);
    }
    lemma_no_dropped(h, new, w2, gs, c);
    if on_road(old, new, c) {
        lemma_pathed_strip(new.hist, a, n, of, road(old, c), road(new, c));
    }
    assert forall|i: int| n <= i < a.len() implies !((#[trigger] a[i]) is Dropped) by {
        if a[i] is Dropped {
            let v = lemma_place(g, a, i);
            assert(blank(g[v]) == blank(a[i]));
            assert(g[v] is Dropped);
        }
    }
    assert(new_said(a, n, of, on)) by {
        reveal(new_said);
        assert forall|i: int| n <= i < a.len() implies !((#[trigger] a[i]) is Dropped) && (a[i] matches Act::Lapsed { of: s } ==> s == of) && (a[i] is Opened ==> on) by {
            assert(!is_silent(a[i]));
        }
    }
    if on_road(old, new, c) {
        lemma_pathed_said(new.hist, a, n, of, road(old, c), road(new, c), on);
    }
}

// =====================================================================================================================
// One unit that sends nothing
// =====================================================================================================================

proof fn lemma_dgram_fed(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> (r: (Option<PathId>, nat))
    requires
        unit_ok(old, u, new),
        u is Datagram,
        hears(old, u, new, c),
        old.slots[c].q.h3s.conn.rs is Some,
    ensures
        conn_fed(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, r.0, r.1),
{
    reveal(hears);
    let (s, n) = (old.slots[c], new.slots[c]);
    if let Unit::Datagram { d, from, now, rnd } = u {
        assert(dispatch_ok(old, d, from, now, rnd, new));
        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
            path_of(s, from, path, n) && #[trigger] receive_step(s.q, d, path, now, rnd, n.q, ev);
        lemma_feds_receive(s.q, d, path, now, rnd, n.q, ev);
        (Some(path), d.len())
    } else {
        (None, 0)
    }
}

/// What it does to the connection of a slot that was there.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_fed(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> (r: (Option<PathId>, nat))
    requires
        unit_ok(old, u, new),
        u matches Unit::Transmit { slot, .. } ==> slot != c,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.rs is Some,
        crate::slot_paths::slots_on_paths(old),
    ensures
        conn_fed(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, r.0, r.1),
        !hears(old, u, new, c) ==> r.0 is None,
{
    reveal(hears);
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    if u is Transmit {
        assert(new.slots[c] == old.slots[c]);
        crate::amps::lemma_same_still(old, new, c);
        (None, 0)
    } else if u is Pump {
        crate::home_unit::lemma_pumped_is(old, u, new);
        if hears(old, u, new, c) {
            let (now, rnd) = (u->Pump_now, u->Pump_rnd);
            let (e, ev, prog) = pumped(old, u, new);
            assert(quictls::api_spec::qs_view::stash_on_path(a)) by {
                reveal(crate::slot_paths::slots_on_paths);
            }
            lemma_feds_pump(a, now, rnd, b, ev, prog);
            (stash_path(a), 0)
        } else {
            assert(new.slots[c] == old.slots[c]);
            crate::amps::lemma_same_still(old, new, c);
            (None, 0)
        }
    } else if hears(old, u, new, c) {
        lemma_dgram_fed(old, u, new, c)
    } else {
        if let Unit::Datagram { d, from, now, rnd } = u {
            if route_spec(old.route, d) matches SpecRoute::Existing(e) && old.slots.contains_key(e) && delivered(old, e, d, from, now, rnd, new) {
                let e = route_spec(old.route, d)->Existing_0;
                assert(e != c);
                assert(new.slots[c] == old.slots[c]);
                crate::amps::lemma_same_still(old, new, c);
            } else {
                crate::amps::lemma_unit_still(old, u, new, c);
            }
        } else {
            crate::amps::lemma_unit_still(old, u, new, c);
        }
        (None, 0)
    }
}

/// Packet `k` of the log, one the unit brought, is that of an act it put in.
pub proof fn lemma_logged_act(b: Seq<Act>, g: Seq<Act>, l: Seq<RxPkt>, l2: Seq<RxPkt>, k: int) -> (n: int)
    requires
        b.is_prefix_of(g),
        plains(b) == l.map_values(|x: RxPkt| x.p),
        plains(g) == l2.map_values(|x: RxPkt| x.p),
        l.len() <= k < l2.len(),
    ensures
        b.len() <= n < g.len(),
        g[n] is Opened && g[n]->Opened_p == l2[k].p,
    decreases g.len(),
{
    if b.len() == g.len() {
        assert(b =~= g);
        assert(plains(b).len() == l.len());
        assert(plains(g).len() == l2.len());
        0
    } else {
        let f = g.drop_last();
        assert(b.is_prefix_of(f)) by {
            assert(f.take(b.len() as int) =~= g.take(b.len() as int));
        }
        if g.last() is Opened {
            if k == l2.len() - 1 {
                assert(plains(g).last() == g.last()->Opened_p);
                assert(plains(g)[k] == l2[k].p);
                g.len() - 1
            } else {
                let m = l2.drop_last();
                assert(plains(f) =~= m.map_values(|x: RxPkt| x.p)) by {
                    assert(plains(g).drop_last() =~= plains(f));
                    assert(m.map_values(|x: RxPkt| x.p) =~= l2.map_values(|x: RxPkt| x.p).drop_last());
                }
                let n = lemma_logged_act(b, f, l, m, k);
                assert(f[n] == g[n]);
                assert(m[k] == l2[k]);
                n
            }
        } else {
            let n = lemma_logged_act(b, f, l, l2, k);
            assert(f[n] == g[n]);
            n
        }
    }
}

/// The acts' packets are the log's, before and after: an act of the unit that opens an answer has it in the log.
pub proof fn lemma_act_logged(b: Seq<Act>, g: Seq<Act>, l: Seq<RxPkt>, l2: Seq<RxPkt>, n: int) -> (k: int)
    requires
        b.is_prefix_of(g),
        plains(b) == l.map_values(|x: RxPkt| x.p),
        plains(g) == l2.map_values(|x: RxPkt| x.p),
        b.len() <= n < g.len(),
        g[n] is Opened,
    ensures
        l.len() <= k < l2.len(),
        l2[k].p == g[n]->Opened_p,
{
    lemma_plains_take(g, n);
    lemma_plains_take(g, n + 1);
    lemma_plains_take(g.take(n), b.len() as int);
    assert(g.take(n).take(b.len() as int) =~= b);
    let k = plains(g.take(n)).len() as int;
    assert(plains(g).take(k + 1)[k] == plains(g)[k]);
    assert(plains(b).len() == l.len());
    assert(plains(g)[k] == l2[k].p);
    k
}

/// The unit gave up no wait that goes on.
proof fn lemma_lapse_other(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, p: PathId, d: [u8; 8])
    requires
        crate::slot_paths::addrs_apart(old.slots[c].addrs),
        old.slots[c].addrs.contains_key(p),
        asked_out(new.slots[c].q.h3s.conn, p, d),
    ensures
        !lapses(old, u, new, c).contains(old.slots[c].addrs[p]),
{
    if lapses(old, u, new, c).contains(old.slots[c].addrs[p]) {
        let q = choose|q: PathId| #[trigger] unwaited(old, new, c, q) && old.slots[c].addrs[q] == old.slots[c].addrs[p];
        assert(q == p);
    }
}

/// What a unit that sends nothing is to slot `c`: its connection went from `x` to `y`, its addresses from `m` to `m2`, its life from `b` to `g`.
pub struct Fed {
    pub x: SpecConn,
    pub y: SpecConn,
    pub m: Map<PathId, Addr>,
    pub m2: Map<PathId, Addr>,
    pub b: Seq<Act>,
    pub g: Seq<Act>,
    pub of: ISet<Addr>,
    pub path: Option<PathId>,
    pub len: nat,
}

#[verifier::opaque]
pub open spec fn fed_told(h: Seq<Ev>, f: Fed) -> bool {
    &&& conn_fed(f.x, f.y, f.path, f.len) && trs_lawful(f.x) && trs_lawful(f.y)
    &&& f.x.v_phase_spec() is Open && f.y.v_phase_spec() is Open && asks_fed(f.x, f.y)
    &&& crate::slot_paths::addrs_apart(f.m)
    &&& forall|p: PathId| #[trigger] f.m.contains_key(p) ==> f.m2.contains_key(p) && f.m2[p] == f.m[p]
    &&& forall|p: PathId| #[trigger] f.x.paths.paths.ever(p) ==> f.x.paths.paths.has(p)
    &&& f.b.is_prefix_of(f.g)
    &&& plains(f.b) == f.x.rx_log.map_values(|x: RxPkt| x.p)
    &&& plains(f.g) == f.y.rx_log.map_values(|x: RxPkt| x.p)
    // a unit that gives up waits opens nothing
    &&& new_said(f.g, f.b.len() as int, f.of, f.of == ISet::<Addr>::empty())
    &&& forall|p: PathId, d: [u8; 8]| f.m.contains_key(p) && #[trigger] asked_out(f.y, p, d) ==> !f.of.contains(f.m[p])
}

/// `slot_waited`, of the connection `k` with the addresses `m`.
#[verifier::opaque]
pub open spec fn conn_waited(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, f: Seq<Act>) -> bool {
    &&& forall|p: PathId, d: [u8; 8]| #[trigger] asked_out(k, p, d) ==> m.contains_key(p) && waiting(h, f, d@, m[p])
    &&& forall|p: PathId| #[trigger] has_answer(tr(k.paths.paths, p)) ==> m.contains_key(p) && proven(h, f, m[p])
}

/// A challenge that the connection waits on still.
#[verifier::spinoff_prover]
proof fn lemma_fed_waits(h: Seq<Ev>, f: Fed, p: PathId, d: [u8; 8])
    requires
        fed_told(h, f),
        conn_waited(h, f.x, f.m, f.b),
        asked_out(f.y, p, d),
    ensures
        f.m2.contains_key(p) && waiting(h, f.g, d@, f.m2[p]),
{
    hide(out_at);
    hide(asks_at);
    reveal(fed_told);
    let (b, g, m) = (f.b, f.g, f.m);
    assert(asked_out(f.x, p, d)) by {
        reveal(asks_fed);
    }
    assert(m.contains_key(p) && waiting(h, b, d@, m[p])) by {
        reveal(conn_waited);
    }
    assert(!f.of.contains(m[p]));
    assert forall|n: int| b.len() <= n < g.len() implies !ends_wait(#[trigger] g[n], m[p]) by {
        reveal(new_said);
    }
    if exists|n: int| b.len() <= n < g.len() && answered_by(#[trigger] g[n], d@) {
        let n = choose|n: int| b.len() <= n < g.len() && answered_by(#[trigger] g[n], d@);
        let k = lemma_act_logged(b, g, f.x.rx_log, f.y.rx_log, n);
        assert(answers(f.y.rx_log[k], d@));
        assert(asked_too(f.x, p, d)) by {
            reveal(asks_fed);
        }
        let r = choose|r: PathId| r != p && #[trigger] asked_out(f.x, r, d);
        assert(m.contains_key(r) && waiting(h, b, d@, m[r])) by {
            reveal(conn_waited);
        }
        lemma_waiting_else(h, b, g, d@, m[p], m[r]);
    }
    lemma_waiting_more(h, b, g, d@, m[p]);
}

/// What waits at `y` went to another address than `x`.
pub proof fn lemma_waiting_else(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, d: Seq<u8>, x: Addr, y: Addr)
    requires
        b.is_prefix_of(g),
        waiting(h, b, d, y),
        x != y,
    ensures
        asks_else(h, g, d, x),
{
    reveal(waiting);
    let e = choose|e: int| #[trigger] out_at(h, b, e, d, y);
    assert(g.take(b.len() as int)[e] == g[e]);
    assert(asks_at(h, g, e, d, y));
}

/// A path that has an answer.
#[verifier::spinoff_prover]
proof fn lemma_fed_proves(h: Seq<Ev>, f: Fed, p: PathId)
    requires
        fed_told(h, f),
        conn_waited(h, f.x, f.m, f.b),
        has_answer(tr(f.y.paths.paths, p)),
    ensures
        f.m2.contains_key(p) && proven(h, f.g, f.m2[p]),
{
    hide(proven);
    reveal(fed_told);
    let (b, g, m) = (f.b, f.g, f.m);
    if has_answer(tr(f.x.paths.paths, p)) {
        assert(m.contains_key(p) && proven(h, b, m[p])) by {
            reveal(conn_waited);
        }
        lemma_proven_more(h, b, g, m[p]);
    } else {
        assert(f.x.paths.paths.wf()) by {
            reveal(trs_lawful);
        }
        let (k, d) = lemma_answer_new(f.x, f.y, f.path, f.len, p);
        assert(m.contains_key(p) && waiting(h, b, d@, m[p])) by {
            reveal(conn_waited);
        }
        let n = lemma_logged_act(b, g, f.x.rx_log, f.y.rx_log, k);
        assert(answered_by(g[n], d@));
        assert(f.of == ISet::<Addr>::empty()) by {
            reveal(new_said);
        }
        assert forall|n: int| b.len() <= n < g.len() implies !ends_wait(#[trigger] g[n], m[p]) by {
            reveal(new_said);
        }
        lemma_waiting_proven(h, b, g, d@, m[p], n);
    }
}

pub proof fn lemma_fed_waited(h: Seq<Ev>, f: Fed)
    requires
        fed_told(h, f),
        conn_waited(h, f.x, f.m, f.b),
    ensures
        conn_waited(h, f.y, f.m2, f.g),
{
    assert forall|p: PathId, d: [u8; 8]| #[trigger] asked_out(f.y, p, d) implies f.m2.contains_key(p) && waiting(h, f.g, d@, f.m2[p]) by {
        lemma_fed_waits(h, f, p, d);
    }
    assert forall|p: PathId| #[trigger] has_answer(tr(f.y.paths.paths, p)) implies f.m2.contains_key(p) && proven(h, f.g, f.m2[p]) by {
        lemma_fed_proves(h, f, p);
    }
    reveal(conn_waited);
}

/// What the acts of the unit's slot are to its connection's log.
#[verifier::spinoff_prover]
proof fn lemma_fed_acts(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        wait_facts(h, old, u, new, w, w2, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (b, g) = (fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]]);
            &&& unit_ok(old, u, new) && old.slots.contains_key(c) && new.slots.contains_key(c)
            &&& w2.who[c] == w.who[c]
            &&& b.is_prefix_of(g)
            &&& new_said(g, b.len() as int, lapses(old, u, new, c), hears(old, u, new, c))
            &&& plains(b) == rx_pkts(old.slots[c].q.h3s.conn)
            &&& plains(g) == rx_pkts(new.slots[c].q.h3s.conn)
        }),
{
    hide(lapses);
    let gs = whole_next(old, u, new, w, w2, fs);
    assert(road_facts(h, old, u, new, w, w2, fs)) by {
        reveal(wait_facts);
    }
    lemma_new_said(h, old, u, new, w, w2, fs, c);
    assert(unit_at(h, old, u, new, w, w2) && wholes(w.ls, fs) && wholes(w2.ls, gs) && heard_ok(old, w) && heard_ok(new, w2) && amps_told(h, old, w) && amps_told(h, new, w2)) by {
        reveal(road_facts);
    }
    assert(world_ok(old, w) && world_ok(new, w2) && unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    lemma_plains_told(h, cfg, old, w, fs, c);
    lemma_plains_told(h, cfg, new, w2, gs, c);
    assert(old.slots.dom().contains(c) && new.slots.dom().contains(c));
}

/// A slot that the unit let hear or do something, but send nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_fed(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId) -> (f: Fed)
    requires
        wait_facts(h, old, u, new, w, w2, fs),
        u matches Unit::Transmit { slot, .. } ==> slot != c,
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        fed_told(h, f),
        f.x == old.slots[c].q.h3s.conn && f.y == new.slots[c].q.h3s.conn,
        f.m == old.slots[c].addrs && f.m2 == new.slots[c].addrs,
        f.b == fs[w.who[c]] && f.g == whole_next(old, u, new, w, w2, fs)[w.who[c]],
        f.of == lapses(old, u, new, c),
        w2.who[c] == w.who[c],
{
    hide(lapses);
    let gs = whole_next(old, u, new, w, w2, fs);
    let (b, g) = (fs[w.who[c]], gs[w.who[c]]);
    let (x, y) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    let (m, m2) = (old.slots[c].addrs, new.slots[c].addrs);
    let (of, on) = (lapses(old, u, new, c), hears(old, u, new, c));
    lemma_fed_acts(h, cfg, old, u, new, w, w2, fs, c);
    lemma_told_laws(h, old, u, new, w, w2, fs, c);
    assert(crate::slot_paths::slots_on_paths(old)) by {
        reveal(wait_facts);
        reveal(unit_at);
    }
    let (path, len) = lemma_unit_fed(old, u, new, c);
    lemma_slot_addrs(old, u, new, c);
    let f = Fed { x, y, m, m2, b, g, of, path, len };
    assert(x.v_phase_spec() is Open && asks_fed(x, y)) by {
        reveal(conn_fed);
        reveal(echoes_fed);
    }
    assert(new_said(g, b.len() as int, of, of == ISet::<Addr>::empty())) by {
        reveal(new_said);
        if of != ISet::<Addr>::empty() {
            assert(!on) by {
                if u is Timer {
                    reveal(hears);
                } else {
                    lemma_lapses_none(old, u, new, c);
                }
            }
        }
    }
    assert forall|p: PathId, d: [u8; 8]| m.contains_key(p) && #[trigger] asked_out(y, p, d) implies !of.contains(m[p]) by {
        lemma_lapse_other(old, u, new, c, p, d);
    }
    reveal(fed_told);
    f
}

pub proof fn lemma_told_laws(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        wait_facts(h, old, u, new, w, w2, fs),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        w.who.contains_key(c),
    ensures
        old.slots[c].q.h3s.conn.rs is Some,
        law_of(old.slots[c].q) && law_of(new.slots[c].q),
        crate::slot_paths::addrs_apart(old.slots[c].addrs),
        forall|p: PathId| #[trigger] old.slots[c].q.h3s.conn.paths.paths.ever(p) ==> old.slots[c].q.h3s.conn.paths.paths.has(p),
{
    reveal(wait_facts);
    reveal(road_facts);
    reveal(amps_told);
    reveal(amp_told);
    assert(slot_amp(h, old, w, c));
    reveal(laws);
    reveal(crate::slot_paths::slots_on_paths);
    reveal(crate::kept_paths::paths_kept);
}

/// A slot keeps the addresses it has.
pub proof fn lemma_slot_addrs(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        forall|p: PathId| #[trigger] old.slots[c].addrs.contains_key(p) ==> new.slots[c].addrs.contains_key(p) && new.slots[c].addrs[p] == old.slots[c].addrs[p],
{
}

} // verus!
