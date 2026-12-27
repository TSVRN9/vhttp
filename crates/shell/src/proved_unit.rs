//! `proved::conn_proved` over a run: each unit is one of `proved_step` or of `proved_sent` (RFC 9000 §8.2, §9.3; carryover mm-path-act).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, slot_amp, lemma_log_kinds, lemma_unit_still, unsent_from};
use crate::exact::*;
use crate::h3_told::{is_said, lemma_moved, said_on, says};
use crate::heard::told_by;
use crate::heard_step::{heard_ok, slot_told};
use crate::home_full::{goes_on, lemma_on_put_all, lemma_on_woven, puts_all, steps_all};
use crate::home_unit::{acts_as, hears};
use crate::judged_run::*;
use crate::kept_paths::paths_kept;
use crate::lapsed_run::*;
use crate::lawful::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::path_told::paths_named;
use crate::pathed::*;
use crate::proved::*;
use crate::path_told::{lemma_new_acts, lemma_only_new, lemma_unit_ix, lemma_woven_quiet};
use crate::proved_fed::*;
use crate::proved_run::*;
use crate::proved_sent::*;
use crate::proved_step::lemma_fed_proved;
use crate::roads::*;
use crate::slot_paths::{addrs_apart, slot_on_paths, slots_on_paths};
use crate::sent_on::{lemma_tx_acts, tx_facts};
use crate::strip::*;
use crate::theorem::*;
use crate::waited::*;
use crate::waited_run::*;
use crate::answered::*;
use crate::woven::*;
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_paths, lemma_conn_paths};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{ahead, tr, tr_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::echoes::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_left::unexpired;
use quic::api_spec::path_run::*;
use quic::datagram::{PathId, SpecPlain};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::path::timed;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::qs_acts::got_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quictls::followed::*;
use quictls::glue::TlsCall;
use quictls::path_still::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::*;

verus! {

// =====================================================================================================================
// A unit that sends nothing to the slot
// =====================================================================================================================

/// `f` is what the unit is to slot `c` (`waited::lemma_waited_fed`).
pub open spec fn fed_is(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed) -> bool {
    &&& f.x == old.slots[c].q.h3s.conn && f.y == new.slots[c].q.h3s.conn
    &&& f.m == old.slots[c].addrs && f.m2 == new.slots[c].addrs
    &&& f.b == fs[w.who[c]] && f.g == whole_next(old, u, new, w, w2, fs)[w.who[c]]
    &&& f.of == lapses(old, u, new, c)
}

/// The unit is no transmit of slot `c`, which was there and has an open connection still.
pub open spec fn hears_on(u: Unit, new: SpecServer, w: World, w2: World, c: ConnId) -> bool {
    &&& u matches Unit::Transmit { slot, .. } ==> slot != c
    &&& w.who.contains_key(c) && w2.who.contains_key(c)
    &&& new.slots[c].q.h3s.conn.v_phase_spec() is Open
}

/// What of the facts the lemmas use.
#[verifier::spinoff_prover]
pub proof fn lemma_prove_basics(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
    ensures
        lapse_facts(h, old, u, new, w, w2, fs) && wait_facts(h, old, u, new, w, w2, fs) && road_facts(h, old, u, new, w, w2, fs),
        paths_named(h, old, w, fs) && paths_named(h, new, w2, whole_next(old, u, new, w, w2, fs)),
        paths_kept(old) && paths_kept(new),
        slots_on_paths(old) && slots_on_paths(new),
        laws(old) && laws(new),
        all_waited(h, old, w, fs),
        clocks_met(old, u),
{
    reveal(prove_facts);
    reveal(lapse_facts);
    reveal(wait_facts);
}

#[verifier::spinoff_prover]
pub proof fn lemma_road_basics(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        road_facts(h, old, u, new, w, w2, fs),
    ensures
        unit_at(h, old, u, new, w, w2) && acts_as(w2, acts_next(old, u, new, w)),
        amps_told(h, old, w) && amps_told(h, new, w2),
        heard_ok(old, w) && heard_ok(new, w2),
        wholes(w.ls, fs) && wholes(w2.ls, whole_next(old, u, new, w, w2, fs)),
        world_ok(old, w) && world_ok(new, w2) && unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist) && new.hist.is_prefix_of(h),
{
    reveal(road_facts);
    reveal(unit_at);
    let (e, f) = (old.hist, new.hist);
    assert(h.take(e.len() as int) =~= f.take(e.len() as int));
}

/// The slot holds an address for each path.
pub proof fn lemma_held_all(s: SpecServer, c: ConnId)
    requires
        slots_on_paths(s),
        paths_kept(s),
        s.slots.contains_key(c),
    ensures
        all_held(s.slots[c].q.h3s.conn, s.slots[c].addrs),
        addrs_apart(s.slots[c].addrs),
        s.slots[c].addrs.dom() == conn_paths(s.slots[c].q.h3s.conn),
{
    reveal(slots_on_paths);
    reveal(paths_kept);
    let k = s.slots[c].q.h3s.conn;
    assert(slot_on_paths(s.slots[c]));
    lemma_conn_paths(k);
    assert forall|p: PathId| #[trigger] k.paths.paths.ever(p) implies s.slots[c].addrs.contains_key(p) && k.paths.paths.has(p) by {
        assert(k.paths.paths.has(p));
        assert(s.slots[c].addrs.dom().contains(p));
    }
}

/// The unit's packets are of its datagram.
#[verifier::spinoff_prover]
proof fn lemma_fed_took(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        hears_on(u, new, w, w2, c),
        fed_is(old, u, new, w, w2, fs, c, f),
        fed_told(h, f),
        f.b.len() > 0,
    ensures
        rx_ends(f.x, f.y),
        forall|n: int| f.b.len() <= n < f.g.len() && (#[trigger] f.g[n]) is Opened ==> (f.path matches Some(q) && on_addr(f.m2, q, ev_peer(h[f.g[n]->Opened_at]))),
{
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    let (b, g) = (f.b, f.g);
    let (l, l2) = (f.x.rx_log, f.y.rx_log);
    lemma_new_opened(old, u, new, w, w2, fs, h, c);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_told_laws(h, old, u, new, w, w2, fs, c);
    assert(conn_fed(f.x, f.y, f.path, f.len) && plains(b) == l.map_values(|x: RxPkt| x.p) && plains(g) == l2.map_values(|x: RxPkt| x.p)) by {
        reveal(fed_told);
    }
    lemma_came_on(f.x, f.y, f.path, f.len);
    if hears(old, u, new, c) {
        let path = lemma_took_on(h, old, u, new, w, w2, c);
        assert(rx_ends(f.x, f.y));
        let ix = unit_ix(old, u, w, c);
        assert(old.hist.len() > 0) by {
            reveal(road_facts);
        }
        lemma_unit_ix(old, u, new, w, c);
        assert(h[ix] == new.hist[ix]) by {
            assert(h.take(new.hist.len() as int)[ix] == h[ix]);
        }
        assert forall|n: int| b.len() <= n < g.len() && (#[trigger] g[n]) is Opened implies (f.path matches Some(q) && on_addr(f.m2, q, ev_peer(h[g[n]->Opened_at]))) by {
            lemma_grown_log(b, g, n);
            assert(l2.len() > l.len());
            assert(l2[l.len() as int].path == path);
        }
    } else {
        assert(f.path is None || l2.len() == l.len()) by {
            lemma_still_log(b, g);
        }
        lemma_still_log(b, g);
        reveal(rx_ends);
    }
}

/// An act that opened a packet: there are more of those.
proof fn lemma_grown_log(b: Seq<Act>, g: Seq<Act>, n: int)
    requires
        g.take(b.len() as int) == b,
        b.len() <= n < g.len(),
        g[n] is Opened,
    ensures
        plains(g).len() > plains(b).len(),
{
    lemma_plains_take(g, n + 1);
    lemma_plains_take(g.take(n), b.len() as int);
    lemma_plains_take(g, n);
    assert(g.take(n).take(b.len() as int) =~= b);
}

/// None that did: there are as many.
proof fn lemma_still_log(b: Seq<Act>, g: Seq<Act>)
    requires
        b.len() <= g.len(),
        g.take(b.len() as int) == b,
        forall|n: int| b.len() <= n < g.len() ==> !((#[trigger] g[n]) is Opened),
    ensures
        plains(g).len() == plains(b).len(),
    decreases g.len(),
{
    if g.len() == b.len() {
        assert(g =~= b);
    } else {
        let d = g.drop_last();
        assert(!(g[g.len() - 1] is Opened));
        assert(d.take(b.len() as int) =~= b);
        assert forall|n: int| b.len() <= n < d.len() implies !((#[trigger] d[n]) is Opened) by {
            assert(d[n] == g[n]);
        }
        lemma_still_log(b, d);
    }
}

/// Where the acts say the connection is, and the timer's.
#[verifier::spinoff_prover]
pub proof fn lemma_fed_paths(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        hears_on(u, new, w, w2, c),
        fed_is(old, u, new, w, w2, fs, c, f),
        f.b.len() > 0,
        f.m.contains_key(road_id(old.slots[c].q)) && f.m2.contains_key(road_id(new.slots[c].q)),
    ensures
        forall|n: int| f.b.len() <= n < f.g.len() && (#[trigger] f.g[n]) is Path ==> n > f.b.len() && (f.g[n - 1] is Opened || f.of != ISet::<Addr>::empty()),
        forall|n: int| f.b.len() <= n < f.g.len() && (#[trigger] f.g[n]) is Lapsed ==> n == f.b.len() && f.of != ISet::<Addr>::empty(),
        f.of != ISet::<Addr>::empty() ==> f.b.len() < f.g.len() && f.g[f.b.len() as int] == (Act::Lapsed { of: f.of }),
{
    hide(lapses);
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_new_woven(old, u, new, w, w2, fs, h, c);
    let a = unpathed(old, u, new, w, w2, fs, c);
    assert(on_road(old, new, c));
    lemma_paths_at(new.hist, a, f.b.len() as int, f.of, road(old, c), road(new, c));
}

/// ... and the acts name it.
#[verifier::spinoff_prover]
pub proof fn lemma_fed_named(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        hears_on(u, new, w, w2, c),
        fed_is(old, u, new, w, w2, fs, c, f),
        w2.who[c] == w.who[c],
        f.x.v_phase_spec() is Open,
    ensures
        ends_named(h, f),
        f.b.len() > 0,
        f.m.contains_key(road_id(old.slots[c].q)) && f.m2.contains_key(road_id(new.slots[c].q)),
{
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    reveal(paths_named);
    reveal(ends_named);
}

/// Such a unit has all that `proved_step` asks.
#[verifier::spinoff_prover]
pub proof fn lemma_fed_whole(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        hears_on(u, new, w, w2, c),
        fed_is(old, u, new, w, w2, fs, c, f),
        w2.who[c] == w.who[c],
        fed_told(h, f),
    ensures
        fed_more(h, f),
{
    hide(lapses);
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_told_laws(h, old, u, new, w, w2, fs, c);
    assert(f.x.v_phase_spec() is Open) by {
        reveal(fed_told);
    }
    lemma_fed_named(h, old, u, new, w, w2, fs, c, f);
    lemma_held_all(old, c);
    lemma_held_all(new, c);
    assert(conn_waited(h, f.x, f.m, f.b)) by {
        reveal(all_waited);
    }
    lemma_fed_took(h, old, u, new, w, w2, fs, c, f);
    lemma_fed_paths(h, old, u, new, w, w2, fs, c, f);
    lemma_quiet_whole(h, old, u, new, w, w2, fs, c);
    lemma_fed_short(h, old, u, new, w, w2, fs, c, f);
    assert(acts_by(h, f)) by {
        reveal(acts_by);
        assert forall|n: int| f.b.len() <= n < f.g.len() implies #[trigger] act_by(h, f, n) by {
            assert(!(f.g[n] is Sent));
            if f.g[n] is Path {
                assert(n > f.b.len());
            }
        }
    }
    assert(u is Timer ==> f.x.now <= u->Timer_now) by {
        reveal(clocks_met);
    }
    lemma_waits_over(h, old, u, new, c, f);
}

/// Its packets that are no 1-RTT ones have no answer.
#[verifier::spinoff_prover]
proof fn lemma_fed_short(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        w2.who.contains_key(c),
        f.y == new.slots[c].q.h3s.conn,
        f.g == whole_next(old, u, new, w, w2, fs)[w2.who[c]],
        fed_told(h, f),
    ensures
        forall|n: int| 0 <= n < f.g.len() && (#[trigger] f.g[n]) is Opened ==> f.g[n]->Opened_p.kind is OneRtt || answerless(f.g[n]->Opened_p),
{
    lemma_road_basics(h, old, u, new, w, w2, fs);
    assert(plains(f.g) == got_pkts(new.slots[c].q.log)) by {
        reveal(fed_told);
        reveal(amps_told);
        assert(slot_amp(h, new, w2, c));
        reveal(amp_told);
    }
    assert forall|n: int| 0 <= n < f.g.len() && (#[trigger] f.g[n]) is Opened implies f.g[n]->Opened_p.kind is OneRtt || answerless(f.g[n]->Opened_p) by {
        if !(f.g[n]->Opened_p.kind is OneRtt) {
            lemma_answers_short(new, w2, c, f.g, n);
        }
    }
}

// =====================================================================================================================
// A connection begun
// =====================================================================================================================

/// Of nothing done, all is told.
#[verifier::spinoff_prover]
proof fn lemma_proved_none(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, i: PathId)
    requires
        fed_none(k, i),
    ensures
        conn_proved(h, k, m, Seq::empty()),
        conn_waited(h, k, m, Seq::empty()),
{
    assert forall|p: PathId| #[trigger] val(k, p) == val0() by {
        assert(tr(k.paths.paths, p).len() == 0);
    }
    assert forall|p: PathId, q: PathId| !#[trigger] ahead(k.paths.paths.hist_spec(), p, q) by {
        let s = k.paths.paths.hist_spec();
        assert(k.paths.paths.wf()) by {
            reveal(trs_lawful);
        }
        k.paths.paths.lemma_wf();
        if ahead(s, p, q) {
            let (x, y) = choose|x: int, y: int| 0 <= x < y < s.len() && #[trigger] s[x] == p && #[trigger] s[y] == q;
            assert(s.contains(s[x]) && s.contains(s[y]));
            assert(k.paths.paths.ever(p) && k.paths.paths.ever(q));
        }
    }
    let e = Seq::<Act>::empty();
    assert(sure_waits(h, k, m, e)) by {
        reveal(sure_waits);
        reveal(out_at);
    }
    assert(valid_told(h, k, m, e) && full_told(h, k, m, e) && small_told(h, k, m, e)) by {
        reveal(valid_told);
        reveal(full_told);
        reveal(small_told);
    }
    assert(sure_proved(h, k, m, e)) by {
        reveal(sure_proved);
    }
    assert(sure_full(h, k, m, e)) by {
        reveal(sure_full);
    }
    assert(small_known(h, k, m, e)) by {
        reveal(small_known);
    }
    assert(in_order(h, k, m, e) && full_waits(h, k, m, e) && starts_two(k, m)) by {
        reveal(in_order);
        reveal(full_waits);
        reveal(starts_two);
    }
    assert(conn_waited(h, k, m, e)) by {
        reveal(conn_waited);
        assert forall|p: PathId| !#[trigger] has_answer(tr(k.paths.paths, p)) by {
            assert(tr(k.paths.paths, p).len() == 0);
        }
    }
}

/// A life drops no packet that it opened.
#[verifier::spinoff_prover]
pub proof fn lemma_kept_all(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        w2.who.contains_key(c),
        0 <= w2.who[c] < w2.ls.len(),
    ensures
        ({
            let g = whole_next(old, u, new, w, w2, fs)[w2.who[c]];
            forall|n: int| 0 <= n < g.len() ==> !((#[trigger] g[n]) is Dropped)
        }),
{
    let g = whole_next(old, u, new, w, w2, fs)[w2.who[c]];
    let xs = w2.ls[w2.who[c]].acts;
    assert(crate::amps::no_drop(xs)) by {
        reveal(road_facts);
        reveal(amps_told);
        assert(slot_amp(h, new, w2, c));
        reveal(amp_told);
    }
    assert(strip(g) == strip(xs)) by {
        reveal(road_facts);
        reveal(wholes);
    }
    assert forall|n: int| 0 <= n < g.len() implies !((#[trigger] g[n]) is Dropped) by {
        if g[n] is Dropped {
            let z = lemma_place(xs, g, n);
            assert(blank(xs[z]) == blank(g[n]));
        }
    }
}

/// The acts of a new life's first unit are of its datagram.
#[verifier::spinoff_prover]
proof fn lemma_born_quiet(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2) && acts_as(w2, acts_next(old, u, new, w)),
        w2.who.contains_key(c) && !w.who.contains_key(c),
        !old.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        u is Datagram && new.slots[c].addrs == Map::<PathId, Addr>::empty().insert(0, u->Datagram_from),
        w2.who[c] == w.ls.len() && w2.ls.len() == w.ls.len() + 1,
        old.hist.len() < new.hist.len() && ev_peer(new.hist[old.hist.len() as int]) == u->Datagram_from,
        ({
            let g = whole_next(old, u, new, w, w2, fs)[w2.who[c]];
            forall|n: int| 0 <= n < g.len() ==> !is_silent(#[trigger] g[n]) && (g[n] is Opened ==> g[n]->Opened_at == old.hist.len())
        }),
{
    let j = w2.who[c];
    lemma_new_acts(old, u, new, w, w2, h, c);
    crate::home_rtt::lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    let xs = w2.ls[j].acts;
    assert(xs.skip(0) =~= xs);
    lemma_woven_quiet(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, xs, old.hist.len() as int);
}

/// ... none of them a send.
#[verifier::spinoff_prover]
proof fn lemma_born_acts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        w2.who.contains_key(c) && !w.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        u is Datagram && new.slots[c].addrs == Map::<PathId, Addr>::empty().insert(0, u->Datagram_from),
        ({
            let g = whole_next(old, u, new, w, w2, fs)[w2.who[c]];
            forall|n: int| 0 <= n < g.len() ==> !is_silent(#[trigger] g[n]) && !(g[n] is Dropped) && !(g[n] is Sent) && (g[n] is Opened ==> ev_peer(
                h[g[n]->Opened_at],
            ) == u->Datagram_from)
        }),
{
    hide(unit_ok);
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    let n0 = old.hist.len() as int;
    assert(new.slots.dom().contains(c) && !old.slots.dom().contains(c));
    lemma_born_quiet(h, old, u, new, w, w2, fs, c);
    lemma_quiet_whole(h, old, u, new, w, w2, fs, c);
    assert(h[n0] == new.hist[n0]) by {
        assert(h.take(new.hist.len() as int)[n0] == h[n0]);
    }
    lemma_kept_all(h, old, u, new, w, w2, fs, c);
}

/// A slot that the unit made: as if its connection, to which nothing had happened, took the datagram.
#[verifier::spinoff_prover]
proof fn lemma_born_fed(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId) -> (f: Fed)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        w2.who.contains_key(c) && !w.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        fed_more(h, f),
        f.b == Seq::<Act>::empty(),
        fed_none(f.x, 0),
        f.y == new.slots[c].q.h3s.conn && f.m2 == new.slots[c].addrs,
        f.g == whole_next(old, u, new, w, w2, fs)[w2.who[c]],
{
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    lemma_born_acts(h, old, u, new, w, w2, fs, c);
    let (d, now, rnd, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let c0 = lemma_feds_accept(d, 0, now, rnd, tp, new.slots[c].q, ev);
    let (y, m) = (new.slots[c].q.h3s.conn, new.slots[c].addrs);
    let gs = whole_next(old, u, new, w, w2, fs);
    let g = gs[w2.who[c]];
    let f = Fed { x: c0, y, m, m2: m, b: Seq::empty(), g, of: ISet::empty(), path: Some(0), len: d.len() };
    lemma_held_all(new, c);
    lemma_proved_none(h, c0, m, 0);
    lemma_plains_told(h, cfg, new, w2, gs, c);
    assert(c0.v_phase_spec() is Open && asks_fed(c0, y)) by {
        reveal(conn_fed);
        reveal(echoes_fed);
    }
    assert(fed_told(h, f)) by {
        assert(g.take(0) =~= Seq::<Act>::empty());
        assert(plains(f.b) =~= c0.rx_log.map_values(|x: RxPkt| x.p));
        assert(law_of(new.slots[c].q)) by {
            reveal(laws);
        }
        assert(new_said(g, 0, f.of, true)) by {
            reveal(new_said);
        }
        reveal(fed_told);
    }
    lemma_fed_short(h, old, u, new, w, w2, fs, c, f);
    assert(m.contains_key(0) && m[0] == u->Datagram_from);
    assert(acts_by(h, f)) by {
        reveal(acts_by);
        assert forall|n: int| 0 <= n < g.len() implies #[trigger] act_by(h, f, n) by {
            assert(!is_silent(g[n]) && !(g[n] is Sent));
            assert(g[n] is Opened ==> on_addr(m, 0, ev_peer(h[g[n]->Opened_at])));
        }
    }
    assert(ends_named(h, f)) by {
        reveal(paths_named);
        reveal(ends_named);
    }
    assert(waits_over(f)) by {
        assert(!two_known(m));
        reveal(waits_over);
    }
    f
}

// =====================================================================================================================
// The slot's own transmit
// =====================================================================================================================

/// The transmit of slot `c`, from the life `b` to `g`.
pub open spec fn sends_of(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, ps: Seq<PathId>) -> Sends {
    let c = u->Transmit_slot;
    Sends {
        x: old.slots[c].q.h3s.conn,
        y: new.slots[c].q.h3s.conn,
        m: old.slots[c].addrs,
        b: fs[w.who[c]],
        g: whole_next(old, u, new, w, w2, fs)[w.who[c]],
        ps,
        n0: old.hist.len() as int,
        k: new.hist.len() - old.hist.len(),
    }
}

/// Each act that the transmit put in is one of its datagrams, or says nothing of a packet or a path.
#[verifier::spinoff_prover]
pub proof fn lemma_tx_new(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, f: Sends)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        u is Transmit,
        w.who.contains_key(u->Transmit_slot) && w2.who.contains_key(u->Transmit_slot),
        new.slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open,
        f == sends_of(old, u, new, w, w2, fs, f.ps),
        on_road(old, new, u->Transmit_slot) ==> f.b.len() > 0,
    ensures
        f.b.is_prefix_of(f.g) && still_from(f.g, f.b.len() as int),
        forall|n: int| f.b.len() <= n < f.g.len() && (#[trigger] f.g[n]) is Sent ==> exists|i: int| 0 <= i < f.k && #[trigger] f.sent_as(f.g[n], i),
{
    hide(lapses);
    let c = u->Transmit_slot;
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    lemma_new_said(h, old, u, new, w, w2, fs, c);
    lemma_lapses_none(old, u, new, c);
    lemma_new_woven(old, u, new, w, w2, fs, h, c);
    let a = unpathed(old, u, new, w, w2, fs, c);
    let n = f.b.len() as int;
    lemma_tx_woven(h, old, u, new, w, w2, fs, f);
    let q = |y: Act| y is Sent ==> exists|i: int| 0 <= i < f.k && #[trigger] f.sent_as(y, i);
    assert(!hears(old, u, new, c)) by {
        reveal(hears);
    }
    if on_road(old, new, c) {
        let of = lapses(old, u, new, c);
        lemma_paths_at(new.hist, a, n, of, road(old, c), road(new, c));
        lemma_pathed_all(new.hist, a, n, of, road(old, c), road(new, c), q);
    }
    assert(still_from(f.g, n)) by {
        reveal(new_said);
    }
    assert forall|n: int| f.b.len() <= n < f.g.len() && (#[trigger] f.g[n]) is Sent implies exists|i: int| 0 <= i < f.k && #[trigger] f.sent_as(f.g[n], i) by {
        assert(q(f.g[n]));
    }
}

/// ... before `pathed`.
#[verifier::spinoff_prover]
proof fn lemma_tx_woven(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, f: Sends)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        u is Transmit,
        w.who.contains_key(u->Transmit_slot) && w2.who.contains_key(u->Transmit_slot),
        new.slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open,
        f == sends_of(old, u, new, w, w2, fs, f.ps),
    ensures
        ({
            let a = unpathed(old, u, new, w, w2, fs, u->Transmit_slot);
            forall|n: int| f.b.len() <= n < a.len() && (#[trigger] a[n]) is Sent ==> exists|i: int| 0 <= i < f.k && #[trigger] f.sent_as(a[n], i)
        }),
{
    let c = u->Transmit_slot;
    let j = w.who[c];
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_tx_acts(old, u, new, w, w2, h);
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let q = |y: Act| y is Sent ==> exists|i: int| 0 <= i < f.k && #[trigger] f.sent_as(y, i);
    assert(0 <= o <= r.steps.len()) by {
        reveal(quic::api_spec::ld_run::LdRun::grew);
    }
    assert(puts_all(xs, q)) by {
        reveal(tx_facts);
        reveal(puts_all);
        assert forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies q(#[trigger] moved(a, xs[i])) by {
            assert(f.sent_as(xs[i], i));
        }
    }
    assert(steps_all(r, m, o, q)) by {
        reveal(steps_all);
        assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m).contains(y) implies q(y) by {
            let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m);
            lemma_step_rec(r.at(v), r.steps[v].act, r.steps[v].to, m);
            let i = choose|i: int| 0 <= i < ys.len() && ys[i] == y;
            assert(is_rec(ys[i]));
        }
    }
    lemma_on_woven(r, m, u is Transmit, o, f.b, xs, q);
    let a = unpathed(old, u, new, w, w2, fs, c);
    assert forall|n: int| f.b.len() <= n < a.len() && (#[trigger] a[n]) is Sent implies exists|i: int| 0 <= i < f.k && #[trigger] f.sent_as(a[n], i) by {
        reveal(goes_on);
        assert(q(a[n]));
    }
}

/// The history is read only where the datagrams are.
proof fn lemma_vals_hist(g: Seq<Ev>, h: Seq<Ev>, n0: int, a: SpecConn, b: SpecConn, ps: Seq<PathId>, i: int)
    requires
        sent_vals(g, n0, a, b, ps, i),
        0 <= n0 && n0 + i <= g.len(),
        g.is_prefix_of(h),
    ensures
        sent_vals(h, n0, a, b, ps, i),
{
    reveal(sent_vals);
    let (m, out) = (a.v_out_log().len() as int, b.v_out_log());
    assert forall|y: int| 0 <= y < i implies #[trigger] sent_len(h, n0, out, m, y) by {
        assert(sent_len(g, n0, out, m, y));
        assert(h.take(g.len() as int)[n0 + y] == h[n0 + y]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_tx_told(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>) -> (f: Sends)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        u is Transmit,
        w.who.contains_key(u->Transmit_slot) && w2.who.contains_key(u->Transmit_slot),
        new.slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open,
    ensures
        f == sends_of(old, u, new, w, w2, fs, f.ps),
        transmit_told(h, f),
        f.x.v_phase_spec() is Open,
        new.slots[u->Transmit_slot].addrs == f.m,
        w2.who[u->Transmit_slot] == w.who[u->Transmit_slot],
{
    let c = u->Transmit_slot;
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_told_laws(h, old, u, new, w, w2, fs, c);
    assert(sent_ok(old, c, u->Transmit_now, new));
    let ps = lemma_unit_vals(old, c, u->Transmit_now, new);
    let f = sends_of(old, u, new, w, w2, fs, ps);
    lemma_vals_hist(new.hist, h, f.n0, f.x, f.y, ps, f.k);
    assert(f.b.len() > 0) by {
        reveal(paths_named);
    }
    lemma_tx_new(h, old, u, new, w, w2, fs, f);
    assert forall|i: int| 0 <= i < f.k implies #[trigger] f.there(h, i) by {
        assert(sent_asked(old, c, new, ps, i));
        assert(h.take(new.hist.len() as int)[f.n0 + i] == h[f.n0 + i]);
    }
    assert forall|i: int| 0 <= i < f.k implies #[trigger] f.has_act(i) by {
        let n = lemma_sent_place(h, old, u, new, w, w2, fs, i);
        assert(f.sent_as(f.g[n], i));
    }
    reveal(transmit_told);
    f
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// Each open connection's.
#[verifier::opaque]
pub open spec fn all_proved(h: Seq<Ev>, s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open ==> conn_proved(h, s.slots[c].q.h3s.conn, s.slots[c].addrs, fs[w.who[c]])
}

/// The slot that sends, over its transmit.
#[verifier::spinoff_prover]
proof fn lemma_proved_tx(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        all_proved(h, old, w, fs),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        w.who.contains_key(c) && u is Transmit && u->Transmit_slot == c,
    ensures
        conn_proved(h, new.slots[c].q.h3s.conn, new.slots[c].addrs, whole_next(old, u, new, w, w2, fs)[w2.who[c]]),
{
    hide(conn_proved);
    let f = lemma_tx_told(h, old, u, new, w, w2, fs);
    assert(conn_proved(h, f.x, f.m, f.b)) by {
        reveal(all_proved);
    }
    lemma_sends_proved(h, f);
}

/// Another slot over the unit.
#[verifier::spinoff_prover]
proof fn lemma_proved_heard(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        all_proved(h, old, w, fs),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        hears_on(u, new, w, w2, c),
    ensures
        conn_proved(h, new.slots[c].q.h3s.conn, new.slots[c].addrs, whole_next(old, u, new, w, w2, fs)[w2.who[c]]),
{
    hide(conn_proved);
    hide(fed_more);
    hide(lapses);
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    let f = lemma_waited_fed(h, cfg, old, u, new, w, w2, fs, c);
    lemma_fed_whole(h, old, u, new, w, w2, fs, c, f);
    assert(f.x.v_phase_spec() is Open) by {
        reveal(fed_told);
    }
    assert(conn_proved(h, f.x, f.m, f.b)) by {
        reveal(all_proved);
    }
    lemma_fed_proved(h, f);
}

/// One slot over one unit.
#[verifier::spinoff_prover]
proof fn lemma_proved_slot(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        all_proved(h, old, w, fs),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        conn_proved(h, new.slots[c].q.h3s.conn, new.slots[c].addrs, whole_next(old, u, new, w, w2, fs)[w2.who[c]]),
{
    hide(conn_proved);
    hide(fed_more);
    if !w.who.contains_key(c) {
        let f = lemma_born_fed(h, cfg, old, u, new, w, w2, fs, c);
        lemma_proved_none(h, f.x, f.m, 0);
        lemma_fed_proved(h, f);
    } else if u is Transmit && u->Transmit_slot == c {
        lemma_proved_tx(h, cfg, old, u, new, w, w2, fs, c);
    } else {
        lemma_proved_heard(h, cfg, old, u, new, w, w2, fs, c);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_proved_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        all_proved(h, old, w, fs),
    ensures
        all_proved(h, new, w2, whole_next(old, u, new, w, w2, fs)),
{
    hide(conn_proved);
    let gs = whole_next(old, u, new, w, w2, fs);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies conn_proved(
        h,
        new.slots[c].q.h3s.conn,
        new.slots[c].addrs,
        gs[w2.who[c]],
    ) by {
        lemma_proved_slot(h, cfg, old, u, new, w, w2, fs, c);
    }
    reveal(all_proved);
}

/// What one unit of a run goes by.
#[verifier::spinoff_prover]
pub proof fn lemma_prove_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        prove_facts(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i)),
        whole_of(run, units, i + 1) == whole_next(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i)),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    lemma_lapse_facts(h, cfg, run, units, i);
    crate::path_told::lemma_paths_named(h, cfg, run, units, i + 1);
    crate::kept_paths::lemma_paths_kept(h, cfg, run, units, i + 1);
    reveal(prove_facts);
}

#[verifier::spinoff_prover]
proof fn lemma_proved_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        all_proved(h, run[i], led_of(run, units, i).0, whole_of(run, units, i)),
    ensures
        all_proved(h, run[i + 1], led_of(run, units, i + 1).0, whole_of(run, units, i + 1)),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    lemma_prove_facts(h, cfg, run, units, i);
    lemma_proved_unit(h, cfg, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.3
//# Path validation succeeds when a PATH_RESPONSE frame is received that
//# contains the data that was sent in a previous PATH_CHALLENGE frame.
/// At every view of a run the paths of each open connection are as proved, and as large, as its acts say.
#[verifier::spinoff_prover]
pub proof fn lemma_all_proved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_proved(h, run[k], led_of(run, units, k).0, whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    hide(run_ok);
    hide(whole_of);
    if k == 0 {
        reveal(all_proved);
        assert(led_of(run, units, 0).0.who == Map::<ConnId, int>::empty());
    } else {
        lemma_all_proved(h, cfg, run, units, k - 1);
        lemma_proved_next(h, cfg, run, units, k - 1);
    }
}

} // verus!
