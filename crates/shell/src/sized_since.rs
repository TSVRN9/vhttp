//! RFC 9000 §8.2.1: a datagram with a PATH_CHALLENGE or a PATH_RESPONSE is of 1200 bytes, unless the limit of §8.1 has no room for one that long. The
//! room is told of the history alone (`master::bytes_since`): every datagram that names the connection counts, from the first that opened on,
//! whatever became of its packets. The server counts no fewer: such a datagram goes to the connection's slot (`reaches`), whose address holds a path since one
//! from there opened (`opened_from`), so that it is the life's (`owner`), and the path's history has it (`room_told::path_room`).
//! docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, lemma_amps_upto, lemma_led_acts, lemma_owner_on, slot_amp};
use crate::blind_rest::*;
use crate::credit::lemma_step_of;
use crate::exact::*;
use crate::first_out::{all_first_heard, first_heard, lemma_all_first_heard};
use crate::gens::{chain_acts, lemma_chain_is};
use crate::gone_told::run_told;
use crate::heard_out::{lemma_led_here, lemma_paths_there, lemma_unit_took, led_here};
use crate::lives::*;
use crate::master::limits::*;
use crate::master::opened::*;
use crate::master::progress::*;
use crate::master::*;
use crate::opened_from::{addr_held, heard_from};
use crate::outs::sent_acts;
use crate::reaches::{lemma_reaches, reached};
use crate::received::{at_read, lemma_lives_then};
use crate::recovered::chain_of;
use crate::room_told::*;
use crate::slot_paths::*;
use crate::stand::*;
use crate::strip::*;
use crate::taken::{drops_known, lemma_added, lemma_prefix, took};
use crate::theorem::*;
use crate::wrote::lemma_led_step;
use quic::amp::*;
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::path_heard::tr;
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::conn::carries_path_frame;
use quic::datagram::*;
use quic::frame::SpecFrame;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::qsg::recs::last_dgram;

verus! {

/// Of the packets `ps` of the datagram `h[at]`, sent after the acts `a`: with a path frame it is of full size, or has no room to be.
#[verifier::opaque]
pub open spec fn sized(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    (exists|i: int, j: int| #![trigger ps[i].frames[j]]
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && (ps[i].frames[j] is PathChallenge || ps[i].frames[j] is PathResponse))
        ==> ev_data(h[at]).len() >= MIN_INITIAL_DATAGRAM || !full_fits(h, cfg, l, a, at as nat, ev_peer(h[at]))
}

/// Of every datagram of the life.
#[verifier::opaque]
pub open spec fn dgrams_sized(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> sized(h, cfg, l, l.acts.take(n), at, ps))
}

/// Each life begins with a datagram, and its clock reads are the history's.
#[verifier::opaque]
pub open spec fn born_all(h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|i: int| 0 <= i < ls.len() ==> ticks_ok(h, #[trigger] ls[i]) && h[born(ls[i])] is Recv
}

proof fn lemma_born(h: Seq<Ev>, ls: Seq<Life>, j: int)
    requires
        born_all(h, ls),
        0 <= j < ls.len(),
    ensures
        ticks_ok(h, ls[j]) && h[born(ls[j])] is Recv,
{
    reveal(born_all);
}

proof fn lemma_views(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
    ensures
        run.len() == units.len() + 1,
{
}

// =====================================================================================================================
// A turn without fresh connection IDs
// =====================================================================================================================

/// What the lives knew the history has.
#[verifier::spinoff_prover]
proof fn lemma_few_there(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, p: Seq<u8>)
    requires
        few_fresh(h, ls, at, p),
        all_first_heard(h, cfg, ls),
        born_all(h, ls),
        tick_of(h, at) <= at,
    ensures
        few_there(h, at, p),
{
    reveal(few_fresh);
    reveal(few_there);
    let f = |c: int| id_known(h, ls, at, cand(p, c)) || exists|c2: int| 0 <= c2 < n_cands() && c2 != c && #[trigger] cand(p, c2) == cand(p, c);
    let g = |c: int| id_there(h, at, cand(p, c)) || exists|c2: int| 0 <= c2 < n_cands() && c2 != c && #[trigger] cand(p, c2) == cand(p, c);
    let all = vstd::set_lib::set_int_range(0, n_cands());
    assert forall|c: int| all.filter(f).contains(c) implies all.filter(g).contains(c) by {
        let x = cand(p, c);
        if exists|j: int| 0 <= j < ls.len() && until_tick(#[trigger] ls[j], tick_of(h, at)) is Some && ls[j].odcid == x {
            let j = choose|j: int| 0 <= j < ls.len() && until_tick(#[trigger] ls[j], tick_of(h, at)) is Some && ls[j].odcid == x;
            lemma_born(h, ls, j);
            lemma_brought_by(h, cfg, ls, j, tick_of(h, at));
        }
    }
    vstd::set_lib::lemma_len_subset(all.filter(f), all.filter(g));
}

/// The datagram that a life began with brought the client's first choice.
#[verifier::spinoff_prover]
proof fn lemma_brought_by(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, t: int)
    requires
        all_first_heard(h, cfg, ls),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        h[born(ls[j])] is Recv,
        until_tick(ls[j], t) is Some,
    ensures
        brings(h, born(ls[j]), ls[j].odcid),
        tick_of(h, born(ls[j])) <= t,
{
    let l = ls[j];
    let q = born(l);
    let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: t });
    assert(l.acts[i] == (Act::Tick { at: t }));
    assert(q < t);
    lemma_tick_le(h, q);
    reveal(all_first_heard);
    assert(h[0] is Start);
    assert(first_heard(h, cfg, l, q));
    reveal(first_heard);
}

proof fn lemma_tick_le(h: Seq<Ev>, at: int)
    requires
        0 <= at,
    ensures
        0 <= tick_of(h, at) <= at,
    decreases at,
{
    if at > 0 && !(h[at] is Clock) {
        lemma_tick_le(h, at - 1);
    }
}

// =====================================================================================================================
// Whose a datagram is
// =====================================================================================================================

/// A datagram that is a life's stays its.
#[verifier::spinoff_prover]
proof fn lemma_stays_its(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, y: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i <= k <= units.len(),
        led_of(run, units, i).0.owner.contains_key(y),
    ensures
        led_of(run, units, k).0.owner.contains_key(y),
        led_of(run, units, k).0.owner[y] == led_of(run, units, i).0.owner[y],
    decreases k - i,
{
    hide(server_ok_run);
    hide(run_ok);
    if i < k {
        let n = k - 1;
        lemma_stays_its(h, cfg, run, units, i, n, y);
        lemma_led_step(h, cfg, run, units, n);
        lemma_step_of(h, cfg, run, units, n);
        lemma_led_acts(h, cfg, run, units, n);
        lemma_owner_on(run[n], units[n], run[n + 1], led_of(run, units, n).0);
    }
}

/// A connection that opened a packet from an address has a path for the next datagram from there.
#[verifier::spinoff_prover]
proof fn lemma_let_in(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId, i: int, from: Addr)
    requires
        amps_told(h, s, w),
        slots_on_paths(s),
        w.who.contains_key(c) && s.slots.contains_key(c),
        0 <= i < w.ls[w.who[c]].acts.len(),
        w.ls[w.who[c]].acts[i] is Opened,
        ev_peer(h[w.ls[w.who[c]].acts[i]->Opened_at]) == from,
    ensures
        !shut_out(s.slots[c], from),
{
    let (a, x) = (w.ls[w.who[c]].acts, s.slots[c]);
    assert(heard_from(h, a, x.q.h3s.conn, x.addrs)) by {
        reveal(amps_told);
        assert(slot_amp(h, s, w, c));
        reveal(amp_told);
    }
    assert(addr_held(x.addrs, from)) by {
        reveal(heard_from);
        assert(a[i] is Opened);
    }
    reveal(slots_on_paths);
    let p = choose|p: PathId| #[trigger] x.addrs.contains_key(p) && x.addrs[p] == from;
    assert(x.addrs.contains_key(p));
}

/// It gets the datagram.
#[verifier::spinoff_prover]
proof fn lemma_delivered(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        u is Datagram,
        took(old, u, new, u->Datagram_d, u->Datagram_from, u->Datagram_now),
        route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c),
        old.slots.contains_key(c),
        !shut_out(old.slots[c], u->Datagram_from),
    ensures
        delivered(old, c, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new),
{
    hide(delivered);
    hide(route_spec);
    hide(shut_out);
    hide(drops_known);
    hide(units_frame);
}

/// So the datagram is the life's.
#[verifier::spinoff_prover]
proof fn lemma_moved_its(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId, j: int)
    requires
        u is Datagram,
        new.hist.len() == old.hist.len() + 1,
        took(old, u, new, u->Datagram_d, u->Datagram_from, u->Datagram_now),
        reached(old, w, u->Datagram_d, c, j),
        !shut_out(old.slots[c], u->Datagram_from),
    ensures
        moved_next(old, u, new, w).owner.contains_key(old.hist.len() as int),
        moved_next(old, u, new, w).owner[old.hist.len() as int] == j,
{
    hide(took);
    hide(delivered);
    hide(route_spec);
    hide(shut_out);
    lemma_delivered(old, u, new, c);
    assert(moved_next(old, u, new, w) == dgram_next(old, u, new, w)) by {
        reveal(moved_next);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_now_its(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        run[k + 1].hist.len() == at + 1,
        took(run[k], units[k], run[k + 1], units[k]->Datagram_d, units[k]->Datagram_from, units[k]->Datagram_now),
        reached(run[k], led_of(run, units, k).0, units[k]->Datagram_d, c, j),
        !shut_out(run[k].slots[c], units[k]->Datagram_from),
    ensures
        led_of(run, units, k + 1).0.owner.contains_key(at),
        led_of(run, units, k + 1).0.owner[at] == j,
{
    hide(server_ok_run);
    hide(run_ok);
    hide(took);
    hide(reached);
    hide(shut_out);
    let (old, u, new, w) = (run[k], units[k], run[k + 1], led_of(run, units, k).0);
    lemma_moved_its(old, u, new, w, c, j);
    lemma_step_of(h, cfg, run, units, k);
    lemma_led_acts(h, cfg, run, units, k);
    crate::h3_told::lemma_moved(old, u, new, w);
}

/// The unit `m` that took up the datagram `h[y]`, that names life `j` in a turn that began after one of its packets from there opened, gave it to the life.
#[verifier::spinoff_prover]
proof fn lemma_taken_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, m: int, y: int) -> (i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        0 <= m < units.len(),
        run[m].hist.is_prefix_of(h),
        y == run[m].hist.len(),
        y < h.len(),
        h[y] is Recv,
        units[m] is Datagram,
        took(run[m], units[m], run[m + 1], ev_data(h[y]), ev_peer(h[y]), ev_now(h[y])),
        until_tick(ls[j], tick_of(h, y)) matches Some(b) && opened_from(h, b, ev_peer(h[y])),
        dcid_of(ev_data(h[y])) matches Some(c) && names(h, cfg, ls[j], y, c),
    ensures
        led_of(run, units, m + 1).0.owner.contains_key(y),
        led_of(run, units, m + 1).0.owner[y] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= i < led_of(run, units, m).0.ls[j].acts.len(),
        led_of(run, units, m).0.ls[j].acts[i] matches Act::Opened { at, .. } && at < y && ev_peer(h[at]) == ev_peer(h[y]),
{
    hide(one_clock);
    hide(dcid_of);
    hide(ticks_ok);
    hide(life_grows);
    hide(server_ok_run);
    hide(run_ok);
    hide(names);
    hide(dispatch_ok);
    hide(route_spec);
    hide(shut_out);
    hide(drops_known);
    let (l, s, w, from, d) = (ls[j], run[m], led_of(run, units, m).0, ev_peer(h[y]), ev_data(h[y]));
    let b = until_tick(l, tick_of(h, y))->0;
    assert(units[m]->Datagram_d == d && units[m]->Datagram_from == from);
    lemma_views(h, cfg, run, units);
    crate::compose::lemma_run_cfg(h, cfg, run, units, m);
    lemma_unit_took(h, cfg, run, units, m, y);
    let c = lemma_reaches(h, cfg, run, units, ls, m, j, dcid_of(d)->0);
    assert(route_spec(s.route, d) is Existing);
    lemma_led_here(h, cfg, run, units, ls, m, c, j, y);
    lemma_led_step(h, cfg, run, units, m);
    let a = w.ls[j].acts;
    let i = lemma_first_there(h, cfg, s, c, w.ls[j], led_of(run, units, m + 1).0.ls[j], l, y, b, from);
    lemma_amps_upto(h, cfg, run, units, m);
    lemma_paths_there(h, cfg, run, units, m);
    lemma_let_in(h, s, w, c, i, from);
    lemma_now_its(h, cfg, run, units, m, c, j, y);
    i
}

#[verifier::spinoff_prover]
proof fn lemma_first_there(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, c: ConnId, l0: Life, l1: Life, l: Life, y: int, b: Seq<Act>, from: Addr) -> (i: int)
    requires
        led_here(h, cfg, s, c, l0, l1, l, y),
        until_tick(l, tick_of(h, y)) == Some(b),
        opened_from(h, b, from),
    ensures
        0 <= i < l0.acts.len(),
        l0.acts[i] matches Act::Opened { at, .. } && at < y && ev_peer(h[at]) == from,
{
    let a = l0.acts;
    let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at: x, .. } && ev_peer(h[x]) == from);
    assert(b[i] is Opened);
    let e = at_read(h, l, y);
    reveal(led_here);
    assert(e[i] == b[i]);
    assert(e == a.take(e.len() as int));
    assert(takes(a[i], a[i]->Opened_at));
    i
}

/// Such a datagram is the life's by view `k`.
#[verifier::spinoff_prover]
proof fn lemma_counted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, k: int, y: int) -> (i: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        born_all(h, ls),
        0 <= k <= units.len(),
        0 <= y < run[k].hist.len(),
        y < h.len(),
        h[y] is Recv,
        until_tick(ls[j], tick_of(h, y)) matches Some(b) && opened_from(h, b, ev_peer(h[y])),
        dcid_of(ev_data(h[y])) matches Some(c) && names(h, cfg, ls[j], y, c),
        !poor_turn(h, y),
    ensures
        led_of(run, units, k).0.owner.contains_key(y),
        led_of(run, units, k).0.owner[y] == j,
        j < led_of(run, units, k).0.ls.len(),
        0 <= i < led_of(run, units, k).0.ls[j].acts.len(),
        led_of(run, units, k).0.ls[j].acts[i] matches Act::Opened { at, .. } && at < y && ev_peer(h[at]) == ev_peer(h[y]),
{
    hide(one_clock);
    hide(dcid_of);
    hide(ticks_ok);
    hide(server_ok_run);
    hide(run_ok);
    hide(names);
    hide(opened_from);
    hide(poor_turn);
    hide(dispatch_ok);
    hide(route_spec);
    hide(drops_known);
    lemma_born(h, ls, j);
    lemma_no_first(h, ls[j], y);
    let m = lemma_added(h, cfg, run, units, y);
    assert(run[m].hist.is_prefix_of(h));
    if units[m] is Dropped {
        lemma_not_dropped(h, cfg, run, units, ls, m, y);
    }
    let i = lemma_taken_in(h, cfg, run, units, ls, j, m, y);
    if k <= m {
        crate::named::lemma_later(h, cfg, run, units, k, m);
    }
    lemma_stays_its(h, cfg, run, units, m + 1, k, y);
    crate::named::lemma_later(h, cfg, run, units, m, k);
    let (w, w2) = (led_of(run, units, m).0, led_of(run, units, k).0);
    assert(life_grows(w.ls[j], w2.ls[j]) && j < w2.ls.len()) by {
        reveal(crate::named::later);
    }
    assert(w2.ls[j].acts[i] == w.ls[j].acts[i]);
    i
}

/// No datagram comes before the first clock read of a life.
#[verifier::spinoff_prover]
proof fn lemma_no_first(h: Seq<Ev>, l: Life, y: int)
    requires
        ticks_ok(h, l),
        0 <= y,
        until_tick(l, tick_of(h, y)) is Some,
    ensures
        1 <= y,
{
    let t = tick_of(h, y);
    lemma_tick_le(h, y);
    let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: t });
    assert(l.acts[i] == (Act::Tick { at: t }));
}

#[verifier::spinoff_prover]
proof fn lemma_not_dropped(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, y: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        born_all(h, ls),
        0 <= m < units.len(),
        run[m].hist.is_prefix_of(h),
        y == run[m].hist.len(),
        y < h.len(),
        h[y] is Recv,
        units[m] is Dropped,
        took(run[m], units[m], run[m + 1], ev_data(h[y]), ev_peer(h[y]), ev_now(h[y])),
        !poor_turn(h, y),
    ensures
        false,
{
    hide(one_clock);
    hide(dcid_of);
    hide(ticks_ok);
    hide(life_grows);
    hide(server_ok_run);
    hide(run_ok);
    hide(poor_turn);
    hide(unlucky);
    assert forall|i: int| 0 <= i < ls.len() implies ticks_ok(h, #[trigger] ls[i]) by {
        lemma_born(h, ls, i);
    }
    let r = crate::unlucky::lemma_dropped_unlucky(h, cfg, run, units, ls, m, y);
    lemma_poor(h, cfg, run, units, ls, r, y);
}

#[verifier::spinoff_prover]
proof fn lemma_poor(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, r: int, y: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        born_all(h, ls),
        tick_of(h, y) < r < y,
        0 <= y,
        unlucky(h, ls, r),
    ensures
        poor_turn(h, y),
{
    hide(one_clock);
    hide(server_ok_run);
    hide(run_ok);
    lemma_all_first_heard(h, cfg, run, units, ls);
    lemma_tick_le(h, y);
    lemma_tick_le(h, r);
    let bytes = h[r]->Rand_bytes;
    let (p, q) = (crate::io::first_of(bytes), crate::io::second_of(bytes));
    if few_fresh(h, ls, r, p) {
        lemma_few_there(h, cfg, ls, r, p);
    } else if few_fresh(h, ls, r, q) {
        lemma_few_there(h, cfg, ls, r, q);
    }
}

// =====================================================================================================================
// One datagram
// =====================================================================================================================

/// What the clause counts of each event before `h[n]` is the life's, since `h[f]`.
pub open spec fn all_its(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Map<int, int>, j: int, f: int, n: int, from: Addr) -> bool {
    forall|y: int| 0 <= y < n && (#[trigger] h[y]) is Recv && ev_peer(h[y]) == from && counts_here(h, cfg, l, a, y) ==> f <= y && o.contains_key(y) && o[y] == j
}

/// So the clause counts no more than that.
#[verifier::spinoff_prover]
proof fn lemma_sum_since(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Map<int, int>, j: int, f: int, n: int, from: Addr)
    requires
        0 <= f,
        0 <= n <= h.len(),
        all_its(h, cfg, l, a, o, j, f, n, from),
    ensures
        bytes_since(h, cfg, l, a, n as nat, from) <= sum_from(h, o, j, f, n, from),
    decreases n,
{
    hide(counts_here);
    if n > 0 {
        assert(h[n - 1] is Recv ==> h[n - 1]->Recv_from == ev_peer(h[n - 1]));
        lemma_sum_since(h, cfg, l, a, o, j, f, n - 1, from);
        if n <= f {
            assert(!(h[n - 1] is Recv && ev_peer(h[n - 1]) == from && counts_here(h, cfg, l, a, n - 1)));
        }
    }
}

/// Events that are no datagrams received count for nothing.
proof fn lemma_since_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, at: int, from: Addr)
    requires
        0 <= n <= at <= h.len(),
        forall|y: int| n <= y < at ==> !((#[trigger] h[y]) is Recv),
    ensures
        bytes_since(h, cfg, l, a, at as nat, from) == bytes_since(h, cfg, l, a, n as nat, from),
    decreases at - n,
{
    if n < at {
        lemma_since_still(h, cfg, l, a, n, at - 1, from);
        assert(!(h[at - 1] is Recv));
    }
}

/// The unit's datagram, from the connection `q`, whose paths count so.
#[verifier::spinoff_prover]
proof fn lemma_one_sized(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Map<int, int>, j: int, n: int, q: SpecQuicServer, q2: SpecQuicServer,
    m: Map<PathId, Addr>, now: u64, p: PathId, at: int)
    requires
        room_told(h, o, j, n, a, q, m),
        transmit_step(q, now, q2, Some(p), ev_data(h[at])),
        0 <= n <= at < h.len(),
        ev_peer(h[at]) == m[p],
        forall|y: int| n <= y < at ==> !((#[trigger] h[y]) is Recv),
        forall|f: int| 0 <= f <= n && (forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { at: x, .. } ==> ev_peer(h[x]) == m[p] ==> f <= x))
            ==> #[trigger] all_its(h, cfg, l, a, o, j, f, n, m[p]),
    ensures
        sized(h, cfg, l, a, at, last_dgram(q2).packets),
{
    let dg = last_dgram(q2);
    reveal(sized);
    crate::sent_known::lemma_step_len(q, now, q2, p, ev_data(h[at]));
    if carries_path_frame(dg) && ev_data(h[at]).len() < 1200 {
        quictls::polled::lemma_step_sized(q, now, q2, p, ev_data(h[at]));
        reveal(room_told);
        let t = tr(q.h3s.conn.paths.paths, p);
        assert(has_room_at(h, o, j, n, a, q, m, p));
        let f = choose|f: int| #[trigger] path_room(h, o, j, n, a, t, m[p], kept_on(q, p), f);
        assert(all_its(h, cfg, l, a, o, j, f, n, m[p]));
        lemma_sum_since(h, cfg, l, a, o, j, f, n, m[p]);
        lemma_since_still(h, cfg, l, a, n, at, m[p]);
        assert(!full_fits(h, cfg, l, a, at as nat, m[p]));
    } else {
        assert forall|i: int, k: int| #![trigger dg.packets[i].frames[k]]
            0 <= i < dg.packets.len() && 0 <= k < dg.packets[i].frames.len() && (dg.packets[i].frames[k] is PathChallenge || dg.packets[i].frames[k]
                is PathResponse) implies carries_path_frame(dg) by {
        }
    }
}

/// One event that the clause counts.
#[verifier::spinoff_prover]
proof fn lemma_one_its(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, k: int, a: Seq<Act>, f: int, from: Addr, y: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        born_all(h, ls),
        0 <= k <= units.len(),
        run[k].hist.len() <= h.len(),
        j < led_of(run, units, k).0.ls.len(),
        led_of(run, units, k).0.ls[j].acts.is_prefix_of(a),
        acts_owned(h, led_of(run, units, k).0.owner, j, run[k].hist.len() as int, a),
        forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { at: x, .. } ==> ev_peer(h[x]) == from ==> f <= x),
        0 <= y < run[k].hist.len(),
        h[y] is Recv && ev_peer(h[y]) == from && counts_here(h, cfg, ls[j], a, y),
    ensures
        f <= y && led_of(run, units, k).0.owner.contains_key(y) && led_of(run, units, k).0.owner[y] == j,
{
    hide(one_clock);
    hide(dcid_of);
    hide(ticks_ok);
    hide(life_grows);
    hide(server_ok_run);
    hide(run_ok);
    hide(names);
    hide(poor_turn);
    hide(until_tick);
    hide(opened_from);
    if opened_of(a, y) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at: x, .. } && x == y);
        assert(a[i] is Opened);
    } else {
        let i = lemma_counted(h, cfg, run, units, ls, j, k, y);
        assert(a[i] == led_of(run, units, k).0.ls[j].acts[i]);
    }
}

/// What the clause counts of the events that view `k` has.
#[verifier::spinoff_prover]
proof fn lemma_all_its(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, k: int, a: Seq<Act>, f: int, from: Addr)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        born_all(h, ls),
        0 <= k <= units.len(),
        run[k].hist.len() <= h.len(),
        j < led_of(run, units, k).0.ls.len(),
        led_of(run, units, k).0.ls[j].acts.is_prefix_of(a),
        acts_owned(h, led_of(run, units, k).0.owner, j, run[k].hist.len() as int, a),
        forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { at: x, .. } ==> ev_peer(h[x]) == from ==> f <= x),
    ensures
        all_its(h, cfg, ls[j], a, led_of(run, units, k).0.owner, j, f, run[k].hist.len() as int, from),
{
    hide(one_clock);
    hide(dcid_of);
    hide(ticks_ok);
    hide(life_grows);
    hide(server_ok_run);
    hide(run_ok);
    hide(counts_here);
    let (w, n, l) = (led_of(run, units, k).0, run[k].hist.len() as int, ls[j]);
    assert forall|y: int| 0 <= y < n && (#[trigger] h[y]) is Recv && ev_peer(h[y]) == from && counts_here(h, cfg, l, a, y) implies f <= y && w.owner.contains_key(y)
        && w.owner[y] == j by {
        lemma_one_its(h, cfg, run, units, ls, j, k, a, f, from, y);
    }
}

/// The room of the slot `s` that unit `k` sends for, before its datagram `i`: after the acts `a` of life `j`, from the view with `n0` events.
#[verifier::opaque]
spec fn room_there(h: Seq<Ev>, w: World, j: int, n0: int, s: SpecSlot, a: Seq<Act>, o: SpecQuicServer, at: int) -> bool {
    &&& room_told(h, w.owner, j, n0, a, o, s.addrs)
    &&& acts_owned(h, w.owner, j, n0, a)
    &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
    &&& 0 <= n0 <= at < h.len()
    &&& forall|y: int| n0 <= y < at ==> !((#[trigger] h[y]) is Recv)
}

#[verifier::spinoff_prover]
proof fn lemma_room_there(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, w: World, j: int, a: Seq<Act>, i: int)
    requires
        sent_ok(old, c, now, new),
        old.hist.len() <= new.hist.len(),
        new.hist.is_prefix_of(h),
        w.who.contains_key(c) && w.who[c] == j && 0 <= j < w.ls.len(),
        slot_room(h, old, w, c),
        old.slots[c].q.h3s.conn.rs is Some,
        addrs_apart(old.slots[c].addrs),
        0 <= i < new.hist.len() - old.hist.len(),
        a == w.ls[j].acts + chain_acts(old, c, now, new).take(i),
    ensures
        room_there(h, w, j, old.hist.len() as int, old.slots[c], a, chain_of(old, c, now, new).0[i], old.hist.len() + i),
{
    hide(sent_ok);
    hide(room_told);
    let (n0, s) = (old.hist.len() as int, old.slots[c]);
    let at = n0 + i;
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    let gs = crate::sealed::unit_gens(old, c, now, new);
    let m = new.hist.len() - n0;
    lemma_chain_acts_at(old, c, now, new, chain, paths, i);
    lemma_room_chain(h, w.owner, j, n0, new.hist, s, now, paths, chain, m, w.ls[j].acts, gs, i);
    assert forall|y: int| n0 <= y < at implies !((#[trigger] h[y]) is Recv) by {
        assert(sent_at(new.hist, n0, s, now, paths, chain, y - n0));
        assert(new.hist[y] == h[y]);
    }
    assert(acts_owned(h, w.owner, j, n0, a)) by {
        reveal(room_told);
    }
    assert(a.take(w.ls[j].acts.len() as int) =~= w.ls[j].acts);
    reveal(room_there);
}

/// What the run says of the slot at view `k`.
#[verifier::spinoff_prover]
proof fn lemma_slot_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        slot_room(h, run[k], led_of(run, units, k).0, c),
        run[k].slots[c].q.h3s.conn.rs is Some,
        addrs_apart(run[k].slots[c].addrs),
{
    hide(slot_room);
    hide(server_ok_run);
    hide(run_ok);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_room_upto(h, cfg, run, units, k);
    lemma_amps_upto(h, cfg, run, units, k);
    assert(slot_room(h, s, w, c)) by {
        reveal(rooms_told);
    }
    assert(s.slots[c].q.h3s.conn.rs is Some && addrs_apart(s.slots[c].addrs)) by {
        reveal(amps_told);
        assert(slot_amp(h, s, w, c));
        reveal(amp_told);
    }
}

/// Datagram `n` of life `j`.
#[verifier::spinoff_prover]
proof fn lemma_life_sized(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        born_all(h, ls),
        0 <= n < ls[j].acts.len(),
        ls[j].acts[n] is Sent,
    ensures
        sized(h, cfg, ls[j], ls[j].acts.take(n), ls[j].acts[n]->Sent_at, ls[j].acts[n]->Sent_ps),
{
    hide(one_clock);
    hide(acts_owned);
    hide(server_ok_run);
    hide(run_ok);
    hide(sent_ok);
    hide(slot_room);
    let l = ls[j];
    let (k, i) = lemma_sent_in(h, cfg, run, units, ls, j, n);
    let (s, o, q, p) = lemma_stood_at(h, cfg, run, units, ls, j, n, k, i);
    let (c, now) = (units[k]->Transmit_slot, units[k]->Transmit_now);
    let (old, new, w) = (run[k], run[k + 1], led_of(run, units, k).0);
    let (a, at, n0) = (l.acts.take(n), l.acts[n]->Sent_at, old.hist.len() as int);
    assert(w.who.contains_key(c) && w.who[c] == j && 0 <= j < w.ls.len() && units[k] is Transmit && 0 <= k < units.len() && 0 <= i < new.hist.len() - n0 && a
        == w.ls[j].acts + chain_acts(old, c, now, new).take(i) && l.acts[n] == chain_acts(old, c, now, new)[i]) by {
        reveal(sent_in);
    }
    lemma_transmits(h, cfg, run, units, k);
    lemma_slot_there(h, cfg, run, units, k, c);
    lemma_room_there(h, old, c, now, new, w, j, a, i);
    assert(at == n0 + i);
    lemma_dgram_sized(h, cfg, run, units, ls, j, n, k, s, o, q, p);
}

proof fn lemma_transmits(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Transmit,
    ensures
        sent_ok(run[k], units[k]->Transmit_slot, units[k]->Transmit_now, run[k + 1]),
        run[k].hist.len() <= h.len(),
        run[k + 1].hist.is_prefix_of(h),
{
    hide(sent_ok);
    lemma_prefix(h, cfg, run, units, k);
    lemma_prefix(h, cfg, run, units, k + 1);
    assert(unit_ok(run[k], units[k], run[k + 1]));
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_sized(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int, k: int, s: SpecSlot, o: SpecQuicServer,
    q: SpecQuicServer, p: PathId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        born_all(h, ls),
        0 <= n < ls[j].acts.len(),
        ls[j].acts[n] is Sent,
        0 <= k < units.len(),
        run[k].hist.len() <= h.len(),
        stood(h, cfg, ls[j], n, s, o, q, p),
        room_there(h, led_of(run, units, k).0, j, run[k].hist.len() as int, s, ls[j].acts.take(n), o, ls[j].acts[n]->Sent_at),
    ensures
        sized(h, cfg, ls[j], ls[j].acts.take(n), ls[j].acts[n]->Sent_at, ls[j].acts[n]->Sent_ps),
{
    hide(one_clock);
    hide(acts_owned);
    hide(server_ok_run);
    hide(run_ok);
    hide(all_its);
    let (l, w, n0) = (ls[j], led_of(run, units, k).0, run[k].hist.len() as int);
    let (a, at) = (l.acts.take(n), l.acts[n]->Sent_at);
    let to = s.addrs[p];
    reveal(room_there);
    assert forall|f: int| 0 <= f <= n0 && (forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { at: x, .. } ==> ev_peer(h[x]) == to ==> f <= x)) implies
        #[trigger] all_its(h, cfg, l, a, w.owner, j, f, n0, to) by {
        lemma_all_its(h, cfg, run, units, ls, j, k, a, f, to);
    }
    assert(transmit_step(o, ev_now(h[at]), q, Some(p), ev_data(h[at])) && ev_peer(h[at]) == to && last_dgram(q).packets == l.acts[n]->Sent_ps) by {
        reveal(stood);
    }
    lemma_one_sized(h, cfg, l, a, w.owner, j, n0, o, q, s.addrs, ev_now(h[at]), p, at);
}

/// The unit's first `i` acts are those of its first `i` datagrams.
#[verifier::spinoff_prover]
proof fn lemma_chain_acts_at(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        chain_acts(old, c, now, new).take(i) == sent_acts(old.hist.len() as int, old.slots[c].q, chain[i], i, crate::sealed::unit_gens(old, c, now, new)),
{
    let (n, k) = (old.hist.len() as int, new.hist.len() - old.hist.len());
    let s = old.slots[c];
    let gs = crate::sealed::unit_gens(old, c, now, new);
    let ys = sent_acts(n, s.q, chain[i], i, gs);
    crate::outs::lemma_chain_log(new.hist, n, s, now, paths, chain, k, i);
    assert forall|m: int| 0 <= m < i implies chain_acts(old, c, now, new)[m] == #[trigger] ys[m] by {
        crate::sealed::lemma_chain_dgram(old, c, now, new, chain, paths, m);
        crate::outs::lemma_chain_log(new.hist, n, s, now, paths, chain, k, m + 1);
        crate::sealed::lemma_chain_kept(new.hist, n, s, now, paths, chain, k, m + 1, i);
        let (x, y) = (chain[m + 1].h3s.conn.v_out_log(), chain[i].h3s.conn.v_out_log());
        assert(x[x.len() - 1] == y.take(x.len() as int)[x.len() - 1]);
    }
    assert(chain_acts(old, c, now, new).take(i) =~= ys);
}

#[verifier::spinoff_prover]
proof fn lemma_all_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ls),
    ensures
        born_all(h, ls),
{
    hide(ticks_ok);
    hide(server_ok_run);
    hide(run_ok);
    reveal(born_all);
    assert(crate::outs::lives_told(h, cfg, ls)) by {
        reveal(run_told);
    }
    assert forall|i: int| 0 <= i < ls.len() implies ticks_ok(h, #[trigger] ls[i]) && h[born(ls[i])] is Recv by {
        assert(ticks_ok(h, ls[i]) && crate::heard::acts_heard(h, cfg, ls[i])) by {
            reveal(crate::outs::lives_told);
        }
        lemma_born_recv(h, cfg, ls[i]);
    }
}

/// Every datagram of a life has its size.
#[verifier::spinoff_prover]
pub proof fn lemma_dgrams_sized(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        dgrams_sized(h, cfg, ls[j]),
{
    hide(one_clock);
    hide(acts_owned);
    hide(server_ok_run);
    hide(run_ok);
    reveal(dgrams_sized);
    lemma_all_born(h, cfg, run, units, ls);
    assert forall|n: int| 0 <= n < ls[j].acts.len() implies ((#[trigger] ls[j].acts[n]) matches Act::Sent { at, ps, .. } ==> sized(h, cfg, ls[j], ls[j].acts.take(n), at, ps)) by {
        if ls[j].acts[n] is Sent {
            lemma_life_sized(h, cfg, run, units, ls, j, n);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_born_recv(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        ticks_ok(h, l),
        crate::heard::acts_heard(h, cfg, l),
    ensures
        h[born(l)] is Recv,
{
    reveal(crate::heard::acts_heard);
    assert(l.acts[0] is Opened || l.acts[0] is Refused);
}

// =====================================================================================================================
// With loss recovery's acts
// =====================================================================================================================

/// An act that opened one of the datagrams.
#[verifier::spinoff_prover]
proof fn lemma_opened_blind(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
    ensures
        forall|y: int| #[trigger] opened_of(b, y) ==> opened_of(a, y),
        forall|x: Addr| #[trigger] opened_from(h, b, x) ==> opened_from(h, a, x),
{
    assert forall|y: int| #[trigger] opened_of(b, y) implies opened_of(a, y) by {
        let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at: x, .. } && x == y);
        let n = lemma_act_in(b, a, i);
        assert(a[n] is Opened);
    }
    assert forall|x: Addr| #[trigger] opened_from(h, b, x) implies opened_from(h, a, x) by {
        let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at, .. } && ev_peer(h[at]) == x);
        let n = lemma_act_in(b, a, i);
        assert(a[n] is Opened);
    }
}

/// What counts by the whole life does by the one without them.
#[verifier::spinoff_prover]
proof fn lemma_counts_blind(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, y: int)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        strip(a) == strip(b),
        counts_here(h, cfg, m, b, y),
    ensures
        counts_here(h, cfg, l, a, y),
{
    lemma_opened_blind(h, a, b);
    if !opened_of(b, y) {
        crate::blind::lemma_until_value(h, l, m, tick_of(h, y));
        lemma_opened_blind(h, until_tick(l, tick_of(h, y))->0, until_tick(m, tick_of(h, y))->0);
        crate::blind::lemma_blind_named(h, cfg, l, m, y, dcid_of(ev_data(h[y]))->0);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_since_blind(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, n: nat, from: Addr)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        strip(a) == strip(b),
    ensures
        bytes_since(h, cfg, m, b, n, from) <= bytes_since(h, cfg, l, a, n, from),
    decreases n,
{
    hide(counts_here);
    if 0 < n <= h.len() {
        lemma_since_blind(h, cfg, l, m, a, b, (n - 1) as nat, from);
        if counts_here(h, cfg, m, b, n - 1) {
            lemma_counts_blind(h, cfg, l, m, a, b, n - 1);
        }
    }
}

/// The same of the whole life.
#[verifier::spinoff_prover]
pub proof fn lemma_sized_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        dgrams_sized(h, cfg, l),
    ensures
        dgrams_sized(h, cfg, m),
{
    reveal(dgrams_sized);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, .. } ==> sized(h, cfg, m, m.acts.take(i), at, ps)) by {
        if let Act::Sent { at, ps, .. } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            let (a, b, to) = (l.acts.take(n), m.acts.take(i), ev_peer(h[at]));
            reveal(sized);
            lemma_since_blind(h, cfg, l, m, a, b, at as nat, to);
            crate::blind::lemma_blind_to(h, a, to);
            crate::blind::lemma_blind_to(h, b, to);
        }
    }
}

} // verus!
