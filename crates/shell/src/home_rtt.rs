//! The round trip over a run (`lemma_home_rtt`): at every view, what the whole acts of a life give (`master::rtt`) is what its connection's
//! loss recovery has, as long as every datagram that came for the life came from one address and none brought a PATH_RESPONSE.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::acked_run::lemma_acks_count;
use crate::exact::*;
use crate::fated::*;
use crate::heard::*;
use crate::came::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::outs::*;
use crate::wrote::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_log::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::judged::{agrees, all_judged, sent_by};
use crate::judged_run::*;
use crate::master::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::{acks, lemma_nameds_on, nameds};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, lemma_grew_trans, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_told::*;
use quic::datagram::{PathId, SpecOutPacket, SpecPlain};
use quic::codes::KEY_UPDATE_ERROR;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, got_from, got_ok, may_follow, may_take};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::{born_by, log_by};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, lemma_answered_at, ran_ok, tls_fold};
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::*;
use quictls::glue::TlsCall;

#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at;
use quic::route::{CidUpdate, ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::stashed;
use quic::h3s_event::AppEvent;
use quic::h3_server_api::SendError;
use quic::api_spec::conn_view::SpecConn;

verus! {

/// Life `j` stayed at `x`: each datagram that came for it is from there, and it opened no PATH_RESPONSE.
#[verifier::opaque]
pub open spec fn stayed(h: Seq<Ev>, w: World, j: int, x: Addr) -> bool {
    &&& homebody(h, w.ls[j].acts, x)
    &&& forall|at: int| #[trigger] w.owner.contains_key(at) && w.owner[at] == j && h[at] is Recv ==> ev_peer(h[at]) == x
}

/// `ls` are the lives `w` has, later.
pub open spec fn tps_as(w: World, ls: Seq<Life>) -> bool {
    w.ls.len() <= ls.len() && forall|j: int| 0 <= j < w.ls.len() ==> (#[trigger] w.ls[j]).tp == ls[j].tp
}

/// At a view: the slot of a life that stayed, its connection open, has its acts' round trip; `ls` are the lives at the end.
#[verifier::opaque]
pub open spec fn home_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, s: SpecServer, w: World, fs: Seq<Seq<Act>>, x: Addr) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open && stayed(h, w, w.who[c], x) ==> home_slot(
        h,
        cfg,
        ls[w.who[c]],
        s.slots[c],
        fs[w.who[c]],
        s.last_now,
        x,
    )
}

/// It stayed before, too.
#[verifier::spinoff_prover]
pub proof fn lemma_stayed_back(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, x: Addr)
    requires
        world_ok(old, w),
        grows(w.ls, w2.ls),
        acts_as(w2, acts_next(old, u, new, w)),
        0 <= j < w.ls.len(),
        stayed(h, w2, j, x),
    ensures
        stayed(h, w, j, x),
{
    reveal(stayed);
    assert(life_grows(w.ls[j], w2.ls[j]));
    lemma_home_take(h, w.ls[j].acts, w2.ls[j].acts, x);
    assert forall|at: int| #[trigger] w.owner.contains_key(at) && w.owner[at] == j && h[at] is Recv implies ev_peer(h[at]) == x by {
        reveal(acts_next);
        assert(0 <= at < old.hist.len());
        assert(w2.owner.contains_key(at) && w2.owner[at] == j);
    }
}

/// What `whole_next` puts into the life of an open slot.
pub proof fn lemma_next_woven(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = w2.who[c];
            let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            whole_next(old, u, new, w, w2, fs)[j] == woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, w2.ls[j].acts.skip(n))
        }),
{
    lemma_leads(old, u, new, w, w2, h, c);
    reveal(whole_next);
}

/// Where TLS's draw is, in the whole history.
pub proof fn lemma_drew_in(h: Seq<Ev>, old: SpecServer, u: Unit, rnd: SpecRand)
    requires
        old.hist.is_prefix_of(h),
        old.hist.len() > 0 && old.hist[0] is Start,
        unit_turn(old, u),
        u is Datagram && u->Datagram_rnd == rnd || u is Pump && u->Pump_rnd == rnd,
    ensures
        tls_rand(h, draw_ix(old.hist)) == rnd.tls,
{
    let at = choose|at: (int, int)| #[trigger] drew_at(old.hist, u, at);
    lemma_drew_tls(old.hist, u, at, rnd);
    lemma_turn_at(old.hist, u, at);
    lemma_draw_ix(old.hist, at.0);
    assert(old.hist[at.0] == h[at.0]);
}

/// A slot that stayed leads the life it led.
pub proof fn lemma_same_who(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
    ensures
        w2.who[c] == w.who[c],
        0 <= w.who[c] < w.ls.len() <= w2.ls.len(),
        w.ls[w.who[c]].acts.len() <= w2.ls[w.who[c]].acts.len(),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.hist.is_prefix_of(h) && new.hist.is_prefix_of(h) && old.hist.is_prefix_of(new.hist),
        conn_rec(old.hist, w.ls[w.who[c]].acts, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now),
{
    reveal(unit_at);
    assert(life_grows(w.ls[w.who[c]], w2.ls[w.who[c]]));
    assert(new.slots.dom().contains(c));
    assert(old.slots.dom().contains(c));
    let (e, f) = (old.hist, new.hist);
    assert(h.take(e.len() as int) =~= f.take(e.len() as int));
}

/// All that `lemma_heard_slot` needs that does not depend on which unit heard.
#[verifier::spinoff_prover]
proof fn lemma_heard_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId,
    x: Addr, at: int, d: Option<Seq<u8>>, rt: Seq<u8>)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        tps_as(w2, ls) && w.ls.len() <= w2.ls.len(),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.ls[w.who[c]].tp == w.ls[w.who[c]].tp,
        homebody(h, w2.ls[w.who[c]].acts, x),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(u is Transmit),
        home_slot(h, cfg, ls[w.who[c]], old.slots[c], fs[w.who[c]], old.last_now, x),
        went(old.slots[c].q, new.slots[c].q, old.last_now),
        lone(new.slots[c].q, 0),
        one_addr(new.slots[c].addrs, 0, x),
        rx_stepped(old.slots[c].q, new.slots[c].q, d, rt),
        tls_rand(h, draw_ix(old.hist)) == rt,
        w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int) == heard_more(
            w.ls[w.who[c]],
            old.slots[c].q.log,
            new.slots[c].q.log,
            at,
            draw_ix(old.hist),
        ),
    ensures
        home_slot(h, cfg, ls[w.who[c]], new.slots[c], whole_next(old, u, new, w, w2, fs)[w.who[c]], old.last_now, x),
{
    let j = w.who[c];
    let (a, l, m) = (fs[j], ls[j], w2.ls[j]);
    let xs = m.acts.skip(w.ls[j].acts.len() as int);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    assert(0 <= j < w2.ls.len() && w2.who[c] == j && w.ls[j].acts.len() <= m.acts.len()) by {
        lemma_same_who(h, old, u, new, w, w2, c);
    }
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c);
    lemma_whole_flights(h, w.ls, fs, j);
    lemma_unit_acts(h, old, u, new, w, w2, j);
    lemma_home_skip(h, m.acts, w.ls[j].acts.len() as int, x);
    assert(m.acts.take(w.ls[j].acts.len() as int) =~= w.ls[j].acts);
    assert(world_ok(old, w) && old.hist.is_prefix_of(h) && rec_at(p.h3s.conn, old.last_now)) by {
        reveal(unit_at);
        reveal(conn_rec);
        let (e, f) = (old.hist, new.hist);
        assert(h.take(e.len() as int) =~= f.take(e.len() as int));
    }
    lemma_before_unit(h, cfg, l, old, w, fs, c, x);
    lemma_heard_slot(h, cfg, l, old.slots[c], new.slots[c], a, xs, old.last_now, x, at, draw_ix(old.hist), w.ls[j].acts.len(), d, rt);
}

/// A slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_next_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        tps_as(w2, ls) && w.ls.len() <= w2.ls.len(),
        home_at(h, cfg, ls, old, w, fs, x),
        acts_as(w2, acts_next(old, u, new, w)),
        old.hist.len() > 0 && old.hist[0] is Start,
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, w2.who[c], x),
    ensures
        home_slot(h, cfg, ls[w2.who[c]], new.slots[c], whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.last_now, x),
{
    let j = w.who[c];
    let (a, s) = (fs[j], old.slots[c]);
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    lemma_stayed_back(h, old, u, new, w, w2, j, x);
    assert(home_slot(h, cfg, ls[j], s, a, old.last_now, x)) by {
        reveal(home_at);
    }
    assert(lone(s.q, 0) && one_addr(s.addrs, 0, x)) by {
        reveal(home_slot);
    }
    if hears(old, u, new, c) {
        lemma_hears_on(h, cfg, ls, old, u, new, w, w2, fs, c, x);
    } else {
        lemma_quiets_on(h, cfg, ls, old, u, new, w, w2, fs, c, x);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_quiets_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        unit_ok(old, u, new),
        world_ok(old, w),
        new.hist.is_prefix_of(h),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
        !hears(old, u, new, c),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        0 <= w.who[c] < w.ls.len(),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        home_slot(h, cfg, ls[w.who[c]], old.slots[c], fs[w.who[c]], old.last_now, x),
        lone(old.slots[c].q, 0) && one_addr(old.slots[c].addrs, 0, x),
    ensures
        home_slot(h, cfg, ls[w2.who[c]], new.slots[c], whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.last_now, x),
{
    let j = w.who[c];
    let (a, l) = (fs[j], ls[j]);
    let (s, n) = (old.slots[c], new.slots[c]);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_quiet_now(old, u, new);
    lemma_next_woven(h, old, u, new, w, w2, fs, c);
    lemma_more_quiet(old, u, new, w, w2, c);
    if u is Observe && u->e is Clock {
        assert(h[old.hist.len() as int] == new.hist[old.hist.len() as int]);
        lemma_tick_slot(h, cfg, l, s, a, old.hist.len() as int, old.last_now, x);
    } else {
        assert(ld_ok(n.q.h3s.conn.ld)) by {
            lemma_open_starts(h, old, u, new, w, w2, fs, c);
            reveal(starts_at);
        }
        lemma_unit_quiet(old, u, new, c);
        lemma_quiet_slot(h, cfg, l, s, n, a, xs, u is Transmit, old.last_now, x);
    }
}

/// Only the clock's reading moves the time.
proof fn lemma_quiet_now(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
    ensures
        if u is Observe && u->e is Clock {
            new.last_now == ev_now(u->e) && new.hist == old.hist.push(u->e) && new.slots == old.slots
        } else {
            new.last_now == old.last_now
        },
{
}

#[verifier::spinoff_prover]
proof fn lemma_hears_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        unit_ok(old, u, new),
        unit_turn(old, u),
        world_ok(old, w),
        old.hist.is_prefix_of(h),
        new.hist.is_prefix_of(h),
        seen_at(h, cfg, old, w, fs),
        tps_as(w2, ls) && w.ls.len() <= w2.ls.len(),
        hears(old, u, new, c),
        acts_as(w2, acts_next(old, u, new, w)),
        old.hist.len() > 0 && old.hist[0] is Start,
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, w2.who[c], x),
        conn_rec(old.hist, w.ls[w.who[c]].acts, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now),
        home_slot(h, cfg, ls[w.who[c]], old.slots[c], fs[w.who[c]], old.last_now, x),
        lone(old.slots[c].q, 0) && one_addr(old.slots[c].addrs, 0, x),
    ensures
        home_slot(h, cfg, ls[w2.who[c]], new.slots[c], whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.last_now, x),
{
    let j = w.who[c];
    let n = old.hist.len() as int;
    lemma_more_heard(old, u, new, w, w2, c);
    lemma_quiet_now(old, u, new);
    assert(homebody(h, w2.ls[j].acts, x)) by {
        reveal(stayed);
    }
    assert(old.slots[c].q.h3s.conn.rs is Some) by {
        reveal(conn_rec);
    }
    reveal(hears);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(from == x) by {
                reveal(stayed);
                reveal(acts_next);
                assert(new.hist[n] == h[n]);
                assert(w2.owner.contains_key(n) && w2.owner[n] == j);
            }
            lemma_drew_in(h, old, u, rnd);
            lemma_dgram_heard(old, c, d, from, now, rnd, new);
            lemma_heard_on(h, cfg, ls, old, u, new, w, w2, fs, c, x, n, Some(d), rnd.tls);
        },
        Unit::Pump { now, rnd } => {
            lemma_pumped_is(old, u, new);
            let (e, ev, prog) = pumped(old, u, new);
            lemma_drew_in(h, old, u, rnd);
            lemma_went_pump(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog);
            lemma_pump_rx(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog);
            lemma_heard_on(h, cfg, ls, old, u, new, w, w2, fs, c, x, stash_ix(old.hist, w.owner, j, old.slots[c].q), stashed(old.slots[c].q), rnd.tls);
        },
        _ => {},
    }
}

/// A slot made by the datagram.
#[verifier::spinoff_prover]
proof fn lemma_next_born(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        tps_as(w2, ls) && w.ls.len() <= w2.ls.len(),
        acts_as(w2, acts_next(old, u, new, w)),
        old.hist.len() > 0 && old.hist[0] is Start,
        !w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, w2.who[c], x),
    ensures
        home_slot(h, cfg, ls[w2.who[c]], new.slots[c], whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.last_now, x),
{
    let j = w2.who[c];
    let l = w2.ls[j];
    let n = old.hist.len() as int;
    let r = draw_ix(old.hist);
    let q = new.slots[c].q;
    assert(unit_ok(old, u, new) && unit_turn(old, u) && old.hist.is_prefix_of(h) && new.hist.is_prefix_of(h) && new.slots.contains_key(c)
        && !old.slots.contains_key(c) && j >= w.ls.len()) by {
        reveal(unit_at);
        let (e, f) = (old.hist, new.hist);
        assert(h.take(e.len() as int) =~= f.take(e.len() as int));
        assert(new.slots.dom().contains(c));
        assert(!old.slots.dom().contains(c));
    }
    lemma_quiet_now(old, u, new);
    let (d, now, rk, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let (from, rnd) = (u->Datagram_from, u->Datagram_rnd);
    lemma_born_is(old, u, new, w, c);
    assert(l.acts == log_acts(q.log, 1, q.log.len() as int, n, r, 0) && l.tp == q.tls.tp && w2.owner.contains_key(n) && w2.owner[n] == j);
    assert(from == x && homebody(h, l.acts, x)) by {
        reveal(stayed);
        assert(new.hist[n] == h[n]);
    }
    assert(ev_now(h[n]) == old.last_now) by {
        assert(new.hist[n] == h[n]);
    }
    lemma_drew_in(h, old, u, rnd);
    let o = quictls::qsg::rans::lemma_ran_accept(d, 0, now, rk, tp, q, ev);
    lemma_went_accept(d, 0, now, rk, tp, q, ev);
    lemma_accept_rx(d, 0, now, rk, tp, q, ev);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c);
    assert(l.acts.skip(0) =~= l.acts);
    lemma_born_slot(h, cfg, ls[j], new.slots[c], o, l.acts, old.last_now, x, n, r, d, rk.tls);
}

/// The slot that a datagram made, and its life.
#[verifier::spinoff_prover]
proof fn lemma_born_is(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
    ensures
        u is Datagram,
        ({
            let (d, from, now) = (u->Datagram_d, u->Datagram_from, u->Datagram_now);
            let v = acts_next(old, u, new, w);
            let n = old.hist.len() as int;
            &&& new.hist == old.hist.push(Ev::Recv { now, from, bytes: d })
            &&& one_addr(new.slots[c].addrs, 0, from)
            &&& new.slots[c].q.tls.cfg == old.cfg.chains
            &&& v == born_next(old, w, c, life_of(new.slots[c].q, d, n, draw_ix(old.hist)))
        }),
{
    reveal(acts_next);
    let (d, now, rk, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let (from, rnd) = (u->Datagram_from, u->Datagram_rnd);
    match route_spec(old.route, d) {
        SpecRoute::NewInitial => {
            assert(initial_ok(old, d, from, now, rnd, new));
            assert(accepted(old, d, from, now, rnd, new));
            assert(new.slots != old.slots);
            assert(new_slot(old, new) == c);
        },
        SpecRoute::Existing(e) => {},
        SpecRoute::Reset(e) => {},
        _ => {},
    }
}

/// One unit.
#[verifier::spinoff_prover]
proof fn lemma_home_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        tps_as(w2, ls) && w.ls.len() <= w2.ls.len(),
        home_at(h, cfg, ls, old, w, fs, x),
        acts_as(w2, acts_next(old, u, new, w)),
        old.hist.len() > 0 && old.hist[0] is Start,
    ensures
        home_at(h, cfg, ls, new, w2, whole_next(old, u, new, w, w2, fs), x),
{
    let gs = whole_next(old, u, new, w, w2, fs);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open && stayed(h, w2, w2.who[c], x) implies home_slot(
        h,
        cfg,
        ls[w2.who[c]],
        new.slots[c],
        gs[w2.who[c]],
        new.last_now,
        x,
    ) by {
        if w.who.contains_key(c) {
            lemma_next_on(h, cfg, ls, old, u, new, w, w2, fs, c, x);
        } else {
            lemma_next_born(h, cfg, ls, old, u, new, w, w2, fs, c, x);
        }
    }
    reveal(home_at);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// What the run says of view `k`.
pub proof fn lemma_seen_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].cfg == cfg,
    ensures
        seen_at(h, cfg, run[k], led_of(run, units, k).0, whole_of(run, units, k)),
        run[k].hist.len() > 0 && run[k].hist[0] is Start,
{
    hide(server_ok_run);
    lemma_judged_upto(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_led_heard(h, cfg, run, units, k);
    crate::numbers::lemma_rise_upto(h, cfg, run, units, k);
}

#[verifier::spinoff_prover]
pub proof fn lemma_home_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
    ensures
        run[k].cfg == cfg,
        home_at(h, cfg, ls, run[k], led_of(run, units, k).0, whole_of(run, units, k), x),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(run[0].cfg == cfg) by {
            reveal(server_ok_run);
        }
        reveal(home_at);
    } else {
        let i = k - 1;
        assert(grows(led_of(run, units, i).0.ls, led_of(run, units, k).0.ls)) by {
            lemma_led_step(h, cfg, run, units, i);
        }
        assert forall|j: int| 0 <= j < led_of(run, units, i).0.ls.len() implies (#[trigger] led_of(run, units, i).0.ls[j]).tp == ls[j].tp by {
            assert(life_grows(led_of(run, units, i).0.ls[j], led_of(run, units, k).0.ls[j]));
        }
        lemma_home_upto(h, cfg, ls, run, units, i, x);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_seen_at(h, cfg, run, units, i);
        let (old, u, new) = (run[i], units[i], run[k]);
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        assert(acts_as(w2, acts_next(old, u, new, w))) by {
            reveal(led_next);
        }
        lemma_home_next(h, cfg, ls, old, u, new, w, w2, whole_of(run, units, i), x);
        assert(new.cfg == old.cfg) by {
            assert(unit_ok(old, u, new)) by {
                reveal(unit_at);
            }
            lemma_cfg_kept(old, u, new);
        }
    }
}

/// At view `k`: slot `c`'s client is at `x`, its connection open. Its loss recovery's round trip is `master::rtt` of the life's whole acts, `x` is
/// their current path, and their time is the server's.
#[verifier::spinoff_prover]
pub proof fn lemma_home_rtt(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let (a, r) = (whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld);
            &&& 0 <= j < ls.len()
            &&& r.now_state().v.rtt[0] == rtt(h, cfg, ls[j], a, x)
            &&& current_path(h, cfg, ls[j], a) == x
            &&& time_of(h, a) == run[k].last_now
            &&& homed(r, 0) && one_addr(run[k].slots[c].addrs, 0, x)
        }),
{
    hide(server_ok_run);
    lemma_home_upto(h, cfg, ls, run, units, k, x);
    lemma_seen_at(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
    let j = w.who[c];
    assert(home_slot(h, cfg, ls[j], run[k].slots[c], fs[j], run[k].last_now, x)) by {
        reveal(home_at);
    }
    assert(strip(fs[j]) == strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    lemma_home_strip(h, fs[j], x);
    lemma_home_strip(h, w.ls[j].acts, x);
    assert(homebody(h, w.ls[j].acts, x)) by {
        reveal(stayed);
    }
    reveal(home_slot);
    reveal(sync);
    lemma_slot_zero();
    lemma_home_path(h, cfg, ls[j], fs[j], x);
}

proof fn lemma_cfg_kept(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
    ensures
        new.cfg == old.cfg,
{
}

} // verus!
