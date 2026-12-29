//! RFC 9000 §5.1.1 over the run: every connection ID an open connection short of one holds was drawn before the turn, or is a candidate
//! of the turn's first random pool (`lemma_ids_before`). A connection the turn's datagram opened is not yet short.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::draws::draws_once;
use crate::master::{was_drawn, Use};
use crate::theorem::*;

use quic::conn::{rand_cids, RAND_LEN};
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::drawn::draws_of;

verus! {

/// `x` is a range of pool `p` or one of its spares.
pub open spec fn from_pool(x: Seq<u8>, p: Seq<u8>) -> bool {
    exists|b: int| 0 <= b < n_cands() && #[trigger] cand(p, b) == x
}

/// `x` was drawn before the turn whose draw is `h[q]`, or is of that draw's first pool.
pub open spec fn old_or_now(h: Seq<Ev>, q: int, x: Seq<u8>) -> bool {
    was_drawn(h, q - 1, Use::Id, x) || from_pool(x, crate::io::first_of(h[q]->Rand_bytes))
}

#[verifier::opaque]
pub open spec fn all_old(h: Seq<Ev>, q: int, s: SpecQuicServer) -> bool {
    forall|x: Seq<u8>| #[trigger] draws_of(s).contains(x) ==> old_or_now(h, q, x)
}

/// The turn's datagram opened slot `c`, and its handshake is not complete while it is open.
#[verifier::opaque]
pub open spec fn born_now(run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int) -> bool {
    &&& exists|b: int| 0 <= b < m && #[trigger] units[b] is Datagram && run[b].hist.len() > q
    &&& run[m].slots[c].q.h3s.conn.v_phase_spec() is Open ==> !(run[m].slots[c].q.tls.hs.phase is Complete)
}

/// A turn has one draw: the one of a longer history, where this history has it.
proof fn lemma_one_draw(h: Seq<Ev>, n: int, a: int, q: int)
    requires
        0 <= n <= h.len(),
        turn_draw(h.take(n), a),
        turn_draw(h, q),
        q < n,
    ensures
        a == q,
{
    let g = h.take(n);
    assert(g[a] == h[a]);
    assert(g[q] == h[q]);
}

/// Two units of one turn do not both take the work's part of its draw.
proof fn lemma_one_work(run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, q: int)
    requires
        draws_once(run, units),
        0 <= i < j < units.len(),
        units[i] is Datagram || units[i] is Pump,
        units[j] is Datagram || units[j] is Pump,
        forall|a: (int, int)| #[trigger] drew_at(run[i].hist, units[i], a) ==> a == (q, 1int),
        forall|a: (int, int)| #[trigger] drew_at(run[j].hist, units[j], a) ==> a == (q, 1int),
    ensures
        false,
{
    let b = choose|b: int| crate::draws::taken(run, units, b);
    reveal(crate::draws::taken);
    let ks = choose|ks: Seq<(int, int)>| crate::draws::taken_by(run, units, ks, b);
    assert(crate::draws::draws(units[i]) && crate::draws::draws(units[j]));
    assert(drew_at(run[i].hist, units[i], ks[i]) && drew_at(run[j].hist, units[j], ks[j]));
    assert(rank(ks[i]) < rank(ks[j]));
}

/// The work's part that a unit takes, where its history has the turn's draw `h[q]`, is that draw's.
proof fn lemma_work_at(h: Seq<Ev>, g: Seq<Ev>, u: Unit, q: int)
    requires
        g == h.take(g.len() as int),
        q < g.len() <= h.len(),
        turn_draw(h, q),
        u is Datagram || u is Pump,
    ensures
        forall|a: (int, int)| #[trigger] drew_at(g, u, a) ==> a == (q, 1int) && work_free(g, q),
{
    assert forall|a: (int, int)| #[trigger] drew_at(g, u, a) implies a == (q, 1int) && work_free(g, q) by {
        match u {
            Unit::Datagram { rnd, .. } => {
                let (p, p2) = choose|p: Seq<u8>, p2: Seq<u8>| half_at(g, a.0, false, p) && #[trigger] rest_kept(p2, p) && rnd == crate::io::rand_of(p2);
                lemma_one_draw(h, g.len() as int, a.0, q);
            },
            Unit::Pump { rnd, .. } => {
                let (p, p2) = choose|p: Seq<u8>, p2: Seq<u8>| half_at(g, a.0, false, p) && #[trigger] drawn_pool(p2, p) && rnd == crate::io::rand_of(p2);
                lemma_one_draw(h, g.len() as int, a.0, q);
            },
            _ => {},
        }
    }
}

/// What a timer's step of this turn drew is of the turn's first pool.
proof fn lemma_timer_of_pool(h: Seq<Ev>, g: Seq<Ev>, u: Unit, q: int, x: Seq<u8>)
    requires
        g == h.take(g.len() as int),
        q < g.len() <= h.len(),
        turn_draw(h, q),
        u is Timer,
        exists|a: (int, int)| #[trigger] drew_at(g, u, a),
        rand_cids(u->Timer_rnd.conn).contains(x),
    ensures
        from_pool(x, crate::io::first_of(h[q]->Rand_bytes)),
{
    let conn = u->Timer_rnd.conn;
    let a = choose|a: (int, int)| #[trigger] drew_at(g, u, a);
    let again = a.1 == 2;
    let o = if again { RAND_LEN as int } else { 0 };
    let (p, p2) = choose|p: Seq<u8>, p2: Seq<u8>| half_at(g, a.0, true, p) && #[trigger] drawn_pool(p2, p) && conn == p2.subrange(o, o + RAND_LEN);
    lemma_one_draw(h, g.len() as int, a.0, q);
    assert(g[q] == h[q]);
    let j = choose|j: int| 0 <= j < rand_cids(conn).len() && rand_cids(conn)[j] == x;
    crate::drawn::lemma_timer_cid(p2, again, j);
    let r = if again { j + 4 } else { j };
    assert(cand(p2, r) == x);
    assert(spared(p, r, cand(p2, r)));
    let b = choose|b: int| (b == r || N_RANGES <= b < n_cands()) && #[trigger] cand(p, b) == x;
    assert(0 <= b < n_cands());
}

/// The unit that opened the slot: the turn's datagram, where the history before it has the turn's draw.
proof fn lemma_ids_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        1 <= m < run.len(),
        !run[m - 1].slots.contains_key(c),
        run[m].slots.contains_key(c),
        turn_draw(h, q),
        q < run[m].hist.len(),
    ensures
        born_now(run, units, m, c, q),
{
    hide(server_ok_run);
    let (old, u, new) = (run[m - 1], units[m - 1], run[m]);
    assert(unit_ok(old, u, new) && unit_turn(old, u));
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    quictls::qsg::born_unkeyed::lemma_born_incomplete(d, 0, now, r, tp, new.slots[c].q, ev);
    crate::taken::lemma_prefix(h, cfg, run, units, m - 1);
    crate::taken::lemma_prefix(h, cfg, run, units, m);
    assert(q < old.hist.len()) by {
        match u {
            Unit::Datagram { d: d2, from, now: n2, rnd } => {
                assert(crate::theorem::dispatch_ok(old, d2, from, n2, rnd, new));
                crate::master_proof::lemma_datagram_hist(old, d2, from, n2, rnd, new);
                if q >= old.hist.len() {
                    let base = old.hist.push(Ev::Recv { now: n2, from, bytes: d2 });
                    assert(new.hist[q] == h[q]);
                    if q == old.hist.len() && new.hist != base {
                        assert(new.hist.take(base.len() as int)[q] == base[q]);
                    }
                    assert(false);
                }
            },
            _ => {},
        }
    }
    reveal(born_now);
    assert(units[m - 1] is Datagram && run[m - 1].hist.len() > q);
}

/// At every view up to `k`, a slot's IDs are old or of the turn's pool, or the turn's datagram opened it.
#[verifier::spinoff_prover]
proof fn lemma_ids_inv(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < run.len(),
        run[m].slots.contains_key(c),
        turn_draw(h, q),
    ensures
        all_old(h, q, run[m].slots[c].q) || born_now(run, units, m, c, q),
    decreases m,
{
    hide(server_ok_run);
    crate::taken::lemma_prefix(h, cfg, run, units, m);
    if run[m].hist.len() <= q {
        lemma_ids_early(h, cfg, run, units, m, c, q);
    } else if m == 0 {
        assert(run[0].slots =~= Map::empty());
    } else if !run[m - 1].slots.contains_key(c) {
        lemma_ids_born(h, cfg, run, units, m, c, q);
    } else {
        lemma_ids_inv(h, cfg, run, units, m - 1, c, q);
        if born_now(run, units, m - 1, c, q) {
            lemma_born_stays(h, cfg, run, units, m, c, q);
        } else {
            lemma_old_stays(h, cfg, run, units, m, c, q);
        }
    }
}

/// Before the turn's draw.
proof fn lemma_ids_early(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < run.len(),
        run[m].slots.contains_key(c),
        turn_draw(h, q),
        run[m].hist.len() <= q,
    ensures
        all_old(h, q, run[m].slots[c].q),
{
    hide(server_ok_run);
    reveal(all_old);
    crate::taken::lemma_prefix(h, cfg, run, units, m);
    assert(h.take(run[m].hist.len() as int).is_prefix_of(h));
    crate::wrote::lemma_led_heard(h, cfg, run, units, m);
    let w = crate::exact::led_of(run, units, m).0;
    assert(w.who.dom() == run[m].slots.dom());
    assert(run[m].slots.dom().contains(c));
    assert(crate::turn_lives::leads(run, units, m, c, w.who[c]));
    assert forall|x: Seq<u8>| #[trigger] draws_of(run[m].slots[c].q).contains(x) implies old_or_now(h, q, x) by {
        crate::turn_lives::lemma_drawn_known(h, cfg, run, units, m, c, x);
        let (i, o) = choose|i: int, o: int| #[trigger] crate::master::drawn_at(h, run[m].hist.len() as int, Use::Id, x, i, o);
        // the clock read before the draw holds no random bytes
        assert(h[q - 1] is Clock);
        assert(i != q - 1);
        assert(crate::master::drawn_at(h, q - 1, Use::Id, x, i, o));
    }
}

/// A slot the turn's datagram opened takes no other part of the turn's draw but a timer's, and hears nothing.
#[verifier::spinoff_prover]
proof fn lemma_born_stays(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        1 <= m < run.len(),
        run[m - 1].slots.contains_key(c),
        run[m].slots.contains_key(c),
        turn_draw(h, q),
        born_now(run, units, m - 1, c, q),
    ensures
        born_now(run, units, m, c, q),
{
    hide(server_ok_run);
    reveal(born_now);
    let (old, u, new) = (run[m - 1], units[m - 1], run[m]);
    assert(unit_ok(old, u, new) && unit_turn(old, u));
    let b = choose|b: int| 0 <= b < m - 1 && #[trigger] units[b] is Datagram && run[b].hist.len() > q;
    crate::taken::lemma_prefix(h, cfg, run, units, b);
    crate::taken::lemma_prefix(h, cfg, run, units, m - 1);
    if u is Datagram || u is Pump {
        lemma_views_grow(h, cfg, run, units, b, m - 1);
        assert(unit_turn(run[b], units[b]));
        lemma_work_at(h, run[b].hist, units[b], q);
        lemma_work_at(h, old.hist, u, q);
        lemma_one_work(run, units, b, m - 1, q);
    }
    assert(!crate::home_unit::hears(old, u, new, c)) by {
        reveal(crate::home_unit::hears);
    }
    crate::drain_told::lemma_unit_as(old, u, new, c);
    if new.slots[c].q.h3s.conn.v_phase_spec() is Open {
        crate::home_unit::lemma_unit_quiet(old, u, new, c);
    }
    assert(0 <= b < m && units[b] is Datagram && run[b].hist.len() > q);
}

/// The histories of a run's views only grow.
proof fn lemma_views_grow(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= i <= j < run.len(),
    ensures
        run[i].hist.len() <= run[j].hist.len(),
    decreases j - i,
{
    if i < j {
        lemma_views_grow(h, cfg, run, units, i, j - 1);
        assert(run[j - 1].hist.len() <= run[(j - 1) + 1].hist.len()) by {
            assert(unit_ok(run[j - 1], units[j - 1], run[(j - 1) + 1]));
        }
    }
}

/// A unit keeps the IDs old or of the turn's pool: only a timer's issues, from that pool.
#[verifier::spinoff_prover]
proof fn lemma_old_stays(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        1 <= m < run.len(),
        run[m - 1].slots.contains_key(c),
        run[m].slots.contains_key(c),
        turn_draw(h, q),
        q < run[m].hist.len(),
        all_old(h, q, run[m - 1].slots[c].q),
    ensures
        all_old(h, q, run[m].slots[c].q),
{
    hide(server_ok_run);
    reveal(all_old);
    let (old, u, new) = (run[m - 1], units[m - 1], run[m]);
    assert(unit_ok(old, u, new) && unit_turn(old, u));
    crate::redue::lemma_unit_issued(old, u, new, c);
    crate::taken::lemma_prefix(h, cfg, run, units, m - 1);
    let (i0, i1) = (draws_of(old.slots[c].q), draws_of(new.slots[c].q));
    assert forall|x: Seq<u8>| #[trigger] i1.contains(x) implies old_or_now(h, q, x) by {
        let j = choose|j: int| 0 <= j < i1.len() && i1[j] == x;
        if j < i0.len() {
            assert(i0[j] == x);
            assert(i0.contains(x));
        } else {
            assert(u is Timer);
            assert(rand_cids(u->Timer_rnd.conn).contains(x));
            if old.hist.len() <= q {
                lemma_timer_late(h, cfg, run, units, m, c, q);
            }
            lemma_timer_of_pool(h, old.hist, u, q, x);
        }
    }
}

/// A timer's unit of the turn that `h[q]` draws for has that draw behind it.
proof fn lemma_timer_late(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int)
    requires
        run_ok(h, cfg, run, units),
        1 <= m < run.len(),
        turn_draw(h, q),
        units[m - 1] is Timer,
        q < run[m].hist.len(),
    ensures
        q < run[m - 1].hist.len(),
{
    let (old, u, new) = (run[m - 1], units[m - 1], run[m]);
    assert(unit_ok(old, u, new) && unit_turn(old, u));
    crate::taken::lemma_prefix(h, cfg, run, units, m);
    if q >= old.hist.len() {
        // a timer's unit logs nothing
        crate::taken::lemma_quiet_unit(old, u, new);
        assert(new.hist[q] == h[q]);
    }
}

/// RFC 9000 §5.1.1: an open connection short of an ID holds none but IDs drawn before the turn, or of the turn's first pool.
pub proof fn lemma_ids_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < run.len(),
        run[m].slots.contains_key(c),
        turn_draw(h, q),
        crate::redue::short(run[m].slots[c].q),
        crate::dropped::slot_sound(run[m].slots[c].q),
    ensures
        all_old(h, q, run[m].slots[c].q),
{
    hide(server_ok_run);
    lemma_ids_inv(h, cfg, run, units, m, c, q);
    assert(run[m].slots[c].q.tls.hs.phase is Complete) by {
        let s = run[m].slots[c].q;
        reveal(crate::dropped::slot_sound);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(s.h3s.conn, PacketKind::OneRtt);
        assert(s.h3s.conn.v_live(PacketKind::OneRtt));
        assert(quictls::api_spec::qs_view::qs_complete_ok(s));
    }
    reveal(born_now);
}

} // verus!
