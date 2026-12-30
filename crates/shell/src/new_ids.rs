//! RFC 9000 §5.1.1 over the run: every connection ID an open connection short of one holds was drawn before the turn, or is a candidate
//! of the turn's first random pool (`lemma_ids_before`). A connection the turn's datagram opened is not yet short.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::draws::draws_once;
use crate::master::{was_drawn, Use};
use crate::theorem::*;
use crate::exact::led_of;
use crate::heard::{norm, raw, told_by};
use crate::heard_step::slot_told;
use crate::lives::owns;
use crate::master::{id_draw_repeated, last_heard, life_grows, packets_opened, takes, tick_of, Act};
use quictls::api_spec::qs_acts::got_pkts;
use quictls::glue::TlsCall;

use quic::conn::{rand_cids, RAND_LEN};
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::{find_key, ConnId};
use quic::stateless::rfc_reset_token;
use quictls::api_spec::qs_step::timeout_step;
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
proof fn lemma_ids_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int, top: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        1 <= m < run.len(),
        !run[m - 1].slots.contains_key(c),
        run[m].slots.contains_key(c),
        m <= top < run.len(),
        turn_draw(run[top].hist, q),
        q < run[m].hist.len(),
    ensures
        born_now(run, units, m, c, q),
{
    hide(server_ok_run);
    crate::taken::lemma_prefix(h, cfg, run, units, top);
    lemma_views_grow(h, cfg, run, units, m, top);
    assert(run[top].hist[q] == h[q]);
    let g = run[top].hist;
    assert(g[q - 1] == h[q - 1]);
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
proof fn lemma_ids_inv(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int, top: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < run.len(),
        run[m].slots.contains_key(c),
        m <= top < run.len(),
        turn_draw(run[top].hist, q),
    ensures
        all_old(h, q, run[m].slots[c].q) || born_now(run, units, m, c, q),
    decreases m,
{
    hide(server_ok_run);
    crate::taken::lemma_prefix(h, cfg, run, units, m);
    if run[m].hist.len() <= q {
        lemma_ids_early(h, cfg, run, units, m, c, q, top);
    } else if m == 0 {
        assert(run[0].slots =~= Map::empty());
    } else if !run[m - 1].slots.contains_key(c) {
        lemma_ids_born(h, cfg, run, units, m, c, q, top);
    } else {
        lemma_ids_inv(h, cfg, run, units, m - 1, c, q, top);
        if born_now(run, units, m - 1, c, q) {
            lemma_born_stays(h, cfg, run, units, m, c, q, top);
        } else {
            lemma_old_stays(h, cfg, run, units, m, c, q, top);
        }
    }
}

/// Before the turn's draw.
proof fn lemma_ids_early(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int, top: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < run.len(),
        run[m].slots.contains_key(c),
        m <= top < run.len(),
        turn_draw(run[top].hist, q),
        run[m].hist.len() <= q,
    ensures
        all_old(h, q, run[m].slots[c].q),
{
    hide(server_ok_run);
    crate::taken::lemma_prefix(h, cfg, run, units, top);
    lemma_views_grow(h, cfg, run, units, m, top);
    assert(run[top].hist[q] == h[q]);
    assert(run[top].hist[q - 1] == h[q - 1]);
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
proof fn lemma_born_stays(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int, top: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        1 <= m < run.len(),
        run[m - 1].slots.contains_key(c),
        run[m].slots.contains_key(c),
        m <= top < run.len(),
        turn_draw(run[top].hist, q),
        born_now(run, units, m - 1, c, q),
    ensures
        born_now(run, units, m, c, q),
{
    hide(server_ok_run);
    reveal(born_now);
    let (old, u, new) = (run[m - 1], units[m - 1], run[m]);
    assert(unit_ok(old, u, new) && unit_turn(old, u));
    let b = choose|b: int| 0 <= b < m - 1 && #[trigger] units[b] is Datagram && run[b].hist.len() > q;
    lemma_no_more_work(h, cfg, run, units, m - 1, b, q, top);
    assert(!crate::home_unit::hears(old, u, new, c)) by {
        reveal(crate::home_unit::hears);
    }
    crate::drain_told::lemma_unit_as(old, u, new, c);
    if new.slots[c].q.h3s.conn.v_phase_spec() is Open {
        crate::home_unit::lemma_unit_quiet(old, u, new, c);
    }
    assert(0 <= b < m && units[b] is Datagram && run[b].hist.len() > q);
}

/// After a turn's datagram, no unit takes the work's part of that turn's draw again.
#[verifier::spinoff_prover]
proof fn lemma_no_more_work(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, b: int, q: int, top: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= b < k < units.len(),
        k < top < run.len(),
        turn_draw(run[top].hist, q),
        units[b] is Datagram,
        run[b].hist.len() > q,
    ensures
        !(units[k] is Datagram || units[k] is Pump),
{
    if units[k] is Datagram || units[k] is Pump {
        let g = run[top].hist;
        crate::taken::lemma_prefix(h, cfg, run, units, top);
        crate::taken::lemma_prefix(h, cfg, run, units, b);
        crate::taken::lemma_prefix(h, cfg, run, units, k);
        lemma_views_grow(h, cfg, run, units, b, k);
        lemma_views_grow(h, cfg, run, units, k, top);
        assert(run[b].hist =~= g.take(run[b].hist.len() as int));
        assert(run[k].hist =~= g.take(run[k].hist.len() as int));
        assert(unit_turn(run[b], units[b]));
        assert(unit_turn(run[k], units[k]));
        lemma_work_at(g, run[b].hist, units[b], q);
        lemma_work_at(g, run[k].hist, units[k], q);
        lemma_one_work(run, units, b, k, q);
    }
}

/// The histories of a run's views only grow.
pub(crate) proof fn lemma_views_grow(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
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
proof fn lemma_old_stays(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int, top: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        1 <= m < run.len(),
        run[m - 1].slots.contains_key(c),
        run[m].slots.contains_key(c),
        m <= top < run.len(),
        turn_draw(run[top].hist, q),
        q < run[m].hist.len(),
        all_old(h, q, run[m - 1].slots[c].q),
    ensures
        all_old(h, q, run[m].slots[c].q),
{
    hide(server_ok_run);
    crate::taken::lemma_prefix(h, cfg, run, units, top);
    lemma_views_grow(h, cfg, run, units, m, top);
    assert(run[top].hist[q] == h[q]);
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
                lemma_timer_late(h, cfg, run, units, m, c, q, top);
            }
            lemma_views_grow(h, cfg, run, units, m - 1, top);
            assert(old.hist =~= run[top].hist.take(old.hist.len() as int));
            lemma_timer_of_pool(run[top].hist, old.hist, u, q, x);
            assert(run[top].hist[q] == h[q]);
        }
    }
}

/// A timer's unit of the turn that `h[q]` draws for has that draw behind it.
proof fn lemma_timer_late(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int, top: int)
    requires
        run_ok(h, cfg, run, units),
        1 <= m < run.len(),
        m <= top < run.len(),
        turn_draw(run[top].hist, q),
        units[m - 1] is Timer,
        q < run[m].hist.len(),
    ensures
        q < run[m - 1].hist.len(),
{
    crate::taken::lemma_prefix(h, cfg, run, units, top);
    lemma_views_grow(h, cfg, run, units, m, top);
    assert(run[top].hist[q] == h[q]);
    let (old, u, new) = (run[m - 1], units[m - 1], run[m]);
    assert(unit_ok(old, u, new) && unit_turn(old, u));
    crate::taken::lemma_prefix(h, cfg, run, units, m);
    if q >= old.hist.len() {
        // a timer's unit logs nothing
        crate::taken::lemma_quiet_unit(old, u, new);
        assert(new.hist[q] == h[q]);
    }
}

/// RFC 9000 §5.1.1: an open connection past its handshake holds none but IDs drawn before the turn, or of the turn's first pool.
pub proof fn lemma_ids_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, q: int, top: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < run.len(),
        run[m].slots.contains_key(c),
        m <= top < run.len(),
        turn_draw(run[top].hist, q),
        // past its handshake: the 1-RTT keys are live
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[m].slots[c].q.h3s.conn.live.complete,
        crate::dropped::slot_sound(run[m].slots[c].q),
    ensures
        all_old(h, q, run[m].slots[c].q),
{
    hide(server_ok_run);
    lemma_ids_inv(h, cfg, run, units, m, c, q, top);
    assert(run[m].slots[c].q.tls.hs.phase is Complete) by {
        let s = run[m].slots[c].q;
        reveal(crate::dropped::slot_sound);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(s.h3s.conn, PacketKind::OneRtt);
        assert(s.h3s.conn.v_live(PacketKind::OneRtt));
        assert(quictls::api_spec::qs_view::qs_complete_ok(s));
    }
    reveal(born_now);
}

/// `repeats` by the ID `y`.
pub(crate) proof fn lemma_repeats(h: Seq<Ev>, cfg: SpecConfig, q: int, a: int, y: Seq<u8>)
    requires
        was_drawn(h, q - 1, Use::Id, y) || exists|b: int| 0 <= b < n_cands() && b != a && y == #[trigger] cand(crate::io::first_of(h[q]->Rand_bytes), b),
        rfc_reset_token(cfg.reset_key, y) == rfc_reset_token(cfg.reset_key, cand(crate::io::first_of(h[q]->Rand_bytes), a)),
    ensures
        repeats(h, cfg, q, a),
{
    assert(repeat_by(h, cfg, q, a, y));
}

/// `y`, drawn before the turn or another candidate of its first pool, has the reset token that candidate `a` of that pool has.
pub open spec fn repeat_by(h: Seq<Ev>, cfg: SpecConfig, q: int, a: int, y: Seq<u8>) -> bool {
    let p = crate::io::first_of(h[q]->Rand_bytes);
    &&& was_drawn(h, q - 1, Use::Id, y) || exists|b: int| 0 <= b < n_cands() && b != a && y == #[trigger] cand(p, b)
    &&& rfc_reset_token(cfg.reset_key, y) == rfc_reset_token(cfg.reset_key, cand(p, a))
}

/// Candidate `a` of the first pool of `h[q]` repeats an ID, or the token of one.
pub open spec fn repeats(h: Seq<Ev>, cfg: SpecConfig, q: int, a: int) -> bool {
    exists|y: Seq<u8>| #[trigger] repeat_by(h, cfg, q, a, y)
}

/// RFC 9000 §5.1.1, §10.3.2: a timer's unit that leaves a connection short of an ID was refused a draw that repeats: an ID, or the
/// token of one, drawn before the turn or at another place of the turn's first pool.
#[verifier::spinoff_prover]
pub proof fn lemma_refused_repeats(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, j: int, c: ConnId) -> (z: (int, int))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= j < units.len(),
        units[j] is Timer,
        run[j].slots.contains_key(c),
        run[j + 1].slots.contains_key(c),
        crate::redue::refused(run[j], units[j], run[j + 1], c),
    ensures
        turn_draw(run[j].hist, z.0),
        0 <= z.1 < n_cands(),
        repeats(h, cfg, z.0, z.1),
{
    let (old, u, new) = (run[j], units[j], run[j + 1]);
    assert(unit_ok(old, u, new) && unit_turn(old, u));
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    let conn = rnd.conn;
    assert(routes_held(old) && timer_fresh(old.route, conn));
    crate::redue::lemma_unit_issued(old, u, new, c);
    // the turn's draw, and the part of its first pool that the unit took
    let at = choose|at: (int, int)| #[trigger] drew_at(old.hist, u, at);
    let q = at.0;
    let again = at.1 == 2;
    let o = if again { RAND_LEN as int } else { 0 };
    let (p, p2) = choose|p: Seq<u8>, p2: Seq<u8>| half_at(old.hist, q, true, p) && #[trigger] drawn_pool(p2, p) && conn == p2.subrange(o, o + RAND_LEN);
    crate::taken::lemma_prefix(h, cfg, run, units, j);
    assert(old.hist[q] == h[q] && old.hist[q - 1] == h[q - 1]);
    // the slot before and after
    reveal(crate::redue::refused);
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    assert(crate::dropped::slot_sound(a)) by {
        reveal(crate::dropped::slots_sound);
    }
    assert(a.h3s.conn.cids.local_cids.issued() == a.h3s.conn.cids.issued_g) by {
        reveal(crate::dropped::slot_sound);
    }
    lemma_timer_keeps(old, u, new, c);
    lemma_ids_before_timer(h, cfg, run, units, j, c, q);
    // the clash
    let l = b.h3s.conn.cids.local_cids;
    let m = a.h3s.conn.cids.local_cids.ever_spec().len() as int;
    let (i, e) = choose|i: int, e: int| 0 <= i < 4 && 0 <= e < l.ever_spec().len() && #[trigger] quic::cid::draw_clashes(l, conn, i, e) && (e < m
        || exists|d: int| 0 <= d < 4 && d != i && l.ever_spec()[e].0@ == #[trigger] conn.subrange(24 * d, 24 * d + 8));
    lemma_token_of(h, cfg, run, units, j + 1, c, e);
    let key = cfg.reset_key;
    let x = l.ever_spec()[e].0@;
    assert(x == l.issued()[e]);
    assert(rfc_reset_token(key, x) == rfc_reset_token(key, conn.subrange(24 * i, 24 * i + 8)));
    let (r, ai) = lemma_draw_cand(p, p2, again, conn, i);
    let xi = conn.subrange(24 * i, 24 * i + 8);
    if e < m {
        let i0 = a.h3s.conn.cids.issued_g;
        assert(a.h3s.conn.cids.local_cids.issued().len() == m);
        assert(b.h3s.conn.cids.issued_g[e] == i0[e]);
        assert(i0.contains(x));
        // the table has every ID a connection holds, and none of the draws
        assert(x != xi) by {
            reveal(routes_held);
            assert(holds_id(a, x));
            assert(find_key(old.route.cids, x) == Some(c));
            assert(find_key(old.route.cids, xi) is None);
        }
        assert(old_or_now(h, q, x)) by {
            reveal(all_old);
            assert(draws_of(a).contains(x));
        }
        if !was_drawn(h, q - 1, Use::Id, x) {
            let bx = choose|bx: int| 0 <= bx < n_cands() && #[trigger] cand(p, bx) == x;
            assert(bx != ai);
        }
        lemma_repeats(h, cfg, q, ai, x);
    } else {
        let d = choose|d: int| 0 <= d < 4 && d != i && l.ever_spec()[e].0@ == #[trigger] conn.subrange(24 * d, 24 * d + 8);
        let (rd, ad) = lemma_draw_cand(p, p2, again, conn, d);
        if x == xi {
            // two ranges of the pool hold the same bytes only where two of its candidates do
            assert(cand(p2, r) == cand(p2, rd));
            assert(r != rd);
            if r < rd {
                assert(pool_repeats(p, cand(p2, r)));
            } else {
                assert(pool_repeats(p, cand(p2, rd)));
            }
            let (s, t) = choose|s: int, t: int| 0 <= s < n_cands() && 0 <= t < n_cands() && s != t && #[trigger] cand(p, s) == xi
                && #[trigger] cand(p, t) == xi;
            let other = if s != ai { s } else { t };
            assert(cand(p, other) == xi && other != ai);
            lemma_repeats(h, cfg, q, ai, xi);
        } else {
            assert(cand(p, ad) == x && ad != ai);
            lemma_repeats(h, cfg, q, ai, x);
        }
    }
    (q, ai)
}

/// Draw `i` of a timer's part of the pool: range `r` of the pool with its IDs redrawn, and a candidate of the pool.
proof fn lemma_draw_cand(p: Seq<u8>, p2: Seq<u8>, again: bool, conn: Seq<u8>, i: int) -> (z: (int, int))
    requires
        drawn_pool(p2, p),
        conn == p2.subrange(
            if again { RAND_LEN as int } else { 0 },
            if again { 2 * RAND_LEN as int } else { RAND_LEN as int },
        ),
        0 <= i < 4,
    ensures
        z.0 == (if again { i + 4 } else { i }),
        cand(p2, z.0) == conn.subrange(24 * i, 24 * i + 8),
        0 <= z.1 < n_cands(),
        cand(p, z.1) == conn.subrange(24 * i, 24 * i + 8),
{
    let r = if again { i + 4 } else { i };
    crate::drawn::lemma_timer_cid(p2, again, i);
    assert(rand_cids(conn)[i] == conn.subrange(24 * i, 24 * i + 8));
    assert(cand(p2, r) == conn.subrange(24 * i, 24 * i + 8));
    assert(spared(p, r, cand(p2, r)));
    let a = choose|a: int| (a == r || N_RANGES <= a < n_cands()) && #[trigger] cand(p, a) == cand(p2, r);
    (r, a)
}

/// A timer's unit completes no handshake, and the IDs a connection has issued stay those recorded.
proof fn lemma_timer_keeps(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Timer,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.cids.local_cids.issued() == old.slots[c].q.h3s.conn.cids.issued_g,
        crate::redue::short(new.slots[c].q),
    ensures
        ({
            let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
            &&& a.v_phase_spec() is Open
            &&& a.live.complete
            &&& b.cids.local_cids.issued() == b.cids.issued_g
            &&& b.rx_log == a.rx_log
        }),
{
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
        old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
            old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
    if e == c {
        quictls::redraw::lemma_short_timeout(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev);
    } else {
        assert(new.slots[c] == old.slots[c]);
    }
}

/// What the run's connections held before a timer's unit: drawn before the turn, or of its first pool.
proof fn lemma_ids_before_timer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, j: int, c: ConnId, q: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= j < units.len(),
        run[j].slots.contains_key(c),
        turn_draw(run[j].hist, q),
        run[j].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[j].slots[c].q.h3s.conn.live.complete,
        crate::dropped::slot_sound(run[j].slots[c].q),
    ensures
        all_old(h, q, run[j].slots[c].q),
{
    hide(server_ok_run);
    lemma_ids_before(h, cfg, run, units, j, c, q, j);
}

/// Each ID a connection of the run has issued has the token the server's static key gives it.
proof fn lemma_token_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < run.len(),
        run[k].slots.contains_key(c),
        0 <= e < run[k].slots[c].q.h3s.conn.cids.local_cids.ever_spec().len(),
    ensures
        ({
            let l = run[k].slots[c].q.h3s.conn.cids.local_cids;
            &&& l.reset_key_spec() == cfg.reset_key
            &&& l.ever_spec()[e].1@ == rfc_reset_token(cfg.reset_key, l.ever_spec()[e].0@)
        }),
{
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    reveal(server_ok_run);
    reveal(handshakes_ok);
    assert(handshakes_ok(run, units));
    assert(slots_at(run[k]));
    let q = run[k].slots[c].q;
    assert(slot_from(run[k].cfg.reset_key, run[k].slots[c]));
    quictls::cids::lemma_issued_token(q, cfg.reset_key, e);
}

/// A slot that stays keeps its life, which only grows.
pub(crate) proof fn lemma_life_along(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, j: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= j <= k <= units.len(),
        forall|i: int| j <= i <= k ==> (#[trigger] run[i]).slots.contains_key(c),
    ensures
        ({
            let (a, b) = (led_of(run, units, j).0, led_of(run, units, k).0);
            &&& a.who.contains_key(c) && b.who.contains_key(c) && b.who[c] == a.who[c]
            &&& 0 <= a.who[c] < a.ls.len() && a.ls.len() <= b.ls.len()
            &&& a.ls[a.who[c]].acts.is_prefix_of(b.ls[a.who[c]].acts)
            &&& a.ls[a.who[c]].odcid == b.ls[a.who[c]].odcid
        }),
    decreases k - j,
{
    hide(server_ok_run);
    let a = led_of(run, units, j).0;
    crate::wrote::lemma_led_heard(h, cfg, run, units, j);
    assert(run[j].slots.contains_key(c));
    assert(a.who.dom() == run[j].slots.dom());
    assert(a.who.dom().contains(c));
    if j < k {
        lemma_life_along(h, cfg, run, units, j, k - 1, c);
        assert(run[k - 1].slots.contains_key(c) && run[k].slots.contains_key(c));
        let (m, b) = (led_of(run, units, k - 1).0, led_of(run, units, k).0);
        crate::wrote::lemma_led_grown(h, cfg, run, units, k - 1);
        crate::wrote::lemma_led_recs(h, cfg, run, units, k - 1);
        crate::wrote::lemma_led_heard(h, cfg, run, units, k);
        assert(b.who.dom() == run[k].slots.dom());
        assert(b.who.dom().contains(c));
        assert(b.who[c] == m.who[c]);
        let n = a.who[c];
        assert(life_grows(m.ls[n], b.ls[n]));
        assert(a.ls[n].acts =~= b.ls[n].acts.take(a.ls[n].acts.len() as int));
    }
}

/// No packet of the connection's was taken between these views.
pub(crate) proof fn lemma_no_rx(run: Seq<SpecServer>, units: Seq<Unit>, j: int, k: int, c: ConnId)
    requires
        0 <= j < k < run.len(),
        forall|i: int| j < i < k ==> !#[trigger] crate::redue::heard(run[i], run[i + 1], c),
    ensures
        run[k].slots[c].q.h3s.conn.rx_log.len() <= run[j + 1].slots[c].q.h3s.conn.rx_log.len(),
    decreases k - j,
{
    if j + 1 < k {
        lemma_no_rx(run, units, j, k - 1, c);
        assert(!crate::redue::heard(run[k - 1], run[(k - 1) + 1], c));
        reveal(crate::redue::heard);
    }
}

/// The packets a life took are those its connection's log has.
pub(crate) proof fn lemma_opened_rx(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let w = led_of(run, units, k).0;
            packets_opened(w.ls[w.who[c]].acts) == run[k].slots[c].q.h3s.conn.rx_log.len()
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let (l, q) = (w.ls[w.who[c]], run[k].slots[c].q);
    crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
    assert(told_by(h, run[k].cfg.chains, l, q.log) && quictls::api_spec::qs_link::pkts_told(q)) by {
        reveal(crate::client_reset::life_like);
    }
    assert(norm(raw(h, l.acts)) == norm(q.log)) by {
        reveal(told_by);
    }
    crate::credit::lemma_pkts_norm(raw(h, l.acts));
    crate::credit::lemma_pkts_norm(q.log);
    crate::why_run::lemma_opened_count(h, l.acts);
    assert(quictls::api_spec::qs_link::rx_pkts(q.h3s.conn) == got_pkts(q.log)) by {
        reveal(quictls::api_spec::qs_link::pkts_told);
    }
    assert(quictls::api_spec::qs_link::rx_pkts(q.h3s.conn).len() == q.h3s.conn.rx_log.len());
}

/// A list of acts that took no more packets than a prefix of it has the same last one.
pub(crate) proof fn lemma_same_heard(a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        packets_opened(b) <= packets_opened(a),
    ensures
        packets_opened(b) == packets_opened(a),
        last_heard(b) == last_heard(a),
    decreases b.len(),
{
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let d = b.drop_last();
        assert(a =~= d.take(a.len() as int));
        lemma_opened_grows(a, d);
        lemma_same_heard(a, d);
    }
}

pub(crate) proof fn lemma_opened_grows(a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
    ensures
        packets_opened(a) <= packets_opened(b),
    decreases b.len(),
{
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        assert(a =~= b.drop_last().take(a.len() as int));
        lemma_opened_grows(a, b.drop_last());
    }
}

/// A life that took a packet has a last one, an act of its.
pub(crate) proof fn lemma_heard_act(a: Seq<Act>) -> (i: int)
    requires
        packets_opened(a) > 0,
    ensures
        0 <= i < a.len(),
        a[i] is Opened,
        last_heard(a) == Some(a[i]->Opened_at),
    decreases a.len(),
{
    if a.last() is Opened {
        a.len() - 1
    } else {
        lemma_heard_act(a.drop_last())
    }
}

pub(crate) proof fn lemma_tick_low(h: Seq<Ev>, at: int)
    requires
        0 <= at,
    ensures
        tick_of(h, at) <= at,
    decreases at,
{
    if at > 0 {
        lemma_tick_low(h, at - 1);
    }
}

/// From the clock read `h[p]` on, the latest is that one.
pub(crate) proof fn lemma_tick_from(h: Seq<Ev>, p: int, at: int)
    requires
        0 <= p <= at < h.len(),
        h[p] is Clock,
        forall|i: int| p < i <= at ==> !(#[trigger] h[i] is Clock),
    ensures
        tick_of(h, at) == p,
    decreases at - p,
{
    if at > p {
        lemma_tick_from(h, p, at - 1);
    } else if p == 0 {
        assert(tick_of(h, 0) == 0);
    }
}

/// RFC 9000 §5.1.1: a connection that a timer's unit refused a draw, and that has taken no packet since, is one a draw of which was
/// repeated since it was last heard from.
#[verifier::spinoff_prover]
pub proof fn lemma_unheard_repeats(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, j: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        k <= units.len(),
        crate::redue::unheard_since(run, units, j, k, c),
        run[k].slots.contains_key(c),
    ensures
        ({
            let w = led_of(run, units, k).0;
            w.who.contains_key(c) && id_draw_repeated(run[k].hist, cfg, w.ls[w.who[c]].acts)
        }),
{
    hide(server_ok_run);
    reveal(crate::redue::unheard_since);
    reveal(crate::redue::refused);
    let (u, old, new) = (units[j], run[j], run[j + 1]);
    assert(u is Timer);
    assert(unit_ok(old, u, new) && unit_turn(old, u));
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    assert(old.slots.contains_key(c) && new.slots.contains_key(c)) by {
        lemma_refused_slot(old, u, new, c);
    }
    let (q, ai) = lemma_refused_repeats(h, cfg, run, units, j, c);
    assert(crate::dropped::slot_sound(old.slots[c].q)) by {
        reveal(crate::dropped::slots_sound);
    }
    assert(old.slots[c].q.h3s.conn.cids.local_cids.issued() == old.slots[c].q.h3s.conn.cids.issued_g) by {
        reveal(crate::dropped::slot_sound);
    }
    lemma_timer_keeps(old, u, new, c);
    assert forall|i: int| j <= i <= k implies (#[trigger] run[i]).slots.contains_key(c) by {
        if i > j {
            assert(run[i].slots.contains_key(c));
        }
    }
    lemma_life_along(h, cfg, run, units, j, k, c);
    let (w0, w) = (led_of(run, units, j).0, led_of(run, units, k).0);
    let n = w0.who[c];
    let (a0, a) = (w0.ls[n].acts, w.ls[n].acts);
    // no packet was taken since: the last one is the one there was
    lemma_opened_rx(h, cfg, run, units, j, c);
    lemma_opened_rx(h, cfg, run, units, k, c);
    lemma_no_rx(run, units, j, k, c);
    lemma_same_heard(a0, a);
    // and there was one: the handshake is past
    lemma_past_opened(h, cfg, run, units, j, c);
    let i = lemma_heard_act(a0);
    let at = a0[i]->Opened_at;
    crate::wrote::lemma_led_heard(h, cfg, run, units, j);
    assert(0 <= at < old.hist.len()) by {
        assert(w0.who.contains_key(c));
        assert(owns(old.hist, w0.owner, w0.ls[n], n));
        assert(takes(a0[i], at));
    }
    // the same history up to the draw
    let g = run[k].hist;
    crate::taken::lemma_prefix(h, cfg, run, units, j);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    lemma_views_grow(h, cfg, run, units, j, k);
    assert(old.hist =~= g.take(old.hist.len() as int));
    lemma_draw_told(h, g, old.hist, cfg, a, at, q, ai);
}

/// The turn's draw `h[q]` of a history, seen from a longer one, after the last packet of `a`.
pub(crate) proof fn lemma_draw_told(h: Seq<Ev>, g: Seq<Ev>, o: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, at: int, q: int, ai: int)
    requires
        g.len() <= h.len(),
        g == h.take(g.len() as int),
        o.len() <= g.len(),
        o == g.take(o.len() as int),
        turn_draw(o, q),
        0 <= at < o.len(),
        last_heard(a) == Some(at),
        0 <= ai < n_cands(),
        repeats(h, cfg, q, ai),
    ensures
        id_draw_repeated(g, cfg, a),
{
    assert(g[q] == h[q] && g[q] == o[q] && g[q - 1] == o[q - 1]);
    lemma_repeats_on(h, g, cfg, q, ai);
    assert forall|x: int| q < x < o.len() implies !(#[trigger] g[x] is Clock) by {
        assert(g[x] == o[x]);
    }
    if q > 1 {
        lemma_tick_from(g, q - 1, q);
    } else {
        reveal_with_fuel(tick_of, 3);
    }
    if at < q {
        lemma_tick_low(g, at);
    } else if q > 1 {
        lemma_tick_from(g, q - 1, at);
    } else {
        lemma_tick_from(g, 0, at);
    }
    lemma_drawn_repeat(g, cfg, a, at, q, ai);
}

/// A slot a unit refused a draw was there before it.
proof fn lemma_refused_slot(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Timer,
        crate::redue::refused(old, u, new, c),
        new.slots.contains_key(c),
    ensures
        old.slots.contains_key(c),
{
}

/// `repeats` reads the history up to the turn's draw only.
proof fn lemma_repeats_on(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, q: int, ai: int)
    requires
        0 < q < g.len() <= h.len(),
        g == h.take(g.len() as int),
        repeats(h, cfg, q, ai),
    ensures
        repeats(g, cfg, q, ai),
{
    assert(g[q] == h[q]);
    let y = choose|y: Seq<u8>| #[trigger] repeat_by(h, cfg, q, ai, y);
    if was_drawn(h, q - 1, Use::Id, y) {
        let (i, o) = choose|i: int, o: int| #[trigger] crate::master::drawn_at(h, q - 1, Use::Id, y, i, o);
        crate::master_proof::lemma_tick_prefix(g, h, i);
        assert(g[i] == h[i]);
        assert(crate::master::drawn_at(g, q - 1, Use::Id, y, i, o));
    }
    lemma_repeats(g, cfg, q, ai, y);
}

/// `repeats` at a turn since the last packet is `id_draw_repeated`.
proof fn lemma_drawn_repeat(g: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, at: int, q: int, ai: int)
    requires
        last_heard(a) == Some(at),
        0 <= q < g.len(),
        g[q] is Rand,
        tick_of(g, at) <= q,
        tick_of(g, q) == q - 1,
        0 <= ai < n_cands(),
        repeats(g, cfg, q, ai),
    ensures
        id_draw_repeated(g, cfg, a),
{
    let p = crate::io::first_of(g[q]->Rand_bytes);
    let y = choose|y: Seq<u8>| #[trigger] repeat_by(g, cfg, q, ai, y);
    reveal(id_draw_repeated);
    assert((was_drawn(g, tick_of(g, q), Use::Id, y) || exists|c2: int| 0 <= c2 < n_cands() && c2 != ai && y == #[trigger] cand(p, c2))
        && rfc_reset_token(cfg.reset_key, y) == rfc_reset_token(cfg.reset_key, cand(p, ai)));
}

/// A connection past its handshake has taken a packet.
pub(crate) proof fn lemma_past_opened(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[k].slots[c].q.h3s.conn.live.complete,
        crate::dropped::slot_sound(run[k].slots[c].q),
    ensures
        ({
            let w = led_of(run, units, k).0;
            w.who.contains_key(c) && packets_opened(w.ls[w.who[c]].acts) > 0
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let q = run[k].slots[c].q;
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    assert(w.who.dom() == run[k].slots.dom());
    assert(w.who.dom().contains(c));
    let l = w.ls[w.who[c]];
    assert(slot_told(run[k].hist, run[k].cfg, l, q)) by {
        reveal(crate::heard_step::heard_ok);
    }
    lemma_opened_rx(h, cfg, run, units, k, c);
    assert(q.tls.hs.phase is Complete) by {
        reveal(crate::dropped::slot_sound);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(q.h3s.conn, PacketKind::OneRtt);
        assert(q.h3s.conn.v_live(PacketKind::OneRtt));
        assert(quictls::api_spec::qs_view::qs_complete_ok(q));
    }
    let (ch, t, b) = (q.tls.cfg, q.tls.tp, q.log);
    assert(quictls::api_spec::qs_acts::acts_ok(ch, t, b) && quictls::api_spec::qs_tls::fold_ok(b, q.tls)) by {
        reveal(told_by);
        reveal(quictls::api_spec::qs_tls::ran_ok);
    }
    assert(q.tls.cfg == run[k].cfg.chains && l.tp == q.tls.tp);
    quictls::qsg::born_unkeyed::lemma_complete_got(ch, t, b, q.tls);
    let pn = choose|pn: u64| #[trigger] quictls::api_spec::qs_acts::was_got(b, PacketKind::Handshake, pn);
    lemma_got_some(b, pn);
    assert(quictls::api_spec::qs_link::pkts_told(q)) by {
        crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
        reveal(crate::client_reset::life_like);
    }
    assert(quictls::api_spec::qs_link::rx_pkts(q.h3s.conn) == got_pkts(b)) by {
        reveal(quictls::api_spec::qs_link::pkts_told);
    }
}

proof fn lemma_got_some(b: Seq<TlsCall>, pn: u64)
    requires
        quictls::api_spec::qs_acts::was_got(b, PacketKind::Handshake, pn),
    ensures
        got_pkts(b).len() > 0,
    decreases b.len(),
{
    reveal(quictls::api_spec::qs_acts::was_got);
    let i = choose|i: int| 0 <= i < b.len() && quictls::api_spec::qs_acts::got_is(#[trigger] b[i], PacketKind::Handshake, pn);
    if !(b.last() is Got) {
        assert(i < b.len() - 1);
        assert(b.drop_last()[i] == b[i]);
        assert(quictls::api_spec::qs_acts::was_got(b.drop_last(), PacketKind::Handshake, pn));
        lemma_got_some(b.drop_last(), pn);
    }
}

/// Stripping recovery's acts keeps the last packet taken.
proof fn lemma_heard_strip(a: Seq<Act>)
    ensures
        last_heard(crate::strip::strip(a)) == last_heard(a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_heard_strip(a.drop_last());
        if !crate::strip::is_rec(a.last()) {
            assert(crate::strip::strip(a).drop_last() =~= crate::strip::strip(a.drop_last()));
        }
    }
}

/// Slot `c`'s connection is open and short of an ID, and was refused a draw by a timer and has not been heard from since (every
/// one whose redraw is not due was: `redue::lemma_due`).
#[verifier::opaque]
pub open spec fn short_refused(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    &&& crate::redue::short(run[k].slots[c].q)
    &&& !quic::api_spec::conn_paths::v_due(run[k].slots[c].q.h3s.conn) || exists|j: int| #[trigger] crate::redue::unheard_since(run, units, j, k, c)
}

/// RFC 9000 §5.1.1: so the acts its life has by then, whole, say that a draw was repeated since it was last heard from.
#[verifier::spinoff_prover]
pub proof fn lemma_short_refused(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        short_refused(run, units, k, c),
        ({
            let w = led_of(run, units, k).0;
            crate::strip::strip(a) == crate::strip::strip(w.ls[w.who[c]].acts)
        }),
    ensures
        id_draw_repeated(run[k].hist, cfg, a),
{
    hide(server_ok_run);
    reveal(short_refused);
    if !quic::api_spec::conn_paths::v_due(run[k].slots[c].q.h3s.conn) {
        crate::redue::lemma_due(h, cfg, run, units, k, c);
        reveal(crate::redue::accounted);
    }
    let j = choose|j: int| #[trigger] crate::redue::unheard_since(run, units, j, k, c);
    lemma_unheard_repeats(h, cfg, run, units, j, k, c);
    let w = led_of(run, units, k).0;
    let b = w.ls[w.who[c]].acts;
    lemma_heard_strip(a);
    lemma_heard_strip(b);
    lemma_same_told(run[k].hist, cfg, b, a);
}

proof fn lemma_same_told(g: Seq<Ev>, cfg: SpecConfig, b: Seq<Act>, a: Seq<Act>)
    requires
        id_draw_repeated(g, cfg, b),
        last_heard(a) == last_heard(b),
    ensures
        id_draw_repeated(g, cfg, a),
{
    reveal(id_draw_repeated);
    let at = last_heard(b)->0;
    let (q, c, p, y) = choose|q: int, c: int, p: Seq<u8>, y: Seq<u8>|
        tick_of(g, at) <= q < g.len() && g[q] is Rand && (p == crate::io::first_of(g[q]->Rand_bytes) || p == crate::io::second_of(g[q]->Rand_bytes))
            && 0 <= c < n_cands() && (#[trigger] was_drawn(g, tick_of(g, q), Use::Id, y) || exists|c2: int|
            0 <= c2 < n_cands() && c2 != c && y == #[trigger] cand(p, c2)) && rfc_reset_token(cfg.reset_key, y)
            == rfc_reset_token(cfg.reset_key, #[trigger] cand(p, c));
    assert(last_heard(a) == Some(at));
    assert((was_drawn(g, tick_of(g, q), Use::Id, y) || exists|c2: int| 0 <= c2 < n_cands() && c2 != c && y == #[trigger] cand(p, c2))
        && rfc_reset_token(cfg.reset_key, y) == rfc_reset_token(cfg.reset_key, cand(p, c)));
}

} // verus!
