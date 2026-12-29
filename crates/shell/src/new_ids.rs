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
proof fn lemma_repeats(h: Seq<Ev>, cfg: SpecConfig, q: int, a: int, y: Seq<u8>)
    requires
        was_drawn(h, q - 1, Use::Id, y) || exists|b: int| 0 <= b < n_cands() && b != a && y == #[trigger] cand(crate::io::first_of(h[q]->Rand_bytes), b),
        rfc_reset_token(cfg.reset_key, y) == rfc_reset_token(cfg.reset_key, cand(crate::io::first_of(h[q]->Rand_bytes), a)),
    ensures
        repeats(h, cfg, q, a),
{
    let p = crate::io::first_of(h[q]->Rand_bytes);
    assert(was_drawn(h, q - 1, Use::Id, y) || exists|b: int| 0 <= b < n_cands() && b != a && y == #[trigger] cand(p, b));
}

/// Candidate `a` of the first pool of `h[q]` has the reset token of an ID drawn before the turn, or of another of its candidates.
pub open spec fn repeats(h: Seq<Ev>, cfg: SpecConfig, q: int, a: int) -> bool {
    let p = crate::io::first_of(h[q]->Rand_bytes);
    exists|y: Seq<u8>| (#[trigger] was_drawn(h, q - 1, Use::Id, y) || exists|b: int| 0 <= b < n_cands() && b != a && y == #[trigger] cand(p, b))
        && rfc_reset_token(cfg.reset_key, y) == rfc_reset_token(cfg.reset_key, cand(p, a))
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

} // verus!
