//! Every datagram the server took for a connection is attributed to its life by the ID it names (`master::came_for`): the table leads to
//! a connection by its own IDs only (`theorem::names_own`), and those are the ones drawn for the life, `l.ids`, and the client's first.
//! So the anti-amplification limit, which quic keeps by what each path received and `amps.rs` lifts to the datagrams of a life, holds
//! by what the history says came for it (`master::amp_kept`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::*;
use crate::came::*;
#[cfg(verus_keep_ghost)]
use crate::credit::lemma_pkts_norm;
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::issued::*;
use crate::lives::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::master_proof::lemma_tick_prefix;
use crate::named::*;
use crate::outs::*;
#[cfg(verus_keep_ghost)]
use crate::taken::{lemma_unit_adds, took};
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use quic::header::{rfc_header, SpecHeader};
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{got_pkts, lemma_got_push};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::hs_final;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::drawn::{draws_of, first_kept, own_id};

verus! {

// =====================================================================================================================
// The packets of the acts
// =====================================================================================================================

/// The packet of an act is one of the entries'.
proof fn lemma_act_in(h: Seq<Ev>, a: Seq<Act>, i: int) -> (k: int)
    requires
        0 <= i < a.len(),
        a[i] is Opened,
    ensures
        0 <= k < got_pkts(raw(h, a)).len(),
        got_pkts(raw(h, a))[k] == a[i]->Opened_p,
    decreases a.len(),
{
    let b = a.drop_last();
    assert(raw(h, a) =~= raw(h, b).push(raw1(h, a.last())));
    lemma_got_push(raw(h, b), raw1(h, a.last()));
    if i == a.len() - 1 {
        got_pkts(raw(h, b)).len() as int
    } else {
        lemma_act_in(h, b, i)
    }
}

/// `hs_final` of the packets, said of the acts.
proof fn lemma_hs_acts(h: Seq<Ev>, a: Seq<Act>)
    requires
        hs_final(got_pkts(raw(h, a))),
    ensures
        hs_ends(a),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        let (ps, qs) = (got_pkts(raw(h, b)), got_pkts(raw(h, a)));
        assert(raw(h, a) =~= raw(h, b).push(raw1(h, a.last())));
        lemma_got_push(raw(h, b), raw1(h, a.last()));
        assert forall|k: int| 0 <= k < ps.len() - 1 implies !((#[trigger] ps[k]).kind is Handshake) by {
            assert(qs[k] == ps[k]);
        }
        lemma_hs_acts(h, b);
        assert forall|i: int, j: int| 0 <= i < j < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake) implies !((
        #[trigger] a[j]) is Opened) by {
            assert(a[i] == b[i]);
            if j < b.len() {
                assert(a[j] == b[j]);
            } else if a[j] is Opened {
                let k = lemma_act_in(h, b, i);
                assert(qs[k] == ps[k]);
            }
        }
    }
}

// =====================================================================================================================
// One datagram
// =====================================================================================================================

/// The client's first ID, which the connection of view `s` keeps, is attributed to the life `m` comes to.
#[verifier::spinoff_prover]
proof fn lemma_first_for(s: SpecServer, w: World, h: Seq<Ev>, m: Life, c: ConnId, r: int, x: Seq<u8>)
    requires
        world_ok(s, w),
        heard_ok(s, w),
        w.who.contains_key(c),
        life_grows(w.ls[w.who[c]], m),
        ticks_ok(h, m),
        s.hist.is_prefix_of(h),
        turn_at(s.hist, r),
        tick_of(h, s.hist.len() as int) == r - 1,
        first_kept(s.slots[c].q, x),
    ensures
        attributed(h, m, s.hist.len() as int, x),
{
    let (l, t) = (w.ls[w.who[c]], r - 1);
    assert(told_by(s.hist, s.cfg.chains, l, s.slots[c].q.log)) by {
        reveal(heard_ok);
    }
    reveal(told_by);
    lemma_pkts_norm(raw(s.hist, l.acts));
    lemma_pkts_norm(s.slots[c].q.log);
    lemma_hs_acts(s.hist, l.acts);
    assert(ticks_ok(s.hist, l) && !over(l));
    assert(m.acts.take(l.acts.len() as int)[0] == l.acts[0]);
    assert(born(l) == born(m));
    assert(s.hist[t] is Clock);
    assert(s.hist[born(l)] is Recv) by {
        assert(life_told(s.hist, s.cfg, l)) by {
            reveal(heard_ok);
        }
        reveal(all_came);
        assert(came(s.hist, s.cfg, l, l.acts.take(0), l.acts[0]));
    }
    if until_tick(m, t) is Some {
        let e = choose|i: int| 0 <= i < m.acts.len() && m.acts[i] == (Act::Tick { at: t });
        assert(m.acts[e] == (Act::Tick { at: t }));
        assert(born(m) < t);
        assert(ticked(l, t));
        let e2 = choose|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] == (Act::Tick { at: t });
        assert(m.acts.take(l.acts.len() as int)[e2] == l.acts[e2]);
        assert(e == e2);
        let a = until_tick(m, t)->0;
        assert(a =~= l.acts.take(e));
        assert forall|i: int, j: int| 0 <= i < j < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake) implies !((
        #[trigger] a[j]) is Opened) by {
            assert(a[i] == l.acts[i] && a[j] == l.acts[j]);
        }
    } else {
        if born(l) < t {
            assert(ticked(l, t));
            let e2 = choose|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] == (Act::Tick { at: t });
            assert(m.acts.take(l.acts.len() as int)[e2] == l.acts[e2]);
            assert(m.acts[e2] == (Act::Tick { at: t }));
        }
    }
}

/// A draw of the connection's is one of `m.ids`.
#[verifier::spinoff_prover]
proof fn lemma_draw_for(s: SpecServer, w: World, tk: IdPlaces, b: int, h: Seq<Ev>, m: Life, c: ConnId, x: Seq<u8>)
    requires
        id_places_told(s, w, tk, b),
        world_ok(s, w),
        w.who.contains_key(c),
        life_grows(w.ls[w.who[c]], m),
        s.hist.is_prefix_of(h),
        draws_of(s.slots[c].q).contains(x),
        draws_of(s.slots[c].q).len() <= u64::MAX,
    ensures
        id_drawn_by(h, m, s.hist.len() as int, x),
{
    let (j, g, at) = (w.who[c], draws_of(s.slots[c].q), s.hist.len() as int);
    let l = w.ls[j];
    assert(conn_ids(s.hist, tk, j, g));
    reveal(conn_ids);
    let i = choose|i: int| 0 <= i < g.len() && g[i] == x;
    assert(issued(tk, j, i));
    let y = (tk.loc)(j, i);
    assert(id_made_at(s.hist, x, y));
    let o = choose|o: int| #[trigger] drawn_at(s.hist, s.hist.len() as int, Use::Id, x, y.0, o);
    let n = i as u64;
    assert(l.ids == given_of(tk, j));
    assert(l.ids.contains_key(n) && l.ids[n] == y);
    assert(m.ids.contains_key(n) && m.ids[n] == y);
    assert(h.take(at) =~= s.hist);
    lemma_tick_prefix(s.hist, h, y.0);
    assert(h[y.0] == s.hist[y.0]);
    assert(drawn_at(h, at, Use::Id, x, m.ids[n].0, o));
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// Every datagram that is a life's is attributed to it, by the lives `ls` as they came to be.
#[verifier::opaque]
pub open spec fn all_for(h: Seq<Ev>, ls: Seq<Life>, o: Map<int, int>) -> bool {
    forall|i: int| #[trigger] o.contains_key(i) && 0 <= i < h.len() && h[i] is Recv ==> 0 <= o[i] < ls.len() && came_for(h, ls[o[i]], i)
}

/// A datagram `h[n]` that the table led to connection `c`, whose life came to be `m`: the turn drew `h[r]`.
#[verifier::spinoff_prover]
proof fn lemma_held_for(s: SpecServer, w: World, tk: IdPlaces, b: int, h: Seq<Ev>, m: Life, c: ConnId, d: Seq<u8>, r: int)
    requires
        world_ok(s, w),
        heard_ok(s, w),
        id_places_told(s, w, tk, b),
        w.who.contains_key(c),
        life_grows(w.ls[w.who[c]], m),
        ticks_ok(h, m),
        s.hist.is_prefix_of(h),
        s.hist.len() < h.len(),
        h[s.hist.len() as int] is Recv && ev_data(h[s.hist.len() as int]) == d,
        turn_at(s.hist, r),
        names_own(s.slots[c].q, d),
    ensures
        came_for(h, m, s.hist.len() as int),
{
    let (n, t) = (s.hist.len() as int, r - 1);
    assert forall|i: int| t < i <= n implies !(#[trigger] h[i] is Clock) by {
        if i < n {
            assert(s.hist[i] == h[i]);
        }
    }
    assert(s.hist[t] == h[t]);
    lemma_tick_at(h, t, n);
    let x = dcid_of(d)->0;
    assert(dcid_of(d) == Some(x) && own_id(s.slots[c].q, x)) by {
        reveal(names_own);
    }
    if first_kept(s.slots[c].q, x) {
        lemma_first_for(s, w, h, m, c, r, x);
    } else {
        lemma_draw_for(s, w, tk, b, h, m, c, x);
    }
}

/// What `lemma_taken_for` rests on: the lives before and after the unit `u`, and the datagram it handled.
#[verifier::opaque]
spec fn taken_ready(s: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, b: int, h: Seq<Ev>, ls: Seq<Life>) -> bool {
    &&& world_ok(s, r.0)
    &&& heard_ok(s, r.0)
    &&& id_places_told(s, r.0, r.2, b)
    &&& sends_new(s, new, r.0, led_next(s, u, new, p, r).0)
    &&& grows(r.0.ls, ls)
    &&& grows(led_next(s, u, new, p, r).0.ls, ls)
    &&& (forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]))
    &&& s.hist.is_prefix_of(h)
    &&& s.hist.len() < h.len()
    &&& (u matches Unit::Datagram { d, .. } && h[s.hist.len() as int] is Recv && ev_data(h[s.hist.len() as int]) == d)
    &&& turn_at(s.hist, p.0)
    &&& led_next(s, u, new, p, r).0.owner.contains_key(s.hist.len() as int)
}

/// What the unit `u` took is the life's it went to.
#[verifier::spinoff_prover]
proof fn lemma_taken_for(s: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, b: int, h: Seq<Ev>, ls: Seq<Life>)
    requires
        taken_ready(s, u, new, p, r, b, h, ls),
    ensures
        ({
            let n = s.hist.len() as int;
            let j = led_next(s, u, new, p, r).0.owner[n];
            0 <= j < ls.len() && came_for(h, ls[j], n)
        }),
{
    hide(delivered);
    hide(came_for);
    reveal(taken_ready);
    let (w, w2) = (r.0, led_next(s, u, new, p, r).0);
    let n = s.hist.len() as int;
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(!w.owner.contains_key(n));
    let v = dgram_next(s, u, new, w);
    assert(w2.owner == v.owner && w2.who == v.who && w2.ls.len() == v.ls.len()) by {
        reveal(led_next);
        crate::h3_told::lemma_moved(s, u, new, w);
        reveal(moved_next);
    }
    match shell_route(s, d, from) {
        SpecRoute::Existing(c) if s.slots.contains_key(c) && delivered(s, c, d, from, now, rnd, new) => {
            assert(w.who.dom().contains(c));
            let j = w.who[c];
            assert(w2.owner[n] == j);
            assert(life_grows(w.ls[j], ls[j]));
            lemma_delivered_own(s, c, d, from, now, rnd, new);
            lemma_held_for(s, w, r.2, b, h, ls[j], c, d, p.0);
        },
        SpecRoute::NewInitial if new.slots != s.slots => {
            let j = w.ls.len() as int;
            assert(w2.owner[n] == j);
            lemma_new_born(s, u, new, p, r, j);
            lemma_born_for(s, w2.ls[j], ls[j], h);
        },
        _ => {},
    }
}

proof fn lemma_delivered_own(s: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand, new: SpecServer)
    requires
        delivered(s, c, d, from, now, rnd, new),
    ensures
        names_own(s.slots[c].q, d),
{
}

/// The datagram that began a life.
proof fn lemma_born_for(s: SpecServer, l: Life, m: Life, h: Seq<Ev>)
    requires
        begun_as(s, l),
        life_grows(l, m),
    ensures
        came_for(h, m, s.hist.len() as int),
{
    assert(m.acts.take(l.acts.len() as int)[0] == l.acts[0]);
}

/// The facts of unit `k` that this rests on.
#[verifier::spinoff_prover]
proof fn lemma_step_for(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        lives_are(run, units, ls),
    ensures
        world_ok(run[k], led_of(run, units, k).0),
        heard_ok(run[k], led_of(run, units, k).0),
        id_places_told(run[k], led_of(run, units, k).0, led_of(run, units, k).2, drawn_to(run, units, k)),
        sends_new(run[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0),
        grows(led_of(run, units, k).0.ls, ls),
        grows(led_of(run, units, k + 1).0.ls, ls),
        turn_at(run[k].hist, place_of(run, units, k).0),
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_later(h, cfg, run, units, k, units.len() as int);
    lemma_later(h, cfg, run, units, k + 1, units.len() as int);
    lemma_turn_at(run[k].hist, units[k], place_of(run, units, k));
    reveal(later);
    reveal(lives_are);
    lemma_wrote_upto(h, cfg, run, units, k);
    reveal(led_at);
}

/// `ticks_ok` of every life.
#[verifier::opaque]
spec fn all_tick(h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j])
}

/// The unit `u` handled the datagram that event `n` is.
#[verifier::opaque]
spec fn handled(h: Seq<Ev>, u: Unit, n: int) -> bool {
    u matches Unit::Datagram { d, .. } && h[n] is Recv && ev_data(h[n]) == d
}

/// The datagram a unit handled came for the life it is given to.
#[verifier::spinoff_prover]
proof fn lemma_for_dgram(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        lives_are(run, units, ls),
        all_tick(h, ls),
        run[i].hist.is_prefix_of(h),
        run[i].hist.len() < h.len(),
        handled(h, units[i], run[i].hist.len() as int),
        led_of(run, units, i + 1).0.owner.contains_key(run[i].hist.len() as int),
    ensures
        0 <= led_of(run, units, i + 1).0.owner[run[i].hist.len() as int] < ls.len(),
        came_for(h, ls[led_of(run, units, i + 1).0.owner[run[i].hist.len() as int]], run[i].hist.len() as int),
{
    hide(server_ok_run);
    hide(came_for);
    hide(world_ok);
    hide(id_places_told);
    hide(sends_new);
    hide(grows);
    hide(led_of);
    let (s, u, new, p, r) = (run[i], units[i], run[i + 1], place_of(run, units, i), led_of(run, units, i));
    assert(units[i] is Datagram) by {
        reveal(handled);
    }
    lemma_step_for(h, cfg, run, units, i, ls);
    let r2 = led_next(s, u, new, p, r);
    assert(led_of(run, units, i + 1) == r2) by {
        reveal_with_fuel(led_of, 2);
    }
    assert(taken_ready(s, u, new, p, r, drawn_to(run, units, i), h, ls)) by {
        reveal(taken_ready);
        reveal(all_tick);
        reveal(handled);
    }
    lemma_taken_for(s, u, new, p, r, drawn_to(run, units, i), h, ls);
}

/// The unit that received a datagram handled it or dropped it.
#[verifier::spinoff_prover]
proof fn lemma_got_by(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_step(old, u, new),
        old.hist.len() < new.hist.len(),
        new.hist[old.hist.len() as int] is Recv,
    ensures
        u is Dropped || (u matches Unit::Datagram { d, .. } && ev_data(new.hist[old.hist.len() as int]) == d),
{
    hide(dispatch_ok);
    hide(unit_step);
    lemma_unit_adds(old, u, new);
}

/// The same of a unit of a run, by the run's last history.
#[verifier::spinoff_prover]
proof fn lemma_got_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].hist.len() < run[i + 1].hist.len(),
        h[run[i].hist.len() as int] is Recv,
    ensures
        units[i] is Dropped || handled(h, units[i], run[i].hist.len() as int),
        run[i].hist.is_prefix_of(h),
        run[i].hist.len() < h.len(),
{
    hide(unit_step);
    hide(first_view);
    hide(unit_turn);
    crate::taken::lemma_prefix(h, cfg, run, units, i);
    crate::taken::lemma_prefix(h, cfg, run, units, i + 1);
    assert(run[i + 1].hist[run[i].hist.len() as int] == h[run[i].hist.len() as int]);
    assert(unit_ok(run[i], units[i], run[i + 1]));
    lemma_got_by(run[i], units[i], run[i + 1]);
    reveal(handled);
}

/// A datagram that was dropped is given to no life.
#[verifier::spinoff_prover]
proof fn lemma_for_none(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Dropped,
    ensures
        !led_of(run, units, i + 1).0.owner.contains_key(run[i].hist.len() as int),
{
    hide(server_ok_run);
    let (p, r, e) = (place_of(run, units, i), led_of(run, units, i), run[i].hist.len() as int);
    assert(led_of(run, units, i + 1) == led_next(run[i], units[i], run[i + 1], p, r));
    lemma_led_heard(h, cfg, run, units, i);
    if led_of(run, units, i + 1).0.owner.contains_key(e) {
        lemma_owner_back(run[i], units[i], run[i + 1], p, r, e);
    }
}

/// The datagram a unit received came for the life it is given to.
#[verifier::spinoff_prover]
proof fn lemma_for_got(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        lives_are(run, units, ls),
        all_tick(h, ls),
        run[i].hist.len() < run[i + 1].hist.len(),
        h[run[i].hist.len() as int] is Recv,
        led_of(run, units, i + 1).0.owner.contains_key(run[i].hist.len() as int),
    ensures
        0 <= led_of(run, units, i + 1).0.owner[run[i].hist.len() as int] < ls.len(),
        came_for(h, ls[led_of(run, units, i + 1).0.owner[run[i].hist.len() as int]], run[i].hist.len() as int),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(came_for);
    hide(led_of);
    lemma_got_in(h, cfg, run, units, i);
    if units[i] is Dropped {
        lemma_for_none(h, cfg, run, units, i);
    } else {
        lemma_for_dgram(h, cfg, run, units, i, ls);
    }
}

/// At every view.
#[verifier::spinoff_prover]
pub proof fn lemma_for_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
    ensures
        all_for(h, ls, led_of(run, units, k).0.owner),
    decreases k,
{
    hide(server_ok_run);
    reveal(all_for);
    if k > 0 {
        let i = k - 1;
        lemma_for_upto(h, cfg, run, units, i, ls);
        let (s, new) = (run[i], run[k]);
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        assert(unit_ok(s, units[i], new)) by {
            lemma_led_step(h, cfg, run, units, i);
        }
        lemma_led_heard(h, cfg, run, units, k);
        lemma_unit_adds(s, units[i], new);
        crate::taken::lemma_prefix(h, cfg, run, units, k);
        assert forall|e: int| #[trigger] w2.owner.contains_key(e) && 0 <= e < h.len() && h[e] is Recv implies 0 <= w2.owner[e] < ls.len()
            && came_for(h, ls[w2.owner[e]], e) by {
            assert(e < new.hist.len() && new.hist[e] == h[e]);
            if e < s.hist.len() {
                lemma_owner_back(s, units[i], new, place_of(run, units, i), led_of(run, units, i), e);
                assert(w.owner.contains_key(e));
            } else {
                assert(e == s.hist.len());
                assert(all_tick(h, ls)) by {
                    reveal(all_tick);
                }
                lemma_for_got(h, cfg, run, units, i, ls);
            }
        }
    }
}

/// A unit gives a life only what is new, and one that drops its datagram gives none.
pub proof fn lemma_owner_back(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, e: int)
    requires
        led_next(old, u, new, p, r).0.owner.contains_key(e),
        e < old.hist.len() || u is Dropped,
    ensures
        r.0.owner.contains_key(e),
        led_next(old, u, new, p, r).0.owner[e] == r.0.owner[e],
{
    reveal(led_next);
    crate::h3_told::lemma_moved(old, u, new, r.0);
    reveal(moved_next);
}

/// What a life received is no more than what came for it.
proof fn lemma_recv_for(h: Seq<Ev>, ls: Seq<Life>, o: Map<int, int>, j: int, n: int, to: Addr)
    requires
        all_for(h, ls, o),
        0 <= j < ls.len(),
    ensures
        recv_by(h, o, j, n, to) <= bytes_for(h, ls[j], n as nat, to),
    decreases n,
{
    if 0 < n <= h.len() {
        lemma_recv_for(h, ls, o, j, n - 1, to);
        reveal(all_for);
    }
}

/// The limit by what a life received is the limit by what came for it.
#[verifier::spinoff_prover]
proof fn lemma_kept_for(h: Seq<Ev>, cfg: SpecConfig, o: Map<int, int>, ls: Seq<Life>, j: int)
    requires
        all_for(h, ls, o),
        lives_lawful(h, o, ls),
        0 <= j < ls.len(),
    ensures
        amp_kept(h, cfg, ls[j]),
        echoes_kept(h, ls[j]),
        closes_kept(h, ls[j]),
{
    reveal(lives_lawful);
    assert forall|i: int| 0 <= i < ls[j].acts.len() implies echoes_ok(h, ls[j].acts.take(i), #[trigger] ls[j].acts[i]) by {
        assert(sent_lawful(h, o, j, ls[j].acts.take(i), ls[j].acts[i]));
        if !(ls[j].acts[i] is Sent) {
            reveal(echoes_ok);
        }
    }
    assert forall|i: int| 0 <= i < ls[j].acts.len() implies ((#[trigger] ls[j].acts[i]) matches Act::Sent { at, .. } ==> amp_ok(h, cfg, ls[j], ls[j].acts.take(i), at)) by {
        if let Act::Sent { at, .. } = ls[j].acts[i] {
            assert(sent_lawful(h, o, j, ls[j].acts.take(i), ls[j].acts[i]));
            lemma_recv_for(h, ls, o, j, at, ev_peer(h[at]));
        }
    }
    lemma_closes_for(h, o, ls, j);
}

/// A datagram that is a life's came for it.
#[verifier::spinoff_prover]
proof fn lemma_closes_for(h: Seq<Ev>, o: Map<int, int>, ls: Seq<Life>, j: int)
    requires
        all_for(h, ls, o),
        lives_lawful(h, o, ls),
        0 <= j < ls.len(),
    ensures
        closes_kept(h, ls[j]),
{
    reveal(lives_lawful);
    let l = ls[j];
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { at, .. } ==> closed_by_us(h, l.acts.take(i)) is Some
        ==> heard_since(h, l, l.acts.take(i), at)) by {
        if let Act::Sent { at, .. } = l.acts[i] {
            let a = l.acts.take(i);
            assert(sent_lawful(h, o, j, a, l.acts[i]));
            if closed_by_us(h, a) is Some {
                let r = choose|r: int| last_sent(a) < r < at && 0 <= r < h.len() && (#[trigger] h[r]) is Recv && o.contains_key(r) && o[r] == j;
                assert(came_for(h, l, r)) by {
                    reveal(all_for);
                }
            }
        }
    }
}

/// `amp_kept`.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_amp(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        amp_kept(h, cfg, ls[j]),
        echoes_kept(h, ls[j]),
        closes_kept(h, ls[j]),
{
    hide(server_ok_run);
    let n = units.len() as int;
    lemma_amps_upto(h, cfg, run, units, n);
    lemma_for_upto(h, cfg, run, units, n, ls);
    reveal(lives_are);
    lemma_kept_for(h, cfg, led_of(run, units, n).0.owner, ls, j);
}

} // verus!
