//! The silent server: `server_ok` accepts a server that answers nothing, whatever it receives.
//!
//! - `lemma_silent_deaf`: every history of received datagrams, clock reads and random pools with no `Sent` at all is
//!   accepted, if there is a ground to refuse each datagram (`frames::refusable`). Until MC-4 was fixed none was needed.
//! - `lemma_stop_dead` (MC-1 from any state): after any history the statement accepts, handshakes done and requests
//!   whole, the server may stop for good. No unit is ever required to run, so no timer, no backlog, no transmit.
//! - `lemma_silent_turn`: the same against all of `Server::turn`'s ensures over the history, not `server_ok` alone.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::compose::*;
#[cfg(verus_keep_ghost)]
use crate::draws::*;
#[cfg(verus_keep_ghost)]
use crate::dropped::slots_sound;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::wake::*;
#[cfg(verus_keep_ghost)]
use crate::settled::{clocked_ok, lemma_clocked_empty};
#[cfg(verus_keep_ghost)]
use quic::api::route::route_empty;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::route::{ConnId, SpecTable};
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_reset_dcid;

verus! {

/// The server's clock after `h`: the last read's `now` (0 before the first).
pub open spec fn clock_after(h: Seq<Ev>) -> u64
    decreases h.len(),
{
    if h.len() == 0 {
        0
    } else {
        match h.last() {
            Ev::Clock { now, .. } => now,
            _ => clock_after(h.drop_last()),
        }
    }
}

/// Event `i` of `h` is a random pool, whole.
pub open spec fn drew(h: Seq<Ev>, i: int) -> bool {
    0 <= i < h.len() && (h[i] matches Ev::Rand { bytes } && bytes.len() == crate::io::RAND_DRAW)
}

/// The event before the last is a clock read, as `turn` has it: the pool is drawn right after.
pub open spec fn turn_drew(h: Seq<Ev>) -> bool {
    h.len() > 1 && h[h.len() - 2] is Clock
}

/// What `Io` can hand a server, and nothing the server did: no `Sent` among it. A datagram comes at the last time read,
/// just after a pool was drawn.
pub open spec fn heard(h: Seq<Ev>, i: int) -> bool {
    match h[i] {
        Ev::Recv { now, bytes, .. } => bytes.len() <= MAX_RECV && now == clock_after(h.take(i)) && drew(h, i - 1)
            && turn_drew(h.take(i)),
        // with no connection there is no timer to wait for
        Ev::Clock { read, now, slept } => read < crate::io::CLOCK_END && now == (if read > clock_after(h.take(i)) { read } else { clock_after(h.take(i)) }) && (slept matches Some(
            until,
        ) ==> until is None),
        Ev::Rand { .. } => true,
        Ev::DfRequested { .. } => true,
        _ => false,
    }
}

/// No client brings a valid token of ours, for the server sent no Retry, nor a datagram it must make a connection of.
pub open spec fn tokenless(cfg: SpecConfig, e: Ev) -> bool {
    e matches Ev::Recv { now, from, bytes } ==> super::frames::refusable(cfg, bytes, from, now)
}

/// `h` is a boot and then only what the server heard: it never sent a byte.
pub open spec fn mute(h: Seq<Ev>, cfg: SpecConfig) -> bool {
    &&& h.len() >= 1 && h[0] == (Ev::Start { cfg })
    &&& forall|i: int| 1 <= i < h.len() ==> #[trigger] heard(h, i)
    &&& forall|i: int| 0 <= i < h.len() ==> #[trigger] tokenless(cfg, h[i])
}

/// No datagram of `h` asks for Version Negotiation under table `t`, or for a Stateless Reset (RFC 9000 §10.3).
pub open spec fn asks_nothing(h: Seq<Ev>, t: SpecTable) -> bool {
    forall|i: int|
        0 <= i < h.len() ==> (#[trigger] h[i] matches Ev::Recv { bytes, .. } ==> !(route_spec(t, bytes) is VersionNegotiation) && rfc_reset_dcid(bytes) is None)
}

/// The view of a server with no connection.
pub open spec fn idle(h: Seq<Ev>, cfg: SpecConfig, t: SpecTable) -> SpecServer {
    SpecServer {
        cfg,
        slots: Map::empty(),
        route: t,
        timers: Map::empty(),
        backlog: Seq::empty(),
        last_now: clock_after(h),
        hist: h,
        size: 0,
        stop: false,
    }
}

/// The random bytes a datagram's unit gets when no connection ID of its pool, the draw's second, collides.
pub open spec fn work_rand(h: Seq<Ev>) -> quictls::api_spec::qs_view::SpecRand {
    crate::io::rand_of(crate::io::second_of(ev_bytes(h.last())))
}

pub open spec fn ev_bytes(e: Ev) -> Seq<u8> {
    e->Rand_bytes
}

/// A datagram's unit, the first on the draw just made, takes it.
pub proof fn lemma_as_drawn(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, d: Seq<u8>, from: Addr, now: u64, new: SpecServer)
    requires
        h.len() > 0,
        drew(h, h.len() - 1),
        turn_drew(h),
        run.len() == units.len() + 1 && run.last().hist == h,
        taken(run, units, 4 * (h.len() - 1)),
        turn_on(h, new.hist),
    ensures
        clock_read(h),
        ({
            let u = Unit::Datagram { d, from, now, rnd: work_rand(h) };
            &&& exists|at: (int, int)| #[trigger] drew_at(h, u, at)
            &&& exists|q: int| #[trigger] work_drew(h, q, work_rand(h))
            &&& draws_once(run.push(new), units.push(u))
        }),
{
    let bytes = h.last()->Rand_bytes;
    let (p, m) = (crate::io::first_of(bytes), crate::io::second_of(bytes));
    assert(h[h.len() - 2] is Clock);
    assert(p + m =~= bytes);
    lemma_draw_start(h, run, units, p, m);
    assert(work_drew(h, h.len() - 1, work_rand(h))) by {
        lemma_drawn_refl(m);
        assert(half_at(h, h.len() - 1, false, m));
        assert(drawn_pool(m, m));
    }
    lemma_drawn_refl(p);
    lemma_drawn_refl(m);
    assert(quiet_on(h, h)) by {
        assert(h.take(h.len() as int) =~= h);
    }
    lemma_none_drew_refl(run, units);
    lemma_kept_draw(h, run, units, h, run, units);
    lemma_draw_on(h, run, units, h, run, units, 0, 2, p, p, m);
    lemma_draw_unit(h, run, units, 2, p, m, Unit::Datagram { d, from, now, rnd: work_rand(h) }, 1, p, m, new);
}

/// A datagram heard extends an idle server's run.
proof fn lemma_idle_datagram(h: Seq<Ev>, cfg: SpecConfig, t: SpecTable, run: Seq<SpecServer>, units: Seq<Unit>, now: u64, from: Addr, bytes: Seq<u8>)
    -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        t == route_empty(),
        h.len() > 0,
        explained(idle(h, cfg, t), run, units),
        taken(run, units, 4 * (h.len() - 1)),
        heard(h.push(Ev::Recv { now, from, bytes }), h.len() as int),
        tokenless(cfg, Ev::Recv { now, from, bytes }),
        !(route_spec(t, bytes) is VersionNegotiation) && rfc_reset_dcid(bytes) is None,
    ensures
        explained(idle(h.push(Ev::Recv { now, from, bytes }), cfg, t), r.0, r.1),
{
    let e = Ev::Recv { now, from, bytes };
    let v = idle(h, cfg, t);
    let new = idle(h.push(e), cfg, t);
    assert(h.push(e).take(h.len() as int) =~= h);
    assert(h.push(e).drop_last() =~= h);
    assert(v.slots.dom() =~= Set::<ConnId>::empty());
    assert(h.push(e)[h.len() - 1] == h[h.len() - 1]);
    assert(drew(h, h.len() - 1));
    assert(h.push(e)[h.len() as int] == e);
    assert(run.len() == units.len() + 1 && run.last() == v) by {
        reveal(explained);
    }
    lemma_as_drawn(h, run, units, bytes, from, now, new);
    let rnd = work_rand(h);
    if route_spec(t, bytes) is NewInitial {
        crate::theorem::lemma_new_initial(v, bytes, from);
        lemma_initial_ids(bytes, v.route);
        super::frames::lemma_no_load(v, bytes, from, now);
        super::frames::lemma_refused_unasked(v, bytes, from, now, rnd);
    }
    assert(slots_sound(v)) by {
        reveal(slots_sound);
    }
    assert(routes_held(v)) by {
        reveal(routes_held);
    }
    assert(tokens_synced(v)) by {
        reveal(tokens_synced);
    }
    assert(crate::wake::worked_run(v, Unit::Datagram { d: bytes, from, now, rnd }, new)) by {
        reveal(crate::wake::routed_run);
    }
    lemma_unit_preserves_datagram(v, run, units, bytes, from, now, rnd, new);
    (run.push(new), units.push(Unit::Datagram { d: bytes, from, now, rnd }))
}

/// One heard event extends an idle server's run.
proof fn lemma_idle_step(h: Seq<Ev>, cfg: SpecConfig, t: SpecTable, run: Seq<SpecServer>, units: Seq<Unit>, e: Ev) -> (r: (
    Seq<SpecServer>,
    Seq<Unit>,
))
    requires
        t == route_empty(),
        h.len() > 0,
        explained(idle(h, cfg, t), run, units),
        heard(h.push(e), h.len() as int),
        tokenless(cfg, e),
        e matches Ev::Recv { bytes, .. } ==> !(route_spec(t, bytes) is VersionNegotiation) && rfc_reset_dcid(bytes) is None && taken(run, units, 4 * (h.len() - 1)),
    ensures
        explained(idle(h.push(e), cfg, t), r.0, r.1),
        !(e is Recv) ==> taken(r.0, r.1, 4 * h.len() as int),
{
    match e {
        Ev::Recv { now, from, bytes } => lemma_idle_datagram(h, cfg, t, run, units, now, from, bytes),
        _ => {
            let v = idle(h, cfg, t);
            let new = idle(h.push(e), cfg, t);
            assert(h.push(e).take(h.len() as int) =~= h);
            assert(h.push(e).drop_last() =~= h);
            assert(slots_sound(v)) by {
                reveal(slots_sound);
            }
            if let Ev::Clock { slept, .. } = e {
                lemma_clocked_empty(v, slept);
            }
            lemma_unit_preserves_observe(v, run, units, e, new);
            (run.push(new), units.push(Unit::Observe { e }))
        },
    }
}

/// A run explaining a mute history from the table `boot` builds, `t`.
pub proof fn lemma_mute_run(h: Seq<Ev>, cfg: SpecConfig, t: SpecTable) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        mute(h, cfg),
        asks_nothing(h, t),
        t == route_empty(),
    ensures
        explained(idle(h, cfg, t), r.0, r.1),
        !(h.last() is Recv) ==> taken(r.0, r.1, 4 * (h.len() - 1)),
    decreases h.len(),
{
    if h.len() == 1 {
        let s0 = idle(h, cfg, t);
        assert(h =~= seq![Ev::Start { cfg }]);
        assert(h.drop_last() =~= Seq::<Ev>::empty());
        assert(clock_after(h) == 0) by {
            reveal_with_fuel(clock_after, 2);
        }
        lemma_boot_run(cfg, s0);
        reveal(explained);
        lemma_draws_none(seq![s0]);
        (seq![s0], Seq::empty())
    } else {
        let g = h.drop_last();
        let e = h.last();
        assert(g.push(e) =~= h);
        assert(heard(h, h.len() - 1));
        assert forall|i: int| 1 <= i < g.len() implies #[trigger] heard(g, i) by {
            assert(heard(h, i));
            assert(g.take(i) =~= h.take(i));
        }
        assert forall|i: int| 0 <= i < g.len() implies #[trigger] tokenless(cfg, g[i]) by {
            assert(tokenless(cfg, h[i]));
        }
        assert(tokenless(cfg, h[h.len() - 1]));
        assert forall|i: int| 0 <= i < g.len() implies (#[trigger] g[i] matches Ev::Recv { bytes, .. } ==> !(route_spec(
            t,
            bytes,
        ) is VersionNegotiation) && rfc_reset_dcid(bytes) is None) by {
            assert(g[i] == h[i]);
        }
        let (run, units) = lemma_mute_run(g, cfg, t);
        if e is Recv {
            assert(drew(h, h.len() - 2));
            assert(g.last() == h[h.len() - 2]);
        }
        lemma_idle_step(g, cfg, t, run, units, e)
    }
}

/// `server_ok` accepts every history without a `Sent`, the clocks and pools as they must be, if there is a ground to refuse
/// each datagram (RFC 9000 §5.2.2). What is left of MC-1 is `lemma_stop_dead`.
pub proof fn lemma_silent_deaf(h: Seq<Ev>, cfg: SpecConfig)
    requires
        mute(h, cfg),
        asks_nothing(h, route_empty()),
    ensures
        server_ok(h, cfg),
{
    let (run, units) = lemma_mute_run(h, cfg, route_empty());
    lemma_explained_server_ok(idle(h, cfg, route_empty()), run, units);
}

/// The same against what `Server::turn` ensures over its views: a turn that receives `d` and answers nothing meets
/// every clause (its memory and its ticks are 0).
pub proof fn lemma_silent_turn(h: Seq<Ev>, cfg: SpecConfig, read: u64, pool: Seq<u8>, d: Seq<u8>, from: Addr)
    requires
        read < crate::io::CLOCK_END,
        mute(h, cfg),
        asks_nothing(h, route_empty()),
        pool.len() == crate::io::RAND_DRAW,
        d.len() <= MAX_RECV,
        read < u64::MAX,
        !(route_spec(route_empty(), d) is VersionNegotiation) && rfc_reset_dcid(d) is None,
        super::frames::refusable(cfg, d, from, if read > clock_after(h) { read } else { clock_after(h) }),
    ensures
        ({
            let now = if read > clock_after(h) { read } else { clock_after(h) };
            let h1 = h.push(Ev::Clock { read, now, slept: None }).push(Ev::Rand { bytes: pool }).push(Ev::Recv { now, from, bytes: d });
            let s = idle(h, cfg, route_empty());
            let r = idle(h1, cfg, route_empty());
            &&& server_ok(s.hist, cfg) && server_ok(r.hist, cfg)
            &&& turn_events_ok(s.hist, r.hist, s.last_now)
            &&& timers_armed(r)
            &&& !crate::units::timer_due(s, now)
            &&& mem_ok(r)
        }),
{
    let now = if read > clock_after(h) { read } else { clock_after(h) };
    let e1 = Ev::Clock { read, now, slept: None };
    let e2 = Ev::Rand { bytes: pool };
    let e3 = Ev::Recv { now, from, bytes: d };
    let ha = h.push(e1);
    let hb = ha.push(e2);
    let h1 = hb.push(e3);
    let n = h.len() as int;
    assert(ha.take(n) =~= h);
    assert forall|i: int| 1 <= i < h1.len() implies #[trigger] heard(h1, i) by {
        if i < n {
            assert(heard(h, i));
            assert(h1.take(i) =~= h.take(i));
        } else if i == n {
            assert(h1.take(i) =~= h);
        } else if i == n + 2 {
            assert(h1.take(i) =~= hb);
            assert(hb.drop_last() =~= ha);
            assert(clock_after(ha) == now);
            assert(h1[n + 1] == e2);
            assert(hb[n] is Clock);
        }
    }
    assert forall|i: int| 0 <= i < h1.len() implies #[trigger] tokenless(cfg, h1[i]) by {
        if i < n {
            assert(tokenless(cfg, h[i]));
            assert(h1[i] == h[i]);
        }
    }
    assert forall|i: int| 0 <= i < h1.len() implies (#[trigger] h1[i] matches Ev::Recv { bytes, .. } ==> !(route_spec(
        route_empty(),
        bytes,
    ) is VersionNegotiation) && rfc_reset_dcid(bytes) is None) by {
        if i < n {
            assert(h1[i] == h[i]);
        }
    }
    lemma_silent_deaf(h, cfg);
    lemma_silent_deaf(h1, cfg);
    assert(h1.take(n) =~= h);
    assert(idle(h1, cfg, route_empty()).slots.dom() =~= Set::<ConnId>::empty());
}

/// The view after a server in view `v` went deaf and heard `g`.
pub open spec fn deaf(v: SpecServer, g: Seq<Ev>) -> SpecServer {
    let h = v.hist + g;
    SpecServer { hist: h, last_now: later_clock(v.last_now, g), ..v }
}

/// The clock after `g`, from `t`.
pub open spec fn later_clock(t: u64, g: Seq<Ev>) -> u64
    decreases g.len(),
{
    if g.len() == 0 {
        t
    } else {
        match g.last() {
            Ev::Clock { now, .. } => now,
            _ => later_clock(t, g.drop_last()),
        }
    }
}

/// What a server in view `v` that has stopped hears: clock reads, random pools, and datagrams for a new connection.
/// It says it waited only where it had nothing to do (`at_rest`, clause E2).
pub open spec fn unheard(v: SpecServer, g: Seq<Ev>, i: int) -> bool {
    match g[i] {
        Ev::Recv { now, from, bytes } => bytes.len() <= MAX_RECV && shell_route(v, bytes, from) is NewInitial && now == later_clock(
            v.last_now,
            g.take(i),
        ) && drew(g, i - 1) && turn_drew(v.hist + g.take(i)) && super::frames::refusable(v.cfg, bytes, from, now) && initial_adm(
            v,
            bytes,
            from,
            now,
        ) is New && !v.stop,
        Ev::Clock { read, now, slept } => read < crate::io::CLOCK_END && now == (if read > later_clock(v.last_now, g.take(i)) {
            read
        } else {
            later_clock(v.last_now, g.take(i))
        }) && clocked_ok(deaf(v, g.take(i)), slept) && (slept is Some ==> crate::requests::at_rest(deaf(v, g.take(i)))),
        Ev::Rand { .. } => true,
        _ => false,
    }
}

/// Where a datagram goes reads the slots and the route table only.
proof fn lemma_deaf_route(v: SpecServer, g: Seq<Ev>, d: Seq<u8>, from: Addr)
    ensures
        shell_route(deaf(v, g), d, from) == shell_route(v, d, from),
{
    let a = deaf(v, g);
    assert forall|i: ConnId| #![trigger taker(a, d, from, i)] #![trigger taker(v, d, from, i)] taker(a, d, from, i) == taker(v, d, from, i) by {}
    assert forall|j: ConnId| #![trigger first_taker(a, d, from, j)] #![trigger first_taker(v, d, from, j)] first_taker(a, d, from, j) == first_taker(v, d, from, j) by {}
    reveal(token_owner);
    if exists|j: ConnId| first_taker(v, d, from, j) {
        let x = choose|j: ConnId| first_taker(v, d, from, j);
        assert(first_taker(a, d, from, x));
        let y = choose|j: ConnId| first_taker(a, d, from, j);
        assert(first_taker(v, d, from, y));
        assert(!(x < y) && !(y < x));
    } else {
        assert forall|j: ConnId| !#[trigger] first_taker(a, d, from, j) by {
            assert(!first_taker(v, d, from, j));
        }
    }
}

/// `lemma_stop_dead`'s step for a datagram: heard and refused.
proof fn lemma_dead_hears(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, g: Seq<Ev>) -> (u: Unit)
    requires
        g.len() > 0 && g.last() is Recv,
        explained(deaf(v, g.drop_last()), run, units),
        v.slots.dom().len() <= quic::route::MAX_CONNS,
        slots_sound(v),
        routes_held(v),
        tokens_synced(v),
        unheard(v, g, g.len() - 1),
        g.len() > 1 && !(g[g.len() - 2] is Recv) ==> taken(run, units, 4 * (v.hist.len() + g.len() - 2)),
    ensures
        explained(deaf(v, g), run.push(deaf(v, g)), units.push(u)),
{
    let g0 = g.drop_last();
    let e = g.last();
    let (a, b) = (deaf(v, g0), deaf(v, g));
    assert(g.take(g.len() - 1) =~= g0);
    assert(b.hist =~= a.hist.push(e));
    let (now, from, bytes) = (e->Recv_now, e->Recv_from, e->Recv_bytes);
    assert(g[g.len() - 2] == a.hist.last());
    assert(b.hist.take(a.hist.len() as int) =~= a.hist && b.hist[a.hist.len() as int] == e);
    assert(run.len() == units.len() + 1 && run.last() == a) by {
        reveal(explained);
    }
    lemma_as_drawn(a.hist, run, units, bytes, from, now, b);
    let rnd = work_rand(a.hist);
    assert(handshakes(a) =~= handshakes(v));
    lemma_deaf_route(v, g0, bytes, from);
    super::frames::lemma_refused_unasked(a, bytes, from, now, rnd);
    assert(slots_sound(a)) by {
        reveal(slots_sound);
    }
    assert(routes_held(a)) by {
        reveal(routes_held);
    }
    assert(tokens_synced(a)) by {
        reveal(tokens_synced);
    }
    assert(crate::wake::worked_run(a, Unit::Datagram { d: bytes, from, now, rnd }, b)) by {
        reveal(crate::wake::routed_run);
    }
    lemma_unit_preserves_datagram(a, run, units, bytes, from, now, rnd, b);
    Unit::Datagram { d: bytes, from, now, rnd }
}

/// `lemma_stop_dead`'s step for a clock read or a random pool.
proof fn lemma_dead_reads(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, g: Seq<Ev>) -> (u: Unit)
    requires
        g.len() > 0 && !(g.last() is Recv),
        explained(deaf(v, g.drop_last()), run, units),
        slots_sound(v),
        unheard(v, g, g.len() - 1),
    ensures
        explained(deaf(v, g), run.push(deaf(v, g)), units.push(u)),
        taken(run.push(deaf(v, g)), units.push(u), 4 * (v.hist.len() + g.len() - 1)),
{
    let (a, b) = (deaf(v, g.drop_last()), deaf(v, g));
    let e = g.last();
    assert(g.take(g.len() - 1) =~= g.drop_last());
    assert(b.hist =~= a.hist.push(e));
    if let Ev::Clock { slept: Some(until), .. } = e {
        assert(crate::requests::at_rest(a) && slots_sound(a)) by {
            reveal(crate::settled::clocked_ok);
        }
    }
    lemma_unit_preserves_observe(a, run, units, e, b);
    Unit::Observe { e }
}

/// MC-1 from any state: a run that explains a history up to view `v` also explains it followed by anything the server
/// hears and refuses, its connections, requests and timers left as they are however late it gets.
#[verifier::spinoff_prover]
pub proof fn lemma_stop_dead(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, g: Seq<Ev>) -> (r: (
    Seq<SpecServer>,
    Seq<Unit>,
))
    requires
        explained(v, run, units),
        v.slots.dom().len() <= quic::route::MAX_CONNS,
        slots_sound(v),
        routes_held(v),
        tokens_synced(v),
        forall|i: int| 0 <= i < g.len() ==> #[trigger] unheard(v, g, i),
    ensures
        explained(deaf(v, g), r.0, r.1),
        server_ok(v.hist + g, v.cfg),
        deaf(v, g).slots == v.slots,
        deaf(v, g).timers == v.timers,
        g.len() > 0 && !(g.last() is Recv) ==> taken(r.0, r.1, 4 * (v.hist.len() + g.len() - 1)),
    decreases g.len(),
{
    if g.len() == 0 {
        assert(v.hist + g =~= v.hist);
        lemma_explained_server_ok(v, run, units);
        (run, units)
    } else {
        let g0 = g.drop_last();
        let e = g.last();
        assert forall|i: int| 0 <= i < g0.len() implies #[trigger] unheard(v, g0, i) by {
            assert(unheard(v, g, i));
            assert(g0.take(i) =~= g.take(i));
        }
        let (run1, units1) = lemma_stop_dead(v, run, units, g0);
        let b = deaf(v, g);
        assert(unheard(v, g, g.len() - 1));
        let u = match e {
            Ev::Recv { .. } => lemma_dead_hears(v, run1, units1, g),
            _ => lemma_dead_reads(v, run1, units1, g),
        };
        lemma_explained_server_ok(b, run1.push(b), units1.push(u));
        (run1.push(b), units1.push(u))
    }
}

} // verus!
