//! The silent server: `server_ok` accepts a server that answers nothing, whatever it receives.
//!
//! - `lemma_silent_deaf` (finding MC-1): over the empty table `boot` builds, every history of received datagrams, clock
//!   reads and random pools with no `Sent` at all is accepted, unless a datagram asks for Version Negotiation. The way
//!   in is `Unit::Dropped`, whose `pool` is any sequence and not the one drawn: an all-zero pool is always `starved`.
//! - `lemma_silent_mute` (finding MC-2): with `run_ok`'s first table, which nothing constrains, not even that.
//! - `lemma_stop_dead` (MC-1 from any state): after any history the statement accepts, handshakes done and requests
//!   whole, the server may go deaf for good. No unit is ever required to run, so no timer, no backlog, no transmit.
//! - `lemma_silent_turn`: the same against all of `Server::turn`'s ensures over the history, not `server_ok` alone.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::compose::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::wake::*;
#[cfg(verus_keep_ghost)]
use quic::api::route::route_empty;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::codes::{MIN_SHORT_PACKET, RESET_TOKEN_LEN};
#[cfg(verus_keep_ghost)]
use quic::route::{find_key, ConnId, SpecRoute, SpecTable};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecRand;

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

/// What `Io` can hand a server, and nothing the server did: no `Sent` among it. A received datagram's `now` is
/// anything (finding MC-3: no clause ties it to the clock).
pub open spec fn heard(h: Seq<Ev>, i: int) -> bool {
    match h[i] {
        Ev::Recv { bytes, .. } => bytes.len() <= MAX_RECV,
        Ev::Clock { read, now, slept: None } => now == if read > clock_after(h.take(i)) { read } else { clock_after(h.take(i)) },
        Ev::Rand { .. } => true,
        Ev::DfRequested { .. } => true,
        _ => false,
    }
}

/// `h` is a boot and then only what the server heard: it never sent a byte.
pub open spec fn mute(h: Seq<Ev>, cfg: SpecConfig) -> bool {
    &&& h.len() >= 1 && h[0] == (Ev::Start { cfg })
    &&& forall|i: int| 1 <= i < h.len() ==> #[trigger] heard(h, i)
}

/// No datagram of `h` asks for Version Negotiation under table `t`.
pub open spec fn no_vn(h: Seq<Ev>, t: SpecTable) -> bool {
    forall|i: int|
        0 <= i < h.len() ==> (#[trigger] h[i] matches Ev::Recv { bytes, .. } ==> !(route_spec(t, bytes) is VersionNegotiation))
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
    }
}

pub open spec fn zeros() -> Seq<u8> {
    Seq::new(crate::io::RAND_POOL as nat, |i: int| 0u8)
}

/// The all-zero pool is starved for every table: each candidate equals another.
pub proof fn lemma_zeros_starved(t: SpecTable, od: Option<Seq<u8>>)
    ensures
        starved(zeros(), t, od),
{
    let p = zeros();
    let all = vstd::set_lib::set_int_range(0, n_cands());
    assert forall|c: int| 0 <= c < n_cands() implies bad_cand(p, t, od, c) by {
        let c2 = if c == 0 { 1int } else { 0int };
        assert(cand(p, c2) =~= cand(p, c));
    }
    assert(all.filter(|c: int| bad_cand(p, t, od, c)) =~= all);
    vstd::set_lib::lemma_int_range(0, n_cands());
}

/// One heard event extends an idle server's run.
proof fn lemma_idle_step(h: Seq<Ev>, cfg: SpecConfig, t: SpecTable, run: Seq<SpecServer>, units: Seq<Unit>, e: Ev) -> (r: (
    Seq<SpecServer>,
    Seq<Unit>,
))
    requires
        explained(idle(h, cfg, t), run, units),
        heard(h.push(e), h.len() as int),
        e matches Ev::Recv { bytes, .. } ==> !(route_spec(t, bytes) is VersionNegotiation),
    ensures
        explained(idle(h.push(e), cfg, t), r.0, r.1),
{
    let v = idle(h, cfg, t);
    let new = idle(h.push(e), cfg, t);
    assert(h.push(e).take(h.len() as int) =~= h);
    assert(h.push(e).drop_last() =~= h);
    assert(v.slots.dom() =~= Set::<ConnId>::empty());
    match e {
        Ev::Recv { now, from, bytes } => {
            if route_spec(t, bytes) is NewInitial {
                lemma_zeros_starved(t, draw_od(t, bytes));
                lemma_unit_preserves_dropped(v, run, units, bytes, from, now, zeros(), new);
                (run.push(new), units.push(Unit::Dropped { d: bytes, from, now, pool: zeros() }))
            } else {
                let rnd = SpecRand { conn: Seq::empty(), refeed: Seq::empty(), complete: Seq::empty(), tls: Seq::empty() };
                lemma_unit_preserves_datagram(v, run, units, bytes, from, now, rnd, new);
                (run.push(new), units.push(Unit::Datagram { d: bytes, from, now, rnd }))
            }
        },
        _ => {
            lemma_unit_preserves_observe(v, run, units, e, new);
            (run.push(new), units.push(Unit::Observe { e }))
        },
    }
}

/// A run explaining a mute history from first table `t`.
pub proof fn lemma_mute_run(h: Seq<Ev>, cfg: SpecConfig, t: SpecTable) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        mute(h, cfg),
        no_vn(h, t),
    ensures
        explained(idle(h, cfg, t), r.0, r.1),
    decreases h.len(),
{
    if h.len() == 1 {
        let s0 = idle(h, cfg, t);
        assert(h =~= seq![Ev::Start { cfg }]);
        lemma_boot_run(cfg, s0);
        reveal(explained);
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
        assert forall|i: int| 0 <= i < g.len() implies (#[trigger] g[i] matches Ev::Recv { bytes, .. } ==> !(route_spec(
            t,
            bytes,
        ) is VersionNegotiation)) by {
            assert(g[i] == h[i]);
        }
        let (run, units) = lemma_mute_run(g, cfg, t);
        lemma_idle_step(g, cfg, t, run, units, e)
    }
}

/// MC-1: `server_ok` accepts every history without a `Sent`, from the empty table `boot` builds: a client Initial, a
/// whole handshake, any number of complete requests, none ever answered.
pub proof fn lemma_silent_deaf(h: Seq<Ev>, cfg: SpecConfig)
    requires
        mute(h, cfg),
        no_vn(h, route_empty()),
    ensures
        server_ok(h, cfg),
{
    let (run, units) = lemma_mute_run(h, cfg, route_empty());
    lemma_explained_server_ok(idle(h, cfg, route_empty()), run, units);
}

/// The last 16 bytes of every datagram of `h`, as reset tokens of a connection the server never had.
pub open spec fn tails(h: Seq<Ev>) -> Seq<(Seq<u8>, ConnId)>
    decreases h.len(),
{
    if h.len() == 0 {
        Seq::empty()
    } else {
        match h.last() {
            Ev::Recv { bytes, .. } if bytes.len() >= MIN_SHORT_PACKET => tails(h.drop_last()).push(
                (bytes.subrange(bytes.len() - RESET_TOKEN_LEN, bytes.len() as int), 0),
            ),
            _ => tails(h.drop_last()),
        }
    }
}

proof fn lemma_find_some(s: Seq<(Seq<u8>, ConnId)>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        find_key(s, s[i].0) is Some,
    decreases s.len(),
{
    if s[0].0 != s[i].0 {
        assert(s.skip(1)[i - 1] == s[i]);
        lemma_find_some(s.skip(1), i - 1);
    }
}

proof fn lemma_tails_has(h: Seq<Ev>, i: int) -> (j: int)
    requires
        0 <= i < h.len(),
        h[i] matches Ev::Recv { bytes, .. } && bytes.len() >= MIN_SHORT_PACKET,
    ensures
        0 <= j < tails(h).len(),
        h[i] matches Ev::Recv { bytes, .. } && tails(h)[j].0 == bytes.subrange(
            bytes.len() - RESET_TOKEN_LEN,
            bytes.len() as int,
        ),
    decreases h.len(),
{
    if i == h.len() - 1 {
        tails(h).len() - 1
    } else {
        assert(h.drop_last()[i] == h[i]);
        let j = lemma_tails_has(h.drop_last(), i);
        assert(tails(h)[j] == tails(h.drop_last())[j]);
        j
    }
}

/// MC-2: with `run_ok`'s first table, which is any table, `server_ok` accepts every history without a `Sent`: the
/// datagrams that ask for Version Negotiation are "resets" of a connection that never was.
pub proof fn lemma_silent_mute(h: Seq<Ev>, cfg: SpecConfig)
    requires
        mute(h, cfg),
    ensures
        server_ok(h, cfg),
{
    let t = SpecTable { cids: Seq::empty(), tokens: tails(h), conns: Seq::empty() };
    assert forall|i: int| 0 <= i < h.len() implies (#[trigger] h[i] matches Ev::Recv { bytes, .. } ==> !(route_spec(
        t,
        bytes,
    ) is VersionNegotiation)) by {
        if let Ev::Recv { bytes, .. } = h[i] {
            if bytes.len() >= MIN_SHORT_PACKET {
                let j = lemma_tails_has(h, i);
                lemma_find_some(t.tokens, j);
            }
        }
    }
    let (run, units) = lemma_mute_run(h, cfg, t);
    lemma_explained_server_ok(idle(h, cfg, t), run, units);
}

/// The same against what `Server::turn` ensures over its views: a turn that receives `d` and answers nothing meets
/// every clause (its memory and its ticks are 0).
pub proof fn lemma_silent_turn(h: Seq<Ev>, cfg: SpecConfig, read: u64, pool: Seq<u8>, d: Seq<u8>, from: Addr)
    requires
        mute(h, cfg),
        no_vn(h, route_empty()),
        d.len() <= MAX_RECV,
        !(route_spec(route_empty(), d) is VersionNegotiation),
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
        }
    }
    assert forall|i: int| 0 <= i < h1.len() implies (#[trigger] h1[i] matches Ev::Recv { bytes, .. } ==> !(route_spec(
        route_empty(),
        bytes,
    ) is VersionNegotiation)) by {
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

/// What a deaf server in view `v` hears: clock reads, random pools, and datagrams for a connection it has (by its
/// connection ID) or for a new one.
pub open spec fn unheard(v: SpecServer, g: Seq<Ev>, i: int) -> bool {
    match g[i] {
        Ev::Recv { bytes, .. } => bytes.len() <= MAX_RECV && (route_spec(v.route, bytes) is Existing || route_spec(
            v.route,
            bytes,
        ) is NewInitial),
        Ev::Clock { read, now, slept: None } => now == if read > later_clock(v.last_now, g.take(i)) {
            read
        } else {
            later_clock(v.last_now, g.take(i))
        },
        Ev::Rand { .. } => true,
        _ => false,
    }
}

/// MC-1 from any state: a run that explains a history up to view `v` also explains it followed by anything the server
/// hears and ignores, its connections, requests and timers left as they are however late it gets.
pub proof fn lemma_stop_dead(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, g: Seq<Ev>) -> (r: (
    Seq<SpecServer>,
    Seq<Unit>,
))
    requires
        explained(v, run, units),
        v.slots.dom().len() <= quic::route::MAX_CONNS,
        forall|i: int| 0 <= i < g.len() ==> #[trigger] unheard(v, g, i),
    ensures
        explained(deaf(v, g), r.0, r.1),
        server_ok(v.hist + g, v.cfg),
        deaf(v, g).slots == v.slots,
        deaf(v, g).timers == v.timers,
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
        let a = deaf(v, g0);
        let b = deaf(v, g);
        assert(unheard(v, g, g.len() - 1));
        assert(g.take(g.len() - 1) =~= g0);
        assert(b.hist =~= a.hist.push(e));
        let u = match e {
            Ev::Recv { now, from, bytes } => {
                lemma_zeros_starved(v.route, draw_od(v.route, bytes));
                lemma_unit_preserves_dropped(a, run1, units1, bytes, from, now, zeros(), b);
                Unit::Dropped { d: bytes, from, now, pool: zeros() }
            },
            _ => {
                lemma_unit_preserves_observe(a, run1, units1, e, b);
                Unit::Observe { e }
            },
        };
        lemma_explained_server_ok(b, run1.push(b), units1.push(u));
        (run1.push(b), units1.push(u))
    }
}

/// MC-3: a received datagram's time is nobody's: the clock reads 1000, then a datagram is received at 5, then one at the
/// end of time. Timer and backlog units carry such a time too, and leave it out of the history altogether.
pub proof fn lemma_time_is_free(cfg: SpecConfig, from: Addr)
    ensures
        server_ok(
            seq![
                Ev::Start { cfg },
                Ev::Clock { read: 1000, now: 1000, slept: None },
                Ev::Recv { now: 5, from, bytes: Seq::empty() },
                Ev::Recv { now: u64::MAX, from, bytes: Seq::empty() },
            ],
            cfg,
        ),
{
    let h = seq![
        Ev::Start { cfg },
        Ev::Clock { read: 1000, now: 1000, slept: None },
        Ev::Recv { now: 5, from, bytes: Seq::empty() },
        Ev::Recv { now: u64::MAX, from, bytes: Seq::empty() },
    ];
    assert(h.take(1) =~= seq![Ev::Start { cfg }]);
    assert(clock_after(h.take(1)) == 0) by {
        reveal_with_fuel(clock_after, 3);
    }
    assert(mute(h, cfg));
    lemma_silent_mute(h, cfg);
}

} // verus!
