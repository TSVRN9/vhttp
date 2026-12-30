//! The witnesses: concrete runs the statement accepts, and runs it rejects (docs/areas, mastercheck). A rejection says
//! what `server_ok` does promise of a history, whatever run explains it.
//! - `lemma_good_vn`: a client offers a version we do not speak and gets one Version Negotiation packet. Every byte is
//!   given.
//! - `lemma_sent_before_a_client`: until a datagram that can open a connection has come, the server sends nothing but the
//!   Version Negotiation packet or the Stateless Reset a datagram asked for, once, to its sender; the `*_rejects` lemmas are its instances.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::silent::{idle, lemma_mute_run, mute, asks_nothing};
#[cfg(verus_keep_ghost)]
use crate::compose::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::route::route_empty;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::codes::MIN_INITIAL_DATAGRAM;
#[cfg(verus_keep_ghost)]
use quic::header::{rfc_header, LongType, SpecHeader};
#[cfg(verus_keep_ghost)]
use quic::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecRand;
#[cfg(verus_keep_ghost)]
use quic::stateless::{rfc_reset_answer, rfc_reset_dcid, rfc_version_negotiation, spec_vn_bytes};

verus! {

// ---------------------------------------------------------------------------------------------------------------------
// A good run
// ---------------------------------------------------------------------------------------------------------------------

/// A client's first datagram in version 0x1a2a3a4a (reserved, RFC 9000 §15): destination ID a5 x 8, source ID 5a x 4,
/// padded to 1200 bytes. `respond_g.rs`'s `probe`, which the shipped server is run on.
pub open spec fn probe() -> Seq<u8> {
    seq![0xc0u8, 0x1a, 0x2a, 0x3a, 0x4a, 8, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 4, 0x5a, 0x5a, 0x5a, 0x5a]
        + Seq::new(1181, |i: int| 0u8)
}

/// Its answer (RFC 9000 §17.2.1): version 0, the IDs swapped, version 1 supported.
pub open spec fn probe_vn() -> Seq<u8> {
    seq![0xc0u8, 0, 0, 0, 0, 4, 0x5a, 0x5a, 0x5a, 0x5a, 8, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0, 0, 0, 1]
}

pub proof fn lemma_probe()
    ensures
        probe().len() == 1200,
        !opener(probe()),
        route_spec(route_empty(), probe()) == SpecRoute::VersionNegotiation(probe_vn()),
        rfc_version_negotiation(probe()) == Some(probe_vn()),
{
    let d = probe();
    assert(0xc0u8 & 0x80 != 0) by (bit_vector);
    let v = quic::header::spec_version(d);
    assert(v == 0x1a2a3a4au32) by {
        assert(d[1] == 0x1a && d[2] == 0x2a && d[3] == 0x3a && d[4] == 0x4a);
        assert((0x1au8 as u32) << 24 | (0x2au8 as u32) << 16 | (0x3au8 as u32) << 8 | (0x4au8 as u32) == 0x1a2a3a4au32)
            by (bit_vector);
    }
    let dcid = d.subrange(6, 14);
    let scid = d.subrange(15, 19);
    assert(d[5] == 8 && d[14] == 4);
    assert(rfc_header(d, LOCAL_CID_LEN as nat) == Some(SpecHeader::UnsupportedVersion { version: v, dcid, scid }));
    assert((1u32 >> 24u32) as u8 == 0 && (1u32 >> 16u32) as u8 == 0 && (1u32 >> 8u32) as u8 == 0) by (bit_vector);
    assert(spec_vn_bytes(dcid, scid) =~= probe_vn());
}

/// The history of a server that boots, then takes one turn: it reads the clock, draws its pool, receives the probe and
/// answers it.
pub open spec fn vn_run(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool) -> Seq<Ev> {
    vn_hist(cfg, read, pool, from, ok, probe(), probe_vn())
}

/// The same with any datagram and answer.
pub open spec fn vn_hist(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool, d: Seq<u8>, x: Seq<u8>) -> Seq<Ev> {
    seq![
        Ev::Start { cfg },
        Ev::Clock { read, now: read, slept: None },
        Ev::Rand { bytes: pool },
        Ev::Recv { now: read, from, bytes: d },
        Ev::Sent { now: read, to: from, bytes: x, ok },
    ]
}

/// The statement accepts it, from the table `boot` builds, and the turn's events are the ones `turn` promises.
pub proof fn lemma_good_vn(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool)
    requires
        read < crate::io::CLOCK_END,
        pool.len() == crate::io::RAND_DRAW,
    ensures
        server_ok(vn_run(cfg, read, pool, from, ok), cfg),
        turn_events_ok(vn_run(cfg, read, pool, from, ok).take(1), vn_run(cfg, read, pool, from, ok), 0),
{
    lemma_probe();
    lemma_vn_accepted(cfg, read, pool, from, ok, probe(), probe_vn());
}

/// Of the datagram, only what the server makes of it counts.
proof fn lemma_vn_accepted(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool, d: Seq<u8>, x: Seq<u8>)
    requires
        read < crate::io::CLOCK_END,
        pool.len() == crate::io::RAND_DRAW,
        d.len() == 1200,
        !opener(d),
        route_spec(route_empty(), d) == SpecRoute::VersionNegotiation(x),
        rfc_version_negotiation(d) == Some(x),
    ensures
        server_ok(vn_hist(cfg, read, pool, from, ok, d, x), cfg),
        turn_events_ok(vn_hist(cfg, read, pool, from, ok, d, x).take(1), vn_hist(cfg, read, pool, from, ok, d, x), 0),
{
    lemma_vn_explained(vn_hist(cfg, read, pool, from, ok, d, x), cfg, read, pool, from, ok, d, x);
    lemma_vn_events(vn_hist(cfg, read, pool, from, ok, d, x), cfg, read, pool, from, ok, d, x);
}

proof fn lemma_vn_events(h: Seq<Ev>, cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool, d: Seq<u8>, x: Seq<u8>)
    requires
        h == vn_hist(cfg, read, pool, from, ok, d, x),
        pool.len() == crate::io::RAND_DRAW,
        d.len() == 1200,
    ensures
        turn_events_ok(h.take(1), h, 0),
{
}

/// Up to its datagram the history is a mute one.
proof fn lemma_vn_mute(h: Seq<Ev>, cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool, d: Seq<u8>, x: Seq<u8>)
    requires
        read < crate::io::CLOCK_END,
        h == vn_hist(cfg, read, pool, from, ok, d, x),
        pool.len() == crate::io::RAND_DRAW,
    ensures
        mute(h.take(3), cfg),
        super::silent::clock_after(h.take(3)) == read,
        h.take(3).last() == (Ev::Rand { bytes: pool }),
{
    let g = h.take(3);
    assert(h.take(1).drop_last() =~= Seq::<Ev>::empty());
    assert forall|i: int| 1 <= i < g.len() implies #[trigger] super::silent::heard(g, i) by {
        assert(g.take(1) =~= h.take(1));
        reveal_with_fuel(super::silent::clock_after, 3);
        assert(h.take(1).last() == h[0]);
        assert(super::silent::clock_after(h.take(1)) == 0);
    }
    assert(g.last() == h[2]);
    assert(g.drop_last() =~= h.take(2));
    assert(h.take(2).last() == h[1]);
    assert(super::silent::clock_after(g) == read) by {
        reveal_with_fuel(super::silent::clock_after, 3);
    }
}

proof fn lemma_vn_explained(h: Seq<Ev>, cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool, d: Seq<u8>, x: Seq<u8>)
    requires
        read < crate::io::CLOCK_END,
        h == vn_hist(cfg, read, pool, from, ok, d, x),
        pool.len() == crate::io::RAND_DRAW,
        d.len() == 1200,
        !opener(d),
        route_spec(route_empty(), d) == SpecRoute::VersionNegotiation(x),
        rfc_version_negotiation(d) == Some(x),
    ensures
        server_ok(h, cfg),
{
    let g = h.take(3);
    let t = route_empty();
    lemma_vn_mute(h, cfg, read, pool, from, ok, d, x);
    let (run, units) = lemma_mute_run(g, cfg, t);
    let v = idle(g, cfg, t);
    let new = SpecServer { hist: h, ..v };
    let rnd = super::silent::work_rand(g);
    assert(v.slots.dom() =~= Set::<ConnId>::empty());
    assert(h =~= g.push(Ev::Recv { now: read, from, bytes: d }).push(h[4]));
    assert(h.take(4) =~= g.push(Ev::Recv { now: read, from, bytes: d }));
    assert(run.len() == units.len() + 1 && run.last() == v) by {
        reveal(explained);
    }
    assert(crate::draws::turn_on(g, h)) by {
        assert(h.take(3) == g);
    }
    super::silent::lemma_as_drawn(g, run, units, d, from, read, new);
    assert(crate::dropped::slots_sound(v)) by {
        reveal(crate::dropped::slots_sound);
    }
    assert(routes_held(v)) by {
        reveal(routes_held);
    }
    assert(tokens_synced(v)) by {
        reveal(tokens_synced);
    }
    assert(crate::wake::worked_run(v, Unit::Datagram { d, from, now: read, rnd }, new)) by {
        reveal(crate::wake::routed_run);
    }
    lemma_unit_preserves_datagram(v, run, units, d, from, read, rnd, new);
    lemma_explained_server_ok(new, run.push(new), units.push(Unit::Datagram { d, from, now: read, rnd }));
}

// ---------------------------------------------------------------------------------------------------------------------
// Bad runs
// ---------------------------------------------------------------------------------------------------------------------

/// `d` can open a connection under some table: a version 1 Initial in 1200 bytes or more, its destination ID of 8 or
/// more (RFC 9000 §14.1, §7.2).
pub open spec fn opener(d: Seq<u8>) -> bool {
    &&& d.len() >= MIN_INITIAL_DATAGRAM
    &&& rfc_header(d, LOCAL_CID_LEN as nat) matches Some(SpecHeader::Long { ty: LongType::Initial, dcid, .. })
        && dcid.len() >= 8
}

/// Nothing among the first `n` events of `h` can open a connection.
pub open spec fn no_client(h: Seq<Ev>, n: int) -> bool {
    forall|j: int| 0 <= j < n ==> (#[trigger] h[j] matches Ev::Recv { bytes, .. } ==> !opener(bytes))
}

/// Event `i` of `h` answers event `i - 1`: a datagram that asks for Version Negotiation, its answer to its sender.
pub open spec fn vn_answer(h: Seq<Ev>, i: int) -> bool {
    &&& i >= 1
    &&& h[i - 1] matches Ev::Recv { from, bytes: d, .. } && (h[i] matches Ev::Sent { to, bytes, .. } && to == from
        && rfc_version_negotiation(d) == Some(bytes))
}

/// Event `i` of `h` is the Stateless Reset (RFC 9000 §10.3) event `i - 1` is answered with, its unpredictable bits `r`,
pub open spec fn resets_with(h: Seq<Ev>, cfg: SpecConfig, i: int, r: Seq<u8>) -> bool {
    &&& i >= 1
    &&& h[i - 1] matches Ev::Recv { from, bytes: d, .. } && (h[i] matches Ev::Sent { to, bytes, .. } && to == from && rfc_reset_answer(
        cfg.reset_key,
        d,
        r,
    ) == Some(bytes))
}

/// whatever they are.
pub open spec fn reset_answer(h: Seq<Ev>, cfg: SpecConfig, i: int) -> bool {
    exists|r: Seq<u8>| #[trigger] resets_with(h, cfg, i, r)
}

/// The run's `k`-th view while no client came: no slot, and every event so far heard, a Version Negotiation answer or a reset.
spec fn clean(h: Seq<Ev>, s: SpecServer) -> bool {
    let n = s.hist.len() as int;
    &&& 1 <= n <= h.len() && s.hist == h.take(n) && h[0] == (Ev::Start { cfg: s.cfg })
    &&& no_client(h, n) ==> s.slots == Map::<ConnId, SpecSlot>::empty() && s.route == route_empty()
    &&& forall|i: int| 1 <= i < n && no_client(h, i) ==> !(#[trigger] h[i] is Start) && (h[i] is Sent ==> vn_answer(h, i) || reset_answer(h, s.cfg, i))
    &&& forall|i: int| 1 <= i < n && no_client(h, i) && asks_vn(#[trigger] h[i]) ==> i + 1 < n && vn_answer(h, i + 1)
}

/// A datagram that asks a server with no connection for Version Negotiation.
pub open spec fn asks_vn(e: Ev) -> bool {
    e matches Ev::Recv { bytes, .. } && route_spec(route_empty(), bytes) is VersionNegotiation
}

/// A datagram such a server answers with a Stateless Reset.
pub open spec fn asks_reset(e: Ev) -> bool {
    e matches Ev::Recv { bytes, .. } && route_spec(route_empty(), bytes) is Drop && rfc_reset_dcid(bytes) is Some
}

/// A datagram that opens no connection leaves a server that has none with none.
proof fn lemma_clean_datagram(s: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, t: SpecServer)
    requires
        s.slots == Map::<ConnId, SpecSlot>::empty(),
        s.route == route_empty(),
        !opener(d),
        dispatch_ok(s, d, from, now, rnd, t),
    ensures
        t.slots == s.slots,
        t.route == s.route,
        !(route_spec(route_empty(), d) is VersionNegotiation) && !asks_reset(Ev::Recv { now, from, bytes: d }) ==> t.hist == s.hist.push(
            Ev::Recv { now, from, bytes: d },
        ),
        asks_reset(Ev::Recv { now, from, bytes: d }) ==> t.hist.len() == s.hist.len() + 2 && resets_with(
            t.hist,
            s.cfg,
            s.hist.len() as int + 1,
            rnd.tls,
        ),
{
    let e = Ev::Recv { now, from, bytes: d };
    let n = s.hist.len() as int;
    if asks_reset(e) {
        assert(t.hist.take(n + 1)[n] == e);
    }
}

/// Nor does any other unit make one.
proof fn lemma_clean_slots(s: SpecServer, u: Unit, t: SpecServer)
    requires
        s.slots == Map::<ConnId, SpecSlot>::empty(),
        s.route == route_empty(),
        unit_ok(s, u, t),
        u matches Unit::Datagram { d, .. } ==> !opener(d),
    ensures
        t.slots == Map::<ConnId, SpecSlot>::empty(),
        t.route == route_empty(),
{
    if let Unit::Datagram { d, from, now, rnd } = u {
        lemma_clean_datagram(s, d, from, now, rnd, t);
    }
}

/// What a unit adds to the history of a server with no connection: `t` has the events of `s` and then these.
spec fn adds_clean(s: SpecServer, t: SpecServer) -> bool {
    let n = s.hist.len() as int;
    let g = t.hist;
    &&& !(g.len() > n && g[n] is Start) && !(g.len() > n && g[n] is Sent)
    &&& g.len() > n && !(g[n] matches Ev::Recv { bytes, .. } && opener(bytes)) ==> if asks_vn(g[n]) {
        g.len() == n + 2 && vn_answer(g, n + 1)
    } else if asks_reset(g[n]) {
        g.len() == n + 2 && reset_answer(g, s.cfg, n + 1)
    } else {
        g.len() == n + 1
    }
}

proof fn lemma_adds_datagram(s: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, t: SpecServer)
    requires
        s.route == route_empty(),
        s.slots == Map::<ConnId, SpecSlot>::empty(),
        dispatch_ok(s, d, from, now, rnd, t),
        t.hist.take(s.hist.len() as int) == s.hist,
        s.hist.len() < t.hist.len(),
    ensures
        adds_clean(s, t),
{
    let n = s.hist.len() as int;
    lemma_heard(s, d, from, now, rnd, t);
    if !opener(d) {
        lemma_clean_datagram(s, d, from, now, rnd, t);
    }
}

proof fn lemma_adds_other(s: SpecServer, u: Unit, t: SpecServer)
    requires
        s.slots == Map::<ConnId, SpecSlot>::empty(),
        !(u is Datagram),
        unit_step(s, u, t),
        s.route == route_empty(),
        s.hist.len() < t.hist.len(),
    ensures
        adds_clean(s, t),
{
    let n = s.hist.len() as int;
    match u {
        Unit::Observe { e } => {
            assert(t.hist[n] == e);
        },
        Unit::Dropped { d, from, now, pool } => {
            assert(t.hist[n] == Ev::Recv { now, from, bytes: d });
        },
        _ => {},
    }
}

/// `adds_clean`, over the whole history `h`.
proof fn lemma_clean_events(h: Seq<Ev>, s: SpecServer, t: SpecServer)
    requires
        clean(h, s),
        no_client(h, s.hist.len() as int),
        adds_clean(s, t),
        t.cfg == s.cfg,
        t.hist.take(s.hist.len() as int) == s.hist,
        s.hist.len() < t.hist.len() <= h.len(),
        t.hist == h.take(t.hist.len() as int),
        no_client(h, t.hist.len() as int) ==> t.slots == Map::<ConnId, SpecSlot>::empty() && t.route == route_empty(),
    ensures
        clean(h, t),
{
    let n = s.hist.len() as int;
    let m = t.hist.len() as int;
    assert(t.hist[n] == h[n]);
    if m > n + 1 {
        assert(t.hist[n + 1] == h[n + 1]);
    }
    assert forall|i: int| 1 <= i < m && no_client(h, i) implies !(#[trigger] h[i] is Start) && (h[i] is Sent ==> vn_answer(h, i) || reset_answer(h, s.cfg, i)) && (asks_vn(h[i])
        ==> i + 1 < m && vn_answer(h, i + 1)) by {
        if i > n {
            assert(!(h[n] matches Ev::Recv { bytes, .. } && opener(bytes)));
            assert(i == n + 1);
            if reset_answer(t.hist, s.cfg, i) {
                let r = choose|r: Seq<u8>| #[trigger] resets_with(t.hist, s.cfg, i, r);
                assert(resets_with(h, s.cfg, i, r));
            }
        }
    }
}

/// What a unit adds, by its kind.
proof fn lemma_unit_adds_clean(s: SpecServer, u: Unit, t: SpecServer)
    requires
        s.slots == Map::<ConnId, SpecSlot>::empty(),
        s.route == route_empty(),
        unit_ok(s, u, t),
        t.hist.take(s.hist.len() as int) == s.hist,
        s.hist.len() <= t.hist.len(),
    ensures
        s.hist.len() < t.hist.len() ==> adds_clean(s, t),
        u matches Unit::Datagram { d, from, now, .. } ==> s.hist.len() < t.hist.len() && t.hist[s.hist.len() as int] == (Ev::Recv { now, from, bytes: d }),
{
    if let Unit::Datagram { d, from, now, rnd } = u {
        lemma_heard(s, d, from, now, rnd, t);
        lemma_adds_datagram(s, d, from, now, rnd, t);
    } else if t.hist.len() > s.hist.len() {
        lemma_adds_other(s, u, t);
    }
}

/// One unit keeps `clean`.
#[verifier::spinoff_prover]
proof fn lemma_clean_step(h: Seq<Ev>, s: SpecServer, u: Unit, t: SpecServer)
    requires
        clean(h, s),
        unit_ok(s, u, t),
        t.cfg == s.cfg,
        t.hist.take(s.hist.len() as int) == s.hist,
        s.hist.len() <= t.hist.len() <= h.len(),
        t.hist == h.take(t.hist.len() as int),
    ensures
        clean(h, t),
{
    hide(unit_ok);
    hide(adds_clean);
    let n = s.hist.len() as int;
    if no_client(h, n) {
        lemma_unit_adds_clean(s, u, t);
        if t.hist.len() > n {
            assert(t.hist[n] == h[n]);
        }
        if no_client(h, t.hist.len() as int) {
            lemma_clean_slots(s, u, t);
        }
        if t.hist.len() > n {
            lemma_clean_events(h, s, t);
        }
    }
}

/// A datagram's unit puts it in the history.
proof fn lemma_heard(s: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, t: SpecServer)
    requires
        s.route == route_empty(),
        s.slots == Map::<ConnId, SpecSlot>::empty(),
        dispatch_ok(s, d, from, now, rnd, t),
    ensures
        t.hist.len() > s.hist.len(),
        t.hist[s.hist.len() as int] == (Ev::Recv { now, from, bytes: d }),
{
    let n = s.hist.len() as int;
    let e = Ev::Recv { now, from, bytes: d };
    assert(s.hist.push(e)[n] == e);
    if t.hist != s.hist.push(e) {
        assert(t.hist.take(n + 1)[n] == t.hist[n]);
    }
}

/// What the statement promises before a client comes: an event `i` with no opener before it is no second `Start`, and if
/// it is a `Sent` it is the Version Negotiation answer to the event before it, or the reset.
pub proof fn lemma_sent_before_a_client(h: Seq<Ev>, cfg: SpecConfig, i: int)
    requires
        server_ok(h, cfg),
        1 <= i < h.len(),
        no_client(h, i),
    ensures
        !(h[i] is Start),
        h[i] is Sent ==> vn_answer(h, i) || reset_answer(h, cfg, i),
{
    reveal_server_ok(h, cfg);
    let (run, units) = choose|run: Seq<SpecServer>, units: Seq<Unit>| #[trigger] server_ok_run(h, cfg, run, units);
    lemma_run_prefix(h, cfg, run, units, 0);
    lemma_clean_run(h, cfg, run, units, units.len() as int);
}

/// Every view's history is a prefix of the run's.
pub proof fn lemma_run_prefix(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        run[k].hist.len() <= h.len(),
        run[k].hist == h.take(run[k].hist.len() as int),
    decreases run.len() - k,
{
    if k == run.len() - 1 {
        assert(h.take(h.len() as int) =~= h);
    } else {
        lemma_run_prefix(h, cfg, run, units, k + 1);
        let n = run[k].hist.len() as int;
        lemma_grows(run[k], units[k], run[k + 1]);
        assert(run[k + 1].hist.take(n) =~= h.take(n));
    }
}

/// A unit's history only grows, and its configuration stays.
pub proof fn lemma_grows(s: SpecServer, u: Unit, t: SpecServer)
    requires
        unit_ok(s, u, t),
    ensures
        t.hist.len() >= s.hist.len(),
        t.cfg == s.cfg,
{
}

proof fn lemma_clean_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
        run[0].hist.len() <= h.len(),
        run[0].hist == h.take(run[0].hist.len() as int),
    ensures
        clean(h, run[0]),
{
    hide(unit_ok);
    assert(run[0].hist[0] == h[0]);
}

/// One unit of the run.
proof fn lemma_unit_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        unit_ok(run[k], units[k], run[k + 1]),
        run[k + 1].hist.take(run[k].hist.len() as int) == run[k].hist,
{
    hide(unit_ok);
}

proof fn lemma_clean_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        clean(h, run[k]),
    decreases k,
{
    hide(unit_ok);
    hide(clean);
    lemma_run_prefix(h, cfg, run, units, k);
    if k == 0 {
        lemma_clean_first(h, cfg, run, units);
    } else {
        lemma_clean_run(h, cfg, run, units, k - 1);
        lemma_unit_in(h, cfg, run, units, k - 1);
        lemma_grows(run[k - 1], units[k - 1], run[k]);
        lemma_clean_step(h, run[k - 1], units[k - 1], run[k]);
    }
}

/// Bad: the server speaks first.
pub proof fn lemma_unprompted_send_rejects(cfg: SpecConfig, read: u64, now: u64, to: Addr, bytes: Seq<u8>, ok: bool)
    ensures
        !server_ok(seq![Ev::Start { cfg }, Ev::Clock { read, now: read, slept: None }, Ev::Sent { now, to, bytes, ok }], cfg),
{
    let h = seq![Ev::Start { cfg }, Ev::Clock { read, now: read, slept: None }, Ev::Sent { now, to, bytes, ok }];
    if server_ok(h, cfg) {
        lemma_sent_before_a_client(h, cfg, 2);
    }
}

/// Bad: `vn_run` with its answer changed in any byte, or sent to any other address (RFC 9000 §17.2.1).
pub proof fn lemma_wrong_vn_rejects(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, to: Addr, bytes: Seq<u8>, ok: bool)
    requires
        to != from || bytes != probe_vn(),
    ensures
        !server_ok(vn_run(cfg, read, pool, from, ok).update(4, Ev::Sent { now: read, to, bytes, ok }), cfg),
{
    let h = vn_run(cfg, read, pool, from, ok).update(4, Ev::Sent { now: read, to, bytes, ok });
    lemma_probe();
    if server_ok(h, cfg) {
        lemma_sent_before_a_client(h, cfg, 4);
    }
}

/// Bad: two answers to one datagram (RFC 9000 §17.2.1: "A server MUST NOT send more than one Version Negotiation packet
/// in response to a single UDP datagram").
pub proof fn lemma_vn_twice_rejects(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool, e: Ev)
    requires
        e is Sent,
    ensures
        !server_ok(vn_run(cfg, read, pool, from, ok).push(e), cfg),
{
    let h = vn_run(cfg, read, pool, from, ok).push(e);
    lemma_probe();
    if server_ok(h, cfg) {
        lemma_sent_before_a_client(h, cfg, 5);
    }
}

/// Bad: `vn_run` without its answer, whatever else comes (MC-2, fixed by e8812ebe: before it, invented reset tokens in the
/// first table excused the server; RFC 9000 §6.1).
pub proof fn lemma_vn_unanswered_rejects(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, e: Ev)
    requires
        !(e is Sent),
    ensures
        !server_ok(vn_run(cfg, read, pool, from, true).take(4), cfg),
        !server_ok(vn_run(cfg, read, pool, from, true).take(4).push(e), cfg),
{
    let h = vn_run(cfg, read, pool, from, true).take(4);
    lemma_probe();
    if server_ok(h, cfg) {
        lemma_vn_owed(h, cfg, 3);
    }
    if server_ok(h.push(e), cfg) {
        lemma_vn_owed(h.push(e), cfg, 3);
    }
}

/// Before a client comes, a datagram that asks for Version Negotiation gets it at once.
proof fn lemma_vn_owed(h: Seq<Ev>, cfg: SpecConfig, i: int)
    requires
        server_ok(h, cfg),
        1 <= i < h.len(),
        no_client(h, i),
        asks_vn(h[i]),
    ensures
        i + 1 < h.len() && vn_answer(h, i + 1),
{
    reveal_server_ok(h, cfg);
    let (run, units) = choose|run: Seq<SpecServer>, units: Seq<Unit>| #[trigger] server_ok_run(h, cfg, run, units);
    lemma_clean_run(h, cfg, run, units, units.len() as int);
}

/// Bad: a server that starts twice in one history.
pub proof fn lemma_second_start_rejects(cfg: SpecConfig, cfg2: SpecConfig)
    ensures
        !server_ok(seq![Ev::Start { cfg }, Ev::Start { cfg: cfg2 }], cfg),
{
    let h = seq![Ev::Start { cfg }, Ev::Start { cfg: cfg2 }];
    if server_ok(h, cfg) {
        lemma_sent_before_a_client(h, cfg, 1);
    }
}

} // verus!
