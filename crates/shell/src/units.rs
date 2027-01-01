//! The units `turn` dispatches (design §9.2; controller's call): a trait, so `Server<U: Units>`'s `turn` and `run` are
//! proved generic (Task 23) before the SH fills implement it. Each unit's ensures is its `unit_ok` relation of the
//! theorem (`dispatch_ok`, `timeout_step`'s or `pump_step`'s slot step, `sent_ok`, `observe_ok`), so a run of units
//! is a run `server_ok` reads; each also ensures `admitted_ok` (T6), the frame `unit_frame` (Review Focus 2) and its
//! cost in the budget (T8's Verus half, with the shares of `x_turn` in `theorem`).
//!
//! The trait is sealed: only `shell` implements it, so the unverified adapter cannot instantiate `Server` with units
//! of its own. `boot`'s loader clause is `loader::load::config_of` (fills SH-6, SH-7 and SH-8): `None` from it gives no
//! server, and a server runs with exactly its chains. Not stated here, by the plan's split:
//! - nothing more of T7 than `lemma_wf`'s sum: `mem_len()` is the slots' `mem` plus the server's own tables
//!   (`slots_mem`, `tables_mem`), and `compose::lemma_mem_sum` bounds that sum by `MEM_TOTAL()`.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quictls::api::{qs_poll_cids_step, qs_told};
#[cfg(verus_keep_ghost)]
use quic::route::MAX_CONNS;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::fair::{head_pumped, ring_grew, ring_popped};
#[cfg(verus_keep_ghost)]
use crate::flushed::others_kept;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::io::rand_of;
use crate::io::{Io, Pool, RAND_POOL};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use loader::load::{allowed_load_err, args::files_of, config_of};
use loader::load::LoadErr;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::compose::slot_tail;
use tls::config::ServerConfig;
use byteq::budget::Budget;
#[cfg(verus_keep_ghost)]
use byteq::live::within;
use byteq::live::Live;
#[allow(unused_imports)]
use quic::conn::MAX_POLL_DGRAMS;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::route::{find_key, SpecTable};
#[allow(unused_imports)]
use quic::conn::RAND_LEN;
#[allow(unused_imports)]
use quic::datagram::MAX_DATAGRAM;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quic::h3_server_api::{h3s_flush_due, h3s_req_due};
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_step::{pump_step, timeout_step, transmit_step};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::wake::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p10a::hs_deadline;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_hs_dl_spec;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::hs_open;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecQuicServer;

#[cfg(verus_keep_ghost)]
use crate::wire::sent_of;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::dropped::{pump_less, slot_sound, slots_sound};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quictls::api::conn_ended;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::io::kept;
#[cfg(verus_keep_ghost)]
use crate::mem_ask::*;

verus! {

/// The invariants every `wf` implies, over the view: T7's per-slot bound (`mem_ok`), the size
/// within `n_max()` (so `X_TURN` bounds every turn), every timer and backlog entry naming a slot (so a due timer or
/// a backlog entry always has a slot step to take), and every connection with work left on the backlog ring (`work_due`), so
/// that the server sleeps on none.
pub open spec fn units_inv(s: SpecServer) -> bool {
    &&& mem_ok(s)
    &&& s.size <= n_max()
    &&& s.backlog.len() <= MAX_CONNS
    &&& forall|c: ConnId| #[trigger] s.timers.contains_key(c) ==> s.slots.contains_key(c)
    &&& forall|i: int| 0 <= i < s.backlog.len() ==> s.slots.contains_key(#[trigger] s.backlog[i])
    &&& forall|c: ConnId| #[trigger] s.slots.contains_key(c) && work_due(s.slots[c].q)
        ==> s.backlog.contains(c)
    &&& slots_inv(s.cfg.reset_key, s.slots, s.timers)
}

/// Connection `q` has work for the shell with no datagram and no timer: bytes received and not yet read, a request held that the
/// application can answer now (C34), response bytes its streams have room for, or its teardown, from Closed until its slot is removed (rule 7).
#[verifier::opaque]
pub open spec fn work_due(q: SpecQuicServer) -> bool {
    ||| q.v_conn_spec().v_phase_spec() is Closed
    ||| q.v_has_backlog_spec()
    ||| h3s_req_due(q.h3s)
    ||| h3s_flush_due(q.h3s)
}

/// The handshake deadline (docs/rca/2026-12-22-handshake-no-deadline.md), per slot: it is `hs_deadline` of the slot's
/// start, and the slot's timer is set no later while the handshake is unfinished, so the timer unit that ends it
/// (`hs_ended`) is due by then. And its connection makes its reset tokens with the server's `key` (`slot_from`).
#[verifier::opaque]
pub open spec fn slots_inv(key: Seq<u8>, slots: Map<ConnId, SpecSlot>, timers: Map<ConnId, u64>) -> bool {
    forall|c: ConnId| #[trigger] slots.contains_key(c) ==> slot_inv(key, slots[c], c, timers)
}

pub open spec fn slot_inv(key: Seq<u8>, s: SpecSlot, c: ConnId, timers: Map<ConnId, u64>) -> bool {
    &&& slot_from(key, s)
    &&& hs_open(s.q) ==> timers.contains_key(c) && timers[c] <= hs_deadline(s.started)
}

/// The view `boot` leaves: the history `[Start { cfg }]`, no slot, the clock at 0 (`lemma_server_ok_boot`'s start).
pub open spec fn booted(s: SpecServer) -> bool {
    &&& s.hist == seq![Ev::Start { cfg: s.cfg }]
    &&& first_view(s)
    &&& !s.stop
}

/// What `record` takes: an `Io` observation `observe_ok` admits, a clock read with its monotone `now`.
pub open spec fn observable(e: Ev, last_now: u64) -> bool {
    match e {
        Ev::Clock { read, now, .. } => read < crate::io::CLOCK_END && now == if read > last_now {
            read
        } else {
            last_now
        },
        Ev::Rand { .. } => true,
        Ev::DfRequested { .. } => true,
        _ => false,
    }
}

/// Slot `b` is `a` after one poll of its connection's CID updates.
pub open spec fn swept(a: SpecSlot, b: SpecSlot) -> bool {
    &&& b.addrs == a.addrs
    &&& b.started == a.started
    &&& exists|out: Seq<quic::route::CidUpdate>| #[trigger] qs_poll_cids_step(a.q, b.q, out)
}

/// Table `t1` routes no connection ID that `t0` did not.
pub open spec fn cids_fewer(t0: SpecTable, t1: SpecTable) -> bool {
    forall|k: Seq<u8>| #[trigger] find_key(t1.cids, k) is Some ==> find_key(t0.cids, k) is Some
}

/// The poll of `slot`'s CID updates that ends a transmit: a `Unit::Slot` step that adds no connection ID to the table.
pub open spec fn polled_on(m: SpecServer, slot: ConnId, new: SpecServer) -> bool {
    &&& unit_ok(m, Unit::Slot { c: slot }, new)
    &&& new.slots.contains_key(slot)
    &&& swept(m.slots[slot], new.slots[slot])
    &&& cids_fewer(m.route, new.route)
}

/// A transmit unit on `slot`, its poll of the CID updates included.
#[verifier::opaque]
pub open spec fn sent_polled(old: SpecServer, slot: ConnId, now: u64, new: SpecServer) -> bool {
    exists|m: SpecServer| #[trigger] sent_ok(old, slot, now, m) && polled_on(m, slot, new)
}

/// What the turn reads of `sent_polled`: the slots and timers of `sent_ok`'s frame, and the datagrams.
pub proof fn lemma_sent_polled(old: SpecServer, slot: ConnId, now: u64, new: SpecServer) -> (m: SpecServer)
    requires
        sent_polled(old, slot, now, new),
    ensures
        sent_ok(old, slot, now, m),
        polled_on(m, slot, new),
        new.hist == m.hist,
        old.slots.contains_key(slot) && new.slots.contains_key(slot),
        units_frame(old, new, Some(slot)),
        cids_fewer(old.route, new.route),
        new.hist.len() >= old.hist.len(),
        new.hist.take(old.hist.len() as int) == old.hist,
{
    reveal(sent_polled);
    let m = choose|m: SpecServer| #[trigger] sent_ok(old, slot, now, m) && polled_on(m, slot, new);
    lemma_frame_join(old, m, new, Some(slot));
    m
}

/// Two steps that touch one slot are framed like one.
pub proof fn lemma_frame_join(a: SpecServer, b: SpecServer, c: SpecServer, slot: Option<ConnId>)
    requires
        units_frame(a, b, slot),
        units_frame(b, c, slot),
    ensures
        units_frame(a, c, slot),
{
    assert forall|x: ConnId| slot != Some(x) implies (#[trigger] c.slots.contains_key(x) <==> a.slots.contains_key(x)) by {
        assert(b.slots.contains_key(x) <==> a.slots.contains_key(x));
    }
    assert forall|x: ConnId| slot != Some(x) && #[trigger] a.slots.contains_key(x) implies c.slots[x] == a.slots[x] by {
        assert(b.slots.contains_key(x) <==> a.slots.contains_key(x));
    }
    assert forall|x: ConnId| slot != Some(x) implies (#[trigger] c.timers.contains_key(x) <==> a.timers.contains_key(x)) by {
        assert(b.timers.contains_key(x) <==> a.timers.contains_key(x));
    }
    assert forall|x: ConnId| slot != Some(x) && #[trigger] a.timers.contains_key(x) implies c.timers[x] == a.timers[x] by {
        assert(b.timers.contains_key(x) <==> a.timers.contains_key(x));
    }
    if c.backlog != a.backlog {
        reveal(backlog_kept);
        assert forall|x: ConnId| slot != Some(x) implies (#[trigger] c.backlog.contains(x) <==> a.backlog.contains(x)) by {
            assert(b.backlog.contains(x) <==> a.backlog.contains(x));
        }
    }
}

/// What `turn` needs of a unit: the slot `transmit` is to run on exists afterwards (`touched`; `None` when the unit
/// touched no slot or removed it), the clock is the turn's, and the size grows by at most `size_step()` (so
/// `transmit`'s cost fits `x_turn`, `lemma_units_fit_turn`). The frames (Review Focus 2) are each run step's
/// (`unit_ok`'s `units_frame`).
pub open spec fn unit_frame(old: SpecServer, new: SpecServer, touched: Option<ConnId>) -> bool {
    &&& new.cfg == old.cfg
    &&& touched matches Some(c) ==> new.slots.contains_key(c)
    &&& new.last_now == old.last_now
    &&& new.size <= old.size + size_step()
}

/// A timer is due at `now`.
pub open spec fn timer_due(s: SpecServer, now: u64) -> bool {
    exists|c: ConnId| #[trigger] s.timers.contains_key(c) && s.timers[c] <= now
}

/// `deadline`'s result: the earliest timer, or `None` when there is none.
pub open spec fn deadline_ok(s: SpecServer, r: Option<u64>) -> bool {
    match r {
        None => forall|c: ConnId| !(#[trigger] s.timers.contains_key(c)),
        Some(t) => (exists|c: ConnId| #[trigger] s.timers.contains_key(c) && s.timers[c] == t) && forall|c: ConnId|
            #[trigger] s.timers.contains_key(c) ==> t <= s.timers[c],
    }
}

/// The bytes a stretch of units sent: the `Sent` events after `old`'s history.
pub open spec fn sent_since(old: SpecServer, new: SpecServer) -> nat {
    sent_bytes(new.hist.subrange(old.hist.len() as int, new.hist.len() as int))
}

/// Every connection ID in table `t1` was in `t0` or is one of the first `m` ranges of the drawn pool `p`.
pub open spec fn cids_drawn(t0: SpecTable, t1: SpecTable, p: Seq<u8>, m: int) -> bool {
    forall|k: Seq<u8>| #[trigger] find_key(t1.cids, k) is Some ==> find_key(t0.cids, k) is Some || exists|j: int|
        0 <= j < m && #[trigger] cand(p, j) == k
}

/// The pool `p` as a datagram unit on slot `c` left it, `p2`, and the connection IDs that unit added to the table if the slot was there: `p`
/// redrawn, and the IDs its ranges; or `p` with that connection's own IDs lent (`lent_to`), and none.
pub open spec fn dgram_pool(old: SpecServer, d: Seq<u8>, p: Seq<u8>, p2: Seq<u8>, c: ConnId, new: SpecServer) -> bool {
    ||| drawn_pool(p2, p) && (old.slots.contains_key(c) ==> cids_drawn(old.route, new.route, p2, N_RANGES as int))
    ||| lent_to(old, d, p, p2) && cids_drawn(old.route, new.route, p, N_RANGES as int)
}

/// The connection's part of pool `p` holds four distinct connection IDs new to table `t`: what one timer unit may issue.
pub open spec fn part_fresh(p: Seq<u8>, t: SpecTable) -> bool {
    &&& forall|j: int| 0 <= j < 4 ==> find_key(t.cids, #[trigger] cand(p, j)) is None
    &&& forall|i: int, j: int| 0 <= i < j < 4 ==> #[trigger] cand(p, i) != #[trigger] cand(p, j)
}

/// One of the second four ranges of `p` is a candidate of `q`.
pub open spec fn clashes(p: Seq<u8>, q: Seq<u8>) -> bool {
    exists|j: int, c: int| 4 <= j < 8 && 0 <= c < n_cands() && #[trigger] cand(p, j) == #[trigger] cand(q, c)
}

/// The pool a timer unit runs on a second time in one turn: its connection's part is `p`'s second part, which the first run
/// drew and did not use; nothing else is in it.
pub open spec fn again_of(p: Seq<u8>) -> Seq<u8> {
    Seq::new(RAND_POOL as nat, |i: int| if i < RAND_LEN { p[RAND_LEN + i] } else { 0u8 })
}

/// The pool of the timer unit served ahead of a turn's work: `p`'s third part, which the timer's two units leave alone.
pub open spec fn ahead_of(p: Seq<u8>) -> Seq<u8> {
    Seq::new(RAND_POOL as nat, |i: int| if i < RAND_LEN { p[2 * RAND_LEN + i] } else { 0u8 })
}

/// Slot `c`'s timer is due.
pub open spec fn slot_due(s: SpecServer, c: ConnId, now: u64) -> bool {
    s.timers.contains_key(c) && s.timers[c] <= now
}

/// What a unit on slot `r.1` leaves of its timer: a slot whose timers `on_timeout(now)` had moved past `now` (`ready`) is still
/// so unless its timer is due again; and when there is nothing to transmit, the slot is gone or, with its timer, as it was.
pub open spec fn timer_left(old: SpecServer, now: u64, r: UnitOut, new: SpecServer) -> bool {
    match r.0 {
        Some(c) => c == r.1@ && (now < u64::MAX && old.slots.contains_key(c) && ready(old.slots[c].q, now) && !slot_due(new, c, now)
            ==> ready(new.slots[c].q, now)),
        None => !new.slots.contains_key(r.1@) || timer_of(new, r.1@) == timer_of(old, r.1@) && old.slots.contains_key(r.1@)
            && new.slots[r.1@] == old.slots[r.1@],
    }
}

pub(crate) mod private {
    pub trait Sealed {

    }

}

/// A unit's result: the slot `transmit` runs on, and its tail's slot and views (`slot_tail`: the shell's own calls
/// after the main step, `Unit::Slot` steps from the view after the main step, `vs[0]`, to the unit's last view).
pub type UnitOut = (Option<ConnId>, Ghost<ConnId>, Ghost<Seq<SpecServer>>);

/// What a backlog step's views `vs` (`slot_tail`) did for connection `c` beyond the step's own progress (`pump_step`): the
/// next request was answered, unless at some view none was due; and a connection Closed when the step ended is gone, or else
/// retired with its CID updates polled, and kept only by a backlog, which the next step makes smaller.
#[verifier::opaque]
pub open spec fn tail_served(c: ConnId, vs: Seq<SpecServer>) -> bool {
    &&& exists|j: int| 0 <= j < vs.len() && #[trigger] request_met(c, vs, j)
    &&& vs[0].slots.contains_key(c) && vs[0].slots[c].q.v_conn_spec().v_phase_spec() is Closed && vs.last().slots.contains_key(c)
        ==> torn(vs.last().slots[c].q) && vs.last().slots[c].q.v_has_backlog_spec()
}

/// A Closed connection of which only a backlog can be left (`units_g::tail_view::drained` is this without one): retired, its CID
/// updates polled, its reset tokens in sync.
pub open spec fn torn(q: SpecQuicServer) -> bool {
    &&& q.v_conn_spec().v_phase_spec() is Closed
    &&& q.v_conn_spec().v_closed_retired()
    &&& q.v_conn_spec().v_updates_spec().len() == 0
    &&& q.v_conn_spec().v_tokens_in_sync()
}

/// At view `j` of `vs` connection `c` has no request due, or the step from it answers the next.
pub open spec fn request_met(c: ConnId, vs: Seq<SpecServer>, j: int) -> bool {
    ||| !vs[j].slots.contains_key(c) || !h3s_req_due(vs[j].slots[c].q.h3s)
    ||| j + 1 < vs.len() && vs[j + 1].slots.contains_key(c) && shell_answered(vs[j].slots[c].q, vs[j + 1].slots[c].q)
}

/// The unit whose views are `vs` moved no connection from `old` on but `c`, and answered its next request, unless at some view none was
/// due; or it moved none.
#[verifier::opaque]
pub open spec fn unit_served(old: SpecServer, c: ConnId, vs: Seq<SpecServer>) -> bool {
    &&& vs.len() > 0
    &&& others_kept(old, Some(c), vs.last())
    &&& vs.len() == 1 && vs[0].slots == old.slots || exists|j: int| 0 <= j < vs.len() && #[trigger] request_met(c, vs, j)
}

pub proof fn lemma_served_none(old: SpecServer, c: ConnId, new: SpecServer)
    requires
        new.slots == old.slots,
    ensures
        unit_served(old, c, seq![new]),
{
    reveal(unit_served);
    reveal(others_kept);
}

/// The tail of a unit's result `r` ends at `new`.
pub open spec fn tail_ok(r: UnitOut, new: SpecServer) -> bool {
    &&& slot_tail(r.1@, r.2@)
    &&& r.2@.last() == new
}

/// The server answers `d` from `from` with Version Negotiation: the table gives it so, and no owner takes it as a Stateless
/// Reset (`theorem::shell_route`). Opaque: the units pass it on.
#[verifier::opaque]
pub open spec fn answers_only(old: SpecServer, d: Seq<u8>, from: Addr) -> bool {
    crate::theorem::shell_route(old, d, from) is VersionNegotiation
}

/// What the unit of a datagram that the table gives to Version Negotiation may ask: the answer's packet, or, where one of its
/// owners takes it as a Stateless Reset (RFC 9000 §10.3.1), a call on that connection.
#[verifier::opaque]
pub open spec fn m_answered(old: SpecServer, d: Seq<u8>, from: Addr) -> nat {
    if answers_only(old, d, from) {
        quic::api_spec::mem_ask::m_vn()
    } else {
        quic::api_spec::mem_ask::m_vn() + quictls::api_spec::mem_ask::m_receive(d.len()) + crate::mem_ask::m_tail()
    }
}

/// The two sizes of `m_answered`.
pub proof fn lemma_m_answered(old: SpecServer, d: Seq<u8>, from: Addr)
    ensures
        m_answered(old, d, from) == if answers_only(old, d, from) {
            quic::api_spec::mem_ask::m_vn()
        } else {
            quic::api_spec::mem_ask::m_vn() + quictls::api_spec::mem_ask::m_receive(d.len()) + crate::mem_ask::m_tail()
        },
{
    reveal(m_answered);
}

pub trait Units<'a>: Sized + private::Sealed {
    spec fn view(&self) -> SpecServer;

    spec fn wf(&self) -> bool;

    /// T7: the fixed buffers and tree nodes these units own (§5.3).
    spec fn mem_len(&self) -> nat;

    spec fn hist(&self) -> Seq<Ev>;

    /// T8's `n`.
    spec fn size(&self) -> nat;

    /// T7: the memory of the server's own tables (route, timer index, backlog ring, `recv`'s buffer).
    spec fn tables_mem(&self) -> nat;

    /// Whether each unit keeps its cap of `mem_ask` in the bytes it asks the allocator for: it does when the
    /// calls below do.
    spec fn capped() -> bool;

    /// The sizes rustc gives the types are all that the caps rest on (`mem_ask::sizes_ok` checks them before start-up).
    proof fn lemma_capped()
        ensures
            quictls::api_spec::mem_ask::sized() ==> Self::capped(),
    ;

    /// What callers may use of `wf`.
    proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            units_inv(self.view()),
            // no connection ID names two connections (RFC 9000 §5.1)
            crate::theorem::ids_own(self.view()),
            // and each leads to its connection (§5.2)
            crate::theorem::routes_held(self.view()),
            // each connection keeps its own invariants (`dropped`)
            slots_sound(self.view()),
            // the ring holds a slot once
            self.view().backlog.no_duplicates(),
            self.hist() == self.view().hist,
            self.size() == self.view().size,
            self.mem_len() <= MEM_TOTAL(),
            // T7 bottom-up (§5.3): the slots' memory plus the tables', each within its cap (`mem_ok`, `mem_tables`)
            self.view().slots.dom().finite(),
            self.mem_len() == slots_mem(self.view().slots) + self.tables_mem(),
            self.tables_mem() <= mem_tables(),
            // the same in numbers, each connection's share included
            crate::cost::mem_shipped(self.view(), self.mem_len()),
            // every slot's timer is its connection's next timeout
            timers_armed(self.view()),
            forall|c: ConnId| #[trigger] self.view().slots.contains_key(c) ==> c < MAX_CONNS,
            // the configuration lets a client speak HTTP/3 (`crate::master`)
            crate::master::params_ok(self.view().cfg),
            // and names no connection
            crate::tp_ids::params_plain(self.view().cfg),
            crate::tp_ids::params_wide(self.view().cfg),
    ;

    /// The sizes the bytes of `boot` are counted with.
    spec fn laid() -> bool;

    /// `laid()` holds, by the compiler's answer: asked before `boot`.
    fn lays() -> (r: bool)
        ensures
            r ==> Self::laid(),
    ;

    /// Builds the configuration from the operator's bytes (§9.2's `boot`; the loader clause is `loader::load::config_of`'s,
    /// fills SH-6..8) into `cfg` (§9.2's `cfg_slot`: the connections borrow it for `'a`, `QuicServerApi::accept`).
    /// `sip` is the route table's SipHash key (`RouteApi::new`), `rkey` the Retry token key (`AdmissionApi`) and `skey`
    /// the static key of the stateless reset tokens (RFC 9000 §10.3.2, `quic::stateless::ResetKey`), all drawn by
    /// `Server::boot` from `Io::random`; the caller wipes its copies.
    fn boot(
        args: &[Vec<u8>],
        cert: &[u8],
        key: &[u8],
        sip: &[u8; 16],
        rkey: &[u8; 32],
        skey: &[u8; 16],
        cfg: &'a mut Option<ServerConfig>,
        Tracked(lv): Tracked<&mut Live>,
    ) -> (r: Result<Self, LoadErr>)
        requires
            Self::laid(),
        ensures
            within(*old(lv), *final(lv), m_units_boot(cert@.len(), key@.len()), m_units_boot(cert@.len(), key@.len())),
            r matches Ok(u) ==> u.view().cfg.retry_key == rkey@ && u.view().cfg.reset_key == skey@,
            r matches Ok(u) ==> u.wf() && booted(u.view()),
            r is Ok ==> config_of(args@.map_values(|v: Vec<u8>| v@), files_of(args@.map_values(|v: Vec<u8>| v@), cert@, key@)) is Some,
            r matches Err(e) ==> allowed_load_err(args@.map_values(|v: Vec<u8>| v@), files_of(args@.map_values(|v: Vec<u8>| v@), cert@, key@), e),
            r matches Ok(u) ==> u.view().cfg.chains == config_of(
                args@.map_values(|v: Vec<u8>| v@),
                files_of(args@.map_values(|v: Vec<u8>| v@), cert@, key@),
            )->Some_0.chains,
    ;

    /// Records an `Io` observation (§5.3; §5.5 item 4): only the history and the clock move.
    fn record(&mut self, e: Ghost<Ev>)
        requires
            old(self).wf(),
            observable(e@, old(self).view().last_now),
            // a wait is recorded only by a server that had nothing to do
            e@ matches Ev::Clock { slept, .. } && slept is Some ==> crate::requests::at_rest(old(self).view()),
        ensures
            final(self).wf(),
            observe_ok(old(self).view(), e@, final(self).view()),
    ;

    /// The operator asked the server to stop: recorded, and from now on no connection is accepted.
    fn stop(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            observe_ok(old(self).view(), Ev::Stop, final(self).view()),
    ;

    /// Whether the operator asked the server to stop.
    fn stopping(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.view().stop,
    ;

    /// Whether slot `c` holds a connection.
    fn holds(&self, c: ConnId) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.view().slots.contains_key(c),
    ;

    /// Whether no slot holds a connection: the free ring's length, one step.
    fn is_empty(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.view().slots.dom() == Set::<ConnId>::empty()),
    ;

    /// A stopping server's step on slot `c` (`part_step`), then the shell's own calls on that slot, which stays.
    fn part(&mut self, c: ConnId, end: bool, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            old(self).wf(),
            old(self).view().stop,
            old(self).view().slots.contains_key(c),
            end ==> qs_told(old(self).view().slots[c].q),
            old(b).n() >= x_timer(old(self).size()),
        ensures
            final(self).wf(),
            unit_ok(old(self).view(), Unit::Part { c, end, now }, r.2@[0]),
            qs_told(r.2@[0].slots[c].q),
            end ==> !conn_open(r.2@[0].slots[c].q),
            r.0 == Some(c) && r.1@ == c,
            tail_ok(r, final(self).view()),
            unit_served(old(self).view(), r.1@, r.2@),
            // the schedule's view of the backlog ring (`fair`)
            ring_grew(old(self).view().backlog, final(self).view().backlog),
            units_frame(old(self).view(), final(self).view(), Some(r.1@)),
            unit_frame(old(self).view(), final(self).view(), r.0),
            old(b).n() - final(b).n() <= x_timer(old(self).size()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_unit_part(),
    ;

    /// The datagram unit (T1, T6): the route over the table as it was decides the branch (`dispatch_ok`); a Version
    /// Negotiation answer or a Retry goes out through `io` in this unit; then the shell's own calls on the slot it
    /// touched (`tail_ok`). `r.0` is that slot, if it is still there.
    fn on_datagram<I: Io>(
        &mut self,
        d: &[u8],
        from: Addr,
        now: u64,
        rnd: &mut Pool,
        io: &mut I,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (UnitOut, Option<(usize, usize)>))
        requires
            old(self).wf(),
            d@.len() <= MAX_RECV,
            old(b).n() >= x_datagram(d@.len() as nat, old(self).size()),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).view().hist) ==> final(io).seen().sent == sent_of(
                final(self).view().hist,
            ),
            final(self).wf(),
            dgram_pool(old(self).view(), d@, old(rnd)@, final(rnd)@, r.0.1@, final(self).view()),
            // RFC 9000 §10.3.1: who is to be told of a token behind another connection's ID (`Unit::Told`)
            dispatch_ok(old(self).view(), d@, from, now, rand_of(final(rnd)@), r.0.2@[0])
                ==> crate::units_g::dgram::told_note(old(self).view(), d@, from, r.0.2@[0], r.1, final(self).view(), r.0.0),
            dispatch_ok(old(self).view(), d@, from, now, rand_of(final(rnd)@), r.0.2@[0]) || unit_ok(
                old(self).view(),
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.0.2@[0],
            ),
            admitted_ok(old(self).view(), r.0.2@[0]),
            tail_ok(r.0, final(self).view()),
            unit_served(old(self).view(), r.0.1@, r.0.2@),
            units_frame(old(self).view(), final(self).view(), Some(r.0.1@)),
            unit_frame(old(self).view(), final(self).view(), r.0.0),
            // the schedule's view of the backlog ring (`fair`)
            ring_grew(old(self).view().backlog, final(self).view().backlog),
            timer_left(old(self).view(), now, r.0, final(self).view()),
            // no connection but the one the route names is touched; Version Negotiation touches none
            forall|c: ConnId| #[trigger] old(self).view().slots.contains_key(c) && route_spec(old(self).view().route, d@)
                == quic::route::SpecRoute::Existing(c) ==> (r.0.0 matches Some(x) ==> x == c),
            route_spec(old(self).view().route, d@) is VersionNegotiation && answers_only(old(self).view(), d@, from) ==> r.0.0 is None,
            Self::capped() && route_spec(old(self).view().route, d@) is VersionNegotiation ==> final(b).asked() <= old(b).asked()
                + m_answered(old(self).view(), d@, from),
            // what it leaves of its share pays for the connection told (`on_told`), if one is
            old(b).n() - final(b).n() + crate::units_g::costs::x_told_all() <= x_datagram(d@.len() as nat, old(self).size()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_datagram(d@.len()),
            // a note only of a datagram routed to a connection, and it leaves what telling and sweeping ask
            r.1 is Some ==> dispatch_ok(old(self).view(), d@, from, now, rand_of(final(rnd)@), r.0.2@[0]),
            r.1 is Some && Self::capped() ==> final(b).asked() + crate::mem_ask::m_told_all() <= old(b).asked() + m_datagram(d@.len()),
    ;

    /// The connection the datagram unit's note names is told of the datagram (`Unit::Told`, RFC 9000 §10.3.1), on the path that has its sender.
    fn on_told(&mut self, c: usize, path: usize, d: &[u8], from: Addr, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            old(self).wf(),
            c < MAX_CONNS,
            old(self).view().slots.contains_key(c as u64),
            old(self).view().slots[c as u64].addrs.contains_key(path as u64) && old(self).view().slots[c as u64].addrs[path as u64] == from,
            21 <= d@.len() <= MAX_RECV,
            crate::theorem::conn_open(old(self).view().slots[c as u64].q),
            old(self).view().slots[c as u64].q.v_conn_spec().v_reset_matches_on(d@.subrange(d@.len() - 16, d@.len() as int), path as u64),
            old(self).view().slots[c as u64].q.h3s.conn.v_events_spec().len() == 0,
            crate::theorem::none_waiting(old(self).view().slots[c as u64].q),
            old(b).n() >= crate::units_g::costs::x_told(),
        ensures
            final(self).wf(),
            final(self).view().hist == old(self).view().hist,
            crate::told_token::told_step(old(self).view(), c as u64, d@, from, now, r.2@[0]),
            crate::told_token::silent(r.2@[0].slots[c as u64].q),
            final(self).view().slots.contains_key(c as u64) && crate::told_token::silent(final(self).view().slots[c as u64].q),
            crate::theorem::none_waiting(final(self).view().slots[c as u64].q),
            // the connection stays, and its timers are later than `now` if they were
            r.0 == Some(c as u64) && final(self).view().size == old(self).view().size,
            now < u64::MAX && ready(old(self).view().slots[c as u64].q, now) ==> ready(final(self).view().slots[c as u64].q, now),
            admitted_ok(old(self).view(), r.2@[0]),
            tail_ok(r, final(self).view()),
            r.1@ == c as u64,
            unit_served(old(self).view(), r.1@, r.2@),
            units_frame(old(self).view(), final(self).view(), Some(r.1@)),
            unit_frame(old(self).view(), final(self).view(), r.0),
            cids_fewer(old(self).view().route, final(self).view().route),
            ring_grew(old(self).view().backlog, final(self).view().backlog),
            old(b).n() - final(b).n() <= crate::units_g::costs::x_told(),
            Self::capped() ==> final(b).asked() <= old(b).asked() + quictls::api_spec::mem_ask::m_reset_quiet(),
    ;

    /// One due timer's slot step (`timeout_step`), then the shell's own calls on that slot; `r.0` is that slot.
    fn on_timer(&mut self, at: ConnId, now: u64, rnd: &mut Pool, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            old(self).wf(),
            timer_due(old(self).view(), now),
            old(b).n() >= x_timer(old(self).size()),
        ensures
            final(self).wf(),
            drawn_pool(final(rnd)@, old(rnd)@),
            unit_ok(old(self).view(), Unit::Timer { now, rnd: rand_of(final(rnd)@) }, r.2@[0]),
            tail_ok(r, final(self).view()),
            unit_served(old(self).view(), r.1@, r.2@),
            units_frame(old(self).view(), final(self).view(), Some(r.1@)),
            unit_frame(old(self).view(), final(self).view(), r.0),
            // the schedule's view of the backlog ring (`fair`)
            ring_grew(old(self).view().backlog, final(self).view().backlog),
            // the due slot's timers are then later than `now`
            timer_ran(old(self).view(), now, r.0, final(self).view()),
            // slot `at`, if it is due
            slot_due(old(self).view(), at, now) && r.0 is Some ==> r.0 == Some(at),
            // it is never put off: it issued from the pool's first four ranges alone, every range new to the table, or (no draw
            // gave such ones) issued none
            r.0 == Some(r.1@) && cids_drawn(old(self).view().route, final(self).view().route, final(rnd)@, 4),
            fresh_pool(final(rnd)@, old(self).view().route, None) || starved(old(rnd)@, old(self).view().route, None),
            old(b).n() - final(b).n() <= x_timer(old(self).size()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_timer(),
    ;

    /// `on_timer` for slot `c`, due, with no draw of its own: it issues connection IDs if its part of `rnd` holds fresh ones
    /// (`part_fresh`) and none else (RFC 9000 §5.1.1), so it is never put off.
    fn on_timer_of(&mut self, c: ConnId, now: u64, rnd: &Pool, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            old(self).wf(),
            slot_due(old(self).view(), c, now),
            old(b).n() >= x_spare() + x_timer(old(self).size()),
        ensures
            final(self).wf(),
            r.0 == Some(c) && r.1@ == c,
            unit_ok(old(self).view(), Unit::Timer { now, rnd: rand_of(rnd@) }, r.2@[0]),
            tail_ok(r, final(self).view()),
            unit_served(old(self).view(), r.1@, r.2@),
            units_frame(old(self).view(), final(self).view(), Some(c)),
            unit_frame(old(self).view(), final(self).view(), r.0),
            ring_grew(old(self).view().backlog, final(self).view().backlog),
            timer_ran(old(self).view(), now, r.0, final(self).view()),
            // the connection keeps its place in the table, once none of its updates waited
            old(self).view().slots[c].q.v_conn_spec().v_updates_spec().len() == 0 ==> forall|k: Seq<u8>| #[trigger]
                find_key(old(self).view().route.cids, k) == Some(c) ==> find_key(final(self).view().route.cids, k) == Some(c),
            // it issued from the pool's first four ranges alone, and no update of the connection's IDs or reset tokens waits
            cids_drawn(old(self).view().route, final(self).view().route, rnd@, 4),
            quictls::api_spec::qs_ensures::qs_swept(final(self).view().slots[c].q),
            old(b).n() - final(b).n() <= x_spare() + x_timer(old(self).size()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_timer(),
    ;

    /// The slot the turn's work is about to act for: the one the datagram `d` routes to, or without one the backlog's head.
    fn aim(&self, d: Option<&[u8]>, Tracked(b): Tracked<&mut Budget>) -> (r: Option<ConnId>)
        requires
            self.wf(),
            d matches Some(x) ==> x@.len() <= MAX_RECV,
            old(b).n() >= x_spare(),
        ensures
            r matches Some(c) ==> self.view().slots.contains_key(c),
            d is None && self.view().backlog.len() > 0 ==> r == Some(self.view().backlog[0]),
            d matches Some(x) ==> forall|c: ConnId| quic::api_spec::conn_api::route_spec(self.view().route, x@) == quic::route::SpecRoute::Existing(c)
                && #[trigger] self.view().slots.contains_key(c) ==> r == Some(c),
            d matches Some(x) ==> (r matches Some(c) ==> quic::api_spec::conn_api::route_spec(self.view().route, x@)
                == quic::route::SpecRoute::Existing(c)),
            old(b).n() - final(b).n() <= x_spare(),
            // only a Version Negotiation datagram's look makes anything (its packet)
            Self::capped() ==> final(b).asked() <= old(b).asked() + match d {
                Some(x) if quic::api_spec::conn_api::route_spec(self.view().route, x@) is VersionNegotiation => quic::api_spec::mem_ask::m_vn(),
                _ => 0,
            },
    ;

    /// Whether slot `c`'s timer is due: one look at the timer index.
    fn due(&self, c: ConnId, now: u64) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == slot_due(self.view(), c, now),
    ;

    /// One backlog step (`pump_step`, at most `B_PUMP` units of a slot's backlog), then the shell's own calls on that
    /// slot (its removal once droppable among them); `r.0` is that slot, if it is still there. `ran`: the step was not put off.
    fn pump(&mut self, now: u64, rnd: &mut Pool, Tracked(b): Tracked<&mut Budget>) -> (res: (UnitOut, bool))
        requires
            old(self).wf(),
            old(self).view().backlog.len() > 0,
            old(b).n() >= x_pump(old(self).size()),
        ensures
            final(self).wf(),
            drawn_pool(final(rnd)@, old(rnd)@),
            unit_ok(old(self).view(), Unit::Pump { now, rnd: rand_of(final(rnd)@) }, res.0.2@[0]) || unit_ok(
                old(self).view(),
                Unit::Deferred { pool: old(rnd)@ },
                res.0.2@[0],
            ),
            tail_ok(res.0, final(self).view()),
            unit_served(old(self).view(), res.0.1@, res.0.2@),
            units_frame(old(self).view(), final(self).view(), Some(res.0.1@)),
            unit_frame(old(self).view(), final(self).view(), res.0.0),
            // the ring's head was served, unless the unit is deferred
            res.0.0 matches Some(c) ==> c == res.0.1@,
            if res.1 {
                &&& head_pumped(old(self).view(), now, rand_of(final(rnd)@), res.0.1@, res.0.2@[0])
                &&& ring_popped(old(self).view().backlog, final(self).view().backlog, res.0.1@)
                &&& unit_ok(old(self).view(), Unit::Pump { now, rnd: rand_of(final(rnd)@) }, res.0.2@[0])
                &&& tail_served(res.0.1@, res.0.2@)
                &&& pump_less(old(self).view(), final(self).view(), res.0.1@)
                &&& res.0.0 is None ==> !final(self).view().slots.contains_key(res.0.1@)
            } else {
                &&& final(self).view() == old(self).view() && res.0.0 is None
                &&& starved(old(rnd)@, old(self).view().route, None)
                &&& unit_ok(old(self).view(), Unit::Deferred { pool: old(rnd)@ }, res.0.2@[0])
            },
            timer_left(old(self).view(), now, res.0, final(self).view()),
            cids_drawn(old(self).view().route, final(self).view().route, final(rnd)@, N_RANGES as int),
            old(b).n() - final(b).n() <= x_pump(old(self).size()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_unit_pump(),
    ;

    /// Every record that waits in `slot`'s loss recovery, counted: one `Unit::Slot` step each (`r`), so that the
    /// transmit that follows has every acknowledgment read (RFC 9002 §6, RFC 9000 §13.3).
    fn drain(&mut self, slot: ConnId, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<Seq<SpecServer>>)
        requires
            old(self).wf(),
            old(self).view().slots.contains_key(slot),
            old(b).n() >= crate::units_g::costs::x_drain(),
        ensures
            final(self).wf(),
            crate::units_g::transmit::drained_to(old(self).view(), slot, r@, final(self).view()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + crate::mem_ask::m_drain(),
            old(b).n() - final(b).n() <= crate::units_g::costs::x_drain(),
    ;

    /// `slot`'s datagrams, at most `MAX_POLLS`, each sent through `io` and recorded with its result (`sent_ok`, up to the view `r`), then
    /// one poll of its CID updates (`polled_on`): a datagram may have been the first with one of the client's IDs, whose reset token the
    /// table must hold before the next datagram comes (RFC 9000 §10.3.1; docs/rca/2026-12-25-token-before-use.md).
    fn transmit<I: Io>(&mut self, slot: ConnId, now: u64, io: &mut I, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<SpecServer>)
        requires
            old(self).wf(),
            old(self).view().slots.contains_key(slot),
            crate::theorem::none_waiting(old(self).view().slots[slot].q),
            old(b).n() >= x_transmit(out_max(), old(self).size()) || crate::told_token::silent(old(self).view().slots[slot].q) && old(b).n()
                >= crate::units_g::costs::x_silent(),
        ensures
            // a connection that sends nothing more costs little, and adds nothing to the history (RFC 9000 §10.2.2)
            crate::told_token::silent(old(self).view().slots[slot].q) ==> final(self).view().size == old(self).view().size,
            crate::told_token::silent(old(self).view().slots[slot].q) ==> old(b).n() - final(b).n() <= crate::units_g::costs::x_silent()
                && final(self).view().hist.len() == old(self).view().hist.len(),
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).view().hist) ==> final(io).seen().sent == sent_of(
                final(self).view().hist,
            ),
            final(self).wf(),
            sent_ok(old(self).view(), slot, now, r@),
            polled_out(old(self).view(), slot, now, r@),
            admitted_ok(old(self).view(), r@),
            polled_on(r@, slot, final(self).view()),
            unit_frame(old(self).view(), final(self).view(), Some(slot)),
            ring_grew(old(self).view().backlog, final(self).view().backlog),
            final(self).view().hist.len() <= old(self).view().hist.len() + MAX_POLL_DGRAMS,
            now < u64::MAX && ready(old(self).view().slots[slot].q, now) ==> ready(final(self).view().slots[slot].q, now),
            sent_later(old(self).view(), slot, now, final(self).view()),
            old(b).n() - final(b).n() <= x_transmit(sent_since(old(self).view(), final(self).view()), old(self).size()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_unit_transmit(grown(old(self).view().hist, final(self).view().hist)),
            Self::capped() && crate::told_token::silent(old(self).view().slots[slot].q) ==> final(b).asked() <= old(b).asked() + crate::mem_ask::m_silent_sweep(),
    ;

    /// The earliest timer (`TimerIndex`'s minimum, O(1)).
    fn deadline(&self) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            deadline_ok(self.view(), r),
    ;

    fn has_backlog(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.view().backlog.len() > 0),
    ;
}

/// The booted view `sat_Units` starts from.
pub open spec fn sat_boot_view(cfg: SpecConfig, route: quic::route::SpecTable) -> SpecServer {
    SpecServer {
        cfg,
        slots: Map::empty(),
        route,
        timers: Map::empty(),
        backlog: Seq::empty(),
        last_now: 0,
        hist: seq![Ev::Start { cfg }],
        size: 0,
        stop: false,
    }
}

/// `q` with the handshake deadline of a connection accepted at 0.
pub open spec fn sat_hs(q: SpecQuicServer) -> SpecQuicServer {
    let conn = q.h3s.conn;
    SpecQuicServer {
        h3s: quic::api_spec::h3s_view::SpecH3Server {
            conn: quic::api_spec::conn_view::SpecConn {
                hs: quic::api_spec::conn_view::SpecHs { hs_dl: hs_deadline(0), ..conn.hs },
                ..conn
            },
            ..q.h3s
        },
        ..q
    }
}

/// `Units` is satisfiable (design §7.3): a view meeting the invariants `wf` exports (`units_inv`) and `boot`'s
/// ensures; and for `record`, `on_datagram`, `deadline` and `has_backlog`, an input and a result meeting
/// the ensures (the cost clauses by spending nothing). `on_timer`, `pump` and `transmit` are met by every slot step of
/// the view `t`'s connection (`sat_Units_timer`, `sat_Units_pump`, `sat_Units_transmit`), whose satisfiability is `QuicServerApi`'s witness
/// (`sat_QuicServerApi`). `slots_sound` is each connection's own invariant (`QuicServerApi::lemma_wf`), so with a slot it
/// is met where that connection meets it; `pump_less` binds only a pump of an ended connection. `q` makes its reset tokens with
/// the configuration's key, as every connection `accept` makes does (`quictls::api::lemma_accept_kept`, `rand_keyed`).
#[allow(non_snake_case)]
pub proof fn sat_Units(cfg: SpecConfig, from: Addr, q: SpecQuicServer, c: ConnId)
    requires
        quictls::api::qs_resets_with(q, cfg.reset_key),
        // ... and no record waits in its recovery's queue, as at `accept` (`Units::transmit`'s requires).
        crate::theorem::none_waiting(q),
        // ... and keeps its own invariant (`QuicServerApi::lemma_wf`), with the handshake's deadline as `sat_hs` sets it.
        quic::api::conn::conn_inv(sat_hs(q).v_conn_spec()),
    ensures
        ({
            let s0 = sat_boot_view(cfg, quic::api::route::route_empty());
            let e = Ev::Clock { read: 7, now: 7, slept: None };
            let s1 = SpecServer { hist: s0.hist.push(e), last_now: 7, ..s0 };
            let rnd = Seq::new(RAND_POOL as nat, |i: int| 0u8);
            let s2 = SpecServer { hist: s0.hist.push(Ev::Recv { now: 0, from, bytes: Seq::empty() }), ..s0 };
            let t = SpecServer {
                slots: Map::empty().insert(c, SpecSlot { q: sat_hs(q), mem: 0, addrs: Map::empty(), started: 0 }),
                timers: Map::empty().insert(c, 5),
                backlog: seq![c],
                ..s0
            };
            &&& units_inv(s0) && booted(s0) && timers_armed(s0)
            &&& observable(e, s0.last_now) && observe_ok(s0, e, s1) && units_inv(s1)
            &&& drawn_pool(rnd, rnd)
            &&& dispatch_ok(s0, Seq::empty(), from, 0, rand_of(rnd), s2) && admitted_ok(s0, s2) && unit_frame(
                s0,
                s2,
                None,
            ) && units_inv(s2)
            &&& units_inv(t)
            &&& forall|q1: SpecQuicServer| #[trigger] transmit_step(sat_hs(q), 9, q1, None, Seq::empty()) ==> {
                let t1 = sat_moved(t, c, q1);
                sent_ok(t, c, 9, t1) && polled_out(t, c, 9, t1) && admitted_ok(t, t1) && unit_frame(t, t1, Some(c)) && units_inv(t1)
            }
            &&& deadline_ok(s0, None) && deadline_ok(t, Some(5)) && timer_due(t, 5)
            &&& t.backlog.len() > 0
            &&& slots_sound(s0) && slots_sound(s1) && slots_sound(s2)
            &&& crate::theorem::routes_held(s0) && crate::theorem::routes_held(s1) && crate::theorem::routes_held(s2)
            &&& forall|q1: SpecQuicServer| #[trigger] slot_sound(q1) ==> slots_sound(sat_moved(t, c, q1))
            &&& forall|q1: SpecQuicServer| !conn_ended(sat_hs(q)) ==> #[trigger] pump_less(t, sat_moved(t, c, q1), c)
            &&& slot_tail(c, seq![t]) && seq![t].last() == t
            &&& forall|q1: SpecQuicServer, ev: Seq<AppEvent>| #[trigger]
                timeout_step(sat_hs(q), 5, rand_of(rnd).conn, q1, ev) && timer_ids(t.route, rand_of(rnd).conn, sat_hs(q), q1) ==> {
                    let t1 = sat_moved(t, c, q1);
                    unit_ok(t, Unit::Timer { now: 5, rnd: rand_of(rnd) }, t1) && unit_frame(t, t1, Some(c)) && units_inv(
                        t1,
                    )
                }
            &&& forall|q1: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat)| #[trigger]
                pump_step(sat_hs(q), 5, rand_of(rnd), q1, ev, prog) ==> {
                    let t1 = sat_moved(t, c, q1);
                    unit_ok(t, Unit::Pump { now: 5, rnd: rand_of(rnd) }, t1) && unit_frame(t, t1, Some(c)) && units_inv(t1)
                }
        }),
{
    let route = quic::api::route::route_empty();
    let s0 = sat_boot_view(cfg, route);
    let e = Ev::Clock { read: 7, now: 7, slept: None };
    let s1 = SpecServer { hist: s0.hist.push(e), last_now: 7, ..s0 };
    let rnd = Seq::new(RAND_POOL as nat, |i: int| 0u8);
    let s2 = SpecServer { hist: s0.hist.push(Ev::Recv { now: 0, from, bytes: Seq::empty() }), ..s0 };
    let q = sat_hs(q);
    let slot = SpecSlot { q, mem: 0, addrs: Map::empty(), started: 0 };
    let t = SpecServer {
        slots: Map::empty().insert(c, slot),
        timers: Map::empty().insert(c, 5),
        backlog: seq![c],
        ..s0
    };
    assert(s0.slots.dom() =~= Set::<ConnId>::empty());
    assert(t.slots.dom() =~= set![c]);
    assert(set![c].len() == 1) by {
        assert(set![c] =~= Set::<ConnId>::empty().insert(c));
    }
    assert(n_max() >= 0);
    // the empty datagram routes nowhere (no header, too short for a reset token)
    assert(route_spec(route, Seq::empty()) == quic::route::SpecRoute::Drop) by {
        reveal_with_fuel(quic::header::rfc_header, 1);
    }
    assert(slots_inv(s0.cfg.reset_key, s0.slots, s0.timers)) by {
        reveal(slots_inv);
    }
    assert(units_inv(s0));
    assert(booted(s0));
    assert(observe_ok(s0, e, s1));
    assert(s1.slots.dom() =~= Set::<ConnId>::empty());
    assert(units_inv(s1));
    assert(dispatch_ok(s0, Seq::empty(), from, 0, rand_of(rnd), s2));
    crate::units_g::draw::lemma_drawn_refl(rnd);
    assert(drawn_pool(rnd, rnd));
    assert(admitted_ok(s0, s2));
    assert(unit_frame(s0, s2, None));
    assert(units_inv(s2));
    assert(slots_sound(s0) && slots_sound(s1) && slots_sound(s2)) by {
        reveal(slots_sound);
    }
    assert(crate::theorem::routes_held(s0) && crate::theorem::routes_held(s1) && crate::theorem::routes_held(s2)) by {
        reveal(crate::theorem::routes_held);
    }
    assert forall|q1: SpecQuicServer| #[trigger] slot_sound(q1) implies slots_sound(sat_moved(t, c, q1)) by {
        reveal(slots_sound);
    }
    assert forall|q1: SpecQuicServer| !conn_ended(q) implies #[trigger] pump_less(t, sat_moved(t, c, q1), c) by {
        reveal(pump_less);
    }
    assert(mem_ok(t));
    assert(t.backlog[0] == c);
    assert(t.backlog.contains(c));
    assert(slots_inv(t.cfg.reset_key, t.slots, t.timers)) by {
        reveal(slots_inv);
        lemma_unfold_v_hs_dl_spec(q.h3s.conn);
    }
    assert(units_inv(t));
    assert(deadline_ok(s0, None));
    assert(t.timers.contains_key(c) && t.timers[c] == 5);
    assert(deadline_ok(t, Some(5)));
    assert(timer_due(t, 5));
    assert(t.backlog[0] == c);
    assert(seq![t].last() == t);
    assert(t.slots[c] == slot);
    assert forall|q1: SpecQuicServer| #[trigger] transmit_step(q, 9, q1, None, Seq::empty()) implies {
        let t1 = sat_moved(t, c, q1);
        sent_ok(t, c, 9, t1) && polled_out(t, c, 9, t1) && admitted_ok(t, t1) && unit_frame(t, t1, Some(c)) && units_inv(t1)
    } by {
        sat_Units_transmit(t, c, q1, 9);
    }
    assert forall|q1: SpecQuicServer, ev: Seq<AppEvent>| #[trigger]
        timeout_step(q, 5, rand_of(rnd).conn, q1, ev) && timer_ids(t.route, rand_of(rnd).conn, q, q1) implies {
        let t1 = sat_moved(t, c, q1);
        unit_ok(t, Unit::Timer { now: 5, rnd: rand_of(rnd) }, t1) && unit_frame(t, t1, Some(c)) && units_inv(t1)
    } by {
        sat_Units_timer(t, c, q1, 5, rnd, ev);
    }
    assert forall|q1: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat)| #[trigger]
        pump_step(q, 5, rand_of(rnd), q1, ev, prog) implies {
        let t1 = sat_moved(t, c, q1);
        unit_ok(t, Unit::Pump { now: 5, rnd: rand_of(rnd) }, t1) && unit_frame(t, t1, Some(c)) && units_inv(t1)
    } by {
        sat_Units_pump(t, q1, 5, rnd, ev, prog);
    }
    // ... and that boot's view is one that the statement of a turn can be met from (`lemma_turn_satisfiable`)
    assert(crate::theorem::server_ok(s0.hist, cfg)) by {
        crate::theorem::lemma_turn_satisfiable(cfg, s0);
    }
}

/// `s` after a step moved slot `c`'s connection to `q1` and set its timer by the slot's handshake deadline, as `settle`
/// does.
pub open spec fn sat_moved(s: SpecServer, c: ConnId, q1: SpecQuicServer) -> SpecServer {
    SpecServer {
        slots: s.slots.insert(c, SpecSlot { q: q1, ..s.slots[c] }),
        timers: s.timers.insert(c, hs_deadline(s.slots[c].started)),
        ..s
    }
}

proof fn lemma_sat_moved(s: SpecServer, c: ConnId, q1: SpecQuicServer)
    requires
        slots_inv(s.cfg.reset_key, s.slots, s.timers),
        s.slots.contains_key(c),
        quictls::api::accept_kept(s.slots[c].q, q1),
    ensures
        slots_inv(s.cfg.reset_key, sat_moved(s, c, q1).slots, sat_moved(s, c, q1).timers),
{
    reveal(slots_inv);
    let t = sat_moved(s, c, q1);
    assert forall|d: ConnId| #[trigger] t.slots.contains_key(d) implies slot_inv(s.cfg.reset_key, t.slots[d], d, t.timers) by {
        assert(s.slots.contains_key(d));
    }
}

/// `transmit`'s contract is met wherever a poll that finds nothing to send is.
#[allow(non_snake_case)]
pub proof fn sat_Units_transmit(s: SpecServer, c: ConnId, q1: SpecQuicServer, now: u64)
    requires
        units_inv(s),
        s.slots.contains_key(c),
        crate::theorem::none_waiting(s.slots[c].q),
        // each connection's own (`QuicServerApi::lemma_wf`): a `ready` one stays so (`sends_chain`)
        quic::api::conn::conn_inv(s.slots[c].q.v_conn_spec()),
        transmit_step(s.slots[c].q, now, q1, None, Seq::empty()),
        work_due(q1) ==> s.backlog.contains(c),
    ensures
        ({
            let s2 = sat_moved(s, c, q1);
            sent_ok(s, c, now, s2) && polled_out(s, c, now, s2) && admitted_ok(s, s2) && unit_frame(s, s2, Some(c)) && units_inv(s2)
        }),
{
    let s2 = sat_moved(s, c, q1);
    assert(s2.slots.dom() =~= s.slots.dom());
    quictls::api::lemma_accept_kept(s.slots[c].q, q1);
    assert(s.hist.take(s.hist.len() as int) =~= s.hist);
    assert(units_frame(s, s2, Some(c)));
    assert(crate::theorem::none_waiting(q1)) by {
        reveal(transmit_step);
    }
    let q0 = s.slots[c].q;
    crate::wake::lemma_transmit_later(q0, now, q1, None, Seq::empty());
    crate::order::lemma_chain_ready_one(q0, now);
    crate::order::lemma_chain_ready_push(seq![q0], now, q1);
    assert(seq![q0].push(q1) =~= seq![q0, q1]);
    assert(sends_chain(s, c, now, s2, seq![q0, q1], Seq::empty()));
    lemma_sat_moved(s, c, q1);
    assert(units_inv(s2));
}

/// What `on_timeout` ensures of a connection's IDs besides `timeout_step`, as a timer's unit says it.
pub open spec fn timer_ids(route: quic::route::SpecTable, rand: Seq<u8>, q0: SpecQuicServer, q1: SpecQuicServer) -> bool {
    &&& crate::theorem::conn_fresh(route, rand) && q1.h3s.conn.v_phase_spec() is Open
        ==> quic::api_spec::conn_paths::v_short_refused(q0.h3s.conn, q1.h3s.conn, rand)
    &&& !crate::theorem::conn_fresh(route, rand) ==> q1.h3s.conn.cids.issued_g == q0.h3s.conn.cids.issued_g
}

/// `on_timer`'s contract is met wherever its slot step is (`timeout_step`, `QuicServerApi::on_timeout`'s relation):
/// the slot `c` due at `now` moves from `q0` to `q1`, its timer set again, nothing else.
#[allow(non_snake_case)]
pub proof fn sat_Units_timer(
    s: SpecServer,
    c: ConnId,
    q1: SpecQuicServer,
    now: u64,
    rnd: Seq<u8>,
    ev: Seq<AppEvent>,
)
    requires
        units_inv(s),
        s.slots.contains_key(c),
        s.timers.contains_key(c),
        s.timers[c] <= now,
        timeout_step(s.slots[c].q, now, rand_of(rnd).conn, q1, ev),
        timer_ids(s.route, rand_of(rnd).conn, s.slots[c].q, q1),
        work_due(q1) ==> s.backlog.contains(c),
    ensures
        ({
            let s2 = sat_moved(s, c, q1);
            &&& timer_due(s, now)
            &&& unit_ok(s, Unit::Timer { now, rnd: rand_of(rnd) }, s2)
            &&& unit_frame(s, s2, Some(c))
            &&& units_inv(s2)
        }),
{
    let s2 = sat_moved(s, c, q1);
    assert(s2.slots.dom() =~= s.slots.dom());
    assert(s2.slots[c].q == q1);
    quictls::api::lemma_accept_kept(s.slots[c].q, q1);
    assert(timer_due(s, now));
    assert(timeout_step(s.slots[c].q, now, rand_of(rnd).conn, s2.slots[c].q, ev));
    assert(units_frame(s, s2, Some(c)));
    let rs = rand_of(rnd);
    assert(s.timers.contains_key(c) && s.timers[c] <= now && s.slots.contains_key(c) && s2.slots.contains_key(c)
        && timeout_step(s.slots[c].q, now, rs.conn, s2.slots[c].q, ev) && units_frame(s, s2, Some(c)) && s2.hist
        == s.hist);
    assert(exists|c2: ConnId, ev2: Seq<AppEvent>|
        s.timers.contains_key(c2) && s.timers[c2] <= now && s.slots.contains_key(c2) && s2.slots.contains_key(c2)
            && s2.slots[c2].started == s.slots[c2].started && #[trigger] timeout_step(s.slots[c2].q, now, rs.conn, s2.slots[c2].q, ev2) && units_frame(
            s,
            s2,
            Some(c2),
        ) && s2.hist == s.hist);
    let u = Unit::Timer { now, rnd: rs };
    assert(u matches Unit::Timer { now: n2, rnd: r2 } && n2 == now && r2 == rs);
    assert(unit_step(s, u, s2));
    assert(admitted_ok(s, s2));
    assert(unit_frame(s, s2, Some(c)));
    assert(mem_ok(s2));
    lemma_sat_moved(s, c, q1);
    assert(units_inv(s2));
}

/// `pump`'s contract is met wherever its slot step is (`pump_step`, `QuicServerApi::pump_backlog`'s relation), for
/// the slot at the backlog's head.
#[allow(non_snake_case)]
pub proof fn sat_Units_pump(
    s: SpecServer,
    q1: SpecQuicServer,
    now: u64,
    rnd: Seq<u8>,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
)
    requires
        units_inv(s),
        s.backlog.len() > 0,
        pump_step(s.slots[s.backlog[0]].q, now, rand_of(rnd), q1, ev, prog),
    ensures
        ({
            let c = s.backlog[0];
            let s2 = sat_moved(s, c, q1);
            &&& unit_ok(s, Unit::Pump { now, rnd: rand_of(rnd) }, s2)
            &&& unit_frame(s, s2, Some(c))
            &&& units_inv(s2)
        }),
{
    let c = s.backlog[0];
    assert(s.slots.contains_key(c));
    assert(s.backlog.contains(c));
    let s2 = sat_moved(s, c, q1);
    assert(s2.slots.dom() =~= s.slots.dom());
    assert(s2.slots[c].q == q1);
    quictls::api::lemma_accept_kept(s.slots[c].q, q1);
    assert(pump_step(s.slots[c].q, now, rand_of(rnd), s2.slots[c].q, ev, prog));
    assert(units_frame(s, s2, Some(c)));
    let u = Unit::Pump { now, rnd: rand_of(rnd) };
    assert(u matches Unit::Pump { now: n2, rnd: r2 } && n2 == now && r2 == rand_of(rnd));
    assert(unit_step(s, u, s2));
    assert(admitted_ok(s, s2));
    assert(unit_frame(s, s2, Some(c)));
    assert(mem_ok(s2));
    lemma_sat_moved(s, c, q1);
    assert(units_inv(s2));
}

} // verus!
