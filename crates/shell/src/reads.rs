//! Master clause A1 over the run (RFC 9000 §2.2, RFC 9114 §4.1): what HTTP/3 has read of each stream of an open connection is
//! the first bytes, in order, that the STREAM frames of the packets it processed carry. The frames are those the run itself
//! names: of the packets the connection's keys open in the datagrams dispatched to it, since the one that made it
//! (`unit_took`, `made_took`); no other unit gives a connection a frame. quictls proves each call's step (`qsg::reads`).
//! The same frames say why each RESET_STREAM and STOP_SENDING was sent (`resets_reasoned`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_rx::{conn_read_still, conn_rx_run};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_held_ok;
#[cfg(verus_keep_ghost)]
use quic::h3s_rxall::h3s_read;
#[cfg(verus_keep_ghost)]
use quic::h3s_whyrun::resets_reasoned;
#[cfg(verus_keep_ghost)]
use quic::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
#[cfg(verus_keep_ghost)]
use quic::streams::{chunks_in, fin_in};
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::route::{CidUpdate, ConnId, SpecRoute};
use h3::message::SpecResponse;
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::qsg::reads::*;

verus! {

/// `gs` are the frames connection `a` took in unit `u`: none, or those processed of the packets it opened in `u`'s
/// datagram, then of a datagram it opened again once TLS completed (RFC 9001 §5.7), `u`'s or the one it had kept.
pub open spec fn unit_took(a: SpecQuicServer, u: Unit, gs: Seq<SpecFrame>) -> bool {
    match u {
        Unit::Datagram { d, now, .. } => gs.len() == 0 || dgram_took(a, d, now, gs),
        Unit::Pump { now, .. } => gs.len() == 0 || pump_took(a, now, gs),
        _ => gs.len() == 0,
    }
}

pub open spec fn dgram_took(a: SpecQuicServer, d: Seq<u8>, now: u64, gs: Seq<SpecFrame>) -> bool {
    exists|t: Took, v: SpecQuicServer, t2: Took|
        #[trigger] both_frames(t, t2) == gs && took_first(a, d, now, t) && #[trigger] took_again(v, d, now, t2)
}

pub open spec fn pump_took(a: SpecQuicServer, now: u64, gs: Seq<SpecFrame>) -> bool {
    exists|v: SpecQuicServer, t: Took| gs == t.frames() && #[trigger] took_stash(a, v, now, t)
}

/// `gs` are the frames of the packets processed in the datagram that made a connection.
pub open spec fn made_took(u: Unit, gs: Seq<SpecFrame>) -> bool {
    u matches Unit::Datagram { d, .. } && exists|t: Took| gs == t.frames() && #[trigger] took_open(d, t)
}

/// `gs[i]` are the frames slot `c`'s connection took in unit `i`.
pub open spec fn took_run(run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId, gs: Seq<Seq<SpecFrame>>) -> bool {
    &&& gs.len() == units.len()
    &&& forall|i: int|
        0 <= i < units.len() && run[i + 1].slots.contains_key(c) ==> if run[i].slots.contains_key(c) {
            unit_took(run[i].slots[c].q, units[i], #[trigger] gs[i])
        } else {
            made_took(units[i], gs[i])
        }
}

/// The frames of `gs` since slot `c`'s connection at view `k` was made, in order.
pub open spec fn took_since(run: Seq<SpecServer>, c: ConnId, gs: Seq<Seq<SpecFrame>>, k: nat) -> Seq<SpecFrame>
    decreases k,
{
    if k == 0 {
        Seq::empty()
    } else if run[k - 1].slots.contains_key(c) {
        took_since(run, c, gs, (k - 1) as nat) + gs[k - 1]
    } else {
        gs[k - 1]
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
//# Endpoints MUST be able to deliver stream data to an application as an
//# ordered byte stream.
/// Of stream `x` of connection `q`, HTTP/3 has read the first bytes that the STREAM frames `fs` carry there, in order, and an
/// end it read is a FIN's: exactly those of a request stream it is receiving or a stream of the client's, a prefix of them of
/// a request whose head it has.
pub open spec fn stream_read(q: SpecQuicServer, fs: Seq<SpecFrame>, x: u64) -> bool {
    let v = q.h3s;
    let m = rfc_received(chunks_in(fs, x));
    let (n, fin) = h3s_read(v, x);
    let b = rfc_prefix(m, n);
    &&& n <= rfc_contiguous(m)
    &&& fin ==> fin_in(fs, x, n)
    &&& v.conn.streams.streams is Some ==> {
        &&& x % 4 == 0 && v.h3.v_req_receiving(x) ==> v.h3.v_req_hist(x).0 == b
        &&& x % 4 == 0 && v.h3.v_req_known(x) && v.h3.v_req_state(x)->0.head ==> v.h3.v_req_hist(x).0.is_prefix_of(b)
        &&& x % 4 == 2 && v.h3.v_uni_known(x) ==> v.h3.v_uni_hist(x).0 == b
    }
}

/// `stream_read` of every stream, while the connection is open: one that has ended reads nothing more.
#[verifier::opaque]
pub open spec fn conn_read(q: SpecQuicServer, fs: Seq<SpecFrame>) -> bool {
    q.h3s.conn.v_phase_spec() is Open ==> forall|x: u64| #[trigger] stream_read(q, fs, x)
}

/// Slot `c`'s connection, at every view that has it, has read what it took since it was made.
pub open spec fn slot_reads(run: Seq<SpecServer>, c: ConnId, gs: Seq<Seq<SpecFrame>>, k: int) -> bool {
    run[k].slots.contains_key(c) ==> {
        &&& took_all(run[k].slots[c].q, took_since(run, c, gs, k as nat))
        &&& conn_read(run[k].slots[c].q, took_since(run, c, gs, k as nat))
        // RFC 9000 §3.5, RFC 9114 §4.1, §4.1.1: each RESET_STREAM it has sent, it had a reason for.
        &&& resets_reasoned(run[k].slots[c].q.h3s, took_since(run, c, gs, k as nat))
    }
}

/// What HTTP/3 has read of a stream it has still read after a unit; once it has read a stream to its end it reads no more.
pub open spec fn reads_kept(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    b.h3s.conn.v_phase_spec() is Open ==> forall|x: u64| #[trigger] read_kept(a, b, x)
}

pub open spec fn read_kept(a: SpecQuicServer, b: SpecQuicServer, x: u64) -> bool {
    &&& h3s_read(a.h3s, x).0 <= h3s_read(b.h3s, x).0
    &&& h3s_read(a.h3s, x).1 ==> h3s_read(b.h3s, x) == h3s_read(a.h3s, x)
}

/// `reads_kept` of slot `c`'s connection in unit `i`.
pub open spec fn slot_keeps(run: Seq<SpecServer>, c: ConnId, i: int) -> bool {
    run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c) ==> reads_kept(run[i].slots[c].q, run[i + 1].slots[c].q)
}

pub open spec fn reads_with(run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId, gs: Seq<Seq<SpecFrame>>) -> bool {
    &&& took_run(run, units, c, gs)
    &&& forall|k: int| 0 <= k < run.len() ==> #[trigger] slot_reads(run, c, gs, k)
    &&& forall|i: int| 0 <= i < units.len() ==> #[trigger] slot_keeps(run, c, i)
}

/// Clause A1 of every connection, at every view of the run.
#[verifier::opaque]
pub open spec fn reads_ok(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|c: ConnId| #[trigger] conn_reads(run, units, c)
}

pub open spec fn conn_reads(run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId) -> bool {
    exists|gs: Seq<Seq<SpecFrame>>| #[trigger] reads_with(run, units, c, gs)
}

pub proof fn lemma_reads_boot(s0: SpecServer)
    requires
        first_view(s0),
    ensures
        reads_ok(seq![s0], Seq::<Unit>::empty()),
{
    reveal(reads_ok);
    assert forall|c: ConnId| #[trigger] conn_reads(seq![s0], Seq::<Unit>::empty(), c) by {
        assert(reads_with(seq![s0], Seq::<Unit>::empty(), c, Seq::<Seq<SpecFrame>>::empty()));
    }
}

/// A unit's step of a connection in the table takes the frames `unit_took` allows.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_took(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> (gs: Seq<SpecFrame>)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        unit_took(old.slots[c].q, u, gs),
        conn_rx_run(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, gs),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    let none = Seq::<SpecFrame>::empty();
    if a == b {
        quic::api_spec::conn_rx::lemma_rx_run_refl(a.h3s.conn);
        return none;
    }
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_dgram_took(old, d, from, now, rnd, new, c),
        Unit::Told { c: c1, d, from, now } => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
            assert(c1 == c);
            lemma_reads_reset(a, tail, now, b, ev);
            none
        },
        Unit::Timer { now, rnd } => {
            let (c1, ev) = choose|c1: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(c1) && old.slots.contains_key(c1) && new.slots.contains_key(c1) && #[trigger] timeout_step(
                    old.slots[c1].q, now, rnd.conn, new.slots[c1].q, ev) && units_frame(old, new, Some(c1));
            lemma_reads_timeout(a, now, rnd.conn, b, ev);
            none
        },
        Unit::Pump { now, rnd } => {
            let (c1, ev, prog) = choose|c1: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(c1) && old.slots.contains_key(c1) && new.slots.contains_key(c1) && #[trigger] pump_step(
                    old.slots[c1].q, now, rnd, new.slots[c1].q, ev, prog) && units_frame(old, new, Some(c1));
            let (v, t) = lemma_reads_pump(a, now, rnd, b, ev, prog);
            if t == took_none() {
                lemma_none_frames();
            } else {
                assert(took_stash(a, v, now, t));
                assert(pump_took(a, now, t.frames()));
            }
            t.frames()
        },
        Unit::Transmit { slot, now } => {
            lemma_sent_took(old, slot, now, new);
            none
        },
        Unit::Slot { c: c1 } => {
            lemma_call_took(a, b);
            none
        },
        Unit::Part { c: c1, end, now } => {
            if !end && a.h3s.started {
                let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev);
                lemma_reads_part(a, b, ev, now);
            } else {
                lemma_reads_part(a, b, Seq::empty(), now);
            }
            none
        },
        _ => none,
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_took(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId) -> (gs: Seq<
    SpecFrame,
>)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q != new.slots[c].q,
    ensures
        unit_took(old.slots[c].q, Unit::Datagram { d, from, now, rnd }, gs),
        conn_rx_run(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, gs),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match shell_route(old, d, from) {
        SpecRoute::Existing(c1) => {
            assert(old.slots.contains_key(c1) && delivered(old, c1, d, from, now, rnd, new));
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c1], from, path, new.slots[c1]) && #[trigger] receive_step(
                    old.slots[c1].q, d, path, now, rnd, new.slots[c1].q, ev);
            assert(c1 == c);
            let (t, v, t2) = lemma_reads_receive(a, d, path, now, rnd, b, ev);
            assert(took_first(a, d, now, t) && took_again(v, d, now, t2));
            assert(dgram_took(a, d, now, both_frames(t, t2)));
            both_frames(t, t2)
        },
        SpecRoute::Reset(c1) => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c1].q, tail, now, new.slots[c1].q, ev);
            assert(c1 == c);
            lemma_reads_reset(a, tail, now, b, ev);
            Seq::empty()
        },
        _ => {
            assert(false);
            Seq::empty()
        },
    }
}

/// The shell's own call takes no frame.
proof fn lemma_call_took(a: SpecQuicServer, b: SpecQuicServer)
    requires
        shell_moved(a, b),
    ensures
        conn_rx_run(a.h3s.conn, b.h3s.conn, Seq::empty()),
{
    let resp = arbitrary::<SpecResponse>();
    let (ok, okb) = (Ok::<(), SendError>(()), Ok::<usize, SendError>(0));
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) {
        let out = choose|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out);
        lemma_reads_shell(a, b, out, 0, resp, Seq::empty(), true, Seq::empty(), ok, okb);
    } else if qs_retire_step(a, b) || quictls::api::qs_count_step(a, b) {
        lemma_reads_shell(a, b, Seq::empty(), 0, resp, Seq::empty(), true, Seq::empty(), ok, okb);
    } else {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>|
            #[trigger] respond_step(a, id, resp, fin, b, ev, r);
        lemma_reads_shell(a, b, Seq::empty(), id, resp, Seq::empty(), fin, ev, r, okb);
    }
}

/// A transmit unit's sends take no frame.
pub proof fn lemma_sent_took(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
    ensures
        conn_rx_run(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, Seq::empty()),
        conn_read_still(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
        new.slots[c].q.h3s.emitted == old.slots[c].q.h3s.emitted,
        new.slots[c].q.log == old.slots[c].q.log,
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_chain_took(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k, k);
    if chain[k + 1] != chain[k] {
        lemma_reads_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        crate::heard_step::lemma_transmit_rx(chain[k], now, chain[k + 1], None, Seq::empty());
        lemma_quiet_twice(chain[0], chain[k], chain[k + 1]);
    }
}

proof fn lemma_quiet_twice(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer)
    requires
        conn_rx_run(a.h3s.conn, b.h3s.conn, Seq::empty()),
        conn_rx_run(b.h3s.conn, c.h3s.conn, Seq::empty()),
        conn_read_still(a.h3s.conn, b.h3s.conn),
        conn_read_still(b.h3s.conn, c.h3s.conn),
    ensures
        conn_rx_run(a.h3s.conn, c.h3s.conn, Seq::empty()),
        conn_read_still(a.h3s.conn, c.h3s.conn),
{
    quic::api_spec::conn_rx::lemma_still_trans(a.h3s.conn, b.h3s.conn, c.h3s.conn);
    quic::api_spec::conn_rx::lemma_rx_run_trans(a.h3s.conn, b.h3s.conn, c.h3s.conn, Seq::empty(), Seq::empty());
    assert(Seq::<SpecFrame>::empty() + Seq::<SpecFrame>::empty() =~= Seq::<SpecFrame>::empty());
}

pub proof fn lemma_chain_took(
    h: Seq<Ev>,
    n0: int,
    s0: SpecSlot,
    now: u64,
    paths: Seq<PathId>,
    chain: Seq<SpecQuicServer>,
    k: int,
    i: int,
)
    requires
        0 <= i <= k,
        forall|j: int| 0 <= j < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, j),
    ensures
        conn_rx_run(chain[0].h3s.conn, chain[i].h3s.conn, Seq::empty()),
        conn_read_still(chain[0].h3s.conn, chain[i].h3s.conn),
        chain[i].h3s.emitted == chain[0].h3s.emitted,
        chain[i].log == chain[0].log,
    decreases i,
{
    if i == 0 {
        quic::api_spec::conn_rx::lemma_still_refl(chain[0].h3s.conn);
        quic::api_spec::conn_rx::lemma_rx_run_refl(chain[0].h3s.conn);
    } else {
        lemma_chain_took(h, n0, s0, now, paths, chain, k, i - 1);
        assert(sent_at(h, n0, s0, now, paths, chain, i - 1));
        let bytes = h[n0 + i - 1]->Sent_bytes;
        lemma_reads_transmit(chain[i - 1], now, chain[i], Some(paths[i - 1]), bytes);
        crate::heard_step::lemma_transmit_rx(chain[i - 1], now, chain[i], Some(paths[i - 1]), bytes);
        lemma_quiet_twice(chain[0], chain[i - 1], chain[i]);
    }
}

/// The frames of the datagram that made slot `c`'s connection.
proof fn lemma_new_took(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> (gs: Seq<SpecFrame>)
    requires
        unit_ok(old, u, new),
        !old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        made_took(u, gs),
        took_all(new.slots[c].q, gs),
{
    hide(unit_ok);
    let (d, now, rnd, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let t = lemma_took_accept(d, 0, now, rnd, tp, new.slots[c].q, ev);
    assert(took_open(d, t));
    t.frames()
}

/// `conn_read` from the frames taken.
proof fn lemma_conn_read(q: SpecQuicServer, fs: Seq<SpecFrame>)
    requires
        took_all(q, fs),
        h3s_held_ok(q.h3s),
    ensures
        conn_read(q, fs),
{
    reveal(conn_read);
    if q.h3s.conn.v_phase_spec() is Open {
        assert forall|x: u64| #[trigger] stream_read(q, fs, x) by {
            lemma_took_read(q, fs, x);
        }
    }
}

proof fn lemma_reads_kept(a: SpecQuicServer, b: SpecQuicServer, gs: Seq<SpecFrame>)
    requires
        conn_rx_run(a.h3s.conn, b.h3s.conn, gs),
        h3s_held_ok(a.h3s),
        h3s_held_ok(b.h3s),
    ensures
        reads_kept(a, b),
{
    if b.h3s.conn.v_phase_spec() is Open {
        assert(a.h3s.conn.v_phase_spec() is Open) by {
            reveal(conn_rx_run);
        }
        assert forall|x: u64| #[trigger] read_kept(a, b, x) by {
            quic::h3s_rxrun::lemma_read_on(a.h3s, b.h3s, gs, x);
        }
    }
}

/// `took_since` of a view reads the run only up to it.
proof fn lemma_since_push(run: Seq<SpecServer>, new: SpecServer, c: ConnId, gs: Seq<Seq<SpecFrame>>, g: Seq<SpecFrame>, k: nat)
    requires
        k < run.len(),
        run.len() == gs.len() + 1,
    ensures
        took_since(run.push(new), c, gs.push(g), k) == took_since(run, c, gs, k),
    decreases k,
{
    if k > 0 {
        lemma_since_push(run, new, c, gs, g, (k - 1) as nat);
        assert(run.push(new)[k - 1] == run[k - 1] && gs.push(g)[k - 1] == gs[k - 1]);
    }
}

/// One step appended to a run meeting `reads_ok` meets it.
#[verifier::spinoff_prover]
pub proof fn lemma_run_push_reads(run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        run.len() == units.len() + 1,
        reads_ok(run, units),
        unit_ok(run.last(), u, new),
        slots_held(run.last()),
        slots_held(new),
    ensures
        reads_ok(run.push(new), units.push(u)),
{
    reveal(reads_ok);
    let (run2, units2) = (run.push(new), units.push(u));
    assert forall|c: ConnId| #[trigger] conn_reads(run2, units2, c) by {
        assert(conn_reads(run, units, c));
        let gs = choose|gs: Seq<Seq<SpecFrame>>| #[trigger] reads_with(run, units, c, gs);
        let g = lemma_push_one(run, units, u, new, c, gs);
        assert(reads_with(run2, units2, c, gs.push(g)));
    }
}

/// What one step does to slot `c`: the frames `g` it took, its connection's history of frames, what was read of it kept.
#[verifier::opaque]
spec fn step_reads(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Seq<SpecFrame>) -> bool {
    new.slots.contains_key(c) ==> if old.slots.contains_key(c) {
        &&& unit_took(old.slots[c].q, u, g)
        &&& took_on(old.slots[c].q, new.slots[c].q, g)
        &&& reads_kept(old.slots[c].q, new.slots[c].q)
    } else {
        made_took(u, g) && took_all(new.slots[c].q, g)
    }
}

/// `b` took the frames `g` after `a`. Opaque: unfolded, a step that moves nothing (`a == b`) would unfold for ever.
#[verifier::opaque]
spec fn took_on(a: SpecQuicServer, b: SpecQuicServer, g: Seq<SpecFrame>) -> bool {
    conn_rx_run(a.h3s.conn, b.h3s.conn, g)
}

proof fn lemma_took_on(a: SpecQuicServer, b: SpecQuicServer, g: Seq<SpecFrame>)
    requires
        conn_rx_run(a.h3s.conn, b.h3s.conn, g),
        h3s_held_ok(a.h3s),
        h3s_held_ok(b.h3s),
    ensures
        took_on(a, b, g),
        reads_kept(a, b),
{
    hide(h3s_held_ok);
    lemma_reads_kept(a, b, g);
    reveal(took_on);
}

proof fn lemma_step_had(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> (g: Seq<SpecFrame>)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        h3s_held_ok(old.slots[c].q.h3s),
        h3s_held_ok(new.slots[c].q.h3s),
    ensures
        unit_took(old.slots[c].q, u, g),
        took_on(old.slots[c].q, new.slots[c].q, g),
        reads_kept(old.slots[c].q, new.slots[c].q),
{
    hide(unit_ok);
    hide(unit_took);
    hide(h3s_held_ok);
    hide(reads_kept);
    let g = lemma_slot_took(old, u, new, c);
    lemma_took_on(old.slots[c].q, new.slots[c].q, g);
    g
}

pub proof fn lemma_held_at(s: SpecServer, c: ConnId)
    requires
        slots_held(s),
        s.slots.contains_key(c),
    ensures
        h3s_held_ok(s.slots[c].q.h3s),
{
    hide(h3s_held_ok);
}

proof fn lemma_step_reads(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> (g: Seq<SpecFrame>)
    requires
        unit_ok(old, u, new),
        slots_held(old),
        slots_held(new),
    ensures
        step_reads(old, u, new, c, g),
{
    hide(slots_held);
    hide(unit_ok);
    hide(unit_took);
    hide(made_took);
    hide(h3s_held_ok);
    hide(reads_kept);
    let (had, has) = (old.slots.contains_key(c), new.slots.contains_key(c));
    let g = if has && had {
        lemma_held_at(old, c);
        lemma_held_at(new, c);
        lemma_step_had(old, u, new, c)
    } else if has {
        lemma_new_took(old, u, new, c)
    } else {
        Seq::empty()
    };
    lemma_step_split(old, u, new, c, g);
    g
}

proof fn lemma_step_split(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Seq<SpecFrame>)
    requires
        new.slots.contains_key(c) && old.slots.contains_key(c) ==> unit_took(old.slots[c].q, u, g) && took_on(
            old.slots[c].q, new.slots[c].q, g) && reads_kept(old.slots[c].q, new.slots[c].q),
        new.slots.contains_key(c) && !old.slots.contains_key(c) ==> made_took(u, g) && took_all(new.slots[c].q, g),
    ensures
        step_reads(old, u, new, c, g),
{
    hide(unit_took);
    hide(made_took);
    hide(reads_kept);
    reveal(step_reads);
}

#[verifier::spinoff_prover]
proof fn lemma_push_one(run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer, c: ConnId, gs: Seq<Seq<SpecFrame>>) -> (g: Seq<
    SpecFrame,
>)
    requires
        run.len() == units.len() + 1,
        reads_with(run, units, c, gs),
        unit_ok(run.last(), u, new),
        slots_held(run.last()),
        slots_held(new),
    ensures
        reads_with(run.push(new), units.push(u), c, gs.push(g)),
{
    let g = lemma_step_reads(run.last(), u, new, c);
    lemma_push_took(run, units, u, new, c, gs, g);
    lemma_push_reads(run, units, u, new, c, gs, g);
    lemma_push_keeps(run, units, u, new, c, gs, g);
    g
}

#[verifier::spinoff_prover]
proof fn lemma_push_took(run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer, c: ConnId, gs: Seq<Seq<SpecFrame>>, g: Seq<SpecFrame>)
    requires
        run.len() == units.len() + 1,
        took_run(run, units, c, gs),
        step_reads(run.last(), u, new, c, g),
    ensures
        took_run(run.push(new), units.push(u), c, gs.push(g)),
{
    hide(unit_took);
    hide(made_took);
    reveal(step_reads);
    let n = units.len() as int;
    let (run2, units2, gs2) = (run.push(new), units.push(u), gs.push(g));
    assert forall|i: int| 0 <= i < units2.len() && run2[i + 1].slots.contains_key(c) implies if run2[i].slots.contains_key(c) {
        unit_took(run2[i].slots[c].q, units2[i], #[trigger] gs2[i])
    } else {
        made_took(units2[i], gs2[i])
    } by {
        if i < n {
            assert(run2[i] == run[i] && run2[i + 1] == run[i + 1] && units2[i] == units[i] && gs2[i] == gs[i]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_push_reads(run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer, c: ConnId, gs: Seq<Seq<SpecFrame>>, g: Seq<SpecFrame>)
    requires
        run.len() == units.len() + 1,
        reads_with(run, units, c, gs),
        step_reads(run.last(), u, new, c, g),
        slots_held(new),
    ensures
        forall|k: int| 0 <= k <= units.len() + 1 ==> #[trigger] slot_reads(run.push(new), c, gs.push(g), k),
{
    hide(h3s_held_ok);
    reveal(step_reads);
    let n = units.len() as int;
    let (old, run2, gs2) = (run.last(), run.push(new), gs.push(g));
    assert forall|k: int| 0 <= k <= n + 1 implies #[trigger] slot_reads(run2, c, gs2, k) by {
        if k <= n {
            lemma_since_push(run, new, c, gs, g, k as nat);
            assert(run2[k] == run[k]);
            assert(slot_reads(run, c, gs, k));
        } else if new.slots.contains_key(c) {
            assert(run2[k] == new && run2[k - 1] == run[n] && gs2[k - 1] == g);
            lemma_since_push(run, new, c, gs, g, n as nat);
            assert(slot_reads(run, c, gs, n));
            if old.slots.contains_key(c) {
                reveal(took_on);
                lemma_took_step(old.slots[c].q, new.slots[c].q, took_since(run, c, gs, n as nat), g);
            }
            assert(took_all(new.slots[c].q, took_since(run2, c, gs2, k as nat)));
            lemma_conn_read(new.slots[c].q, took_since(run2, c, gs2, k as nat));
            lemma_took_why(new.slots[c].q, took_since(run2, c, gs2, k as nat));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_push_keeps(run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer, c: ConnId, gs: Seq<Seq<SpecFrame>>, g: Seq<SpecFrame>)
    requires
        run.len() == units.len() + 1,
        reads_with(run, units, c, gs),
        step_reads(run.last(), u, new, c, g),
    ensures
        forall|i: int| 0 <= i < units.len() + 1 ==> #[trigger] slot_keeps(run.push(new), c, i),
{
    hide(unit_took);
    hide(made_took);
    hide(reads_kept);
    reveal(step_reads);
    let run2 = run.push(new);
    assert forall|i: int| 0 <= i < units.len() + 1 implies #[trigger] slot_keeps(run2, c, i) by {
        if i < units.len() {
            assert(run2[i] == run[i] && run2[i + 1] == run[i + 1]);
            assert(slot_keeps(run, c, i));
        }
    }
}

} // verus!
