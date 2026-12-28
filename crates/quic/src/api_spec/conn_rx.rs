//! Master clause A1, received bytes, over a run: what each stream of a connection that stayed open took of the frames it
//! was given, and what was read of it. `conn_rx_run(o, c, fs)` composes (`lemma_rx_run_trans`), so a run of any calls is
//! `conn_rx_run(accepted, now, all frames taken)`: `on_datagram` takes its packets' frames, every other call takes none.
//! A connection that has left Open reads nothing more, and the relation says nothing of it.
use vstd::prelude::*;

use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use super::conn_step::conn_step_on_datagram;
#[cfg(verus_keep_ghost)]
use super::conn_vocab::unfold::lemma_unfold_v_dgram_took;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_hist_by, conn_turn, conn_turn_served, conn_no_revival, conn_peer_step, conn_peer_step_by, conn_poll_step, conn_release_step,
    streams_fresh, taken_frames, v_send_ended};
use crate::datagram::{PathId, SpecPlain};
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::h3s_g1::lemma_rx_of_add;
#[cfg(verus_keep_ghost)]
use crate::recv_stream::{event_views, rfc_recv, terminal, SpecRecvIn};
#[cfg(verus_keep_ghost)]
use crate::reassembly::{lemma_contiguous_le, rfc_received};
#[cfg(verus_keep_ghost)]
use super::conn_vocab::unfold::lemma_unfold_v_phase_spec;
use crate::recv_stream::{SpecRecv, SpecStreamEvent};
#[cfg(verus_keep_ghost)]
use crate::streams::{chunks_in, codes_kept, ev_pushed, hist_by, hist_core, hist_quiet, part_up, to_read, turn_by, turn_down, turn_one, turn_served, was_read, hist_step, lemma_chunks_none, lemma_end_trans, lemma_part_trans, lemma_reset_trans, end_took, no_chunk, part_took, reset_took, stop_rec,
    peer_rx, peer_step, peer_step_by, poll_steps, release_step, rx_of, rx_took, stops_from, streams_took};

verus! {

/// Stream `x`'s receiving part: a new one before the connection has streams.
pub open spec fn conn_rx(c: SpecConn, x: u64) -> SpecRecv {
    match c.streams.streams {
        Some(s) => s.rx_spec(x),
        None => rfc_recv(x, 0, Seq::<SpecRecvIn>::empty()),
    }
}

/// `x`'s receive events not yet polled.
pub open spec fn conn_unread(c: SpecConn, x: u64) -> nat {
    rx_of(event_views(c.streams.events), x).len()
}

/// `x`'s receive events polled so far, in order.
pub open spec fn conn_read(c: SpecConn, x: u64) -> Seq<SpecStreamEvent> {
    let h = conn_rx(c, x).events;
    h.take(h.len() - conn_unread(c, x))
}

/// The events still held are some of `x`'s (the connection's invariant, `rx_upto`).
pub open spec fn conn_read_ok(c: SpecConn, x: u64) -> bool {
    conn_unread(c, x) <= conn_rx(c, x).events.len()
}

/// The record of our reset of stream `x` (`Streams::reset_rec`): the code, and whether our application made it.
pub open spec fn conn_rst(c: SpecConn, x: u64) -> Option<(u64, bool)> {
    match c.streams.streams {
        Some(s) => s.reset_rec(x),
        None => None,
    }
}

/// `conn_rx_run` of stream `x`: it took the frames `fs`, what was read of it is still read, and a STOP_SENDING of `fs`
/// is behind a reset our application did not make; a RESET_STREAM and a STOP_SENDING of `fs` ended their parts.
pub open spec fn rx_run_one(o: SpecConn, c: SpecConn, fs: Seq<SpecFrame>, x: u64) -> bool {
    &&& part_took(conn_rx(o, x), conn_rx(c, x), fs, x)
    &&& reset_took(conn_rst(o, x), conn_rst(c, x), fs, x)
    &&& end_took(v_send_ended(o, x), v_send_ended(c, x), fs, x)
    &&& conn_read_ok(o, x) ==> conn_read_ok(c, x) && conn_read(o, x).is_prefix_of(conn_read(c, x))
}

/// No event waits for HTTP/3 after a call that takes no frame, if none did before.
pub open spec fn no_events(o: SpecConn, c: SpecConn) -> bool {
    o.streams.events.len() == 0 ==> c.streams.events.len() == 0
}

/// Calls that took the frames `fs` moved `o` to `c`, if `c` is still open (module doc).
#[verifier::opaque]
pub open spec fn conn_rx_run(o: SpecConn, c: SpecConn, fs: Seq<SpecFrame>) -> bool {
    c.v_phase_spec() is Open ==> {
        &&& o.v_phase_spec() is Open
        &&& o.streams.streams is Some ==> c.streams.streams is Some
        &&& forall|x: u64| #[trigger] rx_run_one(o, c, fs, x)
    }
}

/// Nothing more was read of any stream from `o` to `c`, if `c` is still open.
#[verifier::opaque]
pub open spec fn conn_read_still(o: SpecConn, c: SpecConn) -> bool {
    c.v_phase_spec() is Open ==> o.v_phase_spec() is Open && forall|x: u64| #[trigger] still_one(o, c, x)
}

pub open spec fn still_one(o: SpecConn, c: SpecConn, x: u64) -> bool {
    conn_read_ok(o, x) == conn_read_ok(c, x) && (conn_read_ok(o, x) ==> conn_read(c, x) == conn_read(o, x))
}

pub proof fn lemma_still_refl(c: SpecConn)
    ensures
        conn_read_still(c, c),
{
    reveal(conn_read_still);
}

/// The same receive events, and the same of them unpolled: nothing more was read.
pub proof fn lemma_still_events(o: SpecConn, c: SpecConn)
    requires
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open && forall|x: u64| (#[trigger] conn_rx(c, x)).events == conn_rx(o, x).events,
        c.streams.events == o.streams.events,
    ensures
        conn_read_still(o, c),
{
    reveal(conn_read_still);
    if c.v_phase_spec() is Open {
        assert forall|x: u64| #[trigger] still_one(o, c, x) by {
            assert(conn_rx(c, x).events == conn_rx(o, x).events);
        }
    }
}

pub proof fn lemma_still_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        conn_read_still(a, b),
        conn_read_still(b, c),
    ensures
        conn_read_still(a, c),
{
    reveal(conn_read_still);
    if c.v_phase_spec() is Open {
        assert forall|x: u64| #[trigger] still_one(a, c, x) by {
            assert(still_one(a, b, x) && still_one(b, c, x));
        }
    }
}

pub proof fn lemma_rx_run_refl(c: SpecConn)
    ensures
        conn_rx_run(c, c, Seq::empty()),
{
    reveal(conn_rx_run);
    assert forall|x: u64| #[trigger] rx_run_one(c, c, Seq::empty(), x) by {
        lemma_chunks_none(Seq::empty(), x);
        assert(conn_rx(c, x).ins + chunks_in(Seq::empty(), x) =~= conn_rx(c, x).ins);
    }
}

/// Two runs, one after the other.
pub proof fn lemma_rx_run_trans(a: SpecConn, b: SpecConn, c: SpecConn, f1: Seq<SpecFrame>, f2: Seq<SpecFrame>)
    requires
        conn_rx_run(a, b, f1),
        conn_rx_run(b, c, f2),
    ensures
        conn_rx_run(a, c, f1 + f2),
{
    reveal(conn_rx_run);
    if c.v_phase_spec() is Open {
        assert forall|x: u64| #[trigger] rx_run_one(a, c, f1 + f2, x) by {
            assert(rx_run_one(a, b, f1, x));
            assert(rx_run_one(b, c, f2, x));
            lemma_part_trans(conn_rx(a, x), conn_rx(b, x), conn_rx(c, x), f1, f2, x);
            lemma_reset_trans(conn_rst(a, x), conn_rst(b, x), conn_rst(c, x), f1, f2, x);
            lemma_end_trans(v_send_ended(a, x), v_send_ended(b, x), v_send_ended(c, x), f1, f2, x);
        }
    }
}

/// `lemma_rx_run_trans` of two runs that took nothing.
pub proof fn lemma_rx_run_quiet(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        conn_rx_run(a, b, Seq::empty()),
        conn_rx_run(b, c, Seq::empty()),
    ensures
        conn_rx_run(a, c, Seq::empty()),
{
    lemma_rx_run_trans(a, b, c, Seq::empty(), Seq::empty());
    assert(Seq::<SpecFrame>::empty() + Seq::<SpecFrame>::empty() =~= Seq::<SpecFrame>::empty());
}

/// Only what the relation reads.
pub proof fn lemma_rx_run_same(a: SpecConn, b: SpecConn)
    requires
        b.streams.streams == a.streams.streams,
        b.streams.events == a.streams.events,
        b.v_phase_spec() is Open ==> a.v_phase_spec() is Open,
    ensures
        conn_rx_run(a, b, Seq::empty()),
{
    reveal(conn_rx_run);
    lemma_rx_run_refl(a);
    if b.v_phase_spec() is Open {
        assert forall|x: u64| #[trigger] rx_run_one(a, b, Seq::empty(), x) by {
            assert(rx_run_one(a, a, Seq::empty(), x));
        }
    }
}

/// Events pushed behind those held leave what was read.
proof fn lemma_read_pushed(o: SpecConn, c: SpecConn, n: Seq<SpecStreamEvent>, x: u64)
    requires
        conn_rx(c, x).events == conn_rx(o, x).events + rx_of(n, x),
        event_views(c.streams.events) == event_views(o.streams.events) + n,
    ensures
        still_one(o, c, x),
{
    lemma_rx_of_add(event_views(o.streams.events), n, x);
    if conn_read_ok(o, x) {
        assert(conn_read(c, x) =~= conn_read(o, x));
    }
}

/// A step given no frame, over the streams (`hist_sent`'s two reset clauses): `reset_took` of none.
proof fn lemma_reset_quiet(s0: crate::streams::Streams, s1: crate::streams::Streams, x: u64)
    requires
        codes_kept(s0, s1),
        stops_from(s0, s1, ISet::empty()),
    ensures
        reset_took(s0.reset_rec(x), s1.reset_rec(x), Seq::empty(), x),
{
    assert(stop_rec(s1.reset_rec(x), x, ISet::empty()) || s0.reset_rec(x) is Some);
}

/// A receiving part with no new piece, final size or end took no frame.
proof fn lemma_part_quiet(a: SpecRecv, b: SpecRecv, x: u64)
    requires
        crate::streams::rx_part_same(a, b),
    ensures
        part_took(a, b, Seq::empty(), x),
{
    lemma_chunks_none(Seq::empty(), x);
    assert(a.ins + chunks_in(Seq::empty(), x) =~= a.ins);
}

/// A connection op given no frame (every one but `on_datagram`, `poll_stream_events` and a release).
pub proof fn lemma_rx_run_op(o: SpecConn, c: SpecConn, w: Option<(u64, Seq<u8>)>, fin: Option<u64>, rst: Option<u64>)
    requires
        exists|out: ISet<SpecFrame>, stp: Option<u64>| #[trigger] conn_hist_by(o, c, ISet::empty(), w, out, stp),
        conn_peer_step(o, c) || conn_peer_step_by(o, c, fin, rst),
    ensures
        conn_rx_run(o, c, Seq::empty()),
        conn_read_still(o, c),
{
    reveal(conn_rx_run);
    reveal(conn_read_still);
    reveal(peer_step);
    reveal(peer_step_by);
    reveal(hist_core);
    let n = ev_pushed(o.streams.events, c.streams.events);
    if c.v_phase_spec() is Open {
        assert forall|x: u64| #![trigger rx_run_one(o, c, Seq::empty(), x)] #![trigger still_one(o, c, x)] rx_run_one(o, c, Seq::empty(), x)
            && still_one(o, c, x) by {
            lemma_fresh_part(x);
            match (o.streams.streams, c.streams.streams) {
                (Some(s0), Some(s1)) => {
                    assert(peer_rx(s0, s1, n));
                    lemma_reset_quiet(s0, s1, x);
                    assert(crate::streams::rx_part_same(s0.rx_spec(x), s1.rx_spec(x)));
                },
                (None, Some(s1)) => {
                    if conn_peer_step(o, c) {
                        let s = choose|s: crate::streams::Streams| streams_fresh(s) && #[trigger] peer_step(s, s1, n);
                        assert(peer_rx(s, s1, n));
                        assert(s.rx_spec(x).events.len() == 0);
                        assert(s1.rx_spec(x).events =~= conn_rx(o, x).events + rx_of(n, x));
                    } else {
                        let s = choose|s: crate::streams::Streams| streams_fresh(s) && #[trigger] peer_step_by(s, s1, n, fin, rst);
                        assert(peer_rx(s, s1, n));
                        assert(s.rx_spec(x).events.len() == 0);
                        assert(s1.rx_spec(x).events =~= conn_rx(o, x).events + rx_of(n, x));
                    }
                    assert(s1.rx_spec(x).ins =~= conn_rx(o, x).ins);
                    lemma_chunks_none(Seq::empty(), x);
                    assert(conn_rx(o, x).ins + chunks_in(Seq::empty(), x) =~= conn_rx(o, x).ins);
                },
                (None, None) => {
                    assert(n =~= Seq::<SpecStreamEvent>::empty());
                    assert(rx_of(n, x) =~= Seq::<SpecStreamEvent>::empty());
                    assert(conn_rx(o, x).events + rx_of(n, x) =~= conn_rx(o, x).events);
                },
                (Some(_), None) => {
                    assert(false);
                },
            }
            lemma_read_pushed(o, c, n, x);
            if o.streams.streams is Some || c.streams.streams is None {
                lemma_part_quiet(conn_rx(o, x), conn_rx(c, x), x);
            }
        }
    }
}

/// How many deliveries byte `n` of stream `x` is away from being handed over (streams/turns.rs).
pub open spec fn conn_turns(c: SpecConn, x: u64, n: nat) -> nat {
    match c.streams.streams {
        Some(s) => s.turns_left(x, n),
        None => 0,
    }
}

/// Byte `n` of stream `x`, if it still waits, is no further from being handed over.
pub open spec fn turned_one(o: SpecConn, c: SpecConn, x: u64, n: nat) -> bool {
    to_read(conn_rx(o, x), n) && !was_read(conn_rx(c, x), n) ==> to_read(conn_rx(c, x), n) && conn_turns(c, x, n) <= conn_turns(o, x, n)
}

/// `turned_one`, and it is nearer.
pub open spec fn served_one(o: SpecConn, c: SpecConn, x: u64, n: nat) -> bool {
    to_read(conn_rx(o, x), n) && !was_read(conn_rx(c, x), n) ==> to_read(conn_rx(c, x), n) && conn_turns(c, x, n) < conn_turns(o, x, n)
}

/// Stream `x` is closed and its state dropped (`Streams::is_removed`).
pub open spec fn conn_dropped(c: SpecConn, x: u64) -> bool {
    c.streams.streams matches Some(s) && s.is_removed(x)
}

/// E6 (docs/master-theorem.md): nothing that waits to be handed over waits longer for the calls from `o` to `c`, if `c` is still open.
#[verifier::opaque]
pub open spec fn conn_turned(o: SpecConn, c: SpecConn) -> bool {
    c.v_phase_spec() is Open ==> {
        &&& o.v_phase_spec() is Open
        &&& forall|x: u64| #[trigger] conn_dropped(o, x) ==> conn_dropped(c, x)
        &&& forall|x: u64| part_up(conn_rx(o, x), #[trigger] conn_rx(c, x))
        &&& forall|x: u64, n: nat| #[trigger] turned_one(o, c, x, n)
    }
}

/// The same with a delivery among them: all that waited is nearer.
#[verifier::opaque]
pub open spec fn conn_served(o: SpecConn, c: SpecConn) -> bool {
    c.v_phase_spec() is Open ==> {
        &&& o.v_phase_spec() is Open
        &&& forall|x: u64| #[trigger] conn_dropped(o, x) ==> conn_dropped(c, x)
        &&& forall|x: u64| part_up(conn_rx(o, x), #[trigger] conn_rx(c, x))
        &&& forall|x: u64, n: nat| #[trigger] served_one(o, c, x, n)
    }
}

pub proof fn lemma_turned_refl(c: SpecConn)
    ensures
        conn_turned(c, c),
{
    reveal(conn_turned);
}

pub proof fn lemma_turned_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        conn_turned(b, c),
    ensures
        conn_turned(a, b) ==> conn_turned(a, c),
        conn_served(a, b) ==> conn_served(a, c),
{
    reveal(conn_turned);
    reveal(conn_served);
    if c.v_phase_spec() is Open && (conn_turned(a, b) || conn_served(a, b)) {
        assert forall|x: u64| #[trigger] conn_dropped(a, x) implies conn_dropped(c, x) by {
            assert(conn_dropped(b, x));
        }
        assert forall|x: u64| part_up(conn_rx(a, x), #[trigger] conn_rx(c, x)) by {
            assert(part_up(conn_rx(a, x), conn_rx(b, x)));
        }
        assert forall|x: u64, n: nat| conn_turned(a, b) implies #[trigger] turned_one(a, c, x, n) by {
            assert(turned_one(a, b, x, n) && turned_one(b, c, x, n));
            assert(part_up(conn_rx(b, x), conn_rx(c, x)));
        }
        assert forall|x: u64, n: nat| conn_served(a, b) implies #[trigger] served_one(a, c, x, n) by {
            assert(served_one(a, b, x, n) && turned_one(b, c, x, n));
            assert(part_up(conn_rx(b, x), conn_rx(c, x)));
        }
    }
}

/// Only what the relation reads.
pub proof fn lemma_turned_same(a: SpecConn, b: SpecConn)
    requires
        b.v_phase_spec() is Open ==> b.streams.streams == a.streams.streams && a.v_phase_spec() is Open,
    ensures
        conn_turned(a, b),
{
    reveal(conn_turned);
}

/// Of a connection with no streams nothing waits.
proof fn lemma_none_waits(c: SpecConn, x: u64)
    requires
        c.streams.streams is None,
    ensures
        forall|n: nat| !#[trigger] to_read(conn_rx(c, x), n),
        conn_rx(c, x).delivered == 0,
        !terminal(conn_rx(c, x).state),
{
    reveal_with_fuel(rfc_recv, 1);
    let m = rfc_received(Seq::<(nat, Seq<u8>)>::empty());
    assert(!m.contains_key(0));
    lemma_contiguous_le(m, 0);
    assert(conn_rx(c, x).ins =~= Seq::<(nat, Seq<u8>)>::empty());
}

/// A connection op that is no delivery.
pub proof fn lemma_turned_op(o: SpecConn, c: SpecConn)
    requires
        conn_turn(o, c),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open && (o.streams.streams is Some ==> c.streams.streams is Some),
    ensures
        conn_turned(o, c),
{
    reveal(conn_turned);
    reveal(turn_by);
    if c.v_phase_spec() is Open {
        lemma_unfold_v_phase_spec(o);
        lemma_unfold_v_phase_spec(c);
        assert forall|x: u64| part_up(conn_rx(o, x), #[trigger] conn_rx(c, x)) by {
            if o.streams.streams is None {
                lemma_none_waits(o, x);
            } else {
                assert(part_up(o.streams.streams->0.rx_spec(x), c.streams.streams->0.rx_spec(x)));
            }
        }
        assert forall|x: u64, n: nat| #[trigger] turned_one(o, c, x, n) by {
            if o.streams.streams is None {
                lemma_none_waits(o, x);
            } else {
                assert(turn_one(o.streams.streams->0, c.streams.streams->0, x, n));
            }
        }
    }
}

/// `backlog_step`, on a connection whose events HTTP/3 has all taken.
pub proof fn lemma_served_op(o: SpecConn, c: SpecConn)
    requires
        conn_turn_served(o, c),
        conn_no_revival(o, c),
        forall|x: u64| (#[trigger] conn_rx(o, x)).taken == conn_rx(o, x).events.len(),
    ensures
        conn_served(o, c),
{
    reveal(conn_served);
    reveal(turn_served);
    if c.v_phase_spec() is Open {
        lemma_unfold_v_phase_spec(o);
        lemma_unfold_v_phase_spec(c);
        assert forall|x: u64| part_up(conn_rx(o, x), #[trigger] conn_rx(c, x)) by {
            if o.streams.streams is None {
                lemma_none_waits(o, x);
            } else {
                assert(part_up(o.streams.streams->0.rx_spec(x), c.streams.streams->0.rx_spec(x)));
            }
        }
        assert forall|x: u64, n: nat| #[trigger] served_one(o, c, x, n) by {
            if o.streams.streams is None {
                lemma_none_waits(o, x);
            } else {
                assert(conn_rx(o, x).taken == conn_rx(o, x).events.len());
                assert(turn_down(o.streams.streams->0, c.streams.streams->0, x, n));
            }
        }
    }
}

/// A new receiving part: nothing received, read or known.
pub proof fn lemma_fresh_part(x: u64)
    ensures
        ({
            let r = rfc_recv(x, 0, Seq::<SpecRecvIn>::empty());
            r.ins.len() == 0 && r.events.len() == 0 && r.final_size is None && r.state is Recv
        }),
{
    reveal_with_fuel(rfc_recv, 1);
}

/// `poll_stream_events`: every event held is read.
pub proof fn lemma_rx_run_poll(o: SpecConn, c: SpecConn)
    requires
        conn_poll_step(o, c),
        c.streams.events.len() == 0,
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
    ensures
        conn_rx_run(o, c, Seq::empty()),
        o.streams.events.len() == 0 ==> conn_read_still(o, c),
{
    reveal(conn_rx_run);
    reveal(hist_core);
    if c.v_phase_spec() is Open {
        assert forall|x: u64| #[trigger] rx_run_one(o, c, Seq::empty(), x) by {
            assert(event_views(c.streams.events) =~= Seq::<SpecStreamEvent>::empty());
            assert(rx_of(event_views(c.streams.events), x) =~= Seq::<SpecStreamEvent>::empty());
            if let (Some(s0), Some(s1)) = (o.streams.streams, c.streams.streams) {
                lemma_reset_quiet(s0, s1, x);
                assert(crate::streams::rx_same_but_take(s0.rx_spec(x), s1.rx_spec(x)));
            }
            lemma_part_quiet(conn_rx(o, x), conn_rx(c, x), x);
        }
    }
    if o.streams.events.len() == 0 {
        if c.v_phase_spec() is Open {
            assert forall|x: u64| (#[trigger] conn_rx(c, x)).events == conn_rx(o, x).events by {
                if let (Some(s0), Some(s1)) = (o.streams.streams, c.streams.streams) {
                    assert(crate::streams::rx_same_but_take(s0.rx_spec(x), s1.rx_spec(x)));
                }
            }
        }
        assert(c.streams.events =~= o.streams.events);
        lemma_still_events(o, c);
    }
}

/// The application's release of stream `id`.
pub proof fn lemma_rx_run_release(o: SpecConn, c: SpecConn, id: u64)
    requires
        conn_release_step(o, c, id),
        c.streams.events == o.streams.events,
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
    ensures
        conn_rx_run(o, c, Seq::empty()),
        conn_read_still(o, c),
{
    reveal(conn_rx_run);
    reveal(hist_core);
    if c.v_phase_spec() is Open {
        assert forall|x: u64| (#[trigger] conn_rx(c, x)).events == conn_rx(o, x).events by {
            if let (Some(s0), Some(s1)) = (o.streams.streams, c.streams.streams) {
                assert(release_step(s0, s1, id));
                assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
            }
        }
        assert forall|x: u64| #[trigger] rx_run_one(o, c, Seq::empty(), x) by {
            if let (Some(s0), Some(s1)) = (o.streams.streams, c.streams.streams) {
                assert(release_step(s0, s1, id));
                lemma_reset_quiet(s0, s1, x);
                assert(crate::streams::rx_part_same(s0.rx_spec(x), s1.rx_spec(x)));
                assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
            }
            lemma_part_quiet(conn_rx(o, x), conn_rx(c, x), x);
        }
    }
    lemma_still_events(o, c);
}

/// `on_datagram`: the frames of the packets it processed, in order.
pub proof fn lemma_rx_run_dgram(
    o: SpecConn,
    c: SpecConn,
    path: PathId,
    len: usize,
    ps: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
) -> (took: Seq<bool>)
    requires
        conn_step_on_datagram(o, c, path, len, ps, error, now, rand),
    ensures
        took.len() == ps.len(),
        c.v_phase_spec() is Open ==> c.v_dgram_took(o, path, ps, took),
        conn_rx_run(o, c, taken_frames(ps, took)),
{
    let took = if c.v_phase_spec() is Open {
        choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] c.v_dgram_took(o, path, ps, took)
    } else {
        Seq::new(ps.len(), |i: int| false)
    };
    lemma_rx_run_took(o, c, path, len, ps, error, now, rand, took);
    took
}

/// The same of the packets processed as a caller names them.
pub proof fn lemma_rx_run_took(
    o: SpecConn,
    c: SpecConn,
    path: PathId,
    len: usize,
    ps: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    took: Seq<bool>,
)
    requires
        conn_step_on_datagram(o, c, path, len, ps, error, now, rand),
        c.v_phase_spec() is Open ==> c.v_dgram_took(o, path, ps, took),
    ensures
        conn_rx_run(o, c, taken_frames(ps, took)),
{
    reveal(conn_rx_run);
    reveal(peer_step);
    reveal(rx_took);
    if c.v_phase_spec() is Open {
        lemma_unfold_v_dgram_took(c, o, path, ps, took);
        let fs = taken_frames(ps, took);
        let n = ev_pushed(o.streams.events, c.streams.events);
        assert(streams_took(o.streams.streams, c.streams.streams, fs));
        assert forall|x: u64| #[trigger] rx_run_one(o, c, fs, x) by {
            match (o.streams.streams, c.streams.streams) {
                (Some(s0), Some(s1)) => {
                    assert(peer_rx(s0, s1, n));
                    assert(part_took(s0.rx_spec(x), s1.rx_spec(x), fs, x));
                    assert(reset_took(s0.reset_rec(x), s1.reset_rec(x), fs, x));
                    assert(end_took(s0.send_ended(x), s1.send_ended(x), fs, x));
                },
                _ => {
                    assert(n =~= Seq::<SpecStreamEvent>::empty());
                    assert(rx_of(n, x) =~= Seq::<SpecStreamEvent>::empty());
                    assert(conn_rx(o, x).events + rx_of(n, x) =~= conn_rx(o, x).events);
                    lemma_chunks_none(fs, x);
                    assert(conn_rx(o, x).ins + chunks_in(fs, x) =~= conn_rx(o, x).ins);
                },
            }
            lemma_read_pushed(o, c, n, x);
        }
    }
}

} // verus!
