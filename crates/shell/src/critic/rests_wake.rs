//! `master::rests` refuses a server that slept past a time at which its connection had to act (`Duty::Wake`): a packet to declare lost, an
//! acknowledgement due, the probe timeout, the idle timeout.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::rests::lemma_waited_owing_rejects;
#[cfg(verus_keep_ghost)]
use crate::critic::slept::*;
use crate::master::*;
use crate::theorem::*;
use quic::payload::PacketKind;

verus! {

/// The wait before the clock read `h[at]` was to end after `t`, or never.
pub open spec fn overslept(until: Option<u64>, t: int) -> bool {
    until matches Some(u) ==> u > t
}

/// One of the times of `timer_at` slept through.
#[verifier::spinoff_prover]
proof fn lemma_overslept(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, t: int)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        !ending(h.take(at), cfg, l, l.acts.take(i)),
        due_at(h.take(at), cfg, l, l.acts.take(i), t),
        timer_at(h.take(at), cfg, l, l.acts.take(i), t),
        overslept(until, t),
    ensures
        !rests(h, cfg, l),
{
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Wake(t));
}

/// An acknowledged packet passed one, which is lost at `t`.
pub proof fn lemma_waited_unlost_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, t: int)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        !ending(h.take(at), cfg, l, l.acts.take(i)),
        lost_at(h.take(at), cfg, l, l.acts.take(i), t),
        t < u64::MAX,
        overslept(until, t),
    ensures
        !rests(h, cfg, l),
{
    reveal(timer_at);
    lemma_overslept(h, cfg, l, at, i, until, t);
}

/// Act `n` opened a 1-RTT packet that nothing sent acknowledges, and our max_ack_delay after it is `t`.
pub proof fn lemma_waited_unacked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, n: int, t: int)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            &&& !ending(g, cfg, l, a) && !mute(g, cfg, l, a) && hs_complete(g, cfg, l, a)
            &&& 0 <= n < a.len() && unacked(g, cfg, l, a, n) && a[n]->Opened_p.kind is OneRtt && ack_room(g, cfg, l, a, PacketKind::OneRtt)
            &&& t == time_of(g, a.take(n)) + cfg.params@.max_ack_delay * 1000
        }),
        t < u64::MAX,
        overslept(until, t),
    ensures
        !rests(h, cfg, l),
{
    reveal(timer_at);
    lemma_overslept(h, cfg, l, at, i, until, t);
}

/// The 1-RTT probe timeout expires at `t`, no ACK having come for a 1-RTT packet.
pub proof fn lemma_waited_past_pto_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, t: int)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            &&& !ending(g, cfg, l, a) && !mute(g, cfg, l, a) && hs_complete(g, cfg, l, a) && !spent(g, cfg, l, a)
            &&& may_answer(g, cfg, l, a) && pto_at(g, cfg, l, a, PacketKind::OneRtt) == Some(t)
            &&& top_named(frames_in(g, a), PacketKind::OneRtt) is None
        }),
        t < u64::MAX,
        overslept(until, t),
    ensures
        !rests(h, cfg, l),
{
    assert(unpassed(h.take(at), cfg, l, l.acts.take(i), PacketKind::OneRtt)) by {
        reveal(unpassed);
    }
    reveal(timer_at);
    lemma_overslept(h, cfg, l, at, i, until, t);
}

/// The Handshake probe timeout expires at `t`, before the handshake is complete and with no ACK of a Handshake packet: such as a server whose
/// whole flight was lost.
pub proof fn lemma_waited_past_hs_pto_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, t: int)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            &&& !ending(g, cfg, l, a) && !mute(g, cfg, l, a) && !hs_complete(g, cfg, l, a) && discarded(g, cfg, l, a, PacketKind::Initial)
            &&& count_of(pkts(g, a), PacketKind::Handshake) < quic::api_spec::p4d::conf_limit()
            &&& may_answer(g, cfg, l, a) && pto_at(g, cfg, l, a, PacketKind::Handshake) == Some(t)
            &&& top_named(frames_in(g, a), PacketKind::Handshake) is None
        }),
        t < u64::MAX,
        overslept(until, t),
    ensures
        !rests(h, cfg, l),
{
    assert(unpassed(h.take(at), cfg, l, l.acts.take(i), PacketKind::Handshake)) by {
        reveal(unpassed);
    }
    reveal(timer_at);
    lemma_overslept(h, cfg, l, at, i, until, t);
}

/// Act `n` opened a Handshake packet at `t` that nothing sent acknowledges, and the handshake is not complete.
pub proof fn lemma_waited_hs_unacked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, n: int, t: int)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            &&& !ending(g, cfg, l, a) && !mute(g, cfg, l, a) && !hs_complete(g, cfg, l, a) && discarded(g, cfg, l, a, PacketKind::Initial)
            &&& count_of(pkts(g, a), PacketKind::Handshake) < quic::api_spec::p4d::conf_limit()
            &&& 0 <= n < a.len() && unacked(g, cfg, l, a, n) && a[n]->Opened_p.kind is Handshake && ack_room(g, cfg, l, a, PacketKind::Handshake)
            &&& t == time_of(g, a.take(n))
        }),
        t < u64::MAX,
        overslept(until, t),
    ensures
        !rests(h, cfg, l),
{
    reveal(timer_at);
    lemma_overslept(h, cfg, l, at, i, until, t);
}

/// The connection has been idle too long at `t`, by the latest reading of the RFC.
pub proof fn lemma_waited_past_idle_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, t: int)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        !ending(h.take(at), cfg, l, l.acts.take(i)),
        idle_at(h.take(at), cfg, l, l.acts.take(i), true) == Some(t),
        t < u64::MAX,
        overslept(until, t),
    ensures
        !rests(h, cfg, l),
{
    reveal(timer_at);
    lemma_overslept(h, cfg, l, at, i, until, t);
}

} // verus!
