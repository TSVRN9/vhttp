//! What `master::rests` refuses: a server that waits while a packet acknowledged or lost is still counted as in flight, or while bytes a
//! client sent are there and HTTP/3 has not had them. It asks no more than `life_ok` does (`lemma_life_rests`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::slept::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

pub proof fn lemma_life_rests(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        rests(h, cfg, l),
{
    reveal(rests);
    assert forall|at: int| 0 <= at < h.len() implies ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> rested_by(h, cfg, l, at, until)) by {
        if let Ev::Clock { slept: Some(until), .. } = h[at] {
            if let Some(a) = until_tick(l, at) {
                assert(asleep_ok(h.take(at), cfg, l, a, until));
                lemma_asleep_rested(h.take(at), cfg, l, a, until);
            }
        }
    }
}

proof fn lemma_asleep_rested(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        asleep_ok(h, cfg, l, a, until),
    ensures
        rested_ok(h, cfg, l, a, until),
{
    reveal(rested_ok);
}

/// A wait with one of these duties to do, that the open connection outlived: refused.
pub proof fn lemma_waited_owing_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, d: Duty)
    requires
        read_at(h, l, at, i, until),
        works_on(l.acts, i),
        lifted(d),
        owes(h.take(at), cfg, l, l.acts.take(i), until, d),
    ensures
        !rests(h, cfg, l),
{
    reveal(rests);
    reveal(rested_ok);
    assert(exists|n: int| 0 <= n < l.acts.len() && l.acts[n] == (Act::Tick { at }));
    assert(until_tick(l, at) == Some(l.acts.take(i)));
    if rests(h, cfg, l) {
        assert(h[at] is Clock);
        assert(rested_by(h, cfg, l, at, until));
    }
}

/// So one is that has taken an acknowledgement and still counts the packet in flight.
pub proof fn lemma_waited_uncounted_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, m: int)
    requires
        read_at(h, l, at, i, until),
        works_on(l.acts, i),
        !ending(h.take(at), cfg, l, l.acts.take(i)) && !no_path(h.take(at), cfg, l, l.acts.take(i)),
        0 <= m < pkts(h.take(at), l.acts.take(i)).len(),
        uncounted(h.take(at), cfg, l, l.acts.take(i), pkts(h.take(at), l.acts.take(i))[m]),
    ensures
        !rests(h, cfg, l),
{
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Settle(m));
}

/// And one whose probe timeout expired, with no 1-RTT packet that elicits an acknowledgement sent since.
pub proof fn lemma_waited_unprobed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>)
    requires
        read_at(h, l, at, i, until),
        works_on(l.acts, i),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            &&& !ending(g, cfg, l, a) && !no_path(g, cfg, l, a) && !spent(g, cfg, l, a)
            &&& may_answer(g, cfg, l, a) && !too_small(g, cfg, l, a, current_path(g, cfg, l, a))
            &&& owes_probe(a, PacketKind::OneRtt)
        }),
    ensures
        !rests(h, cfg, l),
{
    let (g, a, k) = (h.take(at), l.acts.take(i), PacketKind::OneRtt);
    crate::critic::debt::lemma_probe_debt(g, cfg, l, a, until, k);
    reveal(crate::critic::debt::owing);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Probe(k, ptos(a, k)));
}

/// What was sent with an ID to retire, each packet of it lost: owed.
#[verifier::spinoff_prover]
proof fn lemma_owes_unretired(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, seq: u64, n: int, m: int)
    requires
        !ending(g, cfg, l, a) && !no_path(g, cfg, l, a) && !spent(g, cfg, l, a) && may_go(g, cfg, l, a),
        hs_complete(g, cfg, l, a),
        unretired(g, a, seq, n, m),
    ensures
        owes(g, cfg, l, a, until, Duty::Retire(seq)),
{
    let (fi, fo) = (frames_in(g, a), frames_out(g, a));
    assert(owes_retire(g, a, seq)) by {
        assert(fi[n].f is NewConnectionId && fi[m].f is NewConnectionId);
    }
}

/// The client gave the ID `seq` in its frame `n` and told us in `m` to retire it, and each packet with a RETIRE_CONNECTION_ID for it is lost.
pub open spec fn unretired(g: Seq<Ev>, a: Seq<Act>, seq: u64, n: int, m: int) -> bool {
    &&& 0 <= n < frames_in(g, a).len() && (frames_in(g, a)[n].f matches SpecFrame::NewConnectionId { seq: q, .. } && q == seq)
    &&& 0 <= m < frames_in(g, a).len() && (frames_in(g, a)[m].f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && seq
        < retire_prior_to)
    &&& forall|e: int| 0 <= e < frames_out(g, a).len() && (#[trigger] frames_out(g, a)[e]).f == SpecFrame::RetireConnectionId(seq) ==> missing(
        g,
        a,
        frames_out(g, a)[e].k,
        frames_out(g, a)[e].pn,
    )
}

/// And one that the client told to retire its ID `seq`, and that sent no RETIRE_CONNECTION_ID for it or lost each packet that had one.
pub proof fn lemma_waited_unretired_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, seq: u64, n: int, m: int)
    requires
        read_at(h, l, at, i, until),
        works_on(l.acts, i),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            &&& !ending(g, cfg, l, a) && !no_path(g, cfg, l, a) && !spent(g, cfg, l, a) && may_go(g, cfg, l, a)
            &&& hs_complete(g, cfg, l, a)
            &&& unretired(g, a, seq, n, m)
        }),
    ensures
        !rests(h, cfg, l),
{
    lemma_owes_unretired(h.take(at), cfg, l, l.acts.take(i), until, seq, n, m);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Retire(seq));
}

/// And one whose handshake is complete, with room to send, and that sent no HANDSHAKE_DONE or lost each packet that had one.
pub proof fn lemma_waited_undone_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>)
    requires
        read_at(h, l, at, i, until),
        works_on(l.acts, i),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            &&& !ending(g, cfg, l, a) && !no_path(g, cfg, l, a) && !spent(g, cfg, l, a) && may_go(g, cfg, l, a)
            &&& hs_complete(g, cfg, l, a)
            &&& forall|n: int| 0 <= n < frames_out(g, a).len() && (#[trigger] frames_out(g, a)[n]).f is HandshakeDone ==> missing(
                g,
                a,
                frames_out(g, a)[n].k,
                frames_out(g, a)[n].pn,
            )
        }),
    ensures
        !rests(h, cfg, l),
{
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Done);
}

/// So the master statement refuses the history, if the client stayed at one address.
pub proof fn lemma_restless_refused(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, x: Addr)
    requires
        0 <= j < ls.len(),
        one_address(h, ls[j], x),
        !rests(h, cfg, ls[j]),
    ensures
        !recovery_proved(h, cfg, ls),
{
}

} // verus!
