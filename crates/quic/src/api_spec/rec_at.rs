//! What the layers above need of an open connection's loss recovery at a time `t` (`rec_at`): it has one, its history is
//! valid, and neither its clock nor the connection's is past `t`. Every call at `t` keeps it, and one poll adds to the
//! history the packets in flight of the datagram it returns, sent at `t`, and nothing else (`lemma_at_poll`).
use super::conn_on::{conn_on, timed_to};
use super::conn_step::conn_step_poll_transmit;
use super::conn_view::SpecConn;
use super::conn_vocab::unfold::{lemma_unfold_v_now_spec, lemma_unfold_v_phase_spec};
use super::evict::path_slot;
use super::ld_run::*;
use super::ld_sent::{conn_sent_counted, sent_more};
use crate::datagram::{PathId, SpecOutDatagram};
use vstd::prelude::*;

verus! {

pub open spec fn rec_at(c: SpecConn, t: u64) -> bool {
    &&& c.rs is Some
    &&& ld_ok(c.ld)
    &&& c.now <= t
    &&& c.ld.now_state().clock <= t
}

/// The clock moves to the time of each packet sent, and only then.
proof fn lemma_step_clock(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
    ensures
        b.clock == if act is Sent { act->Sent_r.time } else { a.clock },
{
}

/// The clock after more steps: the last packet's time, if any was sent.
proof fn lemma_grew_clock(o: LdRun, n: LdRun, i: int)
    requires
        ld_ok(n),
        n.grew(o),
        o.steps.len() <= i <= n.steps.len(),
    ensures
        sents(n.steps.take(i)).len() >= sents(o.steps).len(),
        sents(n.steps.take(i)).take(sents(o.steps).len() as int) == sents(o.steps),
        n.at(i).clock == if sents(n.steps.take(i)).len() > sents(o.steps).len() {
            sents(n.steps.take(i)).last().1.time
        } else {
            o.now_state().clock
        },
    decreases i,
{
    reveal(LdRun::grew);
    let s = n.steps.take(i);
    if i == o.steps.len() {
        assert(s =~= o.steps);
        assert(sents(s).take(sents(s).len() as int) =~= sents(s));
        if i > 0 {
            assert(n.steps[i - 1] == o.steps[i - 1]);
        }
    } else {
        lemma_grew_clock(o, n, i - 1);
        reveal(ld_ok);
        let act = n.steps[i - 1].act;
        assert(ld_step(n.at(i - 1), act, n.steps[i - 1].to));
        lemma_step_clock(n.at(i - 1), act, n.steps[i - 1].to);
        assert(s.drop_last() =~= n.steps.take(i - 1));
        assert(s.last() == n.steps[i - 1]);
        reveal_with_fuel(sents, 2);
        let (a, b) = (sents(s.drop_last()), sents(s));
        assert(b == a + act_sent(act));
        assert(b.take(sents(o.steps).len() as int) =~= a.take(sents(o.steps).len() as int));
        if !(act is Sent) {
            assert(b =~= a);
        }
    }
}

/// A call that sends nothing, at `t`: what was sent stays what it was.
pub proof fn lemma_at_on(a: SpecConn, b: SpecConn, t: u64)
    requires
        rec_at(a, t),
        conn_on(a, b),
        timed_to(a, b, t),
        b.v_phase_spec() is Open,
    ensures
        rec_at(b, t),
        sents(b.ld.steps) == sents(a.ld.steps),
{
    reveal(conn_on);
    lemma_quiet_sents(a.ld, b.ld);
    reveal(ld_quiet);
    reveal(LdRun::grew);
    lemma_grew_clock(a.ld, b.ld, b.ld.steps.len() as int);
    assert(b.ld.steps.take(b.ld.steps.len() as int) =~= b.ld.steps);
}

/// A later time.
pub proof fn lemma_at_later(c: SpecConn, t: u64, u: u64)
    requires
        rec_at(c, t),
        t <= u,
    ensures
        rec_at(c, u),
{
}

/// What a poll says of its recovery and its clock.
proof fn lemma_poll_parts(a: SpecConn, b: SpecConn, t: u64, r: Option<SpecOutDatagram>)
    requires
        conn_step_poll_transmit(a, b, t, r),
    ensures
        b.now == clamped(t, a.now),
        conn_sent_counted(a, b, r),
        crate::conn::conn_ld_sent(a, b, r is None),
{
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
}

/// One poll at `t` of an open connection: the packets in flight of the datagram it returns were sent at `t` on that
/// datagram's path, and nothing else was.
pub proof fn lemma_at_poll(a: SpecConn, b: SpecConn, t: u64, r: Option<SpecOutDatagram>)
    requires
        rec_at(a, t),
        a.v_phase_spec() is Open,
        conn_step_poll_transmit(a, b, t, r),
        r is Some || b.v_phase_spec() is Open,
    ensures
        rec_at(b, t),
        b.ld.grew(a.ld),
        r matches Some(d) ==> sent_more(sents(a.ld.steps), sents(b.ld.steps), d.packets, path_slot(d.path), t),
        r is None ==> sents(b.ld.steps) == sents(a.ld.steps),
{
    hide(conn_step_poll_transmit);
    lemma_poll_parts(a, b, t, r);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
    reveal(ld_polled);
    reveal(LdRun::grew);
    lemma_grew_clock(a.ld, b.ld, b.ld.steps.len() as int);
    assert(b.ld.steps.take(b.ld.steps.len() as int) =~= b.ld.steps);
    let (x, y) = (sents(a.ld.steps), sents(b.ld.steps));
    if let Some(d) = r {
        reveal(sent_more);
        let f = super::ld_sent::flying(d.packets);
        if y.len() > x.len() {
            let i = f.len() - 1;
            assert(super::ld_sent::carries(y[x.len() + i], f[i], path_slot(d.path), t));
        }
    }
}

/// An accepted connection's recovery, before its first step.
pub proof fn lemma_at_accept(c: SpecConn, path: PathId, t: u64)
    requires
        crate::conn::conn_accept_ld(Some(c), path, t),
    ensures
        rec_at(c, t),
        sents(c.ld.steps) == Seq::<(crate::payload::PacketKind, crate::api_spec::conn_api::SpecRecord)>::empty(),
{
    reveal(ld_ok);
    reveal_with_fuel(sents, 1);
}

} // verus!
