//! The master theorem's clause A on GOAWAY (RFC 9114 §5.2), over the run: until the server is asked to stop our control
//! streams carry SETTINGS and nothing more; and every GOAWAY names a request stream past those answered and past those
//! HTTP/3 had read before the server was asked to stop, so a client knows which of its requests were not processed.
//! It follows from the run's other clauses (`lemma_goaways_ok`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::compose::lemma_new_slot_accepted;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::api::h3_ctrl_ok;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames};
use h3::message::SpecResponse;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_ensures::h3s_own_ok;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_held_ok;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::h3s_tops::{h3s_accepted, top_one, tops_ok};
use quic::route::{CidUpdate, ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api::{lemma_told, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::talked::{lemma_goaways_accept, lemma_goaways_step};
#[cfg(verus_keep_ghost)]
use quictls::told::h3s_told_kept;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# The GOAWAY
//# frame contains an identifier that indicates to the receiver the range
//# of requests or pushes that were or might be processed in this
//# connection.
/// Every GOAWAY sent in `v` names a request stream past stream `x`.
pub open spec fn past(v: SpecH3Server, x: u64) -> bool {
    forall|i: int| 0 <= i < v.h3.v_goaways().len() ==> #[trigger] v.h3.v_goaways()[i] % 4 == 0 && x < v.h3.v_goaways()[i]
}

/// Every GOAWAY names a request stream past every one answered.
pub open spec fn past_answered(v: SpecH3Server) -> bool {
    forall|x: u64| x % 4 == 0 && (#[trigger] v.v_emitted(x)).len() > 0 ==> past(v, x)
}

/// Nothing followed SETTINGS on our control stream, if it has begun.
pub open spec fn untold(v: SpecH3Server) -> bool {
    v.h3.v_goaways().len() == 0 && (v.v_emitted(3).len() == 0 || v.v_emitted(3) == ctrl_preamble())
}

/// Every connection of the view: `untold` unless the server was asked to stop, and `past_answered`.
pub open spec fn slots_past(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> (!s.stop ==> untold(s.slots[c].q.h3s)) && past_answered(
        s.slots[c].q.h3s,
    )
}

/// Slot `c` holds a connection at each view from `i` to `j`.
pub open spec fn slot_through(run: Seq<SpecServer>, c: ConnId, i: int, j: int) -> bool {
    forall|k: int| i <= k <= j ==> (#[trigger] run[k]).slots.contains_key(c)
}

/// What HTTP/3 had read (`a`) before the server was asked to stop: the GOAWAYs of the same connection later (`b`) name
/// request streams past it, while it is open. A connection that is not says only why (RFC 9000 §10.2).
pub open spec fn past_read(a: SpecH3Server, b: SpecH3Server) -> bool {
    b.conn.v_phase_spec() is Open ==> forall|x: u64| x % 4 == 0 && (#[trigger] a.v_heard(x)).len() > 0 ==> past(b, x)
}

/// What HTTP/3 had accepted (`a`), the GOAWAYs of the same connection later (`b`) name request streams past it, whether the server
/// had been asked to stop by then or not, and whatever the connection's phase.
pub open spec fn accepted_past(a: SpecH3Server, b: SpecH3Server) -> bool {
    a.started ==> forall|x: u64| x % 4 == 0 && #[trigger] h3s_accepted(a.h3, x) ==> past(b, x)
}

#[verifier::opaque]
pub open spec fn goaways_ok(run: Seq<SpecServer>) -> bool {
    &&& forall|c: ConnId, i: int, j: int| 0 <= i <= j < run.len() && #[trigger] slot_through(run, c, i, j) ==> accepted_past(
        run[i].slots[c].q.h3s,
        run[j].slots[c].q.h3s,
    )
    &&& forall|i: int| 0 <= i < run.len() ==> slots_past(#[trigger] run[i])
    &&& forall|c: ConnId, i: int, j: int| 0 <= i <= j < run.len() && #[trigger] slot_through(run, c, i, j) && !run[i].stop
        ==> past_read(run[i].slots[c].q.h3s, run[j].slots[c].q.h3s)
}

/// A GOAWAY names a request past every one h3 accepted.
pub proof fn lemma_accepted_past(v: SpecH3Server, x: u64)
    requires
        h3s_held_ok(v),
        h3s_accepted(v.h3, x),
    ensures
        past(v, x),
{
    reveal(h3_ctrl_ok);
}

proof fn lemma_past_answered(v: SpecH3Server)
    requires
        h3s_held_ok(v),
    ensures
        past_answered(v),
{
    reveal(tops_ok);
    assert forall|x: u64| x % 4 == 0 && (#[trigger] v.v_emitted(x)).len() > 0 implies past(v, x) by {
        assert(top_one(v.h3, (v.emitted)(x), (v.heard)(x), x));
        lemma_accepted_past(v, x);
    }
}

proof fn lemma_untold(v: SpecH3Server)
    requires
        h3s_held_ok(v),
        h3s_own_ok(v),
        v.h3.v_goaways().len() == 0,
    ensures
        untold(v),
{
    reveal(h3_ctrl_ok);
    reveal(quic::api_spec::h3s_ensures::h3s_own_at);
    assert(v.v_emitted(3) == v.h3.v_ctrl_bytes());
    assert(goaway_frames(v.h3.v_goaways()) =~= Seq::<u8>::empty());
    assert(ctrl_preamble() + Seq::<u8>::empty() =~= ctrl_preamble());
}

/// The shell's own call sends no GOAWAY.
proof fn lemma_call_quiet(a: SpecQuicServer, b: SpecQuicServer)
    requires
        shell_moved(a, b),
    ensures
        b.h3s.h3.v_goaways() == a.h3s.h3.v_goaways(),
{
    lemma_goaways_step(a, b);
}

/// A transmit unit's sends are no GOAWAY of h3's.
proof fn lemma_chain_quiet(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>,
    n: int)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        0 <= n < chain.len(),
    ensures
        chain[n].h3s.h3.v_goaways() == old.slots[slot].q.h3s.h3.v_goaways(),
    decreases n,
{
    if n > 0 {
        let k = n - 1;
        lemma_chain_quiet(old, slot, now, new, chain, paths, k);
        lemma_goaways_step(chain[k], chain[n]);
        if k < chain.len() - 2 {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, k));
        }
    }
}

/// No unit but `Part` sends a GOAWAY.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_quiet(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        !(u is Part),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        new.slots[c].q.h3s.h3.v_goaways() == old.slots[c].q.h3s.h3.v_goaways(),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    if a != b {
        match u {
            Unit::Datagram { d, from, now, rnd } => {
                assert(dispatch_ok(old, d, from, now, rnd, new));
                lemma_goaways_step(a, b);
                match shell_route(old, d, from) {
                    SpecRoute::Existing(c1) => {
                        assert(old.slots.contains_key(c1) && delivered(old, c1, d, from, now, rnd, new));
                        assert(c1 == c);
                    },
                    SpecRoute::Reset(c1) => {
                        assert(c1 == c);
                        reveal(qs_reset_step);
                    },
                    _ => {},
                }
            },
            Unit::Told { c: c1, d, from, now } => {
                assert(c1 == c);
                reveal(qs_reset_step);
                lemma_goaways_step(a, b);
            },
            Unit::Transmit { slot, now } => {
                assert(slot == c);
                let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
                    sends_chain(old, slot, now, new, chain, paths);
                lemma_chain_quiet(old, slot, now, new, chain, paths, chain.len() - 1);
            },
            Unit::Slot { c: c1 } => {
                assert(c1 == c);
                lemma_call_quiet(a, b);
            },
            _ => {
                lemma_goaways_step(a, b);
            },
        }
    }
}

/// Until the server is asked to stop, no connection was sent a GOAWAY.
proof fn lemma_none_yet(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        run[0].slots == Map::<ConnId, SpecSlot>::empty(),
        forall|k: int| 0 <= k < units.len() ==> unit_ok(run[k], #[trigger] units[k], run[k + 1]),
        0 <= i < run.len(),
        !run[i].stop,
        run[i].slots.contains_key(c),
    ensures
        run[i].slots[c].q.h3s.h3.v_goaways().len() == 0,
    decreases i,
{
    if i > 0 {
        let (old, u, new) = (run[i - 1], units[i - 1], run[i]);
        assert(unit_ok(old, u, new));
        let slot = crate::compose::lemma_units_frame(old, u, new);
        if old.slots.contains_key(c) {
            lemma_none_yet(run, units, i - 1, c);
            lemma_unit_quiet(old, u, new, c);
        } else {
            let (d, now, rnd, tp, ev) = lemma_new_slot_accepted(old, u, new, c);
            lemma_goaways_accept(d, 0, now, rnd, tp, new.slots[c].q, ev);
        }
    }
}

/// What h3 told only grows from view `i` to view `j` of one connection.
proof fn lemma_told_run(run: Seq<SpecServer>, c: ConnId, i: int, j: int)
    requires
        0 <= i <= j < run.len(),
        slot_through(run, c, i, j),
        conn_ok(run, c),
    ensures
        h3s_told_kept(run[i].slots[c].q.h3s, run[j].slots[c].q.h3s) || !run[i].slots[c].q.h3s.started,
    decreases j - i,
{
    if i < j {
        assert(slot_through(run, c, i, j - 1));
        lemma_told_run(run, c, i, j - 1);
        assert(run[j - 1].slots.contains_key(c) && run[j].slots.contains_key(c));
        reveal(conn_ok);
        let (a, b) = (run[j - 1].slots[c].q, run[j - 1 + 1].slots[c].q);
        assert(conn_moved(cert_names(run[j - 1].cfg), a, b));
        lemma_told(a, b);
        quic::h3s_once::lemma_once_same(a.h3s, a.h3s);
        assert(h3s_told_kept(a.h3s, b.h3s));
        if run[i].slots[c].q.h3s.started {
            quictls::told::lemma_told_trans(run[i].slots[c].q.h3s, a.h3s, b.h3s);
        }
    } else {
        quic::h3s_once::lemma_once_same(run[i].slots[c].q.h3s, run[i].slots[c].q.h3s);
    }
}

/// `past_read` between two views.
proof fn lemma_past_read(a: SpecH3Server, b: SpecH3Server)
    requires
        h3s_told_kept(a, b) || !a.started,
        h3s_held_ok(a),
        h3s_held_ok(b),
        a.h3.v_goaways().len() == 0,
    ensures
        past_read(a, b),
{
    if b.conn.v_phase_spec() is Open {
        assert forall|x: u64| x % 4 == 0 && (#[trigger] a.v_heard(x)).len() > 0 implies past(b, x) by {
            reveal(tops_ok);
            assert(top_one(a.h3, (a.emitted)(x), (a.heard)(x), x));
            // h3 has started: before it had, it accepted no request.
            assert(a.started && !a.h3.v_closed());
            assert(h3s_accepted(b.h3, x));
            lemma_accepted_past(b, x);
        }
    }
}

/// `accepted_past` between two views.
proof fn lemma_accepted_later(a: SpecH3Server, b: SpecH3Server)
    requires
        h3s_told_kept(a, b) || !a.started,
        h3s_held_ok(b),
    ensures
        accepted_past(a, b),
{
    if a.started {
        assert forall|x: u64| x % 4 == 0 && #[trigger] h3s_accepted(a.h3, x) implies past(b, x) by {
            assert(h3s_accepted(b.h3, x));
            lemma_accepted_past(b, x);
        }
    }
}

/// `goaways_ok`, from the run's units and what holds of the connections at each view.
pub proof fn lemma_goaways_ok(run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run.len() == units.len() + 1,
        run[0].slots == Map::<ConnId, SpecSlot>::empty(),
        forall|i: int| 0 <= i < units.len() ==> unit_ok(run[i], #[trigger] units[i], run[i + 1]),
        forall|c: ConnId| #[trigger] conn_ok(run, c),
        requests_ok(run),
        answers_ok(run),
    ensures
        goaways_ok(run),
{
    reveal(goaways_ok);
    reveal(requests_ok);
    reveal(answers_ok);
    assert forall|i: int| 0 <= i < run.len() implies slots_past(#[trigger] run[i]) by {
        let s = run[i];
        assert(slots_held(s) && slots_answered(s));
        assert forall|c: ConnId| #[trigger] s.slots.contains_key(c) implies (!s.stop ==> untold(s.slots[c].q.h3s))
            && past_answered(s.slots[c].q.h3s) by {
            lemma_past_answered(s.slots[c].q.h3s);
            if !s.stop {
                lemma_none_yet(run, units, i, c);
                reveal(conn_replied);
                lemma_untold(s.slots[c].q.h3s);
            }
        }
    }
    assert forall|c: ConnId, i: int, j: int| 0 <= i <= j < run.len() && #[trigger] slot_through(run, c, i, j) implies accepted_past(
        run[i].slots[c].q.h3s,
        run[j].slots[c].q.h3s,
    ) by {
        assert(run[i].slots.contains_key(c) && run[j].slots.contains_key(c));
        assert(slots_held(run[j]));
        assert(conn_ok(run, c));
        lemma_told_run(run, c, i, j);
        lemma_accepted_later(run[i].slots[c].q.h3s, run[j].slots[c].q.h3s);
    }
    assert forall|c: ConnId, i: int, j: int| 0 <= i <= j < run.len() && #[trigger] slot_through(run, c, i, j) && !run[i].stop
        implies past_read(run[i].slots[c].q.h3s, run[j].slots[c].q.h3s) by {
        let (a, b) = (run[i].slots[c].q.h3s, run[j].slots[c].q.h3s);
        assert(run[i].slots.contains_key(c) && run[j].slots.contains_key(c));
        assert(slots_held(run[i]) && slots_held(run[j]));
        lemma_none_yet(run, units, i, c);
        assert(conn_ok(run, c));
        lemma_told_run(run, c, i, j);
        lemma_past_read(a, b);
    }
}

} // verus!
