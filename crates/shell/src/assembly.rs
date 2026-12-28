//! The master theorem, put together: `master::master` of the server's own history, account and measurements, from what `Server` keeps
//! and from what is not proved yet. All that is not proved stands in one place, `unproved`, a conjunct for each thing, by name. When one is
//! proved, its conjunct goes from there, its lemma is called in `theorem_master`, and nothing else changes; when none is left, `boot`,
//! `turn`, `part` and `stop` ensure `master` as it stands. Until then `unproved(..) ==> master(..)` claims no more than it says: docs/master-theorem.md,
//! "What is left" (carryover cl-final), has each conjunct with its rows, and which of them our server is known not to meet.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::fair::*;
#[allow(unused_imports)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::moves::*;
#[cfg(verus_keep_ghost)]
use crate::soon::{lemma_clock_unit, lemma_hist_kept};
#[allow(unused_imports)]
use crate::story::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::blind::lemma_blind_until;
#[cfg(verus_keep_ghost)]
use crate::lives::ticks_ok;
#[cfg(verus_keep_ghost)]
use crate::first_met::{first_corner, lemma_first_met};
#[cfg(verus_keep_ghost)]
use crate::packets_left::{lemma_all_opened, lemma_errors_seen, lemma_packet_heard, packet_corner, packet_met};
#[cfg(verus_keep_ghost)]
use crate::resets_left::{lemma_clock_before, lemma_reset_heard, reset_corner};
#[cfg(verus_keep_ghost)]
use crate::strip::{same_life, same_lives};
#[cfg(verus_keep_ghost)]
use crate::outs::lives_told;
#[cfg(verus_keep_ghost)]
use crate::turn_lives::{clock_next, leads, ticks_all};
#[cfg(verus_keep_ghost)]
use crate::units::{deadline_ok, slot_due, timer_due};
#[cfg(verus_keep_ghost)]
use crate::wake::{slept_ok, timer_of};
#[allow(unused_imports)]
use crate::wrote::Led;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::stateless::{rfc_reset_dcid, rfc_version_negotiation};

verus! {

// =====================================================================================================================
// What is left
// =====================================================================================================================

/// **Everything of `master` that is not proved of the server's own schedule `r` and account `y`.** Each conjunct is a premise of
/// `theorem_master` and of nothing else; no other is hidden in it (carryover cl-final).
pub open spec fn unproved(r: Run, h: Seq<Ev>, cfg: SpecConfig, y: Story) -> bool {
    let (t, ls) = (told_of(r, y), y.whole());
    // B, C, D and E5: `life_ok`, each act is one that `act_ok` allows (`gone_ok` among them)
    &&& acts_allowed(h, cfg, ls)
    // E1, E3 and E7: `life_ok`, each wait (`asleep_ok`); and E6, `moves`
    &&& lives_asleep(t, h, cfg, ls)
    // E4: `received_ok`, in four parts
    &&& packets_opened(h, cfg, y.ls, ls)
    &&& errors_answered(h, cfg, y.ls, ls)
    &&& resets_answered(h, cfg, y.ls, ls)
}

/// Every act of every life is allowed after those before it (`act_ok`).
#[verifier::opaque]
pub open spec fn acts_allowed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|j: int, i: int| #![trigger ls[j].acts[i]]
        0 <= j < ls.len() && 0 <= i < ls[j].acts.len() ==> act_ok(h, cfg, ls[j], ls[j].acts.take(i), ls[j].acts[i])
}

/// The datagram `h[at]` came, in a turn whose draw was of use.
pub open spec fn came_well(h: Seq<Ev>, ls: Seq<Life>, at: int) -> bool {
    0 <= at < h.len() && h[at] is Recv && !unlucky_turn(h, ls, at)
}

/// Life `l` was there when `h[at]` came, and takes datagrams from where it came from.
pub open spec fn there_for(h: Seq<Ev>, l: Life, at: int) -> bool {
    until_tick(l, tick_of(h, at)) matches Some(a) && !gone_by(l, at) && takes_from(h, a, ev_peer(h[at]))
}

/// The acts of life `l` when `h[at]` is taken up.
pub open spec fn then(h: Seq<Ev>, l: Life, at: int) -> Seq<Act> {
    until_tick(l, tick_of(h, at))->0.push(Act::Tick { at: tick_of(h, at) })
}

/// The packets of each datagram that open are opened (`all_opened`): by each life that was there, and by the one that it began. Asked of the corners alone
/// (`packet_corner` and `first_corner`, by the lives `ys` without loss recovery's acts), for of every other packet it is proved (`packets_left::lemma_packet_heard`,
/// `first_met::lemma_first_met`).
#[verifier::opaque]
pub open spec fn packets_opened(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, ls: Seq<Life>) -> bool {
    &&& forall|at: int, j: int, off: nat, g: nat, p: SpecPlain| came_well(h, ls, at) && 0 <= j < ls.len() && there_for(h, ls[j], at) && #[trigger] packet_corner(
        h, cfg, ys[j], at, off, g, p, false) ==> packet_met(h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at, off, g, p, false)
    &&& forall|j: int, off: nat, g: nat, p: SpecPlain| 0 <= j < ls.len() && ls[j].acts.len() > 0 && came_well(h, ls, born(ls[j])) && #[trigger] first_corner(
        h, cfg, ys[j], born(ls[j]), off, g, p, false) ==> packet_met(h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], born(ls[j])), born(ls[j]), off, g, p, false)
}

/// A packet in error ends the connection (`errors_seen`), of the same lives and in the same corners.
#[verifier::opaque]
pub open spec fn errors_answered(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, ls: Seq<Life>) -> bool {
    &&& forall|at: int, j: int, off: nat, g: nat, p: SpecPlain| came_well(h, ls, at) && 0 <= j < ls.len() && there_for(h, ls[j], at) && #[trigger] packet_corner(
        h, cfg, ys[j], at, off, g, p, true) ==> packet_met(h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at, off, g, p, true)
    &&& forall|j: int, off: nat, g: nat, p: SpecPlain| 0 <= j < ls.len() && ls[j].acts.len() > 0 && came_well(h, ls, born(ls[j])) && #[trigger] first_corner(
        h, cfg, ys[j], born(ls[j]), off, g, p, true) ==> packet_met(h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], born(ls[j])), born(ls[j]), off, g, p, true)
}

/// The client's stateless reset ends the connection (`reset_seen`), unless some connection opened a packet of the datagram: in the corners alone
/// (`reset_corner`, by the lives `ys` without loss recovery's acts), for of every other datagram it is proved (`resets_left::lemma_reset_heard`).
#[verifier::opaque]
pub open spec fn resets_answered(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, ls: Seq<Life>) -> bool {
    forall|at: int, j: int| came_well(h, ls, at) && 0 <= j < ls.len() && #[trigger] there_for(h, ls[j], at) && reset_corner(h, cfg, ys, at, j)
        ==> reset_seen(h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at) || opened_by_one(ls, at)
}

/// What `received_ok` asks of the datagram `h[at]` where no connection takes it: a Version Negotiation packet, a Stateless Reset, or a new
/// connection.
pub open spec fn met_as_asked(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    &&& version_told(h, cfg, ls, at)
    &&& reset_sent(h, cfg, ls, at)
    &&& opens_conn(h, cfg, ls, at) && !ends_in_given(h, cfg, ls, at) ==> client_met(h, cfg, ls, at)
}

/// The Version Negotiation packet (RFC 9000 §6.1).
pub open spec fn version_told(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    names_none(h, cfg, ls, at) && !ends_in_given(h, cfg, ls, at) ==> (rfc_version_negotiation(ev_data(h[at])) matches Some(v) ==> at + 1 < h.len() && (h[at
        + 1] matches Ev::Sent { to, bytes, .. } && to == ev_peer(h[at]) && bytes == v))
}

/// The Stateless Reset (RFC 9000 §10.3).
pub open spec fn reset_sent(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    rfc_reset_dcid(ev_data(h[at])) matches Some(c) ==> ((forall|j: int| #![trigger ls[j]]
        alive(h, ls, at).contains(j) ==> !ours(h, ls[j], acts_before(ls[j], at), c) && !issued_id(h, ls[j], c)) && !ends_in_given(h, cfg, ls, at) ==> at + 1
        < h.len() && h[at + 1] is Sent && stateless_reset(h, cfg, ls, at + 1))
}

// =====================================================================================================================
// `received_ok`
// =====================================================================================================================

proof fn lemma_met_version(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        answered_ok(h, cfg, ls, at),
    ensures
        version_told(h, cfg, ls, at),
{
    reveal(answered_ok);
}

proof fn lemma_met_reset(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        answered_ok(h, cfg, ls, at),
    ensures
        reset_sent(h, cfg, ls, at),
{
    reveal(answered_ok);
}

proof fn lemma_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        answered_ok(h, cfg, ls, at) && begun_ok(h, cfg, ls, at),
        !unlucky_turn(h, ls, at),
    ensures
        met_as_asked(h, cfg, ls, at),
{
    lemma_met_version(h, cfg, ls, at);
    lemma_met_reset(h, cfg, ls, at);
    reveal(begun_ok);
}

/// `reset_seen`, of every datagram.
#[verifier::opaque]
spec fn resets_all(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|at: int, j: int| came_well(h, ls, at) && 0 <= j < ls.len() && #[trigger] there_for(h, ls[j], at) ==> reset_seen(
        h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at) || opened_by_one(ls, at)
}

/// `all_opened`, of every datagram: by each life that was there, and by the one that it began.
#[verifier::opaque]
spec fn packets_all(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    &&& forall|at: int, j: int| came_well(h, ls, at) && 0 <= j < ls.len() && #[trigger] there_for(h, ls[j], at) ==> all_opened(
        h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at)
    &&& forall|j: int| 0 <= j < ls.len() && ls[j].acts.len() > 0 && came_well(h, ls, born(#[trigger] ls[j])) ==> all_opened(
        h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], born(ls[j])), born(ls[j]))
}

/// `errors_seen`, of the same.
#[verifier::opaque]
spec fn errors_all(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    &&& forall|at: int, j: int| came_well(h, ls, at) && 0 <= j < ls.len() && #[trigger] there_for(h, ls[j], at) ==> errors_seen(
        h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at)
    &&& forall|j: int| 0 <= j < ls.len() && ls[j].acts.len() > 0 && came_well(h, ls, born(#[trigger] ls[j])) ==> errors_seen(
        h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], born(ls[j])), born(ls[j]))
}

/// `ms` are the lives `ys` with loss recovery's acts among them.
#[verifier::opaque]
spec fn both_lives(h: Seq<Ev>, ys: Seq<Life>, ms: Seq<Life>) -> bool {
    &&& same_lives(ys, ms) && ticks_all(h, ys)
    &&& forall|j: int| 0 <= j < ys.len() ==> life_timed(h, #[trigger] ys[j])
    &&& forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]) && crate::client_reset::acts_reset(h, ms[j])
}

/// A datagram that finds a connection there is not the history's first event.
proof fn lemma_not_first(h: Seq<Ev>, ys: Seq<Life>, ms: Seq<Life>, at: int, j: int)
    requires
        both_lives(h, ys, ms),
        0 <= at < h.len() && h[at] is Recv,
        0 <= j < ms.len(),
        until_tick(ms[j], tick_of(h, at)) is Some,
    ensures
        1 <= at,
{
    reveal(both_lives);
    assert(ys.len() == ms.len() && same_life(ys[j], ms[j])) by {
        reveal(same_lives);
    }
    lemma_blind_until(ys[j], ms[j], tick_of(h, at));
    assert(ticks_ok(h, ys[j])) by {
        reveal(ticks_all);
    }
    lemma_clock_before(h, at);
}

#[verifier::spinoff_prover]
proof fn lemma_resets_all(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, ms: Seq<Life>)
    requires
        both_lives(h, ys, ms),
        crate::reset_out::all_resets_heard(h, cfg, ys),
        resets_answered(h, cfg, ys, ms),
    ensures
        resets_all(h, cfg, ms),
{
    reveal(resets_all);
    assert forall|at: int, j: int| came_well(h, ms, at) && 0 <= j < ms.len() && #[trigger] there_for(h, ms[j], at) implies reset_seen(
        h, cfg, ms[j], then(h, ms[j], at), in_turn(h, ms[j], at), at) || opened_by_one(ms, at) by {
        if reset_corner(h, cfg, ys, at, j) {
            reveal(resets_answered);
        } else {
            lemma_not_first(h, ys, ms, at, j);
            reveal(both_lives);
            lemma_reset_heard(h, cfg, ys, ms, at, j);
            assert(reset_seen(h, cfg, ms[j], then(h, ms[j], at), in_turn(h, ms[j], at), at));
        }
    }
}

/// One packet for one life that was there: in a corner by the premise, else proved.
#[verifier::spinoff_prover]
proof fn lemma_met_there(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, ms: Seq<Life>, at: int, j: int, bad: bool)
    requires
        both_lives(h, ys, ms),
        crate::heard_out::all_heard_out(h, cfg, ys) && crate::early_home::all_early(h, cfg, ys, ms),
        if bad { errors_answered(h, cfg, ys, ms) } else { packets_opened(h, cfg, ys, ms) },
        came_well(h, ms, at) && 0 <= j < ms.len() && there_for(h, ms[j], at),
    ensures
        forall|off: nat, g: nat, p: SpecPlain| #[trigger] packet_met(h, cfg, ms[j], then(h, ms[j], at), in_turn(h, ms[j], at), at, off, g, p, bad),
{
    lemma_not_first(h, ys, ms, at, j);
    assert forall|off: nat, g: nat, p: SpecPlain| #[trigger] packet_met(h, cfg, ms[j], then(h, ms[j], at), in_turn(h, ms[j], at), at, off, g, p, bad) by {
        if packet_corner(h, cfg, ys[j], at, off, g, p, bad) {
            reveal(errors_answered);
            reveal(packets_opened);
        } else {
            assert(ys.len() == ms.len() && ticks_ok(h, ys[j])) by {
                reveal(both_lives);
                reveal(same_lives);
                reveal(ticks_all);
            }
            reveal(both_lives);
            lemma_packet_heard(h, cfg, ys, ms, at, j, off, g, p, bad);
        }
    }
}

/// One packet for the life that its datagram began: in a corner by the premise, else proved.
#[verifier::spinoff_prover]
proof fn lemma_met_first(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, ms: Seq<Life>, j: int, bad: bool)
    requires
        both_lives(h, ys, ms),
        crate::first_out::all_first_heard(h, cfg, ys),
        if bad { errors_answered(h, cfg, ys, ms) } else { packets_opened(h, cfg, ys, ms) },
        0 <= j < ms.len() && ms[j].acts.len() > 0 && came_well(h, ms, born(ms[j])),
    ensures
        forall|off: nat, g: nat, p: SpecPlain| #[trigger] packet_met(h, cfg, ms[j], ms[j].acts.take(1), in_turn(h, ms[j], born(ms[j])), born(ms[j]), off, g, p, bad),
{
    let at = born(ms[j]);
    assert forall|off: nat, g: nat, p: SpecPlain| #[trigger] packet_met(h, cfg, ms[j], ms[j].acts.take(1), in_turn(h, ms[j], at), at, off, g, p, bad) by {
        if first_corner(h, cfg, ys[j], at, off, g, p, bad) {
            reveal(errors_answered);
            reveal(packets_opened);
        } else {
            reveal(both_lives);
            assert(ys.len() == ms.len() && same_life(ys[j], ms[j])) by {
                reveal(same_lives);
            }
            lemma_first_met(h, cfg, ys, j, ms[j], at, off, g, p, bad);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_packets_all(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, ms: Seq<Life>)
    requires
        both_lives(h, ys, ms),
        crate::heard_out::all_heard_out(h, cfg, ys) && crate::early_home::all_early(h, cfg, ys, ms),
        crate::first_out::all_first_heard(h, cfg, ys),
        packets_opened(h, cfg, ys, ms),
    ensures
        packets_all(h, cfg, ms),
{
    reveal(packets_all);
    assert forall|j: int| 0 <= j < ms.len() && ms[j].acts.len() > 0 && came_well(h, ms, born(#[trigger] ms[j])) implies all_opened(
        h, cfg, ms[j], ms[j].acts.take(1), in_turn(h, ms[j], born(ms[j])), born(ms[j])) by {
        lemma_met_first(h, cfg, ys, ms, j, false);
        lemma_all_opened(h, cfg, ms[j], ms[j].acts.take(1), in_turn(h, ms[j], born(ms[j])), born(ms[j]));
    }
    assert forall|at: int, j: int| came_well(h, ms, at) && 0 <= j < ms.len() && #[trigger] there_for(h, ms[j], at) implies all_opened(
        h, cfg, ms[j], then(h, ms[j], at), in_turn(h, ms[j], at), at) by {
        lemma_met_there(h, cfg, ys, ms, at, j, false);
        lemma_all_opened(h, cfg, ms[j], then(h, ms[j], at), in_turn(h, ms[j], at), at);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_errors_all(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, ms: Seq<Life>)
    requires
        both_lives(h, ys, ms),
        crate::heard_out::all_heard_out(h, cfg, ys) && crate::early_home::all_early(h, cfg, ys, ms),
        crate::first_out::all_first_heard(h, cfg, ys),
        errors_answered(h, cfg, ys, ms),
    ensures
        errors_all(h, cfg, ms),
{
    reveal(errors_all);
    assert forall|j: int| 0 <= j < ms.len() && ms[j].acts.len() > 0 && came_well(h, ms, born(#[trigger] ms[j])) implies errors_seen(
        h, cfg, ms[j], ms[j].acts.take(1), in_turn(h, ms[j], born(ms[j])), born(ms[j])) by {
        lemma_met_first(h, cfg, ys, ms, j, true);
        lemma_errors_seen(h, cfg, ms[j], ms[j].acts.take(1), in_turn(h, ms[j], born(ms[j])), born(ms[j]));
    }
    assert forall|at: int, j: int| came_well(h, ms, at) && 0 <= j < ms.len() && #[trigger] there_for(h, ms[j], at) implies errors_seen(
        h, cfg, ms[j], then(h, ms[j], at), in_turn(h, ms[j], at), at) by {
        lemma_met_there(h, cfg, ys, ms, at, j, true);
        lemma_errors_seen(h, cfg, ms[j], then(h, ms[j], at), in_turn(h, ms[j], at), at);
    }
}

/// `received_ok`'s clause on the lives that were there.
#[verifier::opaque]
spec fn there_ok(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> (until_tick(#[trigger] ls[j], tick_of(h, at)) matches Some(a) ==> gone_by(ls[j], at) || !takes_from(
        h,
        a,
        ev_peer(h[at]),
    ) || {
        let a1 = a.push(Act::Tick { at: tick_of(h, at) });
        &&& all_opened(h, cfg, ls[j], a1, in_turn(h, ls[j], at), at)
        &&& errors_seen(h, cfg, ls[j], a1, in_turn(h, ls[j], at), at)
        &&& reset_seen(h, cfg, ls[j], a1, in_turn(h, ls[j], at), at) || opened_by_one(ls, at)
    })
}

/// And on the ones that began with the datagram.
#[verifier::opaque]
spec fn first_ok(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    forall|j: int| 0 <= j < ls.len() && ls[j].acts.len() > 0 && born(#[trigger] ls[j]) == at ==> {
        &&& all_opened(h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], at), at)
        &&& errors_seen(h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], at), at)
    }
}

proof fn lemma_there(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        packets_all(h, cfg, ls),
        errors_all(h, cfg, ls),
        resets_all(h, cfg, ls),
        came_well(h, ls, at),
    ensures
        there_ok(h, cfg, ls, at) && first_ok(h, cfg, ls, at),
{
    reveal(packets_all);
    reveal(errors_all);
    reveal(resets_all);
    reveal(first_ok);
    assert(there_ok(h, cfg, ls, at)) by {
        reveal(there_ok);
        assert forall|j: int| 0 <= j < ls.len() implies (until_tick(#[trigger] ls[j], tick_of(h, at)) matches Some(a) ==> gone_by(ls[j], at)
            || !takes_from(h, a, ev_peer(h[at])) || there_for(h, ls[j], at)) by {}
    }
}

proof fn lemma_received_is(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        unlucky_turn(h, ls, at) || there_ok(h, cfg, ls, at) && first_ok(h, cfg, ls, at) && met_as_asked(h, cfg, ls, at),
    ensures
        received_ok(h, cfg, ls, at),
{
    reveal(there_ok);
    reveal(first_ok);
}

proof fn lemma_received(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        answered_ok(h, cfg, ls, at) && begun_ok(h, cfg, ls, at),
        packets_all(h, cfg, ls),
        errors_all(h, cfg, ls),
        resets_all(h, cfg, ls),
        0 <= at < h.len(),
        h[at] is Recv,
    ensures
        received_ok(h, cfg, ls, at),
{
    if !unlucky_turn(h, ls, at) {
        lemma_met(h, cfg, ls, at);
        lemma_there(h, cfg, ls, at);
    }
    lemma_received_is(h, cfg, ls, at);
}

/// Every datagram was taken up as `received_ok` asks.
#[verifier::opaque]
spec fn all_received(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> received_ok(h, cfg, ls, at)
}

proof fn lemma_all_received(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        accounts_proved(h, cfg, ls),
        packets_all(h, cfg, ls),
        errors_all(h, cfg, ls),
        resets_all(h, cfg, ls),
    ensures
        all_received(h, cfg, ls),
{
    hide(received_ok);
    reveal(all_received);
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv implies received_ok(h, cfg, ls, at) by {
        lemma_received(h, cfg, ls, at);
    }
}

// =====================================================================================================================
// `life_ok`
// =====================================================================================================================

/// A wait that ends no later than the connection's own timer is allowed if the one until that timer is.
proof fn lemma_asleep_sooner(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, t: Option<u64>)
    requires
        asleep_ok(h, cfg, l, a, t),
        t matches Some(t) ==> until matches Some(u) && u <= t,
    ensures
        asleep_ok(h, cfg, l, a, until),
{
    assert forall|d: Duty| !#[trigger] owes(h, cfg, l, a, until, d) by {
        lemma_debt_until(h, cfg, l, a, until, t, d);
        assert(!owes(h, cfg, l, a, t, d));
    }
}

/// The wait that the clock read of step `k` ended was the one that the timers allow, with nothing queued and none due.
#[verifier::spinoff_prover]
proof fn lemma_wait_at(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
    ensures
        0 <= pos(t.r, k) < h.len(),
        h[pos(t.r, k)] matches Ev::Clock { slept, .. } ==> slept_ok(t.r.views[k], slept),
{
    hide(server_ok_run);
    reveal(told_ok);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    lemma_step_in(t.r, h, k);
    lemma_run_len(h, cfg, run, units);
    assert(t.r.views.len() == t.r.ts.len() + 1) by {
        reveal(over_all);
    }
    lemma_clock_unit(t, h, cfg, k);
    assert(run[i] == t.r.views[k]) by {
        reveal(woven_at_ok);
    }
    assert(unit_ok(run[i], units[i], run[i + 1]));
    let e = units[i]->Observe_e;
    assert(run[i + 1].hist == run[i].hist.push(e));
    lemma_hist_kept(h, cfg, run, units, i + 1, units.len() as int);
    assert(h[n] == run[i + 1].hist[n]);
    reveal(crate::settled::clocked_ok);
}

/// At every wait each life owed nothing, whatever wait it was: `lives_asleep` says so until the connection's own timer, unless it is queued or
/// its timer is due, and then no turn waits.
#[verifier::spinoff_prover]
proof fn lemma_slept(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, at: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        lives_asleep(t, h, cfg, ms),
        0 <= j < ms.len(),
        0 <= at < h.len(),
        h[at] is Clock && h[at]->Clock_slept is Some,
        until_tick(ms[j], at) is Some,
    ensures
        asleep_ok(h.take(at), cfg, ms[j], until_tick(ms[j], at)->0, h[at]->Clock_slept->0),
{
    hide(asleep_ok);
    assert(over_all(t.r, h)) by {
        reveal(told_ok);
    }
    let k = lemma_clock_step(t.r, h, at);
    let c = lemma_slot_one(t, h, cfg, ls, ms, j, k);
    lemma_wait_at(t, h, cfg, ls, ms, k);
    let v = t.r.views[k];
    let until = h[at]->Clock_slept->0;
    assert(!v.backlog.contains(c) && !slot_due(v, c, v.last_now));
    assert(asleep_ok(h.take(at), cfg, ms[j], until_tick(ms[j], at)->0, timer_of(v, c))) by {
        reveal(lives_asleep);
    }
    lemma_asleep_sooner(h.take(at), cfg, ms[j], until_tick(ms[j], at)->0, until, timer_of(v, c));
}

/// Every wait of life `l` was allowed.
#[verifier::opaque]
spec fn waits_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|at: int| 0 <= at < h.len() ==> ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> (until_tick(l, at) matches Some(a)
        ==> asleep_ok(h.take(at), cfg, l, a, until)))
}

proof fn lemma_waits_fine(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        lives_asleep(t, h, cfg, ms),
        0 <= j < ms.len(),
    ensures
        waits_fine(h, cfg, ms[j]),
{
    hide(asleep_ok);
    reveal(waits_fine);
    assert forall|at: int| 0 <= at < h.len() implies ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> (until_tick(ms[j], at)
        matches Some(a) ==> asleep_ok(h.take(at), cfg, ms[j], a, until))) by {
        if h[at] is Clock && h[at]->Clock_slept is Some && until_tick(ms[j], at) is Some {
            lemma_slept(t, h, cfg, ls, ms, j, at);
        }
    }
}

/// `life_ok` of every life.
#[verifier::opaque]
spec fn lives_fine(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> life_ok(h, cfg, #[trigger] ls[j])
}

/// What of `life_ok` is proved.
#[verifier::opaque]
spec fn life_known(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    life_timed(h, l) && tokens_ok(h, cfg, l) && ids_drawn_for(h, l) && goaways_ok(h, l)
}

proof fn lemma_life_known(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int)
    requires
        accounts_proved(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        life_known(h, cfg, ls[j]),
{
    reveal(life_known);
}

proof fn lemma_life(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int)
    requires
        life_known(h, cfg, ls[j]),
        acts_allowed(h, cfg, ls),
        waits_fine(h, cfg, ls[j]),
        0 <= j < ls.len(),
    ensures
        life_ok(h, cfg, ls[j]),
{
    reveal(life_known);
    reveal(acts_allowed);
    reveal(waits_fine);
}

proof fn lemma_lives_fine(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>)
    requires
        told_ok(t, h, cfg, ls, ms),
        accounts_proved(h, cfg, ms),
        acts_allowed(h, cfg, ms),
        lives_asleep(t, h, cfg, ms),
    ensures
        lives_fine(h, cfg, ms),
{
    hide(life_ok);
    reveal(lives_fine);
    assert forall|j: int| 0 <= j < ms.len() implies life_ok(h, cfg, #[trigger] ms[j]) by {
        lemma_life_known(h, cfg, ms, j);
        lemma_waits_fine(t, h, cfg, ls, ms, j);
        lemma_life(h, cfg, ms, j);
    }
}

// =====================================================================================================================
// The theorem
// =====================================================================================================================

/// `born_turns`: no datagram came in the turn that a connection was born in, after its first, for a turn takes one.
#[verifier::spinoff_prover]
proof fn lemma_born_turns(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ys: Seq<Life>, ms: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_told(h, cfg, ys),
        same_lives(ys, ms),
        h.len() > 0 && h[0] is Start,
    ensures
        born_turns(h, cfg, ms),
{
    assert(run_ok(h, cfg, run, units));
    reveal(born_turns);
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv implies born_turn_heard(h, cfg, ms, at) by {
        crate::once::lemma_born_apart(h, cfg, run, units, ys, at);
        assert forall|j: int| 0 <= j < ms.len() implies !born_with(h, #[trigger] ms[j], at) by {
            reveal(same_lives);
            assert(same_life(ys[j], ms[j]));
            crate::blind::lemma_blind_ends(h, ys[j], ms[j]);
            assert(!born_with(h, ys[j], at));
        }
    }
}

/// The conjuncts of `accounts`, each by its name.
proof fn lemma_accounts_are(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        accounts_proved(h, cfg, ls),
        recovery_proved(h, cfg, ls),
        lives_fine(h, cfg, ls),
        all_move(h, cfg, ls),
        all_received(h, cfg, ls),
        born_turns(h, cfg, ls),
        forall|j: int| 0 <= j < ls.len() ==> #[trigger] hs_given_up(h, cfg, ls, j),
        forall|j: int| 0 <= j < ls.len() ==> woken_to_shake(h, cfg, #[trigger] ls[j]),
    ensures
        accounts(h, cfg, ls),
{
    reveal(lives_fine);
    reveal(all_received);
}

/// Every handshake's deadline holds under load (`slow::lemma_hs_given_up`), and at the waits of every client (`lemma_woken_to_shake`).
proof fn lemma_all_give_up(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == crate::woven::whole(t.run, t.units, ls),
        accounts_proved(h, cfg, ms),
    ensures
        forall|j: int| 0 <= j < ms.len() ==> #[trigger] hs_given_up(h, cfg, ms, j),
        forall|j: int| 0 <= j < ms.len() ==> woken_to_shake(h, cfg, #[trigger] ms[j]),
{
    assert(one_clock(h));
    assert(server_ok_run(h, cfg, t.run, t.units) && lives_are(t.run, t.units, ls)) by {
        reveal(told_ok);
    }
    assert forall|j: int| 0 <= j < ms.len() implies woken_to_shake(h, cfg, #[trigger] ms[j]) by {
        crate::slow::lemma_woken_to_shake(h, cfg, t.run, t.units, ls, ms, j);
    }
    assert forall|j: int| 0 <= j < ms.len() implies #[trigger] hs_given_up(h, cfg, ms, j) by {
        crate::slow::lemma_hs_given_up(t, h, cfg, ls, ms, j);
    }
}

/// `accounts` of the server's whole lives, but for what is `unproved`.
proof fn lemma_accounts(r: Run, v: SpecServer, next: bool, y: Story)
    requires
        run_at(r, v, next),
        woven(r, y.run, y.units),
        accounted_by(v.hist, v.cfg, y),
        asides_few(r.ts),
        params_ok(v.cfg) && crate::tp_ids::params_wide(v.cfg),
        unproved(r, v.hist, v.cfg, y),
    ensures
        accounts(v.hist, v.cfg, y.whole()),
{
    let (h, cfg, t, ms) = (v.hist, v.cfg, told_of(r, y), y.whole());
    lemma_told_ok(r, v, next, y);
    theorem_moves(r, v, next, y);
    assert(accounts_proved(h, cfg, ms) && recovery_proved(h, cfg, ms)) by {
        reveal(accounted_by);
    }
    lemma_lives_fine(t, h, cfg, y.ls, ms);
    assert(both_lives(h, y.ls, ms) && crate::reset_out::all_resets_heard(h, cfg, y.ls) && crate::heard_out::all_heard_out(h, cfg, y.ls) && crate::early_home::all_early(h, cfg, y.ls, ms)
        && crate::first_out::all_first_heard(h, cfg, y.ls)) by {
        reveal(both_lives);
        reveal(accounted_by);
        reveal(told_ok);
    }
    lemma_resets_all(h, cfg, y.ls, ms);
    lemma_packets_all(h, cfg, y.ls, ms);
    lemma_errors_all(h, cfg, y.ls, ms);
    lemma_all_received(h, cfg, ms);
    assert(server_ok_run(h, cfg, y.run, y.units) && lives_told(h, cfg, y.ls) && same_lives(y.ls, ms) && begins_with(h, cfg)) by {
        reveal(accounted_by);
    }
    lemma_born_turns(h, cfg, y.run, y.units, y.ls, ms);
    lemma_all_give_up(t, h, cfg, y.ls, ms);
    lemma_accounts_are(h, cfg, ms);
}

/// The master statement of a server, but for what is `unproved`.
#[verifier::opaque]
pub open spec fn mastered(r: Run, h: Seq<Ev>, cfg: SpecConfig, y: Story, x: Res) -> bool {
    asides_few(r.ts) && crate::served::stop_served(y.run) && unproved(r, h, cfg, y) ==> master(h, cfg, y.whole(), x)
}

/// **The master theorem** of a server at view `v`, with its schedule `r`, its account `y` and its measurements `x`, as `Server` keeps
/// them, but for what is `unproved`. That the steps of a stop are few (`asides_few`), and that they tell every client in time
/// (`stop_served`), is up to who calls `stop` and `part`: `crate::run` does.
pub proof fn theorem_master(r: Run, v: SpecServer, next: bool, y: Story, x: Res)
    requires
        run_at(r, v, next),
        woven(r, y.run, y.units),
        accounted_by(v.hist, v.cfg, y),
        params_ok(v.cfg) && crate::tp_ids::params_wide(v.cfg),
        key_drawn(v.hist, v.cfg),
        df_asked(v.hist),
        mem_bounded(x),
        held_for(y.whole(), x),
        cost_ok(v.hist, x),
        peak_ok(v.hist, x.asked),
        x.boot <= crate::mem_ask::BOOT_MEM(),
    ensures
        mastered(r, v.hist, v.cfg, y, x),
{
    hide(accounts);
    reveal(mastered);
    if asides_few(r.ts) && crate::served::stop_served(y.run) && unproved(r, v.hist, v.cfg, y) {
        lemma_accounts(r, v, next, y);
        assert(leave_kept(v.hist, v.cfg, y.whole())) by {
            reveal(accounted_by);
            reveal(crate::served::served_told);
        }
    }
}

/// The same from the parts that `Server` keeps: whose the bytes are that it counts (`held_for`) follows from its account.
pub proof fn theorem_master_led(r: Run, v: SpecServer, next: bool, run: Seq<SpecServer>, units: Seq<Unit>, led: Led, x: Res)
    requires
        run_at(r, v, next),
        woven(r, run, units),
        crate::compose::explained(v, run, units),
        led_ok(run, units, led),
        accounted_by(v.hist, v.cfg, Story { run, units, ls: led.0.ls }),
        params_ok(v.cfg) && crate::tp_ids::params_wide(v.cfg),
        key_drawn(v.hist, v.cfg),
        df_asked(v.hist),
        x.conns == crate::master_proof::slot_bytes(v.slots),
        v.slots.dom().finite(),
        mem_bounded(x),
        cost_ok(v.hist, x),
        peak_ok(v.hist, x.asked),
        x.boot <= crate::mem_ask::BOOT_MEM(),
    ensures
        mastered(r, v.hist, v.cfg, Story { run, units, ls: led.0.ls }, x),
{
    crate::held::lemma_held_for(v, run, units, led, x);
    theorem_master(r, v, next, Story { run, units, ls: led.0.ls }, x);
}

// =====================================================================================================================
// A server just booted
// =====================================================================================================================

/// The start's own events begin no life.
proof fn lemma_no_life(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), g: Led)
    requires
        u matches Unit::Observe { e } && !(e is Clock),
        g.0.ls.len() == 0,
    ensures
        led_next(old, u, new, at, g).0.ls.len() == 0,
{
    reveal(led_next);
    reveal(acts_next);
    reveal(moved_next);
}

/// Of a server that has done nothing yet all that is `unproved` is true: there is no life, no turn and no datagram. So `Server::boot` ensures the
/// master statement as it stands, and `unproved` can be met.
pub proof fn lemma_unproved_boot(r: Run, v: SpecServer, y: Story, led: Led)
    requires
        r.ts.len() == 0,
        y.units.len() == 2,
        forall|k: int| 0 <= k < 2 ==> (#[trigger] y.units[k] matches Unit::Observe { e } && !(e is Clock)),
        led_ok(y.run, y.units, led),
        y.ls == led.0.ls,
        forall|i: int| 0 <= i < v.hist.len() ==> !(#[trigger] v.hist[i] is Recv),
    ensures
        asides_few(r.ts),
        unproved(r, v.hist, v.cfg, y),
{
    assert(y.ls.len() == 0) by {
        reveal(led_ok);
        reveal_with_fuel(led_of, 3);
        let (run, units) = (y.run, y.units);
        let _ = (units[0], units[1]);
        lemma_no_life(run[0], units[0], run[1], place_of(run, units, 0), led_none());
        lemma_no_life(run[1], units[1], run[2], place_of(run, units, 1), led_of(run, units, 1));
    }
    let ls = y.whole();
    assert(ls.len() == 0);
    reveal(acts_allowed);
    reveal(lives_asleep);
    reveal(packets_opened);
    reveal(errors_answered);
    reveal(resets_answered);
}

/// What `mastered` is for: when nothing is left unproved, the statement.
pub proof fn lemma_mastered(r: Run, h: Seq<Ev>, cfg: SpecConfig, y: Story, x: Res)
    requires
        mastered(r, h, cfg, y, x),
        asides_few(r.ts) && crate::served::stop_served(y.run) && unproved(r, h, cfg, y),
    ensures
        master(h, cfg, y.whole(), x),
{
    reveal(mastered);
}

/// The master statement of a server just booted, with no premise.
pub proof fn lemma_boot_master(r: Run, v: SpecServer, next: bool, run: Seq<SpecServer>, units: Seq<Unit>, led: Led, x: Res)
    requires
        r.ts.len() == 0,
        units.len() == 2,
        forall|k: int| 0 <= k < 2 ==> (#[trigger] units[k] matches Unit::Observe { e } && !(e is Clock)),
        led_ok(run, units, led),
        forall|i: int| 0 <= i < v.hist.len() ==> !(#[trigger] v.hist[i] is Recv),
        forall|i: int| 0 <= i < v.hist.len() ==> !(#[trigger] v.hist[i] is Stop),
        run_at(r, v, next),
        woven(r, run, units),
        accounted_by(v.hist, v.cfg, Story { run, units, ls: led.0.ls }),
        params_ok(v.cfg) && crate::tp_ids::params_wide(v.cfg),
        key_drawn(v.hist, v.cfg),
        df_asked(v.hist),
        mem_bounded(x),
        held_for(Story { run, units, ls: led.0.ls }.whole(), x),
        cost_ok(v.hist, x),
        peak_ok(v.hist, x.asked),
        x.boot <= crate::mem_ask::BOOT_MEM(),
    ensures
        master(v.hist, v.cfg, Story { run, units, ls: led.0.ls }.whole(), x),
{
    let y = Story { run, units, ls: led.0.ls };
    theorem_master(r, v, next, y, x);
    assert(server_ok_run(v.hist, v.cfg, run, units) && run_ok(v.hist, v.cfg, run, units)) by {
        reveal(accounted_by);
    }
    crate::served::lemma_unasked_served(v.hist, v.cfg, run, units);
    lemma_unproved_boot(r, v, y, led);
    lemma_mastered(r, v.hist, v.cfg, y, x);
}

} // verus!
