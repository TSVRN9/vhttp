//! Whether `assembly::unproved` can hold of a run past boot, and not for want of anything to judge. Five of its six premises ask
//! no more than `accounts` does, so every history that the account takes meets them: the GET of `critic::get` for one, served, with a key update, behind a Retry
//! or with its response lost and sent again. The sixth, `lives_asleep`, is about the server's own schedule: docs/carryovers.tsv, audit-schedule-met.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::assembly::{acts_allowed, came_well, errors_answered, given_answered, packets_opened, resets_answered, then, there_for};
#[cfg(verus_keep_ghost)]
use crate::critic::alert::act_fine;
#[cfg(verus_keep_ghost)]
use crate::critic::get::built::{lemma_good_get_wire, sized, wired_up};
#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::good_run;
#[cfg(verus_keep_ghost)]
use crate::critic::get::lost::waited;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::first_met::first_corner;
#[cfg(verus_keep_ghost)]
use crate::master::handshake::*;
#[cfg(verus_keep_ghost)]
use crate::master::opened::*;
#[cfg(verus_keep_ghost)]
use crate::master::progress::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::packets_left::{asked_for, packet_corner, packet_met, seen_to};
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecPlain;

verus! {

/// The premises of `unproved` that are said of the history and the lives alone: `ls`, and `ys`, the same without loss recovery's acts, by which three of
/// them name their corners.
pub open spec fn of_history(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, ls: Seq<Life>) -> bool {
    &&& acts_allowed(h, cfg, ls)
    &&& packets_opened(h, cfg, ys, ls)
    &&& errors_answered(h, cfg, ys, ls)
    &&& resets_answered(h, cfg, ys, ls)
    &&& given_answered(h, cfg, ls)
}

/// `life_ok`, by name alone: what is made of it must not unfold it.
#[verifier::opaque]
spec fn life_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    life_ok(h, cfg, l)
}

#[verifier::spinoff_prover]
proof fn lemma_act_allowed(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        life_fine(h, cfg, l),
        0 <= i < l.acts.len(),
    ensures
        act_fine(h, cfg, l, l.acts.take(i), l.acts[i]),
{
    reveal(life_fine);
    reveal(act_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_acts_allowed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        forall|j: int| 0 <= j < ls.len() ==> #[trigger] life_fine(h, cfg, ls[j]),
    ensures
        acts_allowed(h, cfg, ls),
{
    reveal(acts_allowed);
    assert forall|j: int, i: int| #![trigger ls[j].acts[i]] 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() implies act_ok(
        h, cfg, ls[j], ls[j].acts.take(i), ls[j].acts[i]) by {
        assert(life_fine(h, cfg, ls[j]));
        lemma_act_allowed(h, cfg, ls[j], i);
        reveal(act_fine);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lives_fine(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        forall|j: int| 0 <= j < ls.len() ==> life_ok(h, cfg, #[trigger] ls[j]),
    ensures
        forall|j: int| 0 <= j < ls.len() ==> #[trigger] life_fine(h, cfg, ls[j]),
{
    reveal(life_fine);
}

/// What the two clauses say of one packet.
#[verifier::spinoff_prover]
proof fn lemma_packet_so(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        !bad ==> all_opened(h, cfg, l, a, b, at),
        bad ==> errors_seen(h, cfg, l, a, b, at),
    ensures
        packet_met(h, cfg, l, a, b, at, off, g, p, bad),
{
    if asked_for(h, cfg, l, a, at, off, g, p, bad) {
        let r = unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, g, largest_opened(a, p.kind));
        if bad {
            assert(a.take(a.len() as int) =~= a);
            let c = r->Err_0.0;
            assert(refused_ok(h, cfg, l, a, at, off, g, a.len(), p, c));
        }
    }
}

/// `received_ok` of a life that was there.
#[verifier::spinoff_prover]
proof fn lemma_there_so(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int)
    requires
        received_ok(h, cfg, ls, at),
        came_well(h, ls, at),
        0 <= j < ls.len(),
        there_for(h, ls[j], at),
    ensures
        all_opened(h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at),
        errors_seen(h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at),
        reset_seen(h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at) || opened_by_one(ls, at),
{
}

/// And of the life that the datagram began.
#[verifier::spinoff_prover]
proof fn lemma_first_so(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int)
    requires
        0 <= j < ls.len(),
        ls[j].acts.len() > 0,
        received_ok(h, cfg, ls, born(ls[j])),
        came_well(h, ls, born(ls[j])),
    ensures
        all_opened(h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], born(ls[j])), born(ls[j])),
        errors_seen(h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], born(ls[j])), born(ls[j])),
{
}

/// `received_ok` of every datagram.
#[verifier::opaque]
spec fn all_received(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> received_ok(h, cfg, ls, at)
}

#[verifier::spinoff_prover]
proof fn lemma_one_received(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        all_received(h, cfg, ls),
        came_well(h, ls, at),
    ensures
        received_ok(h, cfg, ls, at),
{
    reveal(all_received);
}

#[verifier::spinoff_prover]
proof fn lemma_corner_so(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        all_received(h, cfg, ls),
        came_well(h, ls, at),
        0 <= j < ls.len(),
        there_for(h, ls[j], at),
    ensures
        packet_met(h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at, off, g, p, bad),
{
    lemma_one_received(h, cfg, ls, at);
    lemma_there_so(h, cfg, ls, at, j);
    lemma_packet_so(h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at, off, g, p, bad);
}

#[verifier::spinoff_prover]
proof fn lemma_first_corner_so(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        all_received(h, cfg, ls),
        0 <= j < ls.len(),
        ls[j].acts.len() > 0,
        came_well(h, ls, born(ls[j])),
    ensures
        packet_met(h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], born(ls[j])), born(ls[j]), off, g, p, bad),
{
    lemma_one_received(h, cfg, ls, born(ls[j]));
    lemma_first_so(h, cfg, ls, j);
    lemma_packet_so(h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], born(ls[j])), born(ls[j]), off, g, p, bad);
}

#[verifier::spinoff_prover]
proof fn lemma_opened_met(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, ls: Seq<Life>)
    requires
        all_received(h, cfg, ls),
    ensures
        packets_opened(h, cfg, ys, ls),
{
    reveal(packets_opened);
    assert forall|at: int, j: int, off: nat, g: nat, p: SpecPlain| came_well(h, ls, at) && 0 <= j < ls.len() && there_for(h, ls[j], at) && #[trigger] packet_corner(
        h, cfg, ys[j], at, off, g, p, false) implies packet_met(h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at, off, g, p, false) by {
        lemma_corner_so(h, cfg, ls, at, j, off, g, p, false);
    }
    assert forall|j: int, off: nat, g: nat, p: SpecPlain| 0 <= j < ls.len() && ls[j].acts.len() > 0 && came_well(h, ls, born(ls[j])) && #[trigger] first_corner(
        h, cfg, ys[j], born(ls[j]), off, g, p, false) implies packet_met(h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], born(ls[j])), born(ls[j]), off, g, p, false) by {
        lemma_first_corner_so(h, cfg, ls, j, off, g, p, false);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_errors_met(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, ls: Seq<Life>)
    requires
        all_received(h, cfg, ls),
    ensures
        errors_answered(h, cfg, ys, ls),
{
    reveal(errors_answered);
    assert forall|at: int, j: int, off: nat, g: nat, p: SpecPlain| came_well(h, ls, at) && 0 <= j < ls.len() && there_for(h, ls[j], at) && #[trigger] packet_corner(
        h, cfg, ys[j], at, off, g, p, true) implies packet_met(h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at, off, g, p, true) by {
        lemma_corner_so(h, cfg, ls, at, j, off, g, p, true);
    }
    assert forall|j: int, off: nat, g: nat, p: SpecPlain| 0 <= j < ls.len() && ls[j].acts.len() > 0 && came_well(h, ls, born(ls[j])) && #[trigger] first_corner(
        h, cfg, ys[j], born(ls[j]), off, g, p, true) implies packet_met(h, cfg, ls[j], ls[j].acts.take(1), in_turn(h, ls[j], born(ls[j])), born(ls[j]), off, g, p, true) by {
        lemma_first_corner_so(h, cfg, ls, j, off, g, p, true);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_resets_met(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, ls: Seq<Life>)
    requires
        all_received(h, cfg, ls),
    ensures
        resets_answered(h, cfg, ys, ls),
{
    reveal(resets_answered);
    assert forall|at: int, j: int| came_well(h, ls, at) && 0 <= j < ls.len() && #[trigger] there_for(h, ls[j], at) implies reset_seen(
        h, cfg, ls[j], then(h, ls[j], at), in_turn(h, ls[j], at), at) || opened_by_one(ls, at) by {
        lemma_one_received(h, cfg, ls, at);
        lemma_there_so(h, cfg, ls, at, j);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_given_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        all_received(h, cfg, ls),
    ensures
        given_answered(h, cfg, ls),
{
    reveal(given_answered);
    reveal(all_received);
}

#[verifier::spinoff_prover]
proof fn lemma_received_met(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, ls: Seq<Life>)
    requires
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> received_ok(h, cfg, ls, at),
    ensures
        packets_opened(h, cfg, ys, ls),
        errors_answered(h, cfg, ys, ls),
        resets_answered(h, cfg, ys, ls),
        given_answered(h, cfg, ls),
{
    assert(all_received(h, cfg, ls)) by {
        reveal(all_received);
    }
    lemma_opened_met(h, cfg, ys, ls);
    lemma_errors_met(h, cfg, ys, ls);
    lemma_resets_met(h, cfg, ys, ls);
    lemma_given_met(h, cfg, ls);
}

/// The five ask no more than the statement they are premises of, whatever lives `ys` the corners are read from.
pub proof fn lemma_no_more_than_accounts(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, ls: Seq<Life>)
    requires
        accounts(h, cfg, ls),
    ensures
        of_history(h, cfg, ys, ls),
{
    lemma_lives_fine(h, cfg, ls);
    lemma_acts_allowed(h, cfg, ls);
    lemma_received_met(h, cfg, ys, ls);
}

/// A served GET meets them: a life of sixteen acts and more, with datagrams that came to a life that was there, one that began it, and a clock read between them.
pub proof fn lemma_vacuous_past_boot_rejects(r: Run, ys: Seq<Life>)
    requires
        good_run(r),
        sized(r),
        wired_up(r),
        waited(r),
    ensures
        ({
            let ls = Seq::empty().push(life(r));
            &&& of_history(hist(r), r.cfg, ys, ls)
            &&& ls[0].acts.len() > 15 && ls[0].acts[13] is Sent
        }),
{
    let ls = Seq::<Life>::empty().push(life(r));
    lemma_good_get_wire(r);
    lemma_no_more_than_accounts(hist(r), r.cfg, ys, ls);
    assert(life(r).acts[13] == act(r, 13));
}

} // verus!
