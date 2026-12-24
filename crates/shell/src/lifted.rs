//! The clauses of the master theorem (`master::accounts`) that the server's own lives keep, each by the name it has there
//! (`accounts_proved`). `story::accounted_by` says whose lives they are; each lemma here goes from a clause of its run to the clause
//! of the lives (docs/areas/cl-lift.md).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::drawn::{lemma_drawn_later, lemma_rnd_ids, id_drawn};
use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::named::*;
use crate::outs::*;
#[cfg(verus_keep_ghost)]
use crate::taken::{lemma_added, sent_by};
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, token_check};
use quic::api_spec::p10a::Token;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quic::stateless::{rfc_reset_answer, rfc_reset_dcid};
use quictls::api_spec::qs_view::SpecRand;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::qs_rand_cids;

verus! {

// =====================================================================================================================
// B11: every datagram sent has its cause
// =====================================================================================================================

/// The life of the slot a transmit unit served, after it: its datagrams are its next acts.
#[verifier::spinoff_prover]
proof fn lemma_sent_step(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        u is Transmit,
        world_ok(old, r.0),
        old.slots.contains_key(u->Transmit_slot),
    ensures
        ({
            let (c, w2) = (u->Transmit_slot, led_next(old, u, new, p, r).0);
            let j = r.0.who[c];
            &&& 0 <= j < r.0.ls.len() && w2.ls.len() == r.0.ls.len()
            &&& w2.ls[j].acts == r.0.ls[j].acts + sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len())
        }),
{
    reveal(led_next);
    reveal(acts_next);
    let c = u->Transmit_slot;
    assert(old.slots.dom().contains(c));
    assert(r.0.who.dom().contains(c));
    assert(r.0.who.contains_key(c));
}

/// A connection's datagram is an act of its life.
#[verifier::spinoff_prover]
proof fn lemma_lift_life(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Transmit,
        run[k].hist.len() <= at < run[k + 1].hist.len(),
        sent_by(run[k], units[k], run[k + 1], at),
    ensures
        sent_by_life(ls, at),
{
    let r2 = led_of(run, units, k + 1);
    lemma_lift_now(h, cfg, run, units, k, at);
    lemma_later(h, cfg, run, units, k + 1, units.len() as int);
    reveal(lives_are);
    lemma_sent_kept(run[k + 1].hist.len() as int, r2.0.ls, ls, at);
}

/// The lives before unit `k` fit the server then, and the unit's step makes the next ones.
#[verifier::spinoff_prover]
proof fn lemma_lives_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        world_ok(run[k], led_of(run, units, k).0),
        led_of(run, units, k + 1) == led_next(run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k)),
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, k);
}

/// It is one as soon as its unit is over.
#[verifier::spinoff_prover]
proof fn lemma_lift_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Transmit,
        run[k].hist.len() <= at < run[k + 1].hist.len(),
        sent_by(run[k], units[k], run[k + 1], at),
    ensures
        sent_by_life(led_of(run, units, k + 1).0.ls, at),
{
    hide(server_ok_run);
    lemma_lives_at(h, cfg, run, units, k);
    lemma_sent_in(run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k), at);
}

/// The unit's datagrams are acts of the life it adds to.
#[verifier::spinoff_prover]
proof fn lemma_sent_in(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, at: int)
    requires
        u is Transmit,
        world_ok(old, r.0),
        old.slots.contains_key(u->Transmit_slot),
        old.hist.len() <= at < new.hist.len(),
        sent_by(old, u, new, at),
    ensures
        sent_by_life(led_next(old, u, new, p, r).0.ls, at),
{
    lemma_sent_step(old, u, new, p, r);
    let c = u->Transmit_slot;
    let j = r.0.who[c];
    let ls = led_next(old, u, new, p, r).0.ls;
    let (n, m) = (old.hist.len() as int, r.0.ls[j].acts.len() as int);
    let xs = sent_acts(n, old.slots[c].q, new.slots[c].q, new.hist.len() - n);
    assert(ls[j].acts[m + (at - n)] == xs[at - n]);
    assert(takes(ls[j].acts[m + (at - n)], at));
}

/// And stays one as the lives go on.
proof fn lemma_sent_kept(n: int, a: Seq<Life>, b: Seq<Life>, at: int)
    requires
        later(n, a, b),
        sent_by_life(a, at),
    ensures
        sent_by_life(b, at),
{
    reveal(later);
    let (j, i) = choose|j: int, i: int| #![trigger a[j].acts[i]] 0 <= j < a.len() && 0 <= i < a[j].acts.len() && takes(a[j].acts[i], at);
    assert(life_grows(a[j], b[j]));
    assert(b[j].acts.take(a[j].acts.len() as int)[i] == a[j].acts[i]);
    assert(takes(b[j].acts[i], at));
}

/// The new connection ID of a Retry was drawn before it.
#[verifier::spinoff_prover]
proof fn lemma_retry_drew(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, h: Seq<Ev>, at: int)
    requires
        old.hist.len() > 0 && old.hist[0] is Start,
        unit_turn(old, Unit::Datagram { d, from, now, rnd }),
        old.hist.is_prefix_of(h),
        old.hist.len() <= at,
    ensures
        was_drawn(h, at, Use::Id, retry_scid(rnd)),
{
    let u = Unit::Datagram { d, from, now, rnd };
    let p = choose|p: (int, int)| #[trigger] drew_at(old.hist, u, p);
    lemma_rnd_ids(old.hist, rnd, p);
    let (p1, p2) = choose|p1: Seq<u8>, p2: Seq<u8>| half_at(old.hist, p.0, false, p1) && #[trigger] drawn_pool(p2, p1) && rnd == crate::io::rand_of(p2);
    crate::drawn::lemma_half(old.hist, p.0, false, p1);
    crate::drawn::lemma_work_cid(p2, 0);
    let ks = qs_rand_cids(rnd);
    assert(ks[0] =~= retry_scid(rnd));
    assert(ks.contains(retry_scid(rnd)));
    reveal(id_drawn);
    lemma_drawn_later(old.hist, old.hist.len() as int, h, at, Use::Id, retry_scid(rnd));
}

/// What the two events of a datagram unit that answered with no connection are in the whole history.
pub open spec fn answered(h: Seq<Ev>, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, at: int) -> bool {
    &&& at == old.hist.len() + 1 && at < h.len()
    &&& old.hist.is_prefix_of(h)
    &&& h[at - 1] == (Ev::Recv { now, from, bytes: d })
    &&& h[at] is Sent && ev_peer(h[at]) == from
}

/// A Retry.
#[verifier::spinoff_prover]
proof fn lemma_lift_retry(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, at: int)
    requires
        old.cfg == cfg,
        old.hist.len() > 0 && old.hist[0] is Start,
        unit_turn(old, Unit::Datagram { d, from, now, rnd }),
        answered(h, old, d, from, now, at),
        new.hist.len() == at + 1,
        new.hist[at] == h[at],
        route_spec(old.route, d) is NewInitial,
        token_of(old, d, from, now) is NotOurs,
        retry_sent(old, d, from, now, rnd, new),
    ensures
        retry_made(h, cfg, at),
        dcid_retried(h, at) == initial_of(d)->Some_0.0,
        unissued(old, dcid_retried(h, at)),
{
    lemma_retry_drew(old, d, from, now, rnd, h, at);
    assert(new.hist.last() == h[at]);
    assert(quic::route::opens_connection(d, quic::header::rfc_header(d, quic::cid::LOCAL_CID_LEN as nat), old.route));
    assert(initial_of(d) is Some);
    assert(token_in(h, cfg, at - 1) is NotOurs);
    let c = retry_scid(rnd);
    assert(was_drawn(h, at, Use::Id, c) && c != dcid_retried(h, at));
}

/// A Stateless Reset.
#[verifier::spinoff_prover]
proof fn lemma_lift_reset(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, at: int)
    requires
        old.cfg == cfg,
        old.hist.len() > 0 && old.hist[0] is Start,
        unit_turn(old, Unit::Datagram { d, from, now, rnd }),
        answered(h, old, d, from, now, at),
        rfc_reset_answer(old.cfg.reset_key, d, rnd.tls) == Some(ev_data(h[at])),
    ensures
        reset_answers(h, cfg, at),
{
    let u = Unit::Datagram { d, from, now, rnd };
    let p = choose|p: (int, int)| #[trigger] drew_at(old.hist, u, p);
    lemma_reset_drawn(old.hist, p.0, rnd);
    assert(h.take(at - 1) =~= old.hist);
    assert(old.hist.len() > 1) by {
        assert(clock_read(old.hist));
    }
}

/// Unit `k` answered the datagram before `h[at]` with no connection.
#[verifier::opaque]
pub open spec fn answered_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: int) -> bool {
    &&& 0 <= k < units.len() && units[k] is Datagram
    &&& run[k].cfg == cfg
    &&& run[k].hist.is_prefix_of(h)
    &&& run[k].hist.len() == at - 1 && at < h.len()
    &&& h[at - 1] is Recv
}

/// How `h[at]` was sent: by a connection, or as a Version Negotiation packet, or as a Retry or a Stateless Reset to a datagram that named
/// no connection.
#[verifier::opaque]
pub open spec fn sent_how(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int) -> bool {
    ||| sent_by_life(ls, at)
    ||| versions_told(h, at)
    ||| answered_at(h, cfg, run, units, k, at) && retry_made(h, cfg, at) && unissued(run[k], dcid_retried(h, at))
    ||| answered_at(h, cfg, run, units, k, at) && reset_answers(h, cfg, at) && unissued(run[k], rfc_reset_dcid(ev_data(h[at - 1]))->Some_0)
}

/// A Version Negotiation packet.
#[verifier::spinoff_prover]
proof fn lemma_lift_version(h: Seq<Ev>, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, at: int)
    requires
        answered(h, old, d, from, now, at),
        route_spec(old.route, d) matches SpecRoute::VersionNegotiation(v) && ev_data(h[at]) == v,
    ensures
        versions_told(h, at),
{
}

/// ... by a datagram unit.
#[verifier::spinoff_prover]
proof fn lemma_answer_how(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, at: int)
    requires
        old.cfg == cfg,
        old.hist.len() > 0 && old.hist[0] is Start,
        unit_turn(old, Unit::Datagram { d, from, now, rnd }),
        sent_by(old, Unit::Datagram { d, from, now, rnd }, new, at),
        old.hist.len() <= at < new.hist.len(),
        new.hist.is_prefix_of(h),
        old.hist.is_prefix_of(new.hist),
        h[at] is Sent,
    ensures
        answered(h, old, d, from, now, at),
        versions_told(h, at) || retry_made(h, cfg, at) && unissued(old, dcid_retried(h, at)) || reset_answers(h, cfg, at) && unissued(
            old,
            rfc_reset_dcid(d)->Some_0,
        ),
{
    hide(unit_turn);
    assert(new.hist[at] == h[at] && new.hist[at - 1] == h[at - 1]);
    match route_spec(old.route, d) {
        SpecRoute::VersionNegotiation(v) => lemma_lift_version(h, old, d, from, now, at),
        SpecRoute::NewInitial => lemma_lift_retry(h, cfg, old, d, from, now, rnd, new, at),
        _ => lemma_lift_reset(h, cfg, old, d, from, now, rnd, at),
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sent_how(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int) -> (k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        1 <= at < h.len(),
        h[at] is Sent,
    ensures
        sent_how(h, cfg, run, units, ls, k, at),
{
    hide(server_ok_run);
    let k = lemma_added(h, cfg, run, units, at);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    lemma_led_step(h, cfg, run, units, k);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    assert(unit_turn(old, u));
    reveal(sent_how);
    match u {
        Unit::Transmit { .. } => lemma_lift_life(h, cfg, run, units, ls, k, at),
        Unit::Datagram { d, from, now, rnd } => {
            assert(old.hist =~= h.take(old.hist.len() as int));
            assert(old.hist =~= new.hist.take(old.hist.len() as int));
            lemma_answer_how(h, cfg, old, d, from, now, rnd, new, at);
            assert(answered_at(h, cfg, run, units, k, at)) by {
                reveal(answered_at);
            }
        },
        _ => {},
    }
    k
}

/// `sent_for`, of every datagram sent.
#[verifier::spinoff_prover]
proof fn lemma_lift_sent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        sent_how(h, cfg, run, units, ls, k, at),
    ensures
        sent_for(h, cfg, ls, at),
{
    hide(server_ok_run);
    reveal(sent_how);
    reveal(answered_at);
    if sent_by_life(ls, at) || versions_told(h, at) {
    } else if retry_made(h, cfg, at) && unissued(run[k], dcid_retried(h, at)) {
        lemma_unnamed(h, cfg, run, units, k, ls, dcid_retried(h, at));
    } else {
        lemma_unnamed(h, cfg, run, units, k, ls, rfc_reset_dcid(ev_data(h[at - 1]))->Some_0);
        assert(stateless_reset(h, cfg, ls, at));
    }
}

/// `retry_first`, of every datagram sent.
#[verifier::spinoff_prover]
proof fn lemma_lift_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        sent_how(h, cfg, run, units, ls, k, at),
    ensures
        retry_first(h, cfg, ls, at),
{
    hide(server_ok_run);
    reveal(sent_how);
    reveal(answered_at);
    if sent_by_life(ls, at) || versions_told(h, at) {
    } else if retry_made(h, cfg, at) && unissued(run[k], dcid_retried(h, at)) {
        crate::firsts::lemma_first_unnamed(h, cfg, run, units, k, ls, dcid_retried(h, at));
    } else {
        lemma_unnamed(h, cfg, run, units, k, ls, rfc_reset_dcid(ev_data(h[at - 1]))->Some_0);
        assert(stateless_reset(h, cfg, ls, at));
    }
}

// =====================================================================================================================
// The conjuncts proved
// =====================================================================================================================

/// `life_timed`, from what the run says of the clock reads.
proof fn lemma_lift_timed(h: Seq<Ev>, ls: Seq<Life>, j: int)
    requires
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        ticks_told(h, ls),
    ensures
        life_timed(h, ls[j]),
{
}

/// `numbers_rise`.
proof fn lemma_lift_numbers(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        numbers_rise(h, ls[j]),
{
    hide(server_ok_run);
    crate::numbers::lemma_rise_upto(h, cfg, run, units, units.len() as int);
    reveal(lives_are);
    crate::numbers::lemma_numbers_rise(h, ls[j]);
}

/// `close_last`.
proof fn lemma_lift_close(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        close_last(ls[j]),
{
    hide(server_ok_run);
    crate::shut::lemma_shut_upto(h, cfg, run, units, units.len() as int);
    reveal(lives_are);
    crate::shut::lemma_close_last(run[units.len() as int], led_of(run, units, units.len() as int).0, j);
}

/// The conjuncts of `accounts` that the lives of a run keep.
#[verifier::spinoff_prover]
pub proof fn lemma_accounts_proved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        one_clock(h),
        ids_own(run.last()),
    ensures
        accounts_proved(h, cfg, ls),
{
    hide(server_ok_run);
    lemma_begins(h, cfg, run, units);
    assert forall|j: int| 0 <= j < ls.len() implies life_timed(h, #[trigger] ls[j]) && numbers_rise(h, ls[j]) && close_last(
        ls[j]) by {
        lemma_lift_timed(h, ls, j);
        lemma_lift_numbers(h, cfg, run, units, ls, j);
        lemma_lift_close(h, cfg, run, units, ls, j);
    }
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent implies sent_for(h, cfg, ls, at) && retry_first(h, cfg, ls, at) by {
        let k = lemma_sent_how(h, cfg, run, units, ls, at);
        lemma_lift_sent(h, cfg, run, units, ls, k, at);
        lemma_lift_first(h, cfg, run, units, ls, k, at);
    }
    assert forall|j: int, k: int| 0 <= j < k < ls.len() implies ids_apart(h, cfg, #[trigger] ls[j], #[trigger] ls[k]) by {
        crate::firsts::lemma_lift_apart(h, cfg, run, units, ls, j, k);
    }
    assert(draws_apart(ls)) by {
        crate::fed_once::lemma_fed_upto(h, cfg, run, units, units.len() as int);
        reveal(crate::fed_once::fed_apart);
        reveal(lives_are);
        assert forall|j: int, k: int| 0 <= j < k < ls.len() implies rand_apart(#[trigger] ls[j], #[trigger] ls[k]) by {
            assert forall|m: u64, n: u64| #[trigger] ls[j].ids.contains_key(m) && #[trigger] ls[k].ids.contains_key(n) implies ls[j].ids[m]
                != ls[k].ids[n] by {
                assert(ls[j].ids.dom().contains(m) && ls[k].ids.dom().contains(n));
            }
        }
    }
}

/// The history of a run begins with its start.
proof fn lemma_begins(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
    ensures
        begins_with(h, cfg),
{
    crate::taken::lemma_prefix(h, cfg, run, units, 0);
    assert(run[0].hist[0] == h.take(run[0].hist.len() as int)[0]);
}

} // verus!
