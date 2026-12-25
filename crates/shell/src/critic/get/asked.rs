//! The turn before the good run's connection, when the server asks the client to prove its address (RFC 9000 §8.1.2): the client's first
//! Initial and the Retry that answers it. The connection begins with the client's second.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::good_run;
#[cfg(verus_keep_ghost)]
use crate::critic::get::folds::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::opens::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::whole::*;
#[cfg(verus_keep_ghost)]
use crate::critic::retried::*;
#[cfg(verus_keep_ghost)]
use crate::critic::retry_run::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::initial_of;

verus! {

/// What the turn is, and that the connection is of the next.
proof fn lemma_turn(r: Run)
    requires
        r.asked is Some,
        !r.short,
    ensures
        ({
            let (h, x) = (hist(r), r.asked->0);
            &&& first_turn(h)
            &&& h[2] == (Ev::Rand { bytes: crate::critic::hello::two_pools(x.pool) })
            &&& h[3] == (Ev::Recv { now: x.t, from: r.from, bytes: x.d })
            &&& h[4] == (Ev::Sent { now: x.t, to: r.from, bytes: retry_for(r.cfg, x.t, x.pool, r.from, x.d), ok: x.ok })
            &&& tick_of(h, 3) == 1 && tick_of(h, 4) == 1 && tick_of(h, 7) == 5
        }),
        born(life(r)) == 7,
        until_tick(life(r), 1) is None,
{
    lemma_event(r);
    lemma_turns(r);
    lemma_until_none(r, 1);
    assert(life(r).acts[0] == act(r, 0));
}

/// It is the one Retry of its turn.
#[verifier::spinoff_prover]
proof fn lemma_one_retry(h: Seq<Ev>, ls: Seq<Life>)
    requires
        first_turn(h),
        ls.len() == 1 && born(ls[0]) == 7,
        tick_of(h, 4) == 1 && tick_of(h, 7) == 5,
    ensures
        retry_once(h, ls, 4),
{
    reveal(retry_once);
}

/// An Initial is owed no Stateless Reset, so its answer shows no draw.
proof fn lemma_shows_no_draw(h: Seq<Ev>, cfg: SpecConfig)
    requires
        quic::stateless::rfc_reset_dcid(ev_data(h[3])) is None,
    ensures
        forall|q: int| !#[trigger] reset_drew(h, cfg, 4, q),
{
}

/// The first turn as `retried` has it.
#[verifier::spinoff_prover]
proof fn lemma_retry_lawful(r: Run)
    requires
        bytes_good(r),
        r.asked is Some,
        !r.short,
    ensures
        retry_made(hist(r), r.cfg, 4),
        initial_of(ev_data(hist(r)[3])) is Some && ev_data(hist(r)[3]).len() > 0,
{
    let x = r.asked->0;
    lemma_turn(r);
    reveal(bytes_good);
    reveal(led);
    lemma_retry_is_made(hist(r), r.cfg, x.t, x.pool, r.from, x.d);
}

proof fn lemma_answered_is(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        sent_for(h, cfg, ls, at) && retry_first(h, cfg, ls, at),
        forall|q: int| !#[trigger] reset_drew(h, cfg, at, q),
    ensures
        answered_for(h, cfg, ls, at),
{
    reveal(answered_for);
}

proof fn lemma_received_is_fine(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        received_ok(h, cfg, ls, at),
        answered_ok(h, cfg, ls, at),
    ensures
        received_fine(h, cfg, ls, at),
{
    reveal(received_fine);
}

/// The connection has no name in the turn before it.
proof fn lemma_unnamed(r: Run, c: Seq<u8>)
    requires
        r.asked is Some,
        !r.short,
    ensures
        !names(hist(r), r.cfg, life(r), 3, c),
{
    lemma_turn(r);
}

/// `retry_ok`, opaque.
#[verifier::opaque]
spec fn retry_fine(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    retry_ok(h, cfg, ls, at)
}

proof fn lemma_retry_is_fine(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        retry_made(h, cfg, at),
        forall|j: int, c: Seq<u8>| 0 <= j < ls.len() ==> !#[trigger] names(h, cfg, ls[j], at - 1, c),
    ensures
        retry_fine(h, cfg, ls, at),
{
    reveal(retry_fine);
    lemma_is_ok(h, cfg, ls, at);
}

proof fn lemma_fine_is_ok(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        retry_fine(h, cfg, ls, at),
    ensures
        retry_ok(h, cfg, ls, at),
{
    reveal(retry_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_taken_by_retry(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        0 <= at && at + 1 < h.len() && h[at + 1] is Sent,
        retry_fine(h, cfg, ls, at + 1),
        forall|j: int| 0 <= j < ls.len() ==> until_tick(#[trigger] ls[j], tick_of(h, at)) is None && born(ls[j]) != at,
        crate::critic::answers::version_ours(ev_data(h[at])),
        quic::stateless::rfc_reset_dcid(ev_data(h[at])) is None,
    ensures
        received_fine(h, cfg, ls, at),
{
    lemma_fine_is_ok(h, cfg, ls, at + 1);
    crate::critic::answers::lemma_no_answer(h, cfg, ls, at);
    crate::critic::answers::lemma_version_ours(h, cfg, ls, at);
    lemma_received_is_fine(h, cfg, ls, at);
}

/// Of any history that begins so: the Initial is taken up.
#[verifier::spinoff_prover]
proof fn lemma_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        first_turn(h),
        retry_fine(h, cfg, ls, 4),
        initial_of(ev_data(h[3])) is Some && ev_data(h[3]).len() > 0,
        tick_of(h, 3) == 1,
        ls.len() == 1 && born(ls[0]) == 7 && until_tick(ls[0], 1) is None,
    ensures
        received_fine(h, cfg, ls, 3),
{
    lemma_first_header(h, cfg, ls);
    lemma_taken_by_retry(h, cfg, ls, 3);
}

/// And the Retry has its cause.
#[verifier::spinoff_prover]
proof fn lemma_caused(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        first_turn(h),
        retry_made(h, cfg, 4),
        initial_of(ev_data(h[3])) is Some && ev_data(h[3]).len() > 0,
        tick_of(h, 3) == 1 && tick_of(h, 4) == 1 && tick_of(h, 7) == 5,
        ls.len() == 1 && born(ls[0]) == 7 && until_tick(ls[0], 1) is None,
        forall|j: int, c: Seq<u8>| 0 <= j < ls.len() ==> !#[trigger] names(h, cfg, ls[j], 4 - 1, c),
    ensures
        answered_for(h, cfg, ls, 4),
{
    hide(retry_made);
    lemma_one_retry(h, ls);
    lemma_cause(h, cfg, ls, 4);
    lemma_first_cause(h, cfg, ls, 4);
    lemma_first_header(h, cfg, ls);
    lemma_shows_no_draw(h, cfg);
    lemma_answered_is(h, cfg, ls, 4);
}

/// The Initial was taken up, and the Retry has its cause.
#[verifier::spinoff_prover]
pub proof fn lemma_asked(r: Run, ls: Seq<Life>)
    requires
        good_run(r),
        bytes_good(r),
        r.asked is Some,
        ls.len() == 1 && ls[0] == life(r),
    ensures
        received_fine(hist(r), r.cfg, ls, 3),
        answered_for(hist(r), r.cfg, ls, 4),
{
    let (h, cfg) = (hist(r), r.cfg);
    lemma_turn(r);
    lemma_retry_lawful(r);
    assert forall|j: int, c: Seq<u8>| 0 <= j < ls.len() implies !#[trigger] names(h, cfg, ls[j], 4 - 1, c) by {
        lemma_unnamed(r, c);
    }
    lemma_retry_is_fine(h, cfg, ls, 4);
    lemma_heard(h, cfg, ls);
    lemma_caused(h, cfg, ls);
}

} // verus!
