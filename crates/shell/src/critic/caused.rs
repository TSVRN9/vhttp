//! What `master::sent_for` refuses (docs/areas/cl-lift.md): a datagram sent without a cause, and a Retry or a Stateless Reset for a
//! connection ID that a connection there gave its client. And what it must not refuse: once the state of a connection is gone, in the
//! same turn too, its IDs name nothing (docs/rca/2026-12-24-state-gone-in-turn.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_reset_dcid;

verus! {

/// A datagram that no connection sent, and that answers nothing, is refused: so is an account that leaves one out.
pub proof fn lemma_uncaused_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        0 <= at < h.len(),
        h[at] is Sent,
        !sent_by_life(ls, at),
        !versions_told(h, at),
        !retry_made(h, cfg, at),
        !reset_answers(h, cfg, at),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!sent_for(h, cfg, ls, at));
}

/// So is a Retry to an ID that a connection had given its client, and that is still in use.
pub proof fn lemma_retry_to_given_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int)
    requires
        0 <= at < h.len(),
        h[at] is Sent,
        !sent_by_life(ls, at),
        !versions_told(h, at),
        !reset_answers(h, cfg, at),
        0 <= j < ls.len(),
        names_given(h, ls[j], at - 1, dcid_retried(h, at)),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!sent_for(h, cfg, ls, at));
}

/// With `retry_first`, `sent_for` says all that `retry_ok` does: a Retry is only for an ID that names no connection.
pub proof fn lemma_retry_whole(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        sent_for(h, cfg, ls, at),
        retry_first(h, cfg, ls, at),
    ensures
        sent_by_life(ls, at) || versions_told(h, at) || retry_ok(h, cfg, ls, at) || stateless_reset(h, cfg, ls, at),
{
}

/// A connection whose state is gone has no name and is not alive, though it went in this very turn.
pub proof fn lemma_gone_names_nothing(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int, c: Seq<u8>)
    requires
        0 <= j < ls.len(),
        gone_by(ls[j], at),
    ensures
        !names(h, cfg, ls[j], at, c),
        !alive(h, ls, at).contains(j),
{
}

/// One whose state goes only after the datagram came is alive when it comes.
pub proof fn lemma_gone_later_is_alive(h: Seq<Ev>, ls: Seq<Life>, at: int, j: int, g: int)
    requires
        0 <= j < ls.len(),
        born(ls[j]) < at < g,
        ls[j].acts.last() == (Act::Gone { at: g }),
    ensures
        alive(h, ls, at).contains(j),
{
}

/// The end is not to be put before a datagram that the connection took: that would excuse the answer to it.
pub proof fn lemma_gone_too_soon_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, b: int, g: int)
    requires
        0 <= i < a.len(),
        takes(a[i], b),
        g <= b,
    ensures
        !act_ok(h, cfg, l, a, Act::Gone { at: g }),
{
    assert(!gone_in(h, a, g));
}

/// Nor in a turn that the connection did not see begin.
pub proof fn lemma_gone_turns_later_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: int, g: int)
    requires
        last_read(a) < b < g,
        0 <= b < h.len(),
        h[b] is Clock,
    ensures
        !act_ok(h, cfg, l, a, Act::Gone { at: g }),
{
    assert(!gone_in(h, a, g));
}

/// An ID that a connection born in this turn gives only after the datagram names nothing when it comes.
pub proof fn lemma_given_later_names_nothing(h: Seq<Ev>, l: Life, at: int, c: Seq<u8>)
    requires
        until_tick(l, tick_of(h, at)) is None,
        !issued_to(h, acts_before(l, at), c),
    ensures
        !names_given(h, l, at, c),
{
}

} // verus!
