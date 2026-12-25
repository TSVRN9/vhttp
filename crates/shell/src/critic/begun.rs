//! Critic of `master::begun_ok` (docs/areas/cl-recv.md): it asks no more than `received_ok`, it refuses a server that leaves a client's first
//! Initial with no reason, and what counts as a handshake in progress.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::Token;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;

verus! {

/// `received_ok` has the clause in it, with one excuse less.
pub proof fn lemma_received_begun(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        received_ok(h, cfg, ls, at),
    ensures
        begun_ok(h, cfg, ls, at),
{
    if ends_in_token(h, ls, at) {
        crate::critic::answers::lemma_token_is_given(h, cfg, ls, at);
    }
    reveal(begun_ok);
}

/// A server that leaves a client's first Initial, with room, no connection there to excuse it and fresh IDs in the turn's draw.
pub proof fn lemma_unopened_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        0 <= at < h.len(),
        h[at] is Recv,
        opens_conn(h, cfg, ls, at),
        forall|j: int| 0 <= j < ls.len() ==> (gone_by(#[trigger] ls[j], at) || at < born(ls[j])) && born(ls[j]) != at,
        at + 1 < h.len() ==> !(h[at + 1] is Sent),
        !stopped(h, at),
        !(token_in(h, cfg, at) is Stale),
        forall|r: int| tick_of(h, at) < r < at ==> !#[trigger] unlucky(h, ls, r),
    ensures
        !accounts_proved(h, cfg, ls),
{
    hide(opens_conn);
    lemma_unopened(h, cfg, ls, at);
    lemma_unbegun(h, cfg, ls, at);
}

proof fn lemma_unbegun(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        0 <= at < h.len(),
        h[at] is Recv,
        !begun_ok(h, cfg, ls, at),
    ensures
        !accounts_proved(h, cfg, ls),
{
}

#[verifier::spinoff_prover]
proof fn lemma_unopened(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        opens_conn(h, cfg, ls, at),
        forall|j: int| 0 <= j < ls.len() ==> (gone_by(#[trigger] ls[j], at) || at < born(ls[j])) && born(ls[j]) != at,
        at + 1 < h.len() ==> !(h[at + 1] is Sent),
        !stopped(h, at),
        !(token_in(h, cfg, at) is Stale),
        !unlucky_turn(h, ls, at),
    ensures
        !begun_ok(h, cfg, ls, at),
{
    crate::critic::answers::lemma_none_given(h, cfg, ls, at);
    assert(alive(h, ls, at) =~= Set::empty());
    assert(unfinished(h, ls, at) =~= Set::empty());
    reveal(begun_ok);
}

/// MM-138 (fixed), which was too strict: a connection whose client's Finished came with bytes that end it at once (RFC 9001 §4.1.3) is a
/// handshake in progress to a server that sends no HANDSHAKE_DONE to it, for as long as it is kept closed. It took a completed TLS for the end.
pub proof fn lemma_untold_counts_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int, a: Seq<Act>)
    requires
        alive(h, ls, at).contains(j),
        until_tick(ls[j], tick_of(h, at)) == Some(a),
        hs_complete(h, cfg, ls[j], a),
        frames_out(h, a).len() == 0,
    ensures
        unfinished(h, ls, at).contains(j),
{
}

/// The other way: one whose client was told is none, so a server that is full of those refuses nobody for it.
pub proof fn lemma_told_counted_rejects(h: Seq<Ev>, ls: Seq<Life>, at: int, j: int, a: Seq<Act>, i: int)
    requires
        until_tick(ls[j], tick_of(h, at)) == Some(a),
        0 <= i < frames_out(h, a).len(),
        frames_out(h, a)[i].f is HandshakeDone,
    ensures
        !unfinished(h, ls, at).contains(j),
{
}

/// MM-139 (fixed): a run whose first view is already asked to stop, with no `Stop` in the history, is none: that server refused everyone.
pub proof fn lemma_stopped_at_boot_rejects(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run.len() > 0 && run[0].stop,
    ensures
        !run_ok(h, cfg, run, units),
{
}

} // verus!
