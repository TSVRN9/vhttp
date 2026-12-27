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

/// MM-164 (fixed): a server that never sends a Retry and that senders with forged source addresses have filled. It left a client's first Initial, and
/// the forged ones excused it: as many handshakes in progress as it lets be, though nobody it knew of was there.
pub proof fn lemma_crowded_by_strangers_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        0 <= at < h.len(),
        h[at] is Recv,
        opens_conn(h, cfg, ls, at),
        !ends_in_given(h, cfg, ls, at),
        !unlucky_turn(h, ls, at),
        // no connection, no Retry, no late copy, no stale token, no request to stop
        !begins_at(ls, at),
        at + 1 < h.len() ==> !(h[at + 1] is Sent),
        !remembered(h, ls, at),
        !(token_in(h, cfg, at) is Stale),
        !stopped(h, at),
        // however many are there, none showed its address or sent a Finished that TLS verified
        forall|j: int| #[trigger] alive(h, ls, at).contains(j) ==> !shown(h, cfg, ls[j], at),
    ensures
        !accounts_proved(h, cfg, ls),
{
    lemma_strangers_only(h, cfg, ls, at);
    lemma_not_met(h, cfg, ls, at);
    lemma_unbegun(h, cfg, ls, at);
}

#[verifier::spinoff_prover]
proof fn lemma_strangers_only(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        forall|j: int| #[trigger] alive(h, ls, at).contains(j) ==> !shown(h, cfg, ls[j], at),
    ensures
        !crowded(h, cfg, ls, at),
{
    hide(shown);
    let met = alive(h, ls, at).filter(|j: int| shown(h, cfg, ls[j], at));
    assert(met =~= Set::empty());
    assert(unfinished(h, ls, at).intersect(met) =~= Set::empty());
}

/// None of `client_met`'s arms.
#[verifier::spinoff_prover]
proof fn lemma_not_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        opens_conn(h, cfg, ls, at) && !ends_in_given(h, cfg, ls, at) && !unlucky_turn(h, ls, at),
        !begins_at(ls, at),
        at + 1 < h.len() ==> !(h[at + 1] is Sent),
        !remembered(h, ls, at),
        !(token_in(h, cfg, at) is Stale),
        !stopped(h, at),
        !crowded(h, cfg, ls, at),
    ensures
        !begun_ok(h, cfg, ls, at),
{
    reveal(begun_ok);
}

/// Such a sender: an Initial with no token, and TLS never verified its Finished. It may have refused its first message: a server full of the
/// connections that it closes for those has met no client.
pub proof fn lemma_one_initial_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int)
    requires
        token_in(h, cfg, born(l)) is NotOurs,
        forall|n: int| 0 <= n <= l.acts.len() ==> !(#[trigger] tls(h, cfg, l, l.acts.take(n))).1.contains(tls::flight::SpecTlsEvent::Complete),
    ensures
        !shown(h, cfg, l, at),
{
}

/// MM-165 (fixed): a server that tells its clients of no idle timeout, or of one longer than anyone waits, keeps a silent client for good.
pub proof fn lemma_never_idle_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, r: Res)
    requires
        cfg.params@.max_idle_timeout == 0 || cfg.params@.max_idle_timeout > 600_000,
    ensures
        !master(h, cfg, ls, r),
{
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

/// Each datagram of `h` is the first of its turn: it comes right after its turn's clock read and draw.
#[verifier::opaque]
pub open spec fn one_a_turn(h: Seq<Ev>) -> bool {
    forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> at >= 2 && h[at - 2] is Clock && h[at - 1] is Rand
}

proof fn lemma_tick_from(h: Seq<Ev>, c: int, at: int)
    requires
        0 <= c <= at < h.len(),
        h[c] is Clock,
    ensures
        c <= crate::master::tick_of(h, at) <= at,
    decreases at - c,
{
    if c < at && !(h[at] is Clock) {
        lemma_tick_from(h, c, at - 1);
    }
}

proof fn lemma_tick_under(h: Seq<Ev>, at: int)
    requires
        0 <= at,
    ensures
        crate::master::tick_of(h, at) <= at,
    decreases at,
{
    if at > 0 && !(h[at] is Clock) {
        lemma_tick_under(h, at - 1);
    }
}

/// And of a history with no connection at all.
pub proof fn lemma_turn_none(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        ls.len() == 0,
    ensures
        born_turns(h, cfg, ls),
{
    reveal(born_turns);
}

/// And where no datagram came after the one that any connection began with.
pub proof fn lemma_turn_last(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        forall|j: int, at: int| 0 <= j < ls.len() && born(#[trigger] ls[j]) < at < h.len() ==> !(#[trigger] h[at] is Recv),
    ensures
        born_turns(h, cfg, ls),
{
    reveal(born_turns);
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv implies born_turn_heard(h, cfg, ls, at) by {
        assert forall|j: int| 0 <= j < ls.len() implies !born_with(h, #[trigger] ls[j], at) by {
            if born(ls[j]) < at {
                assert(!(h[at] is Recv));
            }
        }
    }
}

/// So of such a history, in which every connection began with a datagram, `born_turns` asks nothing.
pub proof fn lemma_turn_each(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        one_a_turn(h),
        forall|j: int| 0 <= j < ls.len() ==> 0 <= born(#[trigger] ls[j]) < h.len() && h[born(ls[j])] is Recv,
    ensures
        born_turns(h, cfg, ls),
{
    reveal(born_turns);
    reveal(one_a_turn);
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv implies born_turn_heard(h, cfg, ls, at) by {
        assert forall|j: int| 0 <= j < ls.len() implies !born_with(h, #[trigger] ls[j], at) by {
            let x = born(ls[j]);
            if ls[j].acts.len() > 0 && x < at {
                assert(x < at - 2);
                lemma_tick_from(h, at - 2, at);
                lemma_tick_under(h, x);
            }
        }
    }
}

} // verus!
