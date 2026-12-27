//! Critic of `master::answered_ok` (docs/areas/cl-recv.md): the silent server it refuses, the excuse it leaves beside `received_ok`'s,
//! and what the good histories need of it.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::header::{rfc_header, SpecHeader};
#[cfg(verus_keep_ghost)]
use quic::stateless::{rfc_reset_dcid, rfc_version_negotiation};

verus! {

/// The datagram has a header of our version, or none.
#[verifier::opaque]
pub open spec fn version_ours(d: Seq<u8>) -> bool {
    !(rfc_header(d, LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { .. }))
}

pub proof fn lemma_version_ours(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        version_ours(ev_data(h[at])),
    ensures
        rfc_version_negotiation(ev_data(h[at])) is None,
        !names_none(h, cfg, ls, at),
{
    reveal(version_ours);
}

/// A datagram of our version that has a long header is owed neither answer.
pub proof fn lemma_no_answer(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        version_ours(ev_data(h[at])),
        rfc_reset_dcid(ev_data(h[at])) is None,
    ensures
        answered_ok(h, cfg, ls, at),
{
    lemma_version_ours(h, cfg, ls, at);
    reveal(answered_ok);
}

/// Nor is one for an ID that a connection there drew.
pub proof fn lemma_known_answer(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        version_ours(ev_data(h[at])),
        rfc_reset_dcid(ev_data(h[at])) matches Some(c) ==> exists|j: int| #![trigger ls[j]] alive(h, ls, at).contains(j) && issued_id(h, ls[j], c),
    ensures
        answered_ok(h, cfg, ls, at),
{
    lemma_version_ours(h, cfg, ls, at);
    reveal(answered_ok);
}

/// The answer given is enough.
pub proof fn lemma_version_answer(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        at + 1 < h.len(),
        h[at + 1] is Sent && ev_peer(h[at + 1]) == ev_peer(h[at]),
        rfc_version_negotiation(ev_data(h[at])) == Some(ev_data(h[at + 1])),
        rfc_reset_dcid(ev_data(h[at])) is None,
    ensures
        answered_ok(h, cfg, ls, at),
{
    reveal(answered_ok);
}

/// An ID that the endpoint retired, or never sent to, gives no excuse, whether or not the connection is over (RFC 9000 §10.3.1:
/// its token is not to be compared): every ID the token came with, at every connection there, we sent RETIRE_CONNECTION_ID for, or
/// none of our packets went to.
#[verifier::spinoff_prover]
pub proof fn lemma_retired_token_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        forall|j: int, m: int, i: int| #![trigger had_by(ls[j], at, m), frames_in(h, ls[j].acts.take(m))[i]]
            had_by(ls[j], at, m) && alive(h, ls, at).contains(j) && 0 <= i < frames_in(h, ls[j].acts.take(m)).len() ==> (frames_in(
            h,
            ls[j].acts.take(m),
        )[i].f matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. } ==> (reset_token == ev_data(h[at]).skip(ev_data(h[at]).len() - 16)
            ==> times_in(frames_out(h, ls[j].acts.take(m)), SpecFrame::RetireConnectionId(seq)) > 0 || forall|n: int, to: Addr|
            0 <= n < ls[j].acts.take(m).len() ==> !#[trigger] sent_with(h, ls[j].acts.take(m)[n], cid, to))),
    ensures
        !ends_in_given(h, cfg, ls, at),
{
    assert forall|j: int, m: int, to: Addr| #[trigger] had_by(ls[j], at, m) && alive(h, ls, at).contains(j) implies !#[trigger] is_reset_to(
        h, ls[j].acts.take(m), ev_data(h[at]), to) && !is_held_to(h, ls[j].acts.take(m), ev_data(h[at]), to) by {}
}

/// A token excuses nothing if the connection there whose client gave it could not take it (nothing was sent to its ID, or the ID is retired) and
/// was not over: it took in a packet of a datagram that came later.
#[verifier::spinoff_prover]
pub proof fn lemma_spent_token_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        forall|j: int, m: int| #[trigger] had_by(ls[j], at, m) && alive(h, ls, at).contains(j) ==> !reset_ok(h, ls[j].acts.take(m), at),
        forall|j: int| #![trigger ls[j]] alive(h, ls, at).contains(j) ==> exists|i: int| 0 <= i < ls[j].acts.len() && (#[trigger] ls[j].acts[i]) is Opened
            && !before(ls[j].acts[i], at),
    ensures
        !ends_in_given(h, cfg, ls, at),
{
    assert forall|j: int, m: int| #[trigger] had_by(ls[j], at, m) && alive(h, ls, at).contains(j) implies !was_over(h, cfg, ls[j], m, at) by {
        reveal(was_over);
        let i = choose|i: int| 0 <= i < ls[j].acts.len() && (#[trigger] ls[j].acts[i]) is Opened && !before(ls[j].acts[i], at);
        assert(m <= i);
        assert(crate::heard::is_rx(ls[j].acts[i]));
    }
}

/// With no connection there, nobody gave a token.
pub proof fn lemma_none_given(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        forall|j: int| 0 <= j < ls.len() ==> gone_by(#[trigger] ls[j], at) || at <= born(ls[j]),
    ensures
        !ends_in_given(h, cfg, ls, at),
{
}

/// A server that leaves an unsupported version without its answer, and has no connection to excuse it, whatever account it offers.
pub proof fn lemma_version_unanswered_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, v: Seq<u8>)
    requires
        0 <= at < h.len(),
        h[at] is Recv,
        rfc_version_negotiation(ev_data(h[at])) == Some(v),
        !ends_in_given(h, cfg, ls, at),
        at + 1 < h.len() ==> !(h[at + 1] is Sent) || ev_data(h[at + 1]) != v || ev_peer(h[at + 1]) != ev_peer(h[at]),
    ensures
        !accounts_proved(h, cfg, ls),
{
    reveal(answered_ok);
}

/// Nor may it leave a packet for a connection ID that is nobody's without a Stateless Reset.
pub proof fn lemma_reset_unanswered_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, c: Seq<u8>)
    requires
        0 <= at < h.len(),
        h[at] is Recv,
        rfc_reset_dcid(ev_data(h[at])) == Some(c),
        forall|j: int| 0 <= j < ls.len() ==> gone_by(#[trigger] ls[j], at) || at <= born(ls[j]),
        at + 1 < h.len() ==> !(h[at + 1] is Sent),
    ensures
        !accounts_proved(h, cfg, ls),
{
    lemma_none_given(h, cfg, ls, at);
    reveal(answered_ok);
}

} // verus!
