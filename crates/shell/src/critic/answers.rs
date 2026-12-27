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

/// `answered_ok` excuses whatever `received_ok` does by a token.
pub proof fn lemma_token_is_given(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        ends_in_token(h, ls, at),
    ensures
        ends_in_given(h, cfg, ls, at),
{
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

/// An ID that nothing was sent to excuses nothing, its connection over or not (RFC 9000 §10.3.1: MUST NOT check for it).
#[verifier::spinoff_prover]
pub proof fn lemma_unused_token_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        forall|j: int, m: int, i: int, n: int| #![trigger had_by(ls[j], at, m), frames_in(h, ls[j].acts.take(m))[i], ls[j].acts[n]]
            had_by(ls[j], at, m) && alive(h, ls, at).contains(j) && 0 <= n < m && 0 <= i < frames_in(h, ls[j].acts.take(m)).len() ==> (
            (frames_in(h, ls[j].acts.take(m))[i].f matches SpecFrame::NewConnectionId { reset_token, .. } && reset_token == ev_data(h[at]).skip(
                ev_data(h[at]).len() - 16,
            )) ==> !(ls[j].acts[n] matches Act::Sent { ps, .. } && ps.len() > 0 && ps[0].dcid == frames_in(
                h,
                ls[j].acts.take(m),
            )[i].f->NewConnectionId_cid)),
    ensures
        !ends_in_given(h, cfg, ls, at),
{
    let d = ev_data(h[at]);
    assert forall|j: int, m: int| #[trigger] had_by(ls[j], at, m) && alive(h, ls, at).contains(j) implies !reset_ok(h, ls[j].acts.take(m), at)
        && !token_sent_by(h, ls[j].acts.take(m), d) by {
        let a = ls[j].acts.take(m);
        assert forall|i: int, n: int, to: Addr, cid: Seq<u8>| 0 <= i < frames_in(h, a).len() && 0 <= n < a.len() && #[trigger] sent_with(h, a[n], cid, to)
            implies !((#[trigger] frames_in(h, a)[i]).f matches SpecFrame::NewConnectionId { cid: c, reset_token, .. } && c == cid
            && reset_token == d.skip(d.len() - 16)) by {
            assert(a[n] == ls[j].acts[n]);
        }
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
