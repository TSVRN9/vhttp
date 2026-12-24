//! What `master::sent_for` refuses (docs/areas/cl-lift.md): a datagram sent without a cause, and a Retry or a Stateless Reset for a
//! connection ID that a connection there gave its client. And what it must not refuse: once the state of a connection is gone, in the
//! same turn too, its IDs name nothing (docs/rca/2026-12-24-state-gone-in-turn.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::header::rfc_header;
use quic::header::SpecHeader;
#[cfg(verus_keep_ghost)]
use quic::stateless::{rfc_reset_dcid, rfc_version_negotiation};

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

/// So is a Retry to an ID that is a connection's first, while that still names it.
pub proof fn lemma_retry_to_first_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int)
    requires
        0 <= at < h.len(),
        h[at] is Sent,
        !sent_by_life(ls, at),
        !versions_told(h, at),
        !reset_answers(h, cfg, at),
        0 <= j < ls.len(),
        names_first(h, cfg, ls[j], at - 1, dcid_retried(h, at)),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!retry_first(h, cfg, ls, at));
}

/// Two living connections that began with one ID, neither past its Initial keys, are refused: an Initial to it would have two owners. An
/// account that leaves out the Handshake packets which ended that is refused too.
pub proof fn lemma_first_shared_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, k: int)
    requires
        0 <= j < k < ls.len(),
        !(ls[j].acts.last() is Gone) && !(ls[k].acts.last() is Gone),
        ls[j].odcid == ls[k].odcid,
        forall|i: int| 0 <= i < ls[j].acts.len() ==> !((#[trigger] ls[j].acts[i]) matches Act::Opened { p, .. } && p.kind is Handshake),
        forall|i: int| 0 <= i < ls[k].acts.len() ==> !((#[trigger] ls[k].acts[i]) matches Act::Opened { p, .. } && p.kind is Handshake),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let c = ls[j].odcid;
    assert(in_use(h, cfg, ls[j], ls[j].acts, c));
    assert(in_use(h, cfg, ls[k], ls[k].acts, c));
    assert(!ids_apart(h, cfg, ls[j], ls[k]));
}

/// With `retry_first`, `sent_for` says all that `retry_ok` does: a Retry is only for an ID that names no connection.
proof fn lemma_retry_whole(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        sent_for(h, cfg, ls, at),
        retry_first(h, cfg, ls, at),
    ensures
        sent_by_life(ls, at) || versions_told(h, at) || retry_ok(h, cfg, ls, at) || stateless_reset(h, cfg, ls, at),
{
}

/// A connection whose state is gone has no name and is not alive, though it went in this very turn.
proof fn lemma_gone_names_nothing(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int, c: Seq<u8>)
    requires
        0 <= j < ls.len(),
        gone_by(ls[j], at),
    ensures
        !names(h, cfg, ls[j], at, c),
        !alive(h, ls, at).contains(j),
{
}

/// One whose state goes only after the datagram came is alive when it comes.
proof fn lemma_gone_later_is_alive(h: Seq<Ev>, ls: Seq<Life>, at: int, j: int, g: int)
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

/// The clause owes a Stateless Reset for a connection that ended in this very turn: a server that says nothing is refused.
pub proof fn lemma_dead_unreset_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        0 <= at < h.len() && h[at] is Recv,
        rfc_reset_dcid(ev_data(h[at])) is Some,
        forall|j: int| 0 <= j < ls.len() ==> gone_by(#[trigger] ls[j], at),
        at + 1 < h.len() ==> !(h[at + 1] is Sent),
        forall|r: int| tick_of(h, at) < r < at ==> !#[trigger] unlucky(h, ls, r),
    ensures
        !received_ok(h, cfg, ls, at),
{
    let c = rfc_reset_dcid(ev_data(h[at]))->Some_0;
    assert forall|j: int| #![trigger ls[j]] alive(h, ls, at).contains(j) implies !ours(h, ls[j], acts_before(ls[j], at), c) && !issued_id(h, ls[j], c) by {
        lemma_gone_names_nothing(h, cfg, ls, at, j, c);
    }
}

/// The clause owes Version Negotiation (RFC 9000 §6.1) for every ID that names no connection, one that a living connection drew but whose
/// client retired it, or was not told of it yet, included: a server that says nothing is refused.
pub proof fn lemma_version_untold_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, dcid: Seq<u8>)
    requires
        0 <= at < h.len() && h[at] is Recv,
        rfc_header(ev_data(h[at]), quic::cid::LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { dcid: c, .. }) && c == dcid,
        rfc_version_negotiation(ev_data(h[at])) is Some,
        forall|j: int| 0 <= j < ls.len() ==> !names(h, cfg, #[trigger] ls[j], at, dcid),
        at + 1 < h.len() ==> !(h[at + 1] is Sent),
        forall|r: int| tick_of(h, at) < r < at ==> !#[trigger] unlucky(h, ls, r),
    ensures
        !received_ok(h, cfg, ls, at),
{
    assert(names_none(h, cfg, ls, at));
}

/// A Stateless Reset for an ID given by a connection whose state goes only after the datagram is refused.
pub proof fn lemma_reset_to_living_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int, g: int)
    requires
        0 <= j < ls.len(),
        born(ls[j]) < at - 1 < g,
        ls[j].acts.last() == (Act::Gone { at: g }),
        issued_to(h, acts_before(ls[j], at - 1), rfc_reset_dcid(ev_data(h[at - 1]))->Some_0),
    ensures
        !stateless_reset(h, cfg, ls, at),
{
    lemma_gone_later_is_alive(h, ls, at - 1, j, g);
}

/// So a datagram that only a Retry can explain, and that is no lawful one, is refused by the whole theorem.
pub proof fn lemma_retry_unlawful_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        0 <= at < h.len(),
        h[at] is Sent,
        !sent_by_life(ls, at),
        !versions_told(h, at),
        !retry_ok(h, cfg, ls, at),
        !stateless_reset(h, cfg, ls, at),
    ensures
        !accounts(h, cfg, ls),
{
    if accounts(h, cfg, ls) {
        lemma_retry_whole(h, cfg, ls, at);
    }
}

/// A life that gave one connection ID under two numbers is refused (`tokens_ok`).
pub proof fn lemma_id_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: u64, n: u64, c: Seq<u8>)
    requires
        0 <= j < ls.len(),
        id_given(h, ls[j], m, c) && id_given(h, ls[j], n, c),
        m != n,
    ensures
        !accounts(h, cfg, ls),
{
    assert(!tokens_ok(h, cfg, ls[j]));
    assert(!life_ok(h, cfg, ls[j]));
}

/// And one whose token for an ID is not the static key's.
pub proof fn lemma_other_token_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, c: Seq<u8>, x: Seq<u8>)
    requires
        0 <= j < ls.len(),
        token_given(h, ls[j], c, x),
        x != quic::stateless::rfc_reset_token(cfg.reset_key, c),
    ensures
        !accounts(h, cfg, ls),
{
    assert(!tokens_ok(h, cfg, ls[j]));
    assert(!life_ok(h, cfg, ls[j]));
}

} // verus!
