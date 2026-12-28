//! What `master::sent_for` refuses (docs/areas/cl-lift.md): a datagram sent without a cause, and a Retry or a Stateless Reset for a
//! connection ID that a connection there gave its client. And what it must not refuse: once the state of a connection is gone, in the
//! same turn too, its IDs name nothing (docs/rca/2026-12-24-state-gone-in-turn.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, lv, retry_head, retry_key, retry_nonce, rfc_retry_packet};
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
        !close_made(h, cfg, ls, at),
        !reset_answers(h, cfg, at),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!sent_for(h, cfg, ls, at));
}

/// So is a refusing close without a reason: no token of ours gone stale, no stop asked, and room (MM-91's near case: a
/// server that turns away whom it likes).
pub proof fn lemma_close_without_reason_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        0 <= at < h.len(),
        h[at] is Sent,
        !sent_by_life(ls, at),
        !versions_told(h, at),
        !retry_made(h, cfg, at),
        !reset_answers(h, cfg, at),
        !(token_in(h, cfg, at - 1) is Stale),
        !stopped(h, at - 1),
        !crowded(h, cfg, ls, at - 1),
    ensures
        !accounts_proved(h, cfg, ls),
{
    reveal(close_made);
    lemma_uncaused_rejects(h, cfg, ls, at);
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
        !close_made(h, cfg, ls, at),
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

/// MM-96 (fixed): a server answers one datagram with a Stateless Reset, and gives the draw it took the bits from to TLS as well: the
/// ServerHello's random is then in the reset, on another path, for anyone who watches both.
pub proof fn lemma_reset_shows_a_tls_draw_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, q: int, j: int, i: int)
    requires
        0 <= at < h.len(),
        h[at] is Sent,
        !sent_by_life(ls, at),
        reset_drew(h, cfg, at, q),
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Tls { rand, .. } && rand == q,
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(ls[j].acts[i] is Tls);
}

/// MM-98 (fixed): a Retry gives its client an ID of an earlier draw: one that another Retry gave, or a connection. Two clients then come
/// back to one ID, and the second is taken for the first.
pub proof fn lemma_retry_of_an_old_draw_rejects(h: Seq<Ev>, cfg: SpecConfig, at: int, c: Seq<u8>, t: Seq<u8>)
    requires
        ev_data(h[at]) == rfc_retry_packet(initial_of(ev_data(h[at - 1]))->Some_0.1, c, t, dcid_retried(h, at)),
        c.len() == 8,
        !drawn_now(h, at, Use::Id, c),
    ensures
        !retry_made(h, cfg, at),
{
    let (dcid, scid, _) = initial_of(ev_data(h[at - 1]))->Some_0;
    assert forall|d: Seq<u8>, u: Seq<u8>| d.len() == 8 && ev_data(h[at]) == #[trigger] rfc_retry_packet(scid, d, u, dcid) implies d == c by {
        lemma_retry_gives(scid, c, t, d, u, dcid);
    }
}

/// The connection ID that a Retry gives, by its place in the packet, whatever tag comes after the head.
#[verifier::spinoff_prover]
proof fn lemma_retry_place(scid: Seq<u8>, c: Seq<u8>, t: Seq<u8>, tag: Seq<u8>)
    ensures
        (retry_head(scid, c, t) + tag).subrange(7 + scid.len() as int, 7 + scid.len() as int + c.len()) == c,
{
    let n = 7 + scid.len() as int;
    assert((retry_head(scid, c, t) + tag).subrange(n, n + c.len()) =~= c);
}

/// A Retry packet gives one connection ID.
#[verifier::spinoff_prover]
proof fn lemma_retry_gives(scid: Seq<u8>, c: Seq<u8>, t: Seq<u8>, d: Seq<u8>, u: Seq<u8>, od: Seq<u8>)
    requires
        c.len() == d.len(),
        rfc_retry_packet(scid, c, t, od) == rfc_retry_packet(scid, d, u, od),
    ensures
        c == d,
{
    hide(retry_head);
    hide(crypto::gcm::spec_gcm_seal);
    let (p, q) = (retry_head(scid, c, t), retry_head(scid, d, u));
    lemma_retry_place(scid, c, t, crypto::gcm::spec_gcm_seal(retry_key(), retry_nonce(), lv(od) + p, Seq::empty()));
    lemma_retry_place(scid, d, u, crypto::gcm::spec_gcm_seal(retry_key(), retry_nonce(), lv(od) + q, Seq::empty()));
}

/// Or one that names a connection there: the client's next Initial would be that one's, which drops it.
pub proof fn lemma_retry_names_another_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int, c: Seq<u8>, t: Seq<u8>)
    requires
        0 <= at < h.len(),
        h[at] is Sent,
        !sent_by_life(ls, at),
        !versions_told(h, at),
        !reset_answers(h, cfg, at),
        ev_data(h[at]) == rfc_retry_packet(initial_of(ev_data(h[at - 1]))->Some_0.1, c, t, dcid_retried(h, at)),
        0 <= j < ls.len(),
        c.len() <= 20,
        names(h, cfg, ls[j], at - 1, c),
    ensures
        !accounts_proved(h, cfg, ls),
{
    reveal(close_made);
    lemma_retry_no_close(h, cfg, at, initial_of(ev_data(h[at - 1]))->Some_0.1, c, t, dcid_retried(h, at));
    assert(!retry_first(h, cfg, ls, at));
}

/// MM-121 (O8): two clients' Initials come in one turn, and both Retries give one ID. The client that comes back second is taken for the
/// first.
pub proof fn lemma_retries_of_one_id_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, b: int, c: Seq<u8>)
    requires
        0 < b < at < h.len(),
        h[at] is Sent && h[b] is Sent,
        tick_of(h, b) == tick_of(h, at),
        !sent_by_life(ls, at) && !sent_by_life(ls, b),
        !versions_told(h, at),
        !reset_answers(h, cfg, at),
        retry_gives(h, at, c) && retry_gives(h, b, c),
    ensures
        !accounts(h, cfg, ls),
{
    reveal(retry_once);
    reveal(close_made);
    let (dcid, scid, _) = initial_of(ev_data(h[at - 1]))->Some_0;
    let t = choose|t: Seq<u8>| ev_data(h[at]) == #[trigger] rfc_retry_packet(scid, c, t, dcid);
    lemma_retry_no_close(h, cfg, at, scid, c, t, dcid);
    assert(!retry_first(h, cfg, ls, at));
}

/// The same with a connection that begins in the turn of the Retry: its ID is the one the Retry gave another client.
pub proof fn lemma_retry_to_a_new_ones_id_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int, c: Seq<u8>)
    requires
        0 <= at < h.len(),
        h[at] is Sent,
        0 <= j < ls.len(),
        tick_of(h, born(ls[j])) == tick_of(h, at),
        !sent_by_life(ls, at) && !versions_told(h, at) && !reset_answers(h, cfg, at),
        retry_gives(h, at, c) && issued_id(h, ls[j], c),
    ensures
        !accounts(h, cfg, ls),
{
    reveal(retry_once);
    reveal(close_made);
    let (dcid, scid, _) = initial_of(ev_data(h[at - 1]))->Some_0;
    let t = choose|t: Seq<u8>| ev_data(h[at]) == #[trigger] rfc_retry_packet(scid, c, t, dcid);
    lemma_retry_no_close(h, cfg, at, scid, c, t, dcid);
    assert(!retry_first(h, cfg, ls, at));
}

/// With `retry_first`, `sent_for` says all that `retry_ok` does: a Retry is only for an ID that names no connection.
proof fn lemma_retry_whole(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        sent_for(h, cfg, ls, at),
        retry_first(h, cfg, ls, at),
    ensures
        sent_by_life(ls, at) || versions_told(h, at) || retry_ok(h, cfg, ls, at) || close_made(h, cfg, ls, at) || stateless_reset(h, cfg, ls, at),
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
#[verifier::spinoff_prover]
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
        !ends_in_given(h, cfg, ls, at),
        forall|j: int| 0 <= j < ls.len() ==> !names(h, cfg, #[trigger] ls[j], at, dcid),
        at + 1 < h.len() ==> !(h[at + 1] is Sent),
        forall|r: int| tick_of(h, at) < r < at ==> !#[trigger] unlucky(h, ls, r),
    ensures
        !received_ok(h, cfg, ls, at),
{
    assert(names_none(h, cfg, ls, at));
}

/// MM-135 (fixed), which was too strict: a datagram that names no connection and ends in a token the client of connection `j` gave it for an
/// ID in use is a Stateless Reset (§10.3), and it is lawful that nothing answers it, whatever its header.
pub proof fn lemma_reset_reply_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int, m: int)
    requires
        alive(h, ls, at).contains(j),
        had_by(ls[j], at, m),
        reset_ok(h, ls[j].acts.take(m), at),
        forall|i: int| 0 <= i < ls.len() ==> until_tick(#[trigger] ls[i], tick_of(h, at)) is None && born(ls[i]) != at,
    ensures
        received_ok(h, cfg, ls, at),
{
    assert(ends_in_token(h, ls, at));
}

/// The other way: the last bytes excuse nothing unless a connection there was given them as a token. A client's Initial that opens is
/// passed over by a server with room, its token none of an ended connection's or of an ID that was retired.
#[verifier::spinoff_prover]
pub proof fn lemma_other_tail_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        opens_conn(h, cfg, ls, at),
        forall|j: int, m: int| #[trigger] had_by(ls[j], at, m) && alive(h, ls, at).contains(j) ==> !reset_ok(h, ls[j].acts.take(m), at) && !held_to(
            h,
            ls[j].acts.take(m),
            ev_data(h[at]),
        ),
        forall|j: int| 0 <= j < ls.len() ==> born(#[trigger] ls[j]) != at,
        at + 1 < h.len() ==> !(h[at + 1] is Sent),
        !stopped(h, at),
        // nor is it a late one of a client's that is there (`remembered`)
        !remembered(h, ls, at),
        !(token_in(h, cfg, at) is Stale),
        alive(h, ls, at).len() < quic::route::MAX_CONNS,
        unfinished(h, ls, at).len() < RETRY_THRESHOLD,
        forall|r: int| tick_of(h, at) < r < at ==> !#[trigger] unlucky(h, ls, r),
    ensures
        !received_ok(h, cfg, ls, at),
{
    assert(!ends_in_given(h, cfg, ls, at));
}

/// MM-136 (fixed), which was too strict: an Initial to an ID that connection `j` drew, which its client was not told of yet, opens no other
/// connection.
pub proof fn lemma_drawn_id_free_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int, c: Seq<u8>)
    requires
        dcid_of(ev_data(h[at])) == Some(c),
        alive(h, ls, at).contains(j),
        issued_id(h, ls[j], c),
    ensures
        !opens_conn(h, cfg, ls, at),
{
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
        !close_made(h, cfg, ls, at),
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
        !accounts_proved(h, cfg, ls),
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
        !accounts_proved(h, cfg, ls),
{
    assert(!tokens_ok(h, cfg, ls[j]));
    assert(!life_ok(h, cfg, ls[j]));
}

} // verus!
