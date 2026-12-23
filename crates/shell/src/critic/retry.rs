//! What the statement says of Retry and its tokens (docs/areas, mastercheck): RFC 9000 §8.1.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, is_token, retry_stamp, retry_token, retry_ttl_us, rfc_retry_packet, token_check, Token};
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_version_negotiation;

verus! {

/// A key anyone can guess: 32 zero bytes.
pub open spec fn plain_key() -> Seq<u8> {
    Seq::new(32, |i: int| 0u8)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.4
//# For this design to work,
//# the token MUST be covered by integrity protection against
//# modification or falsification by clients.
/// MM-92: `h[at]` is a Retry whose token is made with a key of zeros. The statement takes it: it never says where `cfg.retry_key` comes
/// from. (`Server::boot` ensures that it was drawn; a reader of `master` does not see that.)
pub proof fn lemma_known_key_retry(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, dcid: Seq<u8>, scid: Seq<u8>, tok: Seq<u8>, c: Seq<u8>)
    requires
        cfg.retry_key == plain_key(),
        0 < at < h.len() && h[at - 1] is Recv && ev_peer(h[at]) == ev_peer(h[at - 1]),
        ev_data(h[at]).len() <= ev_data(h[at - 1]).len(),
        ev_data(h[at - 1]).len() >= MIN_INITIAL_DATAGRAM,
        token_in(h, cfg, at - 1) is NotOurs,
        initial_of(ev_data(h[at - 1])) == Some((dcid, scid, tok)),
        forall|j: int| 0 <= j < ls.len() ==> !names(h, cfg, #[trigger] ls[j], at - 1, dcid),
        was_drawn(h, at, Use::Id, c) && c != dcid,
        ev_data(h[at]) == rfc_retry_packet(
            scid,
            c,
            retry_token(plain_key(), (retry_stamp(ev_now(h[at])) + retry_ttl_us()) as u64, ev_peer(h[at - 1]).b@, dcid),
            dcid,
        ),
    ensures
        sent_for(h, cfg, ls, at),
{
    assert(retry_ok(h, cfg, ls, at));
}

/// MM-92: and with that key a client makes its own token, which is one of ours.
pub proof fn lemma_forged_token(addr: Seq<u8>, now: u64, e: u64, o: Seq<u8>)
    requires
        o.len() <= 20 && addr.len() <= 32,
    ensures
        !(token_check(plain_key(), retry_token(plain_key(), e, addr, o), addr, now) is NotOurs),
{
    assert(is_token(plain_key(), retry_token(plain_key(), e, addr, o), e, addr, o));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.2
//# Instead, the
//# server SHOULD immediately close (Section 10.2) the connection with an
//# INVALID_TOKEN error.
/// MM-91, too strict: no connection may end with INVALID_TOKEN, whatever token the client's Initial carries. (Before its ClientHello is
/// read, when the RFC has the server do it.)
pub proof fn lemma_invalid_token_refused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Refused),
        tls(h, cfg, l, a).2 is None,
        peer_params(tls(h, cfg, l, a).1) is None,
    ensures
        !close_ok(h, cfg, l, a, PacketKind::Initial, false, INVALID_TOKEN),
{
    assert forall|n: int| !#[trigger] act_broken(h, cfg, a, n, INVALID_TOKEN) by {
        lemma_no_such_code(h, cfg, a, n);
    }
}

/// No frame breaks a rule with that code.
proof fn lemma_no_such_code(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, n: int)
    ensures
        !act_broken(h, cfg, a, n, INVALID_TOKEN),
{
}

/// MM-91, the other way: the client that comes with an expired token hears nothing, and that is all that is asked. `received_ok` holds of
/// its datagram once the connections there are have what is theirs of it.
pub proof fn lemma_stale_token_unanswered(h: Seq<Ev>, cfg: SpecConfig, at: int)
    requires
        token_in(h, cfg, at) is Stale,
        rfc_version_negotiation(ev_data(h[at])) is None,
    ensures
        received_ok(h, cfg, Seq::empty(), at),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# Additionally, an endpoint MAY consider the peer address validated if
//# the peer uses a connection ID chosen by the endpoint and the
//# connection ID contains at least 64 bits of entropy.
/// MM-93, too strict: the client comes back with the Retry's token and the ID it gave, and its address is not validated; the limit of three
/// times what came stays, until a Handshake packet.
pub proof fn lemma_token_validates_nothing(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() == 1,
        token_in(h, cfg, born(l)) is Valid,
        a[0] matches Act::Opened { at, p, .. } && at == born(l) && p.kind is Initial,
    ensures
        !validated(h, a, ev_peer(h[born(l)])),
{
    reveal_with_fuel(frames_out, 2);
}

/// The findings of this file, for `account::lemma_account_findings`: about the datagram `h[at]`, and `h[at - 1]` before it.
pub proof fn lemma_retry_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, c: Seq<u8>, e: u64)
{
    if (forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Refused)) && tls(h, cfg, l, a).2 is None && peer_params(tls(h, cfg, l, a).1) is None {
        lemma_invalid_token_refused(h, cfg, l, a);
    }
    if token_in(h, cfg, at) is Stale && rfc_version_negotiation(ev_data(h[at])) is None {
        lemma_stale_token_unanswered(h, cfg, at);
    }
    if a.len() == 1 && token_in(h, cfg, born(l)) is Valid && (a[0] matches Act::Opened { at: b, p, .. } && b == born(l) && p.kind is Initial) {
        lemma_token_validates_nothing(h, cfg, l, a);
    }
    if c.len() <= 20 {
        lemma_forged_token(Seq::new(18, |i: int| 0u8), e, e, c);
    }
    if initial_of(ev_data(h[at - 1])) is Some {
        let (dcid, scid, tok) = initial_of(ev_data(h[at - 1]))->Some_0;
        let t = retry_token(plain_key(), (retry_stamp(ev_now(h[at])) + retry_ttl_us()) as u64, ev_peer(h[at - 1]).b@, dcid);
        if cfg.retry_key == plain_key() && 0 < at < h.len() && h[at - 1] is Recv && ev_peer(h[at]) == ev_peer(h[at - 1]) && ev_data(h[at]).len()
            <= ev_data(h[at - 1]).len() && ev_data(h[at - 1]).len() >= MIN_INITIAL_DATAGRAM && token_in(h, cfg, at - 1) is NotOurs
            && was_drawn(h, at, Use::Id, c) && c != dcid && ev_data(h[at]) == rfc_retry_packet(scid, c, t, dcid) {
            lemma_known_key_retry(h, cfg, Seq::empty(), at, dcid, scid, tok, c);
        }
    }
}

} // verus!
