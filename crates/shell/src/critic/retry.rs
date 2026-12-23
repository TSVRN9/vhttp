//! What the statement says of Retry and its tokens (docs/areas, mastercheck): RFC 9000 §8.1.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::io::{OPEN_LEN, RAND_POOL};
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{is_token, retry_token, token_check, Token};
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
// scope: For this design to work: our Retry tokens are checked by their seal alone, so its key is the design.
/// MM-92 (fixed): the key of the Retry tokens is 32 zero bytes, which the random source did not draw before the first clock read.
pub proof fn lemma_known_key_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, r: Res)
    requires
        cfg.retry_key == plain_key(),
        forall|q: int| 0 <= q < h.len() && tick_of(h, q) == 0 ==> ((#[trigger] h[q]) matches Ev::Rand { bytes } ==> bytes.len() < RAND_POOL || bytes.subrange(
            OPEN_LEN + 16,
            OPEN_LEN + 48,
        ) != plain_key()),
    ensures
        !master(h, cfg, ls, r),
{
    assert(!key_drawn(h, cfg));
}

/// What was wrong with it: with that key a client makes its own token, which is one of ours.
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
    reveal_with_fuel(since_drop, 2);
}

/// The findings of this file, for `account::lemma_account_findings`: about the datagram `h[at]`.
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
}

} // verus!
