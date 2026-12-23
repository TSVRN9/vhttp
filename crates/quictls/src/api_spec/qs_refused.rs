//! RFC 9001 §4.1.3's refusal of late CRYPTO data, over what crossed the wire (docs/design/rfcq-verus.md, C8): the rule
//! takes the CRYPTO offsets received, so it cannot read the server's own `init_end`. `lemma_superseded_rfc` ties
//! `allowed_qs_superseded_err` to it, and `qs_ensures_tls_step` states it of the close, through to
//! `QuicServerApi::receive`.
use vstd::prelude::*;

#[allow(unused_imports)]
use super::qs_view::SpecQuicServer;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use tls::flight::Level;

verus! {

/// One encryption level's CRYPTO stream as received: the offsets that arrived before TLS moved to a higher level (`None`
/// while it has not), and those that have arrived by now.
pub struct RfcCryptoTrace {
    pub before: Option<spec_fn(nat) -> bool>,
    pub now: spec_fn(nat) -> bool,
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# *  If the packet is from a previously installed encryption level, it
//# MUST NOT contain data that extends past the end of previously
//# received data in that flow.
// scope: When an endpoint receives a QUIC packet containing a CRYPTO frame from the network: both sets of offsets are those of CRYPTO frames received.
/// The level is a previously installed one, and data arrived past the end of all it had received when TLS left it.
pub open spec fn rfc_crypto_late(t: RfcCryptoTrace) -> bool {
    t.before matches Some(before) && exists|p: nat| #[trigger] (t.now)(p) && forall|q: nat| #[trigger] before(q) ==> q < p
}

/// The Initial level's CRYPTO stream at server `s`: `init_rx` is the connection when TLS left Initial.
pub open spec fn initial_trace(s: SpecQuicServer) -> RfcCryptoTrace {
    RfcCryptoTrace {
        before: if s.v_level_spec() is Initial {
            None
        } else {
            Some(|p: nat| s.init_rx.v_crypto_received(PacketKind::Initial, p))
        },
        now: |p: nat| s.v_conn_spec().v_crypto_received(PacketKind::Initial, p),
    }
}

/// The offsets of `n` bytes received in order.
spec fn first(n: nat) -> spec_fn(nat) -> bool {
    |p: nat| p < n
}

/// Non-vacuity: with offsets 0 to 3 received before TLS moved on, the same four again are no reason to close and offset 4
/// is one; no data is late at a level TLS has not left.
proof fn lemma_rfc_crypto_late_rejects()
    ensures
        !rfc_crypto_late(RfcCryptoTrace { before: Some(first(4)), now: first(4) }),
        rfc_crypto_late(RfcCryptoTrace { before: Some(first(4)), now: first(5) }),
        !rfc_crypto_late(RfcCryptoTrace { before: None, now: first(4) }),
{
    let four = first(4);
    let five = first(5);
    let same = RfcCryptoTrace { before: Some(four), now: four };
    if rfc_crypto_late(same) {
        let before = same.before->0;
        let p = choose|p: nat| #[trigger] (same.now)(p) && forall|q: nat| #[trigger] before(q) ==> q < p;
        assert(before(p));
    }
    let more = RfcCryptoTrace { before: Some(four), now: five };
    let before = more.before->0;
    assert((more.now)(4));
    assert forall|q: nat| #[trigger] before(q) implies q < 4 by {
        assert(four(q));
    }
}

} // verus!
