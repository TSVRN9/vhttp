//! What the datagram glue (`h3s_rx.rs`, `h3s_kp.rs`) shares: which receive keys a datagram is opened with. The 1-RTT
//! keys are masked until the handshake completes (RFC 9001 §5.7); a refeed then opens with them alone.
use vstd::prelude::*;

use crate::aead::*;

verus! {

/// The receive keys `open_datagram` gets: no 1-RTT keys before the handshake completes.
pub open spec fn rx_keys(keys: Seq<Option<SpecKeyPair>>, complete: bool) -> Seq<Option<SpecKeyPair>> {
    if complete {
        keys
    } else {
        keys.update(2, None)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.7
//# Endpoints in either role MUST NOT decrypt 1-RTT packets from
//# their peer prior to completing the handshake.
/// `keys` with the 1-RTT slot emptied unless `complete`, whatever keys the caller holds. Pointers: no key is copied.
pub(crate) fn gate_keys<'a>(keys: &[Option<&'a KeyPair>; 3], complete: bool) -> (r: [Option<&'a KeyPair>; 3])
    ensures
        r.deep_view() == rx_keys(keys.deep_view(), complete),
{
    let r = if complete {
        [keys[0], keys[1], keys[2]]
    } else {
        [keys[0], keys[1], None]
    };
    assert(r.deep_view() =~= rx_keys(keys.deep_view(), complete));
    r
}

/// The 1-RTT keys alone, lent: what a refeed opens with.
pub(crate) fn one_rtt_only(keys: &[Option<KeyPair>; 3]) -> (k1: [Option<&KeyPair>; 3])
    ensures
        k1.deep_view() =~= seq![None, None, keys.deep_view()[2]],
{
    let k1 = [None, None, keys[2].as_ref()];
    proof {
        assert(k1.deep_view() =~= seq![None, None, keys.deep_view()[2]]);
    }
    k1
}

} // verus!
