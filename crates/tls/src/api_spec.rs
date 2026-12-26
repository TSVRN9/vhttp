//! The scaffold's spec layer for tls (SC-3, design §9.5, §9.10): the handshake's view `SpecTls` and `TlsApi`'s step
//! relation `tls_step`, which is `ServerHandshake::on_crypto`'s ensures (server.rs) over the view, and the wire
//! record. Spec only: no exec fn lives here. P7's `allowed_tls_err` lives in api.rs,
//! not here: today's `on_crypto` signals errors by the alert code `spec_on_crypto` returns.
use vstd::prelude::*;

/// The bytes a call may ask of the allocator.
pub mod mem_ask;

use crate::config::SpecCertChain;
use crate::flight::{Level, SpecTlsEvent};
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::handshake::*;
#[allow(unused_imports)]
use crate::rfc8446::*;
#[allow(unused_imports)]
use crate::server::*;

verus! {

/// The handshake's view: its state (phase, buffers, transcript, ClientHello, client verify data, error), the
/// configuration's certificate chains and our transport parameters, fixed for the handshake's life; and the record of
/// what crossed its boundary, of which `rfc8446_server` holds (`TlsApi::lemma_wf`).
pub struct SpecTls {
    pub hs: SpecServerHs,
    pub cfg: Seq<SpecCertChain>,
    pub tp: Seq<u8>,
    pub wire: SpecHsWire,
}

/// The state against the record: the phase is the record's outcome, and the readers hold what came after a level's last
/// message, so a level left with an empty reader was read whole (`rfc_levels_read`).
pub open spec fn tls_left_ok(v: SpecTls) -> bool {
    &&& v.hs.phase is Failed <==> v.wire.out is Alert
    &&& v.hs.phase is Complete <==> v.wire.out is Done
    &&& !(v.hs.phase is Failed) ==> (v.wire.hs is Some <==> v.hs.phase is WaitFinished || v.hs.phase is Complete)
    // the secrets came with a flight
    &&& !(v.hs.phase is Failed) && v.wire.hs is Some ==> v.wire.tx_h.len() > 0
    &&& !(v.hs.phase is Failed) && v.wire.hs is Some ==> v.hs.initial.len() + rfc_hellos_len(v.wire.rx_i) == v.wire.rx_i.len()
    &&& v.wire.out is Done ==> (rfc_next_message(v.wire.rx_h, HT_FINISHED) matches Ok(Some(n)) && v.hs.handshake.len() + n
        == v.wire.rx_h.len())
}

/// The view after `data` is fed at `level`, with `rand` drawn: `spec_on_crypto`'s state, and the record with this call.
pub open spec fn tls_next(v: SpecTls, level: Level, data: Seq<u8>, rand: Seq<u8>) -> SpecTls {
    let (s2, r) = spec_on_crypto(v.cfg, v.tp, v.hs, level, data, rand);
    SpecTls { hs: s2, wire: wire_step(v.wire, level, data, rand, r), ..v }
}

/// `on_crypto(level, data, rand, ev)`: `ev0` is the events vector before, `ev1` after, `r` the result. Exact: the
/// configuration and parameters are kept, and the new state, the events and the alert are `spec_on_crypto`'s.
pub open spec fn tls_step(
    old: SpecTls,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
    new: SpecTls,
    ev0: Seq<SpecTlsEvent>,
    ev1: Seq<SpecTlsEvent>,
    r: Result<(), u64>,
) -> bool {
    &&& new == tls_next(old, level, data, rand)
    &&& match spec_on_crypto(old.cfg, old.tp, old.hs, level, data, rand).1 {
        Err(e) => r == Err::<(), u64>(e) && ev1 == ev0,
        Ok(evs) => r is Ok && ev1 == ev0 + evs,
    }
}

} // verus!
