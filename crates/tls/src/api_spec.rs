//! The scaffold's spec layer for tls (SC-3, design §9.5, §9.10): the handshake's view `SpecTls` and `TlsApi`'s step
//! relation `tls_step`, which is `ServerHandshake::on_crypto`'s ensures (server.rs) over the view, text unchanged but
//! for the views. Spec only: no exec fn lives here. P7's total `allowed_tls_err` (with `signing_unavailable`) is fill
//! TLS-*, not stated here: today's `on_crypto` signals errors by the alert code `spec_on_crypto` returns.
use vstd::prelude::*;

use crate::config::SpecCertChain;
use crate::flight::{Level, SpecTlsEvent};
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::server::*;

verus! {

/// The handshake's view: its state (phase, buffers, transcript, ClientHello, client verify data, error), the
/// configuration's certificate chains and our transport parameters, fixed for the handshake's life.
pub struct SpecTls {
    pub hs: SpecServerHs,
    pub cfg: Seq<SpecCertChain>,
    pub tp: Seq<u8>,
}

/// `on_crypto(level, data, rand, ev)`: `ev0` is the events vector before, `ev1` after, `r` the result. As
/// `ServerHandshake::on_crypto`'s ensures: the configuration and parameters are kept; the new state and the events are
/// `spec_on_crypto`'s, or an internal error fails the handshake with no event.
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
    &&& new.cfg == old.cfg
    &&& new.tp == old.tp
    &&& ({
        let (s2, res) = spec_on_crypto(old.cfg, old.tp, old.hs, level, data, rand);
        &&& res matches Err(e) ==> r == Err::<(), u64>(e) && new.hs == s2 && ev1 == ev0
        &&& res matches Ok(evs) ==> (r is Ok && new.hs == s2 && ev1 == ev0 + evs) || (r == Err::<(), u64>(
            ALERT_INTERNAL_ERROR,
        ) && new.hs == spec_failed(s2, ALERT_INTERNAL_ERROR) && ev1 == ev0)
    })
}

} // verus!
