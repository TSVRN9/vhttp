//! `QuicServer::core_ok`'s parts (design §8.1, form C): each a free spec fn of exactly the fields it constrains, so an
//! op that leaves a part's fields alone keeps the part by argument equality. Definitions only; the proofs that need a
//! part's body live with the code that changes its fields.
use vstd::prelude::*;

use super::*;

verus! {

/// The HTTP/3 server, its connection and the history the glue relies on.
#[verifier::opaque]
pub(super) open spec fn wf_h3(h3: H3Server) -> bool {
    &&& h3.wf()
    &&& h3.history_ok()
}

/// The handshake machine.
#[verifier::opaque]
pub(super) open spec fn wf_hs(hs: ServerHandshake) -> bool {
    hs.wf()
}

/// The glue's TLS-call log: §4.1.3, never fed a level TLS has left, and nothing unread at a key change.
#[verifier::opaque]
pub(super) open spec fn wf_log(log: Seq<TlsCall>) -> bool {
    &&& forall|i: int|
        0 <= i < log.len() ==> (#[trigger] log[i] matches TlsCall::Fed { level, current }
            ==> level_rank(level) >= level_rank(current))
    &&& forall|i: int|
        0 <= i < log.len() ==> (#[trigger] log[i] matches TlsCall::KeyChange { unread, .. } ==> unread == 0)
}

/// TLS's receive level against `init_end` and the connection `init_rx` it was when TLS left Initial.
#[verifier::opaque]
pub(super) open spec fn wf_init(
    h3: H3Server,
    level: Level,
    init_end: u64,
    fed_i: u64,
    init_rx: Connection,
) -> bool {
    &&& !(level is Initial) ==> h3.conn_spec().crypto_base_spec(PacketKind::Initial) >= init_end
    &&& !(level is Initial) ==> forall|p: nat| #[trigger]
        init_rx.crypto_received(PacketKind::Initial, p) ==> p < init_end
    &&& !(level is Initial) && init_end > 0 ==> init_rx.crypto_received(
        PacketKind::Initial,
        (init_end - 1) as nat,
    )
    &&& !(level is Initial) ==> forall|p: nat| #[trigger]
        init_rx.crypto_received(PacketKind::Initial, p) ==> h3.conn_spec().crypto_received(PacketKind::Initial, p)
    &&& level is Initial ==> init_end == 0
    &&& level is OneRtt ==> h3.conn_spec().live(PacketKind::OneRtt)
    &&& !(level is Initial) ==> init_end == fed_i
}

/// The bytes handed to TLS are the stream's prefix up to the read offset.
#[verifier::opaque]
pub(super) open spec fn wf_fed(h3: H3Server, fed_i: u64, fed_h: u64) -> bool {
    &&& h3.conn_spec().phase_spec() is Open && h3.conn_spec().live(PacketKind::Initial)
        ==> h3.conn_spec().crypto_base_spec(PacketKind::Initial) == fed_i
    &&& h3.conn_spec().phase_spec() is Open && h3.conn_spec().live(PacketKind::Handshake)
        ==> h3.conn_spec().crypto_base_spec(PacketKind::Handshake) == fed_h
    &&& fed_i <= h3.conn_spec().crypto_end_spec(PacketKind::Initial)
}

/// The peer's transport parameters are known only once TLS has left its ClientHello phases.
#[verifier::opaque]
pub(super) open spec fn wf_phase(h3: H3Server, hs: ServerHandshake) -> bool {
    h3.conn_spec().peer_tp_known_spec() ==> spec_rank(hs@.phase) <= 1
}

/// A stashed datagram fits a UDP payload.
#[verifier::opaque]
pub(super) open spec fn wf_stash(stash: Option<(CapVec<u8>, PathId)>) -> bool {
    stash matches Some((v, _)) ==> v.wf() && v@.len() <= MAX_UDP_PAYLOAD
}

} // verus!
