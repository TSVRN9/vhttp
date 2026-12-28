//! The answer to a client Initial the server does not take: `quic::refusal`'s packet under the client's Initial keys.
use vstd::prelude::*;

use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::initial_of;
#[cfg(verus_keep_ghost)]
use quic::protect::rfc_protect;
#[cfg(verus_keep_ghost)]
use quic::refusal::{lemma_refusal_first, lemma_refusal_packet, refusal_code, refusal_packet};
#[cfg(verus_keep_ghost)]
use quictls::keys::{rfc_initial_keys, x_initial_keys};

verus! {

/// The datagram: `refusal_packet` under the server's Initial keys for the client's DCID (RFC 9001 §5.2). It is not
/// expanded to 1200 bytes: a CONNECTION_CLOSE asks for no acknowledgment (RFC 9000 §14.1).
#[verifier::opaque]
pub open spec fn rfc_refusal(dcid: Seq<u8>, scid: Seq<u8>, code: u64) -> Seq<u8> {
    rfc_protect(refusal_packet(dcid, scid, code), rfc_initial_keys(dcid).tx)
}

/// The close is an Initial packet by its first four bits.
pub proof fn lemma_rfc_refusal_first(dcid: Seq<u8>, scid: Seq<u8>, code: u64)
    requires
        dcid.len() <= 20,
        scid.len() <= 20,
        code < 64,
    ensures
        rfc_refusal(dcid, scid, code).len() > 0,
        rfc_refusal(dcid, scid, code)[0] & 0xf0u8 == 0xc0u8,
{
    reveal(rfc_refusal);
    lemma_refusal_first(dcid, scid, code, rfc_initial_keys(dcid).tx);
}

/// `rfc_refusal` of client Initial `d`.
pub open spec fn refusal_of(d: Seq<u8>, stale: bool) -> Seq<u8> {
    let (dcid, scid, _) = initial_of(d)->Some_0;
    rfc_refusal(dcid, scid, refusal_code(stale))
}

/// The most bytes of the close: the two connection IDs of at most 20, and 30 more.
pub const REFUSAL_MAX: usize = 70;

/// `refusal`'s work: the Initial keys, the frame's buffer, and the packet's protection.
pub open spec fn x_refusal() -> nat {
    (x_initial_keys(20) + quic::protect_b::c_protect_pkt() * 70 + 0x100) as nat
}

/// The close of the client Initial with Destination Connection ID `dcid` and Source `scid`, on the budget.
#[verifier::spinoff_prover]
pub(crate) fn refusal(dcid: Vec<u8>, scid: Vec<u8>, stale: bool, Tracked(b): Tracked<&mut Budget>) -> (out: CapVec<u8>)
    requires
        dcid@.len() <= 20,
        scid@.len() <= 20,
        old(b).n() >= x_refusal(),
    ensures
        out.wf(),
        out@ == rfc_refusal(dcid@, scid@, refusal_code(stale)),
        out@.len() == 30 + dcid@.len() + scid@.len(),
        old(b).n() - final(b).n() <= x_refusal(),
        final(b).asked() <= old(b).asked() + 0x8000,
{
    proof {
        reveal(rfc_refusal);
    }
    let ghost (d0, s0) = (dcid@, scid@);
    let keys = quictls::keys::initial_keys_b(dcid.as_slice(), Tracked(b));
    proof {
        // the frame's buffer
        b.ask(0x100);
        // the packet's
        b.ask(0x100);
    }
    tick(Tracked(b), 0x100);
    let p = quic::refusal::refusal_out(dcid, scid, stale);
    let mut out: CapVec<u8> = CapVec::new(REFUSAL_MAX);
    quic::protect_b::protect_c(&p, &keys.tx, &mut out, Tracked(b));
    proof {
        out.lemma_wf();
        assert(Seq::<u8>::empty() + rfc_protect(p@, keys@.tx) =~= rfc_protect(p@, keys@.tx));
    }
    out
}

} // verus!
