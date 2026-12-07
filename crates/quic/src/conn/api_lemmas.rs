//! What `ConnApi`'s fill (QC-9) proves of a `Connection` over its view `view_spec`: `lemma_wf`'s `conn_inv` (G4).
//! A child of conn, so it sees the fields; the vocabulary is reached through the bridge (conn/bridge.rs).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use super::bridge::*;
use crate::api_spec::conn_view::*;
use crate::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::conn::conn_inv;

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

/// Level `k`'s CRYPTO receive facts (`crypto_end`'s ensures): read <= in order <= end, nothing received at or past the
/// end, the last byte before the end received.
#[verifier::spinoff_prover]
proof fn lemma_crypto_facts(c: Connection, k: PacketKind)
    requires
        c.wf(),
    ensures
        c.crypto_base_spec(k) <= c.crypto_contiguous_spec(k) <= c.crypto_end_spec(k),
        forall|p: nat| #[trigger] c.crypto_received(k, p) ==> p < c.crypto_end_spec(k),
        c.crypto_end_spec(k) > 0 ==> c.crypto_received(k, (c.crypto_end_spec(k) - 1) as nat),
{
    reveal(parts::wf_parts);
    reveal(crate::crx::crx_ok);
    match k {
        PacketKind::Initial => c.crx_i.lemma_wf(),
        PacketKind::Handshake => c.crx_h.lemma_wf(),
        PacketKind::OneRtt => c.crx_1.lemma_wf(),
    }
}

/// `ConnApi::lemma_wf`'s view invariant (§9.1): what `wf` gives callers of the view (G4).
#[verifier::spinoff_prover]
pub proof fn lemma_conn_inv(c: Connection)
    requires
        c.wf(),
    ensures
        conn_inv(c.view_spec()),
{
    lemma_bridge_crypto_base_spec();
    lemma_bridge_crypto_contiguous_spec();
    lemma_bridge_crypto_end_spec();
    lemma_bridge_crypto_received();
    lemma_bridge_client_scid_spec();
    lemma_bridge_live();
    lemma_bridge_phase_spec();
    let v = c.view_spec();
    assert forall|k: PacketKind| #[trigger]
        v.v_crypto_base_spec(k) <= v.v_crypto_contiguous_spec(k) <= v.v_crypto_end_spec(k) by {
        lemma_crypto_facts(c, k);
    }
    assert forall|k: PacketKind, p: nat| #[trigger] v.v_crypto_received(k, p) implies p < v.v_crypto_end_spec(k) by {
        lemma_crypto_facts(c, k);
    }
    assert forall|k: PacketKind| #[trigger] v.v_crypto_end_spec(k) > 0 implies v.v_crypto_received(
        k,
        (v.v_crypto_end_spec(k) - 1) as nat,
    ) by {
        lemma_crypto_facts(c, k);
    }
    Connection::lemma_parts_facts(c);
    reveal(parts::wf_parts);
    c.lemma_conn_peer_inv();
}

} // verus!
