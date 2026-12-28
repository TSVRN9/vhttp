//! RFC 8446 and RFC 9001 in the statement: what a datagram may leave of TLS and of the keys. TLS moves by reading CRYPTO bytes
//! alone and the 1-RTT keys are those of an install in the log; which Handshake keys are held no clause says.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ensures::qs_ensures_settle;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_gone::gone_told;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_keyed::keyed;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::{qs_kp_glue, receive_mid_kp};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::receive_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};

verus! {

/// MC-16 (closed for TLS by phase-cl-tlsland): a datagram leaves TLS in a state that reading CRYPTO bytes does not give.
pub proof fn lemma_receive_any_tls_rejects(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
)
    requires
        !tls::rfc8446_run::tls_fed_by(old.tls, new.tls, r.tls),
    ensures
        !receive_step(old, d, path, now, r, new, ev),
{
    reveal(receive_step);
}

/// `receive_mid_kp` alone (split from the lemma below for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_mid_any_handshake_keys(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    n2: SpecQuicServer,
    ev: Seq<AppEvent>,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
    s2b: SpecQuicServer,
    s3: SpecQuicServer,
    s3c: SpecQuicServer,
)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        n2 == (SpecQuicServer { keys: n2.keys, ..new }),
        n2.keys[0] == new.keys[0],
        n2.keys[2] == new.keys[2],
        new.v_conn_spec().v_phase_spec() is Open,
    ensures
        receive_mid_kp(old, d, path, now, r, n2, ev, s1, s2, s2b, s3, s3c),
{
    assert(qs_kp_glue(s3c, n2));
    assert(qs_ensures_settle(SpecQuicServer { stash: n2.stash, ..s3c }, n2, Seq::empty(), ev));
}

/// MC-16, what is left of it: whatever a datagram did, the connection may come out of it with any Handshake keys (RFC 9001
/// §5.1): `receive_step` says that it holds some where it needs them (`keyed`), and ends in `qs_kp_glue`, which speaks of the Initial
/// and the 1-RTT keys alone.
pub proof fn lemma_receive_any_handshake_keys(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    keys: Seq<Option<SpecKeyPair>>,
)
    requires
        receive_step(old, d, path, now, r, new, ev),
        new.v_conn_spec().v_phase_spec() is Open,
        keys[0] == new.keys[0],
        keys[1] is Some,
        keys[2] == new.keys[2],
    ensures
        receive_step(old, d, path, now, r, SpecQuicServer { keys, ..new }, ev),
{
    reveal(receive_step);
    let n2 = SpecQuicServer { keys, ..new };
    assert(gone_told(new) ==> gone_told(n2)) by {
        reveal(gone_told);
    }
    assert(keyed(new) ==> keyed(n2)) by {
        reveal(keyed);
    }
    let (s1, s2, s2b, s3, s3c) = choose|
        s1: SpecQuicServer,
        s2: SpecQuicServer,
        s2b: SpecQuicServer,
        s3: SpecQuicServer,
        s3c: SpecQuicServer,
    | #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_mid_any_handshake_keys(old, d, path, now, r, new, n2, ev, s1, s2, s2b, s3, s3c);
    crate::critic::conns::lemma_few_kept(new, n2);
    assert(quictls::api_spec::qs_view::h3_on(new) ==> quictls::api_spec::qs_view::h3_on(n2)) by {
        reveal(quictls::api_spec::qs_view::h3_on);
    }
    assert(quictls::api_spec::tls_broke::clean(new) ==> quictls::api_spec::tls_broke::clean(n2)) by {
        reveal(quictls::api_spec::tls_broke::clean);
    }
}

/// MC-17 (closed by phase-cl-tlsland): a connection that had no 1-RTT keys before `settle` comes out of the datagram with
/// some that no install in its log of TLS's calls gives.
pub proof fn lemma_receive_any_one_rtt_keys_rejects(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    mids: (SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer),
    k: SpecKeyPair,
    sec: (Seq<u8>, Seq<u8>),
)
    requires
        mids.4.kp is None,
        new.keys[2] == Some(k),
        new.sec == Some(sec),
        !quictls::api_spec::qs_held::one_rtt_from(new.log, k, sec),
    ensures
        !receive_mid_kp(old, d, path, now, r, new, ev, mids.0, mids.1, mids.2, mids.3, mids.4),
{
}

} // verus!
