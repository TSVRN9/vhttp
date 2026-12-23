//! RFC 8446 and RFC 9001 in the statement: after a datagram, any TLS state and any keys. `receive_step` ends in
//! `settle`, whose relation speaks of the connection and h3 alone, and in `qs_kp_glue`, which installs whatever 1-RTT
//! keys it finds. So no clause says the server's flight, its keys or its view of the client's Finished are TLS's.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::{kp_at_install, receive_mid_kp};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::receive_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use tls::api_spec::SpecTls;

verus! {

/// MC-16: whatever a datagram did, the connection may come out of it with any TLS state (its transcript, its phase, its
/// certificate chains) and any Initial and Handshake keys (RFC 8446 §4, §7.1; RFC 9001 §5.1).
pub proof fn lemma_receive_any_tls(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    tls: SpecTls,
    keys: Seq<Option<SpecKeyPair>>,
)
    requires
        receive_step(old, d, path, now, r, new, ev),
        new.v_conn_spec().v_phase_spec() is Open,
        keys[2] == new.keys[2],
    ensures
        receive_step(old, d, path, now, r, SpecQuicServer { tls, keys, ..new }, ev),
{
    reveal(receive_step);
    let n2 = SpecQuicServer { tls, keys, ..new };
    let (s1, s2, s2b, s3, s3c) = choose|
        s1: SpecQuicServer,
        s2: SpecQuicServer,
        s2b: SpecQuicServer,
        s3: SpecQuicServer,
        s3c: SpecQuicServer,
    | #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    assert(receive_mid_kp(old, d, path, now, r, n2, ev, s1, s2, s2b, s3, s3c));
}

/// MC-17: a connection that had no 1-RTT keys before `settle` may come out of the datagram with any at all, made of no
/// handshake: `k` and `sec` are free. Every later 1-RTT packet, sent and received, is protected under them.
pub proof fn lemma_receive_any_one_rtt_keys(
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
        receive_step(old, d, path, now, r, new, ev),
        receive_mid_kp(old, d, path, now, r, new, ev, mids.0, mids.1, mids.2, mids.3, mids.4),
        mids.4.kp is None,
        new.v_conn_spec().v_phase_spec() is Open,
        new.keys.len() == 3,
    ensures
        receive_step(
            old,
            d,
            path,
            now,
            r,
            SpecQuicServer {
                keys: new.keys.update(2, Some(k)),
                kp: Some(kp_at_install(k, sec)),
                sec: Some(sec),
                ..new
            },
            ev,
        ),
{
    reveal(receive_step);
    let n2 = SpecQuicServer {
        keys: new.keys.update(2, Some(k)),
        kp: Some(kp_at_install(k, sec)),
        sec: Some(sec),
        ..new
    };
    assert(receive_mid_kp(old, d, path, now, r, n2, ev, mids.0, mids.1, mids.2, mids.3, mids.4));
}

} // verus!
