//! The datagram kept until its keys come (D13, `stash_after`): a datagram none of whose packets opened, which anyone who saw the
//! connection's ID can send, neither replaces it nor clears it (docs/rca/2026-12-24-slot-before-open.md).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::api_spec::qs_ensures::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use crate::api_spec::qs_step::*;
#[allow(unused_imports)]
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]
use quic::api::conn::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[allow(unused_imports)]
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::pipe_mid;
#[allow(unused_imports)]
use quic::datagram::PathId;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use quic::protect::SpecRx;

verus! {

/// No handshake byte of `c`'s is one that `o` had not received.
pub open spec fn none_new(o: SpecConn, c: SpecConn) -> bool {
    &&& forall|p: nat| #[trigger] c.v_crypto_received(PacketKind::Initial, p) ==> o.v_crypto_received(PacketKind::Initial, p)
    &&& forall|p: nat| #[trigger] c.v_crypto_received(PacketKind::Handshake, p) ==> o.v_crypto_received(PacketKind::Handshake, p)
}

/// A step that takes no CRYPTO byte.
proof fn lemma_none_new(o: SpecConn, c: SpecConn)
    requires
        c.v_crypto_kept_g(o, 0),
    ensures
        none_new(o, c),
{
    lemma_unfold_v_crypto_kept_g(c, o, 0);
    lemma_unfold_v_crypto_kept_bg(c, o, None, 0);
    lemma_unfold_v_crypto_recv_kept(c, o, None, 0);
    assert forall|p: nat| #[trigger] c.v_crypto_received(PacketKind::Initial, p) implies o.v_crypto_received(PacketKind::Initial, p) by {
        lemma_unfold_v_crypto_received(c, PacketKind::Initial, p);
        lemma_unfold_v_crypto_received(o, PacketKind::Initial, p);
        c.crypto.crx_i.lemma_received(p);
        o.crypto.crx_i.lemma_received(p);
    }
    assert forall|p: nat| #[trigger] c.v_crypto_received(PacketKind::Handshake, p) implies o.v_crypto_received(PacketKind::Handshake, p) by {
        lemma_unfold_v_crypto_received(c, PacketKind::Handshake, p);
        lemma_unfold_v_crypto_received(o, PacketKind::Handshake, p);
        c.crypto.crx_h.lemma_received(p);
        o.crypto.crx_h.lemma_received(p);
    }
}

/// `lemma_unopened_pass`, of what the datagram opened to.
#[verifier::spinoff_prover]
proof fn lemma_unopened_pipe(c0: SpecConn, rx: SpecRx, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, c2: SpecConn)
    requires
        pipe_receive_rx(c0, rx, d, path, now, rand, c2),
        rx.packets.len() == 0,
    ensures
        none_new(c0, c2),
{
    let c1 = choose|c1: SpecConn| #[trigger] pipe_mid(c0, rx, d, path, now, rand, c1, c2);
    assert(quic::crypto_count::plains_crypto(rx.packets) == 0);
    lemma_none_new(c0, c1);
    if rx.reset_tail is Some {
        lemma_unfold_v_crypto_kept(c2, c1);
        lemma_none_new(c1, c2);
    }
}

/// The pipeline's pass over a datagram none of whose packets opened.
#[verifier::spinoff_prover]
pub proof fn lemma_unopened_pass(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer)
    requires
        h3s_step_receive_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
        opened_none(o, d, now),
    ensures
        none_new(o.h3s.conn, s1.h3s.conn),
{
    reveal(h3s_step_receive_kp);
    lemma_unopened_pipe(o.h3s.conn, rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now).0, d, path, now, rand, s1.h3s.conn);
}

/// The handshake bytes reach no further where none is new.
pub proof fn lemma_stood(o: SpecQuicServer, s: SpecQuicServer)
    requires
        none_new(o.h3s.conn, s.h3s.conn),
        conn_inv(o.h3s.conn),
        conn_inv(s.h3s.conn),
    ensures
        crypto_stood(o, s),
{
    let (a, b) = (o.h3s.conn, s.h3s.conn);
    let (i, h) = (b.v_crypto_end_spec(PacketKind::Initial), b.v_crypto_end_spec(PacketKind::Handshake));
    if i > 0 {
        assert(b.v_crypto_received(PacketKind::Initial, (i - 1) as nat));
        assert(a.v_crypto_received(PacketKind::Initial, (i - 1) as nat));
    }
    if h > 0 {
        assert(b.v_crypto_received(PacketKind::Handshake, (h - 1) as nat));
        assert(a.v_crypto_received(PacketKind::Handshake, (h - 1) as nat));
    }
}

/// A datagram none of whose packets opened leaves the datagram kept, or the handshake waits no more and none is.
pub proof fn lemma_unopened_leaves(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        old.stash is Some,
        opened_none(old, d, now),
    ensures
        new.stash == old.stash || new.stash is None,
{
    reveal(receive_step);
}

} // verus!
