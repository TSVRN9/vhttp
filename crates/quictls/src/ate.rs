//! `all_ate` (`api_spec/qs_ate.rs`) from the glue's invariant, at every view.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_ate::*;
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_link::*;
use crate::api_spec::qs_tls::*;
use crate::api_spec::qs_view::*;
use crate::glue::*;
use crate::qsg::inv::*;
use crate::qsg::rx::qsg_rx_ok;
use crate::unbroken::lemma_none_past;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::conn_vocab::{v_crypto_drained, v_crypto_held_ok};
#[cfg(verus_keep_ghost)]
use quic::crypto_stream::MAX_CRYPTO_BUFFER;
use quic::payload::PacketKind;
use quic::reassembly::{lemma_contiguous_le, rfc_received};
use tls::api_spec::tls_left_ok;
use tls::flight::Level;

verus! {

/// No byte is unread at `l`, and TLS was handed as many as were read.
proof fn lemma_ate_live(v: SpecQuicServer, l: Level)
    requires
        link_ok(v),
        conn_inv(v.h3s.conn),
        v.h3s.conn.v_phase_spec() is Open,
        v.h3s.conn.v_crypto_contiguous_spec(level_kind(l)) <= v.h3s.conn.v_crypto_base_spec(level_kind(l)),
        v.h3s.conn.v_crypto_base_spec(level_kind(l)) == read_of(v.log, l).len(),
    ensures
        ate(v.log, l),
{
    let (c, k) = (v.h3s.conn, level_kind(l));
    lemma_unfold_v_crx_spec(c, k);
    lemma_unfold_v_crypto_frames(c, k);
    lemma_unfold_v_crypto_base_spec(c, k);
    lemma_unfold_v_crypto_contiguous_spec(c, k);
    c.v_crx_spec(k).lemma_drained_next();
    assert(rfc_received(c.v_crypto_frames(k)) == rfc_received(got_crypto(v.log, k))) by {
        reveal(taken_same);
    }
    lemma_contiguous_le(rfc_received(got_crypto(v.log, k)), read_of(v.log, l).len());
}

/// A level TLS has left: nothing arrived past what it was handed.
proof fn lemma_ate_left(v: SpecQuicServer, l: Level)
    requires
        !(l is OneRtt),
        qsg_core_ok(v),
        ended_ok(v),
        link_ok(v),
        v.h3s.conn.v_phase_spec() is Open,
        l is Initial ==> v.tls.wire.hs is Some,
        l is Handshake ==> v.tls.wire.out is Done,
    ensures
        ate(v.log, l),
{
    assert(v_ended_at(v.h3s.conn, level_kind(l), true, v.v_fed_spec(l))) by {
        reveal(ended_ok);
        reveal(qsg_rx_ok);
    }
    lemma_none_past(v, l);
    lemma_contiguous_le(rfc_received(got_crypto(v.log, level_kind(l))), read_of(v.log, l).len());
}

/// The glue's invariant gives it.
#[verifier::spinoff_prover]
pub proof fn lemma_all_ate(v: SpecQuicServer)
    requires
        qsg_conn_ok(v) && qsg_keys_ok(v) && crate::api_spec::qs_kp::qs_kp_inv(v),
        conn_inv(v.h3s.conn),
        qs_complete_ok(v),
        tls_left_ok(v.tls),
    ensures
        all_ate(v),
{
    reveal(all_ate);
    let c = v.h3s.conn;
    if c.v_phase_spec() is Open && !v.v_crypto_pending_spec() {
        assert(link_ok(v) && crate::api_spec::qs_keyed::keyed(v)) by {
            reveal(crate::api_spec::qs_kp::qs_kp_inv);
        }
        assert(arrived_ok(c, v.log, v.fed_i, v.fed_h, Level::Initial, Seq::empty()));
        reveal(arrived_ok);
        reveal(qsg_fed_ok);
        reveal(qsg_init_ok);
        assert(!(v.tls.wire.out is Alert));
        if v.tls.wire.hs is Some {
            lemma_ate_left(v, Level::Initial);
        } else {
            assert(v.level is Initial);
            assert(c.v_live(PacketKind::Initial)) by {
                reveal(crate::api_spec::qs_keyed::keyed);
                reveal(unkeyed_ok);
                assert(!(v.tls.hs.phase is Failed));
                assert(!c.v_live(PacketKind::OneRtt));
                assert(c.v_live(PacketKind::Handshake));
                assert(!installed(v.log, Level::Handshake));
            }
            lemma_ate_live(v, Level::Initial);
        }
        if v.tls.wire.out is Done {
            lemma_ate_left(v, Level::Handshake);
        } else {
            assert(!c.v_live(PacketKind::OneRtt));
            assert(c.v_live(PacketKind::Handshake));
            lemma_ate_live(v, Level::Handshake);
        }
        assert(c.v_crypto_base_spec(PacketKind::OneRtt) == read_of(v.log, Level::OneRtt).len()) by {
            reveal(ran_ok);
            reveal(qsg_rx_ok);
        }
        lemma_ate_live(v, Level::OneRtt);
        assert forall|l: Level| #[trigger] ate(v.log, l) by {
            match l {
                Level::Initial => {},
                Level::Handshake => {},
                Level::OneRtt => {},
            }
        }
    }
}

/// No packet of `k` was taken, so none of its bytes.
proof fn lemma_none_got(log: Seq<TlsCall>, k: PacketKind)
    requires
        forall|pn: u64| !#[trigger] was_got(log, k, pn),
    ensures
        got_crypto(log, k) == Seq::<(nat, Seq<u8>)>::empty(),
    decreases log.len(),
{
    reveal(was_got);
    if log.len() > 0 {
        let a = log.drop_last();
        assert forall|pn: u64| !#[trigger] was_got(a, k, pn) by {
            if was_got(a, k, pn) {
                let i = choose|i: int| 0 <= i < a.len() && got_is(#[trigger] a[i], k, pn);
                assert(got_is(log[i], k, pn));
                assert(was_got(log, k, pn));
            }
        }
        lemma_none_got(a, k);
        if let TlsCall::Got { p, .. } = log.last() {
            if p.kind == k {
                assert(got_is(log[log.len() - 1], k, p.pn));
                assert(was_got(log, k, p.pn));
            }
        }
        assert(got_crypto(log, k) =~= Seq::<(nat, Seq<u8>)>::empty());
    }
}

/// Before TLS answered the ClientHello no Handshake packet was opened.
proof fn lemma_ate_unkeyed(v: SpecQuicServer)
    requires
        qsg_core_ok(v),
        link_ok(v),
        crate::api_spec::qs_keyed::keyed(v),
        v.h3s.conn.v_phase_spec() is Open,
        v.h3s.conn.v_live(PacketKind::Handshake),
        forall|l: Level| !#[trigger] installed(v.log, l),
    ensures
        ate(v.log, Level::Handshake),
{
    let k = PacketKind::Handshake;
    reveal(crate::api_spec::qs_keyed::keyed);
    assert(!installed(v.log, Level::Handshake));
    assert(v.h3s.conn.v_recv(k).received_pns() == Set::<u64>::empty());
    assert forall|pn: u64| !#[trigger] was_got(v.log, k, pn) by {
        reveal(taken_same);
    }
    lemma_none_got(v.log, k);
    let m = rfc_received(got_crypto(v.log, k));
    assert(!m.contains_key(0));
    lemma_contiguous_le(m, 0);
}

/// A live level's unread bytes are held.
proof fn lemma_waits_live(v: SpecQuicServer, l: Level)
    requires
        link_ok(v),
        conn_inv(v.h3s.conn),
        v_crypto_held_ok(v.h3s.conn),
        v.h3s.conn.v_phase_spec() is Open,
        v.h3s.conn.v_crypto_base_spec(level_kind(l)) == read_of(v.log, l).len(),
        read_of(v.log, l).len() == rx_len(v.tls, l),
        feeds_at(v, l) || !v.h3s.conn.v_live(level_kind(l)),
    ensures
        ate(v.log, l) || waits_at(v, l),
{
    let (c, k) = (v.h3s.conn, level_kind(l));
    if c.v_crypto_contiguous_spec(k) <= c.v_crypto_base_spec(k) {
        lemma_ate_live(v, l);
    } else {
        assert(c.v_live(k)) by {
            if !c.v_live(k) {
                assert(v_crypto_drained(c, k));
            }
        }
        lemma_unfold_v_crx_spec(c, k);
        lemma_unfold_v_crypto_frames(c, k);
        lemma_unfold_v_crypto_contiguous_spec(c, k);
        c.v_crx_spec(k).lemma_arrived_le();
        assert(rfc_received(c.v_crypto_frames(k)) == rfc_received(got_crypto(v.log, k))) by {
            reveal(taken_same);
        }
        assert(c.v_crypto_held(k) <= MAX_CRYPTO_BUFFER);
    }
}

/// TLS's record is as long as what the log says it read.
proof fn lemma_rx_len(v: SpecQuicServer, l: Level)
    requires
        qsg_conn_ok(v) && qsg_keys_ok(v) && crate::api_spec::qs_kp::qs_kp_inv(v),
        !(v.tls.wire.out is Alert),
        v.h3s.conn.v_phase_spec() is Open,
    ensures
        read_of(v.log, l).len() == rx_len(v.tls, l),
{
    assert(arrived_ok(v.h3s.conn, v.log, v.fed_i, v.fed_h, Level::Initial, Seq::empty()));
    reveal(arrived_ok);
    reveal(ran_ok);
    reveal(qsg_rx_ok);
}

/// Where bytes for TLS wait, from the glue's invariant.
#[verifier::spinoff_prover]
pub proof fn lemma_all_waits(v: SpecQuicServer)
    requires
        qsg_conn_ok(v) && qsg_keys_ok(v) && crate::api_spec::qs_kp::qs_kp_inv(v),
        conn_inv(v.h3s.conn),
        qs_complete_ok(v),
        tls_left_ok(v.tls),
    ensures
        all_waits(v),
{
    reveal(all_waits);
    let c = v.h3s.conn;
    if c.v_phase_spec() is Open {
        assert(link_ok(v) && crate::api_spec::qs_keyed::keyed(v)) by {
            reveal(crate::api_spec::qs_kp::qs_kp_inv);
        }
        reveal(qsg_known_ok);
        assert(!(v.tls.wire.out is Alert));
        assert forall|l: Level| #[trigger] waits_ok(v, l) by {
            lemma_rx_len(v, l);
            reveal(qsg_rx_ok);
            reveal(qsg_fed_ok);
            reveal(qsg_init_ok);
            reveal(unkeyed_ok);
            match l {
                Level::Initial => {
                    if v.tls.wire.hs is Some {
                        lemma_ate_left(v, l);
                    } else {
                        assert(v.level is Initial);
                        assert(c.v_live(PacketKind::Initial)) by {
                            reveal(crate::api_spec::qs_keyed::keyed);
                            assert(!installed(v.log, Level::Handshake));
                        }
                        lemma_waits_live(v, l);
                    }
                },
                Level::Handshake => {
                    if v.tls.wire.out is Done {
                        lemma_ate_left(v, l);
                    } else if v.level is Initial {
                        lemma_ate_unkeyed(v);
                    } else {
                        lemma_waits_live(v, l);
                    }
                },
                Level::OneRtt => {
                    lemma_waits_live(v, l);
                },
            }
        }
    }
}

} // verus!
