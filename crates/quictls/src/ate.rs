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
        qsg_inv(v),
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

} // verus!
