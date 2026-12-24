//! D2 (docs/master-theorem.md) of one connection: while it is open, nothing it was sent must have ended it (`unbroken`). So after such a
//! violation it is not open, and all it sends is its close. From the glue's invariant, at every view.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_fed::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_link::*;
use crate::api_spec::qs_tls::*;
use crate::api_spec::qs_view::*;
use crate::api_spec::tls_broke::*;
use crate::glue::*;
use crate::qsg::inv::*;
use crate::qsg::out::scid_named;
use crate::qsg::rx::qsg_rx_ok;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_vocab::unfold::*;
use quic::payload::PacketKind;
use quic::reassembly::rfc_received;
use quic::tp::rfc_transport_params;
use tls::api_spec::tls_left_ok;
use tls::flight::Level;
use tls::client_hello::SpecChFields;
use tls::rfc8446::{rfc_flight_sent, SpecHsWire, rfc8446_server, rfc_levels_read};
use tls::server::spec_reader;

verus! {

/// No byte arrived past what TLS was handed.
proof fn lemma_no_byte(v: SpecQuicServer, l: Level, p: nat)
    requires
        !(l is OneRtt),
        p >= read_of(v.log, l).len(),
        v.h3s.conn.v_phase_spec() is Open,
        arrived_ok(v.h3s.conn, v.log, v.fed_i, v.fed_h, Level::Initial, Seq::empty()),
        v_ended_at(v.h3s.conn, level_kind(l), true, v.v_fed_spec(l)),
    ensures
        !rfc_received(v.h3s.conn.v_crypto_frames(level_kind(l))).contains_key(p),
{
    reveal(arrived_ok);
    let (c, k) = (v.h3s.conn, level_kind(l));
    lemma_unfold_v_crypto_frames(c, k);
    lemma_unfold_v_crx_spec(c, k);
    lemma_unfold_v_crypto_received(c, k, p);
    c.v_crx_spec(k).lemma_received(p);
    assert(!c.v_crypto_received(k, p));
}

/// Nothing arrived past what TLS was handed, in the log's packets as in the connection's record.
proof fn lemma_none_past(v: SpecQuicServer, l: Level)
    requires
        !(l is OneRtt),
        link_ok(v),
        v.h3s.conn.v_phase_spec() is Open,
        arrived_ok(v.h3s.conn, v.log, v.fed_i, v.fed_h, Level::Initial, Seq::empty()),
        v_ended_at(v.h3s.conn, level_kind(l), true, v.v_fed_spec(l)),
    ensures
        !got_past(v.log, level_kind(l), read_of(v.log, l).len()),
{
    reveal(taken_same);
    reveal(arrived_ok);
    let (c, k) = (v.h3s.conn, level_kind(l));
    assert(rfc_received(c.v_crypto_frames(k)) == rfc_received(got_crypto(v.log, k)));
    assert forall|p: nat| p >= read_of(v.log, l).len() implies !#[trigger] rfc_received(got_crypto(v.log, k)).contains_key(p) by {
        lemma_no_byte(v, l, p);
    }
}

/// TLS left nothing unread at `l`.
#[verifier::spinoff_prover]
proof fn lemma_none_left(v: SpecQuicServer, l: Level)
    requires
        !(l is OneRtt),
        qsg_core_ok(v),
        ended_ok(v),
        link_ok(v),
        conn_inv(v.h3s.conn),
        tls_left_ok(v.tls),
        v.h3s.conn.v_phase_spec() is Open,
        !(v.tls.wire.out is Alert),
    ensures
        !left_unread(v.tls.cfg, v.tls.tp, v.log, l),
{
    let t = v.tls;
    assert(fold_ok(v.log, t)) by { reveal(ran_ok) }
    if level_left(t.cfg, t.tp, v.log, l) {
        if l is Initial && t.wire.hs is None || l is Handshake && !(t.hs.phase is Complete) {
            lemma_level_on(v.log, t, l);
        }
        assert(spec_reader(t.hs, l).len() == 0) by {
            reveal(qsg_known_ok);
        }
        assert(v_ended_at(v.h3s.conn, level_kind(l), true, v.v_fed_spec(l))) by {
            reveal(ended_ok);
            reveal(qsg_rx_ok);
        }
        lemma_none_past(v, l);
    }
}

/// TLS gave no parameters with neither secrets nor an alert.
#[verifier::spinoff_prover]
proof fn lemma_no_params(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, w: SpecHsWire)
    requires
        rfc8446_server(cfg, tp, w),
        !(w.out is Alert),
        w.hs is None,
    ensures
        w.peer_tp is None,
{
    assert forall|hello: Seq<u8>, t0: Seq<u8>, f: SpecChFields, vd: Seq<u8>| #[trigger] rfc_flight_sent(cfg, tp, w, hello, t0, f, vd) implies
        w.hs is Some by {
        reveal(rfc_flight_sent);
    }
    reveal(rfc8446_server);
}

/// The client's parameters are taken.
#[verifier::spinoff_prover]
proof fn lemma_params_good(v: SpecQuicServer, c: u64)
    requires
        ran_ok(v.log, v.tls),
        rfc8446_server(v.tls.cfg, v.tls.tp, v.tls.wire),
        tp_told(v.h3s.conn, v.tls),
        scid_named(v.h3s.conn),
        v.h3s.conn.v_phase_spec() is Open,
        !(v.tls.wire.out is Alert),
        v.tls.wire.hs is Some ==> v.h3s.conn.hs.peer_tp is Some,
    ensures
        !params_bad(v.tls.cfg, v.tls.tp, v.log, v.h3s.conn.v_client_scid_spec(), c),
{
    if v.tls.wire.hs is None {
        lemma_no_params(v.tls.cfg, v.tls.tp, v.tls.wire);
    }
    reveal(ran_ok);
}

/// The glue's invariant gives it.
#[verifier::spinoff_prover]
pub proof fn lemma_unbroken(v: SpecQuicServer)
    requires
        qsg_inv(v),
        conn_inv(v.h3s.conn),
        tls_left_ok(v.tls),
        rfc8446_server(v.tls.cfg, v.tls.tp, v.tls.wire),
        tp_told(v.h3s.conn, v.tls),
        scid_named(v.h3s.conn),
        v.h3s.conn.v_phase_spec() is Open ==> v_tls_going(v),
    ensures
        unbroken(v),
{
    if v.h3s.conn.v_phase_spec() is Open {
        assert(link_ok(v)) by {
            reveal(crate::api_spec::qs_kp::qs_kp_inv);
        }
        assert(none_refused(v.log)) by {
            reveal(taken_same);
        }
        assert(ran_ok(v.log, v.tls));
        assert(quic::rfc_conn::conn_lawful(v.h3s.conn)) by {
            reveal(quic::rfc_conn::conn_lawful);
        }
        quic::rfc_conn::lemma_lawful_open(v.h3s.conn);
        lemma_none_left(v, Level::Initial);
        lemma_none_left(v, Level::Handshake);
        assert forall|c: u64| !#[trigger] tls_broke(v.tls.cfg, v.tls.tp, v.log, v.h3s.conn.v_client_scid_spec(), c) by {
            lemma_params_good(v, c);
            reveal(tls_broke);
            assert(fold_ok(v.log, v.tls)) by { reveal(ran_ok) }
        }
        reveal(clean);
    }
}

/// Of the server only the log, TLS and the connection matter.
pub proof fn lemma_unbroken_same(o: SpecQuicServer, n: SpecQuicServer)
    requires
        unbroken(o),
        n.tls == o.tls,
        n.log == o.log,
        n.h3s.conn == o.h3s.conn,
    ensures
        unbroken(n),
{
    reveal(clean);
}

/// A call that takes no packet and does not call TLS keeps it.
#[verifier::spinoff_prover]
pub proof fn lemma_clean_kept(o: SpecQuicServer, n: SpecQuicServer)
    requires
        clean(o),
        n.tls == o.tls,
        n.log == o.log,
        end_kept(o, n),
        n.h3s.conn.rx_log == o.h3s.conn.rx_log,
    ensures
        clean(n),
{
    reveal(clean);
    let (a, b) = (o.h3s.conn, n.h3s.conn);
    lemma_unfold_v_client_scid_spec(a);
    lemma_unfold_v_client_scid_spec(b);
    lemma_unfold_v_out_log(a);
    lemma_unfold_v_out_log(b);
    assert(b.out_log.take(a.out_log.len() as int) =~= a.out_log);
    quic::rfc_conn::lemma_judged_longer(quic::rfc_conn::ends_of(a), a.rx_log, a.out_log, b.out_log);
}

} // verus!
