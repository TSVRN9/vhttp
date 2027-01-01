//! D2 (docs/master-theorem.md) of one connection: while it is open, nothing it was sent must have ended it (`unbroken`). So after such a
//! violation it is not open, and all it sends is its close. From the glue's invariant, at every view.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::qs_reset_step;
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_fed::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_link::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_tls::*;
use crate::api_spec::qs_view::*;
use crate::api_spec::tls_broke::*;
use crate::glue::*;
use crate::pkts_run::lemma_other_pkts;
use crate::qsg::inv::*;
use crate::qsg::out::scid_named;
use crate::qsg::rx::qsg_rx_ok;
use crate::why_known::*;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_vocab::unfold::*;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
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
pub proof fn lemma_none_past(v: SpecQuicServer, l: Level)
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
    assert(quic::rfc_conn::conn_lawful(v.h3s.conn)) by {
        reveal(quic::rfc_conn::conn_lawful);
    }
    assert(link_ok(v)) by {
        reveal(crate::api_spec::qs_kp::qs_kp_inv);
    }
    assert(refused_said(v.h3s.conn, v.log) && crate::api_spec::qs_link::initials_early(crate::api_spec::qs_acts::got_pkts(v.log))) by {
        reveal(taken_same);
    }
    if v.h3s.conn.v_phase_spec() is Open {
        assert(none_refused(v.log)) by {
            reveal(taken_same);
        }
        assert(ran_ok(v.log, v.tls));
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
        n.h3s.started == o.h3s.started,
    ensures
        unbroken(n),
{
    reveal(h3_on);
    reveal(clean);
}

/// A call that takes no packet and does not call TLS keeps it.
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

/// What was judged stays so while no packet is received.
proof fn lemma_lawful_on(o: SpecQuicServer, n: SpecQuicServer)
    requires
        quic::rfc_conn::conn_lawful(o.h3s.conn),
        end_kept(o, n),
        n.h3s.conn.rx_log == o.h3s.conn.rx_log,
    ensures
        quic::rfc_conn::conn_lawful(n.h3s.conn),
{
    let (a, b) = (o.h3s.conn, n.h3s.conn);
    lemma_unfold_v_out_log(a);
    lemma_unfold_v_out_log(b);
    assert(b.out_log.take(a.out_log.len() as int) =~= a.out_log);
    quic::rfc_conn::lemma_lawful_kept(a, b);
}

/// A `transmit` processes no packet.
proof fn lemma_sent_rx(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        why_so(false, (true, true), old),
        pkts_told(old),
        transmit_step(old, now, new, p, o),
    ensures
        end_kept(old, new),
        new.log == old.log,
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
{
    lemma_transmit_known(false, (true, true), old, now, new, p, o);
    let (a, b) = (old.h3s.conn, new.h3s.conn);
    assert(rx_pkts(a).len() == rx_pkts(b).len()) by {
        reveal(transmit_step);
        reveal(pkts_told);
    }
    assert(b.rx_log =~= a.rx_log);
}

/// A `transmit`.
pub proof fn lemma_clean_sent(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        why_told(old),
        pkts_told(old),
        clean(old),
        transmit_step(old, now, new, p, o),
    ensures
        clean(new),
{
    lemma_plain_known(old);
    lemma_transmit_known(false, (true, true), old, now, new, p, o);
    // it processed no packet: it has those of its log, which is as it was
    let (a, b) = (old.h3s.conn, new.h3s.conn);
    assert(rx_pkts(a).len() == rx_pkts(b).len()) by {
        reveal(transmit_step);
        reveal(pkts_told);
    }
    assert(b.rx_log =~= a.rx_log);
    lemma_clean_kept(old, new);
}

proof fn lemma_plain_known(v: SpecQuicServer)
    requires
        why_told(v),
    ensures
        why_so(false, (true, true), v),
{
    reveal(why_so);
}

/// Every call of the `QuicServerApi` leaves an open connection with a clean record.
#[verifier::spinoff_prover]
pub proof fn lemma_unbroken_step(old: SpecQuicServer, new: SpecQuicServer)
    requires
        why_told(old),
        pkts_told(old),
        unbroken(old),
        one_call(old, new),
    ensures
        unbroken(new),
{
    lemma_plain_known(old);
    if exists|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, now, r, new, ev) {
        reveal(receive_step);
    } else if exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, now, r, new, ev, p) {
        reveal(pump_step);
    } else {
        lemma_known_step(old, new);
        if exists|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) {
            let (now, p, o) = choose|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o);
            lemma_sent_rx(old, now, new, p, o);
        } else {
            lemma_rest_known(old, new);
            lemma_other_pkts(old, new);
        }
        lemma_lawful_on(old, new);
        if old.h3s.conn.v_phase_spec() is Open {
            assert(none_refused(old.log)) by {
                reveal(clean);
            }
        }
        if !(old.h3s.conn.v_phase_spec() is Open) {
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_client_scid_spec(new.h3s.conn);
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_client_scid_spec(old.h3s.conn);
            lemma_judged_on(new.h3s.conn, old.h3s.conn);
        }
        lemma_said_kept(new.h3s.conn, old.h3s.conn, old.log);
        if old.h3s.conn.v_phase_spec() is Open {
            if exists|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) {
                let (now, p, o) = choose|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o);
                lemma_clean_sent(old, now, new, p, o);
            } else {
                lemma_rest_known(old, new);
                lemma_other_pkts(old, new);
                lemma_clean_kept(old, new);
            }
        }
        lemma_on_step(old, new);
    }
}

/// `h3_on` is a conjunct of each of these calls.
proof fn lemma_on_step(old: SpecQuicServer, new: SpecQuicServer)
    requires
        one_call(old, new),
        !(exists|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, now, r, new, ev)),
        !(exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, now, r, new, ev, p)),
    ensures
        h3_on(new),
{
    reveal(transmit_step);
    reveal(timeout_step);
    reveal(qs_reset_step);
    reveal(respond_step);
    reveal(send_body_step);
}

/// The calls that neither take a datagram, nor pump, nor send.
proof fn lemma_rest_known(old: SpecQuicServer, new: SpecQuicServer)
    requires
        why_so(false, (true, true), old),
        ({
            ||| exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev)
            ||| exists|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev)
            ||| app_call(old, new)
        }),
    ensures
        new.log == old.log,
        new.tls == old.tls,
        end_kept(old, new),
{
    if exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) {
        let (now, rand, ev) = choose|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev);
        lemma_timeout_known(false, (true, true), old, now, rand, new, ev);
    } else if exists|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) {
        let (d, now, ev) = choose|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev);
        lemma_reset_known(false, (true, true), old, d, now, new, ev);
    } else {
        lemma_app_known(false, (true, true), old, new);
    }
}

/// `accept` too.
pub proof fn lemma_unbroken_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams, q: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        unbroken(q),
{
    reveal(accepted_ok);
}

} // verus!
