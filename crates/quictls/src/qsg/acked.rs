//! What acknowledged a packet, across the server's calls (RFC 9002 A.7, master clause B8): while a connection is open, the ACK frames that
//! its recovery's history took are those of the packets entered in its log, one for one and in order (`acks_told`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::rans::*;
#[cfg(verus_keep_ghost)]
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::{is_tls, no_rx};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::log_ext;
#[allow(unused_imports)]
use crate::api_spec::qs_ensures::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_ran::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use crate::api_spec::qs_step::*;
#[allow(unused_imports)]
use crate::api_spec::qs_view::*;
#[allow(unused_imports)]
use crate::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use h3::message::SpecResponse;
#[allow(unused_imports)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::api::conn::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdRun;
#[allow(unused_imports)]
use quic::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use quic::datagram::{PathId, SpecOutDatagram};
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[allow(unused_imports)]
use quic::h3_server_api::SendError;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use quic::route::CidUpdate;
#[allow(unused_imports)]
use quic::tp::TransportParams;

verus! {

/// The ACK frames of entry `e`'s packet, if it is one taken.
pub open spec fn acks_at(e: TlsCall) -> Seq<(PacketKind, SpecAck)> {
    match e {
        TlsCall::Got { p, .. } => acks(of_kind(p.kind, p.frames)),
        _ => Seq::empty(),
    }
}

/// The ACK frames of the packets entered in the log, in order.
pub open spec fn acks_got(log: Seq<TlsCall>) -> Seq<(PacketKind, SpecAck)>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        acks_got(log.drop_last()) + acks_at(log.last())
    }
}

/// While the connection is open, its recovery took the ACK frames its log has.
pub open spec fn acks_told(q: SpecQuicServer) -> bool {
    q.h3s.conn.v_phase_spec() is Open ==> acked_by(q.h3s.conn.ld, acks_got(q.log))
}

/// The entries of `b` from the `i`th on.
#[verifier::spinoff_prover]
proof fn lemma_log_acks(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        i <= b.len(),
        acked_by(o, acks_got(b.take(i as int))),
        log_ran(o, n, b, i, now),
    ensures
        acked_by(n, acks_got(b)),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() == i {
        assert(b.take(i as int) =~= b);
        lemma_named_idle(o, n, acks_got(b));
    } else {
        let c = b.drop_last();
        let m = choose|m: LdRun| log_ran(o, m, c, i, now) && #[trigger] entry_ran(m, n, c, b.last(), now);
        assert(c.take(i as int) =~= b.take(i as int));
        lemma_log_acks(o, m, c, i, now);
        match b.last() {
            TlsCall::Got { p, seen, .. } => {
                lemma_named_frames(m, n, of_kind(p.kind, p.frames), now, ack_tp_in(c.take(seen as int)), acks_got(c));
            },
            _ => {
                lemma_named_idle(m, n, acks_got(c));
                assert(acks_got(c) + acks_at(b.last()) =~= acks_got(c));
            },
        }
    }
}

proof fn lemma_acks_ran(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        acks_told(a),
        ran(a, b, t),
    ensures
        acks_told(b),
{
    if b.h3s.conn.v_phase_spec() is Open {
        assert(b.log.take(a.log.len() as int) =~= a.log && a.log.len() <= b.log.len()) by {
            reveal(log_ext);
        }
        lemma_log_acks(a.h3s.conn.ld, b.h3s.conn.ld, b.log, a.log.len(), quic::api_spec::ld_run::clamped(t, a.h3s.conn.now));
    }
}

/// Entries of TLS's alone bring no ACK frame.
pub proof fn lemma_acks_no_rx(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        no_rx(a, b),
    ensures
        acks_got(b) == acks_got(a),
    decreases b.len(),
{
    reveal(no_rx);
    reveal(log_ext);
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(is_tls(b[b.len() - 1]));
        assert forall|i: int| a.len() <= i < c.len() implies is_tls(#[trigger] c[i]) by {
            assert(c[i] == b[i]);
        }
        lemma_acks_no_rx(a, c);
        assert(acks_got(c) + acks_at(b.last()) =~= acks_got(c));
    }
}

pub proof fn lemma_acks_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        acks_told(old),
        receive_step(old, d, path, now, r, new, ev),
    ensures
        acks_told(new),
{
    lemma_ran_receive(old, d, path, now, r, new, ev);
    lemma_acks_ran(old, new, now);
}

pub proof fn lemma_acks_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        acks_told(old),
        pump_step(old, now, r, new, ev, prog),
    ensures
        acks_told(new),
{
    if old.h3s.conn.v_phase_spec() is Open {
        let v1 = lemma_ran_pump(old, now, r, new, ev, prog);
        assert(acks_told(v1)) by {
            reveal(quic::conn::conn_ld_pumped);
            if v1.h3s.conn.ld != old.h3s.conn.ld {
                lemma_named_pumped(old.h3s.conn.ld, v1.h3s.conn.ld, old.h3s.conn.v_peer_mad_spec(), old.h3s.conn.v_phase_spec() is Closed, acks_got(old.log));
            }
        }
        lemma_acks_ran(v1, new, now);
    } else if new.h3s.conn.v_phase_spec() is Open {
        crate::closing::lemma_close_kept(old, new);
    }
}

pub proof fn lemma_acks_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        acks_told(q),
{
    let o = lemma_ran_accept(d, path, now, r, tp, q, ev);
    if q.h3s.conn.v_phase_spec() is Open {
        lemma_named_none(o);
        let a = q.log.take(1);
        assert(a.drop_last() =~= Seq::<TlsCall>::empty());
        assert(acks_got(a) =~= Seq::<(PacketKind, SpecAck)>::empty()) by {
            reveal_with_fuel(acks_got, 2);
        }
        lemma_log_acks(o, q.h3s.conn.ld, q.log, 1, now);
    }
}

pub proof fn lemma_acks_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        acks_told(old),
        timeout_step(old, now, rand, new, ev),
    ensures
        acks_told(new),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand) && h3s_conn_only(old.h3s, m)
        && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    if new.h3s.conn.v_phase_spec() is Open {
        lemma_unfold_v_phase_spec(old.h3s.conn);
        lemma_unfold_v_phase_spec(m.conn);
        lemma_named_timed(old.h3s.conn.ld, m.conn.ld, m.conn.v_ld_env(), m.conn.v_now_spec(), acks_got(old.log));
        assert(new.h3s.conn.ld == m.conn.ld);
    }
}

pub proof fn lemma_acks_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        acks_told(old),
        transmit_step(old, now, new, p, out),
    ensures
        acks_told(new),
{
    let i = qs_updated(old, now, p is Some);
    let m = lemma_tx_mid(old, now, new, p, out);
    if new.h3s.conn.v_phase_spec() is Open {
        lemma_named_sent(old.h3s.conn.ld, new.h3s.conn.ld, m.h3s.conn.v_peer_mad_spec(), acks_got(old.log));
        assert(i.log == old.log);
    }
}

pub proof fn lemma_acks_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        acks_told(old),
        qs_reset_step(old, tail, now, new, ev),
    ensures
        acks_told(new),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    lemma_unfold_v_phase_spec(old.h3s.conn);
    lemma_unfold_v_phase_spec(m.conn);
}

/// The poll of a transmit that left the connection open.
#[verifier::spinoff_prover]
proof fn lemma_tx_mid(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>) -> (m: SpecQuicServer)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        new.h3s.conn.v_phase_spec() is Open ==> {
            &&& old.h3s.conn.v_phase_spec() is Open
            &&& m.h3s.conn.ld == old.h3s.conn.ld
            &&& quic::api_spec::ld_run::ld_sent(m.h3s.conn.ld, new.h3s.conn.ld, m.h3s.conn.v_peer_mad_spec())
            &&& new.log == qs_updated(old, now, p is Some).log
        },
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    m
}

pub proof fn lemma_acks_cids(old: SpecQuicServer, new: SpecQuicServer, out: Seq<CidUpdate>)
    requires
        acks_told(old),
        qs_poll_cids_step(old, new, out),
    ensures
        acks_told(new),
{
    lemma_unfold_v_phase_spec(old.h3s.conn);
    lemma_unfold_v_phase_spec(new.h3s.conn);
}

pub proof fn lemma_acks_retire(old: SpecQuicServer, new: SpecQuicServer)
    requires
        acks_told(old),
        qs_retire_step(old, new),
    ensures
        acks_told(new),
{
    if old.h3s.conn.v_phase_spec() is Closed {
        crate::closing::lemma_close_kept(old, new);
    }
}

pub proof fn lemma_acks_respond(old: SpecQuicServer, id: u64, resp: SpecResponse, fin: bool, new: SpecQuicServer, ev: Seq<AppEvent>, r: Result<
    (),
    SendError,
>)
    requires
        acks_told(old),
        respond_step(old, id, resp, fin, new, ev, r),
    ensures
        acks_told(new),
{
    reveal(respond_step);
    reveal(h3s_step_send_response);
}

pub proof fn lemma_acks_body(old: SpecQuicServer, id: u64, data: Seq<u8>, fin: bool, new: SpecQuicServer, ev: Seq<AppEvent>, r: Result<
    usize,
    SendError,
>)
    requires
        acks_told(old),
        send_body_step(old, id, data, fin, new, ev, r),
    ensures
        acks_told(new),
{
    reveal(send_body_step);
    reveal(h3s_step_send_body);
}

pub proof fn lemma_acks_goaway(old: SpecQuicServer, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        acks_told(old),
        qs_goaway_step(old, new, ev),
    ensures
        acks_told(new),
{
    reveal(h3s_step_shutdown);
}

pub proof fn lemma_acks_end(old: SpecQuicServer, new: SpecQuicServer, now: u64)
    requires
        qs_end_step(old, new, now),
    ensures
        acks_told(new),
{
}

} // verus!
