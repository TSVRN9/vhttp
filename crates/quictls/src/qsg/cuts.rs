//! What one call made loss recovery do when it ended the connection (rans.rs has the calls that left it open): it took the frames of the packets
//! the call entered in the log, in order, the last packet's perhaps not to the end, for that packet may have ended the connection (`log_cut`).
//! Before them came at most steps no frame decides (`calm`), and after them none but spaces given up. So the probe timeout that a closing or
//! draining period is counted by (RFC 9000 §10.2) is the one those packets leave.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use super::rans::{ran, within};
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_acts::{is_tls, no_rx};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_held::{lemma_ext_refl, lemma_ext_trans, log_ext};
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_ran::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::{born_logged, rx_logged};
use crate::api_spec::qs_view::*;
use crate::glue::TlsCall;
use crate::shut::{call_at, still_call};
use h3::message::SpecResponse;
use quic::api::conn::*;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_now_spec, lemma_unfold_v_phase_spec};
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_path::*;
use quic::api_spec::ld_run::{clamped, LdRun};
use quic::api_spec::p4d_pipe::*;
use quic::datagram::{PathId, SpecPlain};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::rfc_conn::conn_took_logged;
use quic::route::CidUpdate;
use tls::flight::Level;

verus! {

/// If a call at `t`, or a part of it, took the open `a` to `b`, no longer open: loss recovery took the frames of the packets entered in the log
/// between, the last packet's perhaps not to the end.
#[verifier::opaque]
pub open spec fn cut(a: SpecQuicServer, b: SpecQuicServer, t: u64) -> bool {
    a.h3s.conn.v_phase_spec() is Open && !(b.h3s.conn.v_phase_spec() is Open) ==> {
        &&& log_ext(a.log, b.log)
        &&& log_cut(a.h3s.conn.ld, b.h3s.conn.ld, b.log, a.log.len(), clamped(t, a.h3s.conn.now))
    }
}

/// What a call does once the connection has ended: it takes no packet, and loss recovery no step a frame decides.
#[verifier::opaque]
pub open spec fn spent(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    !(a.h3s.conn.v_phase_spec() is Open) ==> {
        &&& !(b.h3s.conn.v_phase_spec() is Open)
        &&& log_ext(a.log, b.log)
        &&& none_got(b.log, a.log.len() as int)
        &&& ld_idle(a.h3s.conn.ld, b.h3s.conn.ld)
    }
}

/// The call at `t` that ended the connection `a`, to `b`.
#[verifier::opaque]
pub open spec fn ended_by(a: SpecQuicServer, b: SpecQuicServer, t: u64) -> bool {
    a.h3s.conn.v_phase_spec() is Open && !(b.h3s.conn.v_phase_spec() is Open) ==> {
        &&& log_ext(a.log, b.log)
        &&& exists|m: LdRun| #[trigger] calm(a.h3s.conn.ld, m) && log_cut(m, b.h3s.conn.ld, b.log, a.log.len(), clamped(t, a.h3s.conn.now))
    }
}

proof fn lemma_ext_take(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
    ensures
        a.len() <= b.len(),
        b.take(a.len() as int) == a,
{
    reveal(log_ext);
    assert(b.take(a.len() as int) =~= a);
}

/// Two parts of a call.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer, t: u64)
    requires
        ran(a, b, t),
        within(a, b, t),
        cut(a, b, t),
        cut(b, c, t),
        spent(b, c),
    ensures
        cut(a, c, t),
{
    reveal(cut);
    if a.h3s.conn.v_phase_spec() is Open && !(c.h3s.conn.v_phase_spec() is Open) {
        assert(log_ext(b.log, c.log)) by {
            reveal(spent);
        }
        lemma_ext_trans(a.log, b.log, c.log);
        lemma_ext_take(a.log, b.log);
        lemma_ext_take(b.log, c.log);
        let now = clamped(t, a.h3s.conn.now);
        if b.h3s.conn.v_phase_spec() is Open {
            assert(clamped(t, b.h3s.conn.now) == now);
            lemma_cut_cat(a.h3s.conn.ld, b.h3s.conn.ld, c.h3s.conn.ld, b.log, c.log, a.log.len(), now);
        } else {
            reveal(spent);
            lemma_cut_tail(a.h3s.conn.ld, b.h3s.conn.ld, c.h3s.conn.ld, b.log, c.log, a.log.len(), now);
        }
    }
}

/// What a call does once the connection has ended, in two parts.
#[verifier::spinoff_prover]
pub proof fn lemma_spent_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer)
    requires
        spent(a, b),
        spent(b, c),
    ensures
        spent(a, c),
{
    reveal(spent);
    if !(a.h3s.conn.v_phase_spec() is Open) {
        lemma_ext_trans(a.log, b.log, c.log);
        lemma_idle_cat(a.h3s.conn.ld, b.h3s.conn.ld, c.h3s.conn.ld);
        lemma_ext_take(b.log, c.log);
        lemma_ext_take(a.log, b.log);
        assert forall|k: int| a.log.len() <= k < c.log.len() implies !((#[trigger] c.log[k]) is Got) by {
            if k < b.log.len() {
                assert(c.log.take(b.log.len() as int)[k] == b.log[k]);
            }
        }
    }
}

proof fn lemma_no_rx_got(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        no_rx(a, b),
    ensures
        log_ext(a, b),
        none_got(b, a.len() as int),
{
    reveal(no_rx);
    assert forall|k: int| a.len() <= k < b.len() implies !((#[trigger] b[k]) is Got) by {
        assert(is_tls(b[k]));
    }
}

/// A step that enters no packet, and no frame decides.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_quiet(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        no_rx(a.log, b.log),
        ld_idle(a.h3s.conn.ld, b.h3s.conn.ld),
        b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open,
    ensures
        cut(a, b, t),
        spent(a, b),
{
    lemma_no_rx_got(a.log, b.log);
    reveal(cut);
    reveal(spent);
    let (o, now) = (a.h3s.conn.ld, clamped(t, a.h3s.conn.now));
    lemma_ext_take(a.log, b.log);
    lemma_idle_refl(o);
    lemma_ran_none(o, o, a.log, now);
    lemma_cut_ran(o, o, a.log, a.log.len(), now);
    lemma_cut_tail(o, o, b.h3s.conn.ld, a.log, b.log, a.log.len(), now);
}

/// `v_fed_kept`'s steps: TLS's and the glue's.
pub proof fn lemma_cut_fed(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        no_rx(a.log, b.log),
        v_fed_kept(b.h3s.conn, a.h3s.conn),
    ensures
        cut(a, b, t),
        spent(a, b),
{
    lemma_shed_idle(a.h3s.conn.ld, b.h3s.conn.ld);
    lemma_cut_quiet(a, b, t);
}

/// `settle`, after AEAD_LIMIT_REACHED's check.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_settle(s: SpecQuicServer, c: SpecQuicServer, m: SpecQuicServer, n: SpecQuicServer, now: u64, t: u64, ev: Seq<AppEvent>)
    requires
        qs_aead_close(s, c, now),
        m == (SpecQuicServer { stash: m.stash, ..c }),
        qs_ensures_settle(m, n, Seq::empty(), ev),
    ensures
        cut(s, n, t),
        spent(s, n),
{
    reveal(h3s_step_pump);
    crate::api_spec::qs_acts::lemma_no_rx_refl(s.log);
    lemma_idle_refl(s.h3s.conn.ld);
    assert(n.h3s.conn.ld == c.h3s.conn.ld);
    assert(c.h3s.conn.ld == s.h3s.conn.ld);
    lemma_cut_quiet(s, n, t);
}

/// The pipeline's pass of a datagram, which has moved the clock if it ended the connection.
#[verifier::spinoff_prover]
proof fn lemma_cut_pass(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, t: u64)
    requires
        rx_logged(a, b, d),
        b.h3s.conn == a.h3s.conn || b.h3s.conn.now == clamped(t, a.h3s.conn.now),
    ensures
        cut(a, b, t),
{
    super::logrx::lemma_rx_ext(a, b, d);
    reveal(cut);
    if a.h3s.conn.v_phase_spec() is Open && !(b.h3s.conn.v_phase_spec() is Open) {
        lemma_unfold_v_now_spec(b.h3s.conn);
        reveal(rx_logged);
        reveal(conn_cut);
    }
}

/// A datagram on a connection that has ended: loss recovery hears nothing of it.
#[verifier::spinoff_prover]
proof fn lemma_heard_spent(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(a, b, path, len, ps, e, now, rand),
        !(a.v_phase_spec() is Open),
    ensures
        ld_idle(a.ld, b.ld),
{
    let took = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] b.v_dgram_in(a, ps, took, e) && (b.v_phase_spec() is Open ==> b.v_dgram_took(
        a,
        path,
        ps,
        took,
    )) && conn_took_logged(a, b, path, len, now, ps, e, took);
    assert(forall|i: int| 0 <= i < took.len() ==> !#[trigger] took[i]) by {
        reveal(conn_took_logged);
        reveal(quic::conn::conn_marked);
    }
    assert(kinds_upto(a.ld, b.ld, ps, took, b.now, b.v_peer_ack_tp_spec())) by {
        reveal(conn_took_logged);
    }
    lemma_kinds_still(a.ld, b.ld, ps, took, b.now, b.v_peer_ack_tp_spec());
}

/// A refeed.
#[verifier::spinoff_prover]
proof fn lemma_cut_refeed(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
    ensures
        cut(a, b, now),
        spent(a, b),
{
    let (c0, c1) = (a.h3s.conn, b.h3s.conn);
    crate::shut::lemma_refeed_clock(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh);
    assert(c1 == c0 || c1.now == clamped(now, c0.now)) by {
        reveal(h3s_step_refeed_kp);
        lemma_unfold_v_now_spec(c0);
        lemma_unfold_v_now_spec(c1);
    }
    lemma_cut_pass(a, b, d, now);
    reveal(spent);
    if !(c0.v_phase_spec() is Open) {
        assert(b.log == a.log && !(c1.v_phase_spec() is Open)) by {
            reveal(rx_logged);
        }
        lemma_ext_refl(a.log);
        assert(ld_idle(c0.ld, c1.ld)) by {
            reveal(h3s_step_refeed_kp);
            let rx = rx_of_kp(c0, seq![None, None, a.keys[2]], a.kp, a.failed_lh, qs_nn(a), d, now).0;
            if c1 == c0 {
                lemma_idle_refl(c0.ld);
            } else {
                lemma_heard_spent(c0, c1, path, 0, rx.packets, rx.error, now, rand);
            }
        }
    }
}

} // verus!
