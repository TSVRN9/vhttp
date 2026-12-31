//! The connection that hears its client on one path alone has one RTT estimator and one controller (RFC 9002 A.1), across the server's
//! calls (`lone`); and what each call does to loss recovery is first steps no frame received makes, then those of the packets the
//! call entered in the log, each taken with its frames (`went`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::rans::*;
#[cfg(verus_keep_ghost)]
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::{is_tls, no_rx};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_gone::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::{lemma_ext_refl, log_ext};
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
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api::conn::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{
    lemma_unfold_v_ld_env, lemma_unfold_v_live, lemma_unfold_v_now_spec, lemma_unfold_v_peer_mad_spec, lemma_unfold_v_phase_spec,
};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[allow(unused_imports)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_marks::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_by, LdCause, LdRun};
use quic::api::ld_timer::LdEnv;
#[allow(unused_imports)]
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::SpecRecovery;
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
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{lemma_passes_keep, open_next_kp, pass_at, passes, PassCx};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::pass_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::accept_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::accept_failed;
#[cfg(verus_keep_ghost)]
use crate::cids::{accept_rx, lemma_accept_by};
#[cfg(verus_keep_ghost)]
use quic::conn::{lemma_rx_rec_steps_unfold, rx_rec_chain, rx_rec_ev_ok, RecSt, RxRecEv};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::did_one;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdAct;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::SpecKeyPhase;

verus! {

/// Loss recovery has path `p`'s estimator alone while the connection is open, and a datagram kept came on `p`.
pub open spec fn lone(q: SpecQuicServer, p: PathId) -> bool {
    &&& q.h3s.conn.v_phase_spec() is Open ==> homed(q.h3s.conn.ld, path_slot(p))
    &&& q.stash matches Some((_, x)) ==> x == p
}

/// Loss recovery from `a` to `b`, still open, by one call at `t`.
pub open spec fn went(a: SpecQuicServer, b: SpecQuicServer, t: u64) -> bool {
    b.h3s.conn.v_phase_spec() is Open ==> {
        &&& a.h3s.conn.v_phase_spec() is Open
        &&& log_ext(a.log, b.log)
        &&& exists|m: LdRun| #[trigger] calm(a.h3s.conn.ld, m) && log_ran(m, b.h3s.conn.ld, b.log, a.log.len(), clamped(t, a.h3s.conn.now))
    }
}

/// So by a call that hears, which declares nothing lost before the packets it enters.
pub open spec fn heard_on(a: SpecQuicServer, b: SpecQuicServer, t: u64) -> bool {
    b.h3s.conn.v_phase_spec() is Open ==> {
        &&& a.h3s.conn.v_phase_spec() is Open
        &&& log_ext(a.log, b.log)
        &&& exists|m: LdRun| #[trigger] calm(a.h3s.conn.ld, m) && log_ran(m, b.h3s.conn.ld, b.log, a.log.len(), clamped(t, a.h3s.conn.now))
            && lossless(m, a.h3s.conn.ld.steps.len() as int) && mads_by(m, a.h3s.conn.ld.steps.len() as int, ack_tp_in(a.log).mad)
        // RFC 9002 §7.7: a packet processed gives a new burst, and nothing else does.
        &&& b.h3s.conn.rs is Some && got_new(a.log, b.log) ==> renewed(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int)
        &&& b.h3s.conn.rs is Some && !got_new(a.log, b.log) ==> !renewed(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int)
    }
}

/// The loss detection timer's steps from `a` to `b` were by the environment `e`: the spaces in use, the client's max_ack_delay and the active
/// path, all as `b` tells them; and where a probe may go out, that path has room (RFC 9000 §8.1).
pub open spec fn timed_by(a: SpecQuicServer, b: SpecQuicServer, e: LdEnv) -> bool {
    &&& ld_by(a.h3s.conn.ld, b.h3s.conn.ld, LdCause::Timer { e, t: b.h3s.conn.now })
    &&& e.live.len() == 3
    &&& e.live[0] == !given_up(a.h3s.conn.ld.now_state(), PacketKind::Initial)
    &&& e.live[1] == !given_up(a.h3s.conn.ld.now_state(), PacketKind::Handshake)
    &&& e.live[2] == (b.tls.hs.phase is Complete)
    &&& e.mad == ack_tp_in(b.log).mad
    &&& b.h3s.conn.ld.now_state().v.rtt.contains_key(e.active)
    &&& quic::conn::let_out(a.h3s.conn, e)
    // RFC 9002 §7.7: the timer gave a new burst if it declared a loss or a PTO, and else none.
    &&& b.h3s.conn.ld.now_state().v.burst_sent == if quic::api_spec::ld_out::ran_out(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int) { 0 } else { a.h3s.conn.ld.now_state().v.burst_sent }
}

/// From `a` to `b`, still open, a PTO expired only by the timer, and none but the timer gave a new burst.
#[verifier::opaque]
pub open spec fn fired_right(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    b.h3s.conn.v_phase_spec() is Open ==> unfired(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int) && !renewed(
        b.h3s.conn.ld,
        a.h3s.conn.ld.steps.len() as int,
    ) || exists|e: LdEnv| #[trigger] timed_by(a, b, e)
}

/// `b` is where `a` went by steps that no frame received makes and that give up no space, and a loss among them was found by `b`'s time.
pub open spec fn still(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open && calm(a.h3s.conn.ld, b.h3s.conn.ld) && lost_right(
        b.h3s.conn.ld,
        a.h3s.conn.ld.steps.len() as int,
        b.h3s.conn.now,
    ) && fired_right(a, b) && mads_by(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int, ack_tp_in(a.log).mad) && marks_last(
        b.h3s.conn.ld,
        a.h3s.conn.ld.steps.len() as int,
    )
}

/// From `a` to `b`, still open, no PTO expired, and the backoff was reset by ACKs just when they acknowledged a packet in flight.
pub open spec fn reset_right(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open && (quic::api_spec::ld_run::ld_ok(b.h3s.conn.ld) ==> paired(
        a.h3s.conn.ld,
        b.h3s.conn.ld,
    ))
}

/// So the log still tells which spaces are gone.
pub proof fn lemma_gone_still(a: SpecQuicServer, b: SpecQuicServer)
    requires
        still(a, b),
        b.log == a.log,
        b.tls == a.tls,
        gone_told(a),
    ensures
        gone_told(b),
{
    reveal(gone_told);
    if b.h3s.conn.v_phase_spec() is Open {
        let (o, n) = (a.h3s.conn.ld, b.h3s.conn.ld);
        reveal(calm);
        quic::api_spec::ld_run::lemma_grew_refl(o);
        quic::api_spec::ld_after::lemma_before(o, o, n);
        let (i, j) = (o.steps.len() as int, n.steps.len() as int);
        lemma_gone_range(n, i, j, PacketKind::Initial);
        lemma_gone_range(n, i, j, PacketKind::Handshake);
        quic::api_spec::ld_last::lemma_sized(n, j);
    }
}

/// The calls that hear say it of what they leave.
pub proof fn lemma_gone_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        gone_told(new),
{
    reveal(receive_step);
}

pub proof fn lemma_gone_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        gone_told(new),
{
    reveal(pump_step);
}

pub proof fn lemma_gone_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        gone_told(q),
{
    reveal(accepted_ok);
}

proof fn lemma_went_ran(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        ran(a, b, t),
    ensures
        went(a, b, t),
        heard_on(a, b, t),
{
    lemma_calm_refl(a.h3s.conn.ld);
    lemma_lossless_none(a.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int);
    lemma_mads_none(a.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int, ack_tp_in(a.log).mad);
}

/// A call that enters nothing in the log.
proof fn lemma_went_calm(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        b.log == a.log,
        b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open && calm(a.h3s.conn.ld, b.h3s.conn.ld),
    ensures
        went(a, b, t),
{
    lemma_ext_refl(a.log);
    lemma_idle_refl(b.h3s.conn.ld);
    lemma_ran_none(b.h3s.conn.ld, b.h3s.conn.ld, b.log, clamped(t, a.h3s.conn.now));
}

/// A call that takes no step.
proof fn lemma_went_same(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        b.log == a.log,
        b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open && b.h3s.conn.ld == a.h3s.conn.ld,
    ensures
        went(a, b, t),
        still(a, b),
{
    lemma_calm_refl(a.h3s.conn.ld);
    if b.h3s.conn.v_phase_spec() is Open {
        lemma_late_none(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int, b.h3s.conn.now);
        lemma_unfired_none(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int);
        lemma_unrenewed_none(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int);
        lemma_mads_none(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int, ack_tp_in(a.log).mad);
        lemma_marks_none(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int);
    }
    reveal(fired_right);
    lemma_went_calm(a, b, t);
}

// ---- receive -------------------------------------------------------------------------------------------------------------

/// The slot's estimator is `p`'s alone, and the connection has a recovery.
spec fn has_one(q: SpecQuicServer, p: PathId) -> bool {
    q.h3s.conn.rs is Some && homed(q.h3s.conn.ld, path_slot(p))
}

/// TLS's steps and the glue's.
proof fn lemma_one_fed(a: SpecQuicServer, b: SpecQuicServer, p: PathId)
    requires
        has_one(a, p),
        v_fed_kept(b.h3s.conn, a.h3s.conn),
    ensures
        has_one(b, p),
{
    reveal(quic::api_spec::conn_on::conn_on);
    lemma_homed_shed(a.h3s.conn.ld, b.h3s.conn.ld, path_slot(p));
}

/// One further pass over a datagram, event by event of loss recovery (quic's `lemma_homed_datagram`, for any pass).
proof fn lemma_homed_pass(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>, first: bool)
    requires
        a.rs is Some,
        homed(a.ld, path_slot(path)),
        conn_step_pass(a, b, path, len, packets, error, now, rand, first),
    ensures
        homed(b.ld, path_slot(path)),
        b.rs is Some,
{
    reveal(quic::conn::conn_rec_kept);
    let (w, req) = (b.v_rx_paths(a, len as nat, rand), b.v_rx_rec_req(a, path));
    let (t0, tp) = (b.v_now_spec(), a.v_peer_ack_tp_spec());
    let ps = quic::conn::paths_in(w, first);
    lemma_rx_rec_steps_unfold(a.rs, b.rs, a.ld, b.ld, path, packets, t0, tp, req, ps);
    let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(RecSt { v: a.rs->0, ld: a.ld, active: ps.a.active_spec() }, RecSt { v: b.rs->0, ld: b.ld, active: ps.b.active_spec() },
        evs, t, path, packets, t0, tp, ps.a.active_spec(), req) && quic::conn::rx_paths_ok(ps, evs, path, packets, t0, tp);
    lemma_homed_evs(t, evs, evs.len() as int, path, packets, t0, tp, ps.a.active_spec());
}

proof fn lemma_homed_ev(o: RecSt, n: RecSt, e: RxRecEv, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId)
    requires
        homed(o.ld, path_slot(path)),
        rx_rec_ev_ok(o, n, e, path, packets, now, tp, at),
    ensures
        homed(n.ld, path_slot(path)),
{
    let z = path_slot(path);
    match e {
        RxRecEv::AddPath(q) => {
            if did_one(o.ld, n.ld, LdAct::Path { q: z }) {
                lemma_homed_one(o.ld, n.ld, LdAct::Path { q: z }, z);
            } else {
                lemma_homed_one(o.ld, n.ld, LdAct::Reset { q: z }, z);
            }
        },
        RxRecEv::DiscardInitial(i) => lemma_homed_one(o.ld, n.ld, LdAct::Discard { k: PacketKind::Initial }, z),
        RxRecEv::Ack(i, j) => {
            let ack = quic::conn::rx_frame(packets, i, j)->0->Ack_0;
            let k = packets[i as int].kind;
            quic::api_spec::ld_named::lemma_ack_acts(o.ld, n.ld, k, ack, clamped(now, o.ld.now_state().clock), tp.mad);
            lemma_homed_on(o.ld, n.ld, z);
        },
        RxRecEv::Challenge(i, j) => {},
        RxRecEv::Validated(q, i, j) => lemma_homed_one(o.ld, n.ld, LdAct::Reset { q: path_slot(q) }, z),
        RxRecEv::Burst(i) => lemma_homed_one(o.ld, n.ld, LdAct::Burst, z),
        RxRecEv::Moved(i, j) => {},
    }
}

proof fn lemma_homed_evs(t: Seq<RecSt>, evs: Seq<RxRecEv>, x: int, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId)
    requires
        t.len() == evs.len() + 1,
        0 <= x <= evs.len(),
        homed(t[0].ld, path_slot(path)),
        forall|x: int| 0 <= x < evs.len() ==> rx_rec_ev_ok(t[x], t[x + 1], #[trigger] evs[x], path, packets, now, tp, at),
    ensures
        homed(t[x].ld, path_slot(path)),
    decreases x,
{
    if x > 0 {
        lemma_homed_evs(t, evs, x - 1, path, packets, now, tp, at);
        assert(rx_rec_ev_ok(t[x - 1], t[x - 1 + 1], evs[x - 1], path, packets, now, tp, at));
        lemma_homed_ev(t[x - 1], t[x], evs[x - 1], path, packets, now, tp, at);
    }
}

/// The passes over the packets behind the first in error.
proof fn lemma_homed_passes(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        m.rs is Some,
        homed(m.ld, path_slot(w.path)),
    ensures
        n.rs is Some,
        homed(n.ld, path_slot(w.path)),
{
    let inv = |x: SpecConn| x.rs is Some && homed(x.ld, path_slot(w.path));
    assert forall|a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, k, g, b) implies inv(b) by {
        let r = open_next_kp(w, z, k, g);
        lemma_homed_pass(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

proof fn lemma_one_first(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        has_one(a, path),
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
    ensures
        has_one(b, path),
{
    let (c0, c2) = (a.h3s.conn, b.h3s.conn);
    reveal(h3s_step_receive_kp);
    let x = rx_of_kp(c0, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now);
    let w = pass_cx(c0, a.keys, qs_nn(a), d, path, now, rand);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] quic::api_spec::pipe_step::pipe_mid(w, c0, x.0, x.1, x.2, m, c1, c2, b.kp, b.failed_lh);
    lemma_homed_datagram(c0, m, path, d.len() as usize, x.0.packets, x.0.error, now, rand);
    lemma_homed_passes(w, m, x.0.end, x.1, x.2, c1, b.kp, b.failed_lh);
}

proof fn lemma_one_refeed(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        has_one(a, path),
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
    ensures
        has_one(b, path),
{
    let (c0, c1) = (a.h3s.conn, b.h3s.conn);
    reveal(h3s_step_refeed_kp);
    let rx = rx_of_kp(c0, seq![None, None, a.keys[2]], a.kp, a.failed_lh, qs_nn(a), d, now).0;
    if c1 != c0 && c1.v_phase_spec() is Open {
        quic::api_spec::conn_on::lemma_timed_datagram(c0, c1, path, quic::api_spec::pipe_step::again_len(c0, path, d), rx.packets, rx.error, now, rand);
    }
    if c1 != c0 {
        lemma_homed_datagram(c0, c1, path, quic::api_spec::pipe_step::again_len(c0, path, d), rx.packets, rx.error, now, rand);
    }
}

/// `settle`, after AEAD_LIMIT_REACHED's check.
proof fn lemma_one_settle(s: SpecQuicServer, c: SpecQuicServer, m: SpecQuicServer, n: SpecQuicServer, now: u64, a0: Seq<AppEvent>, a1: Seq<AppEvent>, p: PathId)
    requires
        has_one(s, p),
        qs_aead_close(s, c, now),
        m == (SpecQuicServer { stash: m.stash, ..c }),
        qs_ensures_settle(m, n, a0, a1),
    ensures
        has_one(n, p),
{
    reveal(h3s_step_pump);
}

#[verifier::spinoff_prover]
proof fn lemma_one_mid(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        has_one(old, path),
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        has_one(new, path),
{
    lemma_one_first(old, s1, d, path, now, r.conn);
    lemma_one_fed(s1, s2, path);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_one_refeed(s2, s2b, d, path, now, r.refeed);
        lemma_one_fed(s2b, s3, path);
    }
    lemma_one_settle(s3, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, now, Seq::empty(), ev, path);
}

/// `receive`, on the one path.
#[verifier::spinoff_prover]
pub proof fn lemma_went_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        old.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.rs is Some,
    ensures
        went(old, new, now),
        heard_on(old, new, now),
        reset_right(old, new),
        lone(old, path) ==> lone(new, path),
        old.h3s.conn.v_phase_spec() is Open && lone(old, path) ==> homed(new.h3s.conn.ld, path_slot(path)),
{
    lemma_ran_receive(old, d, path, now, r, new, ev);
    lemma_went_ran(old, new, now);
    if new.h3s.conn.v_phase_spec() is Open && quic::api_spec::ld_run::ld_ok(new.h3s.conn.ld) {
        lemma_ran_paired(old.h3s.conn.ld, new.h3s.conn.ld, new.log, old.log.len(), clamped(now, old.h3s.conn.now));
    }
    if lone(old, path) {
        assert(new.stash matches Some((_, x)) ==> x == path) by {
            reveal(receive_step);
        }
    }
    if lone(old, path) && old.h3s.conn.v_phase_spec() is Open {
        assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
            s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
            reveal(receive_step);
        }
        let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
            s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        lemma_one_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    }
}

// ---- pump ----------------------------------------------------------------------------------------------------------------

#[verifier::spinoff_prover]
proof fn lemma_one_stash(v2: SpecQuicServer, v3: SpecQuicServer, v4: SpecQuicServer, now: u64, r: SpecRand, ev: Seq<AppEvent>, path: PathId)
    requires
        has_one(v2, path),
        v2.stash matches Some((_, x)) ==> x == path,
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        has_one(v4, path),
{
    reveal(pump_refeed);
    reveal(h3s_step_pump);
    if v3 != (SpecQuicServer { stash: v3.stash, ..v2 }) {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_one_refeed(v2, s2b, d, path, now, r.refeed);
        lemma_one_fed(s2b, s3, path);
        lemma_one_settle(s3, v3, v3, v4, now, Seq::empty(), ev, path);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_one_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat), path: PathId)
    requires
        pump_step(old, now, r, new, ev, prog),
        old.h3s.conn.v_phase_spec() is Open,
        old.h3s.conn.rs is Some,
        lone(old, path),
    ensures
        has_one(new, path),
{
    reveal(pump_step);
    let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
        pump_mid(old, now, r, new, ev, v1, v2, v3);
    assert(has_one(v1, path)) by {
        quic::api_spec::conn_on::lemma_on_backlog(old.h3s.conn, v1.h3s.conn);
        reveal(quic::api_spec::conn_on::conn_on);
        reveal(quic::conn::conn_ld_pumped);
        if v1.h3s.conn.ld != old.h3s.conn.ld {
            lemma_homed_pumped(old.h3s.conn.ld, v1.h3s.conn.ld, old.h3s.conn.v_peer_mad_spec(), path_slot(path));
        }
    }
    assert(v_fed_kept(v2.h3s.conn, v1.h3s.conn)) by {
        reveal(pump_feed);
        super::inv::lemma_kept_refl(v1.h3s.conn);
    }
    lemma_one_fed(v1, v2, path);
    lemma_one_stash(v2, v3, new, now, r, ev, path);
}

#[verifier::spinoff_prover]
pub proof fn lemma_went_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
        old.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.rs is Some,
    ensures
        went(old, new, now),
        heard_on(old, new, now),
        reset_right(old, new),
        forall|p: PathId| #[trigger] lone(old, p) ==> lone(new, p),
{
    assert(new.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.v_phase_spec() is Open) by {
        reveal(pump_step);
    }
    assert(new.stash == old.stash || new.stash is None) by {
        reveal(pump_step);
    }
    if old.h3s.conn.v_phase_spec() is Open {
        let v1 = lemma_ran_pump(old, now, r, new, ev, prog);
        if new.h3s.conn.v_phase_spec() is Open {
            assert(calm(old.h3s.conn.ld, v1.h3s.conn.ld)) by {
                reveal(quic::conn::conn_ld_pumped);
                lemma_calm_refl(old.h3s.conn.ld);
                if v1.h3s.conn.ld != old.h3s.conn.ld {
                    lemma_calm_pumped(old.h3s.conn.ld, v1.h3s.conn.ld, old.h3s.conn.v_peer_mad_spec());
                }
            }
            assert(lossless(v1.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int)) by {
                reveal(quic::conn::conn_ld_pumped);
                lemma_lossless_none(old.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int);
                if v1.h3s.conn.ld != old.h3s.conn.ld {
                    lemma_lossless_pumped(old.h3s.conn.ld, v1.h3s.conn.ld, old.h3s.conn.v_peer_mad_spec());
                }
            }
            assert(mads_by(v1.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int, ack_tp_in(old.log).mad)) by {
                assert(old.h3s.conn.v_peer_mad_spec() == ack_tp_in(old.log).mad) by {
                    reveal(pump_step);
                    reveal(timer_told);
                }
                reveal(quic::conn::conn_ld_pumped);
                lemma_mads_none(old.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int, ack_tp_in(old.log).mad);
                if v1.h3s.conn.ld != old.h3s.conn.ld {
                    lemma_mads_pumped(old.h3s.conn.ld, v1.h3s.conn.ld, old.h3s.conn.v_peer_mad_spec());
                }
            }
            assert(old.h3s.conn.ld.steps.len() <= v1.h3s.conn.ld.steps.len()) by {
                reveal(calm);
                reveal(LdRun::grew);
            }
            if new.h3s.conn.rs is Some && got_new(old.log, new.log) {
                quic::api_spec::ld_run::lemma_grew_refl(new.h3s.conn.ld);
                lemma_renewed_on(new.h3s.conn.ld, new.h3s.conn.ld, v1.h3s.conn.ld.steps.len() as int, old.h3s.conn.ld.steps.len() as int);
            } else if new.h3s.conn.rs is Some {
                assert(!renewed(v1.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int)) by {
                    reveal(quic::conn::conn_ld_pumped);
                    lemma_unrenewed_none(old.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int);
                    if v1.h3s.conn.ld != old.h3s.conn.ld {
                        lemma_unrenewed_pumped(old.h3s.conn.ld, v1.h3s.conn.ld, old.h3s.conn.v_peer_mad_spec());
                    }
                }
                lemma_ran_grew(v1.h3s.conn.ld, new.h3s.conn.ld, new.log, v1.log.len(), clamped(now, v1.h3s.conn.now));
                lemma_unrenewed_cat(v1.h3s.conn.ld, new.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int);
            }
            if quic::api_spec::ld_run::ld_ok(new.h3s.conn.ld) {
                assert(paired(old.h3s.conn.ld, v1.h3s.conn.ld)) by {
                    reveal(quic::conn::conn_ld_pumped);
                    lemma_paired_refl(old.h3s.conn.ld);
                    if v1.h3s.conn.ld != old.h3s.conn.ld {
                        lemma_paired_pumped(old.h3s.conn.ld, v1.h3s.conn.ld, old.h3s.conn.v_peer_mad_spec());
                    }
                }
                lemma_ran_paired(v1.h3s.conn.ld, new.h3s.conn.ld, new.log, old.log.len(), clamped(now, old.h3s.conn.now));
                lemma_paired_trans(old.h3s.conn.ld, v1.h3s.conn.ld, new.h3s.conn.ld);
            }
        }
        assert forall|p: PathId| #[trigger] lone(old, p) implies lone(new, p) by {
            lemma_one_pump(old, now, r, new, ev, prog, p);
        }
    }
}

// ---- the other calls -----------------------------------------------------------------------------------------------------

#[verifier::spinoff_prover]
pub proof fn lemma_went_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        lone(q, path),
{
    assert(exists|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2)) by {
        reveal(accepted_ok);
    }
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    assert(has_one(s1, path)) by {
        lemma_one_born(d, path, now, r.conn, tp, k, c);
    }
    lemma_one_fed(s1, s2, path);
    reveal(h3s_step_pump);
}

pub(super) proof fn lemma_one_born(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn)
    requires
        quic::api_spec::pipe_step::accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
    ensures
        c.rs is Some,
        homed(c.ld, path_slot(path)),
{
    let x = lemma_accept_by(d, path, now, rand, tp, k, c);
    reveal(quic::api_spec::pipe_step::accept_datagram_step);
    let rx = accept_rx(d, k);
    lemma_homed_new(path_slot(path));
    lemma_homed_datagram(x.c0, x.m, path, d.len() as usize, rx.packets, rx.error, now, rand);
    lemma_homed_passes(accept_cx(d, path, now, rand, k, x.nn), x.m, rx.end, None, accept_failed(d, k), c, x.kp, x.f);
}

/// What the timer goes by.
proof fn lemma_timer_env(old: SpecQuicServer, c: SpecConn, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_timeout(old.h3s.conn, c, now, rand),
        old.h3s.conn.v_phase_spec() is Open,
        timer_told(old),
    ensures
        ({
            let (e, s) = (c.v_ld_env(), old.h3s.conn.ld.now_state());
            &&& e.live.len() == 3
            &&& e.live[0] == !given_up(s, PacketKind::Initial)
            &&& e.live[1] == !given_up(s, PacketKind::Handshake)
            &&& e.live[2] == (old.tls.hs.phase is Complete)
            &&& e.mad == ack_tp_in(old.log).mad
        }),
{
    let o = old.h3s.conn;
    reveal(timer_told);
    lemma_unfold_v_ld_env(c);
    lemma_unfold_v_peer_mad_spec(o);
    lemma_unfold_v_peer_mad_spec(c);
    lemma_unfold_v_live(o, PacketKind::Initial);
    lemma_unfold_v_live(c, PacketKind::Initial);
    lemma_unfold_v_live(o, PacketKind::Handshake);
    lemma_unfold_v_live(c, PacketKind::Handshake);
    lemma_unfold_v_live(o, PacketKind::OneRtt);
    lemma_unfold_v_live(c, PacketKind::OneRtt);
}

pub proof fn lemma_went_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        still(old, new),
        new.h3s.conn.v_phase_spec() is Open ==> new.h3s.conn.now == clamped(now, old.h3s.conn.now),
        new.h3s.conn.v_phase_spec() is Open ==> exists|e: LdEnv| #[trigger] timed_by(old, new, e),
        went(old, new, now),
        forall|p: PathId| #[trigger] lone(old, p) ==> lone(new, p),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand) && h3s_conn_only(old.h3s, m)
        && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    if new.h3s.conn.v_phase_spec() is Open {
        lemma_unfold_v_phase_spec(old.h3s.conn);
        lemma_unfold_v_phase_spec(m.conn);
        assert(new.h3s.conn.ld == m.conn.ld);
        lemma_calm_timed(old.h3s.conn.ld, m.conn.ld, m.conn.v_ld_env(), m.conn.v_now_spec());
        lemma_unfold_v_now_spec(old.h3s.conn);
        lemma_unfold_v_now_spec(m.conn);
        assert(new.h3s.conn.now == m.conn.now);
        lemma_late_timed(old.h3s.conn.ld, m.conn.ld, m.conn.v_ld_env(), m.conn.v_now_spec());
        lemma_timer_env(old, m.conn, now, rand);
        lemma_mads_timed(old.h3s.conn.ld, m.conn.ld, m.conn.v_ld_env(), m.conn.v_now_spec(), ack_tp_in(old.log).mad);
        lemma_marks_timed(old.h3s.conn.ld, m.conn.ld, m.conn.v_ld_env(), m.conn.v_now_spec());
        assert forall|p: PathId| #[trigger] lone(old, p) implies lone(new, p) by {
            lemma_homed_timed(old.h3s.conn.ld, m.conn.ld, m.conn.v_ld_env(), m.conn.v_now_spec(), path_slot(p));
        }
        assert(timed_by(old, new, m.conn.v_ld_env())) by {
            quic::conn::lemma_let_before(old.h3s.conn, m.conn, m.conn.v_ld_env());
        }
    }
    assert(fired_right(old, new)) by {
        reveal(fired_right);
    }
    lemma_went_calm(old, new, now);
}

pub proof fn lemma_went_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        still(old, new),
        new.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.v_phase_spec() is Open && calm(old.h3s.conn.ld, new.h3s.conn.ld),
        new.h3s.conn.v_phase_spec() is Open ==> forall|t: u64| #[trigger] lost_right(new.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int, t),
        new.h3s.conn.v_phase_spec() is Open ==> unfired(new.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int),
        // RFC 9002 §6.2.4: a packet is given up only before the poll sends any.
        new.h3s.conn.v_phase_spec() is Open ==> forall|v: int| old.h3s.conn.ld.steps.len() <= v < new.h3s.conn.ld.steps.len() && (#[trigger] new.h3s.conn.ld.steps[v]).act is Evicted
            ==> quic::api_spec::ld_run::sents(new.h3s.conn.ld.steps.take(v)) == quic::api_spec::ld_run::sents(old.h3s.conn.ld.steps),
        // ... and no step of a poll reports a packet or fires a probe timeout.
        new.h3s.conn.v_phase_spec() is Open ==> forall|v: int| old.h3s.conn.ld.steps.len() <= v < new.h3s.conn.ld.steps.len() ==> !((#[trigger] new.h3s.conn.ld.steps[v]).act is Acked)
            && !(new.h3s.conn.ld.steps[v].act is Lost) && !(new.h3s.conn.ld.steps[v].act is Pto),
        // ... and by none that sends nothing.
        new.h3s.conn.v_phase_spec() is Open && p is None ==> forall|v: int| old.h3s.conn.ld.steps.len() <= v < new.h3s.conn.ld.steps.len() ==> !((#[trigger] new.h3s.conn.ld.steps[v]).act is Evicted),
        // RFC 9002 §7.7: a poll gives no new burst.
        new.h3s.conn.v_phase_spec() is Open ==> !renewed(new.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int),
        // RFC 9002 §7.8: only a poll that sent nothing marks the window.
        new.h3s.conn.v_phase_spec() is Open && p is Some ==> unmarked(new.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int),
        new.log == old.log,
        forall|p: PathId| #[trigger] lone(old, p) ==> lone(new, p),
{
    reveal(fired_right);
    let m = super::acked::lemma_tx_mid(old, now, new, p, out);
    let none = p is None;
    if new.h3s.conn.v_phase_spec() is Open {
        let mad = m.h3s.conn.v_peer_mad_spec();
        lemma_calm_sent(old.h3s.conn.ld, new.h3s.conn.ld, mad, p is None);
        assert forall|v: int| old.h3s.conn.ld.steps.len() <= v < new.h3s.conn.ld.steps.len() && (#[trigger] new.h3s.conn.ld.steps[v]).act is Evicted implies
            quic::api_spec::ld_run::sents(new.h3s.conn.ld.steps.take(v)) == quic::api_spec::ld_run::sents(old.h3s.conn.ld.steps) by {
            reveal(quic::api_spec::ld_run::ld_polled);
        }
        assert forall|v: int| old.h3s.conn.ld.steps.len() <= v < new.h3s.conn.ld.steps.len() implies !((#[trigger] new.h3s.conn.ld.steps[v]).act is Acked)
            && !(new.h3s.conn.ld.steps[v].act is Lost) && !(new.h3s.conn.ld.steps[v].act is Pto) by {
            reveal(quic::api_spec::ld_run::ld_polled);
        }
        if p is None {
            assert forall|v: int| old.h3s.conn.ld.steps.len() <= v < new.h3s.conn.ld.steps.len() implies !((#[trigger] new.h3s.conn.ld.steps[v]).act is Evicted) by {
                reveal(quic::api_spec::ld_run::ld_polled);
                reveal(quic::api_spec::ld_run::unevicted);
            }
        }
        lemma_unfired_sent(old.h3s.conn.ld, new.h3s.conn.ld, mad, p is None);
        lemma_unrenewed_polled(old.h3s.conn.ld, new.h3s.conn.ld, mad, p is None);
        assert(mad == ack_tp_in(old.log).mad) by {
            reveal(transmit_step);
            reveal(timer_told);
        }
        lemma_mads_sent(old.h3s.conn.ld, new.h3s.conn.ld, mad, p is None);
        lemma_marks_polled(old.h3s.conn.ld, new.h3s.conn.ld, mad, p is None);
        assert forall|t: u64| #[trigger] lost_right(new.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int, t) by {
            lemma_late_sent(old.h3s.conn.ld, new.h3s.conn.ld, mad, t, p is None);
        }
        assert forall|p: PathId| #[trigger] lone(old, p) implies lone(new, p) by {
            lemma_homed_sent(old.h3s.conn.ld, new.h3s.conn.ld, mad, path_slot(p), none);
        }
    }
}

/// A poll that sent nothing leaves the window's mark right (RFC 9002 §7.8), on the one path there is.
pub proof fn lemma_went_spent(old: SpecQuicServer, now: u64, new: SpecQuicServer)
    requires
        transmit_step(old, now, new, None, Seq::empty()),
        new.h3s.conn.v_phase_spec() is Open,
        lone(old, 0),
        quic::api_spec::ld_run::ld_ok(new.h3s.conn.ld),
    ensures
        quic::api::recovery::rec_limited(new.h3s.conn.ld.now_state().v, 0),
{
    lemma_went_transmit(old, now, new, None, Seq::empty());
    assert(lone(new, 0));
    lemma_spent_qs(old, now, new);
    let r = new.h3s.conn.ld;
    assert(path_slot(0) == 0);
    quic::api_spec::ld_path::lemma_homed(r, 0, r.steps.len() as int);
}

/// Path `q`'s mark is right and every other path's is up (RFC 9002 §7.8).
pub open spec fn one_marked(v: SpecRecovery, q: PathId) -> bool {
    quic::api::recovery::rec_limited(v, q) && quic::api_spec::conn_paths::others_limited(v, q)
}

/// A transmit that returns nothing leaves at most one path's mark down, and that one right.
pub proof fn lemma_went_marked(old: SpecQuicServer, now: u64, new: SpecQuicServer)
    requires
        transmit_step(old, now, new, None, Seq::empty()),
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        exists|q: PathId| #[trigger] one_marked(new.h3s.conn.ld.now_state().v, q),
{
    lemma_spent_qs(old, now, new);
}

proof fn lemma_spent_qs(old: SpecQuicServer, now: u64, new: SpecQuicServer)
    requires
        transmit_step(old, now, new, None, Seq::empty()),
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        exists|q: PathId| #[trigger] one_marked(new.h3s.conn.ld.now_state().v, q),
{
    hide(h3s_step_transmit);
    let m = lemma_spent_tls(old, now, new);
    lemma_spent_h3s(m.h3s, new.h3s, now);
}

proof fn lemma_spent_tls(old: SpecQuicServer, now: u64, new: SpecQuicServer) -> (m: SpecQuicServer)
    requires
        transmit_step(old, now, new, None, Seq::empty()),
    ensures
        h3s_step_transmit(m.h3s, new.h3s, now, None),
{
    hide(h3s_step_transmit);
    hide(qs_aead_close);
    reveal(transmit_step);
    let i = qs_updated(old, now, false);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, None, Seq::empty());
    lemma_spent_kp(m, now, new);
    m
}

proof fn lemma_spent_kp(m: SpecQuicServer, now: u64, new: SpecQuicServer)
    requires
        qs_tx_kp(m, now, new, None, Seq::empty()),
    ensures
        h3s_step_transmit(m.h3s, new.h3s, now, None),
{
    hide(h3s_step_transmit);
    reveal(qs_tx_kp);
}

proof fn lemma_spent_h3s(m: SpecH3Server, n: SpecH3Server, now: u64)
    requires
        h3s_step_transmit(m, n, now, None),
        n.conn.v_phase_spec() is Open,
    ensures
        exists|q: PathId| #[trigger] one_marked(n.conn.ld.now_state().v, q),
{
    reveal(h3s_step_transmit);
    lemma_unfold_v_phase_spec(n.conn);
    assert(one_marked(n.conn.rs->0, path_slot(n.conn.paths.paths.active_spec())));
}

pub proof fn lemma_went_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        still(old, new),
        new.h3s.conn.v_phase_spec() is Open ==> new.h3s.conn.ld == old.h3s.conn.ld,
        went(old, new, now),
        forall|p: PathId| #[trigger] lone(old, p) ==> lone(new, p),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    lemma_unfold_v_phase_spec(old.h3s.conn);
    lemma_unfold_v_phase_spec(m.conn);
    lemma_went_same(old, new, now);
}

pub proof fn lemma_went_cids(old: SpecQuicServer, new: SpecQuicServer, out: Seq<CidUpdate>, t: u64)
    requires
        qs_poll_cids_step(old, new, out),
    ensures
        still(old, new),
        new.h3s.conn.v_phase_spec() is Open ==> new.h3s.conn.ld == old.h3s.conn.ld,
        went(old, new, t),
        forall|p: PathId| #[trigger] lone(old, p) ==> lone(new, p),
{
    lemma_unfold_v_phase_spec(old.h3s.conn);
    lemma_unfold_v_phase_spec(new.h3s.conn);
    lemma_went_same(old, new, t);
}

pub proof fn lemma_went_retire(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        qs_retire_step(old, new),
    ensures
        still(old, new),
        new.h3s.conn.v_phase_spec() is Open ==> new.h3s.conn.ld == old.h3s.conn.ld,
        went(old, new, t),
        forall|p: PathId| #[trigger] lone(old, p) ==> lone(new, p),
{
    if old.h3s.conn.v_phase_spec() is Closed {
        crate::closing::lemma_close_kept(old, new);
    }
    lemma_went_same(old, new, t);
}

/// A record counted: nothing is received, and the recovery only takes what was acknowledged or lost (one `Pump`).
pub proof fn lemma_went_count(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        crate::api::qs_count_step(old, new),
    ensures
        still(old, new),
        went(old, new, t),
        forall|p: PathId| #[trigger] lone(old, p) ==> lone(new, p),
        new.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::ld_late::lost_right(new.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int, t),
        // RFC 9002 §7: counting a packet runs the controller at most, which gives none up
        new.h3s.conn.v_phase_spec() is Open ==> lossless(new.h3s.conn.ld, old.h3s.conn.ld.steps.len() as int),
{
    let (o, n) = (old.h3s.conn.ld, new.h3s.conn.ld);
    let mad = old.h3s.conn.v_peer_mad_spec();
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(old.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(new.h3s.conn);
    reveal(quic::conn::conn_ld_pumped);
    if new.h3s.conn.v_phase_spec() !is Open {
    } else if n == o {
        lemma_went_same(old, new, t);
        quic::api_spec::ld_late::lemma_late_none(n, o.steps.len() as int, t);
        quic::api_spec::ld_late::lemma_lossless_none(n, o.steps.len() as int);
    } else {
        assert(old.h3s.conn.v_phase_spec() is Open);
        assert(mad == ack_tp_in(old.log).mad) by {
            reveal(crate::api_spec::qs_gone::timer_told);
        }
        lemma_calm_pumped(o, n, mad);
        quic::api_spec::ld_heard::lemma_heard_one_grew(o, n, quic::api_spec::ld_run::LdAct::Pump { mad, now: o.now_state().clock });
        lemma_lossless_pumped(o, n, mad);
        lemma_mads_pumped(o, n, mad);
        lemma_unrenewed_pumped(o, n, mad);
        lemma_mads_none(o, o.steps.len() as int, ack_tp_in(old.log).mad);
        assert(n.steps.len() == o.steps.len() + 1);
        assert(lost_right(n, o.steps.len() as int, new.h3s.conn.now)) by {
            reveal(lossless);
            reveal(lost_by);
            reveal(quic::api_spec::ld_run::paid);
            reveal(quic::api_spec::ld_run::timed_anew);
        }
        assert(lost_right(n, o.steps.len() as int, t)) by {
            reveal(lossless);
            reveal(lost_by);
            reveal(quic::api_spec::ld_run::paid);
            reveal(quic::api_spec::ld_run::timed_anew);
        }
        assert(unfired(n, o.steps.len() as int)) by {
            reveal(unfired);
        }
        assert(!renewed(n, o.steps.len() as int)) by {
            reveal(renewed);
        }
        assert(marks_last(n, o.steps.len() as int)) by {
            reveal(marks_last);
        }
        assert(!renewed(n, o.steps.len() as int)) by {
            reveal(renewed);
        }
        reveal(fired_right);
        lemma_went_calm(old, new, t);
    }
    assert forall|p: PathId| #[trigger] lone(old, p) implies lone(new, p) by {
        if new.h3s.conn.v_phase_spec() is Open && n != o {
            lemma_homed_pumped(o, n, mad, path_slot(p));
        }
    }
}

pub proof fn lemma_went_respond(old: SpecQuicServer, id: u64, resp: SpecResponse, fin: bool, new: SpecQuicServer, ev: Seq<AppEvent>, r: Result<
    (),
    SendError,
>, t: u64)
    requires
        respond_step(old, id, resp, fin, new, ev, r),
    ensures
        still(old, new),
        new.h3s.conn.v_phase_spec() is Open ==> new.h3s.conn.ld == old.h3s.conn.ld,
        went(old, new, t),
        forall|p: PathId| #[trigger] lone(old, p) ==> lone(new, p),
{
    reveal(respond_step);
    reveal(h3s_step_send_response);
    lemma_went_same(old, new, t);
}

pub proof fn lemma_went_goaway(old: SpecQuicServer, new: SpecQuicServer, ev: Seq<AppEvent>, t: u64)
    requires
        qs_goaway_step(old, new, ev),
    ensures
        still(old, new),
        new.h3s.conn.v_phase_spec() is Open ==> new.h3s.conn.ld == old.h3s.conn.ld,
        went(old, new, t),
        forall|p: PathId| #[trigger] lone(old, p) ==> lone(new, p),
{
    reveal(h3s_step_shutdown);
    lemma_went_same(old, new, t);
}

pub proof fn lemma_went_end(old: SpecQuicServer, new: SpecQuicServer, now: u64)
    requires
        qs_end_step(old, new, now),
    ensures
        still(old, new),
        new.h3s.conn.v_phase_spec() is Open ==> new.h3s.conn.ld == old.h3s.conn.ld,
        went(old, new, now),
        forall|p: PathId| #[trigger] lone(old, p) ==> lone(new, p),
{
}

} // verus!
