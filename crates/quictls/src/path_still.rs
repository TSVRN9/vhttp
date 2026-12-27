//! What moves a connection's path when no packet does (RFC 9000 §9.3): nothing but the timer of a validation that failed on that path
//! (RFC 9000 §8.2.4, §9.3.2). `followed.rs` has the calls that process packets.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::*;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::trs_lawful;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{paths_step, tr, tr_grew, why_ok, PathWhy};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::*;
#[cfg(verus_keep_ghost)]
use quic::path::{expired, timed, usable};
use quic::route::CidUpdate;

verus! {

/// The path that `s` sends on.
pub open spec fn road_id(s: SpecQuicServer) -> PathId {
    s.h3s.conn.paths.paths.active_spec()
}

/// The datagram went on the path that the connection `q` was on, or only probed (RFC 9000 §9.3); of a connection that was not open it is a close
/// alone (§10.2.1).
pub open spec fn went_there(q: SpecQuicServer, d: SpecOutDatagram) -> bool {
    &&& d.path == road_id(q) || forall|i: int| 0 <= i < d.packets.len() ==> quic::api_spec::conn_paths::frames_probe((#[trigger] d.packets[i]).frames)
    &&& q.h3s.conn.v_phase_spec() is Open || quic::conn::only_close(d)
}

/// The same paths, each as it was.
pub open spec fn paths_as(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    a.h3s.conn.paths.paths == b.h3s.conn.paths.paths
}

/// `transmit`.
pub proof fn lemma_still_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        road_id(new) == road_id(old),
        new.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.v_phase_spec() is Open,
        p is Some ==> went_there(old, new.h3s.conn.v_out_log().last()),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    reveal(quic::api_spec::path_heard::paths_sent);
    if dg is Some {
        let d = dg->0;
        assert(new.h3s.conn.v_out_log() == m.h3s.conn.v_out_log().push(d));
        assert(quic::api_spec::path_heard::on_active(m.h3s.conn.paths.paths, d));
    }
}

proof fn lemma_fallback_has(hist: Seq<quic::datagram::PathId>, ps: quic::path::Paths)
    ensures
        quic::api_spec::p10a::fallback_target(hist, ps) matches Some(q) ==> ps.has(q),
    decreases hist.len(),
{
    if hist.len() > 0 && !quic::api_spec::p10a::usable(ps, hist.last()) {
        lemma_fallback_has(hist.drop_last(), ps);
    }
}

/// `on_timeout`: it left its path only for want of an answer there, which it waits for no more.
pub proof fn lemma_still_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        road_id(new) != road_id(old) ==> timed(old.h3s.conn.paths.paths.path(road_id(old))) && !timed(new.h3s.conn.paths.paths.path(road_id(old))),
        // §9.3.2: the path it falls back to is one it holds
        road_id(new) != road_id(old) ==> new.h3s.conn.paths.paths.has(road_id(new)),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && quic::api_spec::h3s_compose::h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_timed_out(m.conn, old.h3s.conn, now);
    lemma_fallback_has(m.conn.paths.paths.hist_spec(), m.conn.paths.paths);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
/// From `a` to `b` the timer did nothing to a path but give up a validation; and if it gave up that of the path the connection was on, the
/// connection is on one that it can use: that, or, if it cannot use that, the one validated last.
#[verifier::opaque]
pub open spec fn paths_timed(a: SpecConn, b: SpecConn) -> bool {
    let (p, q) = (a.paths.paths, b.paths.paths);
    &&& b.rx_log == a.rx_log
    &&& forall|i: PathId, n: int| tr(p, i).len() <= n < tr(q, i).len() ==> (#[trigger] tr(q, i)[n]) is Expired
    &&& b.v_phase_spec() is Open && timed(p.path(p.active_spec())) && !timed(q.path(p.active_spec())) ==> usable(q.path(q.active_spec()))
    &&& q.active_spec() != p.active_spec() ==> !usable(q.path(p.active_spec())) && q.hist_spec().len() > 0 && q.hist_spec().last() == q.active_spec()
}

#[verifier::spinoff_prover]
pub proof fn lemma_paths_timed(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
        trs_lawful(old.h3s.conn) && trs_lawful(new.h3s.conn),
        old.h3s.conn.now <= now,
        old.h3s.conn.paths.paths.has(road_id(old)) && new.h3s.conn.paths.paths.has(road_id(old)),
    ensures
        paths_timed(old.h3s.conn, new.h3s.conn),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && quic::api_spec::h3s_compose::h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    let (a, b, c) = (old.h3s.conn, m.conn, new.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_timed_out(b, a, now);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(b);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(c);
    let (x, y) = (a.paths.paths, c.paths.paths);
    let w = PathWhy::Timer(a.v_pto_spec());
    assert(forall|i: PathId, n: int| tr(x, i).len() <= n < tr(y, i).len() ==> why_ok(w, #[trigger] tr(y, i)[n], b.now, Seq::empty())) by {
        reveal(paths_step);
    }
    assert(b.now == now) by {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(a);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(b);
    }
    assert(y.wf()) by {
        reveal(trs_lawful);
    }
    y.lemma_wf();
    let r = road_id(old);
    let h = y.hist_spec();
    if y.active_spec() != r {
        if h.len() > 0 {
            assert(h.contains(h.last()));
        }
    }
    if timed(x.path(r)) && !timed(y.path(r)) {
        assert(tr_grew(tr(x, r), tr(y, r))) by {
            reveal(paths_step);
        }
        lemma_timer_expired(a, c, r, w, b.now);
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_kept(b, a);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_kept(c, b);
    assert(y == b.paths.paths);
    assert(c.v_phase_spec() is Open ==> b.v_phase_spec() is Open);
    assert(c.v_phase_spec() is Open && timed(x.path(r)) && !timed(y.path(r)) ==> usable(y.path(y.active_spec())));
    assert(y.active_spec() != r ==> !usable(y.path(r)));
    assert(y.active_spec() != r ==> h.len() > 0 && h.last() == y.active_spec());
    reveal(paths_timed);
}

/// The timer gave up a wait on `r`, which was over then.
#[verifier::spinoff_prover]
proof fn lemma_timer_expired(a: SpecConn, c: SpecConn, r: PathId, w: PathWhy, now: u64)
    requires
        trs_lawful(a) && trs_lawful(c),
        a.paths.paths.has(r) && c.paths.paths.has(r),
        tr_grew(tr(a.paths.paths, r), tr(c.paths.paths, r)),
        forall|n: int| tr(a.paths.paths, r).len() <= n < tr(c.paths.paths, r).len() ==> why_ok(w, #[trigger] tr(c.paths.paths, r)[n], now, Seq::empty()),
        timed(a.paths.paths.path(r)) && !timed(c.paths.paths.path(r)),
        w is Timer,
    ensures
        expired(a.paths.paths.path(r), now, w->Timer_0),
{
    let (x, y) = (a.paths.paths, c.paths.paths);
    let (t, u) = (tr(x, r), tr(y, r));
    assert(path_ran(x.path(r)) && path_ran(y.path(r)) && run_may(u)) by {
        reveal(trs_lawful);
        x.lemma_wf();
        y.lemma_wf();
        assert(quic::path::path_ok(x.path(r)) && quic::path::path_ok(y.path(r)));
    }
    reveal(path_ran);
    if t.len() == u.len() {
        assert(t =~= u);
    }
    assert(why_ok(w, u[t.len() as int], now, Seq::empty()));
    lemma_run_prefix(u, t.len() as int);
    assert(u.take(t.len() as int) =~= t);
}

/// A path whose validation the timer gave up is one that the client had proved before, if the connection stays on it.
#[verifier::spinoff_prover]
pub proof fn lemma_stayed_proved(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>) -> (n: int)
    requires
        timeout_step(old, now, rand, new, ev),
        trs_lawful(old.h3s.conn),
        old.h3s.conn.now <= now,
        new.h3s.conn.v_phase_spec() is Open,
        road_id(new) == road_id(old),
        old.h3s.conn.paths.paths.has(road_id(old)) && new.h3s.conn.paths.paths.has(road_id(old)),
        timed(old.h3s.conn.paths.paths.path(road_id(old))) && !timed(new.h3s.conn.paths.paths.path(road_id(old))),
    ensures
        0 <= n < tr(old.h3s.conn.paths.paths, road_id(old)).len(),
        tr(old.h3s.conn.paths.paths, road_id(old))[n] is Validated || tr(old.h3s.conn.paths.paths, road_id(old))[n] is Answered,
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && quic::api_spec::h3s_compose::h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    let (a, b, c) = (old.h3s.conn, m.conn, new.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_timed_out(b, a, now);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(b);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(c);
    let r = road_id(old);
    let (x, y) = (a.paths.paths, c.paths.paths);
    let (t, u) = (tr(x, r), tr(y, r));
    let w = PathWhy::Timer(a.v_pto_spec());
    assert(tr_grew(t, u) && forall|i: int| t.len() <= i < u.len() ==> why_ok(w, #[trigger] u[i], b.now, Seq::empty())) by {
        reveal(paths_step);
    }
    assert(path_ran(x.path(r)) && path_ran(y.path(r)) && run_may(u)) by {
        reveal(trs_lawful);
        x.lemma_wf();
        y.lemma_wf();
        assert(quic::path::path_ok(x.path(r)) && quic::path::path_ok(y.path(r)));
    }
    reveal(path_ran);
    if t.len() == u.len() {
        assert(t =~= u);
    }
    assert(why_ok(w, u[t.len() as int], b.now, Seq::empty()));
    lemma_run_prefix(u, t.len() as int);
    assert(u.take(t.len() as int) =~= t);
    assert(b.now == now) by {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(a);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(b);
    }
    assert(expired(x.path(r), now, a.v_pto_spec()));
    let n = theorem_validated_rfc9000_8_2_3(y.path(r));
    assert(u[n] is Validated || u[n] is Answered);
    if n >= t.len() {
        assert(why_ok(w, u[n], b.now, Seq::empty()));
    }
    n
}

/// A stateless reset.
pub proof fn lemma_still_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        paths_as(new, old),
{
    reveal(qs_reset_step);
    reveal(h3s_step_pump);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
}

/// The shell's own calls.
pub proof fn lemma_still_shell(old: SpecQuicServer, new: SpecQuicServer)
    requires
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> paths_as(new, old),
        qs_retire_step(old, new) ==> paths_as(new, old),
        forall|id: u64, r: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, rr: Result<(), SendError>| #[trigger]
            respond_step(old, id, r, fin, new, ev, rr) ==> paths_as(new, old),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> paths_as(new, old),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> paths_as(new, old),
{
    reveal(respond_step);
    reveal(h3s_step_send_response);
    reveal(quic::api_spec::h3s_compose::h3s_step_shutdown);
    reveal(quic::api_spec::conn_fed::conn_fed);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(old.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(new.h3s.conn);
}

} // verus!
