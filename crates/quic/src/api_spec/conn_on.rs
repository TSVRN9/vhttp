//! The connection's histories, loss recovery's (`ld_run`) and each path's (`path_run`), over every call that sends nothing:
//! `conn_on` says that they went on, and that no packet and no datagram joined them. Each `conn_step_*` gives it, it
//! composes, and it is opaque, so the layers above carry one fact however many histories there are.
use vstd::prelude::*;

use super::conn_view::SpecConn;
use super::ld_run::{clamped, ld_by, ld_quiet, lemma_by_quiet, lemma_quiet_chain, lemma_quiet_refl, LdCause};
use super::conn_vocab::unfold::lemma_unfold_v_now_spec;
use super::p4d_pipe::pipe_receive_rx;
use super::p4d::SpecKeyPhase;
use super::passes::*;
use super::conn_step::conn_step_pass;
#[cfg(verus_keep_ghost)]
use crate::conn::paths_in;
use super::path_heard::{paths_heard, paths_step, tr, tr_grew};
use super::pipe_step::pipe_mid;
use crate::amp::AmpEv;
use crate::api::conn::conn_inv;
use crate::api_spec::conn_step::*;
use crate::api_spec::conn_record::*;
use crate::conn::{conn_rec_kept, lemma_rx_rec_steps_unfold, rx_paths_ok, rx_rec_chain, RecSt, RxRecEv};
use crate::datagram::{PathId, SpecPlain};
use crate::path::Paths;
use crate::protect::SpecRx;

verus! {

/// Event `e` is of a datagram sent.
pub open spec fn of_send(e: AmpEv) -> bool {
    e is Sent || e is Echoed || e is Asked
}

/// Every path of `p` is, or was, one of `q`, whose traces go on from `p`'s with nothing sent.
#[verifier::opaque]
pub open spec fn trs_on(p: Paths, q: Paths) -> bool {
    &&& forall|i: PathId| #[trigger] p.ever(i) ==> q.ever(i)
    &&& forall|i: PathId| tr_grew(tr(p, i), #[trigger] tr(q, i))
    &&& forall|i: PathId, n: int| tr(p, i).len() <= n < tr(q, i).len() ==> !of_send(#[trigger] tr(q, i)[n])
}

/// The histories of `b` go on from `a`'s, and nothing was sent.
#[verifier::opaque]
pub open spec fn conn_on(a: SpecConn, b: SpecConn) -> bool {
    &&& (b.rs is Some) == (a.rs is Some)
    &&& ld_quiet(a.ld, b.ld)
    &&& trs_on(a.paths.paths, b.paths.paths)
}

/// The connection's clock went from `a`'s no later than `t`: so a run's calls at times that only grow leave it at the last.
pub open spec fn ran_to(a: SpecConn, b: SpecConn, t: u64) -> bool {
    b.now <= clamped(t, a.now)
}

proof fn lemma_trs_trans(p: Paths, q: Paths, r: Paths)
    requires
        trs_on(p, q),
        trs_on(q, r),
    ensures
        trs_on(p, r),
{
    reveal(trs_on);
    assert forall|i: PathId| #[trigger] p.ever(i) implies r.ever(i) by {
        assert(q.ever(i));
    }
    assert forall|i: PathId| tr_grew(tr(p, i), #[trigger] tr(r, i)) by {
        assert(tr_grew(tr(p, i), tr(q, i)));
        assert forall|n: int| 0 <= n < tr(p, i).len() implies #[trigger] tr(r, i)[n] == tr(p, i)[n] by {
            assert(tr(q, i)[n] == tr(p, i)[n]);
        }
    }
    assert forall|i: PathId, n: int| tr(p, i).len() <= n < tr(r, i).len() implies !of_send(#[trigger] tr(r, i)[n]) by {
        assert(tr_grew(tr(q, i), tr(r, i)));
        if n < tr(q, i).len() {
            assert(tr(r, i)[n] == tr(q, i)[n]);
        }
    }
}

pub proof fn lemma_on_refl(a: SpecConn)
    ensures
        conn_on(a, a),
{
    reveal(conn_on);
    reveal(trs_on);
    lemma_quiet_refl(a.ld);
}

pub proof fn lemma_on_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        conn_on(a, b),
        conn_on(b, c),
    ensures
        conn_on(a, c),
{
    reveal(conn_on);
    lemma_quiet_chain(a.ld, b.ld, c.ld);
    lemma_trs_trans(a.paths.paths, b.paths.paths, c.paths.paths);
}

/// A call that leaves the paths alone and does not send.
pub proof fn lemma_on_kept(a: SpecConn, b: SpecConn)
    requires
        conn_rec_kept(a, b),
        b.paths.paths == a.paths.paths,
    ensures
        conn_on(a, b),
{
    reveal(conn_on);
    reveal(trs_on);
    reveal(conn_rec_kept);
}

pub proof fn lemma_on_counted(a: SpecConn, b: SpecConn)
    requires
        conn_step_counted(a, b),
    ensures
        conn_on(a, b),
{
    reveal(conn_on);
    reveal(trs_on);
}

pub proof fn lemma_on_backlog(a: SpecConn, b: SpecConn)
    requires
        conn_step_backlog_step(a, b),
    ensures
        conn_on(a, b),
{
    reveal(conn_on);
    reveal(trs_on);
}

pub proof fn lemma_on_timeout(a: SpecConn, b: SpecConn, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_timeout(a, b, now, rand),
    ensures
        conn_on(a, b),
{
    reveal(conn_on);
    reveal(trs_on);
    reveal(conn_rec_kept);
    reveal(paths_step);
}

/// The paths' half of a received datagram's.
pub proof fn lemma_on_heard(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>, first: bool)
    requires
        a.rs is Some,
        conn_step_pass(a, b, path, len, packets, error, now, rand, first),
    ensures
        exists|evs: Seq<RxRecEv>| #[trigger] rx_paths_ok(paths_in(b.v_rx_paths(a, len as nat, rand), first), evs, path, packets, b.v_now_spec(), a.v_peer_ack_tp_spec()),
{
    reveal(conn_rec_kept);
    let (w, req) = (paths_in(b.v_rx_paths(a, len as nat, rand), first), b.v_rx_rec_req(a, path));
    let at = w.a.active_spec();
    let (t0, tp) = (b.v_now_spec(), a.v_peer_ack_tp_spec());
    lemma_rx_rec_steps_unfold(a.rs, b.rs, a.ld, b.ld, path, packets, t0, tp, req, w);
    let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(RecSt { v: a.rs->0, ld: a.ld, active: w.a.active_spec() }, RecSt { v: b.rs->0, ld: b.ld, active: w.b.active_spec() },
        evs, t, path, packets, t0, tp, at, req) && rx_paths_ok(w, evs, path, packets, t0, tp);
    assert(rx_paths_ok(w, evs, path, packets, t0, tp));
}

pub proof fn lemma_on_datagram(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>)
    requires
        a.rs is Some,
        conn_step_on_datagram(a, b, path, len, packets, error, now, rand),
    ensures
        conn_on(a, b),
{
    lemma_on_pass(a, b, path, len, packets, error, now, rand, true);
}

/// One pass over a datagram (`api_spec::passes`), the first or a further one.
pub proof fn lemma_on_pass(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>, first: bool)
    requires
        a.rs is Some,
        conn_step_pass(a, b, path, len, packets, error, now, rand, first),
    ensures
        conn_on(a, b),
{
    lemma_on_heard(a, b, path, len, packets, error, now, rand, first);
    let w = paths_in(b.v_rx_paths(a, len as nat, rand), first);
    let evs = choose|evs: Seq<RxRecEv>| #[trigger] rx_paths_ok(w, evs, path, packets, b.v_now_spec(), a.v_peer_ack_tp_spec());
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_rx_paths(b, a, len as nat, rand);
    reveal(conn_on);
    reveal(trs_on);
    reveal(conn_rec_kept);
    reveal(paths_heard);
}

/// The passes over the packets behind the first in error.
pub proof fn lemma_on_passes(a: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        conn_on(a, m),
        a.rs is Some,
    ensures
        conn_on(a, n),
{
    let inv = |x: SpecConn| conn_on(a, x);
    assert forall|x: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, y: SpecConn| inv(x) && #[trigger] pass_at(w, x, z, k, g, y) implies inv(y) by {
        lemma_on_some(a, x);
        let r = open_next_kp(w, z, k, g);
        lemma_on_pass(x, y, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
        lemma_on_trans(a, x, y);
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

/// The whole of a received datagram's work (`pipeline::receive`).
pub proof fn lemma_on_pipe(w: PassCx, a: SpecConn, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat, c: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        a.rs is Some,
        pipe_receive_rx(w, a, rx, kp, f, c, kp1, f1),
    ensures
        conn_on(a, c),
{
    let (m, b) = choose|m: SpecConn, b: SpecConn| #[trigger] pipe_mid(w, a, rx, kp, f, m, b, c, kp1, f1);
    lemma_on_datagram(a, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand);
    lemma_on_passes(a, w, m, rx.end, kp, f, b, kp1, f1);
    if rx.reset_tail is Some {
        lemma_on_kept(b, c);
        lemma_on_trans(a, b, c);
    }
}

/// While `b` is open so was `a`, and the connection's clock is at the call's time `t` at the latest.
pub open spec fn timed_to(a: SpecConn, b: SpecConn, t: u64) -> bool {
    b.v_phase_spec() is Open ==> a.v_phase_spec() is Open && ran_to(a, b, t)
}

pub proof fn lemma_timed_datagram(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(a, b, path, len, packets, error, now, rand),
    ensures
        timed_to(a, b, now),
{
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
}

pub proof fn lemma_timed_pass(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>, first: bool)
    requires
        conn_step_pass(a, b, path, len, packets, error, now, rand, first),
    ensures
        timed_to(a, b, now),
{
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
}

pub proof fn lemma_timed_passes(a: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        timed_to(a, m, w.now),
    ensures
        timed_to(a, n, w.now),
{
    let inv = |x: SpecConn| timed_to(a, x, w.now);
    assert forall|x: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, y: SpecConn| inv(x) && #[trigger] pass_at(w, x, z, k, g, y) implies inv(y) by {
        let r = open_next_kp(w, z, k, g);
        lemma_timed_pass(x, y, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

pub proof fn lemma_timed_timeout(a: SpecConn, b: SpecConn, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_timeout(a, b, now, rand),
    ensures
        timed_to(a, b, now),
{
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
}

pub proof fn lemma_timed_reset(a: SpecConn, b: SpecConn, tail: Seq<u8>, now: u64)
    requires
        conn_step_on_reset_candidate(a, b, tail, now),
    ensures
        timed_to(a, b, now),
{
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
}

pub proof fn lemma_timed_pipe(w: PassCx, a: SpecConn, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat, c: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        pipe_receive_rx(w, a, rx, kp, f, c, kp1, f1),
    ensures
        timed_to(a, c, w.now),
{
    let (m, b) = choose|m: SpecConn, b: SpecConn| #[trigger] pipe_mid(w, a, rx, kp, f, m, b, c, kp1, f1);
    lemma_timed_datagram(a, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand);
    lemma_timed_passes(a, w, m, rx.end, kp, f, b, kp1, f1);
    if rx.reset_tail is Some {
        lemma_timed_reset(b, c, rx.reset_tail->0, w.now);
    }
}

/// A connection's history is loss recovery's own (`conn_ld_ok`), so there is one.
pub proof fn lemma_has_rec(a: SpecConn)
    requires
        conn_inv(a),
    ensures
        a.rs is Some,
{
    reveal(crate::conn::conn_ld_ok);
}

pub proof fn lemma_on_some(a: SpecConn, b: SpecConn)
    requires
        conn_on(a, b),
        a.rs is Some,
    ensures
        b.rs is Some,
{
    reveal(conn_on);
}

} // verus!
