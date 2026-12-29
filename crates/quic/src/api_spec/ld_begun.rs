//! A path that loss recovery began, it has for good (RFC 9002 A.1, one estimator a path): an act that begins or restarts the estimator of
//! path `z` leaves a round-trip estimate and a controller for `z` in every later state (`lemma_begun_keys`); and a datagram that adds a path
//! to the connection leaves such an act (`lemma_begun_datagram`).
use super::conn_step::*;
use super::conn_view::SpecConn;
use super::evict::path_slot;
use super::ld_heard::did_one;
use super::ld_run::*;
use super::ld_thm::lemma_at;
use crate::conn::{lemma_rx_rec_steps_unfold, paths_in, rx_rec_chain, rx_rec_ev_ok, RecSt, RxRecEv};
use crate::datagram::{PathId, SpecPlain};
use vstd::prelude::*;

verus! {

pub open spec fn begins(act: LdAct, z: PathId) -> bool {
    ||| act matches LdAct::Path { q } && q == z
    ||| act matches LdAct::Reset { q } && q == z
}

/// `r` began path `z`: it is the first, or a step of `r` began or restarted it.
pub open spec fn slot_begun(r: LdRun, z: PathId) -> bool {
    r.first == z || exists|i: int| 0 <= i < r.steps.len() && begins((#[trigger] r.steps[i]).act, z)
}

/// `v` has an estimator and a controller for path `z`.
pub open spec fn has_slot(s: LdState, z: PathId) -> bool {
    s.v.rtt.contains_key(z) && s.v.cc.contains_key(z)
}

pub proof fn lemma_begun_grew(o: LdRun, n: LdRun, z: PathId)
    requires
        slot_begun(o, z),
        n.grew(o),
    ensures
        slot_begun(n, z),
{
    reveal(LdRun::grew);
    if o.first != z {
        let i = choose|i: int| 0 <= i < o.steps.len() && begins((#[trigger] o.steps[i]).act, z);
        assert(n.steps[i] == o.steps[i]);
    }
}

/// Steps of no frame keep what began.
pub proof fn lemma_begun_idle(o: LdRun, n: LdRun, z: PathId)
    requires
        slot_begun(o, z),
        super::ld_frames::ld_idle(o, n),
    ensures
        slot_begun(n, z),
{
    reveal(super::ld_frames::ld_idle);
    if o.first != z {
        let i = choose|i: int| 0 <= i < o.steps.len() && begins((#[trigger] o.steps[i]).act, z);
        assert(n.steps.take(o.steps.len() as int)[i] == o.steps[i]);
        assert(begins(n.steps[i].act, z));
    }
}

/// The step that starts a path begins it.
pub proof fn lemma_begun_one(o: LdRun, n: LdRun, z: PathId)
    requires
        did_one(o, n, LdAct::Path { q: z }),
    ensures
        slot_begun(n, z),
{
    assert(begins(n.steps[n.steps.len() - 1].act, z));
}

/// No step takes a slot away, and one that begins it leaves it.
#[verifier::spinoff_prover]
proof fn lemma_step_slot(a: LdState, act: LdAct, b: LdState, z: PathId)
    requires
        ld_step(a, act, b),
        has_slot(a, z) || begins(act, z),
    ensures
        has_slot(b, z),
{
}

proof fn lemma_has_slot(r: LdRun, z: PathId, j: int, i: int)
    requires
        ld_ok(r),
        0 <= j <= i <= r.steps.len(),
        has_slot(r.at(j), z),
    ensures
        has_slot(r.at(i), z),
    decreases i - j,
{
    if j < i {
        lemma_has_slot(r, z, j, i - 1);
        lemma_at(r, i - 1);
        lemma_step_slot(r.at(i - 1), r.steps[i - 1].act, r.at(i), z);
    }
}

pub proof fn lemma_begun_keys(r: LdRun, z: PathId)
    requires
        ld_ok(r),
        slot_begun(r, z),
    ensures
        r.now_state().v.rtt.contains_key(z),
        r.now_state().v.cc.contains_key(z),
{
    let n = r.steps.len() as int;
    if r.first == z {
        assert(has_slot(r.at(0), z));
        lemma_has_slot(r, z, 0, n);
    } else {
        let i = choose|i: int| 0 <= i < r.steps.len() && begins((#[trigger] r.steps[i]).act, z);
        lemma_at(r, i);
        lemma_step_slot(r.at(i), r.steps[i].act, r.at(i + 1), z);
        lemma_has_slot(r, z, i + 1, n);
    }
}

/// The events after one take its history on.
proof fn lemma_chain_grew(t: Seq<RecSt>, evs: Seq<RxRecEv>, x: int, y: int, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: crate::api::recovery::AckTp, at: PathId)
    requires
        t.len() == evs.len() + 1,
        0 <= x <= y <= evs.len(),
        forall|x: int| 0 <= x < evs.len() ==> rx_rec_ev_ok(t[x], t[x + 1], #[trigger] evs[x], path, packets, now, tp, at),
    ensures
        t[y].ld.grew(t[x].ld),
    decreases y - x,
{
    if x < y {
        lemma_chain_grew(t, evs, x, y - 1, path, packets, now, tp, at);
        assert(rx_rec_ev_ok(t[y - 1], t[y - 1 + 1], evs[y - 1], path, packets, now, tp, at));
        super::ld_marks::lemma_ev_grew(t[y - 1], t[y], evs[y - 1], path, packets, now, tp, at);
        lemma_grew_trans(t[x].ld, t[y - 1].ld, t[y].ld);
    } else {
        lemma_grew_refl(t[x].ld);
    }
}

/// A datagram that added its path to the connection began that path's slot.
pub proof fn lemma_begun_pass(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>, first: bool)
    requires
        a.rs is Some,
        conn_step_pass(a, b, path, len, packets, error, now, rand, first),
        !a.v_has_path(path),
        b.v_has_path(path),
    ensures
        slot_begun(b.ld, path_slot(path)),
{
    let (w, req) = (paths_in(b.v_rx_paths(a, len as nat, rand), first), b.v_rx_rec_req(a, path));
    let at = w.a.active_spec();
    let (t0, tp) = (b.v_now_spec(), a.v_peer_ack_tp_spec());
    lemma_rx_rec_steps_unfold(a.rs, b.rs, a.ld, b.ld, path, packets, t0, tp, req, w);
    let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(RecSt { v: a.rs->0, ld: a.ld, active: w.a.active_spec() }, RecSt { v: b.rs->0, ld: b.ld, active: w.b.active_spec() },
        evs, t, path, packets, t0, tp, at, req) && crate::conn::rx_paths_ok(w, evs, path, packets, t0, tp);
    super::conn_vocab::unfold::lemma_unfold_v_rx_rec_req(b, a, path);
    assert(req.new_path);
    assert(evs.contains(RxRecEv::AddPath(path)));
    let x = choose|x: int| 0 <= x < evs.len() && evs[x] == RxRecEv::AddPath(path);
    assert(rx_rec_ev_ok(t[x], t[x + 1], evs[x], path, packets, t0, tp, at));
    let z = path_slot(path);
    let n = t[x + 1].ld;
    assert(slot_begun(n, z)) by {
        assert(begins(n.steps[n.steps.len() - 1].act, z));
    }
    lemma_chain_grew(t, evs, x + 1, evs.len() as int, path, packets, t0, tp, at);
    lemma_begun_grew(n, b.ld, z);
}

/// A datagram that added its path to the connection began that path's slot.
pub proof fn lemma_begun_datagram(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>)
    requires
        a.rs is Some,
        conn_step_on_datagram(a, b, path, len, packets, error, now, rand),
        !a.v_has_path(path),
        b.v_has_path(path),
    ensures
        slot_begun(b.ld, path_slot(path)),
{
    lemma_begun_pass(a, b, path, len, packets, error, now, rand, true);
}

} // verus!
