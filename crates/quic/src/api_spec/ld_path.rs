//! Which paths loss recovery has (RFC 9002 A.1, one estimator a path): the connection's first, and one more only when a datagram comes
//! on a path that the table has not. So a connection whose datagrams all come on one path has one estimator, for good (`lemma_homed`);
//! and one still open has not given up its 1-RTT space.
use super::conn_step::*;
use super::conn_view::SpecConn;
use super::evict::path_slot;
use super::ld_frames::*;
use super::ld_heard::{did_one, pumped};
use super::ld_run::*;
use super::ld_thm::lemma_at;
use crate::api::ld_timer::LdEnv;
use crate::api::recovery::*;
use crate::conn::{has_short, lemma_rx_rec_steps_unfold, paths_in, rx_rec_chain, rx_rec_ev_ok, RecSt, RxRecEv};
use crate::datagram::{PathId, SpecPlain};
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// `act` starts no estimator but slot `z`'s, and does not give up the 1-RTT space.
pub open spec fn homely(act: LdAct, z: PathId) -> bool {
    &&& act matches LdAct::Path { q } ==> q == z
    &&& act matches LdAct::Discard { k } ==> !(k is OneRtt)
}

/// So did every step of `r`, which began on slot `z`.
#[verifier::opaque]
pub open spec fn homed(r: LdRun, z: PathId) -> bool {
    r.first == z && forall|i: int| 0 <= i < r.steps.len() ==> homely((#[trigger] r.steps[i]).act, z)
}

pub proof fn lemma_homed_new(z: PathId)
    ensures
        homed(LdRun { first: z, steps: Seq::empty() }, z),
{
    reveal(homed);
}

/// More steps, each so.
pub proof fn lemma_homed_on(o: LdRun, n: LdRun, z: PathId)
    requires
        homed(o, z),
        n.grew(o),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> homely((#[trigger] n.steps[i]).act, z),
    ensures
        homed(n, z),
{
    reveal(homed);
    reveal(LdRun::grew);
    assert forall|i: int| 0 <= i < n.steps.len() implies homely((#[trigger] n.steps[i]).act, z) by {
        if i < o.steps.len() {
            assert(n.steps.subrange(0, o.steps.len() as int)[i] == n.steps[i]);
        }
    }
}

pub proof fn lemma_homed_one(o: LdRun, n: LdRun, act: LdAct, z: PathId)
    requires
        homed(o, z),
        did_one(o, n, act),
        homely(act, z),
    ensures
        homed(n, z),
{
    super::ld_heard::lemma_heard_one_grew(o, n, act);
    lemma_homed_on(o, n, z);
}

pub proof fn lemma_homed_shed(o: LdRun, n: LdRun, z: PathId)
    requires
        homed(o, z),
        ld_shed(o, n),
    ensures
        homed(n, z),
{
    reveal(ld_shed);
    reveal(ld_idle);
    lemma_shed_idle(o, n);
    super::ld_after::lemma_idle_grew(o, n);
    lemma_homed_on(o, n, z);
}

pub proof fn lemma_homed_pumped(o: LdRun, n: LdRun, mad: u64, z: PathId)
    requires
        homed(o, z),
        pumped(o, n, mad, false),
    ensures
        homed(n, z),
{
    lemma_homed_one(o, n, LdAct::Pump { mad, now: o.now_state().clock }, z);
}

pub proof fn lemma_homed_timed(o: LdRun, n: LdRun, e: LdEnv, t: u64, z: PathId)
    requires
        homed(o, z),
        ld_by(o, n, LdCause::Timer { e, t }),
    ensures
        homed(n, z),
{
    reveal(ld_by);
    lemma_homed_on(o, n, z);
}

pub proof fn lemma_homed_sent(o: LdRun, n: LdRun, mad: u64, z: PathId, none: bool)
    requires
        homed(o, z),
        ld_polled(o, n, mad, none),
    ensures
        homed(n, z),
{
    reveal(ld_polled);
    lemma_homed_on(o, n, z);
}

/// One event of a datagram on `path`.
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
            let a = crate::conn::rx_frame(packets, i, j)->0->Ack_0;
            let k = packets[i as int].kind;
            super::ld_named::lemma_ack_acts(o.ld, n.ld, k, a, clamped(now, o.ld.now_state().clock), tp.mad);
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

/// A datagram.
pub proof fn lemma_homed_datagram(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>)
    requires
        a.rs is Some,
        homed(a.ld, path_slot(path)),
        conn_step_on_datagram(a, b, path, len, packets, error, now, rand),
    ensures
        homed(b.ld, path_slot(path)),
        b.rs is Some,
{
    reveal(crate::conn::conn_rec_kept);
    let (w, req) = (b.v_rx_paths(a, len as nat, rand), b.v_rx_rec_req(a, path));
    let at = w.a.active_spec();
    let (t0, tp) = (b.v_now_spec(), a.v_peer_ack_tp_spec());
    lemma_rx_rec_steps_unfold(a.rs, b.rs, a.ld, b.ld, path, packets, t0, tp, req, w);
    let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(RecSt { v: a.rs->0, ld: a.ld, active: w.a.active_spec() }, RecSt { v: b.rs->0, ld: b.ld, active: w.b.active_spec() },
        evs, t, path, packets, t0, tp, at, req) && crate::conn::rx_paths_ok(w, evs, path, packets, t0, tp);
    lemma_homed_evs(t, evs, evs.len() as int, path, packets, t0, tp, at);
}

/// Such histories, one after the other.
pub proof fn lemma_on_cat(a: LdRun, b: LdRun, c: LdRun, q: PathId)
    requires
        b.grew(a),
        c.grew(b),
        super::ld_heard::ld_on(a, b, q),
        super::ld_heard::ld_on(b, c, q),
    ensures
        c.grew(a),
        super::ld_heard::ld_on(a, c, q),
{
    lemma_grew_trans(a, b, c);
    reveal(LdRun::grew);
    assert forall|i: int| a.steps.len() <= i < c.steps.len() implies super::ld_heard::act_on((#[trigger] c.steps[i]).act, q) by {
        if i < b.steps.len() {
            assert(c.steps.subrange(0, b.steps.len() as int)[i] == b.steps[i]);
        }
    }
}

/// Spaces given up read no path's threshold.
pub proof fn lemma_on_shed(a: LdRun, b: LdRun, q: PathId)
    requires
        ld_shed(a, b),
    ensures
        b.grew(a),
        super::ld_heard::ld_on(a, b, q),
{
    lemma_shed_idle(a, b);
    super::ld_after::lemma_idle_grew(a, b);
    reveal(ld_shed);
    assert forall|i: int| a.steps.len() <= i < b.steps.len() implies super::ld_heard::act_on((#[trigger] b.steps[i]).act, q) by {
        assert(b.steps[i].act is Discard);
    }
}

/// A pass over a datagram reads the time threshold of the path active as it started, and without a 1-RTT packet leaves the connection on
/// that path (RFC 9000 §9.3).
pub proof fn lemma_on_pass_path(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>, first: bool)
    requires
        a.rs is Some,
        conn_step_pass(a, b, path, len, packets, error, now, rand, first),
    ensures
        b.rs is Some,
        b.ld.grew(a.ld),
        super::ld_heard::ld_on(a.ld, b.ld, path_slot(a.paths.paths.active_spec())),
        !has_short(packets) ==> b.paths.paths.active_spec() == a.paths.paths.active_spec(),
{
    super::ld_marks::lemma_rs_pass(a, b, path, len, packets, error, now, rand, first);
    let (w, req) = (paths_in(b.v_rx_paths(a, len as nat, rand), first), b.v_rx_rec_req(a, path));
    let (t0, tp) = (b.v_now_spec(), a.v_peer_ack_tp_spec());
    super::conn_vocab::unfold::lemma_unfold_v_rx_paths(b, a, len as nat, rand);
    super::ld_heard::theorem_heard_on_rfc9002_6_1_2(a.rs->0, b.rs->0, a.ld, b.ld, path, packets, t0, tp, req, w);
    if !has_short(packets) {
        lemma_rx_rec_steps_unfold(a.rs, b.rs, a.ld, b.ld, path, packets, t0, tp, req, w);
        let at = w.a.active_spec();
        let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(RecSt { v: a.rs->0, ld: a.ld, active: w.a.active_spec() },
            RecSt { v: b.rs->0, ld: b.ld, active: w.b.active_spec() }, evs, t, path, packets, t0, tp, at, req) && crate::conn::rx_paths_ok(w, evs, path, packets, t0, tp);
        lemma_stayed(t, evs, evs.len() as int, path, packets, t0, tp, at);
    }
}

/// Events of a datagram with no 1-RTT packet move nothing.
proof fn lemma_stayed(t: Seq<RecSt>, evs: Seq<RxRecEv>, x: int, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId)
    requires
        t.len() == evs.len() + 1,
        0 <= x <= evs.len(),
        !has_short(packets),
        forall|y: int| 0 <= y < evs.len() ==> rx_rec_ev_ok(t[y], t[y + 1], #[trigger] evs[y], path, packets, now, tp, at),
    ensures
        t[x].active == t[0].active,
    decreases x,
{
    if x > 0 {
        lemma_stayed(t, evs, x - 1, path, packets, now, tp, at);
        assert(rx_rec_ev_ok(t[x - 1], t[x], evs[x - 1], path, packets, now, tp, at));
    }
}

/// A datagram's loss passes are by the threshold of the path the connection was on as it arrived.
pub proof fn lemma_on_datagram_path(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>)
    requires
        a.rs is Some,
        conn_step_on_datagram(a, b, path, len, packets, error, now, rand),
    ensures
        b.rs is Some,
        b.ld.grew(a.ld),
        super::ld_heard::ld_on(a.ld, b.ld, path_slot(a.paths.paths.active_spec())),
{
    super::ld_marks::lemma_rs_datagram(a, b, path, len, packets, error, now, rand);
    let (w, req) = (b.v_rx_paths(a, len as nat, rand), b.v_rx_rec_req(a, path));
    let (t0, tp) = (b.v_now_spec(), a.v_peer_ack_tp_spec());
    super::conn_vocab::unfold::lemma_unfold_v_rx_paths(b, a, len as nat, rand);
    super::ld_heard::theorem_heard_on_rfc9002_6_1_2(a.rs->0, b.rs->0, a.ld, b.ld, path, packets, t0, tp, req, w);
}

/// The history went on from `o` to `n` by steps that no frame received makes, and that give up no space.
#[verifier::opaque]
pub open spec fn calm(o: LdRun, n: LdRun) -> bool {
    &&& n.grew(o)
    &&& ok_kept(o, n)
    &&& forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Named) && !super::ld_named::by_ack(n.steps[i].act)
        && !(n.steps[i].act is Reset) && !(n.steps[i].act is Discard)
}

pub proof fn lemma_calm_refl(o: LdRun)
    ensures
        calm(o, o),
{
    reveal(calm);
    lemma_grew_refl(o);
}

pub proof fn lemma_calm_trans(a: LdRun, b: LdRun, c: LdRun)
    requires
        calm(a, b),
        calm(b, c),
    ensures
        calm(a, c),
{
    reveal(calm);
    lemma_grew_trans(a, b, c);
    super::ld_rtt::lemma_steps_kept(a, b, c);
    assert forall|i: int| a.steps.len() <= i < c.steps.len() implies !((#[trigger] c.steps[i]).act is Named) && !super::ld_named::by_ack(c.steps[i].act)
        && !(c.steps[i].act is Reset) && !(c.steps[i].act is Discard) by {
        if i < b.steps.len() {
            assert(c.steps[i] == b.steps[i]);
        }
    }
}

pub proof fn lemma_calm_pumped(o: LdRun, n: LdRun, mad: u64)
    requires
        pumped(o, n, mad, false),
    ensures
        calm(o, n),
{
    reveal(calm);
    super::ld_heard::lemma_heard_one_grew(o, n, LdAct::Pump { mad, now: o.now_state().clock });
}

pub proof fn lemma_calm_timed(o: LdRun, n: LdRun, e: LdEnv, t: u64)
    requires
        ld_by(o, n, LdCause::Timer { e, t }),
    ensures
        calm(o, n),
{
    reveal(calm);
    reveal(ld_by);
}

pub proof fn lemma_calm_sent(o: LdRun, n: LdRun, mad: u64, none: bool)
    requires
        ld_polled(o, n, mad, none),
    ensures
        calm(o, n),
{
    reveal(calm);
    reveal(ld_polled);
}

/// Loss recovery has slot `z`'s estimator and no other, all along, no step started one, and the 1-RTT space was never given up.
pub proof fn lemma_homed(r: LdRun, z: PathId, i: int)
    requires
        homed(r, z),
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        r.at(i).v.rtt.dom() == set![z],
        r.at(i).v.cc.dom() == set![z],
        r.at(i).v.space_gen.len() == 3,
        r.at(i).v.space_gen[2] == 0,
        i < r.steps.len() ==> !(r.steps[i].act is Path) && r.steps[i].act != (LdAct::Discard { k: PacketKind::OneRtt }),
    decreases i,
{
    reveal(homed);
    if i == 0 {
        assert(r.at(0).v.rtt.dom() =~= set![z]);
        assert(r.at(0).v.cc.dom() =~= set![z]);
    } else {
        lemma_homed(r, z, i - 1);
        lemma_at(r, i - 1);
        super::ld_after::lemma_three(r, i - 1);
        super::ld_fate::lemma_fit(r, i - 1);
        lemma_home_step(r.at(i - 1), r.steps[i - 1].act, r.at(i), z);
    }
    if i < r.steps.len() {
        lemma_at(r, i);
        assert(homely(r.steps[i].act, z));
    }
}

proof fn lemma_home_step(a: LdState, act: LdAct, b: LdState, z: PathId)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        homely(act, z),
        a.v.rtt.dom() == set![z],
        a.v.cc.dom() == set![z],
        a.v.space_gen.len() == 3,
        a.v.space_gen[2] == 0,
        a.fl.len() == 3,
    ensures
        b.v.rtt.dom() == set![z],
        b.v.cc.dom() == set![z],
        b.v.space_gen.len() == 3,
        b.v.space_gen[2] == 0,
{
    assert(a.v.cc.contains_key(z) && a.v.rtt.contains_key(z));
    super::ld_after::lemma_moved_dom(a, act, b);
    assert(b.v.rtt.dom() =~= set![z]);
    assert(b.v.cc.dom() =~= set![z]);
}

// =====================================================================================================================
// No estimator starts again
// =====================================================================================================================

/// No step of `r` validated a new path, so none put a path's estimator and controller back to their start (RFC 9000 §9.4).
#[verifier::opaque]
pub open spec fn unreset(r: LdRun) -> bool {
    forall|i: int| 0 <= i < r.steps.len() ==> !((#[trigger] r.steps[i]).act is Reset)
}

pub proof fn lemma_unreset_new(r: LdRun)
    requires
        r.steps.len() == 0,
    ensures
        unreset(r),
{
    reveal(unreset);
}

pub proof fn lemma_unreset_on(o: LdRun, n: LdRun)
    requires
        unreset(o),
        n.grew(o),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Reset),
    ensures
        unreset(n),
{
    reveal(unreset);
    reveal(LdRun::grew);
    assert forall|i: int| 0 <= i < n.steps.len() implies !((#[trigger] n.steps[i]).act is Reset) by {
        if i < o.steps.len() {
            assert(n.steps.subrange(0, o.steps.len() as int)[i] == n.steps[i]);
        }
    }
}

pub proof fn lemma_unreset_calm(o: LdRun, n: LdRun)
    requires
        unreset(o),
        calm(o, n),
    ensures
        unreset(n),
{
    reveal(calm);
    lemma_unreset_on(o, n);
}

/// Slot `z`'s controller, and every packet in flight, is in the epoch it began in.
pub proof fn lemma_unreset(r: LdRun, z: PathId, i: int)
    requires
        unreset(r),
        homed(r, z),
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        r.at(i).v.cc.contains_key(z) && r.at(i).v.cc[z].epoch == 0,
        r.at(i).fl.len() == 3,
        forall|k: PacketKind, x: int| 0 <= x < r.at(i).fl[sp(k)].len() ==> (#[trigger] r.at(i).fl[sp(k)][x]).epoch == 0,
    decreases i,
{
    lemma_homed(r, z, i);
    super::ld_after::lemma_three(r, i);
    if i == 0 {
        reveal(homed);
        assert(r.at(0).fl[0].len() == 0 && r.at(0).fl[1].len() == 0 && r.at(0).fl[2].len() == 0);
    } else {
        lemma_unreset(r, z, i - 1);
        lemma_at(r, i - 1);
        lemma_homed(r, z, i - 1);
        super::ld_fate::lemma_fit(r, i - 1);
        assert(!(r.steps[i - 1].act is Reset)) by {
            reveal(unreset);
        }
        let (a, act, b) = (r.at(i - 1), r.steps[i - 1].act, r.at(i));
        lemma_epoch_step(a, act, b, z);
        assert forall|k: PacketKind, x: int| 0 <= x < b.fl[sp(k)].len() implies (#[trigger] b.fl[sp(k)][x]).epoch == 0 by {
            lemma_epoch_flight(a, act, b, z, k, x);
        }
    }
}

/// A step other than `Reset` keeps the epoch.
#[verifier::spinoff_prover]
proof fn lemma_epoch_step(a: LdState, act: LdAct, b: LdState, z: PathId)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        !(act is Reset) && !(act is Path),
        a.v.cc.dom() == set![z],
        a.v.cc[z].epoch == 0,
    ensures
        b.v.cc[z].epoch == 0,
{
    assert(a.v.cc.contains_key(z));
}

/// The packets in flight after a step were before it, or it sent one in its path's epoch.
#[verifier::spinoff_prover]
proof fn lemma_epoch_flight(a: LdState, act: LdAct, b: LdState, z: PathId, k: PacketKind, x: int)
    requires
        ld_step(a, act, b),
        a.v.cc.dom() == set![z],
        a.v.cc[z].epoch == 0,
        a.fl.len() == 3,
        forall|x: int| 0 <= x < a.fl[sp(k)].len() ==> (#[trigger] a.fl[sp(k)][x]).epoch == 0,
        0 <= x < b.fl[sp(k)].len(),
    ensures
        b.fl[sp(k)][x].epoch == 0,
{
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    match act {
        LdAct::Sent { k: k2, r, .. } if sp(k2) == sp(k) => {
            assert(a.v.cc.dom().contains(r.path));
            if x < s.len() {
                assert(t[x] == s[x]);
            }
        },
        LdAct::Acked { k: k2, i, j, .. } if sp(k2) == sp(k) => {
            assert(s[if x < i { x } else { x - i + j }].epoch == 0);
        },
        LdAct::Lost { k: k2, n, .. } if sp(k2) == sp(k) => {
            assert(t[x] == s[x + n]);
        },
        LdAct::Evicted { k: k2 } if sp(k2) == sp(k) => {
            lemma_evict_recs(s);
            assert(t[x].epoch == s[if x < 1 { x } else { x + 1 }].epoch);
        },
        LdAct::Discard { k: k2 } => {
            assert(sp(k2) != sp(k));
            assert(t[x] == s[x]);
        },
        _ => {
            assert(t[x] == s[x]);
        },
    }
}

// =====================================================================================================================
// The steps of the frames received
// =====================================================================================================================

/// A step after the `i`th that is a frame's comes after an ACK frame's first.
pub open spec fn led_from(r: LdRun, i: int) -> bool {
    forall|q: int| i <= q < r.steps.len() && !no_frames((#[trigger] r.steps[q]).act) ==> exists|n: int| i <= n <= q && (#[trigger] r.steps[n]).act is Named
}

pub open spec fn no_answer(xs: Seq<(PacketKind, SpecFrame)>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]).1 is PathResponse)
}

/// The steps of frames with no PATH_RESPONSE among them: each begins with an ACK frame's, and none resets a path or runs the backlog.
pub proof fn lemma_frames_led(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
        no_answer(xs),
    ensures
        n.grew(o),
        led_from(n, o.steps.len() as int),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> rx_step((#[trigger] n.steps[i]).act),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_grew_refl(o);
        lemma_led_idle(o, o, n);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        assert forall|i: int| 0 <= i < xs.drop_last().len() implies !((#[trigger] xs.drop_last()[i]).1 is PathResponse) by {
            assert(xs.drop_last()[i] == xs[i]);
        }
        lemma_frames_led(o, a, xs.drop_last(), now, tp);
        assert(!(xs[xs.len() - 1].1 is PathResponse));
        if let SpecFrame::Ack(f) = xs.last().1 {
            lemma_led_ack(o, a, b, xs.last().0, f, clamped(now, a.now_state().clock), tp.mad);
        }
        lemma_led_idle(o, b, n);
    }
}

/// No frame's step marks a path: the marks are a poll's own (`ld_marks`).
pub proof fn lemma_frames_unlimited(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
    ensures
        o.steps.len() <= n.steps.len(),
        n.steps.take(o.steps.len() as int) =~= o.steps,
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Limited),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        reveal(ld_idle);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_frames_unlimited(o, a, xs.drop_last(), now, tp);
        match xs.last().1 {
            SpecFrame::Ack(_) => {
                let one = seq![xs.last()];
                assert(ld_frames(a, b, one, now, tp)) by {
                    reveal_with_fuel(ld_frames, 2);
                    lemma_idle_refl(a);
                    lemma_idle_refl(b);
                    assert(one.drop_last() =~= Seq::<(PacketKind, SpecFrame)>::empty());
                    assert(one.last() == xs.last());
                }
                lemma_frames_led(a, b, one, now, tp);
                assert forall|i: int| a.steps.len() <= i < b.steps.len() implies !((#[trigger] b.steps[i]).act is Limited) by {
                    assert(rx_step(b.steps[i].act));
                }
                reveal(LdRun::grew);
            },
            SpecFrame::PathResponse(_) => {
                if b != a {
                    let q = choose|q: u64| #[trigger] did_one(a, b, LdAct::Reset { q });
                    reveal(did_one);
                }
            },
            _ => {},
        }
        reveal(ld_idle);
        assert(n.steps.take(o.steps.len() as int) =~= o.steps) by {
            assert forall|i: int| 0 <= i < o.steps.len() implies n.steps[i] == o.steps[i] by {
                assert(b.steps.take(a.steps.len() as int)[i] == a.steps[i]);
                assert(n.steps.take(b.steps.len() as int)[i] == b.steps[i]);
                assert(a.steps.take(o.steps.len() as int)[i] == o.steps[i]);
            }
        }
        assert forall|i: int| o.steps.len() <= i < n.steps.len() implies !((#[trigger] n.steps[i]).act is Limited) by {
            if i < a.steps.len() {
                assert(b.steps.take(a.steps.len() as int)[i] == a.steps[i]);
                assert(n.steps.take(b.steps.len() as int)[i] == b.steps[i]);
            } else if i < b.steps.len() {
                assert(n.steps.take(b.steps.len() as int)[i] == b.steps[i]);
            } else {
                assert(no_frames(n.steps[i].act));
            }
        }
    }
}

/// A step of a packet received.
pub open spec fn rx_step(act: LdAct) -> bool {
    no_frames(act) || act is Named || act is LossTime || act is Lost || super::ld_named::by_ack(act)
}

/// Steps of no frame after `b`.
proof fn lemma_led_idle(o: LdRun, b: LdRun, n: LdRun)
    requires
        b.grew(o),
        led_from(b, o.steps.len() as int),
        forall|i: int| o.steps.len() <= i < b.steps.len() ==> rx_step((#[trigger] b.steps[i]).act),
        ld_idle(b, n),
    ensures
        n.grew(o),
        led_from(n, o.steps.len() as int),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> rx_step((#[trigger] n.steps[i]).act),
{
    super::ld_after::lemma_idle_grew(b, n);
    lemma_grew_trans(o, b, n);
    reveal(ld_idle);
    let l = b.steps.len() as int;
    assert forall|i: int| 0 <= i < l implies n.steps[i] == #[trigger] b.steps[i] by {
        assert(n.steps.take(l)[i] == n.steps[i]);
    }
    assert forall|i: int| o.steps.len() <= i < n.steps.len() implies rx_step((#[trigger] n.steps[i]).act) by {
        if i < l {
            assert(rx_step(b.steps[i].act));
        }
    }
    assert forall|q: int| o.steps.len() <= q < n.steps.len() && !no_frames((#[trigger] n.steps[q]).act) implies exists|x: int| o.steps.len() <= x <= q
        && (#[trigger] n.steps[x]).act is Named by {
        assert(q < l && !no_frames(b.steps[q].act));
        let x = choose|x: int| o.steps.len() <= x <= q && (#[trigger] b.steps[x]).act is Named;
        assert(n.steps[x].act is Named);
    }
}

/// An ACK frame's after `a`.
proof fn lemma_led_ack(o: LdRun, a: LdRun, b: LdRun, k: PacketKind, f: crate::ack::SpecAck, now: u64, mad: u64)
    requires
        a.grew(o),
        led_from(a, o.steps.len() as int),
        forall|i: int| o.steps.len() <= i < a.steps.len() ==> rx_step((#[trigger] a.steps[i]).act),
        super::ld_heard::ld_ack(a, b, k, f, now, mad),
    ensures
        b.grew(o),
        led_from(b, o.steps.len() as int),
        forall|i: int| o.steps.len() <= i < b.steps.len() ==> rx_step((#[trigger] b.steps[i]).act),
{
    super::ld_named::lemma_ack_acts(a, b, k, f, now, mad);
    lemma_grew_trans(o, a, b);
    reveal(LdRun::grew);
    let l = a.steps.len() as int;
    assert forall|i: int| 0 <= i < l implies b.steps[i] == #[trigger] a.steps[i] by {
        assert(b.steps.subrange(0, l)[i] == b.steps[i]);
    }
    assert forall|i: int| o.steps.len() <= i < b.steps.len() implies rx_step((#[trigger] b.steps[i]).act) by {
        if i < l {
            assert(rx_step(a.steps[i].act));
        }
    }
    assert forall|q: int| o.steps.len() <= q < b.steps.len() && !no_frames((#[trigger] b.steps[q]).act) implies exists|x: int| o.steps.len() <= x <= q
        && (#[trigger] b.steps[x]).act is Named by {
        if q < l {
            assert(!no_frames(a.steps[q].act));
            let x = choose|x: int| o.steps.len() <= x <= q && (#[trigger] a.steps[x]).act is Named;
            assert(b.steps[x].act is Named);
        } else {
            assert(b.steps[l].act is Named);
        }
    }
}

} // verus!
