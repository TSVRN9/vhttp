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
use crate::conn::{lemma_rx_rec_steps_unfold, rx_rec_chain, rx_rec_ev_ok, RecSt, RxRecEv};
use crate::datagram::{PathId, SpecPlain};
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
    super::ld_told::lemma_idle_grew(o, n);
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

pub proof fn lemma_homed_sent(o: LdRun, n: LdRun, mad: u64, z: PathId)
    requires
        homed(o, z),
        ld_sent(o, n, mad),
    ensures
        homed(n, z),
{
    reveal(ld_sent);
    lemma_homed_on(o, n, z);
}

/// One event of a datagram on `path`.
#[verifier::spinoff_prover]
proof fn lemma_homed_ev(o: RecSt, n: RecSt, e: RxRecEv, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp)
    requires
        homed(o.ld, path_slot(path)),
        rx_rec_ev_ok(o, n, e, path, packets, now, tp),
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
    }
}

proof fn lemma_homed_evs(t: Seq<RecSt>, evs: Seq<RxRecEv>, x: int, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp)
    requires
        t.len() == evs.len() + 1,
        0 <= x <= evs.len(),
        homed(t[0].ld, path_slot(path)),
        forall|x: int| 0 <= x < evs.len() ==> rx_rec_ev_ok(t[x], t[x + 1], #[trigger] evs[x], path, packets, now, tp),
    ensures
        homed(t[x].ld, path_slot(path)),
    decreases x,
{
    if x > 0 {
        lemma_homed_evs(t, evs, x - 1, path, packets, now, tp);
        assert(rx_rec_ev_ok(t[x - 1], t[x - 1 + 1], evs[x - 1], path, packets, now, tp));
        lemma_homed_ev(t[x - 1], t[x], evs[x - 1], path, packets, now, tp);
    }
}

/// A datagram.
#[verifier::spinoff_prover]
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
    let (t0, tp) = (b.v_now_spec(), a.v_peer_ack_tp_spec());
    lemma_rx_rec_steps_unfold(a.rs, b.rs, a.ld, b.ld, path, packets, t0, tp, req, w);
    let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(RecSt { v: a.rs->0, ld: a.ld }, RecSt { v: b.rs->0, ld: b.ld },
        evs, t, path, packets, t0, tp, req) && crate::conn::rx_paths_ok(w, evs, path, packets, t0, tp);
    lemma_homed_evs(t, evs, evs.len() as int, path, packets, t0, tp);
}

/// The history went on from `o` to `n` by steps that no frame received makes.
#[verifier::opaque]
pub open spec fn calm(o: LdRun, n: LdRun) -> bool {
    n.grew(o) && forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Named) && !super::ld_named::by_ack(n.steps[i].act)
        && !(n.steps[i].act is Reset)
}

pub proof fn lemma_calm_refl(o: LdRun)
    ensures
        calm(o, o),
{
    reveal(calm);
    lemma_grew_refl(o);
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

pub proof fn lemma_calm_sent(o: LdRun, n: LdRun, mad: u64)
    requires
        ld_sent(o, n, mad),
    ensures
        calm(o, n),
{
    reveal(calm);
    reveal(ld_sent);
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
        super::ld_told::lemma_three(r, i - 1);
        super::ld_fate::lemma_fit(r, i - 1);
        lemma_home_step(r.at(i - 1), r.steps[i - 1].act, r.at(i), z);
    }
    if i < r.steps.len() {
        lemma_at(r, i);
        assert(homely(r.steps[i].act, z));
    }
}

#[verifier::spinoff_prover]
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
    super::ld_told::lemma_moved_dom(a, act, b);
    assert(b.v.rtt.dom() =~= set![z]);
    assert(b.v.cc.dom() =~= set![z]);
}

} // verus!
