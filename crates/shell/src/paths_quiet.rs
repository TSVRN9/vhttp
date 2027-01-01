//! A unit that hears no datagram keeps every path's round trip and what each space has in flight (row mm-rec-paths,
//! docs/areas/cl-recpaths.md): no step of its recovery reads an ACK frame or starts a path again, so a packet in flight is one that
//! was before, or one sent in its path's current epoch; and the acts it writes open nothing and forget nothing, so they make no packet
//! too old. The window of such a unit is `paths_q_quiet::lemma_quiet_win`.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::{agrees, all_judged, decided};
use crate::exact::*;
use crate::home_ack::{apart_all, lemma_flown_pkt, lemma_pkt_flown};
use crate::home_rtt::tps_as;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::paths_carry::*;
use crate::paths_fated::*;
use crate::paths_packet::*;
use crate::paths_q::of_queue;
#[cfg(verus_keep_ghost)]
use crate::paths_q_ack::{as_fate, flying_ok};
use crate::paths_run::*;
use quic::api_spec::ld_aloft::{lemma_in_sents, lemma_sents_in};
use quic::api_spec::ld_fate::lemma_sents_grow;
use quic::api_spec::ld_fold::{detects, Fate};
use quic::api_spec::ld_run::after_acked;
use crate::paths_win::win_all;
use crate::recs::{flights, recorded, tied, Flown};
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rec_inv, sp};
use quic::api_spec::conn_api::{SpecRecord, SpecRecovery};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::{lemma_step_at, lemma_three};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_fit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{act_sent, ld_ok, ld_step, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::carries;
use quic::datagram::SpecOutPacket;
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// One step
// =====================================================================================================================

/// The same packet, on the same path, of the same epoch.
pub open spec fn same_sent(x: SpecRecord, y: SpecRecord) -> bool {
    x.pn == y.pn && x.time == y.time && x.path == y.path && x.epoch == y.epoch
}

/// Every path of `s` is one of `t`, of the same epoch.
pub open spec fn epochs_kept(s: LdState, t: LdState) -> bool {
    forall|q: PathId| #[trigger] s.v.cc.contains_key(q) ==> t.v.cc.contains_key(q) && t.v.cc[q].epoch == s.v.cc[q].epoch
}

/// A step that reads no ACK frame and starts no path again.
pub open spec fn mild(act: LdAct) -> bool {
    !(act is Named) && !(act is Sample) && !(act is Reset)
}

#[verifier::spinoff_prover]
proof fn lemma_step_epochs(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        mild(act),
    ensures
        epochs_kept(a, b),
        forall|i: int| 0 <= i < a.v.space_gen.len() && i < b.v.space_gen.len() && #[trigger] b.v.space_gen[i] == 0 ==> a.v.space_gen[i] == 0,
{
    match act {
        LdAct::Pump { .. } => {
            assert(quic::api::recovery::rec_step_pump(a.v, b.v, act->Pump_mad, act->Pump_now));
            lemma_pump_epochs(a, act->Pump_mad, act->Pump_now, b);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_pump_epochs(a: LdState, mad: u64, now: u64, b: LdState)
    requires
        quic::api::recovery::rec_step_pump(a.v, b.v, mad, now),
    ensures
        epochs_kept(a, b),
        b.v.space_gen == a.v.space_gen,
{
    let v = a.v;
    if v.teardown == 0 && v.backlog.len() > 0 {
        let x = v.backlog[0];
        let r = x.records[x.next as int];
        assert forall|q: PathId| #[trigger] v.cc.contains_key(q) implies b.v.cc.contains_key(q) && b.v.cc[q].epoch == v.cc[q].epoch by {
            if q == r.path {
                assert(quic::api::recovery::cc_on_lost(v.cc[q], r, now).epoch == v.cc[q].epoch);
                assert(quic::api::recovery::cc_on_acked(v.cc[q], r).epoch == v.cc[q].epoch);
            }
        }
    }
}

/// The record at `x` after an eviction was in flight before it.
proof fn lemma_evict_flight(s: Seq<SpecRecord>, lot: int, t: Seq<SpecRecord>, x: int)
    requires
        0 <= lot,
        s.len() >= lot + 2,
        t == quic::api_spec::ld_run::evict_recs(s, lot),
        0 <= x < t.len(),
    ensures
        exists|y: int| 0 <= y < s.len() && same_sent(#[trigger] s[y], t[x]),
{
    let y = if x < 1 { x } else { x + lot };
    quic::api_spec::ld_run::lemma_evict_recs(s, lot);
    assert(t[x] == quic::api_spec::ld_run::evict_recs(s, lot)[x]);
    assert(same_sent(s[y], t[x]));
}

/// What is in flight after it was before it, or it sent it: in its path's current epoch, at the time the history is at.
#[verifier::spinoff_prover]
proof fn lemma_step_flight(a: LdState, act: LdAct, b: LdState, k: PacketKind, x: int)
    requires
        ld_step(a, act, b),
        a.fl.len() == 3,
        0 <= x < b.fl[sp(k)].len(),
    ensures
        (exists|y: int| 0 <= y < a.fl[sp(k)].len() && same_sent(#[trigger] a.fl[sp(k)][y], b.fl[sp(k)][x])) || (act matches LdAct::Sent { k: k2, r, .. } && k2 == k
            && r == b.fl[sp(k)][x] && a.v.cc.contains_key(r.path) && r.epoch == a.v.cc[r.path].epoch && r.time == b.clock),
{
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    match act {
        LdAct::Sent { k: k2, r, .. } if sp(k2) == sp(k) => {
            assert(k2 == k);
            if x < s.len() {
                assert(t[x] == s[x]);
                assert(same_sent(s[x], t[x]));
            }
        },
        LdAct::Acked { k: k2, i, j, .. } if sp(k2) == sp(k) => {
            let y = if x < i { x } else { x - i + j };
            assert(0 <= y < s.len() && same_sent(s[y], t[x]));
        },
        LdAct::Lost { k: k2, n, .. } if sp(k2) == sp(k) => {
            assert(t[x] == s[x + n]);
            assert(same_sent(s[x + n], t[x]));
        },
        LdAct::Evicted { k: k2, .. } if sp(k2) == sp(k) => {
            // the records after the oldest are given up, so the head and its loss time stay
            lemma_evict_flight(s, quic::api_spec::ld_run::evict_n(a, k2), t, x);
        },
        LdAct::Discard { k: k2 } => {
            assert(sp(k2) != sp(k));
            assert(t[x] == s[x]);
            assert(same_sent(s[x], t[x]));
        },
        _ => {
            assert(t[x] == s[x]);
            assert(same_sent(s[x], t[x]));
        },
    }
}

/// The clock does not go back, and only an ACK frame names a number.
proof fn lemma_step_rest(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        mild(act),
    ensures
        a.clock <= b.clock,
        b.la == a.la,
{
}

// =====================================================================================================================
// Many
// =====================================================================================================================

/// `y`, of space `k`, was in flight at the `o`th step, or one of the steps from there to the `j`th sent it in the epoch its path is in
/// at the `j`th.
pub open spec fn from_old(r: LdRun, o: int, j: int, k: PacketKind, y: SpecRecord) -> bool {
    ||| exists|x: int| 0 <= x < r.at(o).fl[sp(k)].len() && same_sent(#[trigger] r.at(o).fl[sp(k)][x], y)
    ||| exists|n: int| sents(r.steps.take(o)).len() <= n < sents(r.steps.take(j)).len() && (#[trigger] sents(r.steps.take(j))[n]).0 == k
        && same_sent(sents(r.steps.take(j))[n].1, y) && r.at(j).v.cc.contains_key(y.path) && y.epoch == r.at(j).v.cc[y.path].epoch && y.time <= r.at(j).clock
}

/// What holds at the `j`th step, against the `o`th.
#[verifier::opaque]
pub open spec fn since(r: LdRun, o: int, j: int) -> bool {
    &&& epochs_kept(r.at(o), r.at(j))
    &&& r.at(o).clock <= r.at(j).clock
    &&& r.at(j).la == r.at(o).la
    &&& forall|i: int| 0 <= i < 3 && #[trigger] r.at(j).v.space_gen[i] == 0 ==> r.at(o).v.space_gen[i] == 0
    &&& forall|k: PacketKind, x: int| 0 <= x < r.at(j).fl[sp(k)].len() ==> from_old(r, o, j, k, #[trigger] r.at(j).fl[sp(k)][x])
}

proof fn lemma_gens_three(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        r.at(i).v.space_gen.len() == 3,
{
    if i > 0 {
        reveal(quic::api_spec::ld_run::ld_ok);
        reveal(quic::api_spec::ld_run::ld_fit);
        assert(quic::api_spec::ld_run::ld_fit(r.steps[i - 1].to));
    } else {
        reveal(quic::api_spec::ld_run::ld_ok);
    }
}

proof fn lemma_sents_step(r: LdRun, j: int)
    requires
        0 <= j < r.steps.len(),
    ensures
        sents(r.steps.take(j + 1)) == sents(r.steps.take(j)) + act_sent(r.steps[j].act),
{
    assert(r.steps.take(j + 1).drop_last() =~= r.steps.take(j));
    assert(r.steps.take(j + 1).last() == r.steps[j]);
    reveal_with_fuel(sents, 2);
}

#[verifier::spinoff_prover]
proof fn lemma_from_on(r: LdRun, o: int, j: int, k: PacketKind, y: SpecRecord, z: SpecRecord)
    requires
        0 <= o <= j < r.steps.len(),
        from_old(r, o, j, k, y),
        same_sent(y, z),
        epochs_kept(r.at(j), r.at(j + 1)),
        r.at(j).clock <= r.at(j + 1).clock,
    ensures
        from_old(r, o, j + 1, k, z),
{
    lemma_sents_step(r, j);
    if exists|x: int| 0 <= x < r.at(o).fl[sp(k)].len() && same_sent(#[trigger] r.at(o).fl[sp(k)][x], y) {
        let x = choose|x: int| 0 <= x < r.at(o).fl[sp(k)].len() && same_sent(#[trigger] r.at(o).fl[sp(k)][x], y);
        assert(same_sent(r.at(o).fl[sp(k)][x], z));
    } else {
        let n = choose|n: int| sents(r.steps.take(o)).len() <= n < sents(r.steps.take(j)).len() && (#[trigger] sents(r.steps.take(j))[n]).0 == k
            && same_sent(sents(r.steps.take(j))[n].1, y) && r.at(j).v.cc.contains_key(y.path) && y.epoch == r.at(j).v.cc[y.path].epoch && y.time <= r.at(j).clock;
        assert(sents(r.steps.take(j + 1))[n] == sents(r.steps.take(j))[n]);
        assert(r.at(j).v.cc.contains_key(z.path));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sents_on(r: LdRun, o: int, j: int)
    requires
        0 <= o <= j <= r.steps.len(),
    ensures
        sents(r.steps.take(o)).len() <= sents(r.steps.take(j)).len(),
    decreases j - o,
{
    if o < j {
        lemma_sents_on(r, o, j - 1);
        lemma_sents_step(r, j - 1);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_since_step(r: LdRun, o: int, j: int)
    requires
        ld_ok(r),
        0 <= o <= j < r.steps.len(),
        mild(r.steps[j].act),
        since(r, o, j),
    ensures
        since(r, o, j + 1),
{
    let (a, act, b) = (r.at(j), r.steps[j].act, r.at(j + 1));
    lemma_step_at(r, j);
    lemma_three(r, j);
    lemma_three(r, j + 1);
    lemma_gens_three(r, j);
    lemma_gens_three(r, j + 1);
    lemma_step_epochs(a, act, b);
    lemma_step_rest(a, act, b);
    assert forall|k: PacketKind, x: int| 0 <= x < b.fl[sp(k)].len() implies from_old(r, o, j + 1, k, #[trigger] b.fl[sp(k)][x]) by {
        lemma_since_flight(r, o, j, k, x);
    }
    reveal(since);
}

#[verifier::spinoff_prover]
proof fn lemma_since_flight(r: LdRun, o: int, j: int, k: PacketKind, x: int)
    requires
        0 <= o <= j < r.steps.len(),
        ld_step(r.at(j), r.steps[j].act, r.at(j + 1)),
        r.at(j).fl.len() == 3,
        epochs_kept(r.at(j), r.at(j + 1)),
        r.at(j).clock <= r.at(j + 1).clock,
        since(r, o, j),
        0 <= x < r.at(j + 1).fl[sp(k)].len(),
    ensures
        from_old(r, o, j + 1, k, r.at(j + 1).fl[sp(k)][x]),
{
    let (a, act, b) = (r.at(j), r.steps[j].act, r.at(j + 1));
    let z = b.fl[sp(k)][x];
    lemma_step_flight(a, act, b, k, x);
    if exists|y: int| 0 <= y < a.fl[sp(k)].len() && same_sent(#[trigger] a.fl[sp(k)][y], z) {
        let y = choose|y: int| 0 <= y < a.fl[sp(k)].len() && same_sent(#[trigger] a.fl[sp(k)][y], z);
        assert(from_old(r, o, j, k, a.fl[sp(k)][y])) by {
            reveal(since);
        }
        lemma_from_on(r, o, j, k, a.fl[sp(k)][y], z);
    } else {
        lemma_sents_on(r, o, j);
        lemma_sents_step(r, j);
        let n = sents(r.steps.take(j)).len() as int;
        assert(sents(r.steps.take(j + 1))[n] == (k, z));
        assert(b.v.cc.contains_key(z.path) && z.epoch == b.v.cc[z.path].epoch);
        assert(same_sent(sents(r.steps.take(j + 1))[n].1, z));
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_since(r: LdRun, o: int, j: int)
    requires
        ld_ok(r),
        0 <= o <= j <= r.steps.len(),
        forall|v: int| o <= v < r.steps.len() ==> mild((#[trigger] r.steps[v]).act),
    ensures
        since(r, o, j),
    decreases j - o,
{
    if o == j {
        assert forall|k: PacketKind, x: int| 0 <= x < r.at(o).fl[sp(k)].len() implies from_old(r, o, o, k, #[trigger] r.at(o).fl[sp(k)][x]) by {
            assert(same_sent(r.at(o).fl[sp(k)][x], r.at(o).fl[sp(k)][x]));
        }
        reveal(since);
    } else {
        lemma_since(r, o, j - 1);
        assert(mild(r.steps[j - 1].act));
        lemma_since_step(r, o, j - 1);
    }
}

// =====================================================================================================================
// The acts
// =====================================================================================================================

/// Acts that open no packet and forget no path.
pub open spec fn still_shut(t: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> !((#[trigger] t[i]) is Opened || t[i] is Dropped)
}

proof fn lemma_shut_last(t: Seq<Act>)
    requires
        t.len() > 0,
        still_shut(t),
    ensures
        still_shut(t.drop_last()),
        !(t.last() is Opened || t.last() is Dropped),
{
    assert forall|i: int| 0 <= i < t.drop_last().len() implies !((#[trigger] t.drop_last()[i]) is Opened || t.drop_last()[i] is Dropped) by {
        assert(t.drop_last()[i] == t[i]);
    }
    assert(t[t.len() - 1] == t.last());
}

proof fn lemma_cat_last(a: Seq<Act>, t: Seq<Act>)
    requires
        t.len() > 0,
    ensures
        (a + t).drop_last() == a + t.drop_last(),
        (a + t).last() == t.last(),
        a + t == (a + t.drop_last()).push(t.last()),
{
    assert((a + t).drop_last() =~= a + t.drop_last());
    assert(a + t =~= (a + t.drop_last()).push(t.last()));
}

/// They take no frame in.
proof fn lemma_shut_frames(h: Seq<Ev>, a: Seq<Act>, t: Seq<Act>)
    requires
        still_shut(t),
    ensures
        frames_in(h, a + t) == frames_in(h, a),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(a + t =~= a);
    } else {
        lemma_shut_last(t);
        lemma_cat_last(a, t);
        lemma_shut_frames(h, a, t.drop_last());
        assert(frames_in(h, a + t) =~= frames_in(h, a + t.drop_last()));
    }
}

/// What they send comes after what was sent.
#[verifier::spinoff_prover]
proof fn lemma_cat_pkts(h: Seq<Ev>, a: Seq<Act>, t: Seq<Act>)
    ensures
        pkts(h, a + t) == pkts(h, a) + pkts(h, t),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(a + t =~= a);
        assert(pkts(h, a) + pkts(h, t) =~= pkts(h, a));
    } else {
        let u = t.drop_last();
        lemma_cat_last(a, t);
        lemma_cat_pkts(h, a, u);
        lemma_pkts_push(h, a + u, t.last());
        lemma_pkts_push(h, u, t.last());
        assert(u.push(t.last()) =~= t);
        lemma_seq_assoc(pkts(h, a), pkts(h, u), sent_pkts(h, t.last()));
    }
}

spec fn sent_pkts(h: Seq<Ev>, y: Act) -> Seq<Pkt> {
    match y {
        Act::Sent { at, ps, .. } => ps.map_values(|p: SpecOutPacket| pkt_of(ev_now(h[at]), ev_peer(h[at]), p)),
        _ => Seq::empty(),
    }
}

proof fn lemma_pkts_push(h: Seq<Ev>, a: Seq<Act>, y: Act)
    ensures
        pkts(h, a.push(y)) == pkts(h, a) + sent_pkts(h, y),
{
    hide(pkt_of);
    assert(a.push(y).drop_last() =~= a);
    assert(a.push(y).last() == y);
}

proof fn lemma_seq_assoc<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>)
    ensures
        (a + b) + c == a + (b + c),
{
    assert((a + b) + c =~= a + (b + c));
}

#[verifier::spinoff_prover]
proof fn lemma_cat_flights(h: Seq<Ev>, a: Seq<Act>, t: Seq<Act>)
    ensures
        flights(h, a + t) == flights(h, a) + flights(h, t),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(a + t =~= a);
        assert(flights(h, a) + flights(h, t) =~= flights(h, a));
    } else {
        let u = t.drop_last();
        lemma_cat_last(a, t);
        lemma_cat_flights(h, a, u);
        lemma_flights_push(h, a + u, t.last());
        lemma_flights_push(h, u, t.last());
        assert(u.push(t.last()) =~= t);
        lemma_seq_assoc(flights(h, a), flights(h, u), sent_flights(h, t.last()));
    }
}

spec fn sent_flights(h: Seq<Ev>, y: Act) -> Seq<crate::recs::Flown> {
    match y {
        Act::Sent { at, ps, .. } => crate::recs::flown(h[at], ps),
        _ => Seq::empty(),
    }
}

proof fn lemma_flights_push(h: Seq<Ev>, a: Seq<Act>, y: Act)
    ensures
        flights(h, a.push(y)) == flights(h, a) + sent_flights(h, y),
{
    hide(crate::recs::flown);
    assert(a.push(y).drop_last() =~= a);
    assert(a.push(y).last() == y);
    assert(flights(h, a) + Seq::<crate::recs::Flown>::empty() =~= flights(h, a));
}

/// An act that opens nothing and forgets no path makes no packet too old (RFC 9000 §9.4).
#[verifier::spinoff_prover]
proof fn lemma_old_one(h: Seq<Ev>, a: Seq<Act>, y: Act, x: Pkt)
    requires
        !(y is Opened || y is Dropped),
    ensures
        too_old(h, a.push(y), x) == too_old(h, a, x),
{
    hide(find_pkt);
    hide(pkts);
    hide(validated);
    let b = a.push(y);
    assert(b.take(b.len() as int) =~= b);
    assert forall|j: int| 0 <= j <= a.len() implies #[trigger] b.take(j) == a.take(j) by {
        assert(b.take(j) =~= a.take(j));
    }
    assert(!confirms(h, b, x.to));
    lemma_old_one_drop(h, a, y, x);
    if exists|j: int| 0 <= j <= b.len() && #[trigger] confirms(h, b.take(j), x.to) && find_pkt(pkts(h, b.take(j)), x.k, x.pn) is Some {
        let j = choose|j: int| 0 <= j <= b.len() && #[trigger] confirms(h, b.take(j), x.to) && find_pkt(pkts(h, b.take(j)), x.k, x.pn) is Some;
        assert(j <= a.len());
        assert(confirms(h, a.take(j), x.to));
    }
    if exists|j: int| 0 <= j <= a.len() && #[trigger] confirms(h, a.take(j), x.to) && find_pkt(pkts(h, a.take(j)), x.k, x.pn) is Some {
        let j = choose|j: int| 0 <= j <= a.len() && #[trigger] confirms(h, a.take(j), x.to) && find_pkt(pkts(h, a.take(j)), x.k, x.pn) is Some;
        assert(confirms(h, b.take(j), x.to));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_old_one_drop(h: Seq<Ev>, a: Seq<Act>, y: Act, x: Pkt)
    requires
        !(y is Dropped),
    ensures
        before_drop(h, a.push(y), x) == before_drop(h, a, x),
{
    hide(find_pkt);
    hide(pkts);
    let b = a.push(y);
    if before_drop(h, b, x) {
        let j = choose|j: int| 0 <= j < b.len() && #[trigger] b[j] == (Act::Dropped { to: x.to }) && find_pkt(pkts(h, b.take(j)), x.k, x.pn) is Some;
        assert(j < a.len());
        assert(b.take(j) =~= a.take(j));
        assert(a[j] == b[j]);
    }
    if before_drop(h, a, x) {
        let j = choose|j: int| 0 <= j < a.len() && #[trigger] a[j] == (Act::Dropped { to: x.to }) && find_pkt(pkts(h, a.take(j)), x.k, x.pn) is Some;
        assert(b.take(j) =~= a.take(j));
        assert(b[j] == a[j]);
    }
}

proof fn lemma_shut_old(h: Seq<Ev>, a: Seq<Act>, t: Seq<Act>, x: Pkt)
    requires
        still_shut(t),
    ensures
        too_old(h, a + t, x) == too_old(h, a, x),
    decreases t.len(),
{
    hide(too_old);
    if t.len() == 0 {
        assert(a + t =~= a);
    } else {
        lemma_shut_last(t);
        lemma_cat_last(a, t);
        lemma_shut_old(h, a, t.drop_last(), x);
        lemma_old_one(h, a + t.drop_last(), t.last(), x);
    }
}

// =====================================================================================================================
// What is in flight
// =====================================================================================================================

/// The facts of the acts `b` before the unit, at the `o`th step of `r`, and of the acts `b + t` after it, at its end.
pub open spec fn quiet_from(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, r: LdRun, o: int, m: Map<PathId, Addr>) -> bool {
    &&& ld_ok(r)
    &&& 0 <= o <= r.steps.len()
    &&& forall|v: int| o <= v < r.steps.len() ==> mild((#[trigger] r.steps[v]).act)
    &&& still_shut(t)
    &&& addrs_apart(m)
    &&& sents(r.steps.take(o)).len() == flights(h, b).len()
    &&& ledger(h, b + t, r, r.steps.len() as int, m)
    &&& apart_all(pkts(h, b + t))
}

/// The records that the unit has sent by the `j`th step are the flights of `a` after those of `b`.
pub open spec fn sent_by(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, r: LdRun, j: int, m: Map<PathId, Addr>) -> bool {
    let (s, f) = (sents(r.steps.take(j)), flights(h, a));
    &&& s.len() <= f.len()
    &&& forall|n: int| flights(h, b).len() <= n < s.len() ==> recorded(#[trigger] s[n], f[n], m)
}

/// What holds at the `j`th step of a unit whose acts before it were `b`, and `b + t` by then.
pub open spec fn tab_from(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, r: LdRun, o: int, j: int, m: Map<PathId, Addr>) -> bool {
    &&& since(r, o, j)
    &&& 0 <= o <= j <= r.steps.len()
    &&& still_shut(t)
    &&& addrs_apart(m)
    &&& sents(r.steps.take(o)).len() == flights(h, b).len()
    &&& sent_by(h, b, b + t, r, j, m)
    &&& apart_all(pkts(h, b + t))
}

/// Every record in flight at the `j`th step of a unit that hears no datagram is of `of_tab`, given those before the unit (RFC 9002
/// §A.1: what a loss pass of the unit reads). `b + t` is any acts that hold what it had sent by that step.
pub proof fn lemma_quiet_tab_at(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, r: LdRun, o: int, j: int, m: Map<PathId, Addr>, k: PacketKind)
    requires
        ld_ok(r),
        0 <= o <= j <= r.steps.len(),
        forall|v: int| o <= v < r.steps.len() ==> mild((#[trigger] r.steps[v]).act),
        still_shut(t),
        addrs_apart(m),
        sents(r.steps.take(o)).len() == flights(h, b).len(),
        sent_by(h, b, b + t, r, j, m),
        apart_all(pkts(h, b + t)),
        forall|x: int| 0 <= x < r.at(o).fl[sp(k)].len() ==> #[trigger] of_tab(h, b, k, r.at(o), m, x),
    ensures
        forall|y: int| 0 <= y < r.at(j).fl[sp(k)].len() ==> #[trigger] of_tab(h, b + t, k, r.at(j), m, y),
{
    lemma_since(r, o, j);
    assert forall|y: int| 0 <= y < r.at(j).fl[sp(k)].len() implies #[trigger] of_tab(h, b + t, k, r.at(j), m, y) by {
        lemma_quiet_of(h, b, t, r, o, j, m, k, y);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_quiet_of(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, r: LdRun, o: int, j: int, m: Map<PathId, Addr>, k: PacketKind, y: int)
    requires
        tab_from(h, b, t, r, o, j, m),
        forall|x: int| 0 <= x < r.at(o).fl[sp(k)].len() ==> #[trigger] of_tab(h, b, k, r.at(o), m, x),
        0 <= y < r.at(j).fl[sp(k)].len(),
    ensures
        of_tab(h, b + t, k, r.at(j), m, y),
{
    let z = r.at(j).fl[sp(k)][y];
    assert(from_old(r, o, j, k, z)) by {
        reveal(since);
    }
    if exists|x: int| 0 <= x < r.at(o).fl[sp(k)].len() && same_sent(#[trigger] r.at(o).fl[sp(k)][x], z) {
        let x = choose|x: int| 0 <= x < r.at(o).fl[sp(k)].len() && same_sent(#[trigger] r.at(o).fl[sp(k)][x], z);
        assert(of_tab(h, b, k, r.at(o), m, x));
        lemma_of_old(h, b, t, r, o, j, m, k, x, y);
    } else {
        lemma_of_new(h, b, t, r, o, j, m, k, y);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_of_old(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, r: LdRun, o: int, j: int, m: Map<PathId, Addr>, k: PacketKind, x: int, y: int)
    requires
        still_shut(t),
        since(r, o, j),
        of_tab(h, b, k, r.at(o), m, x),
        0 <= y < r.at(j).fl[sp(k)].len(),
        same_sent(r.at(o).fl[sp(k)][x], r.at(j).fl[sp(k)][y]),
    ensures
        of_tab(h, b + t, k, r.at(j), m, y),
{
    hide(too_old);
    let (s, n) = (r.at(o), r.at(j));
    let (u, z) = (s.fl[sp(k)][x], n.fl[sp(k)][y]);
    reveal(of_tab);
    assert(s.v.cc.contains_key(u.path));
    assert(s.clock <= n.clock && n.v.cc.contains_key(z.path) && n.v.cc[z.path].epoch == s.v.cc[u.path].epoch) by {
        reveal(since);
    }
    let i = choose|i: int| 0 <= i < pkts(h, b).len() && (#[trigger] pkts(h, b)[i]).k == k && pkts(h, b)[i].counts && rec_at(u, pkts(h, b)[i], m)
        && (u.epoch == s.v.cc[u.path].epoch) == !too_old(h, b, pkts(h, b)[i]);
    lemma_cat_pkts(h, b, t);
    lemma_shut_old(h, b, t, pkts(h, b)[i]);
    assert(pkts(h, b + t)[i] == pkts(h, b)[i]);
    assert(rec_at(z, pkts(h, b + t)[i], m));
}

/// ... and one sent in the unit.
#[verifier::spinoff_prover]
proof fn lemma_of_new(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, r: LdRun, o: int, j: int, m: Map<PathId, Addr>, k: PacketKind, y: int)
    requires
        tab_from(h, b, t, r, o, j, m),
        from_old(r, o, j, k, r.at(j).fl[sp(k)][y]),
        !exists|x: int| 0 <= x < r.at(o).fl[sp(k)].len() && same_sent(#[trigger] r.at(o).fl[sp(k)][x], r.at(j).fl[sp(k)][y]),
        0 <= y < r.at(j).fl[sp(k)].len(),
    ensures
        of_tab(h, b + t, k, r.at(j), m, y),
{
    hide(too_old);
    let s = r.at(j);
    let z = s.fl[sp(k)][y];
    let n = choose|n: int| sents(r.steps.take(o)).len() <= n < sents(r.steps.take(j)).len() && (#[trigger] sents(r.steps.take(j))[n]).0 == k
        && same_sent(sents(r.steps.take(j))[n].1, z) && r.at(j).v.cc.contains_key(z.path) && z.epoch == r.at(j).v.cc[z.path].epoch && z.time
        <= r.at(j).clock;
    let x = sents(r.steps.take(j))[n];
    assert(recorded(x, flights(h, b + t)[n], m));
    let i = lemma_sent_pkt(h, b, t, x, m, k, n, z);
    let p = pkts(h, b + t)[i];
    lemma_shut_old(h, b, t, p);
    lemma_unsent_young(h, b, t, i);
    reveal(of_tab);
}

/// The packet of the unit's `n`th record, among those that it sent.
#[verifier::spinoff_prover]
proof fn lemma_sent_pkt(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, x: (PacketKind, SpecRecord), m: Map<PathId, Addr>, k: PacketKind, n: int, z: SpecRecord) -> (i: int)
    requires
        addrs_apart(m),
        flights(h, b).len() <= n < flights(h, b + t).len(),
        recorded(x, flights(h, b + t)[n], m),
        x.0 == k,
        same_sent(x.1, z),
    ensures
        pkts(h, b).len() <= i < pkts(h, b + t).len(),
        pkts(h, b + t)[i].k == k,
        pkts(h, b + t)[i].counts,
        rec_at(z, pkts(h, b + t)[i], m),
{
    lemma_cat_flights(h, b, t);
    lemma_cat_pkts(h, b, t);
    let fs = flights(h, b + t);
    let f = fs[n];
    let q = choose|q: PathId| #[trigger] m.contains_key(q) && m[q] == f.to && carries(x, f.p, path_slot(q), f.t);
    crate::paths_calm::lemma_own_slot(m, q);
    assert(path_slot(q) == q) by {
        assert(q < 16u64);
        assert(q % 16u64 == q) by (bit_vector)
            requires
                q < 16u64,
        ;
    }
    let j = n - flights(h, b).len();
    assert(flights(h, t)[j] == f);
    let v = lemma_flown_pkt(h, t, j);
    assert(pkts(h, b + t)[pkts(h, b).len() + v] == pkts(h, t)[v]);
    pkts(h, b).len() + v
}

/// A packet sent after the acts `b` was not too old by them.
#[verifier::spinoff_prover]
proof fn lemma_unsent_young(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, i: int)
    requires
        apart_all(pkts(h, b + t)),
        pkts(h, b).len() <= i < pkts(h, b + t).len(),
    ensures
        !too_old(h, b, pkts(h, b + t)[i]),
{
    hide(confirms);
    let x = pkts(h, b + t)[i];
    assert forall|j: int| 0 <= j <= b.len() implies #[trigger] find_pkt(pkts(h, b.take(j)), x.k, x.pn) is None by {
        lemma_unfound(h, b, t, i, j);
    }
    assert(b.take(b.len() as int) =~= b);
}

#[verifier::spinoff_prover]
proof fn lemma_unfound(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, i: int, j: int)
    requires
        apart_all(pkts(h, b + t)),
        pkts(h, b).len() <= i < pkts(h, b + t).len(),
        0 <= j <= b.len(),
    ensures
        find_pkt(pkts(h, b.take(j)), pkts(h, b + t)[i].k, pkts(h, b + t)[i].pn) is None,
{
    let x = pkts(h, b + t)[i];
    let ys = pkts(h, b.take(j));
    lemma_cat_pkts(h, b.take(j), b.skip(j));
    assert(b.take(j) + b.skip(j) =~= b);
    lemma_cat_pkts(h, b, t);
    assert forall|v: int| 0 <= v < ys.len() implies !((#[trigger] ys[v]).k == x.k && ys[v].pn == x.pn) by {
        assert(pkts(h, b)[v] == ys[v]);
        assert(pkts(h, b + t)[v] == ys[v]);
        assert(!(pkts(h, b + t)[v].k == pkts(h, b + t)[i].k && pkts(h, b + t)[v].pn == pkts(h, b + t)[i].pn));
    }
    lemma_no_find(ys, x.k, x.pn);
}

proof fn lemma_no_find(xs: Seq<Pkt>, k: PacketKind, pn: u64)
    requires
        forall|v: int| 0 <= v < xs.len() ==> !((#[trigger] xs[v]).k == k && xs[v].pn == pn),
    ensures
        find_pkt(xs, k, pn) is None,
    decreases xs.len(),
{
    if xs.len() > 0 {
        assert(!(xs[xs.len() - 1].k == k && xs[xs.len() - 1].pn == pn));
        assert forall|v: int| 0 <= v < xs.drop_last().len() implies !((#[trigger] xs.drop_last()[v]).k == k && xs.drop_last()[v].pn == pn) by {
            assert(xs.drop_last()[v] == xs[v]);
        }
        lemma_no_find(xs.drop_last(), k, pn);
    }
}

/// So a tracked packet of a space in use is in flight iff no act decided it (`decided::agrees`, `recs::tied`), given `of_tab` of what
/// is in flight.
#[verifier::spinoff_prover]
proof fn lemma_aloft_open(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, r: LdRun, m: Map<PathId, Addr>, v: int)
    requires
        ledger(h, a, r, r.steps.len() as int, m),
        apart_all(pkts(h, a)),
        r.now_state().v.space_gen[sp(k)] == 0,
        forall|y: int| 0 <= y < r.now_state().fl[sp(k)].len() ==> #[trigger] of_tab(h, a, k, r.now_state(), m, y),
        0 <= v < pkts(h, a).len(),
        pkts(h, a)[v].k == k,
        pkts(h, a)[v].counts,
    ensures
        !decided(a, k, pkts(h, a)[v].pn) == aloft_at(r.now_state().fl[sp(k)], pkts(h, a)[v], m),
{
    let len = r.steps.len() as int;
    let x = pkts(h, a)[v];
    let fl = r.now_state().fl[sp(k)];
    assert(r.at(len) == r.now_state());
    if decided(a, k, x.pn) {
        assert(!quic::api_spec::ld_fate::holds(fl, x.pn)) by {
            reveal(agrees);
        }
        if aloft_at(fl, x, m) {
            let y = choose|y: int| 0 <= y < fl.len() && rec_at(#[trigger] fl[y], x, m);
            assert(fl[y].pn == x.pn);
        }
    } else {
        let n = lemma_pkt_flown(h, a, v);
        let (s, f) = (sents(r.steps), flights(h, a));
        assert(s.len() == f.len() && recorded(s[n], f[n], m)) by {
            reveal(tied);
        }
        assert(s[n].0 == k && s[n].1.pn == x.pn);
        assert(quic::api_spec::ld_fate::sent_in(r, len, k, x.pn)) by {
            assert(r.steps.take(len) =~= r.steps);
        }
        assert(quic::api_spec::ld_fate::holds(fl, x.pn)) by {
            reveal(agrees);
            reveal(crate::decided::all_there);
        }
        let y = choose|y: int| 0 <= y < fl.len() && (#[trigger] fl[y]).pn == x.pn;
        assert(of_tab(h, a, k, r.now_state(), m, y));
        reveal(of_tab);
        let i = choose|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == k && pkts(h, a)[i].counts && rec_at(fl[y], pkts(h, a)[i], m)
            && (fl[y].epoch == r.now_state().v.cc[fl[y].path].epoch) == !too_old(h, a, pkts(h, a)[i]);
        if i < v {
            assert(!(pkts(h, a)[i].k == pkts(h, a)[v].k && pkts(h, a)[i].pn == pkts(h, a)[v].pn));
        }
        if v < i {
            assert(!(pkts(h, a)[v].k == pkts(h, a)[i].k && pkts(h, a)[v].pn == pkts(h, a)[i].pn));
        }
        assert(rec_at(fl[y], x, m));
    }
}

/// A space that was the acts' `b` before the unit is that of `b + t` after it.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_space(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, r: LdRun, o: int, m: Map<PathId, Addr>, k: PacketKind)
    requires
        quiet_from(h, b, t, r, o, m),
        since(r, o, r.steps.len() as int),
        r.at(o).v.space_gen[sp(k)] == 0 ==> space_tab(h, b, k, r.at(o), m),
        r.now_state().v.space_gen[sp(k)] == 0,
    ensures
        space_tab(h, b + t, k, r.now_state(), m),
{
    let len = r.steps.len() as int;
    let (s0, s) = (r.at(o), r.now_state());
    assert(r.at(len) == s);
    assert(s0.v.space_gen[sp(k)] == 0 && s.la == s0.la) by {
        reveal(since);
    }
    assert(s0.la[sp(k)] == top_named(frames_in(h, b), k) && forall|x: int| 0 <= x < s0.fl[sp(k)].len() ==> #[trigger] of_tab(h, b, k, s0, m, x)) by {
        reveal(space_tab);
    }
    let a = b + t;
    lemma_shut_frames(h, b, t);
    assert(r.steps.take(len) =~= r.steps);
    assert(sents(r.steps).len() == flights(h, a).len()) by {
        reveal(tied);
    }
    assert forall|n: int| flights(h, b).len() <= n < sents(r.steps).len() implies recorded(#[trigger] sents(r.steps)[n], flights(h, a)[n], m) by {
        reveal(tied);
    }
    assert(tab_from(h, b, t, r, o, len, m));
    assert forall|y: int| 0 <= y < s.fl[sp(k)].len() implies #[trigger] of_tab(h, a, k, s, m, y) by {
        lemma_quiet_of(h, b, t, r, o, len, m, k, y);
    }
    assert forall|v: int| 0 <= v < pkts(h, a).len() && (#[trigger] pkts(h, a)[v]).k == k && pkts(h, a)[v].counts implies undecided(a)(pkts(h, a)[v]) == aloft_at(
        s.fl[sp(k)], pkts(h, a)[v], m) by {
        lemma_aloft_open(h, a, k, r, m, v);
    }
    assert(aloft_tab(h, a, k, s, m, undecided(a)));
    reveal(space_tab);
}

// =====================================================================================================================
// What a loss pass of the unit detects
// =====================================================================================================================

/// A record in flight that `of_tab` holds of is `paths_q::of_queue`, if every record sent by then is a flight of `a`: its size and
/// `path_datagram` are those of the record that was sent (`ld_aloft::lemma_in_sents`), so its packet's (`recs::recorded`).
#[verifier::spinoff_prover]
proof fn lemma_queue_of_tab(h: Seq<Ev>, a: Seq<Act>, r: LdRun, j: int, m: Map<PathId, Addr>, k: PacketKind, y: int, f: Fate)
    requires
        ld_ok(r),
        0 <= j <= r.steps.len(),
        0 <= y < r.at(j).fl[sp(k)].len(),
        of_tab(h, a, k, r.at(j), m, y),
        sents(r.steps.take(j)).len() <= flights(h, a).len(),
        forall|n: int| 0 <= n < sents(r.steps.take(j)).len() ==> recorded(#[trigger] sents(r.steps.take(j))[n], flights(h, a)[n], m),
        apart_all(pkts(h, a)),
        addrs_apart(m),
        f.space == sp(k),
        f.r == r.at(j).fl[sp(k)][y],
    ensures
        of_queue(h, a, r.at(j), m, f),
{
    hide(too_old);
    let z = f.r;
    let x = lemma_in_sents(r, j, k, y);
    lemma_sents_in(r, j, x);
    let q = sents(r.steps.take(j))[x];
    assert(q == sents(r.steps)[x]);
    assert(recorded(q, flights(h, a)[x], m));
    assert(q.1.pn == z.pn && q.1.size == z.size && q.1.time == z.time && q.1.path == z.path && q.1.path_datagram == z.path_datagram) by {
        assert(q.1.pn == after_acked(q.1).pn && z.pn == after_acked(z).pn);
        assert(q.1.size == after_acked(q.1).size && z.size == after_acked(z).size);
        assert(q.1.time == after_acked(q.1).time && z.time == after_acked(z).time);
        assert(q.1.path == after_acked(q.1).path && z.path == after_acked(z).path);
        assert(q.1.path_datagram == after_acked(q.1).path_datagram && z.path_datagram == after_acked(z).path_datagram);
    }
    let (i2, size, probe) = lemma_flight_pkt(h, a, x, q, m);
    reveal(of_tab);
    let i = choose|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == k && pkts(h, a)[i].counts && rec_at(z, pkts(h, a)[i], m)
        && (z.epoch == r.at(j).v.cc[z.path].epoch) == !too_old(h, a, pkts(h, a)[i]);
    let (u, v) = (pkts(h, a)[i], pkts(h, a)[i2]);
    assert(i == i2) by {
        if i < i2 {
            assert(!(pkts(h, a)[i].k == pkts(h, a)[i2].k && pkts(h, a)[i].pn == pkts(h, a)[i2].pn));
        }
        if i2 < i {
            assert(!(pkts(h, a)[i2].k == pkts(h, a)[i].k && pkts(h, a)[i2].pn == pkts(h, a)[i].pn));
        }
    }
    assert(space_kind(f.space) == k);
}

/// So, between two units, is everything in flight: every space in use is the acts' (`view_all`), and the others have nothing in
/// flight (RFC 9002 §6.4).
#[verifier::spinoff_prover]
pub proof fn lemma_flying_view(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>)
    requires
        view_all(h, cfg, l, a, r.now_state(), m),
        ledger(h, a, r, r.steps.len() as int, m),
        apart_all(pkts(h, a)),
        addrs_apart(m),
    ensures
        flying_ok(h, a, r.now_state(), m),
{
    hide(too_old);
    let n = r.steps.len() as int;
    let s = r.now_state();
    assert(r.at(n) == s);
    assert(r.steps.take(n) =~= r.steps);
    assert(sents(r.steps).len() == flights(h, a).len()) by {
        reveal(tied);
    }
    assert forall|k: PacketKind, y: int| 0 <= y < s.fl[sp(k)].len() implies of_queue(h, a, s, m, as_fate(k, #[trigger] s.fl[sp(k)][y])) by {
        quic::api_spec::ld_last::lemma_gone_empty(r, n, k);
        assert(s.v.space_gen[sp(k)] == 0);
        assert(space_tab(h, a, k, s, m));
        assert(of_tab(h, a, k, s, m, y)) by {
            reveal(space_tab);
        }
        assert forall|x: int| 0 <= x < sents(r.steps.take(n)).len() implies recorded(#[trigger] sents(r.steps.take(n))[x], flights(h, a)[x], m) by {
            reveal(tied);
        }
        lemma_queue_of_tab(h, a, r, n, m, k, y, as_fate(k, s.fl[sp(k)][y]));
    }
}

/// The packet of the `n`th flight, with what its record says of it.
#[verifier::spinoff_prover]
proof fn lemma_flight_pkt(h: Seq<Ev>, a: Seq<Act>, n: int, q: (PacketKind, SpecRecord), m: Map<PathId, Addr>) -> (o: (int, u64, bool))
    requires
        0 <= n < flights(h, a).len(),
        recorded(q, flights(h, a)[n], m),
    ensures
        0 <= o.0 < pkts(h, a).len(),
        pkts(h, a)[o.0].k == q.0,
        pkts(h, a)[o.0].pn == q.1.pn,
        pkts(h, a)[o.0].size as u64 == q.1.size,
        pkts(h, a)[o.0].probe == q.1.path_datagram,
{
    let f = flights(h, a)[n];
    let p = choose|p: PathId| #[trigger] m.contains_key(p) && m[p] == f.to && carries(q, f.p, path_slot(p), f.t);
    let i = lemma_flown_pkt(h, a, n);
    (i, q.1.size, q.1.path_datagram)
}

/// Every record that a loss pass of a unit that hears no datagram detects is `paths_q::of_queue`: what `paths_q::lemma_loss_step`
/// asks (RFC 9002 §6.1, §7). `b + t` is any acts that hold what the unit had sent by that step.
pub proof fn lemma_quiet_loss_queue(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, r: LdRun, o: int, j: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= o <= j < r.steps.len(),
        r.steps[j].act is Lost || r.steps[j].act is Evicted,
        forall|v: int| o <= v < r.steps.len() ==> mild((#[trigger] r.steps[v]).act),
        still_shut(t),
        addrs_apart(m),
        tied(sents(r.steps.take(o)), flights(h, b), m),
        sent_by(h, b, b + t, r, j, m),
        apart_all(pkts(h, b + t)),
        forall|k: PacketKind, x: int| 0 <= x < r.at(o).fl[sp(k)].len() ==> #[trigger] of_tab(h, b, k, r.at(o), m, x),
    ensures
        forall|n: int| 0 <= n < detects(r.at(j), r.steps[j].act).len() ==> of_queue(h, b + t, r.at(j), m, #[trigger] detects(r.at(j), r.steps[j].act)[n]),
{
    let (s, act) = (r.at(j), r.steps[j].act);
    assert(sents(r.steps.take(o)).len() == flights(h, b).len()) by {
        reveal(tied);
    }
    assert forall|n: int| 0 <= n < sents(r.steps.take(j)).len() implies recorded(#[trigger] sents(r.steps.take(j))[n], flights(h, b + t)[n], m) by {
        if n < flights(h, b).len() {
            lemma_sents_grow(r.steps, o, j);
            assert(sents(r.steps.take(j)).take(sents(r.steps.take(o)).len() as int)[n] == sents(r.steps.take(j))[n]);
            lemma_cat_flights(h, b, t);
            assert(flights(h, b + t)[n] == flights(h, b)[n]);
            assert(recorded(sents(r.steps.take(o))[n], flights(h, b)[n], m)) by {
                reveal(tied);
            }
        }
    }
    let d = detects(s, act);
    lemma_fit(r, j);
    quic::api_spec::ld_after::lemma_step_at(r, j);
    lemma_three(r, j);
    match act {
        LdAct::Lost { k, n, .. } => {
            assert(0 <= n <= s.fl[sp(k)].len()) by {
                reveal(quic::api_spec::ld_run::first_lost);
            }
        },
        _ => {},
    }
    assert forall|n: int| 0 <= n < d.len() implies of_queue(h, b + t, s, m, #[trigger] d[n]) by {
        let k = match act {
            LdAct::Lost { k, .. } => k,
            _ => act->Evicted_k,
        };
        // an eviction takes the second packet of the flight, a loss the first ones
        let x = if act is Evicted { n + 1 } else { n };
        assert(0 <= x < s.fl[sp(k)].len() && d[n].space == sp(k) && d[n].r == s.fl[sp(k)][x]);
        lemma_quiet_tab_at(h, b, t, r, o, j, m, k);
        assert(of_tab(h, b + t, k, s, m, x));
        lemma_queue_of_tab(h, b + t, r, j, m, k, x, d[n]);
    }
}

/// `paths_q_weave::tabbed` of a unit that hears no datagram, at the beginnings `c` of its acts `f` that hold `b` and every packet sent by
/// the step: the two conditions its `agrees(c, r, k)` does not give, without which `c` need not hold the packet of a record in flight.
pub proof fn lemma_quiet_tabbed(h: Seq<Ev>, b: Seq<Act>, r: LdRun, o: int, m: Map<PathId, Addr>, f: Seq<Act>, fs: Seq<Flown>)
    requires
        ld_ok(r),
        0 <= o <= r.steps.len(),
        forall|v: int| o <= v < r.steps.len() ==> mild((#[trigger] r.steps[v]).act),
        forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Acked),
        addrs_apart(m),
        tied(sents(r.steps), fs, m),
        tied(sents(r.steps.take(o)), flights(h, b), m),
        tail_of(f, b),
        flights(h, f).is_prefix_of(fs),
        apart_all(pkts(h, f)),
        forall|k: PacketKind, x: int| 0 <= x < r.at(o).fl[sp(k)].len() ==> #[trigger] of_tab(h, b, k, r.at(o), m, x),
    ensures
        forall|k: int, c: Seq<Act>, n: int|
            o <= k < r.steps.len() && b.is_prefix_of(c) && c.is_prefix_of(f) && sents(r.steps.take(k)).len() <= flights(h, c).len() && 0 <= n
                < detects(r.at(k), r.steps[k].act).len() ==> #[trigger] of_queue(h, c, r.at(k), m, detects(r.at(k), r.steps[k].act)[n]),
{
    assert forall|k: int, c: Seq<Act>, n: int|
        o <= k < r.steps.len() && b.is_prefix_of(c) && c.is_prefix_of(f) && sents(r.steps.take(k)).len() <= flights(h, c).len() && 0 <= n
            < detects(r.at(k), r.steps[k].act).len() implies #[trigger] of_queue(h, c, r.at(k), m, detects(r.at(k), r.steps[k].act)[n]) by {
        lemma_quiet_tabbed_at(h, b, r, o, m, f, fs, k, c);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_quiet_tabbed_at(h: Seq<Ev>, b: Seq<Act>, r: LdRun, o: int, m: Map<PathId, Addr>, f: Seq<Act>, fs: Seq<Flown>, k: int, c: Seq<Act>)
    requires
        ld_ok(r),
        0 <= o <= k < r.steps.len(),
        forall|v: int| o <= v < r.steps.len() ==> mild((#[trigger] r.steps[v]).act),
        !(r.steps[k].act is Acked),
        addrs_apart(m),
        tied(sents(r.steps), fs, m),
        tied(sents(r.steps.take(o)), flights(h, b), m),
        tail_of(f, b),
        flights(h, f).is_prefix_of(fs),
        apart_all(pkts(h, f)),
        forall|q: PacketKind, x: int| 0 <= x < r.at(o).fl[sp(q)].len() ==> #[trigger] of_tab(h, b, q, r.at(o), m, x),
        b.is_prefix_of(c),
        c.is_prefix_of(f),
        sents(r.steps.take(k)).len() <= flights(h, c).len(),
    ensures
        forall|n: int| 0 <= n < detects(r.at(k), r.steps[k].act).len() ==> of_queue(h, c, r.at(k), m, #[trigger] detects(r.at(k), r.steps[k].act)[n]),
{
    let act = r.steps[k].act;
    if act is Lost || act is Evicted {
        let u = c.skip(b.len() as int);
        assert(b + u =~= c);
        let t = choose|t: Seq<Act>| #[trigger] still_shut(t) && f == b + t;
        assert(still_shut(u)) by {
            assert forall|i: int| 0 <= i < u.len() implies !((#[trigger] u[i]) is Opened || u[i] is Dropped) by {
                assert(u[i] == f.take(c.len() as int)[b.len() + i]);
                assert(u[i] == t[i]);
            }
        }
        let d = f.skip(c.len() as int);
        assert(c + d =~= f);
        lemma_cat_flights(h, c, d);
        lemma_cat_pkts(h, c, d);
        assert(apart_all(pkts(h, c))) by {
            let (xs, ys) = (pkts(h, c), pkts(h, f));
            assert forall|i: int, j: int| 0 <= i < j < xs.len() implies !((#[trigger] xs[i]).k == (#[trigger] xs[j]).k && xs[i].pn == xs[j].pn) by {
                assert(xs[i] == ys[i] && xs[j] == ys[j]);
            }
        }
        assert(sent_by(h, b, c, r, k, m)) by {
            assert forall|n: int| flights(h, b).len() <= n < sents(r.steps.take(k)).len() implies recorded(#[trigger] sents(r.steps.take(k))[n], flights(h, c)[n], m) by {
                lemma_sents_grow(r.steps, k, r.steps.len() as int);
                assert(r.steps.take(r.steps.len() as int) =~= r.steps);
                assert(sents(r.steps).take(sents(r.steps.take(k)).len() as int)[n] == sents(r.steps)[n]);
                assert(flights(h, c)[n] == flights(h, f)[n]);
                assert(flights(h, f)[n] == fs.take(flights(h, f).len() as int)[n]);
                reveal(tied);
            }
        }
        lemma_quiet_loss_queue(h, b, u, r, o, k, m);
    } else {
        assert(detects(r.at(k), act) =~= Seq::<Fate>::empty());
    }
}

// =====================================================================================================================
// The acts of the unit
// =====================================================================================================================

proof fn lemma_shut_cat(t: Seq<Act>, u: Seq<Act>)
    requires
        still_shut(t),
        still_shut(u),
    ensures
        still_shut(t + u),
{
    assert forall|i: int| 0 <= i < (t + u).len() implies !((#[trigger] (t + u)[i]) is Opened || (t + u)[i] is Dropped) by {
        if i < t.len() {
            assert((t + u)[i] == t[i]);
        } else {
            assert((t + u)[i] == u[i - t.len()]);
        }
    }
}

proof fn lemma_run_shut(r: LdRun, m: Map<PathId, Addr>, i: int, j: int)
    requires
        0 <= i <= j <= r.steps.len(),
    ensures
        still_shut(run_acts(r, m, i, j)),
{
    lemma_run_flat(r, m, i, j);
    reveal(all_flat);
    let u = run_acts(r, m, i, j);
    assert forall|v: int| 0 <= v < u.len() implies !((#[trigger] u[v]) is Opened || u[v] is Dropped) by {
        assert(flat(u[v]));
    }
}

/// `a` is `b` with acts that open nothing and forget no path.
pub open spec fn tail_of(a: Seq<Act>, b: Seq<Act>) -> bool {
    exists|t: Seq<Act>| #[trigger] still_shut(t) && a == b + t
}

#[verifier::spinoff_prover]
proof fn lemma_tail_join(a: Seq<Act>, b: Seq<Act>, u: Seq<Act>)
    requires
        tail_of(a, b),
        still_shut(u),
    ensures
        tail_of(join(a, u), b),
{
    let t = choose|t: Seq<Act>| #[trigger] still_shut(t) && a == b + t;
    if a.len() > 0 {
        lemma_shut_cat(t, u);
        lemma_seq_assoc(b, t, u);
        assert(join(a, u) == b + (t + u));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_tail_put(a: Seq<Act>, b: Seq<Act>, x: Act)
    requires
        tail_of(a, b),
        flat(x),
    ensures
        tail_of(put(a, x), b),
{
    let t = choose|t: Seq<Act>| #[trigger] still_shut(t) && a == b + t;
    if put(a, x) != a {
        let y = moved(a, x);
        assert(flat(y));
        assert(still_shut(seq![y]));
        lemma_shut_cat(t, seq![y]);
        assert(put(a, x) =~= b + (t + seq![y]));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_weave_tail_of(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 <= o,
        0 <= n <= xs.len(),
        forall|v: int| 0 <= v <= n ==> o <= #[trigger] stop(r, tx, o, xs, v) <= r.steps.len(),
        forall|v: int| 0 <= v < n ==> stop(r, tx, o, xs, v) <= #[trigger] stop(r, tx, o, xs, v + 1),
        forall|v: int| 0 <= v < xs.len() ==> flat(#[trigger] xs[v]),
    ensures
        tail_of(weave(r, m, tx, o, b, xs, n), b),
    decreases n,
{
    hide(run_acts);
    hide(stop);
    assert(still_shut(Seq::<Act>::empty()) && b + Seq::<Act>::empty() =~= b);
    assert(tail_of(b, b));
    let k = stop(r, tx, o, xs, n);
    if n == 0 {
        lemma_run_shut(r, m, o, k);
        lemma_tail_join(b, b, run_acts(r, m, o, k));
    } else {
        assert forall|v: int| 0 <= v <= n - 1 implies o <= #[trigger] stop(r, tx, o, xs, v) <= r.steps.len() by {}
        lemma_weave_tail_of(r, m, tx, o, b, xs, n - 1);
        let p = weave(r, m, tx, o, b, xs, n - 1);
        let j = stop(r, tx, o, xs, n - 1);
        assert(flat(xs[n - 1]));
        lemma_tail_put(p, b, xs[n - 1]);
        assert(j <= stop(r, tx, o, xs, (n - 1) + 1));
        lemma_run_shut(r, m, j, k);
        lemma_tail_join(put(p, xs[n - 1]), b, run_acts(r, m, j, k));
    }
}

/// The weave of a unit whose acts are flat adds only such acts to those before it.
#[verifier::spinoff_prover]
pub proof fn lemma_woven_tail(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        forall|v: int| 0 <= v < xs.len() ==> flat(#[trigger] xs[v]),
    ensures
        tail_of(woven(r, m, tx, o, b, xs), b),
{
    hide(run_acts);
    hide(weave);
    let n = xs.len() as int;
    assert(0 <= o) by {
        reveal(starts_at);
    }
    assert forall|v: int| 0 <= v <= n implies o <= #[trigger] stop(r, tx, o, xs, v) <= r.steps.len() by {
        lemma_far(h, r, tx, o, b, xs, m, v);
    }
    assert forall|v: int| 0 <= v < n implies stop(r, tx, o, xs, v) <= #[trigger] stop(r, tx, o, xs, v + 1) by {
        lemma_far(h, r, tx, o, b, xs, m, v + 1);
    }
    lemma_weave_tail_of(r, m, tx, o, b, xs, n);
    let p = weave(r, m, tx, o, b, xs, n);
    let j = stop(r, tx, o, xs, n);
    lemma_run_shut(r, m, j, r.steps.len() as int);
    lemma_tail_join(p, b, run_acts(r, m, j, r.steps.len() as int));
}

} // verus!
