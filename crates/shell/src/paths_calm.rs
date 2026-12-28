//! Every path's round trip over a step of loss recovery that no ACK frame makes and that starts no estimator (row mm-rec-paths,
//! docs/areas/cl-recpaths.md): what `home::lemma_calm_step` has of the one path of a client that stays. Such a step moves a round trip
//! only when persistent congestion puts the least one to the latest, and the acts then have a `Persist` to that path's address.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home::{lemma_mute_add, lemma_mute_push, mute_act};
use crate::master::*;
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{est_dur, pc_declared, pc_rtt, rec_inv};
use quic::api_spec::conn_api::{SpecPathRtt, SpecRecBatch, SpecRecovery};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_init;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::lemma_declared_same;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_step;
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
use quic::datagram::PathId;

verus! {

/// Each path that a record of the lost batch at the front was sent on has an address in the table.
pub open spec fn batch_known(v: SpecRecovery, m: Map<PathId, Addr>) -> bool {
    v.backlog.len() > 0 ==> forall|i: int| 0 <= i < v.backlog[0].records.len() ==> m.contains_key((#[trigger] v.backlog[0].records[i]).path)
}

pub proof fn lemma_own_slot(m: Map<PathId, Addr>, q: PathId)
    requires
        addrs_apart(m),
        m.contains_key(q),
    ensures
        slot_addr(m, q) == m[q],
{
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies path_slot(p) == p by {
        assert(p < 16u64);
        assert(p % 16u64 == p) by (bit_vector)
            requires
                p < 16u64,
        ;
    }
    assert(holds_slot(m, q, q));
    let c = choose|c: PathId| #[trigger] holds_slot(m, q, c);
    assert(holds_slot(m, q, c));
    assert(path_slot(c) == c);
}

/// The `Persist` acts of the first `n` records of a batch move the round trip to `m[z]` iff one of them is to it.
proof fn lemma_persists_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, w: SpecRecovery, b: SpecRecBatch, mad: u64, m: Map<PathId, Addr>, z: PathId, n: int)
    requires
        addrs_apart(m),
        m.contains_key(z),
        0 <= n <= b.records.len(),
        forall|i: int| 0 <= i < b.records.len() ==> m.contains_key((#[trigger] b.records[i]).path),
    ensures
        ({
            let r = rtt(h, cfg, l, a, m[z]);
            rtt(h, cfg, l, a + persist_acts(w, b, mad, m, n), m[z]) == if persists_on(w, b, mad, z) && exists|i: int| 0 <= i < n && (#[trigger] b.records[i]).path == z {
                SpecPathRtt { min: r.latest, ..r }
            } else {
                r
            }
        }),
    decreases n,
{
    let r = rtt(h, cfg, l, a, m[z]);
    if n <= 0 {
        assert(a + persist_acts(w, b, mad, m, n) =~= a);
    } else {
        lemma_persists_rtt(h, cfg, l, a, w, b, mad, m, z, n - 1);
        let (xs, q) = (persist_acts(w, b, mad, m, n - 1), b.records[n - 1].path);
        assert(m.contains_key(q));
        let before = exists|i: int| 0 <= i < n - 1 && (#[trigger] b.records[i]).path == z;
        assert((exists|i: int| 0 <= i < n && (#[trigger] b.records[i]).path == z) == (before || q == z)) by {
            if before {
                let i = choose|i: int| 0 <= i < n - 1 && (#[trigger] b.records[i]).path == z;
                assert(b.records[i].path == z);
            }
        }
        if persists_on(w, b, mad, q) && forall|i: int| 0 <= i < n - 1 ==> (#[trigger] b.records[i]).path != q {
            lemma_own_slot(m, q);
            let y = Act::Persist { to: m[q] };
            assert(a + persist_acts(w, b, mad, m, n) =~= (a + xs).push(y));
            lemma_mute_push(h, cfg, l, a + xs, y, m[z]);
            assert((m[q] == m[z]) == (q == z));
        } else {
            assert(persist_acts(w, b, mad, m, n) == xs);
        }
    }
}

/// A step that takes no sample and starts no estimator keeps the round trip of each path as the acts have it, `z` any of them.
#[verifier::spinoff_prover]
pub proof fn lemma_paths_calm(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, act: LdAct, t: LdState, m: Map<PathId, Addr>, z: PathId)
    requires
        ld_step(s, act, t),
        rec_inv(s.v),
        !(act is Sample) && !(act is Reset) && !(act is Path),
        addrs_apart(m),
        m.contains_key(z),
        s.v.cc.contains_key(z),
        batch_known(s.v, m),
        s.v.rtt[z] == rtt(h, cfg, l, a, m[z]),
    ensures
        t.v.cc.contains_key(z),
        t.v.rtt[z] == rtt(h, cfg, l, a + step_acts(s, act, t, m), m[z]),
{
    let ys = step_acts(s, act, t, m);
    assert(s.v.rtt.contains_key(z)) by {
        assert(s.v.cc.dom().contains(z));
    }
    if let LdAct::Pump { mad, now } = act {
        lemma_paths_pump(h, cfg, l, a, s, mad, now, t, m, z);
    } else {
        assert forall|i: int| 0 <= i < ys.len() implies mute_act(#[trigger] ys[i]) by {}
        lemma_mute_add(h, cfg, l, a, ys, m[z]);
        lemma_still(s, act, t, z);
    }
}

/// Steps `i` to `j` of `r`, all such: the invariant of the run that `lemma_paths_calm` keeps, over a stretch of it.
#[verifier::spinoff_prover]
pub proof fn lemma_paths_calm_range(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int, m: Map<PathId, Addr>, z: PathId)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Sample) && !(r.steps[v].act is Reset) && !(r.steps[v].act is Path),
        forall|v: int| i <= v < j ==> batch_known(#[trigger] r.at(v).v, m),
        addrs_apart(m),
        m.contains_key(z),
        r.at(i).v.cc.contains_key(z),
        r.at(i).v.rtt[z] == rtt(h, cfg, l, a, m[z]),
    ensures
        r.at(j).v.cc.contains_key(z),
        r.at(j).v.rtt[z] == rtt(h, cfg, l, a + run_acts(r, m, i, j), m[z]),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, m, i, j) =~= a);
    } else {
        lemma_paths_calm_range(h, cfg, l, a, r, i, j - 1, m, z);
        quic::api_spec::ld_thm::lemma_at(r, j - 1);
        quic::api_spec::ld_fate::lemma_fit(r, j - 1);
        let b = a + run_acts(r, m, i, j - 1);
        assert(batch_known(r.at(j - 1).v, m));
        lemma_paths_calm(h, cfg, l, b, r.at(j - 1), r.steps[j - 1].act, r.at(j), m, z);
        assert(a + run_acts(r, m, i, j) =~= b + step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, m));
    }
}

/// Only the controller's step moves a round trip, where no sample is taken and no estimator starts.
#[verifier::spinoff_prover]
proof fn lemma_still(s: LdState, act: LdAct, t: LdState, z: PathId)
    requires
        ld_step(s, act, t),
        rec_inv(s.v),
        s.v.cc.contains_key(z) && s.v.rtt.contains_key(z),
        !(act is Sample) && !(act is Reset) && !(act is Path) && !(act is Pump),
    ensures
        t.v.cc.contains_key(z),
        t.v.rtt[z] == s.v.rtt[z],
{
}

/// A batch that shows persistent congestion on `z` has a record sent on it.
#[verifier::spinoff_prover]
proof fn lemma_on_record(w: SpecRecovery, b: SpecRecBatch, mad: u64, z: PathId)
    ensures
        persists_on(w, b, mad, z) ==> exists|i: int| 0 <= i < b.records.len() && (#[trigger] b.records[i]).path == z,
{
    if persists_on(w, b, mad, z) {
        let dur = est_dur(b.est, z, mad);
        let (c, rt) = (w.cc[z], pc_rtt(w.rtt[z], b.floor));
        assert(pc_declared(b.records, z, c, rt, dur));
        let (i, j) = choose|i: int, j: int|
            0 <= i < j < b.records.len() && quic::api::recovery::pc_eligible(#[trigger] b.records[i], z, c, rt) && quic::api::recovery::pc_eligible(
                #[trigger] b.records[j], z, c, rt) && b.records[j].time - b.records[i].time > dur && forall|k: int| i < k <= j ==> !(#[trigger] b.records[k]).acked_before;
        assert(b.records[i].path == z);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_paths_pump(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, mad: u64, now: u64, t: LdState, m: Map<PathId, Addr>, z: PathId)
    requires
        ld_step(s, LdAct::Pump { mad, now }, t),
        rec_inv(s.v),
        addrs_apart(m),
        m.contains_key(z),
        s.v.cc.contains_key(z) && s.v.rtt.contains_key(z),
        batch_known(s.v, m),
        s.v.rtt[z] == rtt(h, cfg, l, a, m[z]),
    ensures
        t.v.cc.contains_key(z),
        t.v.rtt[z] == rtt(h, cfg, l, a + step_acts(s, LdAct::Pump { mad, now }, t, m), m[z]),
{
    let v = s.v;
    let ys = step_acts(s, LdAct::Pump { mad, now }, t, m);
    assert(ys == pump_acts(v, t.v, mad, m));
    lemma_pump_rtt(s, mad, now, t, z);
    if v.teardown > 0 || v.backlog.len() == 0 || v.backlog[0].gen != v.space_gen[v.backlog[0].space as int] {
        assert(a + ys =~= a);
    } else {
        let x = v.backlog[0];
        let c = ys[0];
        lemma_mute_push(h, cfg, l, a, c, m[z]);
        if x.lost && x.next + 1 >= x.records.len() {
            let ps = persist_acts(t.v, x, mad, m, x.records.len() as int);
            assert(a + ys =~= a.push(c) + ps);
            lemma_persists_rtt(h, cfg, l, a.push(c), t.v, x, mad, m, z, x.records.len() as int);
            lemma_on_record(t.v, x, mad, z);
        } else {
            assert(a + ys =~= a.push(c));
        }
    }
}

/// The controller's step on the round trip of `z`: the least goes to the latest iff it ends a lost batch of its space that shows
/// persistent congestion there.
#[verifier::spinoff_prover]
proof fn lemma_pump_rtt(s: LdState, mad: u64, now: u64, t: LdState, z: PathId)
    requires
        ld_step(s, LdAct::Pump { mad, now }, t),
        rec_inv(s.v),
        s.v.cc.contains_key(z) && s.v.rtt.contains_key(z),
    ensures
        t.v.cc.contains_key(z),
        ({
            let v = s.v;
            let fires = v.teardown == 0 && v.backlog.len() > 0 && v.backlog[0].gen == v.space_gen[v.backlog[0].space as int] && v.backlog[0].lost
                && v.backlog[0].next + 1 >= v.backlog[0].records.len() && persists_on(t.v, v.backlog[0], mad, z);
            t.v.rtt[z] == if fires { SpecPathRtt { min: v.rtt[z].latest, ..v.rtt[z] } } else { v.rtt[z] }
        }),
{
    let v = s.v;
    assert(quic::api::recovery::rec_step_pump(v, t.v, mad, now));
    if v.teardown == 0 && v.backlog.len() > 0 {
        let x = v.backlog[0];
        let r = x.records[x.next as int];
        if x.gen == v.space_gen[x.space as int] && x.next + 1 >= x.records.len() && x.lost {
            let done = SpecRecovery { backlog: v.backlog.skip(1), ..quic::api::recovery::pump_account(v, x, r, now) };
            assert(t.v == quic::api::recovery::pc_apply(done, x.records, x.floor, x.est, mad));
            assert(done.cc.contains_key(z) && done.rtt == v.rtt);
            lemma_declared_same(x.records, z, done.cc[z], t.v.cc[z], pc_rtt(done.rtt[z], x.floor), pc_rtt(t.v.rtt[z], x.floor), est_dur(x.est, z, mad));
        }
    }
}

/// The path whose estimator a step starts, starts again or gives a sample.
pub open spec fn moved_path(act: LdAct) -> Option<PathId> {
    match act {
        LdAct::Path { q } => Some(q),
        LdAct::Reset { q } => Some(q),
        LdAct::Sample { r, .. } => Some(r.path),
        _ => None,
    }
}

/// The other steps make no act and move no estimator but their own path's: every other path's round trip stays, and a path that joins
/// or starts again has the initial one (RFC 9000 §9.4). What is left of the round trip is a `Sample` of the path itself.
pub proof fn lemma_paths_move(s: LdState, act: LdAct, t: LdState, m: Map<PathId, Addr>, z: PathId)
    requires
        ld_step(s, act, t),
        moved_path(act) is Some,
    ensures
        step_acts(s, act, t, m) == Seq::<Act>::empty(),
        moved_path(act) != Some(z) ==> t.v.rtt.contains_key(z) == s.v.rtt.contains_key(z) && t.v.cc.contains_key(z) == s.v.cc.contains_key(z)
            && (s.v.rtt.contains_key(z) ==> t.v.rtt[z] == s.v.rtt[z]),
        !(act is Sample) && moved_path(act) == Some(z) ==> t.v.cc.contains_key(z) && t.v.rtt.contains_key(z) && t.v.rtt[z] == rtt_init(),
{
}

} // verus!
