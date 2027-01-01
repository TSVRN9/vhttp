//! A client that stays at one address (master clauses B7 and B8): every packet opened is from it and none answers a challenge. Then the
//! model's connection has one path, whose estimator starts once, and the round trip that `master::rtt` folds from the acts of a life is
//! the one its connection's recovery holds, step by step (`sync`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::fated::*;
use crate::decided::{agrees, decided, idle_act};
use crate::master::*;
use crate::ruling::*;
use crate::late::*;
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::strip::is_rec;
use crate::theorem::*;
use crate::home_wait::*;
use crate::home_near::*;
use crate::woven::*;
use quic::api::recovery::controller_takes;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, sp};
use quic::api_spec::conn_api::{SpecPathRtt, SpecRecBatch, SpecRecovery};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{holds, sent_in};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{carries, elic, flying, in_flight};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

// =====================================================================================================================
// One address
// =====================================================================================================================

pub open spec fn no_reply(fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]) is PathResponse)
}

pub open spec fn home_act(h: Seq<Ev>, y: Act, x: Addr) -> bool {
    match y {
        Act::Opened { at, p, .. } => ev_peer(h[at]) == x && no_reply(p.frames),
        Act::Refused { at, .. } => ev_peer(h[at]) == x,
        Act::Dropped { .. } | Act::Path { .. } => false,
        _ => true,
    }
}

/// Each packet that the acts `a` opened came from `x`, none with a PATH_RESPONSE, and no path was forgotten.
#[verifier::opaque]
pub open spec fn homebody(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    forall|i: int| 0 <= i < a.len() ==> home_act(h, #[trigger] a[i], x)
}

pub proof fn lemma_home_take(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        homebody(h, b, x),
        a.is_prefix_of(b),
    ensures
        homebody(h, a, x),
{
    reveal(homebody);
    assert forall|i: int| 0 <= i < a.len() implies home_act(h, #[trigger] a[i], x) by {
        assert(b.take(a.len() as int)[i] == b[i]);
    }
}

pub proof fn lemma_home_push(h: Seq<Ev>, a: Seq<Act>, y: Act, x: Addr)
    ensures
        homebody(h, a.push(y), x) == (homebody(h, a, x) && home_act(h, y, x)),
{
    reveal(homebody);
    let b = a.push(y);
    if homebody(h, b, x) {
        assert forall|i: int| 0 <= i < a.len() implies home_act(h, #[trigger] a[i], x) by {
            assert(b[i] == a[i]);
        }
        assert(b[a.len() as int] == y);
    }
}

proof fn lemma_home_last(h: Seq<Ev>, a: Seq<Act>, x: Addr)
    requires
        homebody(h, a, x),
        a.len() > 0,
    ensures
        homebody(h, a.drop_last(), x),
        home_act(h, a.last(), x),
{
    assert(a.drop_last().push(a.last()) =~= a);
    lemma_home_push(h, a.drop_last(), a.last(), x);
}

proof fn lemma_home_since(h: Seq<Ev>, a: Seq<Act>, x: Addr, y: Addr)
    requires
        homebody(h, a, x),
    ensures
        since_drop(h, a, y) == a,
        forall|i: int| 0 <= i < frames_in(h, a).len() ==> !((#[trigger] frames_in(h, a)[i]).f is PathResponse),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_home_last(h, a, x);
        lemma_home_since(h, b, x, y);
        assert(b.push(a.last()) =~= a);
        let (fs, gs) = (frames_in(h, a), frames_in(h, b));
        assert forall|i: int| 0 <= i < fs.len() implies !((#[trigger] fs[i]).f is PathResponse) by {
            if i < gs.len() {
                assert(fs[i] == gs[i]);
            } else {
                assert(fs[i].f == a.last()->Opened_p.frames[i - gs.len()]);
            }
        }
    } else {
        assert(since_drop(h, a, y) =~= a);
    }
}

/// Only a Handshake packet validated an address, and it came from `x`.
pub proof fn lemma_home_valid(h: Seq<Ev>, a: Seq<Act>, x: Addr, y: Addr)
    requires
        homebody(h, a, x),
    ensures
        validated(h, a, y) ==> y == x && exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake),
        validated(h, a, x) == exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake),
{
    reveal(answered_in);
    lemma_home_since(h, a, x, y);
    lemma_home_since(h, a, x, x);
    reveal(homebody);
}

/// No address is confirmed by a 1-RTT packet.
pub proof fn lemma_home_confirms(h: Seq<Ev>, a: Seq<Act>, x: Addr, y: Addr)
    requires
        homebody(h, a, x),
    ensures
        !confirms(h, a, y),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_home_last(h, a, x);
        lemma_home_valid(h, a, x, y);
        lemma_home_valid(h, b, x, y);
        if confirms(h, a, y) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
            assert(i < b.len());
            assert(b[i] == a[i]);
        }
    }
}

/// `last_answered` is one of the addresses that act `n - 1` validated and that have not failed, where there is one.
pub(crate) proof fn lemma_answered_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, x: Addr)
    requires
        validated_by(h, a, n, x),
        !path_failed(h, cfg, l, a, x),
    ensures
        ({
            let y = crate::master::progress::last_answered(h, cfg, l, a, n);
            validated_by(h, a, n, y) && !path_failed(h, cfg, l, a, y)
        }),
{
    reveal(crate::master::progress::last_answered);
    let last = |x: Addr|
        forall|y: Addr, j: int| #[trigger] answer_frame(h, a, n, y, j) && validated_by(h, a, n, y) && !path_failed(h, cfg, l, a, y)
            ==> exists|k: int| j <= k && #[trigger] answer_frame(h, a, n, x, k);
    if exists|z: Addr| #[trigger] validated_by(h, a, n, z) && !path_failed(h, cfg, l, a, z) && last(z) {
        let z = choose|z: Addr| #[trigger] validated_by(h, a, n, z) && !path_failed(h, cfg, l, a, z) && last(z);
        assert(validated_by(h, a, n, z) && !path_failed(h, cfg, l, a, z) && last(z));
    } else {
        assert(validated_by(h, a, n, x) && !path_failed(h, cfg, l, a, x));
    }
}

proof fn lemma_home_last_valid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, x: Addr)
    requires
        homebody(h, a, x),
    ensures
        last_valid(h, cfg, l, a, n) matches Some(y) ==> y == x,
    decreases n,
{
    // `last_valid` names it by its copy in the recursion: the two are one only where it is revealed
    reveal(crate::master::progress::last_answered);
    if 0 < n <= a.len() {
        reveal(heard_at);
        reveal(validated_by);
        lemma_home_last_valid(h, cfg, l, a, (n - 1) as nat, x);
        assert forall|y: Addr| #![trigger validated_by(h, a, n, y)] #![trigger heard_at(h, a, n, y)] validated_by(h, a, n, y) || heard_at(h, a, n, y) implies y == x by {
            assert(a.take(n as int).is_prefix_of(a)) by {
                assert(a.take(a.take(n as int).len() as int) =~= a.take(n as int));
            }
            lemma_home_take(h, a.take(n as int), a, x);
            lemma_home_valid(h, a.take(n as int), x, y);
        }
        // each way `last_valid` takes
        if exists|y: Addr| #[trigger] heard_at(h, a, n, y) && !path_failed(h, cfg, l, a, y) {
            let y = choose|y: Addr| #[trigger] heard_at(h, a, n, y) && !path_failed(h, cfg, l, a, y);
            assert(heard_at(h, a, n, y));
            assert(last_valid(h, cfg, l, a, n) == Some(y));
        } else if exists|y: Addr| #[trigger] validated_by(h, a, n, y) && !path_failed(h, cfg, l, a, y) {
            let y = choose|y: Addr| #[trigger] validated_by(h, a, n, y) && !path_failed(h, cfg, l, a, y);
            lemma_answered_one(h, cfg, l, a, n, y);
            let z = crate::master::progress::last_answered(h, cfg, l, a, n);
            assert(validated_by(h, a, n, z));
            assert(z == x);
            assert(last_valid(h, cfg, l, a, n) == Some(z));
        } else {
            assert(last_valid(h, cfg, l, a, n) == last_valid(h, cfg, l, a, (n - 1) as nat));
        }
    }
}

/// The path the connection is on is the one there is.
pub proof fn lemma_home_path(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        homebody(h, a, x),
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
    ensures
        current_path(h, cfg, l, a) == x,
    decreases a.len(),
{
    let b = a.drop_last();
    lemma_home_last(h, a, x);
    lemma_home_last_valid(h, cfg, l, a, a.len(), x);
    if a.len() > 1 {
        assert(b[0] == a[0]);
        lemma_home_path(h, cfg, l, b, x);
    }
}

pub proof fn lemma_home_old(h: Seq<Ev>, a: Seq<Act>, x: Addr, p: Pkt)
    requires
        homebody(h, a, x),
    ensures
        !too_old(h, a, p),
{
    assert(!before_drop(h, a, p)) by {
        reveal(homebody);
    }
    assert forall|n: int| 0 <= n <= a.len() implies !#[trigger] confirms(h, a.take(n), p.to) by {
        assert(a.take(a.take(n).len() as int) =~= a.take(n));
        lemma_home_take(h, a.take(n), a, x);
        lemma_home_confirms(h, a.take(n), x, p.to);
    }
}

// =====================================================================================================================
// The round trip and the acts
// =====================================================================================================================

/// The acts `a` of a life have the round trip to `x`, and in each space the largest packet number acknowledged, that recovery's state `s` has; and
/// no overdue packet goes unnoticed (`waits`), nor is one slept over (`nears`). What `a` acknowledges and loses is what the packets opened decided (`rulings`).
#[verifier::opaque]
pub open spec fn sync(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, z: PathId, x: Addr) -> bool {
    &&& s.v.rtt[z] == rtt(h, cfg, l, a, x)
    &&& forall|k: PacketKind| #[trigger] s.la[sp(k)] == top_named(frames_in(h, a), k)
    &&& waits(h, cfg, l, a, s)
    &&& nears(h, cfg, l, a, s, x)
    &&& rulings(h, cfg, l, x, a)
}

/// An act that leaves the round trip alone.
pub open spec fn mute_act(y: Act) -> bool {
    !(y is Opened || y is Persist || y is Dropped)
}

pub proof fn lemma_mute_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, x: Addr)
    requires
        !(y is Opened) && !(y is Dropped),
    ensures
        frames_in(h, a.push(y)) == frames_in(h, a),
        rtt(h, cfg, l, a.push(y), x) == if y == (Act::Persist { to: x }) {
            SpecPathRtt { min: rtt(h, cfg, l, a, x).latest, ..rtt(h, cfg, l, a, x) }
        } else {
            rtt(h, cfg, l, a, x)
        },
{
    let b = a.push(y);
    assert(b.drop_last() =~= a);
    assert(b.last() == y);
    assert(frames_in(h, a) + Seq::<Fr>::empty() =~= frames_in(h, a));
}

pub proof fn lemma_mute_add(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, x: Addr)
    requires
        forall|i: int| 0 <= i < ys.len() ==> mute_act(#[trigger] ys[i]),
    ensures
        frames_in(h, a + ys) == frames_in(h, a),
        rtt(h, cfg, l, a + ys, x) == rtt(h, cfg, l, a, x),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies mute_act(#[trigger] zs[i]) by {
            assert(zs[i] == ys[i]);
        }
        lemma_mute_add(h, cfg, l, a, zs, x);
        assert(mute_act(ys[ys.len() - 1]));
        assert(a + ys =~= (a + zs).push(ys.last()));
        lemma_mute_push(h, cfg, l, a + zs, ys.last(), x);
    }
}

/// The batch's paths being one, it is judged once.
pub proof fn lemma_persist_one(v: SpecRecovery, b: SpecRecBatch, mad: u64, addrs: Map<PathId, Addr>, n: int, z: PathId)
    requires
        0 <= n <= b.records.len(),
        forall|i: int| 0 <= i < b.records.len() ==> (#[trigger] b.records[i]).path == z,
    ensures
        persist_acts(v, b, addrs, n) == if n > 0 && persists_on(v, b, z) {
            seq![Act::Persist { to: slot_addr(addrs, z) }]
        } else {
            Seq::empty()
        },
    decreases n,
{
    if n > 0 {
        lemma_persist_one(v, b, mad, addrs, n - 1, z);
        assert(b.records[n - 1].path == z);
        if n > 1 {
            assert(b.records[0].path == z);
        } else {
            assert(Seq::<Act>::empty().push(Act::Persist { to: slot_addr(addrs, z) }) =~= seq![Act::Persist { to: slot_addr(addrs, z) }]);
        }
    }
}

/// Only ranges acknowledge.
proof fn lemma_no_acked(s: LdState, act: LdAct, t: LdState, addrs: Map<PathId, Addr>)
    requires
        !(act is Acked),
    ensures
        forall|m: int| 0 <= m < step_acts(s, act, t, addrs).len() ==> !((#[trigger] step_acts(s, act, t, addrs)[m]) is Acked),
{
    if let LdAct::Pump { mad, .. } = act {
        if s.v.backlog.len() > 0 {
            crate::decided::lemma_persist_idle(t.v, s.v.backlog[0], addrs, s.v.backlog[0].next + 1int);
        }
    }
}

/// Only what is lost or given up is.
proof fn lemma_no_lost(s: LdState, act: LdAct, t: LdState, addrs: Map<PathId, Addr>)
    requires
        !(act is Lost) && !(act is Evicted),
    ensures
        forall|m: int| 0 <= m < step_acts(s, act, t, addrs).len() ==> !((#[trigger] step_acts(s, act, t, addrs)[m]) is Lost),
{
    if let LdAct::Pump { mad, .. } = act {
        if s.v.backlog.len() > 0 {
            crate::decided::lemma_persist_idle(t.v, s.v.backlog[0], addrs, s.v.backlog[0].next + 1int);
        }
    }
}

/// A step that no ACK frame makes and that starts no estimator: its acts bring the round trip where it does.
#[verifier::spinoff_prover]
proof fn lemma_calm_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, addrs: Map<PathId, Addr>, z: PathId, x: Addr)
    requires
        ld_ok(r),
        homed(r, z),
        0 <= i < r.steps.len(),
        sync(h, cfg, l, a, r.at(i), z, x),
        slot_addr(addrs, z) == x,
        !(r.steps[i].act is Named) && !(r.steps[i].act is Sample) && !(r.steps[i].act is Reset) && !(r.steps[i].act is Acked),
        timely(h, cfg, l, a, r, i, i + 1),
    ensures
        sync(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs), r.at(i + 1), z, x),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let ys = step_acts(s, act, t, addrs);
    lemma_homed(r, z, i);
    lemma_homed(r, z, i + 1);
    quic::api_spec::ld_thm::lemma_at(r, i);
    quic::api_spec::ld_fate::lemma_fit(r, i);
    lemma_rtt_step(s, act, t, z);
    assert forall|k: PacketKind| #[trigger] t.la[sp(k)] == s.la[sp(k)] by {
        lemma_rest_step(r, i, k);
    }
    reveal(sync);
    lemma_waits_on(h, cfg, l, a, r, i, i + 1);
    lemma_nears_on(h, cfg, l, a, r, i, z, x);
    lemma_step_rec(s, act, t, addrs);
    assert forall|m: int| 0 <= m < ys.len() implies !((#[trigger] ys[m]) is Opened) && !(ys[m] is Acked) by {
        assert(is_rec(ys[m]));
        lemma_no_acked(s, act, t, addrs);
    }
    lemma_waits_add(h, cfg, l, a, ys, t);
    lemma_nears_add(h, cfg, l, a, ys, t, x);
    if act is Lost || act is Evicted {
        lemma_lost_slack(h, cfg, l, a, r, i, addrs, z, x);
        lemma_rulings_lose(h, cfg, l, x, a, ys);
    } else {
        assert forall|m: int| 0 <= m < ys.len() implies !((#[trigger] ys[m]) is Lost) by {
            lemma_no_lost(s, act, t, addrs);
        }
        assert forall|m: int| 0 <= m < ys.len() implies is_rec(#[trigger] ys[m]) && !(ys[m] is Acked) && !(ys[m] is Lost) && (ys[m] matches Act::Counted {
            k,
            grow,
            ..
        } ==> (grow ==> !discarded(h, cfg, l, a, k))) by {
            assert(is_rec(ys[m]));
            if ys[m] is Counted {
                lemma_counted_live(h, cfg, l, a, r, i, addrs, m);
            }
        }
        crate::late::lemma_rulings_take(h, cfg, l, x, a, ys);
    }
    if act is Pump && ys.len() > 0 {
        lemma_pump_sync(h, cfg, l, a, s, act, t, addrs, z, x);
    } else {
        assert forall|m: int| 0 <= m < ys.len() implies mute_act(#[trigger] ys[m]) by {}
        lemma_mute_add(h, cfg, l, a, ys, x);
    }
}

/// What the controller grows its window for is of a space in use.
#[verifier::spinoff_prover]
proof fn lemma_counted_live(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, addrs: Map<PathId, Addr>, m: int)
    requires
        0 <= i < r.steps.len(),
        timely(h, cfg, l, a, r, i, i + 1),
        0 <= m < step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs).len(),
        step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs)[m] is Counted,
    ensures
        step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs)[m]->grow ==> !discarded(h, cfg, l, a, step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs)[m]->Counted_k),
{
    let (s, act, w) = (r.at(i), r.steps[i].act, r.steps[i].to);
    assert(in_time(h, cfg, l, a, s, act)) by {
        reveal(timely);
    }
    if let LdAct::Pump { mad, .. } = act {
        lemma_counted_first(s.v, w.v, mad, addrs, m);
    }
}

/// A pump's one `Counted` is its first act, of the record the controller takes.
proof fn lemma_counted_first(v: SpecRecovery, w: SpecRecovery, mad: u64, addrs: Map<PathId, Addr>, m: int)
    requires
        0 <= m < crate::woven::pump_acts(v, w, mad, addrs).len(),
        crate::woven::pump_acts(v, w, mad, addrs)[m] is Counted,
    ensures
        controller_takes(v) is Some,
        ({
            let b = v.backlog[0];
            let rec = b.records[b.next as int];
            crate::woven::pump_acts(v, w, mad, addrs)[m] == (Act::Counted {
                k: space_kind(b.space),
                pn: rec.pn,
                grow: !b.lost && v.cc.contains_key(rec.path) && !v.cc[rec.path].app_limited,
            })
        }),
{
    if controller_takes(v) is Some && m > 0 {
        let b = v.backlog[0];
        lemma_persists_only(w, b, addrs, b.next + 1int);
        assert(persist_acts(w, b, addrs, b.next + 1int)[m - 1] is Persist);
    }
}

pub proof fn lemma_persists_only(v: SpecRecovery, b: SpecRecBatch, addrs: Map<PathId, Addr>, n: int)
    ensures
        forall|j: int| 0 <= j < persist_acts(v, b, addrs, n).len() ==> (#[trigger] persist_acts(v, b, addrs, n)[j]) is Persist,
    decreases n,
{
    if n > 0 {
        lemma_persists_only(v, b, addrs, n - 1);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_pump_sync(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, act: LdAct, t: LdState, addrs: Map<PathId, Addr>, z: PathId, x: Addr)
    requires
        act is Pump,
        step_acts(s, act, t, addrs).len() > 0,
        quic::api::recovery::rec_inv(s.v),
        s.v.cc.dom() == set![z],
        t.v.cc.dom() == set![z],
        slot_addr(addrs, z) == x,
    ensures
        ({
            let b = a + step_acts(s, act, t, addrs);
            &&& frames_in(h, b) == frames_in(h, a)
            &&& rtt(h, cfg, l, b, x) == if declares(s, act, t.v, z) {
                SpecPathRtt { min: rtt(h, cfg, l, a, x).latest, ..rtt(h, cfg, l, a, x) }
            } else {
                rtt(h, cfg, l, a, x)
            }
        }),
{
    let mad = act->Pump_mad;
    let b = s.v.backlog[0];
    let ys = step_acts(s, act, t, addrs);
    assert(t.v.cc.contains_key(z)) by {
        assert(t.v.cc.dom().contains(z));
    }
    assert forall|i: int| 0 <= i < b.records.len() implies (#[trigger] b.records[i]).path == z by {
        assert(s.v.cc.contains_key(b.records[i].path));
        assert(s.v.cc.dom().contains(b.records[i].path));
    }
    lemma_persist_one(t.v, b, mad, addrs, b.next + 1int, z);
    let c = ys[0];
    lemma_mute_push(h, cfg, l, a, c, x);
    if declares(s, act, t.v, z) {
        let d = Act::Persist { to: x };
        assert(ys =~= seq![c, d]);
        assert(a + ys =~= a.push(c).push(d));
        lemma_mute_push(h, cfg, l, a.push(c), d, x);
    } else {
        assert(ys =~= seq![c]);
        assert(a + ys =~= a.push(c));
    }
}

/// Steps `i` to `j`, all such.
pub proof fn lemma_calm_range(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int, addrs: Map<PathId, Addr>, z: PathId, x: Addr)
    requires
        ld_ok(r),
        homed(r, z),
        0 <= i <= j <= r.steps.len(),
        sync(h, cfg, l, a, r.at(i), z, x),
        slot_addr(addrs, z) == x,
        forall|m: int| i <= m < j ==> !((#[trigger] r.steps[m]).act is Named) && !(r.steps[m].act is Sample) && !(r.steps[m].act is Reset) && !(r.steps[m].act is Acked),
        timely(h, cfg, l, a, r, i, j),
    ensures
        sync(h, cfg, l, a + run_acts(r, addrs, i, j), r.at(j), z, x),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, addrs, i, j) =~= a);
    } else {
        lemma_timely_part(h, cfg, l, a, Seq::empty(), r, i, j, i, j - 1);
        assert(a + Seq::<Act>::empty() =~= a);
        lemma_calm_range(h, cfg, l, a, r, i, j - 1, addrs, z, x);
        let b = a + run_acts(r, addrs, i, j - 1);
        lemma_steps_rec(r, addrs, i, j - 1);
        lemma_timely_part(h, cfg, l, a, run_acts(r, addrs, i, j - 1), r, i, j, j - 1, j);
        lemma_calm_step(h, cfg, l, b, r, j - 1, addrs, z, x);
        assert(a + run_acts(r, addrs, i, j) =~= b + step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs));
    }
}

} // verus!
