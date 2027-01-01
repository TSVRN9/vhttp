//! A datagram on a new path (row mm-rec-paths, docs/areas/cl-recpaths.md): the path is added partway through the datagram, by a step
//! of loss recovery's that starts its estimator (RFC 9002 A.1) and by none that moves another path's. So what the view before the
//! unit says of every path (`paths_packet::view_all`) it says at the state the first packet begins at, of the new path too.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::lives::*;
use crate::master::*;
use crate::paths_fated::{aloft_at, aloft_tab, of_tab, rec_at};
use crate::paths_home::path_unmet;
use crate::paths_packet::{space_tab, view_all, rtt_all};
use crate::paths_win::win_all;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{cc_init, rtt_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_cwnd::same_window;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::{ld_idle, no_frames};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_last::lemma_sized;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::lemma_at;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, ld_step};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::lemma_idle_refl;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_resp::{gap, lemma_end_split};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
use quic::path::MAX_PATHS;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::{ack_tp_in, entry_moved, entry_ran, lemma_may_cat, may_gap};
#[cfg(verus_keep_ghost)]
use crate::paths_heard::{chain_of, lemma_chain_has};
use quic::path::Paths;
#[cfg(verus_keep_ghost)]
use crate::paths_agree::near_agree;
#[cfg(verus_keep_ghost)]
use crate::paths_resp::frame_agree;
#[cfg(verus_keep_ghost)]
use crate::amps::asked_to;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::{lemma_frames_grew, lemma_idle_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{lemma_grew_refl, lemma_grew_trans};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::of_kind;
#[cfg(verus_keep_ghost)]
use crate::home_fired::lemma_prefix_ok;
use crate::paths_unit::{Dg, lemma_judge_idle, lemma_run_silent, loud};
#[cfg(verus_keep_ghost)]
use crate::paths_heard::{dg_at, dg_path, lemma_dg_call, lemma_runs_make, slot_table_ok};
#[cfg(verus_keep_ghost)]
use crate::slot_paths::{addrs_apart, slot_on_paths};
#[cfg(verus_keep_ghost)]
use crate::paths_walk::no_path;
#[cfg(verus_keep_ghost)]
use crate::paths_packet::ledger;
#[cfg(verus_keep_ghost)]
use crate::home_unit::hears;
#[cfg(verus_keep_ghost)]
use crate::home_ack::apart_all;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_paths, lemma_conn_paths};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::slots;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::lemma_no_start;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::ld_on;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_resp::lemma_end_has;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::lemma_idle_count;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::tls_fold;
#[cfg(verus_keep_ghost)]
use crate::master::acts::ev_peer;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use crate::exact::draw_ix;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::nameds;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::answers;
#[cfg(verus_keep_ghost)]
use crate::paths_q_ack::{ack_act, queued, lemma_ack_queue};
#[cfg(verus_keep_ghost)]
use crate::paths_q::{batches_in, of_queue};
#[cfg(verus_keep_ghost)]
use crate::home_cc::queue_told;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::detects;
#[cfg(verus_keep_ghost)]
use crate::woven::run_acts;
use quictls::glue::TlsCall;
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// From `s0` to `s`, by steps of no frame: every path of `m0` has its round trip and window, every space still used its packets,
/// and `z`, once `added`, is at its initial values.
pub open spec fn fresh(s0: LdState, s: LdState, m0: Map<PathId, Addr>, z: PathId, added: bool) -> bool {
    &&& s.la == s0.la && s.clock == s0.clock && s.fl.len() == 3 && s.v.space_gen.len() == 3
    &&& forall|k: PacketKind| s.v.space_gen[#[trigger] sp(k)] == 0 ==> s0.v.space_gen[sp(k)] == 0 && s.fl[sp(k)] == s0.fl[sp(k)]
    &&& forall|p: PathId| #[trigger] m0.contains_key(p) ==> s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == s0.v.rtt[p]
        && same_window(s.v.cc[p], s0.v.cc[p])
    &&& added ==> s.v.rtt.contains_key(z) && s.v.cc.contains_key(z) && s.v.rtt[z] == rtt_init() && same_window(s.v.cc[z], cc_init(0))
}

/// One step of no frame, the only path it may start `z`.
#[verifier::spinoff_prover]
proof fn lemma_step_fresh(s0: LdState, s: LdState, act: LdAct, t: LdState, m0: Map<PathId, Addr>, z: PathId, added: bool)
    requires
        fresh(s0, s, m0, z, added),
        ld_step(s, act, t),
        no_frames(act),
        act is Path ==> act->Path_q == z,
    ensures
        fresh(s0, t, m0, z, added || act is Path),
{
    let now = added || act is Path;
    assert(t.la == s.la && t.clock == s.clock && t.fl.len() == 3 && t.v.space_gen.len() == 3);
    assert forall|k: PacketKind| t.v.space_gen[#[trigger] sp(k)] == 0 implies s0.v.space_gen[sp(k)] == 0 && t.fl[sp(k)] == s0.fl[sp(k)] by {
    }
    assert forall|p: PathId| #[trigger] m0.contains_key(p) implies t.v.rtt.contains_key(p) && t.v.cc.contains_key(p) && t.v.rtt[p] == s0.v.rtt[p]
        && same_window(t.v.cc[p], s0.v.cc[p]) by {
        assert(s.v.cc.contains_key(p));
    }
    assert(now ==> t.v.rtt.contains_key(z) && t.v.cc.contains_key(z) && t.v.rtt[z] == rtt_init() && same_window(t.v.cc[z], cc_init(0)));
}

/// A step from `e` to `c` started the path `z`, before the `j`th of `c`'s.
pub open spec fn started(e: LdRun, c: LdRun, z: PathId, j: int) -> bool {
    exists|i: int| e.steps.len() <= i < j && (#[trigger] c.steps[i]).act == (LdAct::Path { q: z })
}

/// ... so of the steps of no frame from `e` to `c`, one after another.
#[verifier::spinoff_prover]
proof fn lemma_upto_fresh(e: LdRun, c: LdRun, m0: Map<PathId, Addr>, z: PathId, j: int)
    requires
        ld_ok(c),
        ld_idle(e, c),
        forall|i: int| e.steps.len() <= i < c.steps.len() && (#[trigger] c.steps[i]).act is Path ==> c.steps[i].act->Path_q == z,
        forall|p: PathId| #[trigger] m0.contains_key(p) ==> e.now_state().v.rtt.contains_key(p) && e.now_state().v.cc.contains_key(p),
        e.steps.len() <= j <= c.steps.len(),
    ensures
        fresh(e.now_state(), c.at(j), m0, z, started(e, c, z, j)),
    decreases j,
{
    let n = e.steps.len() as int;
    if j == n {
        assert(c.at(j) == e.now_state()) by {
            reveal(ld_idle);
            if n > 0 {
                assert(c.steps.take(n)[n - 1] == c.steps[n - 1]);
            }
        }
        lemma_sized(c, j);
    } else {
        lemma_upto_fresh(e, c, m0, z, j - 1);
        lemma_at(c, j - 1);
        let act = c.steps[j - 1].act;
        assert(no_frames(act)) by {
            reveal(ld_idle);
        }
        lemma_step_fresh(e.now_state(), c.at(j - 1), act, c.at(j), m0, z, started(e, c, z, j - 1));
        assert((started(e, c, z, j - 1) || act is Path) == started(e, c, z, j)) by {
            if act is Path {
                assert(c.steps[j - 1].act == (LdAct::Path { q: z }));
            }
            if started(e, c, z, j) && !started(e, c, z, j - 1) {
                let i = choose|i: int| n <= i < j && (#[trigger] c.steps[i]).act == (LdAct::Path { q: z });
                assert(i == j - 1);
            }
        }
    }
}

/// A space's packets in flight are on paths of the table: a table with more paths holds them as it did.
#[verifier::spinoff_prover]
proof fn lemma_tab_more(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, s0: LdState, s: LdState, m0: Map<PathId, Addr>, m: Map<PathId, Addr>, open: spec_fn(Pkt) -> bool)
    requires
        aloft_tab(h, a, k, s0, m0, open),
        forall|p: PathId| #[trigger] m0.contains_key(p) ==> m.contains_key(p) && m[p] == m0[p] && s.v.cc.contains_key(p) && s0.v.cc.contains_key(p)
            && s.v.cc[p].epoch == s0.v.cc[p].epoch,
        s.fl[sp(k)] == s0.fl[sp(k)],
        s.clock == s0.clock,
    ensures
        aloft_tab(h, a, k, s, m, open),
{
    let fl = s0.fl[sp(k)];
    let xs = pkts(h, a);
    assert forall|y: int| 0 <= y < fl.len() implies #[trigger] of_tab(h, a, k, s, m, y) && m0.contains_key(fl[y].path) by {
        assert(of_tab(h, a, k, s0, m0, y));
        reveal(of_tab);
        let r = fl[y];
        let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_at(r, xs[i], m0) && (r.epoch == s0.v.cc[r.path].epoch) == !crate::master::too_old(h, a, xs[i]);
        assert(rec_at(r, xs[i], m));
    }
    assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts implies open(xs[i]) == aloft_at(s.fl[sp(k)], xs[i], m) by {
        assert(open(xs[i]) == aloft_at(fl, xs[i], m0));
        if aloft_at(fl, xs[i], m0) {
            let y = choose|y: int| 0 <= y < fl.len() && rec_at(#[trigger] fl[y], xs[i], m0);
            assert(rec_at(fl[y], xs[i], m));
        }
        if aloft_at(fl, xs[i], m) {
            let y = choose|y: int| 0 <= y < fl.len() && rec_at(#[trigger] fl[y], xs[i], m);
            assert(of_tab(h, a, k, s, m, y));
            assert(rec_at(fl[y], xs[i], m0));
        }
    }
}

/// ... so of a space still used.
#[verifier::spinoff_prover]
proof fn lemma_space_fresh(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, s0: LdState, s: LdState, m0: Map<PathId, Addr>, z: PathId, to: Addr)
    requires
        space_tab(h, a, k, s0, m0),
        fresh(s0, s, m0, z, true),
        !m0.contains_key(z),
        forall|p: PathId| #[trigger] m0.contains_key(p) ==> s0.v.cc.contains_key(p),
        s.v.space_gen[sp(k)] == 0,
    ensures
        space_tab(h, a, k, s, m0.insert(z, to)),
{
    reveal(space_tab);
    let m = m0.insert(z, to);
    assert(s.fl[sp(k)] == s0.fl[sp(k)]);
    assert forall|p: PathId| #[trigger] m0.contains_key(p) implies m.contains_key(p) && m[p] == m0[p] && s.v.cc.contains_key(p) && s0.v.cc.contains_key(p)
        && s.v.cc[p].epoch == s0.v.cc[p].epoch by {
        assert(p != z);
    }
    lemma_tab_more(h, a, k, s0, s, m0, m, crate::paths_packet::undecided(a));
}

/// What the view before the unit says of every path, it says after the steps that added one more, to the address `to` that the
/// connection had no path to (RFC 9002 A.4, A.1).
#[verifier::spinoff_prover]
proof fn lemma_view_fresh(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s0: LdState, s: LdState, m0: Map<PathId, Addr>, z: PathId, to: Addr)
    requires
        view_all(h, cfg, l, a, s0, m0),
        fresh(s0, s, m0, z, true),
        !m0.contains_key(z),
        path_unmet(h, cfg, l, a, to),
    ensures
        view_all(h, cfg, l, a, s, m0.insert(z, to)),
{
    let m = m0.insert(z, to);
    assert(rtt_all(h, cfg, l, a, s, m)) by {
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == rtt(h, cfg, l, a, m[p]) by {
            if p != z {
                assert(m0.contains_key(p));
            }
        }
    }
    assert(win_all(h, a, s, m)) by {
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.cc.contains_key(p) && crate::paths_home::same_cwnd(cc(h, a, m[p]), s.v.cc[p]) by {
            if p != z {
                assert(m0.contains_key(p));
                assert(crate::paths_home::same_cwnd(cc(h, a, m0[p]), s0.v.cc[p]));
            }
        }
    }
    assert forall|p: PathId| #[trigger] m0.contains_key(p) implies s0.v.cc.contains_key(p) by {
        assert(crate::paths_home::same_cwnd(cc(h, a, m0[p]), s0.v.cc[p]));
    }
    assert forall|k: PacketKind| s.v.space_gen[#[trigger] sp(k)] == 0 implies space_tab(h, a, k, s, m) by {
        assert(s0.v.space_gen[sp(k)] == 0);
        assert(space_tab(h, a, k, s0, m0));
        lemma_space_fresh(h, a, k, s0, s, m0, z, to);
    }
}

/// No entry before the `j`th of a chain is a packet processed: up to there recovery and the table went on by one gap.
#[verifier::spinoff_prover]
proof fn lemma_before_got(ts: Seq<(LdRun, Paths)>, b: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId, j: int)
    requires
        ts.len() == b.len() - i + 1,
        forall|x: int| 0 <= x < b.len() - i ==> entry_moved(ts[x].0, (#[trigger] ts[x + 1]).0, ts[x].1, ts[x + 1].1, b.take(i + x), b[i + x], now, hs, path),
        0 <= j <= b.len() - i,
        forall|x: int| 0 <= x < j ==> !((#[trigger] b[i + x]) is Got),
    ensures
        may_gap(ts[0].0, ts[j].0, ts[0].1, ts[j].1, hs, path),
    decreases j,
{
    if j == 0 {
        lemma_idle_refl(ts[0].0);
        assert(may_gap(ts[0].0, ts[0].0, ts[0].1, ts[0].1, hs, path));
    } else {
        let x = j - 1;
        lemma_before_got(ts, b, i, now, hs, path, x);
        assert(!(b[i + x] is Got));
        assert(entry_moved(ts[x].0, ts[x + 1].0, ts[x].1, ts[x + 1].1, b.take(i + x), b[i + x], now, hs, path));
        lemma_may_cat(ts[0].0, ts[x].0, ts[j].0, ts[0].1, ts[x].1, ts[j].1, hs, path);
    }
}

/// The first state of a chain, from the `j`th on, whose table has `path`; one past the last where none has.
pub open spec fn added_at(ts: Seq<(LdRun, Paths)>, path: PathId, j: int) -> int
    decreases ts.len() - j,
{
    if j < 0 || j >= ts.len() {
        ts.len() as int
    } else if ts[j].1.has(path) {
        j
    } else {
        added_at(ts, path, j + 1)
    }
}

proof fn lemma_added_at(ts: Seq<(LdRun, Paths)>, path: PathId, j: int)
    requires
        0 <= j <= ts.len(),
    ensures
        j <= added_at(ts, path, j) <= ts.len(),
        added_at(ts, path, j) < ts.len() ==> ts[added_at(ts, path, j)].1.has(path),
        forall|x: int| j <= x < added_at(ts, path, j) ==> !(#[trigger] ts[x]).1.has(path),
    decreases ts.len() - j,
{
    if j < ts.len() && !ts[j].1.has(path) {
        lemma_added_at(ts, path, j + 1);
    }
}

/// A chain, its states before the `j`th taken to be `(c, q)`.
pub open spec fn cut_to(ts: Seq<(LdRun, Paths)>, c: LdRun, q: Paths, j: int) -> Seq<(LdRun, Paths)> {
    Seq::new(ts.len(), |x: int| if x < j { (c, q) } else { ts[x] })
}

/// A chain that gains `path` splits where it does: one gap to `c`, from which the entries go on, the table having the path from
/// there, and no packet processed before (`ld_resp::lemma_end_split` where the first one adds it).
#[verifier::spinoff_prover]
pub proof fn lemma_chain_split(ts: Seq<(LdRun, Paths)>, e: LdRun, r: LdRun, p: Paths, t: Paths, b: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId) -> (s: (LdRun, Paths, int))
    requires
        i <= b.len(),
        chain_of(ts, e, r, p, t, b, i, now, hs, path),
        !p.has(path),
        t.has(path),
    ensures
        may_gap(e, s.0, p, s.1, hs, path),
        s.1.has(path),
        0 < s.2 <= ts.len(),
        chain_of(cut_to(ts, s.0, s.1, s.2), s.0, r, s.1, t, b, i, now, hs, path),
        cut_to(ts, s.0, s.1, s.2)[0] == (s.0, s.1),
{
    let n = b.len() - i;
    let j = added_at(ts, path, 0);
    lemma_added_at(ts, path, 0);
    assert(ts[0] == (e, p));
    assert(j > 0);
    // no packet is processed two entries or more before the path is in the table
    assert forall|x: int| 0 <= x < j - 1 implies !((#[trigger] b[i + x]) is Got) by {
        if b[i + x] is Got {
            let y = x + 1;
            lemma_chain_has(ts, t, b, i, now, hs, path, x, y);
            assert(!ts[y].1.has(path));
        }
    }
    if j == ts.len() {
        assert(n >= 0);
        if n > 0 && b[i + n - 1] is Got {
            lemma_chain_has(ts, t, b, i, now, hs, path, n - 1, n);
            assert(!ts[n].1.has(path));
        }
        assert forall|x: int| 0 <= x < n implies !((#[trigger] b[i + x]) is Got) by {}
        lemma_before_got(ts, b, i, now, hs, path, n);
        lemma_may_cat(e, ts[n].0, r, p, ts[n].1, t, hs, path);
        let u = cut_to(ts, r, t, j);
        lemma_idle_refl(r);
        assert(may_gap(r, r, t, t, hs, path));
        assert forall|k: int| 0 <= k < n implies entry_moved(u[k].0, (#[trigger] u[k + 1]).0, u[k].1, u[k + 1].1, b.take(i + k), b[i + k], now, hs, path) by {
            assert(!(b[i + k] is Got));
        }
        assert forall|k: int| 0 <= k < n implies entry_ran(u[k].0, (#[trigger] u[k + 1]).0, b.take(i + k), b[i + k], now) by {
            assert(!(b[i + k] is Got));
        }
        (r, t, j)
    } else {
        let x = j - 1;
        lemma_before_got(ts, b, i, now, hs, path, x);
        assert(entry_moved(ts[x].0, ts[x + 1].0, ts[x].1, ts[x + 1].1, b.take(i + x), b[i + x], now, hs, path));
        assert(entry_ran(ts[x].0, ts[x + 1].0, b.take(i + x), b[i + x], now));
        let (c, q) = match b[i + x] {
            TlsCall::Got { p: pkt, seen, .. } => {
                let tp = ack_tp_in(b.take(i + x).take(seen as int));
                let (m, q) = lemma_end_split(ts[x].0, ts[j].0, ts[x].1, ts[j].1, hs, path, pkt, now, tp);
                assert(may_gap(ts[x].0, m, ts[x].1, q, hs, path));
                assert(q.has(path));
                (m, q)
            },
            _ => (ts[j].0, ts[j].1),
        };
        lemma_may_cat(e, ts[x].0, c, p, ts[x].1, q, hs, path);
        let u = cut_to(ts, c, q, j);
        lemma_idle_refl(c);
        assert(may_gap(c, c, q, q, hs, path));
        assert forall|k: int| 0 <= k < n implies entry_moved(u[k].0, (#[trigger] u[k + 1]).0, u[k].1, u[k + 1].1, b.take(i + k), b[i + k], now, hs, path)
            && entry_ran(u[k].0, u[k + 1].0, b.take(i + k), b[i + k], now) by {
            if k + 1 < j {
                assert(!(b[i + k] is Got));
            } else if k >= j {
                assert(entry_moved(ts[k].0, ts[k + 1].0, ts[k].1, ts[k + 1].1, b.take(i + k), b[i + k], now, hs, path));
                assert(entry_ran(ts[k].0, ts[k + 1].0, b.take(i + k), b[i + k], now));
            } else {
                assert(k == x);
            }
        }
        assert forall|k: int| 0 <= k < n implies entry_ran(u[k].0, (#[trigger] u[k + 1]).0, b.take(i + k), b[i + k], now) by {
            assert(entry_moved(u[k].0, u[k + 1].0, u[k].1, u[k + 1].1, b.take(i + k), b[i + k], now, hs, path));
        }
        (c, q, j)
    }
}

/// So the state the first packet processed begins at says of every path what the view before says, and of the new one that no
/// packet of the life was sent on it (RFC 9002 A.1, RFC 9000 §9.4).
#[verifier::spinoff_prover]
pub proof fn lemma_split_view(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: LdRun, c: LdRun, p: Paths, q: Paths, hs: PathId, path: PathId, m0: Map<PathId, Addr>, from: Addr)
    requires
        may_gap(e, c, p, q, hs, path),
        !p.has(path),
        q.has(path),
        path < quic::path::MAX_PATHS,
        ld_ok(c),
        view_all(h, cfg, l, a, e.now_state(), m0),
        !m0.contains_key(path),
        path_unmet(h, cfg, l, a, from),
    ensures
        ld_idle(e, c),
        c.now_state().clock == e.now_state().clock,
        view_all(h, cfg, l, a, c.now_state(), m0.insert(path, from)),
{
    assert(gap(e, c, p, q, hs, path));
    assert(path_slot(path) == path) by {
        assert(MAX_PATHS == 16) by (compute_only);
        vstd::arithmetic::div_mod::lemma_small_mod(path as nat, 16);
    }
    let n = c.steps.len() as int;
    assert forall|x: PathId| #[trigger] m0.contains_key(x) implies e.now_state().v.rtt.contains_key(x) && e.now_state().v.cc.contains_key(x) by {
        assert(rtt_all(h, cfg, l, a, e.now_state(), m0));
    }
    assert(e.steps.len() <= n) by {
        reveal(ld_idle);
    }
    lemma_upto_fresh(e, c, m0, path, n);
    assert(started(e, c, path, n)) by {
        assert(e.steps.len() <= n);
    }
    assert(c.at(n) == c.now_state()) by {
        if n > 0 {
            assert(c.at(n) == c.steps[n - 1].to);
        }
    }
    lemma_view_fresh(h, cfg, l, a, e.now_state(), c.now_state(), m0, path, from);
}

/// The table that gained a path agrees with the acts as the one before did: the new path is unvalidated and asks nothing, and the
/// acts had not validated its address (RFC 9000 §8.2.1, §9.3).
#[verifier::spinoff_prover]
pub proof fn lemma_new_agree(h: Seq<Ev>, a: Seq<Act>, e: LdRun, c: LdRun, p: Paths, q: Paths, hs: PathId, path: PathId, m0: Map<PathId, Addr>, from: Addr)
    requires
        may_gap(e, c, p, q, hs, path),
        !p.has(path),
        q.has(path),
        forall|x: PathId| #[trigger] q.has(x) <==> p.has(x) || x == path,
        hs != path,
        !validated(h, a, from),
        !m0.contains_key(path),
    ensures
        near_agree(h, a, p, hs, m0) ==> near_agree(h, a, q, hs, m0.insert(path, from)),
        frame_agree(h, a, p, hs, m0) ==> frame_agree(h, a, q, hs, m0.insert(path, from)),
{
    let m = m0.insert(path, from);
    // the new path takes nothing, and the others what they took
    assert(crate::counted::takes_counted(h, a, p, m0) && (forall|x: PathId| #[trigger] p.has(x) <==> m0.contains_key(x)) ==> crate::counted::takes_counted(h, a, q, m)) by {
        assert(forall|x: PathId| #[trigger] q.has(x) ==> quic::conn::path_took(quic::conn::known_path(p, x), q.path(x), Seq::empty(), Seq::empty(), x == hs)) by {
            reveal(quic::conn::paths_took);
            assert(quic::conn::challenges_in(Seq::<SpecFrame>::empty()) =~= Seq::<Seq<u8>>::empty());
        }
        if crate::counted::takes_counted(h, a, p, m0) && (forall|x: PathId| #[trigger] p.has(x) <==> m0.contains_key(x)) {
            reveal(crate::counted::takes_counted);
            assert forall|y: Addr, d: [u8; 8]| #[trigger] counted_at(h, a, y, d@, false) implies exists|x: PathId| #[trigger] m.contains_key(x) && m[x] == y
                && q.has(x) && quic::path::recent(q.path(x), d) by {
                let x = choose|x: PathId| #[trigger] m0.contains_key(x) && m0[x] == y && p.has(x) && quic::path::recent(p.path(x), d);
                assert(x != path);
                assert(m.contains_key(x) && m[x] == y);
                assert(p.has(x) && q.has(x));
                assert(quic::conn::path_took(quic::conn::known_path(p, x), q.path(x), Seq::empty(), Seq::empty(), x == hs));
            }
            assert forall|x: PathId, d: [u8; 8]| m.contains_key(x) && q.has(x) && #[trigger] quic::path::recent(q.path(x), d) implies counted_at(h, a, m[x], d@, false) by {
                if x == path {
                    assert(quic::conn::path_took(quic::conn::known_path(p, path), q.path(path), Seq::empty(), Seq::empty(), false));
                    assert(!quic::path::recent(quic::conn::known_path(p, path), d));
                } else {
                    assert(m0.contains_key(x) && p.has(x));
                    assert(quic::conn::path_took(quic::conn::known_path(p, x), q.path(x), Seq::empty(), Seq::empty(), x == hs));
                    assert(quic::path::recent(p.path(x), d));
                    assert(m[x] == m0[x]);
                }
            }
            assert forall|x: PathId, d: [u8; 8]| m.contains_key(x) && !validated(h, a, m[x]) && #[trigger] quic::path::takes(q.path(x), d) implies counted_at(h, a, m[x],
                d@, false) by {
                if x == path {
                    assert(q.has(path));
                    assert(quic::conn::path_took(quic::conn::known_path(p, path), q.path(path), Seq::empty(), Seq::empty(), false));
                } else {
                    assert(m0.contains_key(x) && p.has(x) && q.has(x));
                    assert(quic::conn::path_took(quic::conn::known_path(p, x), q.path(x), Seq::empty(), Seq::empty(), x == hs));
                    assert(quic::path::takes(p.path(x), d));
                }
            }
        }
    }
    assert(gap(e, c, p, q, hs, path));
    assert forall|x: PathId| #[trigger] q.has(x) implies quic::conn::path_took(quic::conn::known_path(p, x), q.path(x), Seq::empty(), Seq::empty(), x == hs) by {
        reveal(quic::conn::paths_took);
        assert(quic::conn::challenges_in(Seq::<SpecFrame>::empty()) =~= Seq::<Seq<u8>>::empty());
    }
    // the new path: unvalidated, and no challenge of ours out on it
    assert(q.path(path).state is Unvalidated || q.path(path).state is Validating) by {
        assert(quic::conn::path_took(quic::conn::known_path(p, path), q.path(path), Seq::empty(), Seq::empty(), false));
    }
    assert forall|d: [u8; 8]| !#[trigger] quic::path::takes(q.path(path), d) by {
        assert(quic::conn::path_took(quic::conn::known_path(p, path), q.path(path), Seq::empty(), Seq::empty(), false));
    }
    if near_agree(h, a, p, hs, m0) {
        assert forall|x: PathId| #[trigger] q.has(x) <==> m.contains_key(x) by {
            assert(p.has(x) <==> m0.contains_key(x));
        }
        assert forall|x: PathId| #[trigger] m.contains_key(x) && validated(h, a, m[x]) implies q.state_spec(x) is Validated by {
            assert(x != path);
            assert(p.has(x) && q.has(x));
            assert(p.state_spec(x) is Validated);
        }
        assert forall|x: PathId| #[trigger] m.contains_key(x) && q.state_spec(x) is Validated && x != hs implies validated(h, a, m[x]) by {
            assert(x != path);
            assert(p.has(x) && q.has(x));
        }
        assert forall|x: PathId, d: [u8; 8]| m.contains_key(x) && #[trigger] quic::path::takes(q.path(x), d) implies asked_to(h, a, d@, m[x]) by {
            assert(x != path);
            assert(p.has(x) && q.has(x));
            assert(quic::path::takes(p.path(x), d));
        }
        assert(crate::paths_resp::takes_counted(h, a, q, m)) by {
            assert forall|x: PathId, d: [u8; 8]| m.contains_key(x) && !(q.state_spec(x) is Validated) && #[trigger] quic::path::takes(q.path(x), d) implies answer_counts(h, a,
                m[x], d@, false) by {
                assert(x != path);
                assert(m0.contains_key(x));
                assert(p.has(x) && q.has(x));
                assert(quic::path::takes(p.path(x), d));
            }
        }
    }
    if frame_agree(h, a, p, hs, m0) {
        assert forall|x: PathId| #[trigger] q.has(x) <==> m.contains_key(x) by {
            assert(p.has(x) <==> m0.contains_key(x));
        }
        assert forall|x: PathId| #[trigger] m.contains_key(x) implies (q.state_spec(x) is Validated <==> validated(h, a, m[x])) by {
            if x != path {
                assert(m0.contains_key(x));
                assert(p.has(x) && q.has(x));
            }
        }
        assert forall|x: PathId, d: [u8; 8]| m.contains_key(x) && #[trigger] quic::path::takes(q.path(x), d) implies asked_to(h, a, d@, m[x]) by {
            assert(x != path);
            assert(m0.contains_key(x));
            assert(p.has(x) && q.has(x));
            assert(quic::path::takes(p.path(x), d));
        }
        assert(q.has(hs) ==> q.state_spec(hs) is Validated) by {
            assert(q.has(hs) ==> p.has(hs));
        }
        assert(crate::paths_resp::takes_counted(h, a, q, m)) by {
            assert forall|x: PathId, d: [u8; 8]| m.contains_key(x) && !(q.state_spec(x) is Validated) && #[trigger] quic::path::takes(q.path(x), d) implies answer_counts(h, a, m[x],
                d@, false) by {
                assert(x != path);
                assert(m0.contains_key(x));
                assert(p.has(x) && q.has(x));
                assert(quic::path::takes(p.path(x), d));
            }
        }
    }
}

/// The state and table a chain that gains `path` splits at (`lemma_chain_split`).
pub open spec fn splits(s: (LdRun, Paths, int), ts: Seq<(LdRun, Paths)>, e: LdRun, r: LdRun, p: Paths, t: Paths, b: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId) -> bool {
    &&& may_gap(e, s.0, p, s.1, hs, path)
    &&& s.1.has(path)
    &&& 0 < s.2 <= ts.len()
    &&& chain_of(cut_to(ts, s.0, s.1, s.2), s.0, r, s.1, t, b, i, now, hs, path)
    &&& cut_to(ts, s.0, s.1, s.2)[0] == (s.0, s.1)
}

/// `g`, of a datagram whose path it did not have, begun at the split: its entries from there have the path.
pub open spec fn new_of(g: Dg, p: Paths, t: Paths) -> Dg {
    let s = choose|s: (LdRun, Paths, int)| splits(s, g.ts, g.c, g.r, p, t, g.log, g.n0, g.now, g.hs, g.path);
    Dg { c: s.0, ts: cut_to(g.ts, s.0, s.1, s.2), ..g }
}

/// Every entry of a chain takes recovery's history on.
#[verifier::spinoff_prover]
proof fn lemma_chain_grew(ts: Seq<(LdRun, Paths)>, b: Seq<TlsCall>, i: nat, now: u64, j: int)
    requires
        i <= b.len(),
        ts.len() == b.len() - i + 1,
        forall|x: int| 0 <= x < b.len() - i ==> entry_ran(ts[x].0, (#[trigger] ts[x + 1]).0, b.take(i + x), b[i + x], now),
        0 <= j <= b.len() - i,
    ensures
        ts.last().0.grew(ts[j].0),
    decreases b.len() - i - j,
{
    if j == b.len() - i {
        lemma_grew_refl(ts[j].0);
    } else {
        lemma_chain_grew(ts, b, i, now, j + 1);
        assert(entry_ran(ts[j].0, ts[j + 1].0, b.take(i + j), b[i + j], now));
        match b[i + j] {
            TlsCall::Got { p, seen, .. } => {
                lemma_frames_grew(ts[j].0, ts[j + 1].0, of_kind(p.kind, p.frames), now, ack_tp_in(b.take(i + j).take(seen as int)));
            },
            _ => {
                lemma_idle_grew(ts[j].0, ts[j + 1].0);
            },
        }
        lemma_grew_trans(ts[j].0, ts[j + 1].0, ts.last().0);
    }
}

/// What a chain's table has at its `j`th state it has at the end.
#[verifier::spinoff_prover]
proof fn lemma_chain_keeps(ts: Seq<(LdRun, Paths)>, b: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId, j: int, x: PathId)
    requires
        i <= b.len(),
        ts.len() == b.len() - i + 1,
        forall|y: int| 0 <= y < b.len() - i ==> entry_moved(ts[y].0, (#[trigger] ts[y + 1]).0, ts[y].1, ts[y + 1].1, b.take(i + y), b[i + y], now, hs, path),
        0 <= j <= b.len() - i,
        ts[j].1.has(x),
    ensures
        ts.last().1.has(x),
    decreases b.len() - i - j,
{
    if j < b.len() - i {
        assert(entry_moved(ts[j].0, ts[j + 1].0, ts[j].1, ts[j + 1].1, b.take(i + j), b[i + j], now, hs, path));
        match b[i + j] {
            TlsCall::Got { p, seen, .. } => {
                lemma_end_has(ts[j].0, ts[j + 1].0, ts[j].1, ts[j + 1].1, hs, path, p, true, now, ack_tp_in(b.take(i + j).take(seen as int)), x);
            },
            _ => {},
        }
        lemma_chain_keeps(ts, b, i, now, hs, path, j + 1, x);
    }
}

/// A number that is some path's slot is its own slot.
proof fn lemma_below(ids: Seq<PathId>, x: PathId, path: PathId)
    requires
        path < MAX_PATHS,
        x != path ==> slots(ids).contains(x),
    ensures
        path_slot(x) == x,
{
    assert(MAX_PATHS == 16);
    if x == path {
        vstd::arithmetic::div_mod::lemma_small_mod(x as nat, 16);
    } else {
        let k = choose|k: int| 0 <= k < slots(ids).len() && slots(ids)[k] == x;
        let y = ids[k];
        assert(x == path_slot(y));
        assert(x < 16) by {
            assert(path_slot(y) < 16);
        }
        vstd::arithmetic::div_mod::lemma_small_mod(x as nat, 16);
    }
}

/// From the split on recovery starts no path: each path of the table has its controller there already (`held::rec_paths`).
#[verifier::spinoff_prover]
proof fn lemma_new_no_start(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, old: SpecConn, new: SpecConn, at: LdRun, path: PathId, m0: Map<PathId, Addr>, m: Map<PathId, Addr>)
    requires
        quic::api::conn::conn_inv(old),
        quic::api::conn::conn_inv(new),
        ld_ok(new.ld),
        new.ld.grew(at),
        view_all(h, cfg, l, a, old.ld.now_state(), m0),
        view_all(h, cfg, l, a, at.now_state(), m),
        path < MAX_PATHS,
        forall|x: PathId| #[trigger] new.paths.paths.has(x) <==> m.contains_key(x),
        forall|x: PathId| #[trigger] old.paths.paths.has(x) <==> m0.contains_key(x),
        m == m0.insert(path, m[path]),
    ensures
        no_path(at, new.ld),
{
    let r = new.ld;
    assert forall|z: PathId| #[trigger] r.now_state().v.cc.contains_key(z) implies at.now_state().v.cc.contains_key(z) by {
        let ids = new.paths.paths.ids();
        assert(slots(ids).contains(z)) by {
            reveal(quic::api::conn::conn_inv);
            reveal(quic::api_spec::held::rec_paths);
        }
        let k = choose|k: int| 0 <= k < slots(ids).len() && slots(ids)[k] == z;
        let x = ids[k];
        assert(z == path_slot(x));
        assert(new.paths.paths.has(x));
        assert(m.contains_key(x));
        assert(at.now_state().v.cc.contains_key(x)) by {
            assert(rtt_all(h, cfg, l, a, at.now_state(), m));
        }
        if x != path {
            assert(m0.contains_key(x));
            assert(old.ld.now_state().v.cc.contains_key(x)) by {
                assert(rtt_all(h, cfg, l, a, old.ld.now_state(), m0));
            }
            assert(slots(old.paths.paths.ids()).contains(x)) by {
                reveal(quic::api::conn::conn_inv);
                reveal(quic::api_spec::held::rec_paths);
            }
        }
        lemma_below(old.paths.paths.ids(), x, path);
    }
    lemma_no_start(at, r);
}

/// The steps up to the split say nothing: the ledger, the packets named and the queue go through them.
#[verifier::spinoff_prover]
proof fn lemma_new_silent(h: Seq<Ev>, b: Seq<Act>, e: LdRun, at: LdRun, r: LdRun, m0: Map<PathId, Addr>, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        ld_ok(at),
        ld_idle(e, at),
        r.grew(at),
        ledger(h, b, r, e.steps.len() as int, m),
        forall|p: PathId| #[trigger] m0.contains_key(p) ==> m.contains_key(p) && m[p] == m0[p],
    ensures
        e.steps.len() <= at.steps.len() <= r.steps.len(),
        run_acts(r, m, e.steps.len() as int, at.steps.len() as int) == Seq::<Act>::empty(),
        ledger(h, b, r, at.steps.len() as int, m),
        nameds(r.steps.take(at.steps.len() as int)) == nameds(r.steps.take(e.steps.len() as int)),
        r.at(at.steps.len() as int) == at.now_state(),
        queued(h, b, e.now_state(), m0) ==> queued(h, b, at.now_state(), m),
{
    let (o, k) = (e.steps.len() as int, at.steps.len() as int);
    lemma_idle_grew(e, at);
    assert(o <= k <= r.steps.len()) by {
        reveal(LdRun::grew);
        reveal(ld_idle);
    }
    lemma_grew_trans(e, at, r);
    assert(r.steps.take(k) =~= at.steps && r.steps.take(o) =~= e.steps) by {
        reveal(LdRun::grew);
        assert(r.steps.subrange(0, k) =~= r.steps.take(k));
        assert(r.steps.subrange(0, o) =~= r.steps.take(o));
    }
    assert forall|v: int| o <= v < k implies no_frames((#[trigger] r.steps[v]).act) by {
        reveal(ld_idle);
        assert(r.steps.take(k)[v] == at.steps[v]);
        assert(no_frames(at.steps[v].act));
    }
    assert forall|v: int| o <= v < k implies !loud((#[trigger] r.steps[v]).act) by {
        assert(no_frames(r.steps[v].act));
    }
    lemma_run_silent(r, m, o, k);
    lemma_judge_idle(h, b, r, o, k, m);
    lemma_idle_count(e, at);
    lemma_grew_refl(e);
    lemma_grew_refl(at);
    quic::api_spec::ld_after::lemma_before(e, e, r);
    quic::api_spec::ld_after::lemma_before(at, at, r);
    if queued(h, b, e.now_state(), m0) {
        quic::api_spec::ld_after::lemma_three(r, o);
        lemma_queued_over(h, b, e.now_state(), e.now_state(), m0, m);
        lemma_queued_idle(h, b, r, m, o, k);
    }
}

/// What `Dg::unit_runs` asks of the log.
#[verifier::opaque]
pub open spec fn log_facts(h: Seq<Ev>, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, n0: nat, rd: int) -> bool {
    &&& quictls::api_spec::qs_acts::acts_ok(cfg, tp, log)
    &&& forall|k: int| 0 <= k <= log.len() ==> tls_fold(cfg, tp, #[trigger] log.take(k)).1 == answers(log.take(k))
    &&& forall|k: int| n0 <= k < log.len() && (#[trigger] log[k]) is Fed ==> log[k]->Fed_rand == tls_rand(h, rd)
}

/// What `lemma_new_split` says of the datagram's call and of `g`, whose entries begin at the split.
#[verifier::opaque]
pub open spec fn split_facts(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, g: Dg) -> bool {
            let (e, r) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
            let (p, t) = (old.slots[c].q.h3s.conn.paths.paths, new.slots[c].q.h3s.conn.paths.paths);
            let path = dg_path(old, u, new, c);
            let (m0, m) = (old.slots[c].addrs, new.slots[c].addrs);
            let q = g.ts[0].1;
            &&& g.h == h && g.cfg == cfg && g.l == l && g.b == b && g.r == r && g.m == m && g.o == e.steps.len() && g.log == new.slots[c].q.log
            &&& g.n0 == old.slots[c].q.log.len() && g.n0 <= g.log.len() && g.now == old.last_now && g.hs == old.slots[c].q.h3s.conn.hs.hs_path && g.path == path
            &&& g.at == old.hist.len() && g.rd == draw_ix(old.hist) && g.w == path_slot(old.slots[c].q.h3s.conn.paths.paths.active_spec())
            &&& chain_of(g.ts, g.c, r, q, t, g.log, g.n0, g.now, g.hs, path) && g.ts[0].0 == g.c
            &&& may_gap(e, g.c, p, q, g.hs, path) && !p.has(path) && q.has(path)
            &&& forall|x: PathId| #[trigger] p.has(x) <==> m0.contains_key(x)
            &&& forall|x: PathId| #[trigger] t.has(x) <==> m.contains_key(x)
            &&& forall|x: PathId| #[trigger] q.has(x) <==> p.has(x) || x == path
            &&& m == m0.insert(path, u->Datagram_from) && path < MAX_PATHS
            &&& ld_on(e, r, g.w)
            &&& new.slots[c].q.tls.cfg == old.slots[c].q.tls.cfg && new.slots[c].q.tls.tp == old.slots[c].q.tls.tp
            &&& g.log.take(g.n0 as int) == old.slots[c].q.log
            &&& r.grew(e)
            &&& log_facts(h, new.slots[c].q.tls.cfg, new.slots[c].q.tls.tp, g.log, g.n0, draw_ix(old.hist))
}

/// The call that took a datagram on a new path, and where its entries split.
#[verifier::spinoff_prover]
pub proof fn lemma_new_split(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, n: nat) -> (g: Dg)
    requires
        unit_turn(old, u),
        old.hist.is_prefix_of(h),
        old.hist.len() > 0 && old.hist[0] is Start,
        u is Datagram,
        hears(old, u, new, c),
        slot_table_ok(old.slots[c].q),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !old.slots[c].addrs.contains_key(dg_path(old, u, new, c)),
        new.slots[c].addrs.contains_key(dg_path(old, u, new, c)),
        slot_on_paths(old.slots[c]),
        slot_on_paths(new.slots[c]),
        quic::api_spec::rec_at::rec_at(old.slots[c].q.h3s.conn, old.last_now),
        ld_ok(new.slots[c].q.h3s.conn.ld),
    ensures
        g == new_of(dg_at(h, cfg, l, old, u, new, c, b, n), old.slots[c].q.h3s.conn.paths.paths, new.slots[c].q.h3s.conn.paths.paths),
        split_facts(h, cfg, l, old, u, new, c, b, g),

{
    lemma_dg_call(h, cfg, old, u, new, c);
    let g0 = dg_at(h, cfg, l, old, u, new, c, b, n);
    let (e, r) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
    let (p, t) = (old.slots[c].q.h3s.conn.paths.paths, new.slots[c].q.h3s.conn.paths.paths);
    let path = dg_path(old, u, new, c);
    let from = u->Datagram_from;
    let (m0, m) = (old.slots[c].addrs, new.slots[c].addrs);
    let (i, now, hs) = (g0.n0, g0.now, g0.hs);
    assert(m == m0.insert(path, from) && path < MAX_PATHS) by {
        reveal(path_of);
    }
    lemma_conn_paths(old.slots[c].q.v_conn_spec());
    lemma_conn_paths(new.slots[c].q.v_conn_spec());
    assert forall|x: PathId| #[trigger] p.has(x) <==> m0.contains_key(x) by {
        assert(m0.dom().contains(x) == conn_paths(old.slots[c].q.v_conn_spec()).contains(x));
    }
    assert forall|x: PathId| #[trigger] t.has(x) <==> m.contains_key(x) by {
        assert(m.dom().contains(x) == conn_paths(new.slots[c].q.v_conn_spec()).contains(x));
    }
    assert(t.has(path) && !p.has(path));
    let s0 = lemma_chain_split(g0.ts, e, r, p, t, g0.log, i, now, hs, path);
    assert(splits(s0, g0.ts, e, r, p, t, g0.log, i, now, hs, path));
    let g = new_of(g0, p, t);
    let s = choose|s: (LdRun, Paths, int)| splits(s, g0.ts, g0.c, g0.r, p, t, g0.log, g0.n0, g0.now, g0.hs, g0.path);
    assert(splits(s, g0.ts, e, r, p, t, g0.log, i, now, hs, path));
    let (at, q, ts) = (s.0, s.1, g.ts);
    assert(g.c == at && ts == cut_to(g0.ts, at, q, s.2) && g.state(i as int) == (at, q));
    assert(forall|x: PathId| #[trigger] p.has(x) ==> q.has(x)) by {
        assert(gap(e, at, p, q, hs, path));
    }
    assert forall|y: int| 0 <= y < g0.log.len() - i implies entry_moved(ts[y].0, (#[trigger] ts[y + 1]).0, ts[y].1, ts[y + 1].1, g0.log.take(i + y), g0.log[i + y], now, hs, path)
        && entry_ran(ts[y].0, ts[y + 1].0, g0.log.take(i + y), g0.log[i + y], now) by {}
    assert forall|x: PathId| #[trigger] q.has(x) implies p.has(x) || x == path by {
        lemma_chain_keeps(ts, g0.log, i, now, hs, path, 0, x);
        assert(may_gap(ts.last().0, r, ts.last().1, t, hs, path));
        assert(t.has(x));
        assert(m.contains_key(x));
    }
    reveal(split_facts);
    reveal(log_facts);
    g
}

/// From the split on the history goes on to the datagram's end.
#[verifier::spinoff_prover]
proof fn lemma_new_grew(ts: Seq<(LdRun, Paths)>, r: LdRun, q: Paths, t: Paths, log: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId)
    requires
        i <= log.len(),
        chain_of(ts, ts[0].0, r, q, t, log, i, now, hs, path),
        ld_ok(r),
    ensures
        ld_ok(ts[0].0),
        r.grew(ts[0].0),
{
    assert forall|y: int| 0 <= y < log.len() - i implies entry_ran(ts[y].0, (#[trigger] ts[y + 1]).0, log.take(i + y), log[i + y], now) by {}
    lemma_chain_grew(ts, log, i, now, 0);
    assert(ld_idle(ts.last().0, r)) by {
        assert(may_gap(ts.last().0, r, ts.last().1, t, hs, path));
    }
    lemma_idle_grew(ts.last().0, r);
    lemma_grew_trans(ts[0].0, ts.last().0, r);
    lemma_prefix_ok(ts[0].0, r);
}

/// From the split to the datagram's end: the history starts no path, and the view holds at the split.
#[verifier::spinoff_prover]
proof fn lemma_new_cut(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, old: SpecConn, new: SpecConn, at: LdRun, q: Paths, path: PathId, m0: Map<PathId, Addr>, from: Addr, hs: PathId)
    requires
        may_gap(old.ld, at, old.paths.paths, q, hs, path),
        !old.paths.paths.has(path),
        q.has(path),
        path < MAX_PATHS,
        quic::api::conn::conn_inv(old),
        quic::api::conn::conn_inv(new),
        ld_ok(new.ld),
        ld_ok(at),
        new.ld.grew(at),
        view_all(h, cfg, l, b, old.ld.now_state(), m0),
        path_unmet(h, cfg, l, b, from),
        forall|x: PathId| #[trigger] old.paths.paths.has(x) <==> m0.contains_key(x),
        forall|x: PathId| #[trigger] new.paths.paths.has(x) <==> m0.insert(path, from).contains_key(x),
    ensures
        ld_idle(old.ld, at),
        at.now_state().clock == old.ld.now_state().clock,
        view_all(h, cfg, l, b, at.now_state(), m0.insert(path, from)),
        no_path(at, new.ld),
{
    let m = m0.insert(path, from);
    assert(!m0.contains_key(path));
    lemma_split_view(h, cfg, l, b, old.ld, at, old.paths.paths, q, hs, path, m0, from);
    assert(m[path] == from);
    lemma_new_no_start(h, cfg, l, b, old, new, at, path, m0, m);
}

/// `lemma_runs_make` with the log's facts in one.
#[verifier::spinoff_prover]
proof fn lemma_runs_new(g: Dg, t: Paths)
    requires
        ld_ok(g.r),
        0 <= g.o <= g.c.steps.len(),
        g.r.grew(g.c),
        no_path(g.c, g.r),
        addrs_apart(g.m),
        g.m.contains_key(g.w),
        ld_on(g.c, g.r, g.w),
        g.r.now_state().v.space_gen[sp(PacketKind::OneRtt)] == 0,
        g.n0 <= g.log.len(),
        log_facts(g.h, g.cfg.chains, g.l.tp, g.log, g.n0, g.rd),
        chain_of(g.ts, g.c, g.r, g.ts[0].1, t, g.log, g.n0, g.now, g.hs, g.path),
        g.m.contains_key(g.path) && g.m[g.path] == ev_peer(g.h[g.at]),
    ensures
        g.unit_runs(),
{
    reveal(log_facts);
    lemma_runs_make(g, t);
}

/// The entries from the split have what `Dg::unit_runs` asks.
#[verifier::spinoff_prover]
proof fn lemma_new_runs(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, g: Dg)
    requires
        split_facts(h, cfg, l, old, u, new, c, b, g),
        old.hist.len() < h.len() && ev_peer(h[old.hist.len() as int]) == u->Datagram_from,
        old.slots[c].q.tls.cfg == cfg.chains && old.slots[c].q.tls.tp == l.tp,
        ld_ok(new.slots[c].q.h3s.conn.ld),
        ld_ok(g.c),
        ld_idle(old.slots[c].q.h3s.conn.ld, g.c),
        new.slots[c].q.h3s.conn.ld.grew(g.c),
        no_path(g.c, new.slots[c].q.h3s.conn.ld),
        addrs_apart(new.slots[c].addrs),
        new.slots[c].addrs.contains_key(path_slot(old.slots[c].q.h3s.conn.paths.paths.active_spec())),
        new.slots[c].q.h3s.conn.ld.now_state().v.space_gen[sp(PacketKind::OneRtt)] == 0,
    ensures
        g.unit_runs(),
{
    let e = old.slots[c].q.h3s.conn.ld;
    let t = new.slots[c].q.h3s.conn.paths.paths;
    assert(g.r == new.slots[c].q.h3s.conn.ld && g.m == new.slots[c].addrs && g.o == e.steps.len() && g.n0 <= g.log.len() && g.h == h && g.cfg == cfg && g.l == l
        && g.at == old.hist.len() && g.w == path_slot(old.slots[c].q.h3s.conn.paths.paths.active_spec())
        && log_facts(h, cfg.chains, l.tp, g.log, g.n0, g.rd) && chain_of(g.ts, g.c, g.r, g.ts[0].1, t, g.log, g.n0, g.now, g.hs, g.path)
        && g.m.contains_key(g.path) && g.m[g.path] == u->Datagram_from && ld_on(e, g.r, g.w)) by {
        reveal(split_facts);
    }
    assert(g.o <= g.c.steps.len()) by {
        reveal(ld_idle);
    }
    assert(ld_on(g.c, g.r, g.w)) by {
        assert(ld_on(e, g.r, g.w));
    }
    lemma_runs_new(g, t);
}

/// `Dg::begun`, where the steps up to the entries say nothing.
#[verifier::spinoff_prover]
proof fn lemma_begun_from(g: Dg)
    requires
        g.b.len() > 0,
        0 <= g.o <= g.c.steps.len(),
        run_acts(g.r, g.m, g.o, g.c.steps.len() as int) == Seq::<Act>::empty(),
        view_all(g.h, g.cfg, g.l, g.b, g.c.now_state(), g.m),
        ledger(g.h, g.b, g.r, g.c.steps.len() as int, g.m),
        time_of(g.h, g.b) == g.time(),
        tls(g.h, g.cfg, g.l, g.b) == tls_fold(g.cfg.chains, g.l.tp, g.log.take(g.n0 as int)),
        nameds(g.r.steps.take(g.c.steps.len() as int)) == nameds(g.r.steps.take(g.o)),
        apart_all(pkts(g.h, g.b)),
        forall|i: int| 0 <= i < pkts(g.h, g.b).len() && (#[trigger] pkts(g.h, g.b)[i]).counts ==> pkts(g.h, g.b)[i].eliciting,
    ensures
        g.opening() == g.b,
        g.begun(),
{
    assert(g.opening() =~= g.b);
    reveal(Dg::begun);
}

/// ... and what `Dg::begun` asks, from what held before the unit.
#[verifier::spinoff_prover]
proof fn lemma_new_begun(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, g: Dg)
    requires
        split_facts(h, cfg, l, old, u, new, c, b, g),
        ld_ok(new.slots[c].q.h3s.conn.ld),
        ld_ok(g.c),
        ld_idle(old.slots[c].q.h3s.conn.ld, g.c),
        new.slots[c].q.h3s.conn.ld.grew(g.c),
        g.c.now_state().clock <= old.last_now,
        view_all(h, cfg, l, b, g.c.now_state(), new.slots[c].addrs),
        ledger(h, b, new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, new.slots[c].addrs),
        b.len() > 0,
        time_of(h, b) == old.last_now,
        tls(h, cfg, l, b) == tls_fold(cfg.chains, l.tp, old.slots[c].q.log),
        apart_all(pkts(h, b)),
        forall|i: int| 0 <= i < pkts(h, b).len() && (#[trigger] pkts(h, b)[i]).counts ==> pkts(h, b)[i].eliciting,
    ensures
        g.begun(),
        g.opening() == b,
        queued(h, b, old.slots[c].q.h3s.conn.ld.now_state(), old.slots[c].addrs) ==> queued(h, b, g.r.at(g.c.steps.len() as int), g.m),
{
    let e = old.slots[c].q.h3s.conn.ld;
    let (m0, m) = (old.slots[c].addrs, new.slots[c].addrs);
    assert(g.r == new.slots[c].q.h3s.conn.ld && g.m == m && g.o == e.steps.len() && g.h == h && g.cfg == cfg && g.l == l && g.b == b && g.now == old.last_now
        && g.log.take(g.n0 as int) == old.slots[c].q.log && (forall|p: PathId| #[trigger] m0.contains_key(p) ==> m.contains_key(p) && m[p] == m0[p])) by {
        reveal(split_facts);
    }
    lemma_new_silent(h, b, e, g.c, g.r, m0, m);
    assert(g.time() == g.now);
    lemma_begun_from(g);
}

/// `lemma_dg_half` of a datagram on a path that the slot did not have (RFC 9000 §9): the entries are those from the split, and what
/// holds where they begin is what held before the unit, with the new path unmet.
#[verifier::spinoff_prover]
pub proof fn lemma_new_half(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, n: nat) -> (g: Dg)
    requires
        unit_turn(old, u),
        old.hist.is_prefix_of(h),
        old.hist.len() > 0 && old.hist[0] is Start,
        old.hist.len() < h.len() && ev_peer(h[old.hist.len() as int]) == u->Datagram_from,
        u is Datagram,
        hears(old, u, new, c),
        slot_table_ok(old.slots[c].q),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !old.slots[c].addrs.contains_key(dg_path(old, u, new, c)),
        new.slots[c].addrs.contains_key(dg_path(old, u, new, c)),
        new.slots[c].addrs.contains_key(path_slot(old.slots[c].q.h3s.conn.paths.paths.active_spec())),
        slot_on_paths(old.slots[c]),
        slot_on_paths(new.slots[c]),
        addrs_apart(new.slots[c].addrs),
        quic::api::conn::conn_inv(old.slots[c].q.h3s.conn),
        quic::api::conn::conn_inv(new.slots[c].q.h3s.conn),
        quic::api_spec::rec_at::rec_at(old.slots[c].q.h3s.conn, old.last_now),
        new.slots[c].q.h3s.conn.ld.now_state().v.space_gen[sp(PacketKind::OneRtt)] == 0,
        ld_ok(new.slots[c].q.h3s.conn.ld),
        b.len() > 0,
        view_all(h, cfg, l, b, old.slots[c].q.h3s.conn.ld.now_state(), old.slots[c].addrs),
        ledger(h, b, new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, new.slots[c].addrs),
        time_of(h, b) == old.last_now,
        tls(h, cfg, l, b) == tls_fold(cfg.chains, l.tp, old.slots[c].q.log),
        old.slots[c].q.tls.cfg == cfg.chains && old.slots[c].q.tls.tp == l.tp,
        apart_all(pkts(h, b)),
        forall|i: int| 0 <= i < pkts(h, b).len() && (#[trigger] pkts(h, b)[i]).counts ==> pkts(h, b)[i].eliciting,
        path_unmet(h, cfg, l, b, u->Datagram_from),
    ensures
        g == new_of(dg_at(h, cfg, l, old, u, new, c, b, n), old.slots[c].q.h3s.conn.paths.paths, new.slots[c].q.h3s.conn.paths.paths),
        split_facts(h, cfg, l, old, u, new, c, b, g),
        g.unit_runs(),
        g.begun(),
        g.opening() == b,
        queued(h, b, old.slots[c].q.h3s.conn.ld.now_state(), old.slots[c].addrs) ==> queued(h, b, g.r.at(g.c.steps.len() as int), g.m),
{
    let g = lemma_new_split(h, cfg, l, old, u, new, c, b, n);
    let (oc, nc) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    let (q, m0, from) = (g.ts[0].1, old.slots[c].addrs, u->Datagram_from);
    assert(chain_of(g.ts, g.ts[0].0, nc.ld, q, nc.paths.paths, g.log, g.n0, g.now, g.hs, g.path) && g.ts[0].0 == g.c && g.n0 <= g.log.len() && may_gap(oc.ld, g.c, oc.paths.paths, q, g.hs, g.path) && !oc.paths.paths.has(g.path) && q.has(g.path) && g.path < MAX_PATHS
        && new.slots[c].addrs == m0.insert(g.path, from) && (forall|x: PathId| #[trigger] oc.paths.paths.has(x) <==> m0.contains_key(x))
        && (forall|x: PathId| #[trigger] nc.paths.paths.has(x) <==> m0.insert(g.path, from).contains_key(x))) by {
        reveal(split_facts);
    }
    lemma_new_grew(g.ts, nc.ld, q, nc.paths.paths, g.log, g.n0, g.now, g.hs, g.path);
    lemma_new_cut(h, cfg, l, b, oc, nc, g.c, q, g.path, m0, from, g.hs);
    assert(g.c.now_state().clock <= old.last_now);
    lemma_new_runs(h, cfg, l, old, u, new, c, b, g);
    lemma_new_begun(h, cfg, l, old, u, new, c, b, g);
    g
}

/// The queue and what flies stay the acts' in a state with the same records and batches, each controller's epoch as before, and a
/// table with more paths.
#[verifier::spinoff_prover]
proof fn lemma_queued_over(h: Seq<Ev>, z: Seq<Act>, a: LdState, b: LdState, m0: Map<PathId, Addr>, m: Map<PathId, Addr>)
    requires
        a.fl.len() == 3,
        b.fl == a.fl,
        b.v.backlog == a.v.backlog,
        b.v.space_gen == a.v.space_gen,
        forall|p: PathId| #[trigger] a.v.cc.contains_key(p) ==> b.v.cc.contains_key(p) && b.v.cc[p].epoch == a.v.cc[p].epoch,
        forall|p: PathId| #[trigger] m0.contains_key(p) ==> m.contains_key(p) && m[p] == m0[p],
    ensures
        queued(h, z, a, m0) ==> queued(h, z, b, m),
{
    hide(too_old);
    if queued(h, z, a, m0) {
        assert forall|f: quic::api_spec::ld_fold::Fate| #[trigger] of_queue(h, z, a, m0, f) implies of_queue(h, z, b, m, f) by {
            assert(a.v.cc.contains_key(f.r.path));
        }
        assert(queue_told(z, b));
        assert(batches_in(b, m)) by {
            assert forall|i: int, j: int| 0 <= i < b.v.backlog.len() && 0 <= j < b.v.backlog[i].records.len() implies m.contains_key(#[trigger] b.v.backlog[i].records[j].path) by {
                assert(m0.contains_key(a.v.backlog[i].records[j].path));
            }
        }
    }
}

/// ... so through steps of no frame.
#[verifier::spinoff_prover]
proof fn lemma_queued_idle(h: Seq<Ev>, z: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> no_frames((#[trigger] r.steps[v]).act),
        queued(h, z, r.at(i), m),
    ensures
        queued(h, z, r.at(j), m),
    decreases j - i,
{
    if i < j {
        lemma_queued_idle(h, z, r, m, i, j - 1);
        let v = j - 1;
        let (a, act, b) = (r.at(v), r.steps[v].act, r.at(j));
        assert(no_frames(act));
        lemma_at(r, v);
        quic::api_spec::ld_after::lemma_three(r, v);
        if act is Path {
            lemma_queued_over(h, z, a, b, m, m);
        } else {
            assert(detects(a, act).len() == 0);
            assert forall|u: int| v <= u < j implies ack_act((#[trigger] r.steps[u]).act) && detects(r.at(u), r.steps[u].act).len() == 0 by {}
            lemma_ack_queue(h, z, r, m, v, j);
            lemma_run_silent(r, m, v, j);
            assert(z + run_acts(r, m, v, j) =~= z);
        }
    }
}

/// The tables of `split_facts`: the one at the split is the old one with the new path.
pub proof fn lemma_split_tables(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, g: Dg)
    requires
        split_facts(h, cfg, l, old, u, new, c, b, g),
    ensures
        ({
            let (p, q) = (old.slots[c].q.h3s.conn.paths.paths, g.state(g.n0 as int).1);
            let path = dg_path(old, u, new, c);
            &&& may_gap(old.slots[c].q.h3s.conn.ld, g.c, p, q, g.hs, path)
            &&& !p.has(path) && q.has(path)
            &&& forall|x: PathId| #[trigger] q.has(x) <==> p.has(x) || x == path
            &&& g.h == h && g.b == b && g.path == path && g.hs == old.slots[c].q.h3s.conn.hs.hs_path && g.n0 == old.slots[c].q.log.len()
            &&& g.m == old.slots[c].addrs.insert(path, u->Datagram_from)
        }),
{
    reveal(split_facts);
}

/// A unit that leaves the table no new path starts none in recovery: each has its controller there already (`held::rec_paths`).
#[verifier::spinoff_prover]
pub proof fn lemma_known_no_start(old: SpecConn, new: SpecConn)
    requires
        quic::api::conn::conn_inv(old),
        quic::api::conn::conn_inv(new),
        ld_ok(new.ld),
        new.ld.grew(old.ld),
        forall|x: PathId| #[trigger] new.paths.paths.has(x) ==> old.paths.paths.has(x),
    ensures
        no_path(old.ld, new.ld),
{
    let r = new.ld;
    assert forall|z: PathId| #[trigger] r.now_state().v.cc.contains_key(z) implies old.ld.now_state().v.cc.contains_key(z) by {
        let ids = new.paths.paths.ids();
        assert(slots(ids).contains(z)) by {
            reveal(quic::api::conn::conn_inv);
            reveal(quic::api_spec::held::rec_paths);
        }
        let k = choose|k: int| 0 <= k < slots(ids).len() && slots(ids)[k] == z;
        let x = ids[k];
        assert(z == path_slot(x));
        assert(new.paths.paths.has(x));
        assert(old.paths.paths.has(x));
        let was = old.paths.paths.ids();
        let n = choose|n: int| 0 <= n < was.len() && was[n] == x;
        assert(slots(was)[n] == z);
        assert(slots(was).contains(z));
        reveal(quic::api::conn::conn_inv);
        reveal(quic::api_spec::held::rec_paths);
    }
    lemma_no_start(old.ld, r);
}

}
