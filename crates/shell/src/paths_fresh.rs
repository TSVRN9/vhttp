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

}
