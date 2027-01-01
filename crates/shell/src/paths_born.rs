//! A connection's first unit leaves it `paths_carry::carried` (row mm-rec-paths, docs/areas/cl-recpaths.md): it numbers no packet, so
//! its recovery takes no ACK frame (RFC 9000 §13.1), has nothing in flight, and every path's window is the initial one (RFC 9002 B.2);
//! and its acts send nothing, declare no persistent congestion and open no packet with an ACK frame.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::order_done::{done, lemma_done_unsent};
use crate::exact::*;
use crate::home::lemma_mute_push;
use crate::home_ack::{lemma_flown_pkt, lemma_pkt_flown};
use crate::home_unit::acts_as;
use crate::home_rtt::{lemma_accept_says, lemma_born_acts, lemma_next_pathed, lemma_seen_at, lemma_cfg_upto, tps_as};
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::paths_carry::*;
use crate::paths_fated::*;
#[cfg(verus_keep_ghost)]
use crate::paths_home::same_cwnd;
use crate::paths_packet::*;
use crate::paths_run::*;
use crate::paths_win::win_all;
use crate::recs::{flights, recs_told};
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use crate::home_full::{goes_on, lemma_on_woven, puts_all, steps_all};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{cc_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::{lemma_before, lemma_frames_grew, lemma_idle_grew, lemma_step_at};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::{ld_frame, ld_frames, ld_idle, no_frames, of_kind};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::{did_one, ld_ack, ld_acked, lemma_heard_one_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_by, ld_init, ld_ok, ld_step};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::{ack_tp_in, entry_ran, lemma_ran_grew, log_ran};
use quictls::glue::TlsCall;

verus! {

// =====================================================================================================================
// Recovery, before any packet is numbered
// =====================================================================================================================

/// A step of a connection that has numbered no packet.
pub open spec fn still(act: LdAct) -> bool {
    act is Path || act is Burst || act is Discard || act is Reset
}

/// Every step of `r` is.
pub open spec fn all_still(r: LdRun) -> bool {
    forall|i: int| 0 <= i < r.steps.len() ==> still((#[trigger] r.steps[i]).act)
}

/// Nothing is numbered, named or in flight, and every path's window is the initial one.
pub open spec fn fresh(s: LdState) -> bool {
    &&& s.fl =~= seq![Seq::empty(), Seq::empty(), Seq::empty()]
    &&& s.la =~= seq![None::<u64>, None, None]
    &&& s.next =~= seq![0u64, 0, 0]
    &&& forall|q: PathId| #[trigger] s.v.cc.contains_key(q) ==> same_cwnd(cc_init(0), s.v.cc[q])
    &&& s.v.backlog.len() == 0
}

#[verifier::spinoff_prover]
proof fn lemma_fresh_step(a: LdState, act: LdAct, b: LdState)
    requires
        fresh(a),
        ld_step(a, act, b),
        still(act),
    ensures
        fresh(b),
{
    match act {
        LdAct::Path { q } => {
            assert(b.v.cc == a.v.cc.insert(q, cc_init(0)));
        },
        LdAct::Reset { q } => {
            assert forall|p: PathId| #[trigger] b.v.cc.contains_key(p) implies same_cwnd(cc_init(0), b.v.cc[p]) by {
                if p != q {
                    assert(a.v.cc.contains_key(p));
                }
            }
        },
        LdAct::Discard { k } => {
            assert(b.fl =~= a.fl);
            assert forall|p: PathId| #[trigger] b.v.cc.contains_key(p) implies same_cwnd(cc_init(0), b.v.cc[p]) by {
                assert(a.v.cc.contains_key(p));
            }
        },
        LdAct::Burst => {},
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_still_fresh(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        forall|v: int| 0 <= v < i ==> still((#[trigger] r.steps[v]).act),
    ensures
        fresh(r.at(i)),
    decreases i,
{
    if i > 0 {
        lemma_still_fresh(r, i - 1);
        lemma_step_at(r, i - 1);
        assert(still(r.steps[i - 1].act));
        lemma_fresh_step(r.at(i - 1), r.steps[i - 1].act, r.at(i));
    } else {
        assert(r.at(0) == ld_init(r.first));
    }
}

/// One step, after still ones.
#[verifier::spinoff_prover]
proof fn lemma_one_still(o: LdRun, n: LdRun, act: LdAct)
    requires
        did_one(o, n, act),
        all_still(o),
        still(act),
    ensures
        all_still(n),
{
    assert forall|i: int| 0 <= i < n.steps.len() implies still((#[trigger] n.steps[i]).act) by {
        if i < o.steps.len() {
            assert(n.steps[i] == o.steps[i]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_idle_still(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
        all_still(o),
    ensures
        all_still(n),
{
    reveal(ld_idle);
    assert forall|i: int| 0 <= i < n.steps.len() implies still((#[trigger] n.steps[i]).act) by {
        if i < o.steps.len() {
            assert(n.steps.take(o.steps.len() as int)[i] == n.steps[i]);
        } else {
            assert(no_frames(n.steps[i].act));
        }
    }
}

proof fn lemma_grew_self(a: LdRun)
    ensures
        a.grew(a),
{
    quic::api_spec::ld_run::lemma_grew_refl(a);
}

/// Such a connection names no packet (`largest < next`).
#[verifier::spinoff_prover]
proof fn lemma_no_named(a: LdRun, m: LdRun, k: PacketKind, largest: u64)
    requires
        did_one(a, m, LdAct::Named { k, largest }),
        ld_ok(a),
        all_still(a),
    ensures
        false,
{
    let i = a.steps.len() as int;
    assert(ld_ok(m));
    assert(m.steps == a.steps.push(m.steps.last()));
    lemma_step_at(m, i);
    assert(m.at(i) == a.at(i));
    lemma_still_fresh(a, i);
    assert(a.at(i).next[sp(k)] == 0);
}

/// A frame of such a connection is no ACK frame: it would name a packet (RFC 9000 §13.1).
#[verifier::spinoff_prover]
proof fn lemma_frame_still(a: LdRun, b: LdRun, x: (PacketKind, SpecFrame), now: u64, tp: quic::api::recovery::AckTp)
    requires
        ld_frame(a, b, x, now, tp),
        ld_ok(a),
        all_still(a),
    ensures
        all_still(b),
        b.grew(a),
        !(x.1 is Ack),
{
    match x.1 {
        SpecFrame::Ack(f) => {
            let t = quic::api_spec::ld_run::clamped(now, a.now_state().clock);
            assert(ld_ack(a, b, x.0, f, t, tp.mad));
            reveal(ld_ack);
            assert forall|m: LdRun, q: u64| #[trigger] ld_by(m, b, quic::api_spec::ld_run::LdCause::Ack { k: x.0, a: f, now: t, q, mad: tp.mad })
                && did_one(a, m, LdAct::Named { k: x.0, largest: f.largest }) implies false by {
                lemma_no_named(a, m, x.0, f.largest);
            }
            assert(false);
        },
        SpecFrame::PathResponse(_) => {
            if b != a {
                let q = choose|q: u64| #[trigger] did_one(a, b, LdAct::Reset { q });
                lemma_one_still(a, b, LdAct::Reset { q });
                lemma_heard_one_grew(a, b, LdAct::Reset { q });
            } else {
                lemma_grew_self(a);
            }
        },
        _ => {
            lemma_grew_self(a);
        },
    }
}

#[verifier::spinoff_prover]
proof fn lemma_frames_still(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: quic::api::recovery::AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
        ld_ok(n),
        all_still(o),
    ensures
        all_still(n),
        forall|j: int| 0 <= j < xs.len() ==> !((#[trigger] xs[j]).1 is Ack),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_idle_still(o, n);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_frames_grew(o, a, xs.drop_last(), now, tp);
        lemma_idle_grew(b, n);
        lemma_frame_grew(a, b, xs.last(), now, tp);
        quic::api_spec::ld_run::lemma_grew_trans(a, b, n);
        lemma_grew_self(a);
        lemma_before(a, a, n);
        lemma_frames_still(o, a, xs.drop_last(), now, tp);
        lemma_frame_still(a, b, xs.last(), now, tp);
        lemma_idle_still(b, n);
        assert forall|j: int| 0 <= j < xs.len() implies !((#[trigger] xs[j]).1 is Ack) by {
            if j < xs.len() - 1 {
                assert(xs.drop_last()[j] == xs[j]);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_frame_grew(a: LdRun, b: LdRun, x: (PacketKind, SpecFrame), now: u64, tp: quic::api::recovery::AckTp)
    requires
        ld_frame(a, b, x, now, tp),
    ensures
        b.grew(a),
{
    match x.1 {
        SpecFrame::Ack(f) => {
            let t = quic::api_spec::ld_run::clamped(now, a.now_state().clock);
            assert(ld_ack(a, b, x.0, f, t, tp.mad));
            reveal(ld_ack);
            assert forall|m: LdRun, q: u64| #[trigger] ld_by(m, b, quic::api_spec::ld_run::LdCause::Ack { k: x.0, a: f, now: t, q, mad: tp.mad })
                && did_one(a, m, LdAct::Named { k: x.0, largest: f.largest }) implies b.grew(a) by {
                lemma_heard_one_grew(a, m, LdAct::Named { k: x.0, largest: f.largest });
                reveal(ld_by);
                quic::api_spec::ld_run::lemma_grew_trans(a, m, b);
            }
        },
        SpecFrame::PathResponse(_) => {
            if b != a {
                let q = choose|q: u64| #[trigger] did_one(a, b, LdAct::Reset { q });
                lemma_heard_one_grew(a, b, LdAct::Reset { q });
            } else {
                lemma_grew_self(a);
            }
        },
        _ => {
            lemma_grew_self(a);
        },
    }
}

/// No packet of the log's entries from the `i`th on has an ACK frame.
pub open spec fn no_ack_from(log: Seq<TlsCall>, i: nat) -> bool {
    forall|k: int, j: int| i <= k < log.len() && log[k] is Got && 0 <= j < log[k]->Got_p.frames.len() ==> !((#[trigger] log[k]->Got_p.frames[j]) is Ack)
}

/// So the entries of a connection that began with no step keep it, and hold no ACK frame.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_log_still(o: LdRun, n: LdRun, log: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, log, i, now),
        ld_ok(n),
        o.steps.len() == 0,
    ensures
        all_still(n),
        no_ack_from(log, i),
    decreases log.len(),
{
    reveal_with_fuel(log_ran, 1);
    if log.len() <= i {
        assert(all_still(o));
        lemma_idle_still(o, n);
    } else {
        let z = log.drop_last();
        let e = log.last();
        let m = choose|m: LdRun| log_ran(o, m, z, i, now) && #[trigger] entry_ran(m, n, z, e, now);
        lemma_ran_grew(o, m, z, i, now);
        match e {
            TlsCall::Got { p, seen, .. } => {
                lemma_frames_grew(m, n, of_kind(p.kind, p.frames), now, ack_tp_in(z.take(seen as int)));
            },
            _ => {
                lemma_idle_grew(m, n);
            },
        }
        lemma_before(o, m, n);
        lemma_log_still(o, m, z, i, now);
        match e {
            TlsCall::Got { p, seen, .. } => {
                let xs = of_kind(p.kind, p.frames);
                lemma_frames_still(m, n, xs, now, ack_tp_in(z.take(seen as int)));
                assert forall|j: int| 0 <= j < p.frames.len() implies !((#[trigger] p.frames[j]) is Ack) by {
                    assert(xs[j] == (p.kind, p.frames[j]));
                }
            },
            _ => {
                lemma_idle_still(m, n);
            },
        }
        assert forall|k: int, j: int| i <= k < log.len() && log[k] is Got && 0 <= j < log[k]->Got_p.frames.len() implies !((#[trigger] log[k]->Got_p.frames[j]) is Ack) by {
            if k < log.len() - 1 {
                assert(z[k] == log[k]);
            } else {
                assert(log[k] == e);
            }
        }
    }
}

// =====================================================================================================================
// The acts
// =====================================================================================================================

/// An act that sends nothing, declares no persistent congestion, and opens no packet with an ACK frame.
pub open spec fn bare(y: Act) -> bool {
    &&& !(y is Sent) && !(y is Persist)
    &&& y matches Act::Opened { p, .. } ==> forall|j: int| 0 <= j < p.frames.len() ==> !((#[trigger] p.frames[j]) is Ack)
}

#[verifier::opaque]
pub open spec fn all_bare(a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> bare(#[trigger] a[i])
}

/// Such acts send no packet.
#[verifier::spinoff_prover]
proof fn lemma_bare_pkts(h: Seq<Ev>, a: Seq<Act>)
    requires
        all_bare(a),
    ensures
        pkts(h, a).len() == 0,
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_bare_drop(a);
        lemma_bare_pkts(h, a.drop_last());
        assert(pkts(h, a) =~= pkts(h, a.drop_last()));
    }
}

proof fn lemma_bare_drop(a: Seq<Act>)
    requires
        a.len() > 0,
        all_bare(a),
    ensures
        all_bare(a.drop_last()),
        bare(a.last()),
{
    reveal(all_bare);
    assert forall|i: int| 0 <= i < a.drop_last().len() implies bare(#[trigger] a.drop_last()[i]) by {
        assert(a.drop_last()[i] == a[i]);
    }
    assert(a[a.len() - 1] == a.last());
}

/// ... name none ...
#[verifier::spinoff_prover]
proof fn lemma_bare_named(h: Seq<Ev>, a: Seq<Act>, k: PacketKind)
    requires
        all_bare(a),
    ensures
        forall|i: int| 0 <= i < frames_in(h, a).len() ==> !((#[trigger] frames_in(h, a)[i]).f is Ack),
        top_named(frames_in(h, a), k) is None,
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_bare_drop(a);
        lemma_bare_named(h, a.drop_last(), k);
        let z = frames_in(h, a.drop_last());
        match a.last() {
            Act::Opened { at, p, .. } => {
                let ys = frs(p.kind, p.pn, time_of(h, a), ev_peer(h[at]), p.frames);
                lemma_frs_frames(p.kind, p.pn, time_of(h, a), ev_peer(h[at]), p.frames);
                assert(frames_in(h, a) =~= z + ys);
                assert forall|i: int| 0 <= i < ys.len() implies !((#[trigger] ys[i]).f is Ack) by {
                    assert(ys[i].f == p.frames[i]);
                }
                lemma_top_past(z, ys, k);
            },
            _ => {
                assert(frames_in(h, a) =~= z);
            },
        }
    }
}

proof fn lemma_frs_frames(k: PacketKind, pn: u64, now: u64, from: Addr, fs: Seq<SpecFrame>)
    ensures
        frs(k, pn, now, from, fs).len() == fs.len(),
        forall|i: int| 0 <= i < fs.len() ==> (#[trigger] frs(k, pn, now, from, fs)[i]).f == fs[i],
{
}

proof fn lemma_top_past(z: Seq<Fr>, ys: Seq<Fr>, k: PacketKind)
    requires
        forall|i: int| 0 <= i < ys.len() ==> !((#[trigger] ys[i]).f is Ack),
    ensures
        top_named(z + ys, k) == top_named(z, k),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(z + ys =~= z);
    } else {
        assert((z + ys).drop_last() =~= z + ys.drop_last());
        assert((z + ys).last() == ys[ys.len() - 1]);
        assert forall|i: int| 0 <= i < ys.drop_last().len() implies !((#[trigger] ys.drop_last()[i]).f is Ack) by {
            assert(ys.drop_last()[i] == ys[i]);
        }
        lemma_top_past(z, ys.drop_last(), k);
    }
}

/// ... and move no window.
#[verifier::spinoff_prover]
proof fn lemma_bare_cc(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    requires
        all_bare(a),
    ensures
        same_cwnd(cc(h, a, to), cc_init(0)),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_bare_drop(a);
        let p = a.drop_last();
        lemma_bare_cc(h, p, to);
        lemma_bare_pkts(h, p);
        if let Act::Counted { k, pn, .. } = a.last() {
            assert(find_pkt(pkts(h, p), k, pn) is None) by {
                assert(pkts(h, p) =~= Seq::<Pkt>::empty());
                reveal_with_fuel(find_pkt, 1);
            }
        }
    }
}

/// The acts of the log's entries from the `n`th on.
#[verifier::spinoff_prover]
proof fn lemma_log_bare(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= n <= k <= log.len(),
        no_ack_from(log, n as nat),
    ensures
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() ==> bare(#[trigger] log_acts(log, n, k, at, r, m)[v]),
    decreases k,
{
    if k > n {
        lemma_log_bare(log, n, k - 1, at, r, m);
        let (xs, ys) = (log_acts(log, n, k - 1, at, r, m), log_acts(log, n, k, at, r, m));
        assert forall|v: int| 0 <= v < ys.len() implies bare(#[trigger] ys[v]) by {
            if v < xs.len() {
                assert(ys[v] == xs[v]);
            } else {
                let e = log[k - 1];
                let y = crate::heard_step::act_of(e, at, r, seen_acts(log, n, e, m));
                assert(ys[v] == y);
                if let TlsCall::Got { p, .. } = e {
                    assert forall|j: int| 0 <= j < p.frames.len() implies !((#[trigger] p.frames[j]) is Ack) by {
                        assert(!(log[k - 1]->Got_p.frames[j] is Ack));
                    }
                }
            }
        }
    }
}

/// The weave of bare acts with the steps of a connection that has numbered nothing is bare.
#[verifier::spinoff_prover]
proof fn lemma_woven_bare(r: LdRun, m: Map<PathId, Addr>, tx: bool, xs: Seq<Act>)
    requires
        all_still(r),
        forall|v: int| 0 <= v < xs.len() ==> bare(#[trigger] xs[v]),
    ensures
        all_bare(woven(r, m, tx, 0, Seq::empty(), xs)),
{
    let q = |y: Act| bare(y);
    assert(steps_all(r, m, 0, q)) by {
        reveal(steps_all);
        assert forall|v: int, y: Act| 0 <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m).contains(y) implies q(y) by {
            assert(still(r.steps[v].act));
            assert(step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m) =~= Seq::<Act>::empty());
        }
    }
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
        assert forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !crate::strip::is_rec(xs[i]) implies q(#[trigger] moved(a, xs[i])) by {
            assert(bare(xs[i]));
        }
    }
    lemma_on_woven(r, m, tx, 0, Seq::empty(), xs, q);
    let a = woven(r, m, tx, 0, Seq::empty(), xs);
    reveal(goes_on);
    reveal(all_bare);
    assert forall|i: int| 0 <= i < a.len() implies bare(#[trigger] a[i]) by {
        assert(q(a[i]));
    }
}

// =====================================================================================================================
// The view after the first unit
// =====================================================================================================================

/// Bare acts and a fresh state are `view_all` of one another, but for the round trips.
#[verifier::spinoff_prover]
proof fn lemma_bare_view(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>)
    requires
        all_bare(a),
        fresh(s),
        rtt_all(h, cfg, l, a, s, m),
    ensures
        view_all(h, cfg, l, a, s, m),
{
    assert(win_all(h, a, s, m)) by {
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.cc.contains_key(p) && same_cwnd(cc(h, a, m[p]), s.v.cc[p]) by {
            lemma_bare_cc(h, a, m[p]);
        }
    }
    assert forall|k: PacketKind| s.v.space_gen[#[trigger] sp(k)] == 0 implies space_tab(h, a, k, s, m) by {
        lemma_bare_named(h, a, k);
        lemma_bare_pkts(h, a);
        assert(s.la[sp(k)] is None);
        assert(s.fl[sp(k)].len() == 0);
        reveal(space_tab);
    }
}

/// The slot `c` at view `k`: its addresses apart, its recovery `fresh`, its life's acts `bare`.
#[verifier::opaque]
pub open spec fn born_view(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    &&& crate::slot_paths::addrs_apart(run[k].slots[c].addrs)
    &&& fresh(run[k].slots[c].q.h3s.conn.ld.now_state())
    &&& all_bare(whole_of(run, units, k)[j])
}

/// A connection's first unit: its recovery and its life's acts.
#[verifier::spinoff_prover]
proof fn lemma_first_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
    ensures
        born_view(run, units, i + 1, c),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w2.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(unit_ok(old, u, new) && new.slots.contains_key(c) && !old.slots.contains_key(c) && j >= w.ls.len()) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
        assert(!old.slots.dom().contains(c));
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    let q = new.slots[c].q;
    let (r, m) = (q.h3s.conn.ld, new.slots[c].addrs);
    let ss = lemma_born_acts(old, u, new, w, w2, c);
    let o = lemma_accept_says(old, u, new, c);
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    lemma_log_still(o, r, q.log, 1, u->Datagram_now);
    lemma_still_fresh(r, r.steps.len() as int);
    let ys = log_acts(q.log, 1, q.log.len() as int, old.hist.len() as int, draw_ix(old.hist), 0);
    assert(1 <= q.log.len()) by {
        crate::home_lasting::lemma_born_len(q.log, u->Datagram_d, u->Datagram_rnd.tls);
    }
    lemma_log_bare(q.log, 1, q.log.len() as int, old.hist.len() as int, draw_ix(old.hist), 0);
    let xs = w2.ls[j].acts.skip(0);
    assert(xs =~= ys + ss);
    assert forall|v: int| 0 <= v < xs.len() implies bare(#[trigger] xs[v]) by {
        if v < ys.len() {
            assert(xs[v] == ys[v]);
        } else {
            assert(xs[v] == ss[v - ys.len()]);
            assert(crate::h3_told::is_said(ss[v - ys.len()]));
        }
    }
    assert(!crate::pathed::on_road(old, new, c));
    assert(whole_of(run, units, i + 1)[j] == woven(r, m, u is Transmit, 0, Seq::empty(), xs));
    lemma_woven_bare(r, m, u is Transmit, xs);
    lemma_first_apart(h, cfg, run, units, i + 1, c);
    reveal(born_view);
}

/// The slot's addresses are apart, at every view.
#[verifier::spinoff_prover]
proof fn lemma_first_apart(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
    ensures
        crate::slot_paths::addrs_apart(run[k].slots[c].addrs),
{
    hide(server_ok_run);
    assert(crate::theorem::run_ok(h, cfg, run, units) && run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k);
    reveal(crate::slot_paths::slots_on_paths);
    assert(run[k].slots.dom().contains(c));
}

/// The round trips and a bare view, of the slot after the first unit.
#[verifier::spinoff_prover]
proof fn lemma_born_make(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        rtt_view(h, cfg, ls, run, units, k, c),
        born_view(run, units, k, c),
    ensures
        carried(h, cfg, ls, run, units, k, c),
{
    let j = led_of(run, units, k).0.who[c];
    let (a, s, m) = (whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state(), run[k].slots[c].addrs);
    assert(rtt_told(h, cfg, ls[j], a, s, m)) by {
        reveal(rtt_view);
    }
    assert(crate::slot_paths::addrs_apart(m)) by {
        reveal(born_view);
    }
    assert(rtt_all(h, cfg, ls[j], a, s, m)) by {
        reveal(rtt_told);
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == rtt(h, cfg, ls[j], a, m[p]) by {
            assert(p < 16u64);
            assert(p % 16u64 == p) by (bit_vector)
                requires
                    p < 16u64,
            ;
            assert(path_slot(p) == p);
        }
    }
    assert(fresh(s) && all_bare(a)) by {
        reveal(born_view);
    }
    lemma_bare_view(h, cfg, ls[j], a, s, m);
    reveal(carried);
}

/// A connection's first unit leaves no record waiting for the controller.
#[verifier::spinoff_prover]
pub proof fn lemma_born_idle(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
    ensures
        run[i + 1].slots[c].q.h3s.conn.ld.now_state().v.backlog.len() == 0,
{
    hide(server_ok_run);
    lemma_first_unit(h, cfg, run, units, i, c);
    reveal(born_view);
}

/// A connection's first unit leaves nothing decided undone: it sends nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_born_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
    ensures
        done(h, cfg, l, whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]]),
{
    hide(server_ok_run);
    lemma_first_unit(h, cfg, run, units, i, c);
    let a = whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]];
    assert(all_bare(a)) by {
        reveal(born_view);
    }
    assert forall|v: int| 0 <= v < a.len() implies !((#[trigger] a[v]) is Sent) by {
        reveal(all_bare);
        assert(bare(a[v]));
    }
    lemma_done_unsent(h, cfg, l, a);
}

/// A connection's first unit leaves it `carried`.
#[verifier::spinoff_prover]
pub proof fn lemma_born_carried_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        !led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
    ensures
        carried(h, cfg, ls, run, units, i + 1, c),
{
    hide(server_ok_run);
    lemma_first_unit(h, cfg, run, units, i, c);
    lemma_kept_born(h, cfg, ls, run, units, i, c);
    lemma_born_make(h, cfg, ls, run, units, i + 1, c);
}

} // verus!
