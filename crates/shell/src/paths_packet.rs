//! One packet of a datagram, of a connection that may have several paths, from the facts before it to the facts after it (row
//! mm-rec-paths, docs/areas/cl-recpaths.md). Between two packets every path has the acts' round trip, and every space still in use has
//! in flight what the acts have not decided (`view_all`). The packet's steps before and after its frames keep that (`lemma_all_idle`),
//! and so do its frames (`lemma_all_packet`): in the packet's space by the walk (`paths_walk`), in the others since no step of them
//! touches what is in flight there.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::{agrees, all_judged, decided, lemma_idle_acts, sent_by};
use crate::fated::{lemma_find, tp_is};
use crate::home_ack::{apart_all, lemma_pkt_flown};
use crate::judged_run::lemma_judged_add;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::paths_home::same_cwnd;
use crate::paths_fated::*;
use crate::paths_view::*;
use crate::paths_walk::*;
use crate::paths_win::*;
#[cfg(verus_keep_ghost)]
use crate::order_done::{done, lemma_done_packet};
use crate::ruling::{lemma_fate_none, lemma_fated_rec, over};
use crate::strip::is_rec;
use crate::paths_walk::no_path;
use crate::recs::{flights, recorded, tied};
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rec_step_validated, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{holds, lemma_sents_grow, sent_in};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::{ld_frame, ld_idle, lemma_idle_refl, ld_frames};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::{did_one, ld_acked, ld_on, lemma_heard_one_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{lemma_frames_led, no_answer, rx_step};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::lemma_rest_range;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, ld_step, lemma_grew_refl, lemma_grew_trans, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::carries;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// `x` is decided by none of the acts `a`.
pub open spec fn undecided(a: Seq<Act>) -> spec_fn(Pkt) -> bool {
    |x: Pkt| !decided(a, x.k, x.pn)
}

/// Space `k` of recovery's state `s` is the acts': the largest number named, and in flight what none of them decided.
#[verifier::opaque]
pub open spec fn space_tab(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, s: LdState, m: Map<PathId, Addr>) -> bool {
    &&& s.la[sp(k)] == top_named(frames_in(h, a), k)
    &&& aloft_tab(h, a, k, s, m, undecided(a))
}

/// Every path of the table has the acts' round trip.
pub open spec fn rtt_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>) -> bool {
    forall|p: PathId| #[trigger] m.contains_key(p) ==> s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == rtt(h, cfg, l, a, m[p])
}

/// What recovery's state says of the acts between two packets, in every space whose keys it has.
pub open spec fn view_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>) -> bool {
    &&& rtt_all(h, cfg, l, a, s, m)
    &&& win_all(h, a, s, m)
    &&& forall|k: PacketKind| s.v.space_gen[#[trigger] sp(k)] == 0 ==> space_tab(h, a, k, s, m)
}

/// ... gives `paths_view::view_tab` of a space that recovery still uses.
pub proof fn lemma_all_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, s: LdState, m: Map<PathId, Addr>)
    requires
        view_all(h, cfg, l, a, s, m),
        s.v.space_gen[sp(k)] == 0,
    ensures
        view_tab(h, cfg, l, a, k, s, m),
{
    assert(s.la[sp(k)] == top_named(frames_in(h, a), k) && aloft_tab(h, a, k, s, m, undecided(a))) by {
        reveal(space_tab);
    }
    let was = |x: Pkt| !decided(a, x.k, x.pn);
    let xs = pkts(h, a);
    assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts implies was(xs[i]) == aloft_at(s.fl[sp(k)], xs[i], m) by {
        assert(undecided(a)(xs[i]) == aloft_at(s.fl[sp(k)], xs[i], m));
    }
    assert(aloft_tab(h, a, k, s, m, was));
}

/// The steps of no frame, and of no new path, keep it.
#[verifier::spinoff_prover]
pub proof fn lemma_all_idle(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: LdRun, n: LdRun, m: Map<PathId, Addr>)
    requires
        view_all(h, cfg, l, a, o.now_state(), m),
        ld_ok(n),
        ld_idle(o, n),
        no_path(o, n),
    ensures
        view_all(h, cfg, l, a, n.now_state(), m),
        n.now_state().clock == o.now_state().clock,
{
    let (s, t) = (o.now_state(), n.now_state());
    let (i, j) = (o.steps.len() as int, n.steps.len() as int);
    lemma_idle_one_path(o, n);
    assert(i <= j && n.at(i) == s && n.at(j) == t) by {
        reveal(ld_idle);
        lemma_idle_grew(o, n);
        lemma_grew_refl(o);
        lemma_before(o, o, n);
    }
    lemma_still(o, n, PacketKind::OneRtt, j);
    assert(t.v.rtt == s.v.rtt && t.v.cc.dom() == s.v.cc.dom());
    assert(win_all(h, a, t, m)) by {
        lemma_idle_win(o, n);
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies t.v.cc.contains_key(p) && same_cwnd(cc(h, a, m[p]), t.v.cc[p]) by {
            assert(s.v.cc.contains_key(p));
        }
    }
    assert(rtt_all(h, cfg, l, a, t, m)) by {
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies t.v.rtt.contains_key(p) && t.v.cc.contains_key(p) && t.v.rtt[p] == rtt(h, cfg, l, a, m[p]) by {
            assert(s.v.cc.dom().contains(p));
        }
    }
    assert forall|k: PacketKind| t.v.space_gen[#[trigger] sp(k)] == 0 implies space_tab(h, a, k, t, m) by {
        lemma_still(o, n, k, j);
        lemma_rest_range(n, i, j, k);
        assert(s.v.space_gen[sp(k)] == 0);
        lemma_space_same(h, a, k, s, t, m);
    }
}

/// A space whose records and epochs stay is the acts' still.
proof fn lemma_space_same(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, s: LdState, t: LdState, m: Map<PathId, Addr>)
    requires
        space_tab(h, a, k, s, m),
        t.la[sp(k)] == s.la[sp(k)],
        t.fl[sp(k)] == s.fl[sp(k)],
        t.clock == s.clock,
        forall|p: PathId| #[trigger] s.v.cc.contains_key(p) ==> t.v.cc.contains_key(p) && t.v.cc[p].epoch == s.v.cc[p].epoch,
    ensures
        space_tab(h, a, k, t, m),
{
    reveal(space_tab);
    assert forall|y: int| 0 <= y < t.fl[sp(k)].len() implies #[trigger] of_tab(h, a, k, t, m, y) by {
        assert(of_tab(h, a, k, s, m, y));
        reveal(of_tab);
        assert(s.v.cc.contains_key(s.fl[sp(k)][y].path));
    }
    assert(aloft_tab(h, a, k, t, m, undecided(a)));
}

// =====================================================================================================================
// The packet's space
// =====================================================================================================================

/// Where recovery's acts and records agree (`decided::agrees`), a tracked packet is in flight iff no act decided it: so what the
/// records say is in flight, `open`, is what the acts `c` leave undecided. Every packet that the life sent is among the records'
/// (`recs::tied`), and no two of a space have one number.
#[verifier::spinoff_prover]
pub proof fn lemma_tab_decided(h: Seq<Ev>, c: Seq<Act>, q: Seq<Act>, k: PacketKind, r: LdRun, j: int, m: Map<PathId, Addr>, open: spec_fn(Pkt) -> bool)
    requires
        ld_ok(r),
        0 <= j <= r.steps.len(),
        agrees(c, r, j),
        tied(sents(r.steps), flights(h, q), m),
        sents(r.steps.take(j)) == sents(r.steps),
        apart_all(pkts(h, q)),
        r.at(j).v.space_gen[sp(k)] == 0,
        aloft_tab(h, q, k, r.at(j), m, open),
    ensures
        forall|i: int| 0 <= i < pkts(h, q).len() && (#[trigger] pkts(h, q)[i]).k == k && pkts(h, q)[i].counts ==> !decided(c, k, pkts(h, q)[i].pn) == open(pkts(h, q)[i]),
{
    let (xs, s) = (pkts(h, q), r.at(j));
    let fl = s.fl[sp(k)];
    assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts implies !decided(c, k, xs[i].pn) == open(xs[i]) by {
        let x = xs[i];
        assert(open(x) == aloft_at(fl, x, m));
        if aloft_at(fl, x, m) {
            let y = choose|y: int| 0 <= y < fl.len() && rec_at(#[trigger] fl[y], x, m);
            assert(fl[y].pn == x.pn);
            assert(holds(fl, x.pn));
            reveal(agrees);
        } else {
            let n = lemma_pkt_flown(h, q, i);
            assert(sents(r.steps)[n].0 == k && sents(r.steps)[n].1.pn == x.pn) by {
                reveal(tied);
                assert(recorded(sents(r.steps)[n], flights(h, q)[n], m));
            }
            assert(sent_in(r, j, k, x.pn)) by {
                reveal(tied);
                assert(sents(r.steps.take(j))[n] == sents(r.steps)[n]);
            }
            assert(decided(c, k, x.pn) || holds(fl, x.pn)) by {
                reveal(agrees);
                reveal(crate::decided::all_there);
            }
            if holds(fl, x.pn) {
                let y = choose|y: int| 0 <= y < fl.len() && (#[trigger] fl[y]).pn == x.pn;
                assert(of_tab(h, q, k, s, m, y));
                reveal(of_tab);
                let i2 = choose|i2: int| 0 <= i2 < xs.len() && (#[trigger] xs[i2]).k == k && xs[i2].counts && rec_at(fl[y], xs[i2], m)
                    && (fl[y].epoch == s.v.cc[fl[y].path].epoch) == !too_old(h, q, xs[i2]);
                assert(i2 == i);
                assert(rec_at(fl[y], x, m));
            }
        }
    }
}

// =====================================================================================================================
// The other spaces
// =====================================================================================================================

/// From `s0` to `s`, over the first `n` frames of the packet: space `k`'s records stay, and each path of the table starts a new epoch
/// iff the frames confirmed its address (RFC 9000 §9.4).
pub open spec fn rest(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, s0: LdState, s: LdState, m: Map<PathId, Addr>, k: PacketKind) -> bool {
    &&& s.la[sp(k)] == s0.la[sp(k)]
    &&& s.fl[sp(k)] == s0.fl[sp(k)]
    &&& s.clock == s0.clock
    &&& forall|p: PathId| #[trigger] m.contains_key(p) ==> s0.v.cc.contains_key(p) && s.v.cc.contains_key(p) && s0.v.cc[p].epoch <= s.v.cc[p].epoch
        && (s.v.cc[p].epoch == s0.v.cc[p].epoch) == !confirms(h, q.push(cut_to(o, n)), m[p])
}

/// Steps of no frame, after `rest`.
#[verifier::spinoff_prover]
proof fn lemma_rest_idle(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, s0: LdState, a: LdRun, b: LdRun, m: Map<PathId, Addr>, k: PacketKind)
    requires
        rest(h, q, o, n, s0, a.now_state(), m, k),
        ld_ok(b),
        ld_idle(a, b),
        no_path(a, b),
        k is OneRtt || b.now_state().v.space_gen[sp(k)] == 0,
    ensures
        rest(h, q, o, n, s0, b.now_state(), m, k),
{
    let (s, t) = (a.now_state(), b.now_state());
    let j = b.steps.len() as int;
    lemma_idle_one_path(a, b);
    assert(a.steps.len() <= b.steps.len() && b.at(j) == t) by {
        reveal(ld_idle);
    }
    lemma_still(a, b, k, j);
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies s0.v.cc.contains_key(p) && t.v.cc.contains_key(p) && s0.v.cc[p].epoch <= t.v.cc[p].epoch
        && (t.v.cc[p].epoch == s0.v.cc[p].epoch) == !confirms(h, q.push(cut_to(o, n)), m[p]) by {
        assert(s.v.cc.contains_key(p));
        assert(t.v.cc.dom().contains(p));
    }
}

/// One frame of a packet of another space.
#[verifier::spinoff_prover]
proof fn lemma_rest_frame(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, s0: LdState, a: LdRun, b: LdRun, m: Map<PathId, Addr>, k: PacketKind, w: PathId, at: u64, tp: AckTp)
    requires
        o is Opened,
        0 <= n < o->Opened_p.frames.len(),
        k != o->Opened_p.kind,
        rest(h, q, o, n, s0, a.now_state(), m, k),
        ld_ok(a) && ld_ok(b),
        ld_on(a, b, w),
        ld_frame(a, b, (o->Opened_p.kind, o->Opened_p.frames[n]), at, tp),
        reset_told(h, q, o, n, m, a, b),
    ensures
        rest(h, q, o, n + 1, s0, b.now_state(), m, k),
{
    hide(ld_acked);
    let (s, t, k0) = (a.now_state(), b.now_state(), o->Opened_p.kind);
    let (c, c2) = (q.push(cut_to(o, n)), q.push(cut_to(o, n + 1)));
    let f = o->Opened_p.frames[n];
    if let SpecFrame::Ack(x) = f {
        assert(ld_acked(a, b, k0, x, at, tp));
        let now = clamped(at, a.now_state().clock);
        assert(quic::api_spec::ld_heard::ld_ack(a, b, k0, x, now, tp.mad) && quic::api_spec::ld_heard::ld_ran(a, b, k0, x, now, tp)) by {
            reveal(ld_acked);
        }
        lemma_told_on(a, b, k0, x, now, tp, w);
        assert(t.la[sp(k)] == s.la[sp(k)] && t.fl[sp(k)] == s.fl[sp(k)] && t.clock == s.clock && t.v.cc == s.v.cc) by {
            reveal(ack_told);
            lemma_three(a, a.steps.len() as int);
            assert(a.at(a.steps.len() as int) == s);
        }
        lemma_confirms_still(h, q, o, n, m);
    } else if f is PathResponse && !(b == a && same_confirms(h, q, o, n, m)) {
        let p = choose|p: PathId| #[trigger] m.contains_key(p) && resets_at(h, q, o, n, m, a, b, p);
        lemma_heard_one_grew(a, b, LdAct::Reset { q: p });
        let z = a.steps.len() as int;
        lemma_grew_refl(a);
        lemma_before(a, a, b);
        lemma_step_at(b, z);
        assert(b.steps[z].act == LdAct::Reset { q: p } && b.at(z + 1) == t && b.at(z) == s);
        assert(ld_step(s, LdAct::Reset { q: p }, t));
        assert(rec_step_validated(s.v, t.v, p) && t.fl == s.fl && t.la == s.la && t.clock == s.clock);
        assert forall|p2: PathId| #[trigger] m.contains_key(p2) implies s0.v.cc.contains_key(p2) && t.v.cc.contains_key(p2) && s0.v.cc[p2].epoch <= t.v.cc[p2].epoch
            && (t.v.cc[p2].epoch == s0.v.cc[p2].epoch) == !confirms(h, c2, m[p2]) by {
            assert(s.v.cc.contains_key(p2));
            if p2 == p {
                assert(t.v.cc[p].epoch == s.v.cc[p].epoch + 1);
            } else {
                assert(t.v.cc[p2] == s.v.cc[p2]);
            }
        }
    } else {
        assert(b == a);
        if !(f is PathResponse) {
            lemma_confirms_still(h, q, o, n, m);
        }
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies confirms(h, c2, m[p]) == confirms(h, c, m[p]) by {}
    }
}

/// The first `n` frames of a packet of another space than `k`, and the steps of no frame around them.
#[verifier::spinoff_prover]
pub proof fn lemma_rest_upto(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, r: LdRun, e: LdRun, m: Map<PathId, Addr>, k: PacketKind, w: PathId, at: u64, tp: AckTp)
    requires
        o is Opened,
        k != o->Opened_p.kind,
        0 <= n <= o->Opened_p.frames.len(),
        forall|p: PathId| #[trigger] m.contains_key(p) ==> r.now_state().v.cc.contains_key(p),
        ld_ok(r) && ld_ok(e),
        e.grew(r),
        no_path(r, e),
        ld_on(r, e, w),
        frames_told(h, q, o, m, r, e, n, at, tp),
        k is OneRtt || e.now_state().v.space_gen[sp(k)] == 0,
    ensures
        rest(h, q, o, n, r.now_state(), e.now_state(), m, k),
    decreases n,
{
    hide(ld_frame);
    hide(reset_told);
    hide(rest);
    let (k0, fs) = (o->Opened_p.kind, o->Opened_p.frames);
    reveal_with_fuel(frames_told, 1);
    if n == 0 {
        assert(rest(h, q, o, 0, r.now_state(), r.now_state(), m, k)) by {
            assert forall|p: PathId| #[trigger] m.contains_key(p) implies !confirms(h, q.push(cut_to(o, 0)), m[p]) by {
                lemma_confirms_start(h, q, o, m[p]);
            }
            reveal(rest);
        }
        lemma_rest_idle(h, q, o, 0, r.now_state(), r, e, m, k);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| frames_told(h, q, o, m, r, a, n - 1, at, tp) && #[trigger] ld_frame(a, b, (k0, fs[n - 1]), at, tp)
            && reset_told(h, q, o, n - 1, m, a, b) && ld_idle(b, e);
        lemma_told_grew(h, q, o, m, r, a, n - 1, at, tp);
        lemma_frame_grew(a, b, (k0, fs[n - 1]), at, tp);
        lemma_idle_grew(b, e);
        lemma_grew_trans(a, b, e);
        lemma_grew_trans(r, a, b);
        lemma_grew_refl(a);
        lemma_grew_refl(b);
        lemma_before(r, a, e);
        lemma_before(a, b, e);
        lemma_part(r, a, b, e, w);
        lemma_part_tail(r, b, e);
        assert(k is OneRtt || a.now_state().v.space_gen[sp(k)] == 0) by {
            let i = a.steps.len() as int;
            lemma_before(a, a, e);
            assert(e.at(e.steps.len() as int) == e.now_state());
            lemma_rest_range(e, i, e.steps.len() as int, k);
        }
        assert(k is OneRtt || b.now_state().v.space_gen[sp(k)] == 0) by {
            let i = b.steps.len() as int;
            lemma_before(b, b, e);
            assert(e.at(e.steps.len() as int) == e.now_state());
            lemma_rest_range(e, i, e.steps.len() as int, k);
        }
        lemma_rest_upto(h, q, o, n - 1, r, a, m, k, w, at, tp);
        lemma_rest_frame(h, q, o, n - 1, r.now_state(), a, b, m, k, w, at, tp);
        lemma_rest_idle(h, q, o, n, r.now_state(), b, e, m, k);
    }
}

/// The end of a history that starts no path starts none.
proof fn lemma_part_tail(r: LdRun, b: LdRun, e: LdRun)
    requires
        b.grew(r) && e.grew(b),
        no_path(r, e),
    ensures
        no_path(b, e),
{
    assert(r.steps.len() <= b.steps.len()) by {
        reveal(LdRun::grew);
    }
}

// =====================================================================================================================
// The packet
// =====================================================================================================================

/// A step that neither runs the backlog, nor fires the PTO, nor evicts: its acts only acknowledge and lose.
pub open spec fn plain_step(act: LdAct) -> bool {
    !(act is Pump || act is Pto || act is Evicted)
}

pub open spec fn plain_from(e: LdRun, i: int) -> bool {
    forall|v: int| i <= v < e.steps.len() ==> plain_step((#[trigger] e.steps[v]).act)
}

/// Steps of no frame after plain ones are plain.
proof fn lemma_plain_idle(r: LdRun, b: LdRun, n: LdRun)
    requires
        b.grew(r),
        plain_from(b, r.steps.len() as int),
        ld_idle(b, n),
    ensures
        plain_from(n, r.steps.len() as int),
{
    reveal(ld_idle);
    assert forall|v: int| r.steps.len() <= v < n.steps.len() implies plain_step((#[trigger] n.steps[v]).act) by {
        if v < b.steps.len() {
            assert(n.steps.take(b.steps.len() as int)[v] == n.steps[v]);
        } else {
            assert(quic::api_spec::ld_frames::no_frames(n.steps[v].act));
        }
    }
}

/// One ACK frame's steps are plain.
#[verifier::spinoff_prover]
proof fn lemma_plain_ack(a: LdRun, b: LdRun, x: (PacketKind, SpecFrame), at: u64, tp: AckTp)
    requires
        x.1 is Ack,
        ld_frame(a, b, x, at, tp),
    ensures
        b.grew(a),
        plain_from(b, a.steps.len() as int),
{
    let xs = seq![x];
    lemma_idle_refl(a);
    lemma_idle_refl(b);
    assert(ld_frames(a, b, xs, at, tp)) by {
        reveal_with_fuel(ld_frames, 2);
        assert(xs.drop_last() =~= Seq::<(PacketKind, SpecFrame)>::empty());
        assert(xs.last() == x);
    }
    assert(no_answer(xs));
    lemma_frames_led(a, b, xs, at, tp);
    assert forall|v: int| a.steps.len() <= v < b.steps.len() implies plain_step((#[trigger] b.steps[v]).act) by {
        assert(rx_step(b.steps[v].act));
    }
}

/// The frames of a packet take plain steps.
#[verifier::spinoff_prover]
pub proof fn lemma_told_plain(h: Seq<Ev>, q: Seq<Act>, o: Act, m: Map<PathId, Addr>, r: LdRun, e: LdRun, n: int, at: u64, tp: AckTp)
    requires
        frames_told(h, q, o, m, r, e, n, at, tp),
    ensures
        e.grew(r),
        plain_from(e, r.steps.len() as int),
    decreases n,
{
    hide(ld_frame);
    lemma_told_grew(h, q, o, m, r, e, n, at, tp);
    reveal_with_fuel(frames_told, 1);
    if n <= 0 {
        lemma_grew_refl(r);
        lemma_plain_idle(r, r, e);
    } else {
        let x = (o->Opened_p.kind, o->Opened_p.frames[n - 1]);
        let (a, b) = choose|a: LdRun, b: LdRun| frames_told(h, q, o, m, r, a, n - 1, at, tp) && #[trigger] ld_frame(a, b, x, at, tp)
            && reset_told(h, q, o, n - 1, m, a, b) && ld_idle(b, e);
        lemma_told_plain(h, q, o, m, r, a, n - 1, at, tp);
        lemma_frame_grew(a, b, x, at, tp);
        assert(plain_from(b, r.steps.len() as int)) by {
            assert(b.steps.len() >= a.steps.len() && b.steps.take(a.steps.len() as int) =~= a.steps) by {
                reveal(LdRun::grew);
            }
            assert(plain_from(b, a.steps.len() as int)) by {
                if x.1 is Ack {
                    lemma_plain_ack(a, b, x, at, tp);
                } else {
                    assert(b == a || exists|p: u64| #[trigger] did_one(a, b, LdAct::Reset { q: p })) by {
                        reveal(ld_frame);
                    }
                }
            }
            assert forall|v: int| r.steps.len() <= v < b.steps.len() implies plain_step((#[trigger] b.steps[v]).act) by {
                if v < a.steps.len() {
                    assert(b.steps.take(a.steps.len() as int)[v] == b.steps[v]);
                }
            }
        }
        lemma_grew_trans(r, a, b);
        lemma_plain_idle(r, b, e);
    }
}

/// Plain steps' acts only acknowledge and lose.
pub proof fn lemma_plain_acts(r: LdRun, m: Map<PathId, Addr>, i: int, j: int)
    requires
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> plain_step((#[trigger] r.steps[v]).act),
    ensures
        forall|v: int| 0 <= v < run_acts(r, m, i, j).len() ==> decides(#[trigger] run_acts(r, m, i, j)[v]),
    decreases j - i,
{
    if i < j {
        lemma_plain_acts(r, m, i, j - 1);
        let (xs, ys) = (run_acts(r, m, i, j - 1), step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, m));
        assert(plain_step(r.steps[j - 1].act));
        assert forall|v: int| 0 <= v < run_acts(r, m, i, j).len() implies decides(#[trigger] run_acts(r, m, i, j)[v]) by {
            if v < xs.len() {
                assert(run_acts(r, m, i, j)[v] == xs[v]);
            } else {
                assert(run_acts(r, m, i, j)[v] == ys[v - xs.len()]);
            }
        }
    }
}

/// The history `r` of a connection's recovery, where the acts `a` stand at its step `i`: the records are the life's packets, all of
/// them sent by then, and what the acts decided is what they say (`decided::agrees`).
pub open spec fn ledger(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>) -> bool {
    &&& ld_ok(r)
    &&& 0 <= i <= r.steps.len()
    &&& agrees(a, r, i)
    &&& all_judged(h, a)
    &&& tied(sents(r.steps), flights(h, a), m)
    &&& sents(r.steps.take(i)) == sents(r.steps)
}

/// The acts of the packet and of its steps after it keep the ledger, and send nothing.
#[verifier::spinoff_prover]
proof fn lemma_ledger_packet(h: Seq<Ev>, a: Seq<Act>, o: Act, r: LdRun, i: int, j: int, m: Map<PathId, Addr>)
    requires
        ledger(h, a, r, i, m),
        o is Opened,
        a.len() >= 0,
        i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> plain_step((#[trigger] r.steps[v]).act),
    ensures
        ({
            let ys = run_acts(r, m, i, j);
            let c = a.push(o) + ys;
            &&& ledger(h, c, r, j, m)
            &&& flights(h, c) == flights(h, a)
            &&& pkts(h, c) == pkts(h, a)
            &&& forall|v: int| 0 <= v < ys.len() ==> decides(#[trigger] ys[v])
            &&& forall|k: PacketKind, pn: u64| #[trigger] decided(a, k, pn) ==> decided(c, k, pn)
        }),
{
    let (b, ys, fs) = (a.push(o), run_acts(r, m, i, j), flights(h, a));
    let c = b + ys;
    let n = r.steps.len() as int;
    lemma_plain_acts(r, m, i, j);
    lemma_idle_acts(h, a, seq![o]);
    assert(a + seq![o] =~= b);
    assert(b.drop_last() =~= a && b.last() == o);
    assert(flights(h, b) =~= fs && pkts(h, b) =~= pkts(h, a));
    crate::decided::lemma_agrees_as(a, b, r, i);
    lemma_sents_grow(r.steps, i, j);
    lemma_sents_grow(r.steps, j, n);
    assert(r.steps.take(n) =~= r.steps);
    assert(sents(r.steps.take(j)) =~= sents(r.steps)) by {
        let d = sents(r.steps.take(j));
        assert(d.take(d.len() as int) =~= d);
        assert(sents(r.steps).take(d.len() as int) =~= sents(r.steps));
    }
    assert(sent_by(h, b, r, j, fs, m)) by {
        reveal(tied);
        assert(fs.take(fs.len() as int) =~= fs);
    }
    lemma_judged_add(h, b, r, m, i, j, fs, m);
    assert(join(b, ys) == c);
    assert forall|v: int| 0 <= v < ys.len() implies crate::home::mute_act(#[trigger] ys[v]) by {
        assert(decides(ys[v]));
    }
    lemma_pkts_decides(h, b, ys);
    assert forall|k: PacketKind, pn: u64| #[trigger] decided(a, k, pn) implies decided(c, k, pn) by {
        if is_acked(a, k, pn) {
            let v = choose|v: int| 0 <= v < a.len() && ((#[trigger] a[v]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
            assert(c[v] == a[v]);
        }
        if is_lost(a, k, pn) {
            let v = choose|v: int| 0 <= v < a.len() && ((#[trigger] a[v]) matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn);
            assert(c[v] == a[v]);
        }
    }
}

/// Acts that acknowledge and lose send nothing.
proof fn lemma_pkts_decides(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|i: int| 0 <= i < ys.len() ==> decides(#[trigger] ys[i]),
    ensures
        pkts(h, a + ys) == pkts(h, a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies decides(#[trigger] zs[i]) by {
            assert(zs[i] == ys[i]);
        }
        lemma_pkts_decides(h, a, zs);
        assert(decides(ys[ys.len() - 1]));
        assert((a + ys).drop_last() =~= a + zs);
        assert(pkts(h, a + ys) =~= pkts(h, a + zs));
    }
}

/// What the lemmas below need of the packet that `o` opened after the acts `a`: the parameters its ACK Delays are read by, the time, the
/// road hypothesis (`m[w]`, whose time threshold the loss passes read, is to where the acts have the connection) and `frames_told` of
/// its frames, over the steps from `e0` to `e1`, which start no path.
pub open spec fn packet_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, e0: LdRun, e1: LdRun, m: Map<PathId, Addr>, w: PathId, at: u64, tp: AckTp) -> bool {
    &&& tab_home(h, a, o, m)
    &&& tp_is(h, cfg, l, a, tp)
    &&& m.contains_key(w) && m[w] == current_path(h, cfg, l, a)
    &&& clamped(at, e0.now_state().clock) == time_of(h, a.push(o))
    &&& ld_ok(e0) && ld_ok(e1)
    &&& e1.grew(e0)
    &&& no_path(e0, e1)
    &&& ld_on(e0, e1, w)
    &&& frames_told(h, a, o, m, e0, e1, o->Opened_p.frames.len() as int, at, tp)
}

/// The space of the packet after it, as the walk leaves it: in flight what no frame decided.
#[verifier::spinoff_prover]
proof fn lemma_packet_walked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, r: LdRun, e0: LdRun, e1: LdRun, m: Map<PathId, Addr>, w: PathId, at: u64, tp: AckTp)
    requires
        packet_at(h, cfg, l, a, o, e0, e1, m, w, at, tp),
        r.grew(e1),
        ld_ok(r),
        view_all(h, cfg, l, a, e0.now_state(), m),
        e1.now_state().v.space_gen[sp(o->Opened_p.kind)] == 0,
    ensures
        o is Opened,
        mid_tab(h, cfg, l, a, o, o->Opened_p.frames.len() as int, e1.now_state(), m),
{
    hide(tp_is);
    hide(current_path);
    hide(rtt);
    let k = o->Opened_p.kind;
    let (i, j) = (e0.steps.len() as int, e1.steps.len() as int);
    let s0 = e0.now_state();
    lemma_packet_spot(r, e0, e1);
    assert(o is Opened);
    assert(s0.v.space_gen[sp(k)] == 0) by {
        lemma_rest_range(r, i, j, k);
    }
    lemma_all_one(h, cfg, l, a, k, s0, m);
    lemma_tab_start(h, cfg, l, a, o, s0, m);
    lemma_tab_packet(h, cfg, l, a, o, e0, e1, m, w, at, tp);
}

/// ... and after the acts that record it.
#[verifier::spinoff_prover]
proof fn lemma_packet_closed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, ys: Seq<Act>, r: LdRun, j: int, t: LdState, m: Map<PathId, Addr>)
    requires
        o is Opened,
        mid_tab(h, cfg, l, a, o, o->Opened_p.frames.len() as int, t, m),
        ledger(h, a.push(o) + ys, r, j, m),
        r.at(j) == t,
        flights(h, a.push(o) + ys) == flights(h, a),
        forall|v: int| 0 <= v < ys.len() ==> decides(#[trigger] ys[v]),
        t.v.space_gen[sp(o->Opened_p.kind)] == 0,
        apart_all(pkts(h, a)),
    ensures
        rtt_all(h, cfg, l, a.push(o) + ys, t, m),
        space_tab(h, a.push(o) + ys, o->Opened_p.kind, t, m),
{
    hide(rtt);
    hide(fate);
    let k = o->Opened_p.kind;
    let n = o->Opened_p.frames.len() as int;
    let c = a.push(o) + ys;
    let open = |x: Pkt| fate(h, cfg, l, a, o, n, x) is None;
    let q = a.push(o);
    assert(cut_to(o, n) == o) by {
        assert(o->Opened_p.frames.take(n) =~= o->Opened_p.frames);
    }
    assert(aloft_tab(h, q, k, t, m, open)) by {
        reveal(mid_tab);
    }
    assert(q.drop_last() =~= a);
    assert(flights(h, q) =~= flights(h, a));
    assert(pkts(h, q) =~= pkts(h, a));
    lemma_tab_decided(h, c, q, k, r, j, m, open);
    lemma_tab_end(h, cfg, l, a, o, ys, t, m);
    lemma_view_space(h, cfg, l, c, k, t, m);
}

/// `paths_view::view_tab` gives the space back.
proof fn lemma_view_space(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, k: PacketKind, t: LdState, m: Map<PathId, Addr>)
    requires
        view_tab(h, cfg, l, c, k, t, m),
    ensures
        rtt_all(h, cfg, l, c, t, m),
        space_tab(h, c, k, t, m),
{
    let was = |x: Pkt| !decided(c, x.k, x.pn);
    let xs = pkts(h, c);
    assert(aloft_tab(h, c, k, t, m, was));
    assert forall|v: int| 0 <= v < xs.len() && (#[trigger] xs[v]).k == k && xs[v].counts implies undecided(c)(xs[v]) == aloft_at(t.fl[sp(k)], xs[v], m) by {
        assert(was(xs[v]) == aloft_at(t.fl[sp(k)], xs[v], m));
    }
    reveal(space_tab);
}

proof fn lemma_packet_spot(r: LdRun, e0: LdRun, e1: LdRun)
    requires
        e1.grew(e0),
        r.grew(e1),
    ensures
        0 <= e0.steps.len() <= e1.steps.len() <= r.steps.len(),
        r.at(e0.steps.len() as int) == e0.now_state(),
        r.at(e1.steps.len() as int) == e1.now_state(),
{
    lemma_grew_trans(e0, e1, r);
    lemma_before(e0, e1, r);
    lemma_grew_refl(e0);
    lemma_before(e0, e0, r);
}

pub proof fn lemma_plain_run(r: LdRun, e1: LdRun, i: int)
    requires
        r.grew(e1),
        0 <= i,
        plain_from(e1, i),
    ensures
        forall|v: int| i <= v < e1.steps.len() ==> plain_step((#[trigger] r.steps[v]).act),
{
    reveal(LdRun::grew);
    assert forall|v: int| i <= v < e1.steps.len() implies plain_step((#[trigger] r.steps[v]).act) by {
        assert(r.steps.subrange(0, e1.steps.len() as int)[v] == r.steps[v]);
    }
}

/// Another space after the packet.
#[verifier::spinoff_prover]
proof fn lemma_packet_other(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, r: LdRun, e0: LdRun, e1: LdRun, m: Map<PathId, Addr>, w: PathId, k: PacketKind, at: u64, tp: AckTp)
    requires
        packet_at(h, cfg, l, a, o, e0, e1, m, w, at, tp),
        r.grew(e1),
        ledger(h, a, r, e0.steps.len() as int, m),
        view_all(h, cfg, l, a, e0.now_state(), m),
        k != o->Opened_p.kind,
        e1.now_state().v.space_gen[sp(k)] == 0,
        apart_all(pkts(h, a)),
    ensures
        space_tab(h, a.push(o) + run_acts(r, m, e0.steps.len() as int, e1.steps.len() as int), k, e1.now_state(), m),
{
    hide(tp_is);
    hide(current_path);
    hide(rtt);
    assert(o is Opened);
    let (i, j) = (e0.steps.len() as int, e1.steps.len() as int);
    let (s0, t) = (e0.now_state(), e1.now_state());
    let ys = run_acts(r, m, i, j);
    let c = a.push(o) + ys;
    let n = o->Opened_p.frames.len() as int;
    lemma_packet_spot(r, e0, e1);
    assert(s0.v.space_gen[sp(k)] == 0) by {
        lemma_rest_range(r, i, j, k);
    }
    assert(space_tab(h, a, k, s0, m));
    lemma_rest_upto(h, a, o, n, e0, e1, m, k, w, at, tp);
    lemma_told_plain(h, a, o, m, e0, e1, n, at, tp);
    lemma_plain_run(r, e1, i);
    lemma_ledger_packet(h, a, o, r, i, j, m);
    assert(cut_to(o, n) == o) by {
        assert(o->Opened_p.frames.take(n) =~= o->Opened_p.frames);
    }
    lemma_other_top(h, a, o, ys, k, s0, t, m);
    assert forall|pn: u64| #[trigger] decided(c, k, pn) implies !holds(t.fl[sp(k)], pn) by {
        reveal(agrees);
    }
    lemma_old_frames(h, a, o, ys);
    lemma_other_aloft(h, a, o, c, k, s0, t, m);
    reveal(space_tab);
}

proof fn lemma_old_frames(h: Seq<Ev>, a: Seq<Act>, o: Act, ys: Seq<Act>)
    requires
        forall|v: int| 0 <= v < ys.len() ==> decides(#[trigger] ys[v]),
    ensures
        forall|x: Pkt| #[trigger] too_old(h, a.push(o) + ys, x) == too_old(h, a.push(o), x),
{
    crate::paths_view::lemma_old_after(h, a.push(o), ys);
}

/// The largest number named in a space that is not the packet's.
proof fn lemma_other_top(h: Seq<Ev>, a: Seq<Act>, o: Act, ys: Seq<Act>, k: PacketKind, s0: LdState, t: LdState, m: Map<PathId, Addr>)
    requires
        o is Opened,
        k != o->Opened_p.kind,
        space_tab(h, a, k, s0, m),
        t.la[sp(k)] == s0.la[sp(k)],
        forall|v: int| 0 <= v < ys.len() ==> decides(#[trigger] ys[v]),
    ensures
        t.la[sp(k)] == top_named(frames_in(h, a.push(o) + ys), k),
{
    crate::home_ack::lemma_opened_tops(h, a, o, k);
    assert forall|v: int| 0 <= v < ys.len() implies crate::home::mute_act(#[trigger] ys[v]) by {
        assert(decides(ys[v]));
    }
    lemma_frames_mute(h, a.push(o), ys);
    reveal(space_tab);
}

proof fn lemma_frames_mute(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|v: int| 0 <= v < ys.len() ==> crate::home::mute_act(#[trigger] ys[v]),
    ensures
        frames_in(h, a + ys) == frames_in(h, a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|v: int| 0 <= v < zs.len() implies crate::home::mute_act(#[trigger] zs[v]) by {
            assert(zs[v] == ys[v]);
        }
        lemma_frames_mute(h, a, zs);
        assert(crate::home::mute_act(ys[ys.len() - 1]));
        assert(a + ys =~= (a + zs).push(ys.last()));
        crate::home::lemma_mute_push(h, arbitrary(), arbitrary(), a + zs, ys.last(), arbitrary());
    }
}

/// What is in flight in a space whose records stayed: a packet decided before is decided, and what was in flight still is, so decided
/// by no act (`decided::agrees`); of a path that the packet confirmed, what left before it is too old.
#[verifier::spinoff_prover]
proof fn lemma_other_aloft(h: Seq<Ev>, a: Seq<Act>, o: Act, c: Seq<Act>, k: PacketKind, s0: LdState, t: LdState, m: Map<PathId, Addr>)
    requires
        o is Opened,
        space_tab(h, a, k, s0, m),
        rest(h, a, o, o->Opened_p.frames.len() as int, s0, t, m, k),
        cut_to(o, o->Opened_p.frames.len() as int) == o,
        pkts(h, c) == pkts(h, a),
        forall|pn: u64| #[trigger] decided(a, k, pn) ==> decided(c, k, pn),
        forall|pn: u64| #[trigger] decided(c, k, pn) ==> !holds(t.fl[sp(k)], pn),
        forall|x: Pkt| #[trigger] too_old(h, c, x) == too_old(h, a.push(o), x),
    ensures
        aloft_tab(h, c, k, t, m, undecided(c)),
{
    let xs = pkts(h, a);
    assert(aloft_tab(h, a, k, s0, m, undecided(a))) by {
        reveal(space_tab);
    }
    let fl = t.fl[sp(k)];
    assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts implies undecided(c)(xs[i]) == aloft_at(fl, xs[i], m) by {
        assert(undecided(a)(xs[i]) == aloft_at(s0.fl[sp(k)], xs[i], m));
        if aloft_at(fl, xs[i], m) {
            let y = choose|y: int| 0 <= y < fl.len() && rec_at(#[trigger] fl[y], xs[i], m);
            assert(fl[y].pn == xs[i].pn);
            assert(holds(fl, xs[i].pn));
        }
    }
    assert forall|y: int| 0 <= y < fl.len() implies #[trigger] of_tab(h, c, k, t, m, y) by {
        assert(of_tab(h, a, k, s0, m, y));
        reveal(of_tab);
        let r = fl[y];
        let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts && rec_at(r, xs[i], m) && (r.epoch == s0.v.cc[r.path].epoch) == !too_old(h, a, xs[i]);
        assert(m.contains_key(r.path) && xs[i].to == m[r.path]);
        lemma_find(xs, xs[i].k, xs[i].pn);
        lemma_cut_old(h, a, o, o->Opened_p.frames.len() as int, xs[i]);
    }
}

/// One packet of a datagram: from the facts before it to the facts after it, on every path and in every space in use. Premises besides
/// those: recovery still uses the packet's space after it; `packet_at`'s, the road hypothesis and `frames_told` among them.
#[verifier::spinoff_prover]
pub proof fn lemma_all_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, r: LdRun, e0: LdRun, e1: LdRun, m: Map<PathId, Addr>, w: PathId, at: u64, tp: AckTp)
    requires
        packet_at(h, cfg, l, a, o, e0, e1, m, w, at, tp),
        r.grew(e1),
        ledger(h, a, r, e0.steps.len() as int, m),
        view_all(h, cfg, l, a, e0.now_state(), m),
        e1.now_state().v.space_gen[sp(o->Opened_p.kind)] == 0,
        apart_all(pkts(h, a)),
    ensures
        ({
            let c = a.push(o) + run_acts(r, m, e0.steps.len() as int, e1.steps.len() as int);
            &&& view_all(h, cfg, l, c, e1.now_state(), m)
            &&& ledger(h, c, r, e1.steps.len() as int, m)
            &&& pkts(h, c) == pkts(h, a)
            &&& flights(h, c) == flights(h, a)
            &&& done(h, cfg, l, a) ==> done(h, cfg, l, c)
        }),
{
    hide(rtt);
    let (i, j) = (e0.steps.len() as int, e1.steps.len() as int);
    let c = a.push(o) + run_acts(r, m, i, j);
    let t = e1.now_state();
    lemma_packet_ledger(h, cfg, l, a, o, r, e0, e1, m, w, at, tp);
    assert(ld_ok(r));
    lemma_packet_walked(h, cfg, l, a, o, r, e0, e1, m, w, at, tp);
    let ys = run_acts(r, m, i, j);
    assert(forall|v: int| 0 <= v < ys.len() ==> decides(#[trigger] ys[v])) by {
        lemma_packet_ledger(h, cfg, l, a, o, r, e0, e1, m, w, at, tp);
    }
    assert(r.at(j) == t && ledger(h, c, r, j, m)) by {
        lemma_packet_spot(r, e0, e1);
    }
    lemma_packet_closed(h, cfg, l, a, o, ys, r, j, t, m);
    assert(win_all(h, c, t, m)) by {
        lemma_packet_no_pump(h, cfg, l, a, o, r, e0, e1, m, w, at, tp);
        lemma_packet_win(h, a, o, r, e0, e1, m, w, at, tp);
    }
    assert forall|k: PacketKind| t.v.space_gen[#[trigger] sp(k)] == 0 implies space_tab(h, c, k, t, m) by {
        if k != o->Opened_p.kind {
            lemma_packet_other(h, cfg, l, a, o, r, e0, e1, m, w, k, at, tp);
        }
    }
    assert(over(h, cfg, l, c)) by {
        lemma_packet_over(h, cfg, l, a, o, ys, t, m);
    }
    if done(h, cfg, l, a) {
        lemma_done_packet(h, cfg, l, a, o, ys);
    }
}

/// So nothing that the packet decided is left: what is undecided is still in flight, by the model too.
#[verifier::spinoff_prover]
proof fn lemma_packet_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, ys: Seq<Act>, t: LdState, m: Map<PathId, Addr>)
    requires
        o is Opened,
        forall|v: int| 0 <= v < ys.len() ==> decides(#[trigger] ys[v]),
        pkts(h, a.push(o) + ys) == pkts(h, a),
        space_tab(h, a.push(o) + ys, o->Opened_p.kind, t, m),
        mid_tab(h, cfg, l, a, o, o->Opened_p.frames.len() as int, t, m),
    ensures
        over(h, cfg, l, a.push(o) + ys),
{
    hide(fate);
    hide(pkts);
    let k = o->Opened_p.kind;
    let n = o->Opened_p.frames.len() as int;
    let c = a.push(o) + ys;
    assert forall|v: int| 0 <= v < ys.len() implies is_rec(#[trigger] ys[v]) by {
        assert(decides(ys[v]));
    }
    lemma_fated_rec(h, cfg, l, a, o, ys);
    let q = a.push(cut_to(o, n));
    assert(cut_to(o, n) == o) by {
        assert(o->Opened_p.frames.take(n) =~= o->Opened_p.frames);
    }
    lemma_cut_pkts(h, a, o, n);
    let xs = pkts(h, a);
    assert(aloft_tab(h, c, k, t, m, |x: Pkt| !decided(c, x.k, x.pn))) by {
        reveal(space_tab);
    }
    assert(aloft_tab(h, q, k, t, m, |x: Pkt| fate(h, cfg, l, a, o, n, x) is None)) by {
        reveal(mid_tab);
    }
    reveal(over);
    assert forall|j: int| 0 <= j < pkts(h, c).len() && (#[trigger] pkts(h, c)[j]).counts && !decided(c, pkts(h, c)[j].k, pkts(h, c)[j].pn)
        implies fated(h, cfg, l, c, pkts(h, c)[j]) is None by {
        let x = xs[j];
        assert(fated(h, cfg, l, c, x) == fate(h, cfg, l, a, o, n, x));
        if x.k == k {
            assert((pkts(h, q)[j]) == x);
        } else {
            lemma_undecided_before(a, o, ys, x.k, x.pn);
            lemma_fate_none(h, cfg, l, a, o, n, x);
        }
    }
}

/// What acts do not decide, those before them did not.
proof fn lemma_undecided_before(a: Seq<Act>, o: Act, ys: Seq<Act>, k: PacketKind, pn: u64)
    requires
        !decided(a.push(o) + ys, k, pn),
    ensures
        !decided(a, k, pn),
{
    let c = a.push(o) + ys;
    assert forall|i: int| 0 <= i < a.len() implies c[i] == #[trigger] a[i] by {}
}

/// The packet's steps run no backlog, fire no PTO and evict nothing.
proof fn lemma_packet_no_pump(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, r: LdRun, e0: LdRun, e1: LdRun, m: Map<PathId, Addr>, w: PathId, at: u64, tp: AckTp)
    requires
        packet_at(h, cfg, l, a, o, e0, e1, m, w, at, tp),
        r.grew(e1),
    ensures
        o is Opened,
        forall|v: int| e0.steps.len() <= v < e1.steps.len() ==> !((#[trigger] r.steps[v]).act is Pump || r.steps[v].act is Pto || r.steps[v].act is Evicted),
        0 <= e0.steps.len() <= e1.steps.len() <= r.steps.len(),
{
    hide(tp_is);
    hide(current_path);
    let i = e0.steps.len() as int;
    assert(o is Opened);
    lemma_packet_spot(r, e0, e1);
    lemma_told_plain(h, a, o, m, e0, e1, o->Opened_p.frames.len() as int, at, tp);
    lemma_plain_run(r, e1, i);
}

#[verifier::spinoff_prover]
proof fn lemma_packet_ledger(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, r: LdRun, e0: LdRun, e1: LdRun, m: Map<PathId, Addr>, w: PathId, at: u64, tp: AckTp)
    requires
        packet_at(h, cfg, l, a, o, e0, e1, m, w, at, tp),
        r.grew(e1),
        ledger(h, a, r, e0.steps.len() as int, m),
    ensures
        ({
            let c = a.push(o) + run_acts(r, m, e0.steps.len() as int, e1.steps.len() as int);
            &&& ledger(h, c, r, e1.steps.len() as int, m)
            &&& pkts(h, c) == pkts(h, a)
            &&& flights(h, c) == flights(h, a)
            &&& forall|v: int| 0 <= v < run_acts(r, m, e0.steps.len() as int, e1.steps.len() as int).len() ==> decides(#[trigger] run_acts(r, m, e0.steps.len() as int, e1.steps.len() as int)[v])
        }),
{
    hide(tp_is);
    hide(current_path);
    let (i, j) = (e0.steps.len() as int, e1.steps.len() as int);
    assert(o is Opened);
    lemma_packet_spot(r, e0, e1);
    lemma_told_plain(h, a, o, m, e0, e1, o->Opened_p.frames.len() as int, at, tp);
    lemma_plain_run(r, e1, i);
    lemma_ledger_packet(h, a, o, r, i, j, m);
}

} // verus!
