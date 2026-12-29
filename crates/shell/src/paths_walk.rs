//! The frames of one packet, of a connection that may have several paths (row mm-rec-paths, docs/areas/cl-recpaths.md): what
//! `fated::lemma_mid_upto` walks for a client with one address. A PATH_RESPONSE that confirms an address of the table starts that
//! path's estimate and controller again (`Reset`); that recovery does so then, and only then, is `frames_told`'s.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::fated::tp_is;
use crate::master::*;
use crate::paths_fated::*;
use crate::theorem::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
use quic::api_spec::ld_after::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::{ld_frame, ld_idle, lemma_idle_cat, lemma_idle_refl, no_frames};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::{did_one, ld_acked, ld_on, lemma_heard_one_grew, space_kept};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, lemma_grew_trans};
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// Steps that no frame decides leave every path the model's, if the space is not given up.
proof fn lemma_tab_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, s: LdState, t: LdState, m: Map<PathId, Addr>)
    requires
        mid_tab(h, cfg, l, q, o, n, s, m),
        still(s, t, o->Opened_p.kind),
        o->Opened_p.kind is OneRtt || t.v.space_gen[sp(o->Opened_p.kind)] == 0,
    ensures
        mid_tab(h, cfg, l, q, o, n, t, m),
{
    reveal(mid_tab);
    let k = o->Opened_p.kind;
    let c = q.push(cut_to(o, n));
    assert(t.fl[sp(k)] == s.fl[sp(k)] && t.clock == s.clock && t.la == s.la && t.v.rtt == s.v.rtt);
    assert forall|p: PathId| #[trigger] t.v.cc.contains_key(p) == s.v.cc.contains_key(p) by {
        assert(t.v.cc.dom().contains(p) == s.v.cc.dom().contains(p));
    }
    assert(rtt_tab(h, cfg, l, q, o, n, t, m)) by {
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies t.v.rtt.contains_key(p) && t.v.cc.contains_key(p) && t.v.rtt[p] == rtt_acked(h, cfg, l, q, o, n, m[p]) by {
            assert(s.v.cc.contains_key(p));
        }
    }
    assert forall|y: int| 0 <= y < t.fl[sp(k)].len() implies #[trigger] of_tab(h, c, k, t, m, y) by {
        assert(of_tab(h, c, k, s, m, y));
        reveal(of_tab);
        let r = s.fl[sp(k)][y];
        assert(t.v.cc.contains_key(r.path));
        assert(t.v.cc[r.path].epoch == s.v.cc[r.path].epoch);
    }
    assert(aloft_tab(h, c, k, t, m, |x: Pkt| fate(h, cfg, l, q, o, n, x) is None));
}

/// The history takes no new path from `o` to `n`.
pub open spec fn no_path(o: LdRun, n: LdRun) -> bool {
    forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Path)
}

/// Frame `n`, from `a` to `b`: a PATH_RESPONSE starts a path of the table again iff it confirms the address of that path, and then of
/// no other (RFC 9000 §9.4). The hypothesis of the walk, of each PATH_RESPONSE of the packet; it says too that the path's epoch can
/// still grow.
pub open spec fn reset_told(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, m: Map<PathId, Addr>, a: LdRun, b: LdRun) -> bool {
    o->Opened_p.frames[n] is PathResponse ==> {
        ||| b == a && same_confirms(h, q, o, n, m)
        ||| exists|p: PathId| #[trigger] m.contains_key(p) && resets_at(h, q, o, n, m, a, b, p)
    }
}

/// The response confirmed the address of `p`, and recovery started `p` again.
pub open spec fn resets_at(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, m: Map<PathId, Addr>, a: LdRun, b: LdRun, p: PathId) -> bool {
    &&& did_one(a, b, LdAct::Reset { q: p })
    &&& !confirms(h, q.push(cut_to(o, n)), m[p]) && confirms(h, q.push(cut_to(o, n + 1)), m[p])
    &&& forall|p2: PathId| #[trigger] m.contains_key(p2) && p2 != p ==> confirms(h, q.push(cut_to(o, n + 1)), m[p2]) == confirms(h, q.push(cut_to(o, n)), m[p2])
    &&& a.now_state().v.cc.contains_key(p) && a.now_state().v.cc[p].epoch < u32::MAX
}

/// The first `n` frames of the packet that `o` opened took the history from `r` to `e` (`ld_frames::ld_frames`), each of them as
/// `reset_told` says.
#[verifier::opaque]
pub open spec fn frames_told(h: Seq<Ev>, q: Seq<Act>, o: Act, m: Map<PathId, Addr>, r: LdRun, e: LdRun, n: int, at: u64, tp: AckTp) -> bool
    decreases n,
{
    if n <= 0 {
        ld_idle(r, e)
    } else {
        exists|a: LdRun, b: LdRun| frames_told(h, q, o, m, r, a, n - 1, at, tp) && #[trigger] ld_frame(a, b, (o->Opened_p.kind, o->Opened_p.frames[n - 1]), at, tp)
            && reset_told(h, q, o, n - 1, m, a, b) && ld_idle(b, e)
    }
}

pub proof fn lemma_told_grew(h: Seq<Ev>, q: Seq<Act>, o: Act, m: Map<PathId, Addr>, r: LdRun, e: LdRun, n: int, at: u64, tp: AckTp)
    requires
        frames_told(h, q, o, m, r, e, n, at, tp),
    ensures
        e.grew(r),
    decreases n,
{
    reveal_with_fuel(frames_told, 1);
    if n <= 0 {
        lemma_idle_grew(r, e);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| frames_told(h, q, o, m, r, a, n - 1, at, tp) && #[trigger] ld_frame(a, b, (o->Opened_p.kind, o->Opened_p.frames[n - 1]), at, tp)
            && reset_told(h, q, o, n - 1, m, a, b) && ld_idle(b, e);
        lemma_told_grew(h, q, o, m, r, a, n - 1, at, tp);
        lemma_frame_grew(a, b, (o->Opened_p.kind, o->Opened_p.frames[n - 1]), at, tp);
        lemma_idle_grew(b, e);
        lemma_grew_trans(r, a, b);
        lemma_grew_trans(r, b, e);
    }
}

/// Steps that no frame decides, and that take no new path, start none again.
pub proof fn lemma_idle_one_path(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
        no_path(o, n),
    ensures
        one_path(o, n),
{
    reveal(ld_idle);
    assert forall|i: int| o.steps.len() <= i < n.steps.len() implies !((#[trigger] n.steps[i]).act is Path) && !(n.steps[i].act is Reset) by {
        assert(no_frames(n.steps[i].act));
    }
}

/// Frame `n`, from `a` to `b`, after `d`, where the frames before it left the model's state: after `d2` it is the model's again. `w` is
/// the path whose time threshold the loss passes read, to the address the model has the connection on.
#[verifier::spinoff_prover]
proof fn lemma_tab_next(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, d: LdRun, a: LdRun, b: LdRun, m: Map<PathId, Addr>, w: PathId, at: u64, tp: AckTp) -> (d2: LdRun)
    requires
        tab_home(h, q, o, m),
        tp_is(h, cfg, l, q, tp),
        m.contains_key(w) && m[w] == current_path(h, cfg, l, q),
        clamped(at, d.now_state().clock) == time_of(h, q.push(o)),
        reset_told(h, q, o, n, m, a, b),
        mid_tab(h, cfg, l, q, o, n, d.now_state(), m),
        0 <= n < o->Opened_p.frames.len(),
        ld_ok(a) && ld_ok(b),
        ld_idle(d, a),
        no_path(d, a),
        ld_on(a, b, w),
        ld_frame(a, b, (o->Opened_p.kind, o->Opened_p.frames[n]), at, tp),
    ensures
        d2 == d || d2 == b && b.grew(d),
        ld_idle(d2, b),
        d2.now_state().clock == d.now_state().clock,
        mid_tab(h, cfg, l, q, o, n + 1, d2.now_state(), m),
{
    hide(tp_is);
    hide(ld_acked);
    let k = o->Opened_p.kind;
    lemma_idle_one_path(d, a);
    assert(d.steps.len() <= a.steps.len()) by {
        reveal(ld_idle);
    }
    if let SpecFrame::Ack(x) = o->Opened_p.frames[n] {
        assert(ld_acked(a, b, k, x, at, tp) && space_kept(a, k));
        lemma_still(d, a, k, a.steps.len() as int);
        assert(a.at(a.steps.len() as int) == a.now_state());
        lemma_tab_still(h, cfg, l, q, o, n, d.now_state(), a.now_state(), m);
        let t = clamped(at, a.now_state().clock);
        assert(quic::api_spec::ld_heard::ld_ack(a, b, k, x, t, tp.mad) && quic::api_spec::ld_heard::ld_ran(a, b, k, x, t, tp)) by {
            reveal(ld_acked);
        }
        lemma_told_on(a, b, k, x, t, tp, w);
        lemma_three(a, a.steps.len() as int);
        lemma_tab_ack(h, cfg, l, q, o, n, a.now_state(), b.now_state(), m, w, x, t, tp);
        lemma_idle_grew(d, a);
        lemma_grew_trans(d, a, b);
        lemma_idle_refl(b);
        b
    } else {
        if o->Opened_p.frames[n] is PathResponse && !(b == a && same_confirms(h, q, o, n, m)) {
            let p = choose|p: PathId| #[trigger] m.contains_key(p) && resets_at(h, q, o, n, m, a, b, p);
            lemma_tab_restart(h, cfg, l, q, o, n, d, a, b, m, p);
            b
        } else {
            assert(b == a);
            if !(o->Opened_p.frames[n] is PathResponse) {
                lemma_confirms_still(h, q, o, n, m);
            }
            lemma_tab_other(h, cfg, l, q, o, n, d.now_state(), m);
            d
        }
    }
}

/// `lemma_tab_next` of the PATH_RESPONSE that confirms the address of `p`.
#[verifier::spinoff_prover]
proof fn lemma_tab_restart(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, d: LdRun, a: LdRun, b: LdRun, m: Map<PathId, Addr>, p: PathId)
    requires
        tab_home(h, q, o, m),
        mid_tab(h, cfg, l, q, o, n, d.now_state(), m),
        0 <= n < o->Opened_p.frames.len(),
        !(o->Opened_p.frames[n] is Ack),
        ld_ok(a) && ld_ok(b),
        ld_idle(d, a),
        one_path(d, a),
        m.contains_key(p),
        resets_at(h, q, o, n, m, a, b, p),
    ensures
        b.grew(d),
        ld_idle(b, b),
        b.now_state().clock == d.now_state().clock,
        mid_tab(h, cfg, l, q, o, n + 1, b.now_state(), m),
{
    let k = o->Opened_p.kind;
    assert(k is OneRtt) by {
        assert(q.push(cut_to(o, n + 1)).last() == cut_to(o, n + 1));
    }
    lemma_idle_grew(d, a);
    assert(d.steps.len() <= a.steps.len()) by {
        reveal(ld_idle);
    }
    lemma_still(d, a, k, a.steps.len() as int);
    assert(a.at(a.steps.len() as int) == a.now_state());
    lemma_tab_still(h, cfg, l, q, o, n, d.now_state(), a.now_state(), m);
    lemma_heard_one_grew(a, b, LdAct::Reset { q: p });
    let z = a.steps.len() as int;
    lemma_before(d, a, b);
    assert(b.at(z) == a.now_state());
    lemma_step_at(b, z);
    assert(b.steps[z].act == LdAct::Reset { q: p } && b.at(z + 1) == b.now_state());
    lemma_tab_reset(h, cfg, l, q, o, n, a.now_state(), b.now_state(), m, p);
    lemma_grew_trans(d, a, b);
    lemma_idle_refl(b);
}

/// The first `n` frames of the packet that `o` opened took the history from `r` to `e` (`frames_told`), all by path `w`'s time
/// threshold: after them, at `d`, every path of the table is where the model has it, and from there to `e` no frame decides a step.
#[verifier::spinoff_prover]
pub proof fn lemma_tab_upto(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, r: LdRun, e: LdRun, m: Map<PathId, Addr>, w: PathId, at: u64, tp: AckTp) -> (d: LdRun)
    requires
        tab_home(h, q, o, m),
        tp_is(h, cfg, l, q, tp),
        m.contains_key(w) && m[w] == current_path(h, cfg, l, q),
        clamped(at, r.now_state().clock) == time_of(h, q.push(o)),
        mid_tab(h, cfg, l, q, o, 0, r.now_state(), m),
        0 <= n <= o->Opened_p.frames.len(),
        ld_ok(r) && ld_ok(e),
        e.grew(r),
        no_path(r, e),
        ld_on(r, e, w),
        frames_told(h, q, o, m, r, e, n, at, tp),
    ensures
        mid_tab(h, cfg, l, q, o, n, d.now_state(), m),
        d.now_state().clock == r.now_state().clock,
        ld_ok(d),
        d.grew(r) && e.grew(d),
        ld_idle(d, e),
    decreases n,
{
    hide(tp_is);
    hide(ld_frame);
    hide(reset_told);
    let (k, fs) = (o->Opened_p.kind, o->Opened_p.frames);
    reveal_with_fuel(frames_told, 1);
    if n == 0 {
        lemma_grew_refl(r);
        r
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| frames_told(h, q, o, m, r, a, n - 1, at, tp) && #[trigger] ld_frame(a, b, (k, fs[n - 1]), at, tp)
            && reset_told(h, q, o, n - 1, m, a, b) && ld_idle(b, e);
        lemma_told_grew(h, q, o, m, r, a, n - 1, at, tp);
        lemma_frame_grew(a, b, (k, fs[n - 1]), at, tp);
        lemma_idle_grew(b, e);
        lemma_grew_trans(a, b, e);
        lemma_before(r, a, e);
        lemma_before(a, b, e);
        lemma_part(r, a, b, e, w);
        let d = lemma_tab_upto(h, cfg, l, q, o, n - 1, r, a, m, w, at, tp);
        lemma_before(r, d, a);
        lemma_part(r, d, a, e, w);
        let d2 = lemma_tab_next(h, cfg, l, q, o, n - 1, d, a, b, m, w, at, tp);
        lemma_idle_cat(d2, b, e);
        lemma_idle_grew(d2, e);
        lemma_grew_trans(r, a, b);
        d2
    }
}

/// All the frames of a packet, and the steps after them that no frame decides: where the history ends every path is the model's.
#[verifier::spinoff_prover]
pub proof fn lemma_tab_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, r: LdRun, e: LdRun, m: Map<PathId, Addr>, w: PathId, at: u64, tp: AckTp)
    requires
        tab_home(h, q, o, m),
        tp_is(h, cfg, l, q, tp),
        m.contains_key(w) && m[w] == current_path(h, cfg, l, q),
        clamped(at, r.now_state().clock) == time_of(h, q.push(o)),
        mid_tab(h, cfg, l, q, o, 0, r.now_state(), m),
        ld_ok(r) && ld_ok(e),
        e.grew(r),
        no_path(r, e),
        ld_on(r, e, w),
        frames_told(h, q, o, m, r, e, o->Opened_p.frames.len() as int, at, tp),
        o->Opened_p.kind is OneRtt || e.now_state().v.space_gen[sp(o->Opened_p.kind)] == 0,
    ensures
        mid_tab(h, cfg, l, q, o, o->Opened_p.frames.len() as int, e.now_state(), m),
        e.now_state().clock == r.now_state().clock,
{
    hide(tp_is);
    hide(tab_home);
    hide(current_path);
    let n = o->Opened_p.frames.len() as int;
    let d = lemma_tab_upto(h, cfg, l, q, o, n, r, e, m, w, at, tp);
    lemma_tab_tail(h, cfg, l, q, o, n, r, d, e, m);
}

/// The steps from `d` to `e` that no frame decides, of a history from `r` that starts no path: they leave every path the model's.
#[verifier::spinoff_prover]
proof fn lemma_tab_tail(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, r: LdRun, d: LdRun, e: LdRun, m: Map<PathId, Addr>)
    requires
        mid_tab(h, cfg, l, q, o, n, d.now_state(), m),
        d.grew(r),
        ld_ok(e),
        ld_idle(d, e),
        no_path(r, e),
        o->Opened_p.kind is OneRtt || e.now_state().v.space_gen[sp(o->Opened_p.kind)] == 0,
    ensures
        mid_tab(h, cfg, l, q, o, n, e.now_state(), m),
        e.now_state().clock == d.now_state().clock,
{
    let k = o->Opened_p.kind;
    assert(no_path(d, e)) by {
        reveal(LdRun::grew);
        assert(r.steps.len() <= d.steps.len());
    }
    lemma_idle_one_path(d, e);
    assert(d.steps.len() <= e.steps.len()) by {
        reveal(ld_idle);
    }
    lemma_still(d, e, k, e.steps.len() as int);
    assert(e.at(e.steps.len() as int) == e.now_state());
    lemma_tab_still(h, cfg, l, q, o, n, d.now_state(), e.now_state(), m);
}

/// What holds of the steps from `r` to `e` holds of every stretch of them.
pub proof fn lemma_part(r: LdRun, a: LdRun, b: LdRun, e: LdRun, w: PathId)
    requires
        a.grew(r) && b.grew(a) && e.grew(b),
        no_path(r, e),
        ld_on(r, e, w),
    ensures
        no_path(r, a) && no_path(a, b),
        ld_on(r, a, w) && ld_on(a, b, w),
{
    reveal(LdRun::grew);
    assert forall|i: int| r.steps.len() <= i < b.steps.len() implies i < e.steps.len() && #[trigger] b.steps[i] == e.steps[i] by {
        assert(e.steps.subrange(0, b.steps.len() as int)[i] == b.steps[i]);
    }
    assert forall|i: int| 0 <= i < a.steps.len() implies #[trigger] a.steps[i] == b.steps[i] by {
        assert(b.steps.subrange(0, a.steps.len() as int)[i] == a.steps[i]);
    }
    assert forall|i: int| a.steps.len() <= i < b.steps.len() implies !((#[trigger] b.steps[i]).act is Path) by {
        assert(b.steps[i] == e.steps[i]);
    }
    assert forall|i: int| r.steps.len() <= i < a.steps.len() implies !((#[trigger] a.steps[i]).act is Path) by {
        assert(a.steps[i] == e.steps[i]);
    }
    assert forall|i: int| a.steps.len() <= i < b.steps.len() implies quic::api_spec::ld_heard::act_on((#[trigger] b.steps[i]).act, w) by {
        assert(b.steps[i] == e.steps[i]);
    }
    assert forall|i: int| r.steps.len() <= i < a.steps.len() implies quic::api_spec::ld_heard::act_on((#[trigger] a.steps[i]).act, w) by {
        assert(a.steps[i] == e.steps[i]);
    }
}

} // verus!
