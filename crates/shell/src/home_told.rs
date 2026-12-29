//! Every number that loss recovery's history read as acknowledged (`quic::api_spec::ld_judged::told_nums`) is one that an ACK frame of a packet
//! the life opened names (`told_by_acks`, `lemma_told_upto`). And a life skips no packet number (`lemma_gapless_upto`, RFC 9000 §12.3). So a
//! number told between two packets sent is one of a packet between them that an ACK frame named (`lemma_heard_named`,
//! `master::named_between`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::home_fired::lemma_heard_ran;
use crate::home_rtt::lemma_accept_says;
use crate::home_unit::{hears, lemma_unit_quiet, quiet_on};
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::numbers::{lemma_acts_nums, lemma_log_nums, nums, said_pns};
use crate::outs::*;
use crate::recs::{conn_rec, recs_told};
use crate::blind::lemma_blind_sealing;
use crate::strip::{lemma_place, strip};
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::{ld_frame, ld_frames, ld_idle, of_kind};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::{did_one, ld_ack, ld_acked};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_judged::names_at;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::calm;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{caused, ld_by, LdCause};
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::numbered;
#[cfg(verus_keep_ghost)]
use quic::conn::{log_pns, pns_built};
use quic::api_spec::ld_run::{LdAct, LdRun};
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::got_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::{ack_tp_in, entry_ran, log_ran};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::lemma_sent_transmit;
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::heard_on;

verus! {

// =====================================================================================================================
// What a log's packets name
// =====================================================================================================================

/// An ACK frame of the packet `p`, of space `k`, names `pn`.
pub open spec fn ack_pkt(p: SpecPlain, k: PacketKind, pn: u64) -> bool {
    p.kind == k && exists|j: int| 0 <= j < p.frames.len() && (#[trigger] p.frames[j] matches SpecFrame::Ack(y) && ack_contains(y, pn))
}

/// ... of a packet the log took.
pub open spec fn log_heard(b: Seq<TlsCall>, k: PacketKind, pn: u64) -> bool {
    exists|m: int| 0 <= m < got_pkts(b).len() && ack_pkt(#[trigger] got_pkts(b)[m], k, pn)
}

/// Each number that `n` read as acknowledged, `o` had or a packet of `b` names.
pub open spec fn new_in(o: LdRun, n: LdRun, b: Seq<TlsCall>) -> bool {
    forall|v: int, k: PacketKind, pn: u64| #[trigger] names_at(n, v, k, pn) ==> names_at(o, v, k, pn) || log_heard(b, k, pn)
}

proof fn lemma_got_prefix(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
    ensures
        got_pkts(a).is_prefix_of(got_pkts(b)),
    decreases b.len(),
{
    reveal(log_ext);
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        lemma_got_prefix(a, b.drop_last());
    }
}

proof fn lemma_heard_ext(a: Seq<TlsCall>, b: Seq<TlsCall>, k: PacketKind, pn: u64)
    requires
        log_ext(a, b),
        log_heard(a, k, pn),
    ensures
        log_heard(b, k, pn),
{
    lemma_got_prefix(a, b);
    let m = choose|m: int| 0 <= m < got_pkts(a).len() && ack_pkt(#[trigger] got_pkts(a)[m], k, pn);
    assert(got_pkts(b)[m] == got_pkts(a)[m]);
}

proof fn lemma_ext_refl(a: Seq<TlsCall>)
    ensures
        log_ext(a, a),
{
    reveal(log_ext);
}

/// `a`'s names in the log `x`, `b`'s after them in a longer one.
proof fn lemma_new_cat(a: LdRun, b: LdRun, c: LdRun, x: Seq<TlsCall>, y: Seq<TlsCall>)
    requires
        new_in(a, b, x),
        new_in(b, c, y),
        log_ext(x, y),
    ensures
        new_in(a, c, y),
{
    assert forall|v: int, k: PacketKind, pn: u64| #[trigger] names_at(c, v, k, pn) implies names_at(a, v, k, pn) || log_heard(y, k, pn) by {
        if names_at(b, v, k, pn) && !names_at(a, v, k, pn) {
            lemma_heard_ext(x, y, k, pn);
        }
    }
}

/// Steps that no frame received makes read no number.
proof fn lemma_new_calm(o: LdRun, n: LdRun, b: Seq<TlsCall>)
    requires
        calm(o, n),
    ensures
        new_in(o, n, b),
{
    reveal(calm);
    reveal(LdRun::grew);
    assert forall|v: int, k: PacketKind, pn: u64| #[trigger] names_at(n, v, k, pn) implies names_at(o, v, k, pn) by {
        if v < o.steps.len() {
            assert(n.steps[v] == o.steps[v]);
        } else {
            assert(!quic::api_spec::ld_named::by_ack(n.steps[v].act));
        }
    }
}

proof fn lemma_new_idle(o: LdRun, n: LdRun, b: Seq<TlsCall>)
    requires
        ld_idle(o, n),
    ensures
        new_in(o, n, b),
{
    reveal(ld_idle);
    assert forall|v: int, k: PacketKind, pn: u64| #[trigger] names_at(n, v, k, pn) implies names_at(o, v, k, pn) by {
        let m = o.steps.len() as int;
        if v < m {
            assert(n.steps.take(m)[v] == o.steps[v]);
        } else {
            assert(quic::api_spec::ld_frames::no_frames(n.steps[v].act));
        }
    }
}

/// What an ACK frame of space `k` names, a packet of `b` names.
pub open spec fn frame_heard(f: SpecFrame, k: PacketKind, b: Seq<TlsCall>) -> bool {
    f matches SpecFrame::Ack(a) ==> forall|pn: u64| #[trigger] ack_contains(a, pn) ==> log_heard(b, k, pn)
}

/// One frame, of a packet of space `x.0`.
#[verifier::spinoff_prover]
proof fn lemma_new_frame(o: LdRun, n: LdRun, x: (PacketKind, SpecFrame), now: u64, tp: quic::api::recovery::AckTp, b: Seq<TlsCall>)
    requires
        ld_frame(o, n, x, now, tp),
        frame_heard(x.1, x.0, b),
    ensures
        new_in(o, n, b),
{
    match x.1 {
        SpecFrame::Ack(a) => {
            let t = quic::api_spec::ld_run::clamped(now, o.now_state().clock);
            assert(ld_ack(o, n, x.0, a, t, tp.mad));
            reveal(ld_ack);
            let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k: x.0, a, now: t, q, mad: tp.mad }) && did_one(
                o,
                m,
                LdAct::Named { k: x.0, largest: a.largest },
            );
            let c = LdCause::Ack { k: x.0, a, now: t, q, mad: tp.mad };
            reveal(ld_by);
            reveal(LdRun::grew);
            assert forall|v: int, k: PacketKind, pn: u64| #[trigger] names_at(n, v, k, pn) implies names_at(o, v, k, pn) || log_heard(b, k, pn) by {
                let z = o.steps.len() as int;
                assert(m.steps.len() == z + 1);
                if v < m.steps.len() {
                    assert(n.steps[v] == m.steps[v]);
                    if v < z {
                        assert(m.steps[v] == o.steps[v]);
                    }
                } else {
                    assert(caused(c, n.steps[v].act));
                    assert(ack_contains(a, pn));
                }
            }
        },
        SpecFrame::PathResponse(_) => {
            assert forall|v: int, k: PacketKind, pn: u64| #[trigger] names_at(n, v, k, pn) implies names_at(o, v, k, pn) by {
                if n != o {
                    let q = choose|q: u64| #[trigger] did_one(o, n, LdAct::Reset { q });
                    if v < o.steps.len() {
                        assert(n.steps[v] == o.steps[v]);
                    }
                }
            }
        },
        _ => {},
    }
}

/// The frames `xs`, each ACK among them one of the log's.
proof fn lemma_new_frames(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: quic::api::recovery::AckTp, b: Seq<TlsCall>)
    requires
        ld_frames(o, n, xs, now, tp),
        forall|j: int| 0 <= j < xs.len() ==> frame_heard((#[trigger] xs[j]).1, xs[j].0, b),
    ensures
        new_in(o, n, b),
    decreases xs.len(),
{
    reveal(ld_frames);
    lemma_ext_refl(b);
    if xs.len() == 0 {
        lemma_new_idle(o, n, b);
    } else {
        let (a, c) = choose|a: LdRun, c: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, c, xs.last(), now, tp)
            && ld_idle(c, n);
        let ys = xs.drop_last();
        assert forall|j: int| 0 <= j < ys.len() implies frame_heard((#[trigger] ys[j]).1, ys[j].0, b) by {
            assert(ys[j] == xs[j]);
        }
        lemma_new_frames(o, a, ys, now, tp, b);
        let x = xs.last();
        assert(frame_heard(x.1, x.0, b)) by {
            assert(x == xs[xs.len() - 1]);
        }
        lemma_new_frame(a, c, x, now, tp, b);
        lemma_new_idle(c, n, b);
        lemma_new_cat(o, a, c, b, b);
        lemma_new_cat(o, c, n, b, b);
    }
}

/// The log's entries from the `i`th on.
#[verifier::spinoff_prover]
proof fn lemma_new_ran(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, b, i, now),
    ensures
        new_in(o, n, b),
    decreases b.len(),
{
    reveal(log_ran);
    if b.len() <= i {
        lemma_new_idle(o, n, b);
    } else {
        let c = b.drop_last();
        let m = choose|m: LdRun| log_ran(o, m, c, i, now) && #[trigger] entry_ran(m, n, c, b.last(), now);
        lemma_new_ran(o, m, c, i, now);
        assert(log_ext(c, b)) by {
            reveal(log_ext);
        }
        lemma_ext_refl(b);
        match b.last() {
            TlsCall::Got { p, seen, .. } => {
                let xs = of_kind(p.kind, p.frames);
                assert forall|j: int| 0 <= j < xs.len() implies frame_heard((#[trigger] xs[j]).1, xs[j].0, b) by {
                    assert(xs[j] == (p.kind, p.frames[j]));
                    let g = got_pkts(c).len() as int;
                    assert(got_pkts(b) == got_pkts(c).push(p));
                    if let SpecFrame::Ack(z) = xs[j].1 {
                        assert forall|pn: u64| #[trigger] ack_contains(z, pn) implies log_heard(b, p.kind, pn) by {
                            assert(ack_pkt(got_pkts(b)[g], p.kind, pn));
                        }
                    }
                }
                lemma_new_frames(m, n, xs, now, ack_tp_in(c.take(seen as int)), b);
            },
            _ => {
                lemma_new_idle(m, n, b);
            },
        }
        lemma_new_cat(o, m, n, c, b);
    }
}

// =====================================================================================================================
// What a life's acts name
// =====================================================================================================================

/// An ACK frame of a packet that the acts `a` opened names `pn`, of space `k`.
pub open spec fn heard_ack(a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|n: int| 0 <= n < a.len() && (#[trigger] a[n] matches Act::Opened { p, .. } && ack_pkt(p, k, pn))
}

/// Every number that `r` read as acknowledged, an ACK frame that the acts `a` opened names.
#[verifier::opaque]
pub open spec fn told_by_acks(a: Seq<Act>, r: LdRun) -> bool {
    forall|v: int, k: PacketKind, pn: u64| #[trigger] names_at(r, v, k, pn) ==> heard_ack(a, k, pn)
}

pub proof fn lemma_told_grown(a: Seq<Act>, b: Seq<Act>, r: LdRun)
    requires
        told_by_acks(a, r),
        a.is_prefix_of(b),
    ensures
        told_by_acks(b, r),
{
    reveal(told_by_acks);
    assert forall|v: int, k: PacketKind, pn: u64| #[trigger] names_at(r, v, k, pn) implies heard_ack(b, k, pn) by {
        assert(heard_ack(a, k, pn));
        let n = choose|n: int| 0 <= n < a.len() && (#[trigger] a[n] matches Act::Opened { p, .. } && ack_pkt(p, k, pn));
        assert(b[n] == a[n]);
    }
}

/// A packet of the log of the acts is one they opened.
proof fn lemma_raw_opened(h: Seq<Ev>, a: Seq<Act>, m: int) -> (n: int)
    requires
        0 <= m < got_pkts(raw(h, a)).len(),
    ensures
        0 <= n < a.len(),
        a[n] matches Act::Opened { p, .. } && p == got_pkts(raw(h, a))[m],
    decreases a.len(),
{
    let q = a.drop_last();
    assert(raw(h, a).drop_last() =~= raw(h, q));
    assert(raw(h, a).last() == raw1(h, a.last()));
    if m < got_pkts(raw(h, q)).len() {
        assert(got_pkts(raw(h, a))[m] == got_pkts(raw(h, q))[m]);
        let n = lemma_raw_opened(h, q, m);
        assert(q[n] == a[n]);
        n
    } else {
        a.len() - 1
    }
}

/// So of a connection's log, where it is its life's.
proof fn lemma_log_acts(h: Seq<Ev>, a: Seq<Act>, b: Seq<TlsCall>, k: PacketKind, pn: u64)
    requires
        norm(raw(h, a)) == norm(b),
        log_heard(b, k, pn),
    ensures
        heard_ack(a, k, pn),
{
    crate::credit::lemma_pkts_norm(b);
    crate::credit::lemma_pkts_norm(raw(h, a));
    let m = choose|m: int| 0 <= m < got_pkts(b).len() && ack_pkt(#[trigger] got_pkts(b)[m], k, pn);
    let n = lemma_raw_opened(h, a, m);
}

/// The acts of loss recovery name nothing.
proof fn lemma_heard_strip(a: Seq<Act>, b: Seq<Act>, k: PacketKind, pn: u64)
    requires
        strip(a) == strip(b),
        heard_ack(b, k, pn),
    ensures
        heard_ack(a, k, pn),
{
    let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i] matches Act::Opened { p, .. } && ack_pkt(p, k, pn));
    let n = lemma_place(a, b, i);
}

/// An ACK frame among the frames in.
pub proof fn lemma_heard_frames(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64) -> (i: int)
    requires
        heard_ack(a, k, pn),
    ensures
        0 <= i < frames_in(h, a).len(),
        frames_in(h, a)[i].k == k,
        frames_in(h, a)[i].f matches SpecFrame::Ack(y) && ack_contains(y, pn),
    decreases a.len(),
{
    let n = choose|n: int| 0 <= n < a.len() && (#[trigger] a[n] matches Act::Opened { p, .. } && ack_pkt(p, k, pn));
    let q = a.drop_last();
    if n < q.len() {
        assert(q[n] == a[n]);
        let i = lemma_heard_frames(h, q, k, pn);
        assert(frames_in(h, a)[i] == frames_in(h, q)[i]);
        i
    } else {
        let p = a.last()->Opened_p;
        let j = choose|j: int| 0 <= j < p.frames.len() && (#[trigger] p.frames[j] matches SpecFrame::Ack(y) && ack_contains(y, pn));
        let i = frames_in(h, q).len() + j;
        assert(frames_in(h, a)[i] == frs(p.kind, p.pn, time_of(h, a), ev_peer(h[a.last()->Opened_at]), p.frames)[j]);
        i
    }
}

// =====================================================================================================================
// At every view
// =====================================================================================================================

/// The connection's history read as acknowledged only what packets of its log name.
#[verifier::opaque]
pub open spec fn ranged(q: SpecQuicServer) -> bool {
    forall|v: int, s: PacketKind, pn: u64| #[trigger] names_at(q.h3s.conn.ld, v, s, pn) ==> log_heard(q.log, s, pn)
}

/// A unit on a connection that was there.
#[verifier::spinoff_prover]
proof fn lemma_ranged_step(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.rs is Some,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        quic::api_spec::ld_run::ld_ok(new.slots[c].q.h3s.conn.ld),
        ranged(old.slots[c].q),
    ensures
        ranged(new.slots[c].q),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (e, m) = (p.h3s.conn.ld, q.h3s.conn.ld);
    assert(new_in(e, m, q.log) && log_ext(p.log, q.log)) by {
        if hears(old, u, new, c) {
            lemma_heard_ran(old, u, new, c);
            let t = quic::api_spec::ld_run::clamped(old.last_now, p.h3s.conn.now);
            let z = choose|z: LdRun| #[trigger] calm(e, z) && log_ran(z, m, q.log, p.log.len(), t);
            lemma_new_calm(e, z, q.log);
            lemma_new_ran(z, m, q.log, p.log.len(), t);
            lemma_ext_refl(q.log);
            lemma_new_cat(e, z, m, q.log, q.log);
        } else {
            lemma_unit_quiet(old, u, new, c);
            lemma_new_calm(e, m, q.log);
            lemma_ext_refl(q.log);
        }
    }
    reveal(ranged);
    assert forall|v: int, s: PacketKind, pn: u64| #[trigger] names_at(m, v, s, pn) implies log_heard(q.log, s, pn) by {
        if names_at(e, v, s, pn) {
            lemma_heard_ext(p.log, q.log, s, pn);
        }
    }
}

/// A connection that a unit made.
#[verifier::spinoff_prover]
proof fn lemma_ranged_born(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ranged(new.slots[c].q),
{
    let q = new.slots[c].q;
    let o = lemma_accept_says(old, u, new, c);
    lemma_new_ran(o, q.h3s.conn.ld, q.log, 1, u->Datagram_now);
    reveal(ranged);
    assert forall|v: int, s: PacketKind, pn: u64| #[trigger] names_at(q.h3s.conn.ld, v, s, pn) implies log_heard(q.log, s, pn) by {
        assert(!names_at(o, v, s, pn));
    }
}

/// Every open connection's history read as acknowledged only what packets of its log name.
#[verifier::spinoff_prover]
pub proof fn lemma_ranged_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ranged(run[k].slots[c].q),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        crate::owed::lemma_slot_known(h, cfg, run, units, k, c);
        assert(led_of(run, units, 0).0.ls.len() == 0);
        assert(false);
    } else {
        let i = k - 1;
        let (old, u, new) = (run[i], units[i], run[k]);
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        lemma_unit_at(h, cfg, run, units, i);
        assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w) && world_ok(new, w2) && recs_told(old, w) && recs_told(new, w2)) by {
            reveal(unit_at);
        }
        if old.slots.contains_key(c) {
            assert(old.slots.dom().contains(c));
            assert(new.slots.dom().contains(c));
            assert(w.who.dom().contains(c) && w2.who.dom().contains(c));
            assert(w.who.contains_key(c) && w2.who.contains_key(c));
            lemma_unit_before(h, old, u, new, w, w2, c);
            lemma_ranged_upto(h, cfg, run, units, i, c);
            assert(old.slots[c].q.h3s.conn.rs is Some) by {
                reveal(conn_rec);
            }
            assert(quic::api_spec::ld_run::ld_ok(new.slots[c].q.h3s.conn.ld)) by {
                reveal(conn_rec);
            }
            lemma_ranged_step(old, u, new, c);
        } else {
            lemma_ranged_born(old, u, new, c);
        }
    }
}

/// ... so what the acts beside it opened names, at every view.
#[verifier::spinoff_prover]
pub proof fn lemma_told_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let w = led_of(run, units, k).0;
            told_by_acks(whole_of(run, units, k)[w.who[c]], run[k].slots[c].q.h3s.conn.ld)
        }),
{
    hide(server_ok_run);
    let (s, w, q) = (run[k], led_of(run, units, k).0, run[k].slots[c].q);
    lemma_ranged_upto(h, cfg, run, units, k, c);
    reveal(ranged);
    crate::owed::lemma_slot_known(h, cfg, run, units, k, c);
    let j = w.who[c];
    let l = w.ls[j];
    assert(norm(raw(s.hist, l.acts)) == norm(q.log)) by {
        reveal(crate::owed::known);
        reveal(crate::heard::told_by);
    }
    lemma_wholes_upto(h, cfg, run, units, k, k);
    let f = whole_of(run, units, k)[j];
    assert(strip(f) == strip(l.acts)) by {
        reveal(wholes);
    }
    reveal(told_by_acks);
    assert forall|v: int, z: PacketKind, pn: u64| #[trigger] names_at(q.h3s.conn.ld, v, z, pn) implies heard_ack(f, z, pn) by {
        lemma_log_acts(s.hist, l.acts, q.log, z, pn);
        lemma_heard_strip(f, l.acts, z, pn);
    }
}

/// What a life's acts name, they name still a unit on.
pub proof fn lemma_told_carried(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, r: LdRun)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
        told_by_acks(whole_of(run, units, i)[j], r),
    ensures
        told_by_acks(whole_of(run, units, i + 1)[j], r),
{
    hide(server_ok_run);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_wholes_upto(h, cfg, run, units, i, i + 1);
    let (fs, gs) = (whole_of(run, units, i), whole_of(run, units, i + 1));
    assert(j < fs.len()) by {
        reveal(wholes);
    }
    assert(fs[j].is_prefix_of(gs[j]));
    lemma_told_grown(fs[j], gs[j], r);
}

/// A history without a step read nothing.
pub proof fn lemma_told_none(a: Seq<Act>, r: LdRun)
    requires
        r.steps.len() == 0,
    ensures
        told_by_acks(a, r),
{
    reveal(told_by_acks);
}

// =====================================================================================================================
// No number is skipped
// =====================================================================================================================

/// Of each kind, the numbers are 0 on, without a gap.
#[verifier::opaque]
pub open spec fn gapless(s: Seq<Seq<SpecOutPacket>>) -> bool {
    forall|k: PacketKind, i: int| 0 <= i < said_pns(s, k).len() ==> #[trigger] said_pns(s, k)[i] == i
}

/// A connection that keeps its invariant and is not Closed has logged such numbers.
proof fn lemma_conn_gapless(q: SpecQuicServer)
    requires
        conn_inv(q.v_conn_spec()),
        !(q.v_conn_spec().v_phase_spec() is Closed),
    ensures
        gapless(sent_log(q)),
{
    let v = q.v_conn_spec();
    assert(numbered(v)) by {
        reveal(conn_inv);
    }
    let log = q.h3s.conn.v_out_log();
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(q.h3s.conn);
    reveal(numbered);
    reveal(gapless);
    assert forall|k: PacketKind, i: int| 0 <= i < said_pns(sent_log(q), k).len() implies #[trigger] said_pns(sent_log(q), k)[i] == i by {
        lemma_log_nums(log, k);
        assert(pns_built(log_pns(v.out_log, k), 0, v.v_sent(k).next_pn_spec()));
    }
}

/// So a send leaves no number skipped.
proof fn lemma_send_gapless(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(p), out),
    ensures
        gapless(sent_log(new)),
{
    quictls::api_spec::qs_step::lemma_step_kept(old, now, new, Some(p), out);
    quictls::api_spec::qs_step::lemma_step_open(old, now, new, p, out);
    reveal(quictls::api_spec::qs_step::both_kept);
    lemma_conn_gapless(new);
}

/// After a transmit.
#[verifier::spinoff_prover]
proof fn lemma_slot_gapless(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
        gapless(sent_log(old.slots[slot].q)),
    ensures
        gapless(sent_log(new.slots[slot].q)),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    let q = new.slots[slot].q;
    assert(chain.last() == chain[k + 1]);
    if chain[k + 1] != chain[k] {
        lemma_sent_transmit(chain[k], now, q, None, Seq::empty());
    }
    assert(sent_log(q) == sent_log(chain[k])) by {
        if chain[k + 1] != chain[k] {
            assert(q.h3s.conn.v_out_log() == chain[k].h3s.conn.v_out_log());
        }
    }
    if k > 0 {
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, k - 1));
        let e = new.hist[old.hist.len() + k - 1];
        lemma_send_gapless(chain[k - 1], now, chain[k], paths[k - 1], e->Sent_bytes);
    }
}

pub open spec fn lives_gapless(ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> gapless(sents((#[trigger] ls[j]).acts))
}

/// One transmit.
#[verifier::spinoff_prover]
proof fn lemma_transmit_gapless(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        u is Transmit,
        world_ok(old, w),
        unit_ok(old, u, new),
        sents(w.ls[w.who[u->Transmit_slot]].acts) == sent_log(old.slots[u->Transmit_slot].q),
        logs_ok(new, acts_next(old, u, new, w)),
        lives_gapless(w.ls),
    ensures
        lives_gapless(acts_next(old, u, new, w).ls),
{
    crate::h3_told::lemma_moved(old, u, new, w);
    reveal(moved_next);
    let c = u->Transmit_slot;
    assert(w.who.contains_key(c)) by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    lemma_slot_gapless(old, c, u->Transmit_now, new);
    assert(acts_next(old, u, new, w).who.contains_key(c));
}

/// At every view of a run no life skipped a number.
#[verifier::spinoff_prover]
pub proof fn lemma_gapless_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        lives_gapless(led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_gapless_upto(h, cfg, run, units, i);
        let (old, u, new, w) = (run[i], units[i], run[k], led_of(run, units, i).0);
        lemma_led_told(h, cfg, run, units, i);
        let w2 = acts_next(old, u, new, w);
        if u is Transmit {
            let c = u->Transmit_slot;
            assert(old.slots.contains_key(c));
            crate::owed::lemma_slot_known(h, cfg, run, units, i, c);
            assert(sents(w.ls[w.who[c]].acts) == sent_log(old.slots[c].q)) by {
                reveal(crate::owed::known);
            }
            assert(logs_ok(new, w2)) by {
                reveal(sends_told);
            }
            lemma_transmit_gapless(old, u, new, w);
        } else {
            crate::numbers::lemma_unit_silent(old, u, new, w);
            assert(gapless(Seq::<Seq<SpecOutPacket>>::empty())) by {
                reveal(gapless);
            }
        }
        reveal(led_next);
        let ls = led_of(run, units, k).0.ls;
        assert forall|j: int| 0 <= j < ls.len() implies gapless(sents((#[trigger] ls[j]).acts)) by {
            assert(ls[j].acts == w2.ls[j].acts);
        }
    }
}

/// Of the packets of a life's acts.
pub open spec fn no_gap(s: Seq<Pkt>) -> bool {
    forall|k: PacketKind, i: int| 0 <= i < nums(s, k).len() ==> #[trigger] nums(s, k)[i] == i
}

pub proof fn lemma_no_gap_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        no_gap(pkts(h, whole_of(run, units, k)[j])),
{
    hide(server_ok_run);
    let l = led_of(run, units, k).0.ls[j];
    let f = whole_of(run, units, k)[j];
    lemma_gapless_upto(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(strip(f) == strip(l.acts)) by {
        reveal(wholes);
    }
    lemma_blind_sealing(h, f, PacketKind::OneRtt, 0);
    lemma_blind_sealing(h, l.acts, PacketKind::OneRtt, 0);
    assert forall|z: PacketKind, i: int| 0 <= i < nums(pkts(h, f), z).len() implies #[trigger] nums(pkts(h, f), z)[i] == i by {
        lemma_acts_nums(h, l.acts, z);
        assert(gapless(sents(l.acts)));
        reveal(gapless);
    }
}

// =====================================================================================================================
// A number between two packets
// =====================================================================================================================

/// The `m`th packet of kind `k`.
proof fn lemma_num_at(s: Seq<Pkt>, k: PacketKind, m: int) -> (i: int)
    requires
        0 <= m < nums(s, k).len(),
    ensures
        0 <= i < s.len(),
        s[i].k == k,
        s[i].pn == nums(s, k)[m],
        nums(s.take(i), k).len() == m,
    decreases s.len(),
{
    let p = s.drop_last();
    if m < nums(p, k).len() {
        let i = lemma_num_at(p, k, m);
        assert(p.take(i) =~= s.take(i));
        i
    } else {
        assert(s.take(s.len() - 1) =~= p);
        s.len() - 1
    }
}

/// The place among its kind of the packet `i`.
proof fn lemma_num_of(s: Seq<Pkt>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        nums(s.take(i), s[i].k).len() < nums(s, s[i].k).len(),
        nums(s, s[i].k)[nums(s.take(i), s[i].k).len() as int] == s[i].pn,
    decreases s.len(),
{
    let p = s.drop_last();
    if i < p.len() {
        lemma_num_of(p, i);
        assert(p.take(i) =~= s.take(i));
    } else {
        assert(s.take(i) =~= p);
    }
}

proof fn lemma_nums_longer(s: Seq<Pkt>, i: int, j: int, k: PacketKind)
    requires
        0 <= i <= j <= s.len(),
    ensures
        nums(s.take(i), k).len() <= nums(s.take(j), k).len(),
    decreases j - i,
{
    if i < j {
        lemma_nums_longer(s, i, j - 1, k);
        assert(s.take(j).drop_last() =~= s.take(j - 1));
    }
}

/// A number between those of two packets that the acts `b` sent, which an ACK frame of `b` names, is that of a packet between them: `b` named it
/// (`master::named_between`), where `b` begins acts that skip no number.
pub proof fn lemma_heard_named(h: Seq<Ev>, b: Seq<Act>, rest: Seq<Act>, t: int, k: PacketKind, x: u64, p: int, q: int)
    requires
        0 <= t <= b.len(),
        heard_ack(b.take(t), k, x),
        !is_lost(b.take(t), k, pkts(h, b)[p].pn),
        no_gap(pkts(h, b + rest)),
        0 <= p < q < pkts(h, b).len(),
        pkts(h, b)[p].k == k && pkts(h, b)[q].k == k,
        pkts(h, b)[p].pn < x < pkts(h, b)[q].pn,
    ensures
        named_between(h, b, p, q),
{
    let s = pkts(h, b + rest);
    crate::judged_run::lemma_pkts_cat(h, b, rest);
    assert(s[p] == pkts(h, b)[p] && s[q] == pkts(h, b)[q]);
    let f = lemma_heard_frames(h, b.take(t), k, x);
    lemma_num_of(s, p);
    lemma_num_of(s, q);
    let (cp, cq) = (nums(s.take(p), k).len() as int, nums(s.take(q), k).len() as int);
    assert(cp == s[p].pn && cq == s[q].pn);
    let i = lemma_num_at(s, k, x as int);
    assert(s[i].pn == x);
    if i < p {
        lemma_nums_longer(s, i, p, k);
    }
    if q < i {
        lemma_nums_longer(s, q, i, k);
    }
    assert(p < i < q);
    assert(s[i] == pkts(h, b)[i]);
    assert(names_pkt(frames_in(h, b.take(t))[f].f, frames_in(h, b.take(t))[f].k, pkts(h, b)[i]));
}

} // verus!
