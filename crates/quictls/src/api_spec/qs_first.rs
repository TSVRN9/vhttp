//! The datagram that starts a connection (master clause E4): each packet of it that opens under the client's first Initial keys, the only ones there
//! are then, is in the connection's log, or there is a reason why not (`first_why`). `qs_drops.rs` and `qs_met.rs` have the later datagrams.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
use super::qs_drops::*;
use super::qs_heard::*;
use super::qs_held::*;
use super::qs_kp::*;
use super::qs_link::rx_pkts;
use super::qs_step::{accept_keys, accept_keys_ok, accepted_ok};
use super::qs_taken::*;
use super::qs_tls::*;
use super::qs_view::*;
use super::qs_where::judged_after;
use crate::cids::initial_od;
use crate::glue::*;
use crate::keys::rfc_initial_keys;
use crate::qsg::reads::*;
#[cfg(verus_keep_ghost)]
use quic::walk_own::*;
use quic::aead::*;
use quic::api_spec::conn_rx::conn_rx_run;
use quic::api_spec::conn_step::{conn_step_accept, conn_step_on_datagram};
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::conn_vocab::*;
use quic::api_spec::opened::*;
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::pipe_step::{accept_datagram_step, accept_mid};
use quic::api_spec::refusals::*;
use quic::api_spec::walk_order::*;
use quic::conn::space_idx;
use quic::datagram::{PathId, SpecPlain};
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::pipeline::rx_keys;
use quic::protect::*;
use quic::rfc_conn::{marked_pkts, rx_time};
use quic::tp::TransportParams;

verus! {

/// The Initial packet at `off` of `d` opens as `p` under the keys of the client's first Initial, or is in error there with the header `p` (`bad`).
#[verifier::opaque]
pub open spec fn first_shows(d: Seq<u8>, off: nat, p: SpecPlain, bad: bool) -> bool {
    &&& packet_at(d, off) && p.kind is Initial && initial_od(d) is Some
    &&& match unprotected_at(d, off, PacketKind::Initial, rfc_initial_keys(initial_od(d)->0), None) {
        Ok((Some(x), _)) => x == p && !bad,
        Ok((None, _)) => false,
        Err((_, x)) => x == p && bad,
    }
}

/// `p` opens in front of `off`.
pub open spec fn first_front(d: Seq<u8>, off: nat, p: SpecPlain) -> bool {
    exists|x: nat| x < off && #[trigger] first_shows(d, x, p, false)
}

/// A packet in error lies behind `off`: of those in error the last alone is judged (row gate-walk-errors).
pub open spec fn first_behind(d: Seq<u8>, off: nat) -> bool {
    exists|x: nat, q: SpecPlain| off < x && #[trigger] first_shows(d, x, q, true)
}

/// When `rx`, the first of the packets that the log has, all in front of `off`, were processed, and nothing was sent, the number `pn` was refused.
#[verifier::opaque]
pub open spec fn first_refused(log: Seq<TlsCall>, d: Seq<u8>, off: nat, pn: u64, rx: Seq<RxPkt>) -> bool {
    &&& rx.map_values(|x: RxPkt| x.p).is_prefix_of(got_pkts(log))
    &&& forall|i: int| 0 <= i < rx.len() ==> first_front(d, off, (#[trigger] rx[i]).p)
    &&& refused_for(rx, Seq::empty(), PacketKind::Initial, pn)
}

/// Why the packet `p` at `off` is not in the log: it is to another ID than the first (RFC 9000 §12.2), or from another (§7.2); it is in error (`bad`), and
/// so is one behind it; or its number was refused when its turn came (§12.3, §13.2.3), which for one in error is after all others of the datagram.
pub open spec fn first_why(log: Seq<TlsCall>, d: Seq<u8>, off: nat, p: SpecPlain, bad: bool) -> bool {
    ||| initial_od(d) != Some(p.dcid)
    ||| p.scid != scid_of(log)
    ||| bad && first_behind(d, off)
    ||| exists|rx: Seq<RxPkt>| #[trigger] first_refused(log, d, judged_after(d, off, bad), p.pn, rx)
}

pub open spec fn first_ok(log: Seq<TlsCall>, d: Seq<u8>, off: nat, p: SpecPlain, bad: bool) -> bool {
    !bad && got_pkts(log).contains(p) || first_why(log, d, off, p, bad)
}

/// Every packet of the datagram `d` that started the connection `n`, while that is open.
#[verifier::opaque]
pub open spec fn first_told(n: SpecQuicServer, d: Seq<u8>) -> bool {
    n.h3s.conn.v_phase_spec() is Open ==> forall|off: nat, p: SpecPlain, bad: bool| #[trigger] first_shows(d, off, p, bad) ==> first_ok(n.log, d, off, p, bad)
}

// ---- the walk --------------------------------------------------------------------------------------------------------------

pub open spec fn none3() -> Seq<Option<u64>> {
    seq![None, None, None]
}

/// The keys of the datagram: the first Initial's, and no others.
#[verifier::opaque]
spec fn first_keys(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>) -> bool {
    &&& ks.len() == 3 && ks[1] is None && ks[2] is None
    &&& initial_od(d) matches Some(od) && ks[0] == Some(rfc_initial_keys(od))
}

/// Under these keys `opened_at`, `refused_at` and `opens_at` are `first_shows`.
#[verifier::spinoff_prover]
proof fn lemma_shows(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, off: nat, p: SpecPlain, c: u64)
    requires
        first_keys(d, ks),
    ensures
        opened_at(d, off, ks, None, none3(), p) ==> first_shows(d, off, p, false),
        refused_at(d, off, ks, None, none3(), c, p) ==> first_shows(d, off, p, true),
        forall|bad: bool| #[trigger] first_shows(d, off, p, bad) ==> opens_at(d, off, ks, None, none3(), PacketKind::Initial),
        forall|bad: bool, q: SpecPlain, b: bool| #[trigger] first_shows(d, off, p, bad) && #[trigger] first_shows(d, off, q, b) ==> p == q && bad == b,
{
    hide(unprotected_at);
    hide(rfc_initial_keys);
    reveal(first_keys);
    reveal(first_shows);
}

/// What the accepting call did with the packets `ps` and the error `e` of `d`: those marked are the log's first, each other has a reason.
#[verifier::opaque]
spec fn first_run(c0: SpecConn, c: SpecConn, d: Seq<u8>, path: PathId, t: u64, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>) -> bool {
    let len = d.len() as usize;
    &&& took.len() == ps.len()
    &&& c.rx_log.map_values(|x: RxPkt| x.p) == marked(ps, took)
    &&& forall|i: int| 0 <= i < ps.len() && !#[trigger] took[i] ==> dropped_for(c0, c, path, len, t, ps, took, i)
    &&& e matches Some((_, h)) ==> dropped_for(c0, c, path, len, t, ps.push(h), took.push(false), ps.len() as int)
}

/// The connection just accepted for the packet `f`.
#[verifier::opaque]
spec fn first_conn(c0: SpecConn, path: PathId, f: SpecPlain) -> bool {
    &&& c0.rx_log.len() == 0 && c0.out_log.len() == 0
    &&& c0.live.live_i && c0.hs.hs_path == path && c0.v_has_path(path)
    &&& c0.hs.ids@.odcid == f.dcid && c0.hs.ids@.client_scid == f.scid
    &&& quic::conn::owed_ch(c0, path) == 0
}

proof fn lemma_no_ch(ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() <= ps.len(),
        forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i]).kind is Initial && quic::payload::frames_received(ps[i].frames, ps[i].kind),
    ensures
        took_ch(ps, took) == 0,
    decreases took.len(),
{
    if took.len() > 0 {
        lemma_no_ch(ps, took.drop_last());
        quic::api_spec::pipe_step::lemma_no_challenge(ps[took.len() - 1].frames);
    }
}

/// The reasons that are left for a packet of the first datagram.
#[verifier::spinoff_prover]
proof fn lemma_first_left(c0: SpecConn, c: SpecConn, path: PathId, len: usize, t: u64, f: SpecPlain, ps: Seq<SpecPlain>, took: Seq<bool>, i: int)
    requires
        first_conn(c0, path, f),
        len >= quic::codes::MIN_INITIAL_DATAGRAM,
        c.v_phase_spec() is Open,
        took.len() == ps.len(),
        0 <= i < ps.len(),
        ps[0].dcid == f.dcid,
        forall|j: int| 0 <= j < ps.len() ==> (#[trigger] ps[j]).kind is Initial && quic::payload::frames_received(ps[j].frames, ps[j].kind),
        dropped_for(c0, c, path, len, t, ps, took, i),
    ensures
        ps[i].dcid != f.dcid || ps[i].scid != f.scid || refused_for(marked_pkts(path, t, 0, ps, took.take(i)), Seq::empty(), PacketKind::Initial, ps[i].pn),
{
    reveal(first_conn);
    reveal(dropped_for);
    lemma_no_ch(ps, took.take(i));
    quic::api_spec::pipe_step::lemma_no_challenge(ps[i].frames);
    assert(c0.rx_log + marked_pkts(path, t, 0, ps, took.take(i)) =~= marked_pkts(path, t, 0, ps, took.take(i)));
    assert(c0.out_log =~= Seq::empty());
}

/// Each packet that `u` marks is one of `ps` before its end.
proof fn lemma_marked_is(path: PathId, t: u64, ps: Seq<SpecPlain>, u: Seq<bool>, x: int) -> (j: int)
    requires
        u.len() <= ps.len(),
        0 <= x < marked_pkts(path, t, 0, ps, u).len(),
    ensures
        0 <= j < u.len(),
        marked_pkts(path, t, 0, ps, u)[x].p == ps[j],
    decreases u.len(),
{
    let m = marked_pkts(path, t, 0, ps, u.drop_last());
    if u.last() && x == m.len() {
        u.len() - 1
    } else {
        lemma_marked_is(path, t, ps, u.drop_last(), x)
    }
}

proof fn lemma_marked_plain(path: PathId, t: u64, ps: Seq<SpecPlain>, u: Seq<bool>)
    ensures
        marked_pkts(path, t, 0, ps, u).map_values(|x: RxPkt| x.p) =~= marked(ps, u),
    decreases u.len(),
{
    if u.len() > 0 {
        lemma_marked_plain(path, t, ps, u.drop_last());
    }
}

proof fn lemma_marked_take(ps: Seq<SpecPlain>, u: Seq<bool>, i: int)
    requires
        0 <= i <= u.len(),
    ensures
        marked(ps, u.take(i)).is_prefix_of(marked(ps, u)),
    decreases u.len(),
{
    if i < u.len() {
        lemma_marked_take(ps, u.drop_last(), i);
        assert(u.drop_last().take(i) =~= u.take(i));
    } else {
        assert(u.take(i) =~= u);
    }
}

proof fn lemma_marked_in(ps: Seq<SpecPlain>, u: Seq<bool>, i: int)
    requires
        0 <= i < u.len(),
        u[i],
    ensures
        marked(ps, u).contains(ps[i]),
    decreases u.len(),
{
    let m = marked(ps, u.drop_last());
    if i < u.len() - 1 {
        lemma_marked_in(ps, u.drop_last(), i);
        let j = choose|j: int| 0 <= j < m.len() && m[j] == ps[i];
        if u.last() {
            assert(m.push(ps[u.len() - 1])[j] == ps[i]);
        }
    } else {
        assert(m.push(ps[i])[m.len() as int] == ps[i]);
    }
}

/// The packets that had their turn before packet `i` lie in front of `off`.
#[verifier::opaque]
spec fn in_front(d: Seq<u8>, off: nat, ps: Seq<SpecPlain>, i: int) -> bool {
    forall|j: int| 0 <= j < i ==> first_front(d, off, #[trigger] ps[j])
}

/// A number refused after the packets before packet `i`.
#[verifier::spinoff_prover]
proof fn lemma_first_number(log: Seq<TlsCall>, d: Seq<u8>, off: nat, path: PathId, t: u64, ps: Seq<SpecPlain>, took: Seq<bool>, i: int, pn: u64)
    requires
        0 <= i <= took.len() <= ps.len(),
        marked(ps, took).is_prefix_of(got_pkts(log)),
        in_front(d, off, ps, i),
        refused_for(marked_pkts(path, t, 0, ps, took.take(i)), Seq::empty(), PacketKind::Initial, pn),
    ensures
        first_refused(log, d, off, pn, marked_pkts(path, t, 0, ps, took.take(i))),
{
    reveal(first_refused);
    let rx = marked_pkts(path, t, 0, ps, took.take(i));
    lemma_marked_plain(path, t, ps, took.take(i));
    lemma_marked_take(ps, took, i);
    assert forall|x: int| 0 <= x < rx.len() implies first_front(d, off, (#[trigger] rx[x]).p) by {
        reveal(in_front);
        let j = lemma_marked_is(path, t, ps, took.take(i), x);
        assert(first_front(d, off, ps[j]));
    }
}

/// The walk's packets, by where they lie.
#[verifier::opaque]
spec fn first_walk(d: Seq<u8>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, offs: Seq<nat>, stop: nat) -> bool {
    &&& offs.len() == ps.len()
    &&& forall|i: int, j: int| 0 <= i < j < offs.len() ==> #[trigger] offs[i] < #[trigger] offs[j]
    &&& forall|i: int| 0 <= i < offs.len() ==> #[trigger] offs[i] < d.len()
    &&& forall|i: int| 0 <= i < ps.len() ==> first_shows(d, offs[i], #[trigger] ps[i], false)
    &&& forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i]).kind is Initial && quic::payload::frames_received(ps[i].frames, ps[i].kind)
    &&& e matches Some((_, h)) ==> first_shows(d, stop, h, true) && h.kind is Initial && quic::payload::frames_received(h.frames, h.kind)
    &&& forall|off: nat, p: SpecPlain, bad: bool| #[trigger] first_shows(d, off, p, bad) ==> offs.contains(off) || initial_od(d) != Some(p.dcid) || bad && e is Some && off <= stop
}

/// What the walk passes by is to another connection ID than the client's first Initial.
#[verifier::spinoff_prover]
proof fn lemma_first_passed(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, off: nat, p: SpecPlain, bad: bool)
    requires
        first_keys(d, ks),
        first_shows(d, off, p, bad),
        passed_by(d, off),
    ensures
        initial_od(d) != Some(p.dcid),
{
    hide(unprotected_at);
    hide(rfc_initial_keys);
    reveal(first_shows);
    reveal(quic::walk_own::first_id);
    lemma_dcid_at(d, off, PacketKind::Initial, rfc_initial_keys(initial_od(d)->0), None);
}

#[verifier::spinoff_prover]
proof fn lemma_first_walk(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, offs: Seq<nat>, stop: nat)
    requires
        first_keys(d, ks),
        walk_ok(d, ks, None, none3(), ps, e),
        walk_placed(d, ks, None, none3(), ps, e, false, offs, stop),
    ensures
        first_walk(d, ps, e, offs, stop),
{
    hide(opened_at);
    hide(refused_at);
    hide(opens_at);
    lemma_walk_wf(d, ks, None, none3(), ps, e);
    reveal(walk_placed);
    reveal(placed);
    reveal(stops_at);
    reveal(none_missed);
    assert forall|i: int| 0 <= i < ps.len() implies first_shows(d, offs[i], #[trigger] ps[i], false) && ps[i].kind is Initial by {
        lemma_shows(d, ks, offs[i], ps[i], 0);
        assert(ps[i].kind is Initial) by { reveal(first_shows); }
    }
    if let Some((c, h)) = e {
        lemma_shows(d, ks, stop, h, c);
        assert(h.kind is Initial) by { reveal(first_shows); }
    }
    assert forall|off: nat, p: SpecPlain, bad: bool| #[trigger] first_shows(d, off, p, bad) implies offs.contains(off) || initial_od(d) != Some(p.dcid) || bad && e is Some && off <= stop by {
        lemma_shows(d, ks, off, p, 0);
        assert(opens_at(d, off, ks, None, none3(), PacketKind::Initial));
        if passed_by(d, off) {
            lemma_first_passed(d, ks, off, p, bad);
        } else if !offs.contains(off) {
            let (c, h) = choose|c: u64, h: SpecPlain| #[trigger] refused_at(d, off, ks, None, none3(), c, h);
            lemma_shows(d, ks, off, h, c);
            assert(first_shows(d, off, h, true));
        }
    }
    reveal(first_walk);
}

/// Where the walk stands to the packet at `off`.
#[verifier::spinoff_prover]
proof fn lemma_first_at(d: Seq<u8>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, offs: Seq<nat>, stop: nat, off: nat, p: SpecPlain, bad: bool)
    -> (i: int)
    requires
        first_walk(d, ps, e, offs, stop),
        first_shows(d, off, p, bad),
        initial_od(d) == Some(p.dcid),
    ensures
        !bad ==> 0 <= i < ps.len() && ps[i] == p,
        bad ==> i == ps.len() && e is Some && (first_behind(d, off) || e->Some_0.1 == p),
        0 <= i <= ps.len(),
        in_front(d, judged_after(d, off, bad), ps, i),
{
    reveal(first_walk);
    reveal(in_front);
    let i = if offs.contains(off) { choose|i: int| 0 <= i < offs.len() && offs[i] == off } else { ps.len() as int };
    if offs.contains(off) {
        assert(first_shows(d, offs[i], ps[i], false));
        assert(ps[i] == p && !bad) by { reveal(first_shows); }
    } else {
        let h = e->Some_0.1;
        assert(first_shows(d, stop, h, true));
        if off == stop {
            assert(h == p) by { reveal(first_shows); }
        }
    }
    let y = judged_after(d, off, bad);
    assert forall|j: int| 0 <= j < i implies first_front(d, y, #[trigger] ps[j]) by {
        assert(offs[j] < y);
        assert(first_shows(d, offs[j], ps[j], false));
    }
    i
}

/// One packet.
#[verifier::spinoff_prover]
proof fn lemma_first_one(c0: SpecConn, c: SpecConn, log: Seq<TlsCall>, d: Seq<u8>, path: PathId, t: u64, f: SpecPlain, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    took: Seq<bool>, offs: Seq<nat>, stop: nat, off: nat, p: SpecPlain, bad: bool)
    requires
        first_conn(c0, path, f),
        first_run(c0, c, d, path, t, ps, e, took),
        first_walk(d, ps, e, offs, stop),
        quic::codes::MIN_INITIAL_DATAGRAM <= d.len() <= MAX_UDP_PAYLOAD,
        c.v_phase_spec() is Open,
        ps.len() > 0 && f == ps[0] || ps.len() == 0 && (e matches Some((_, h)) && f == h),
        initial_od(d) == Some(f.dcid),
        scid_of(log) == f.scid,
        marked(ps, took).is_prefix_of(got_pkts(log)),
        first_shows(d, off, p, bad),
    ensures
        first_ok(log, d, off, p, bad),
{
    if initial_od(d) != Some(p.dcid) {
        return;
    }
    let i = lemma_first_at(d, ps, e, offs, stop, off, p, bad);
    reveal(first_run);
    let len = d.len() as usize;
    if !bad {
        if took[i] {
            lemma_marked_in(ps, took, i);
            let m = marked(ps, took);
            let j = choose|j: int| 0 <= j < m.len() && m[j] == p;
            assert(got_pkts(log)[j] == p);
        } else {
            assert(forall|j: int| 0 <= j < ps.len() ==> (#[trigger] ps[j]).kind is Initial && quic::payload::frames_received(ps[j].frames, ps[j].kind)) by {
                reveal(first_walk);
            }
            lemma_first_left(c0, c, path, len, t, f, ps, took, i);
            if p.dcid == f.dcid && p.scid == f.scid {
                lemma_first_number(log, d, judged_after(d, off, bad), path, t, ps, took, i, p.pn);
            }
        }
    } else if !first_behind(d, off) {
        let (qs, tk) = (ps.push(p), took.push(false));
        assert(forall|j: int| 0 <= j < qs.len() ==> (#[trigger] qs[j]).kind is Initial && quic::payload::frames_received(qs[j].frames, qs[j].kind)) by {
            reveal(first_walk);
        }
        lemma_first_left(c0, c, path, len, t, f, qs, tk, i);
        assert(tk.take(i) =~= took.take(i));
        assert(took.take(i) =~= took);
        lemma_marked_push(path, t, ps, p, took);
        if p.dcid == f.dcid && p.scid == f.scid {
            lemma_first_number(log, d, judged_after(d, off, bad), path, t, ps, took, i, p.pn);
        }
    }
}

proof fn lemma_marked_push(path: PathId, t: u64, ps: Seq<SpecPlain>, h: SpecPlain, u: Seq<bool>)
    requires
        u.len() <= ps.len(),
    ensures
        marked_pkts(path, t, 0, ps.push(h), u) == marked_pkts(path, t, 0, ps, u),
    decreases u.len(),
{
    if u.len() > 0 {
        lemma_marked_push(path, t, ps, h, u.drop_last());
        assert(ps.push(h)[u.len() - 1] == ps[u.len() - 1]);
    }
}

// ---- the accepting call ----------------------------------------------------------------------------------------------------

#[verifier::spinoff_prover]
proof fn lemma_first_conn(f: SpecPlain, len: usize, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, c0: SpecConn)
    requires
        conn_step_accept(f, len, path, now, rand, tp, Some(c0)),
    ensures
        first_conn(c0, path, f),
        rec_tied(c0) && recs_plain(c0) && c0.v_phase_spec() is Open,
        len >= quic::codes::MIN_INITIAL_DATAGRAM,
{
    reveal(first_conn);
    unfold::lemma_unfold_v_has_path(c0, path);
    unfold::lemma_unfold_v_client_scid_spec(c0);
    unfold::lemma_unfold_v_odcid_spec(c0);
    unfold::lemma_unfold_v_out_log(c0);
}

/// `on_datagram` on what the walk opened (`qs_drops.rs`, of a connection just accepted).
#[verifier::spinoff_prover]
proof fn lemma_first_run(c0: SpecConn, c: SpecConn, f: SpecPlain, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>) -> (took: Seq<bool>)
    requires
        first_conn(c0, path, f),
        rec_tied(c0) && recs_plain(c0) && c0.v_phase_spec() is Open,
        c.v_phase_spec() is Open,
        walk_ok(d, ks, None, none3(), ps, e),
        conn_step_on_datagram(c0, c, path, d.len() as usize, ps, e, now, rand),
    ensures
        first_run(c0, c, d, path, rx_time(c0, now), ps, e, took),
{
    let (len, t) = (d.len() as usize, rx_time(c0, now));
    lemma_walk_wf(d, ks, None, none3(), ps, e);
    let took = crate::qsg::logrx::lemma_rx_took(c0, c, path, len, ps, e, now, rand);
    assert forall|i: int| 0 <= i < ps.len() && !#[trigger] took[i] implies dropped_for(c0, c, path, len, t, ps, took, i) by {
        lemma_dropped_why(c0, c, path, len, t, ps, e, took, i);
    }
    if let Some((code, h)) = e {
        lemma_error_why(c0, c, path, len, t, ps, code, h, took);
    }
    assert(c.rx_log.map_values(|x: RxPkt| x.p) == marked(ps, took)) by {
        reveal(first_conn);
        lemma_marked_plain(path, t, ps, took);
        assert(c.rx_log =~= marked_pkts(path, t, 0, ps, took));
    }
    reveal(first_run);
    took
}

/// What the accepting call says of the datagram.
#[verifier::opaque]
spec fn first_given(c0: SpecConn, c: SpecConn, f: SpecPlain, ks: Seq<Option<SpecKeyPair>>, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>, offs: Seq<nat>, stop: nat) -> bool {
    &&& conn_step_accept(f, d.len() as usize, path, now, rand, tp, Some(c0))
    &&& conn_step_on_datagram(c0, c, path, d.len() as usize, ps, e, now, rand)
    &&& ps.len() > 0 && f == ps[0] || ps.len() == 0 && (e matches Some((_, h)) && f == h)
    &&& initial_od(d) == Some(f.dcid)
    &&& walk_ok(d, ks, None, none3(), ps, e)
    &&& walk_placed(d, ks, None, none3(), ps, e, false, offs, stop)
    &&& first_keys(d, ks)
}

#[verifier::spinoff_prover]
proof fn lemma_first_given(k: Seq<Option<SpecKeyPair>>, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams)
    -> (r: (SpecConn, SpecPlain, Seq<SpecPlain>, Option<(u64, SpecPlain)>, Seq<nat>, nat))
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
        accept_keys_ok(d, k),
        d.len() <= MAX_UDP_PAYLOAD,
        k.len() == 3 && k[1] is None && k[2] is None,
    ensures
        first_given(r.0, c, r.1, rx_keys(k, false), d, path, now, rand, tp, r.2, r.3, r.4, r.5),
{
    hide(conn_step_on_datagram);
    hide(conn_step_accept);
    hide(rfc_open_datagram);
    hide(rfc_open_datagram_kp);
    hide(quic::header::rfc_long_header);
    hide(quic::conn::conn_accept_cids);
    hide(rfc_initial_keys);
    reveal(accept_datagram_step);
    let c0 = choose|c0: SpecConn| #[trigger] accept_mid(d, path, now, rand, tp, k, c0, c);
    let ks = rx_keys(k, false);
    let rx = rfc_open_datagram(d, ks, none3());
    let nn = k[0]->Some_0;
    let w = rfc_open_datagram_kp(d, ks, None, 0, none3(), nn, 0, 0);
    lemma_open_datagram_kp_none(d, ks, 0, none3(), nn, 0, 0);
    lemma_walk_opened(d, ks, None, 0, none3(), nn, 0, 0);
    let (offs, stop) = lemma_walk_placed(d, ks, None, 0, none3(), nn, 0, 0);
    crate::qsg::kp::lemma_rx_moved(d, ks, None, 0, none3(), nn, 0, 0);
    assert(!rx_over(w.1, w.2));
    assert(first_keys(d, ks)) by {
        reveal(accept_keys_ok);
        reveal(first_keys);
    }
    reveal(first_given);
    (c0, if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 }, rx.packets, rx.error, offs, stop)
}

/// The client's connection ID is the first packet's.
proof fn lemma_scid_on(c0: SpecConn, c: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(c0, c, path, len, ps, e, now, rand),
    ensures
        c.v_client_scid_spec() == c0.v_client_scid_spec(),
{
    unfold::lemma_unfold_v_client_scid_spec(c0);
    unfold::lemma_unfold_v_client_scid_spec(c);
}

/// The log `log` goes on from the accepting call's.
#[verifier::spinoff_prover]
proof fn lemma_first_all(k: Seq<Option<SpecKeyPair>>, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, log: Seq<TlsCall>)
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
        accept_keys_ok(d, k),
        d.len() <= MAX_UDP_PAYLOAD,
        k.len() == 3 && k[1] is None && k[2] is None,
        c.v_phase_spec() is Open,
        scid_of(log) == c.v_client_scid_spec(),
        rx_pkts(c).is_prefix_of(got_pkts(log)),
    ensures
        forall|off: nat, p: SpecPlain, bad: bool| #[trigger] first_shows(d, off, p, bad) ==> first_ok(log, d, off, p, bad),
{
    let (c0, f, ps, e, offs, stop) = lemma_first_given(k, c, d, path, now, rand, tp);
    let ks = rx_keys(k, false);
    let t = rx_time(c0, now);
    reveal(first_given);
    lemma_first_conn(f, d.len() as usize, path, now, rand, tp, c0);
    lemma_scid_on(c0, c, path, d.len() as usize, ps, e, now, rand);
    let took = lemma_first_run(c0, c, f, ks, d, path, now, rand, ps, e);
    lemma_first_walk(d, ks, ps, e, offs, stop);
    assert(scid_of(log) == f.scid) by {
        reveal(first_conn);
        unfold::lemma_unfold_v_client_scid_spec(c0);
    }
    assert(marked(ps, took) == rx_pkts(c)) by { reveal(first_run); }
    assert forall|off: nat, p: SpecPlain, bad: bool| #[trigger] first_shows(d, off, p, bad) implies first_ok(log, d, off, p, bad) by {
        lemma_first_one(c0, c, log, d, path, t, f, ps, e, took, offs, stop, off, p, bad);
    }
}

proof fn lemma_scid_ext(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
        a.len() > 1,
    ensures
        b.len() > 1,
        scid_of(b) == scid_of(a),
{
    reveal(log_ext);
    assert(b[1] == a[1]);
}

/// What `accept` says of its middle states: the connection past the datagram, and the log and phase that follow.
#[verifier::opaque]
spec fn first_mid(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, q: SpecQuicServer, k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer,
    s2: SpecQuicServer) -> bool {
    &&& accept_datagram_step(d, path, now, rand, tp, k, Some(c))
    &&& accept_keys_ok(d, k)
    &&& k.len() == 3 && k[1] is None && k[2] is None
    &&& s1.h3s.conn == c
    &&& born_logged(s1, d)
    &&& qs_kp_glue(s1, s2)
    &&& qs_kp_glue(s2, q)
}

#[verifier::spinoff_prover]
proof fn lemma_first_mid(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    -> (z: (Seq<Option<SpecKeyPair>>, SpecConn, SpecQuicServer, SpecQuicServer))
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        first_mid(d, path, now, r.conn, tp, q, z.0, z.1, z.2, z.3),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    reveal(first_mid);
    (k, c, s1, s2)
}

#[verifier::spinoff_prover]
proof fn lemma_first_log(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, q: SpecQuicServer, k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer,
    s2: SpecQuicServer)
    requires
        first_mid(d, path, now, rand, tp, q, k, c, s1, s2),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        c.v_phase_spec() is Open,
        scid_of(q.log) == c.v_client_scid_spec(),
        rx_pkts(c).is_prefix_of(got_pkts(q.log)),
{
    reveal(first_mid);
    assert(s1.log.len() > 1 && c.v_client_scid_spec() == scid_of(s1.log) && rx_pkts(c) == got_pkts(s1.log)) by {
        reveal(born_logged);
        reveal(first_entry);
        reveal(super::qs_link::pkts_told);
    }
    lemma_scid_ext(s1.log, s2.log);
    lemma_scid_ext(s2.log, q.log);
    lemma_pkts_ext(s1.log, s2.log);
    lemma_pkts_ext(s2.log, q.log);
}

/// `accept`: every packet of the datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_first_told(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
        d.len() <= MAX_UDP_PAYLOAD,
    ensures
        first_told(q, d),
{
    reveal(first_told);
    if q.h3s.conn.v_phase_spec() is Open {
        let (k, c, s1, s2) = lemma_first_mid(d, path, now, r, tp, q, ev);
        lemma_first_log(d, path, now, r.conn, tp, q, k, c, s1, s2);
        reveal(first_mid);
        lemma_first_all(k, c, d, path, now, r.conn, tp, q.log);
    }
}

} // verus!
