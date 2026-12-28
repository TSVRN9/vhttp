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
use crate::cids::initial_od;
use crate::glue::*;
use crate::keys::rfc_initial_keys;
use crate::qsg::reads::*;
#[cfg(verus_keep_ghost)]
use quic::walk_own::*;
use quic::aead::*;
use quic::api_spec::conn_rx::conn_rx_run;
use quic::api_spec::conn_step::{conn_step_accept, conn_step_on_datagram, conn_step_pass};
use quic::api_spec::passes::{lemma_first_none, lemma_passes_keep, lemma_passes_none, open_next_kp, pass_at, passes, PassCx};
use quic::api_spec::passes_flat::{all_over, pipe_told, heads, lemma_listed_placed, lemma_none_within, lemma_pipe_told, in_turns, none_left, placed_all};
use quic::api_spec::p4d::SpecKeyPhase;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::conn_vocab::*;
use quic::api_spec::opened::*;
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::pipe_step::{accept_counted, accept_cx, accept_datagram_step, accept_mid};
use quic::api_spec::refusals::*;
use quic::api_spec::walk_order::*;
use quic::conn::space_idx;
use quic::datagram::{plain_wf, PathId, SpecPlain};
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

/// When `rx`, the first of the packets that the log has, all in front of `off`, were processed, and nothing was sent, the number `pn` was refused.
#[verifier::opaque]
pub open spec fn first_refused(log: Seq<TlsCall>, d: Seq<u8>, off: nat, pn: u64, rx: Seq<RxPkt>) -> bool {
    &&& rx.map_values(|x: RxPkt| x.p).is_prefix_of(got_pkts(log))
    &&& forall|i: int| 0 <= i < rx.len() ==> first_front(d, off, (#[trigger] rx[i]).p)
    &&& refused_for(rx, Seq::empty(), PacketKind::Initial, pn)
}

/// Why the packet `p` at `off` is not in the log: it is to another ID than the first (RFC 9000 §12.2), or from another (§7.2); it is in error (`bad`), and
/// or its number was refused when its turn came (§12.3, §13.2.3).
pub open spec fn first_why(log: Seq<TlsCall>, d: Seq<u8>, off: nat, p: SpecPlain, bad: bool) -> bool {
    ||| initial_od(d) != Some(p.dcid)
    ||| p.scid != scid_of(log)
    ||| exists|rx: Seq<RxPkt>| #[trigger] first_refused(log, d, off, p.pn, rx)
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

/// What the accepting call did with the packets `ps` of `d`, those that open and those in error: the ones marked are the log's first, each other has a
/// reason.
#[verifier::opaque]
spec fn first_run(c0: SpecConn, c: SpecConn, d: Seq<u8>, path: PathId, t: u64, ps: Seq<SpecPlain>, took: Seq<bool>) -> bool {
    &&& took.len() == ps.len()
    &&& c.rx_log.map_values(|x: RxPkt| x.p) == marked(ps, took)
    &&& forall|i: int| 0 <= i < ps.len() && !#[trigger] took[i] ==> dropped_for(c0, c, path, d.len() as usize, t, ps, took, i)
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
        u[j],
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

/// The packets processed before packet `i` had its turn lie in front of `off`.
#[verifier::opaque]
spec fn in_front(d: Seq<u8>, off: nat, ps: Seq<SpecPlain>, took: Seq<bool>, i: int) -> bool {
    forall|j: int| 0 <= j < i && #[trigger] took[j] ==> first_front(d, off, ps[j])
}

/// A number refused after the packets before packet `i`.
proof fn lemma_first_number(log: Seq<TlsCall>, d: Seq<u8>, off: nat, path: PathId, t: u64, ps: Seq<SpecPlain>, took: Seq<bool>, i: int, pn: u64)
    requires
        0 <= i <= took.len() <= ps.len(),
        marked(ps, took).is_prefix_of(got_pkts(log)),
        in_front(d, off, ps, took, i),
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
        assert(took[j]);
    }
}

/// The datagram's packets, those that open and those in error (`bad`), by where they lie.
#[verifier::opaque]
spec fn first_walk(d: Seq<u8>, all: Seq<(SpecPlain, bool)>, offs: Seq<nat>) -> bool {
    &&& offs.len() == all.len()
    &&& forall|i: int, j: int| 0 <= i < j < offs.len() ==> #[trigger] offs[i] < #[trigger] offs[j]
    &&& forall|i: int| 0 <= i < all.len() ==> first_shows(d, offs[i], (#[trigger] all[i]).0, all[i].1)
    &&& forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).0.kind is Initial && quic::payload::frames_received(all[i].0.frames, all[i].0.kind)
    &&& forall|off: nat, p: SpecPlain, bad: bool| #[trigger] first_shows(d, off, p, bad) && initial_od(d) == Some(p.dcid) ==> offs.contains(off)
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

/// A listed packet or header at `off` is one that shows there, well formed.
#[verifier::spinoff_prover]
proof fn lemma_first_entry(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, off: nat, x: (SpecPlain, bool))
    requires
        first_keys(d, ks),
        first_id(d, x.0.dcid),
        if x.1 {
            exists|c: u64| #[trigger] refused_at(d, off, ks, None, none3(), c, x.0)
        } else {
            opened_at(d, off, ks, None, none3(), x.0)
        },
    ensures
        first_shows(d, off, x.0, x.1),
        x.0.kind is Initial && quic::payload::frames_received(x.0.frames, x.0.kind),
{
    hide(unprotected_at);
    hide(rfc_initial_keys);
    hide(keys_at);
    let p = x.0;
    let e: Option<(u64, SpecPlain)> = if x.1 {
        let c = choose|c: u64| #[trigger] refused_at(d, off, ks, None, none3(), c, p);
        lemma_shows(d, ks, off, p, c);
        Some((c, p))
    } else {
        lemma_shows(d, ks, off, p, 0);
        None
    };
    assert(p.kind is Initial) by {
        reveal(first_shows);
    }
    let ps: Seq<SpecPlain> = if x.1 { Seq::empty() } else { seq![p] };
    assert(walk_ok(d, ks, None, none3(), ps, e)) by {
        reveal(walk_ok);
        if x.1 {
            let c = (e->0).0;
            assert(refused_at(d, off, ks, None, none3(), c, p));
            assert(refused_in(d, ks, None, none3(), c, p));
        } else {
            assert(opened_in(d, ks, None, none3(), p));
        }
    }
    lemma_walk_wf(d, ks, None, none3(), ps, e);
    assert(plain_wf(p)) by {
        if !x.1 {
            assert(ps[0] == p);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_first_walk(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, all: Seq<(SpecPlain, bool)>, offs: Seq<nat>, w: quic::api_spec::passes::PassCx)
    requires
        first_keys(d, ks),
        w.d == d,
        w.keys == ks,
        w.largest == none3(),
        placed_all(w, 0, None, all, offs),
        none_left(w, 0, None, offs),
    ensures
        first_walk(d, all, offs),
{
    hide(opened_at);
    hide(refused_at);
    hide(opens_at);
    assert forall|i: int| 0 <= i < all.len() implies first_shows(d, offs[i], (#[trigger] all[i]).0, all[i].1) && all[i].0.kind is Initial
        && quic::payload::frames_received(all[i].0.frames, all[i].0.kind) by {
        lemma_first_entry(d, ks, offs[i], all[i]);
    }
    assert forall|off: nat, p: SpecPlain, bad: bool| #[trigger] first_shows(d, off, p, bad) && initial_od(d) == Some(p.dcid) implies offs.contains(off) by {
        lemma_shows(d, ks, off, p, 0);
        assert(opens_at(d, off, ks, None, none3(), PacketKind::Initial));
        if passed_by(d, off) {
            lemma_first_passed(d, ks, off, p, bad);
        }
    }
    reveal(first_walk);
}

/// Where the walk stands to the packet at `off`.
proof fn lemma_first_at(d: Seq<u8>, all: Seq<(SpecPlain, bool)>, offs: Seq<nat>, took: Seq<bool>, off: nat, p: SpecPlain, bad: bool)
    -> (i: int)
    requires
        first_walk(d, all, offs),
        first_shows(d, off, p, bad),
        initial_od(d) == Some(p.dcid),
        took.len() == all.len(),
        forall|j: int| 0 <= j < all.len() && (#[trigger] all[j]).1 ==> !took[j],
    ensures
        0 <= i < all.len(),
        all[i] == (p, bad),
        in_front(d, off, heads(all), took, i),
{
    reveal(first_walk);
    reveal(in_front);
    assert(offs.contains(off));
    let i = choose|i: int| 0 <= i < offs.len() && offs[i] == off;
    assert(first_shows(d, offs[i], all[i].0, all[i].1));
    assert(all[i].0 == p && all[i].1 == bad) by {
        reveal(first_shows);
    }
    assert forall|j: int| 0 <= j < i && #[trigger] took[j] implies first_front(d, off, heads(all)[j]) by {
        assert(!all[j].1);
        assert(offs[j] < off);
        assert(first_shows(d, offs[j], all[j].0, false));
    }
    i
}

/// One packet.
#[verifier::spinoff_prover]
proof fn lemma_first_one(c0: SpecConn, c: SpecConn, log: Seq<TlsCall>, d: Seq<u8>, path: PathId, t: u64, f: SpecPlain, all: Seq<(SpecPlain, bool)>,
    took: Seq<bool>, offs: Seq<nat>, off: nat, p: SpecPlain, bad: bool)
    requires
        first_conn(c0, path, f),
        first_run(c0, c, d, path, t, heads(all), took),
        first_walk(d, all, offs),
        forall|j: int| 0 <= j < all.len() && (#[trigger] all[j]).1 ==> !took[j],
        quic::codes::MIN_INITIAL_DATAGRAM <= d.len() <= MAX_UDP_PAYLOAD,
        c.v_phase_spec() is Open,
        all.len() > 0 && f == all[0].0,
        initial_od(d) == Some(f.dcid),
        scid_of(log) == f.scid,
        marked(heads(all), took).is_prefix_of(got_pkts(log)),
        first_shows(d, off, p, bad),
    ensures
        first_ok(log, d, off, p, bad),
{
    if initial_od(d) != Some(p.dcid) {
        return;
    }
    let ps = heads(all);
    reveal(first_run);
    let i = lemma_first_at(d, all, offs, took, off, p, bad);
    let len = d.len() as usize;
    assert(ps[i] == p);
    if took[i] {
        assert(!bad);
        lemma_marked_in(ps, took, i);
        let m = marked(ps, took);
        let j = choose|j: int| 0 <= j < m.len() && m[j] == p;
        assert(got_pkts(log)[j] == p);
        assert(!bad && got_pkts(log).contains(p));
    } else {
        assert(forall|j: int| 0 <= j < ps.len() ==> (#[trigger] ps[j]).kind is Initial && quic::payload::frames_received(ps[j].frames, ps[j].kind)) by {
            reveal(first_walk);
        }
        lemma_first_left(c0, c, path, len, t, f, ps, took, i);
        if p.dcid == f.dcid && p.scid == f.scid {
            lemma_first_number(log, d, off, path, t, ps, took, i, p.pn);
            assert(first_refused(log, d, off, p.pn, marked_pkts(path, t, 0, ps, took.take(i))));
        }
        assert(first_why(log, d, off, p, bad));
    }
}

// ---- the accepting call ----------------------------------------------------------------------------------------------------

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

/// What the accepting call says of the datagram: the connection just accepted for its first packet or header, and what the pipeline did with all of
/// them.
#[verifier::opaque]
spec fn first_given(c0: SpecConn, c: SpecConn, f: SpecPlain, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    all: Seq<(SpecPlain, bool)>, took: Seq<bool>, offs: Seq<nat>) -> bool {
    &&& conn_step_accept(f, d.len() as usize, path, now, rand, tp, Some(c0))
    &&& all.len() > 0 && f == all[0].0
    &&& initial_od(d) == Some(f.dcid)
    &&& c.v_client_scid_spec() == c0.v_client_scid_spec()
    &&& first_walk(d, all, offs)
    &&& forall|j: int| 0 <= j < all.len() && (#[trigger] all[j]).1 ==> !took[j]
}

/// The passes behind `m`, of some key phase at their end (there is none).
#[verifier::opaque]
spec fn passed(w: PassCx, m: SpecConn, off: nat, f: nat, c: SpecConn, f1: nat) -> bool {
    exists|kp1: Option<SpecKeyPhase>| #[trigger] passes(w, m, off, None, f, c, kp1, f1)
}

/// The connection that `accept_datagram` made before its first datagram.
#[verifier::spinoff_prover]
proof fn lemma_first_states(k: Seq<Option<SpecKeyPair>>, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams)
    -> (r: (SpecConn, nat))
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
    ensures
        accept_mid(d, path, now, rand, tp, k, r.0, c, r.1),
{
    hide(accept_mid);
    reveal(accept_datagram_step);
    let failed = choose|failed: nat| #[trigger] accept_counted(d, path, now, rand, tp, k, c, failed);
    reveal(accept_counted);
    let c0 = choose|c0: SpecConn| #[trigger] accept_mid(d, path, now, rand, tp, k, c0, c, failed);
    (c0, failed)
}

/// `on_datagram`'s pass over the accepting datagram from `c0`, and the passes behind it.
#[verifier::opaque]
spec fn passed_on(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c0: SpecConn, m: SpecConn, c: SpecConn,
    failed: nat) -> bool {
    let rx = rfc_open_datagram(d, rx_keys(k, false), none3());
    let f = if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 };
    &&& rx.packets.len() > 0 || rx.error is Some
    &&& conn_step_accept(f, d.len() as usize, path, now, rand, tp, Some(c0))
    &&& initial_od(d) == Some(f.dcid)
    &&& conn_step_on_datagram(c0, m, path, d.len() as usize, rx.packets, rx.error, now, rand)
    &&& conn_inv(m)
    &&& passed(accept_cx(d, path, now, rand, k, k[0]->Some_0), m, rx.end, accept_failed(d, k), c, failed)
}

/// Its pass over the datagram, and the passes behind that one.
#[verifier::spinoff_prover]
proof fn lemma_first_pass_of(k: Seq<Option<SpecKeyPair>>, c0: SpecConn, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, failed: nat)
    -> (m: SpecConn)
    requires
        accept_mid(d, path, now, rand, tp, k, c0, c, failed),
        k.len() == 3,
        k[0] is Some,
    ensures
        passed_on(d, path, now, rand, tp, k, c0, m, c, failed),
{
    hide(quic::header::rfc_long_header);
    hide(quic::conn::conn_accept_cids);
    hide(conn_step_on_datagram);
    hide(conn_step_accept);
    hide(rfc_open_datagram);
    hide(conn_inv);
    assert(seq![None::<u64>, None, None] =~= none3());
    let rx = rfc_open_datagram(d, rx_keys(k, false), none3());
    let (m, kp1, nn) = choose|m: SpecConn, kp1: Option<SpecKeyPhase>, nn: SpecKeyPair| conn_step_on_datagram(c0, m, path, d.len() as usize, rx.packets,
        rx.error, now, rand) && conn_inv(m) && #[trigger] passes(accept_cx(d, path, now, rand, k, nn), m, rx.end, None, accept_failed(d, k), c, kp1, failed);
    let w = accept_cx(d, path, now, rand, k, k[0]->Some_0);
    lemma_passes_none(accept_cx(d, path, now, rand, k, nn), w, m, rx.end, accept_failed(d, k), c, kp1, failed);
    reveal(passed);
    reveal(passed_on);
    m
}

/// What the listed datagram's entries are.
#[verifier::spinoff_prover]
proof fn lemma_first_entries(w: PassCx, k: Seq<Option<SpecKeyPair>>, c0: SpecConn, m: SpecConn, c: SpecConn, failed: nat, offs: Seq<nat>)
    requires
        k.len() == 3 && k[1] is None && k[2] is None,
        k[0] is Some,
        w == accept_cx(w.d, w.path, w.now, w.rand, k, k[0]->Some_0),
        first_keys(w.d, rx_keys(k, false)),
        w.d.len() <= MAX_UDP_PAYLOAD,
        placed_all(w, 0, None, in_turns(w, rfc_open_datagram(w.d, rx_keys(k, false), none3()), None, accept_failed(w.d, k)), offs),
        none_left(w, 0, None, offs),
        passed(w, m, rfc_open_datagram(w.d, rx_keys(k, false), none3()).end, accept_failed(w.d, k), c, failed),
        ({
            let rx = rfc_open_datagram(w.d, rx_keys(k, false), none3());
            &&& rx.packets.len() > 0 || rx.error is Some
            &&& conn_step_on_datagram(c0, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand)
        }),
    ensures
        ({
            let rx = rfc_open_datagram(w.d, rx_keys(k, false), none3());
            let all = in_turns(w, rx, None, accept_failed(w.d, k));
            &&& all.len() > 0
            &&& all[0].0 == if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 }
            &&& c.v_client_scid_spec() == c0.v_client_scid_spec()
            &&& first_walk(w.d, all, offs)
        }),
{
    hide(in_turns);
    hide(placed_all);
    hide(none_left);
    hide(rfc_open_datagram);
    hide(conn_step_on_datagram);
    let ks = rx_keys(k, false);
    let rx = rfc_open_datagram(w.d, ks, none3());
    let all = in_turns(w, rx, None, accept_failed(w.d, k));
    assert(ks.len() == 3 && w.keys == ks && w.largest == none3());
    lemma_first_heads(w, rx, accept_failed(w.d, k), all);
    lemma_first_walk(w.d, ks, all, offs, w);
    assert(rfc_open_datagram(w.d, w.keys, w.largest) == rx) by {
        assert(seq![None::<u64>, None, None] =~= none3());
    }
    lemma_first_scid(w, c0, m, c, rx.end, accept_failed(w.d, k), failed);
}

/// What the pipeline did with the listed datagram from the connection `c0`.
#[verifier::opaque]
spec fn piped(c0: SpecConn, c: SpecConn, f: SpecPlain, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, all: Seq<(SpecPlain, bool)>,
    took: Seq<bool>, offs: Seq<nat>) -> bool {
    &&& conn_step_accept(f, d.len() as usize, path, now, rand, tp, Some(c0))
    &&& all.len() > 0 && f == all[0].0
    &&& initial_od(d) == Some(f.dcid)
    &&& c.v_client_scid_spec() == c0.v_client_scid_spec()
    &&& first_walk(d, all, offs)
    &&& pipe_told(c0, c, path, d.len() as usize, rx_time(c0, now), all, took)
    &&& took.len() == all.len()
}

/// The accepted connection, and what the pipeline did with the listed datagram.
#[verifier::spinoff_prover]
proof fn lemma_first_pipe(k: Seq<Option<SpecKeyPair>>, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams)
    -> (r: (SpecConn, SpecPlain, Seq<(SpecPlain, bool)>, Seq<bool>, Seq<nat>))
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
        accept_keys_ok(d, k),
        d.len() <= MAX_UDP_PAYLOAD,
        k.len() == 3 && k[1] is None && k[2] is None,
        c.v_phase_spec() is Open,
    ensures
        piped(r.0, c, r.1, d, path, now, rand, tp, r.2, r.3, r.4),
{
    let (c0, failed) = lemma_first_states(k, c, d, path, now, rand, tp);
    assert(k[0] is Some) by {
        reveal(accept_keys_ok);
    }
    let m = lemma_first_pass_of(k, c0, c, d, path, now, rand, tp, failed);
    lemma_first_of_pass(k, c0, m, c, d, path, now, rand, tp, failed)
}

/// The list of the accepting datagram, and what became of its entries.
#[verifier::spinoff_prover]
proof fn lemma_first_of_pass(k: Seq<Option<SpecKeyPair>>, c0: SpecConn, m: SpecConn, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>,
    tp: TransportParams, failed: nat) -> (r: (SpecConn, SpecPlain, Seq<(SpecPlain, bool)>, Seq<bool>, Seq<nat>))
    requires
        passed_on(d, path, now, rand, tp, k, c0, m, c, failed),
        accept_keys_ok(d, k),
        d.len() <= MAX_UDP_PAYLOAD,
        k.len() == 3 && k[1] is None && k[2] is None,
        k[0] is Some,
        c.v_phase_spec() is Open,
    ensures
        piped(r.0, c, r.1, d, path, now, rand, tp, r.2, r.3, r.4),
{
    hide(conn_step_accept);
    hide(rfc_open_datagram);
    hide(in_turns);
    hide(quic::api_spec::conn_step::conn_step_pass);
    hide(none3);
    reveal(passed_on);
    let ks = rx_keys(k, false);
    let rx = rfc_open_datagram(d, ks, none3());
    let f = if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 };
    lemma_first_conn(f, d.len() as usize, path, now, rand, tp, c0);
    lemma_first_keys_of(d, k);
    let w = accept_cx(d, path, now, rand, k, k[0]->Some_0);
    let (offs, took) = lemma_first_list_facts(w, k, c0, m, c, failed);
    let all = in_turns(w, rx, None, accept_failed(d, k));
    lemma_piped(c0, c, f, d, path, now, rand, tp, all, took, offs);
    (c0, f, all, took, offs)
}

proof fn lemma_first_keys_of(d: Seq<u8>, k: Seq<Option<SpecKeyPair>>)
    requires
        accept_keys_ok(d, k),
        k.len() == 3 && k[1] is None && k[2] is None,
        k[0] is Some,
    ensures
        first_keys(d, rx_keys(k, false)),
{
    reveal(accept_keys_ok);
    reveal(first_keys);
}

/// `piped` from its parts.
proof fn lemma_piped(c0: SpecConn, c: SpecConn, f: SpecPlain, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    all: Seq<(SpecPlain, bool)>, took: Seq<bool>, offs: Seq<nat>)
    requires
        conn_step_accept(f, d.len() as usize, path, now, rand, tp, Some(c0)),
        all.len() > 0 && f == all[0].0,
        initial_od(d) == Some(f.dcid),
        c.v_client_scid_spec() == c0.v_client_scid_spec(),
        first_walk(d, all, offs),
        pipe_told(c0, c, path, d.len() as usize, rx_time(c0, now), all, took),
        took.len() == all.len(),
    ensures
        piped(c0, c, f, d, path, now, rand, tp, all, took, offs),
{
    hide(conn_step_accept);
    hide(pipe_told);
    hide(first_walk);
    reveal(piped);
}

/// The list itself: the walk's places, and what the pipeline did with its entries.
#[verifier::spinoff_prover]
proof fn lemma_first_list_facts(w: PassCx, k: Seq<Option<SpecKeyPair>>, c0: SpecConn, m: SpecConn, c: SpecConn, failed: nat) -> (r: (Seq<nat>, Seq<bool>))
    requires
        k.len() == 3 && k[1] is None && k[2] is None,
        k[0] is Some,
        w == accept_cx(w.d, w.path, w.now, w.rand, k, k[0]->Some_0),
        first_keys(w.d, rx_keys(k, false)),
        w.d.len() <= MAX_UDP_PAYLOAD,
        rec_tied(c0) && recs_plain(c0) && c0.v_phase_spec() is Open,
        c.v_phase_spec() is Open,
        ({
            let rx = rfc_open_datagram(w.d, rx_keys(k, false), none3());
            &&& rx.packets.len() > 0 || rx.error is Some
            &&& conn_step_on_datagram(c0, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand)
            &&& conn_inv(m)
            &&& passed(w, m, rx.end, accept_failed(w.d, k), c, failed)
        }),
    ensures
        ({
            let rx = rfc_open_datagram(w.d, rx_keys(k, false), none3());
            let all = in_turns(w, rx, None, accept_failed(w.d, k));
            &&& all.len() > 0
            &&& all[0].0 == if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 }
            &&& c.v_client_scid_spec() == c0.v_client_scid_spec()
            &&& first_walk(w.d, all, r.0)
            &&& r.1.len() == all.len()
            &&& pipe_told(c0, c, w.path, w.d.len() as usize, rx_time(c0, w.now), all, r.1)
        }),
{
    hide(conn_step_on_datagram);
    hide(rfc_open_datagram);
    hide(pipe_told);
    hide(in_turns);
    hide(conn_inv);
    let (offs, took) = lemma_first_listed(w, k, c0, m, c, failed);
    lemma_first_entries(w, k, c0, m, c, failed, offs);
    (offs, took)
}

/// The middle states of `accept_datagram`, and what a walk over the whole datagram says.
#[verifier::spinoff_prover]
proof fn lemma_first_given(k: Seq<Option<SpecKeyPair>>, c: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams)
    -> (r: (SpecConn, SpecPlain, Seq<(SpecPlain, bool)>, Seq<bool>, Seq<nat>))
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
        accept_keys_ok(d, k),
        d.len() <= MAX_UDP_PAYLOAD,
        k.len() == 3 && k[1] is None && k[2] is None,
        c.v_phase_spec() is Open,
    ensures
        first_given(r.0, c, r.1, d, path, now, rand, tp, r.2, r.3, r.4),
        first_conn(r.0, path, r.1),
        d.len() >= quic::codes::MIN_INITIAL_DATAGRAM,
        first_run(r.0, c, d, path, rx_time(r.0, now), heads(r.2), r.3),
{
    hide(conn_step_accept);
    hide(pipe_told);
    let (c0, f, all, took, offs) = lemma_first_pipe(k, c, d, path, now, rand, tp);
    reveal(piped);
    lemma_first_conn(f, d.len() as usize, path, now, rand, tp, c0);
    lemma_first_run_of(c0, c, d, path, rx_time(c0, now), f, all, took);
    reveal(first_given);
    (c0, f, all, took, offs)
}

proof fn lemma_first_heads(w: PassCx, rx: SpecRx, f: nat, all: Seq<(SpecPlain, bool)>)
    requires
        all == in_turns(w, rx, None, f),
        rx.packets.len() > 0 || rx.error is Some,
    ensures
        all.len() > 0,
        all[0].0 == if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 },
{
}

/// What the pipeline's account says of the accepting datagram.
#[verifier::spinoff_prover]
proof fn lemma_first_run_of(c0: SpecConn, c: SpecConn, d: Seq<u8>, path: PathId, t: u64, f: SpecPlain, all: Seq<(SpecPlain, bool)>, took: Seq<bool>)
    requires
        first_conn(c0, path, f),
        pipe_told(c0, c, path, d.len() as usize, t, all, took),
        took.len() == all.len(),
        c.v_phase_spec() is Open,
    ensures
        first_run(c0, c, d, path, t, heads(all), took),
        forall|i: int| 0 <= i < all.len() && (#[trigger] all[i]).1 ==> !took[i],
{
    reveal(first_conn);
    reveal(first_run);
    let ps = heads(all);
    assert(ps.take(took.len() as int) =~= ps);
    lemma_first_marked(c0, c, path, t, ps, took);
    assert forall|i: int| 0 <= i < all.len() && (#[trigger] all[i]).1 implies !took[i] by {
        assert(!took[i] || !all[i].1);
    }
}

proof fn lemma_first_marked(c0: SpecConn, c: SpecConn, path: PathId, t: u64, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        c0.rx_log.len() == 0 && c0.out_log.len() == 0,
        c.rx_log == c0.rx_log + marked_pkts(path, t, c0.out_log.len(), ps, took),
    ensures
        c.rx_log.map_values(|x: RxPkt| x.p) == marked(ps, took),
{
    lemma_marked_plain(path, t, ps, took);
    assert(c.rx_log =~= marked_pkts(path, t, 0, ps, took));
}

/// What the pipeline did with the listed datagram, and where each of its entries lies.
#[verifier::spinoff_prover]
proof fn lemma_first_listed(w: PassCx, k: Seq<Option<SpecKeyPair>>, c0: SpecConn, m: SpecConn, c: SpecConn, failed: nat) -> (r: (Seq<nat>, Seq<bool>))
    requires
        k.len() == 3,
        k[0] is Some,
        w == accept_cx(w.d, w.path, w.now, w.rand, k, k[0]->Some_0),
        w.d.len() <= MAX_UDP_PAYLOAD,
        rec_tied(c0) && recs_plain(c0) && c0.v_phase_spec() is Open,
        c.v_phase_spec() is Open,
        ({
            let rx = rfc_open_datagram(w.d, rx_keys(k, false), none3());
            &&& rx.packets.len() > 0 || rx.error is Some
            &&& conn_step_on_datagram(c0, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand)
            &&& conn_inv(m)
            &&& passed(w, m, rx.end, accept_failed(w.d, k), c, failed)
        }),
    ensures
        ({
            let rx = rfc_open_datagram(w.d, rx_keys(k, false), none3());
            let all = in_turns(w, rx, None, accept_failed(w.d, k));
            &&& placed_all(w, 0, None, all, r.0)
            &&& none_left(w, 0, None, r.0)
            &&& r.1.len() == all.len()
            &&& pipe_told(c0, c, w.path, w.d.len() as usize, rx_time(c0, w.now), all, r.1)
        }),
{
    hide(placed_all);
    hide(none_left);
    hide(conn_step_on_datagram);
    hide(rfc_open_datagram);
    hide(rfc_open_datagram_kp);
    hide(passes);
    hide(pipe_told);
    hide(in_turns);
    hide(conn_inv);
    let rx = rfc_open_datagram(w.d, rx_keys(k, false), none3());
    let f0 = accept_failed(w.d, k);
    reveal(passed);
    let kp1 = choose|kp1: Option<SpecKeyPhase>| #[trigger] passes(w, m, rx.end, None, f0, c, kp1, failed);
    lemma_first_rx(w, k);
    let offs = lemma_listed_placed(w, None, 0);
    let took = lemma_pipe_told(w, c0, m, c, rx, None, None, f0, kp1, failed);
    (offs, took)
}

/// The accepting datagram's first walk, as the passes and their list start from it.
#[verifier::spinoff_prover]
proof fn lemma_first_rx(w: PassCx, k: Seq<Option<SpecKeyPair>>)
    requires
        k.len() == 3,
        k[0] is Some,
        w == accept_cx(w.d, w.path, w.now, w.rand, k, k[0]->Some_0),
        w.d.len() <= MAX_UDP_PAYLOAD,
    ensures
        ({
            let rx = rfc_open_datagram(w.d, rx_keys(k, false), none3());
            let r = rfc_open_datagram_kp(w.d, w.keys, None, 0, w.largest, w.nn, w.now, w.pto);
            &&& w.keys == rx_keys(k, false) && w.largest == none3() && w.keys.len() == 3 && w.largest.len() == 3
            &&& r.0 == rx && r.1 is None && r.2 == accept_failed(w.d, k)
            &&& walk_ok(w.d, w.keys, None, w.largest, rx.packets, rx.error)
            &&& quic::api_spec::passes::first_ok(w.d, rx)
            &&& rx.end < w.d.len() ==> rx.end > 0
            &&& !all_over(w, rx.end, None, accept_failed(w.d, k))
            &&& !rx_over(None::<SpecKeyPhase>, accept_failed(w.d, k))
        }),
{
    hide(rfc_open_datagram);
    hide(rfc_open_datagram_kp);
    let (d, ks) = (w.d, w.keys);
    assert(ks == rx_keys(k, false) && w.largest == none3());
    let rx = rfc_open_datagram(d, ks, none3());
    let nn = k[0]->Some_0;
    let f0 = accept_failed(d, k);
    lemma_open_datagram_kp_none(d, ks, 0, none3(), nn, w.now, 0);
    lemma_open_datagram_kp_none_eq(d, ks, 0, none3(), nn, w.now, 0, nn, 0, 0);
    let r = rfc_open_datagram_kp(d, ks, None, 0, none3(), nn, w.now, 0);
    assert(r.0 == rx && r.1 is None && r.2 == f0) by {
        reveal(accept_failed);
    }
    lemma_walk_opened(d, ks, None, 0, none3(), nn, w.now, 0);
    crate::qsg::accept::lemma_accept_failed_le(d, k);
    lemma_first_none(d, ks, none3());
    lemma_first_end(w, rx);
    lemma_none_within(w, rx.end, f0);
}

/// Where the first walk ended, if before the datagram's end, is past its start.
proof fn lemma_first_end(w: PassCx, rx: SpecRx)
    requires
        w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
        rx == rfc_open_datagram_kp(w.d, w.keys, None, 0, w.largest, w.nn, w.now, w.pto).0,
    ensures
        rx.end < w.d.len() ==> rx.end > 0,
{
    hide(rfc_open_datagram_kp);
    let q = lemma_walk_placed(w.d, w.keys, None, 0, w.largest, w.nn, w.now, w.pto);
}

/// The client's connection ID is the first packet's: no pass changes it.
#[verifier::spinoff_prover]
proof fn lemma_first_scid(w: PassCx, c0: SpecConn, m: SpecConn, c: SpecConn, off: nat, f: nat, f1: nat)
    requires
        w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
        passed(w, m, off, f, c, f1),
        ({
            let rx = rfc_open_datagram(w.d, w.keys, w.largest);
            conn_step_on_datagram(c0, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand)
        }),
    ensures
        c.v_client_scid_spec() == c0.v_client_scid_spec(),
{
    hide(rfc_open_datagram);
    hide(passes);
    reveal(passed);
    let kp1 = choose|kp1: Option<SpecKeyPhase>| #[trigger] passes(w, m, off, None, f, c, kp1, f1);
    let rx = rfc_open_datagram(w.d, w.keys, w.largest);
    quic::api_spec::open_kinds::lemma_open_datagram_kinds(w.d, w.keys, w.largest);
    assert(conn_step_pass(c0, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand, true)) by {
        reveal(conn_step_on_datagram);
    }
    crate::qsg::pipe::lemma_pass_grown(c0, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand, true, w.keys);
    crate::qsg::pipe::lemma_kept_g_refl(c0, 0);
    let g = quic::crypto_count::plains_crypto(rx.packets);
    let inv = |x: SpecConn| x.v_client_scid_spec() == c0.v_client_scid_spec();
    assert forall|a: SpecConn, z: nat, kq: Option<SpecKeyPhase>, h: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, kq, h, b) implies inv(b) by {
        let r = open_next_kp(w, z, kq, h);
        quic::api_spec::open_kinds::lemma_next_kinds(w, z, kq, h);
        crate::qsg::pipe::lemma_pass_grown(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false, w.keys);
    }
    lemma_passes_keep(w, m, off, None, f, c, kp1, f1, inv);
}

/// The log `log` goes on from the accepting call's.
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
    let (c0, f, all, took, offs) = lemma_first_given(k, c, d, path, now, rand, tp);
    let t = rx_time(c0, now);
    reveal(first_given);
    lemma_first_conn(f, d.len() as usize, path, now, rand, tp, c0);
    assert(scid_of(log) == f.scid) by {
        reveal(first_conn);
        unfold::lemma_unfold_v_client_scid_spec(c0);
    }
    assert(marked(heads(all), took) == rx_pkts(c)) by {
        reveal(first_run);
    }
    assert forall|off: nat, p: SpecPlain, bad: bool| #[trigger] first_shows(d, off, p, bad) implies first_ok(log, d, off, p, bad) by {
        lemma_first_one(c0, c, log, d, path, t, f, all, took, offs, off, p, bad);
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
