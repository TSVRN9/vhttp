//! What became of one packet of a datagram received (master clause E4): a packet that opens under a key the connection's log gives is entered in the
//! log, or the connection ended, or there is a reason for the drop (`met`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
#[cfg(verus_keep_ghost)]
use super::qs_drops::*;
use super::qs_opens::*;
#[cfg(verus_keep_ghost)]
use super::qs_step::feed_max;
#[cfg(verus_keep_ghost)]
use super::qs_ensures::qs_ensures_feed;
use super::qs_held::*;
#[cfg(verus_keep_ghost)]
use super::qs_heard::*;
#[cfg(verus_keep_ghost)]
use super::qs_kp::*;
#[cfg(verus_keep_ghost)]
use super::qs_link::rx_pkts;
#[cfg(verus_keep_ghost)]
use super::qs_step::receive_step;
use super::qs_taken::*;
use super::qs_view::*;
use crate::glue::*;
#[cfg(verus_keep_ghost)]
use crate::qsg::reads::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::{conn_rx_run, lemma_rx_run_quiet, lemma_rx_run_refl};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::{conn_step_on_datagram, conn_step_on_reset_candidate};
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::opened::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::{largest3, pipe_mid};
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes_flat::{heads, lemma_listed_placed, none_left, placed_all};
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::PassCx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::refusals::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::walk_order::*;
use quic::aead::*;
use quic::cid::LOCAL_CID_LEN;
use quic::conn::space_idx;
use quic::header::{rfc_header, SpecHeader};
use quic::protect::rfc_open;
use quic::datagram::{PathId, SpecPlain};
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::pipeline::rx_keys;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::{marked_pkts, rx_time};
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use tls::flight::Level;

verus! {

/// What the walk of `d` gives beside its packets: the key phase and the count of packets that failed, past the integrity limit (RFC 9001 §6.6).
pub open spec fn past_limit(o: SpecQuicServer, d: Seq<u8>, now: u64) -> bool {
    over_by(o, d, now)
}

/// Entry `i` of those that `listed_by` names, the packets that open and those in error, lies at `offs[i]` of `d`; and short of the integrity limit no other
/// packet that opens is left out.
#[verifier::opaque]
pub open spec fn walked_all(o: SpecQuicServer, d: Seq<u8>, now: u64, offs: Seq<nat>) -> bool {
    &&& placed_all(cx_of(o, d, now), 0, o.kp, listed_by(o, d, now), offs)
    &&& !past_limit(o, d, now) ==> none_left(cx_of(o, d, now), 0, o.kp, offs)
}

/// The first walk over `d` passed the integrity limit.
pub open spec fn first_over(o: SpecQuicServer, d: Seq<u8>, now: u64) -> bool {
    let r = rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
    rx_over(r.1, r.2)
}

/// Packet `i` of those that `opened_by` names lies at `offs[i]` of `d`, the packet in error at `stop`, and no other is left out (`walk_placed`).
#[verifier::opaque]
pub open spec fn walked(o: SpecQuicServer, d: Seq<u8>, now: u64, offs: Seq<nat>, stop: nat) -> bool {
    walk_placed(d, rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(o.h3s.conn)), o.kp, largest3(o.h3s.conn), opened_by(o, d, now), error_by(o, d, now),
        first_over(o, d, now), offs, stop)
}

/// The datagram `d` left out entry `i` of those listed, `p`, which opens there or is in error (`bad`), for one of `dropped_for`'s reasons. `took` marks the
/// entries that were processed.
pub open spec fn left_out(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain, bad: bool, took: Seq<bool>, offs: Seq<nat>, i: int) -> bool {
    let (c, all) = (o.h3s.conn, listed_by(o, d, now));
    &&& drops_by(o, n, d, path, now, took) && walked_all(o, d, now, offs) && offs == walk_offs(o, d, now)
    &&& 0 <= i < took.len() && offs[i] == off && all[i] == (p, bad) && !took[i]
    &&& dropped_for(c, n.h3s.conn, path, d.len() as usize, rx_time(c, now), heads(all).take(took.len() as int), took, i)
}

/// The entry `(q, b)` at the offset of the packet `p` is that packet, or it in error: `p` in error (`bad`) is listed by its header, and a 1-RTT one may be listed
/// so for breaking the rules of key updates (RFC 9001 §6.2, §6.4).
pub open spec fn entry_of(q: SpecPlain, b: bool, p: SpecPlain, bad: bool) -> bool {
    &&& !b ==> q == p && !bad
    &&& b ==> q == SpecPlain { frames: q.frames, ..p } && (bad || p.kind is OneRtt)
}

/// Why the packet `p` at `off` of `d`, which opens, or is in error (`bad`; `p` is its header then), is not in the log: the connection ended, or
/// it is to another connection ID than the datagram's first packet (RFC 9000 §12.2), or
/// past the integrity limit nothing more was opened (RFC 9001 §6.6), or it was left out for a reason.
#[verifier::opaque]
pub open spec fn unmet(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain, bad: bool) -> bool {
    ||| !(n.h3s.conn.v_phase_spec() is Open)
    ||| past_limit(o, d, now)
    ||| passed_by(d, off)
    ||| exists|q: SpecPlain, b: bool, took: Seq<bool>, offs: Seq<nat>, i: int| #[trigger] left_out(o, n, d, path, now, off, q, b, took, offs, i) && entry_of(q, b, p, bad)
}

/// The packet was entered in the log, or there is a reason why not.
#[verifier::opaque]
pub open spec fn met(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain, bad: bool) -> bool {
    !bad && got_pkts(n.log).skip(got_pkts(o.log).len() as int).contains(p) || unmet(o, n, d, path, now, off, p, bad)
}

#[verifier::spinoff_prover]
pub proof fn lemma_walked(o: SpecQuicServer, d: Seq<u8>, now: u64) -> (r: (Seq<nat>, nat))
    requires
        o.keys.len() == 3,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
    ensures
        walked(o, d, now, r.0, r.1),
{
    hide(rfc_open_datagram_kp);
    let c = o.h3s.conn;
    let x = lemma_walk_placed(d, rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(c)), o.kp, o.failed_lh, largest3(c), qs_nn(o), now, c.v_pto_spec());
    assert(walked(o, d, now, x.0, x.1)) by {
        reveal(walked);
    }
    (x.0, x.1)
}

/// The places of the packets that `d` lists (`walked_all`): the offsets that the log's entries for them name.
pub open spec fn walk_offs(o: SpecQuicServer, d: Seq<u8>, now: u64) -> Seq<nat> {
    quic::api_spec::passes_flat::listed_offs(cx_of(o, d, now), o.kp, o.failed_lh)
}

/// A packet marked is among those marked.
proof fn lemma_marked_has(ps: Seq<SpecPlain>, took: Seq<bool>, i: int)
    requires
        0 <= i < took.len(),
        took[i],
    ensures
        marked(ps, took).contains(ps[i]),
    decreases took.len(),
{
    let m = marked(ps, took.drop_last());
    if i < took.len() - 1 {
        lemma_marked_has(ps, took.drop_last(), i);
        let j = choose|j: int| 0 <= j < m.len() && m[j] == ps[i];
        if took.last() {
            assert(m.push(ps[took.len() - 1])[j] == ps[i]);
        }
    } else {
        assert(m.push(ps[i])[m.len() as int] == ps[i]);
    }
}

proof fn lemma_among_new(a: Seq<SpecPlain>, m: Seq<SpecPlain>, b: Seq<SpecPlain>, p: SpecPlain)
    requires
        (a + m).is_prefix_of(b),
        m.contains(p),
    ensures
        b.skip(a.len() as int).contains(p),
{
    let j = choose|j: int| 0 <= j < m.len() && m[j] == p;
    assert((a + m)[a.len() + j] == p);
    assert(b.skip(a.len() as int)[j] == p);
}

/// Short of the integrity limit every listed entry has its offset, and a packet that opens is at one of them.
pub proof fn lemma_walked_all(o: SpecQuicServer, d: Seq<u8>, now: u64) -> (offs: Seq<nat>)
    requires
        o.keys.len() == 3,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
    ensures
        walked_all(o, d, now, offs),
        offs == walk_offs(o, d, now),
{
    hide(rfc_open_datagram_kp);
    let w = cx_of(o, d, now);
    lemma_walk_by(o, d, now);
    let offs = lemma_listed_placed(w, o.kp, o.failed_lh);
    assert(walked_all(o, d, now, offs)) by {
        reveal(walked_all);
    }
    walk_offs(o, d, now)
}

/// The packet number space of the packet at `off` of `d`, by its header (RFC 9000 §17).
pub open spec fn kind_at(d: Seq<u8>, off: nat) -> PacketKind {
    match rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat) {
        Some(SpecHeader::Long { ty, .. }) => if ty is Initial {
            PacketKind::Initial
        } else {
            PacketKind::Handshake
        },
        _ => PacketKind::OneRtt,
    }
}

/// What a packet opens to, or its header in error, is of its header's kind; a header in error has no frames.
pub(super) proof fn lemma_kind_at(d: Seq<u8>, off: nat, k: PacketKind, key: SpecKeyPair, lg: Option<u64>)
    ensures
        match unprotected_at(d, off, k, key, lg) {
            Ok((Some(p), _)) => p.kind == kind_at(d, off),
            Ok((None, _)) => true,
            Err((_, h)) => h.kind == kind_at(d, off) && h.frames == Seq::<quic::frame::SpecFrame>::empty(),
        },
{
    hide(rfc_open);
}

/// What the packet at `off`, of `k`, is under the keys the walk tries for it.
pub open spec fn tries_at(o: SpecQuicServer, d: Seq<u8>, off: nat, k: PacketKind) -> Result<(Option<SpecPlain>, nat), (u64, SpecPlain)> {
    let (ks, lg) = (rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(o.h3s.conn)), largest3(o.h3s.conn)[space_idx(k)]);
    unprotected_at(d, off, k, keys_at(ks, o.kp, d, off, k, lg), lg)
}

/// The packet or header at `off` under the keys the walk tries.
proof fn lemma_same_packet(o: SpecQuicServer, d: Seq<u8>, off: nat, k: PacketKind, p: SpecPlain, c: u64, q: SpecPlain)
    requires
        match tries_at(o, d, off, k) {
            Ok((Some(x), _)) => x == p,
            Ok((None, _)) => false,
            Err((_, x)) => x == p,
        },
    ensures
        p.kind == kind_at(d, off),
        ({
            let (ks, lg) = (rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(o.h3s.conn)), largest3(o.h3s.conn));
            &&& opened_at(d, off, ks, o.kp, lg, q) && p.kind == k ==> q == p && tries_at(o, d, off, k) is Ok
            &&& refused_at(d, off, ks, o.kp, lg, c, q) && p.kind == k ==> q == SpecPlain { frames: Seq::empty(), ..p }
        }),
{
    hide(unprotected_at);
    hide(keys_at);
    let (ks, lg) = (rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(o.h3s.conn)), largest3(o.h3s.conn));
    let key = |x: PacketKind| keys_at(ks, o.kp, d, off, x, lg[space_idx(x)]);
    lemma_kind_at(d, off, k, key(k), lg[space_idx(k)]);
    lemma_kind_at(d, off, q.kind, key(q.kind), lg[space_idx(q.kind)]);
}

/// The packet `p` at `off` of `d`, or the header of one in error, that the walk's keys for `k` give, was met.
#[verifier::spinoff_prover]
proof fn lemma_met_here(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, k: PacketKind, p: SpecPlain, took: Seq<bool>, offs: Seq<nat>)
    requires
        o.keys.len() == 3,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        drops_by(o, n, d, path, now, took),
        walked_all(o, d, now, offs),
        offs == walk_offs(o, d, now),
        opens_at(d, off, rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(o.h3s.conn)), o.kp, largest3(o.h3s.conn), k),
        p.kind == k,
        match tries_at(o, d, off, k) {
            Ok((Some(x), _)) => x == p,
            Ok((None, _)) => false,
            Err((_, x)) => x == p,
        },
    ensures
        met(o, n, d, path, now, off, p, tries_at(o, d, off, k) is Err),
{
    reveal(met);
    reveal(unmet);
    let bad = tries_at(o, d, off, k) is Err;
    if n.h3s.conn.v_phase_spec() is Open && !past_limit(o, d, now) && !passed_by(d, off) {
        let i = lemma_listed_at(o, d, now, off, k, offs);
        lemma_judged_all(o, n, d, path, now, took);
        lemma_entry_at(o, d, now, off, k, p, offs, i);
        let (q, b) = listed_by(o, d, now)[i];
        if took[i] {
            lemma_met_took(o, n, d, path, now, took, i, p);
        } else {
            lemma_met_left(o, n, d, path, now, off, q, b, took, offs, i);
        }
    }
}

/// The listed entry at a packet that opens.
#[verifier::spinoff_prover]
proof fn lemma_listed_at(o: SpecQuicServer, d: Seq<u8>, now: u64, off: nat, k: PacketKind, offs: Seq<nat>) -> (i: int)
    requires
        walked_all(o, d, now, offs),
        opens_at(d, off, rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(o.h3s.conn)), o.kp, largest3(o.h3s.conn), k),
        !past_limit(o, d, now) && !passed_by(d, off),
    ensures
        0 <= i < offs.len() && offs[i] == off,
        offs.len() == listed_by(o, d, now).len(),
        placed_all(cx_of(o, d, now), 0, o.kp, listed_by(o, d, now), offs),
{
    hide(listed_by);
    hide(over_by);
    hide(cx_of);
    let ks = rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(o.h3s.conn));
    reveal(walked_all);
    lemma_cx_reads(o, d, now);
    lemma_at_offs(cx_of(o, d, now), o.kp, offs, off, k);
    choose|i: int| 0 <= i < offs.len() && offs[i] == off
}

proof fn lemma_cx_reads(o: SpecQuicServer, d: Seq<u8>, now: u64)
    ensures
        cx_of(o, d, now).d == d,
        cx_of(o, d, now).keys == rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(o.h3s.conn)),
        cx_of(o, d, now).largest == largest3(o.h3s.conn),
{
}

/// A packet that opens is at one of the offsets, none being left out.
proof fn lemma_at_offs(w: PassCx, kp: Option<quic::api_spec::p4d::SpecKeyPhase>, offs: Seq<nat>, off: nat, k: PacketKind)
    requires
        none_left(w, 0, kp, offs),
        opens_at(w.d, off, w.keys, kp, w.largest, k),
        !passed_by(w.d, off),
    ensures
        offs.contains(off),
{
}

/// Within the integrity limit an open connection judged the whole list, and took nothing in error.
#[verifier::spinoff_prover]
proof fn lemma_judged_all(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, took: Seq<bool>)
    requires
        drops_by(o, n, d, path, now, took),
        n.h3s.conn.v_phase_spec() is Open && !past_limit(o, d, now),
    ensures
        took.len() == listed_by(o, d, now).len(),
        forall|i: int| 0 <= i < took.len() && (#[trigger] listed_by(o, d, now)[i]).1 ==> !took[i],
{
    hide(listed_by);
    hide(over_by);
    assert forall|i: int| 0 <= i < took.len() && (#[trigger] listed_by(o, d, now)[i]).1 implies !took[i] by {
        assert(!took[i] || !listed_by(o, d, now)[i].1);
    }
}

/// An entry that was processed is in the log.
#[verifier::spinoff_prover]
proof fn lemma_met_took(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, took: Seq<bool>, i: int, p: SpecPlain)
    requires
        drops_by(o, n, d, path, now, took),
        0 <= i < took.len() && took[i],
        listed_by(o, d, now)[i].0 == p,
    ensures
        got_pkts(n.log).skip(got_pkts(o.log).len() as int).contains(p),
{
    hide(listed_by);
    hide(judged_by);
    let ps = heads(listed_by(o, d, now)).take(took.len() as int);
    assert(ps[i] == p) by {
        assert(took.len() <= listed_by(o, d, now).len()) by {
            reveal(judged_by);
        }
    }
    lemma_marked_has(ps, took, i);
    lemma_among_new(got_pkts(o.log), marked(ps, took), got_pkts(n.log), p);
}

/// An entry that was not processed, by an open connection, was left out.
#[verifier::spinoff_prover]
proof fn lemma_met_left(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, q: SpecPlain, b: bool, took: Seq<bool>, offs: Seq<nat>, i: int)
    requires
        drops_by(o, n, d, path, now, took),
        walked_all(o, d, now, offs),
        n.h3s.conn.v_phase_spec() is Open,
        0 <= i < took.len() && !took[i],
        offs[i] == off,
        offs == walk_offs(o, d, now),
        listed_by(o, d, now)[i] == (q, b),
    ensures
        left_out(o, n, d, path, now, off, q, b, took, offs, i),
{
    hide(listed_by);
    hide(over_by);
}

/// The entry listed at `off` is the packet that the walk's keys give there.
#[verifier::spinoff_prover]
proof fn lemma_entry_at(o: SpecQuicServer, d: Seq<u8>, now: u64, off: nat, k: PacketKind, p: SpecPlain, offs: Seq<nat>, i: int)
    requires
        placed_all(cx_of(o, d, now), 0, o.kp, listed_by(o, d, now), offs),
        0 <= i < offs.len() && offs[i] == off,
        p.kind == k,
        match tries_at(o, d, off, k) {
            Ok((Some(x), _)) => x == p,
            Ok((None, _)) => false,
            Err((_, x)) => x == p,
        },
    ensures
        entry_of(listed_by(o, d, now)[i].0, listed_by(o, d, now)[i].1, p, tries_at(o, d, off, k) is Err),
        listed_by(o, d, now)[i].1 ==> listed_by(o, d, now)[i].0.frames == Seq::<quic::frame::SpecFrame>::empty(),
{
    hide(unprotected_at);
    hide(keys_at);
    let c = o.h3s.conn;
    let (ks, lg) = (rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(c)), largest3(c));
    let (q, b) = listed_by(o, d, now)[i];
    lemma_kind_at(d, off, k, keys_at(ks, o.kp, d, off, k, lg[space_idx(k)]), lg[space_idx(k)]);
    lemma_kind_at(d, off, q.kind, keys_at(ks, o.kp, d, off, q.kind, lg[space_idx(q.kind)]), lg[space_idx(q.kind)]);
    if b {
        let code = choose|code: u64| #[trigger] refused_at(d, off, ks, o.kp, lg, code, q);
        lemma_same_packet(o, d, off, k, p, code, q);
    } else {
        assert(opened_at(d, off, ks, o.kp, lg, q));
        lemma_same_packet(o, d, off, k, p, 0, q);
    }
}

/// `receive` of an open connection: each packet of the datagram under a key that the connection's log gives and the RFC has it try (`lemma_key_tried`)
/// was met.
pub proof fn lemma_packet_met(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, k: PacketKind, key: SpecKeyPair, p: SpecPlain)
    requires
        o.h3s.conn.v_phase_spec() is Open,
        o.keys.len() == 3,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        drops_told(o, n, d, path, now),
        tried_at(o, d, off, k, key),
        largest3(o.h3s.conn)[space_idx(k)] == largest_got(o.log, k),
        packet_at(d, off),
        p.kind == k,
        match unprotected_at(d, off, k, key, largest_got(o.log, k)) {
            Ok((Some(x), _)) => x == p,
            Ok((None, _)) => false,
            Err((_, x)) => x == p,
        },
    ensures
        met(o, n, d, path, now, off, p, unprotected_at(d, off, k, key, largest_got(o.log, k)) is Err),
{
    hide(unprotected_at);
    lemma_opens_here(o, d, off, k, key);
    let took = choose|took: Seq<bool>| #[trigger] drops_by(o, n, d, path, now, took);
    assert(drops_by(o, n, d, path, now, took)) by {
        reveal(drops_told);
    }
    let offs = lemma_walked_all(o, d, now);
    lemma_met_here(o, n, d, path, now, off, k, p, took, offs);
}

/// `lemma_packet_met`, of any key the connection tries.
pub proof fn lemma_tried_met(q: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain, bad: bool)
    requires
        tries_it(q, d, off, p, bad),
        q.keys.len() == 3,
        q.h3s.conn.v_phase_spec() is Open,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        drops_told(q, n, d, path, now),
    ensures
        met(q, n, d, path, now, off, p, bad),
{
    hide(unprotected_at);
    reveal(tries_it);
    let key = choose|key: SpecKeyPair| #[trigger] tried_at(q, d, off, p.kind, key) && packet_at(d, off)
        && largest3(q.h3s.conn)[space_idx(p.kind)] == largest_got(q.log, p.kind) && match unprotected_at(d, off, p.kind, key,
        largest_got(q.log, p.kind)) {
        Ok((Some(x), _)) => x == p && !bad,
        Ok((None, _)) => false,
        Err((_, x)) => x == p && bad,
    };
    lemma_packet_met(q, n, d, path, now, off, p.kind, key, p);
}


} // verus!
