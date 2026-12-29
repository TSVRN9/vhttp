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
    let r = rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
    rx_over(r.1, r.2)
}

/// Packet `i` of those that `opened_by` names lies at `offs[i]` of `d`, the packet in error at `stop`, and no other is left out (`walk_placed`).
#[verifier::opaque]
pub open spec fn walked(o: SpecQuicServer, d: Seq<u8>, now: u64, offs: Seq<nat>, stop: nat) -> bool {
    walk_placed(d, rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(o.h3s.conn)), o.kp, largest3(o.h3s.conn), opened_by(o, d, now), error_by(o, d, now),
        past_limit(o, d, now), offs, stop)
}

/// The datagram `d` left out packet `i` of those that open, `p`, for one of `dropped_for`'s reasons. `took` marks the packets before it that were entered.
pub open spec fn left_out(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain, took: Seq<bool>, offs: Seq<nat>, stop: nat, i: int) -> bool {
    let (c, ps) = (o.h3s.conn, opened_by(o, d, now));
    &&& drops_by(o, n, d, path, now, took) && walked(o, d, now, offs, stop) && offs == walk_offs(o, d, now)
    &&& 0 <= i < ps.len() && offs[i] == off && ps[i] == p && !took[i]
    &&& dropped_for(c, n.h3s.conn, path, d.len() as usize, rx_time(c, now), ps, took, i)
}

/// The walk of `d` kept a packet in error, `h`, at `stop`, which was dropped for one of the reasons too.
pub open spec fn error_out(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, h: SpecPlain, took: Seq<bool>, offs: Seq<nat>, stop: nat) -> bool {
    let (c, ps) = (o.h3s.conn, opened_by(o, d, now));
    &&& drops_by(o, n, d, path, now, took) && walked(o, d, now, offs, stop) && offs == walk_offs(o, d, now)
    &&& error_by(o, d, now) matches Some((_, e)) && e == h
    &&& dropped_for(c, n.h3s.conn, path, d.len() as usize, rx_time(c, now), ps.push(h), took.push(false), ps.len() as int)
}

/// Why the packet `p` at `off` of `d`, which opens, or is in error (`bad`; `p` is its header then), is not in the log: the connection ended, or
/// it is to another connection ID than the datagram's first packet (RFC 9000 §12.2), or
/// past the integrity limit nothing more was opened (RFC 9001 §6.6), or it was left out for a reason, or it is the packet in error that was; or it is
/// in error and another one behind it is: of these the last alone is judged (row gate-walk-errors).
#[verifier::opaque]
pub open spec fn unmet(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain, bad: bool) -> bool {
    ||| !(n.h3s.conn.v_phase_spec() is Open)
    ||| past_limit(o, d, now)
    ||| passed_by(d, off)
    ||| !bad && exists|took: Seq<bool>, offs: Seq<nat>, stop: nat, i: int| #[trigger] left_out(o, n, d, path, now, off, p, took, offs, stop, i)
    ||| exists|h: SpecPlain, took: Seq<bool>, offs: Seq<nat>, stop: nat| #[trigger] error_out(o, n, d, path, now, h, took, offs, stop) && (stop == off
        && h == SpecPlain { frames: h.frames, ..p } && (bad || p.kind is OneRtt) || bad && off < stop)
}

/// The packet was entered in the log, or there is a reason why not.
#[verifier::opaque]
pub open spec fn met(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain, bad: bool) -> bool {
    !bad && got_pkts(n.log).skip(got_pkts(o.log).len() as int).contains(p) || unmet(o, n, d, path, now, off, p, bad)
}

pub proof fn lemma_walked(o: SpecQuicServer, d: Seq<u8>, now: u64) -> (r: (Seq<nat>, nat))
    requires
        o.keys.len() == 3,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
    ensures
        walked(o, d, now, r.0, r.1),
        r.0 == walk_offs(o, d, now),
{
    hide(rfc_open_datagram_kp);
    let c = o.h3s.conn;
    let x = lemma_walk_placed(d, rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(c)), o.kp, o.failed_lh, largest3(c), qs_nn(o), now, c.v_pto_spec());
    assert(walked(o, d, now, x.0, x.1)) by {
        reveal(walked);
    }
    assert(walked_somewhere(o, d, now, x.0));
    let offs = walk_offs(o, d, now);
    assert(walked_somewhere(o, d, now, offs));
    let stop = choose|stop: nat| #[trigger] walked(o, d, now, offs, stop);
    (offs, stop)
}

/// The places of the packets that the walk over `d` opens (`walked`): the offsets that the log's entries for them name.
pub open spec fn walk_offs(o: SpecQuicServer, d: Seq<u8>, now: u64) -> Seq<nat> {
    choose|offs: Seq<nat>| #[trigger] walked_somewhere(o, d, now, offs)
}

/// `walked`, stopping somewhere.
pub open spec fn walked_somewhere(o: SpecQuicServer, d: Seq<u8>, now: u64, offs: Seq<nat>) -> bool {
    exists|stop: nat| #[trigger] walked(o, d, now, offs, stop)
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

/// Where the walk stands to a packet that opens: it has it, or it is in error, as is the one at `stop`, no less far on.
proof fn lemma_found(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, kp: Option<quic::api_spec::p4d::SpecKeyPhase>, largest: Seq<Option<u64>>, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>, offs: Seq<nat>, stop: nat, off: nat, k: PacketKind)
    requires
        walk_placed(d, ks, kp, largest, ps, e, false, offs, stop),
        opens_at(d, off, ks, kp, largest, k),
    ensures
        offs.len() == ps.len(),
        offs.contains(off) ==> exists|i: int| 0 <= i < ps.len() && #[trigger] offs[i] == off && opened_at(d, off, ks, kp, largest, ps[i]),
        !offs.contains(off) && !passed_by(d, off) ==> e is Some && off <= stop && bad_at(d, off, ks, kp, largest) && refused_at(d, stop, ks, kp, largest, e->Some_0.0, e->Some_0.1),
{
    hide(opened_at);
    hide(refused_at);
    reveal(walk_placed);
    reveal(placed);
    reveal(stops_at);
    reveal(none_missed);
    if offs.contains(off) {
        let i = choose|i: int| 0 <= i < offs.len() && offs[i] == off;
        assert(opened_at(d, offs[i], ks, kp, largest, ps[i]));
    }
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

/// A packet in error in front of another is one whatever the key phase: only a 1-RTT packet can break the rules of key updates (RFC 9001 §6.2, §6.4), and it
/// is the last of its datagram.
#[verifier::spinoff_prover]
proof fn lemma_bad_in_front(o: SpecQuicServer, d: Seq<u8>, off: nat, k: PacketKind, p: SpecPlain, x: nat)
    requires
        bad_at(d, off, rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(o.h3s.conn)), o.kp, largest3(o.h3s.conn)),
        p.kind == k,
        match tries_at(o, d, off, k) {
            Ok((Some(x), _)) => x == p,
            Ok((None, _)) => false,
            Err((_, x)) => x == p,
        },
        packet_at(d, x),
    ensures
        tries_at(o, d, off, k) is Err || k is OneRtt && x <= off,
{
    hide(unprotected_at);
    hide(keys_at);
    let (ks, lg) = (rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(o.h3s.conn)), largest3(o.h3s.conn));
    let (c, h) = choose|c: u64, h: SpecPlain| #[trigger] refused_at(d, off, ks, o.kp, lg, c, h);
    lemma_same_packet(o, d, off, k, p, c, h);
    lemma_kind_at(d, off, h.kind, keys_at(ks, o.kp, d, off, h.kind, lg[space_idx(h.kind)]), lg[space_idx(h.kind)]);
    if h.kind is OneRtt {
        lemma_short_ends(d, off, ks, o.kp, lg, c, h, x);
    }
}

/// The packet `p` at `off` of `d`, or the header of one in error, that the walk's keys for `k` give, was met.
#[verifier::spinoff_prover]
proof fn lemma_met_here(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, k: PacketKind, p: SpecPlain, took: Seq<bool>, offs: Seq<nat>, stop: nat)
    requires
        o.keys.len() == 3,
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        drops_by(o, n, d, path, now, took),
        walked(o, d, now, offs, stop),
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
    let c = o.h3s.conn;
    let (ks, lg) = (rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(c)), largest3(c));
    let (ps, e) = (opened_by(o, d, now), error_by(o, d, now));
    if n.h3s.conn.v_phase_spec() is Open && !past_limit(o, d, now) && !passed_by(d, off) {
        assert(walk_placed(d, ks, o.kp, lg, ps, e, false, offs, stop)) by {
            reveal(walked);
        }
        lemma_found(d, ks, o.kp, lg, ps, e, offs, stop, off, k);
        if offs.contains(off) {
            let i = choose|i: int| 0 <= i < ps.len() && #[trigger] offs[i] == off && opened_at(d, off, ks, o.kp, lg, ps[i]);
            lemma_same_packet(o, d, off, k, p, 0, ps[i]);
            if took[i] {
                lemma_marked_has(ps, took, i);
                lemma_among_new(got_pkts(o.log), marked(ps, took), got_pkts(n.log), p);
            } else {
                assert(left_out(o, n, d, path, now, off, p, took, offs, stop, i));
            }
        } else {
            let (code, h) = e->Some_0;
            assert(error_out(o, n, d, path, now, h, took, offs, stop));
            if off == stop {
                lemma_same_packet(o, d, off, k, p, code, h);
            }
            lemma_bad_in_front(o, d, off, k, p, stop);
        }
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
    let (offs, stop) = lemma_walked(o, d, now);
    lemma_met_here(o, n, d, path, now, off, k, p, took, offs, stop);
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
