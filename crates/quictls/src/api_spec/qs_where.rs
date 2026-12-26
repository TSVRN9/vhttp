//! Why a packet of a datagram received was not entered in the log (`qs_met::unmet`), with the places of the packets that the walk opened before it
//! (`turn_lost`), said of keys that the connection's log gives (master clause E4).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
use super::qs_drops::*;
use super::qs_link::*;
use super::qs_met::*;
use super::qs_opens::*;
use super::qs_view::*;
use crate::glue::*;
use quic::aead::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::opened::*;
use quic::api_spec::pipe_step::{largest3, opens_1rtt};
use quic::api_spec::refusals::*;
use quic::api_spec::walk_order::*;
use quic::conn::space_idx;
use quic::datagram::{PathId, SpecPlain};
use quic::payload::PacketKind;
use quic::pipeline::rx_keys;
use quic::rfc_conn::rx_time;

verus! {

/// The packet at `off` of `d` opens as `p` under a key that `v`'s log gives and has not discarded; or it is in error there (`bad`), and `p` is its header.
#[verifier::opaque]
pub open spec fn lies_at(v: SpecQuicServer, d: Seq<u8>, off: nat, p: SpecPlain, bad: bool) -> bool {
    exists|g: nat, key: SpecKeyPair| #[trigger] key_is(v.log, p.kind, g, key) && lies_under(v, d, off, p, bad, key)
}

pub open spec fn lies_under(v: SpecQuicServer, d: Seq<u8>, off: nat, p: SpecPlain, bad: bool, key: SpecKeyPair) -> bool {
    &&& packet_at(d, off)
    &&& !gone(v.tls.cfg, v.tls.tp, v.log, p.kind)
    &&& p.kind is OneRtt ==> done_at(v.tls.cfg, v.tls.tp, v.log)
    &&& match unprotected_at(d, off, p.kind, key, largest_got(v.log, p.kind)) {
        Ok((Some(x), _)) => x == p && !bad,
        Ok((None, _)) => false,
        Err((_, x)) => x == p && bad,
    }
}

/// `p` opens in front of `off`.
pub open spec fn lies_before(v: SpecQuicServer, d: Seq<u8>, off: nat, p: SpecPlain) -> bool {
    exists|x: nat| x < off && #[trigger] lies_at(v, d, x, p, false)
}

/// Packet `i` of `ps`, `p`, lies at `off` of `d`; those before it in `ps` lie in front of it, `took` marks the ones the log took, and `p` was left out for
/// one of the reasons that `dropped_for` knows.
#[verifier::opaque]
pub open spec fn turn_lost(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain, ps: Seq<SpecPlain>, took: Seq<bool>, i: int) -> bool {
    let c = o.h3s.conn;
    &&& took.len() == ps.len() && 0 <= i < ps.len() && ps[i] == p && !took[i]
    &&& (got_pkts(o.log) + marked(ps, took)).is_prefix_of(got_pkts(n.log))
    &&& dropped_for(c, n.h3s.conn, path, d.len() as usize, rx_time(c, now), ps, took, i)
    &&& forall|j: int| 0 <= j < i ==> lies_before(o, d, off, #[trigger] ps[j])
}

/// The packet at `off` ends the walk: it is in error, or breaks the rules of key updates (RFC 9001 §6.2, §6.4), which only a 1-RTT packet can.
pub open spec fn errs_at(v: SpecQuicServer, d: Seq<u8>, off: nat) -> bool {
    exists|q: SpecPlain, b: bool| #[trigger] lies_at(v, d, off, q, b) && (b || q.kind is OneRtt)
}

/// `q` is `p`, or its header alone.
pub open spec fn same_head(p: SpecPlain, q: SpecPlain) -> bool {
    q == p || q == SpecPlain { frames: Seq::empty(), ..p }
}

/// Why the packet `p` at `off` is not in the log.
#[verifier::opaque]
pub open spec fn why_unmet(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain) -> bool {
    ||| !(n.h3s.conn.v_phase_spec() is Open)
    ||| past_limit(o, d, now)
    ||| exists|y: nat, q: SpecPlain, ps: Seq<SpecPlain>, took: Seq<bool>, i: int| #[trigger] turn_lost(o, n, d, path, now, y, q, ps, took, i) && (y == off && same_head(p, q) || y
        < off && errs_at(o, d, y))
}

/// The key that the walk uses at `off`, the log gives.
#[verifier::spinoff_prover]
pub proof fn lemma_walk_key(v: SpecQuicServer, d: Seq<u8>, off: nat, k: PacketKind) -> (r: (nat, SpecKeyPair))
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        rx_keys(v.keys, opens_1rtt(v.h3s.conn))[space_idx(k)] is Some,
    ensures
        ({
            let (ks, lg) = (rx_keys(v.keys, opens_1rtt(v.h3s.conn)), largest3(v.h3s.conn)[space_idx(k)]);
            &&& key_is(v.log, k, r.0, r.1)
            &&& unprotected_at(d, off, k, r.1, largest_got(v.log, k)) == unprotected_at(d, off, k, keys_at(ks, v.kp, d, off, k, lg), lg)
            &&& !gone(v.tls.cfg, v.tls.tp, v.log, k)
            &&& k is OneRtt ==> done_at(v.tls.cfg, v.tls.tp, v.log)
        }),
{
    hide(key_is);
    hide(unprotected_at);
    hide(keys_at);
    let (ks, lg) = (rx_keys(v.keys, opens_1rtt(v.h3s.conn)), largest3(v.h3s.conn)[space_idx(k)]);
    assert(rx_ready(v)) by {
        reveal(opens_ready);
    }
    assert(v.keys.len() == 3) by {
        reveal(rx_ready);
    }
    assert(keys_from(v, ks));
    assert(v.h3s.conn.v_live(k));
    lemma_largest(v, k);
    lemma_not_gone(v, k);
    let r = if k is OneRtt { lemma_key_short(v, ks, d, off) } else { lemma_key_long(v, ks, d, off, k) };
    reveal(key_fits);
    lemma_unprotected_rx(d, off, k, r.1, keys_at(ks, v.kp, d, off, k, lg), lg);
    r
}

#[verifier::spinoff_prover]
pub proof fn lemma_opened_lies(v: SpecQuicServer, d: Seq<u8>, off: nat, p: SpecPlain)
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        opened_at(d, off, rx_keys(v.keys, opens_1rtt(v.h3s.conn)), v.kp, largest3(v.h3s.conn), p),
    ensures
        lies_at(v, d, off, p, false),
{
    reveal(lies_at);
    let r = lemma_walk_key(v, d, off, p.kind);
    assert(lies_under(v, d, off, p, false, r.1));
}

#[verifier::spinoff_prover]
proof fn lemma_refused_lies(v: SpecQuicServer, d: Seq<u8>, off: nat, c: u64, h: SpecPlain)
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        refused_at(d, off, rx_keys(v.keys, opens_1rtt(v.h3s.conn)), v.kp, largest3(v.h3s.conn), c, h),
    ensures
        errs_at(v, d, off),
{
    reveal(lies_at);
    let k = h.kind;
    let r = lemma_walk_key(v, d, off, k);
    match unprotected_at(d, off, k, r.1, largest_got(v.log, k)) {
        Ok((Some(q), _)) => {
            assert(h == SpecPlain { frames: Seq::empty(), ..q });
            assert(lies_under(v, d, off, q, false, r.1));
            assert(lies_at(v, d, off, q, false));
        },
        Ok((None, _)) => {},
        Err((_, q)) => {
            assert(q == h);
            assert(lies_under(v, d, off, q, true, r.1));
            assert(lies_at(v, d, off, q, true));
        },
    }
}

/// The packet in error, by its header.
#[verifier::spinoff_prover]
pub proof fn lemma_refused_head(v: SpecQuicServer, d: Seq<u8>, off: nat, c: u64, h: SpecPlain)
    requires
        opens_ready(v),
        qs_keys_discarded(v),
        refused_at(d, off, rx_keys(v.keys, opens_1rtt(v.h3s.conn)), v.kp, largest3(v.h3s.conn), c, h),
    ensures
        exists|q: SpecPlain, b: bool| #[trigger] lies_at(v, d, off, q, b) && q.kind == h.kind && q.dcid == h.dcid,
{
    reveal(lies_at);
    let k = h.kind;
    let r = lemma_walk_key(v, d, off, k);
    match unprotected_at(d, off, k, r.1, largest_got(v.log, k)) {
        Ok((Some(q), _)) => {
            assert(h == SpecPlain { frames: Seq::empty(), ..q });
            assert(lies_under(v, d, off, q, false, r.1));
            assert(lies_at(v, d, off, q, false));
        },
        Ok((None, _)) => {},
        Err((_, q)) => {
            assert(q == h);
            assert(lies_under(v, d, off, q, true, r.1));
            assert(lies_at(v, d, off, q, true));
        },
    }
}

/// The packets that the walk opened before packet `i`, or before its end, lie in front.
#[verifier::spinoff_prover]
proof fn lemma_in_front(o: SpecQuicServer, d: Seq<u8>, now: u64, offs: Seq<nat>, stop: nat, i: int)
    requires
        opens_ready(o),
        qs_keys_discarded(o),
        walked(o, d, now, offs, stop),
        0 <= i <= opened_by(o, d, now).len(),
    ensures
        offs.len() == opened_by(o, d, now).len(),
        forall|j: int| 0 <= j < i ==> lies_before(o, d, if i < offs.len() { offs[i] } else { stop }, #[trigger] opened_by(o, d, now)[j]),
        error_by(o, d, now) is Some ==> errs_at(o, d, stop),
{
    let (ks, lg) = (rx_keys(o.keys, opens_1rtt(o.h3s.conn)), largest3(o.h3s.conn));
    let (ps, e) = (opened_by(o, d, now), error_by(o, d, now));
    assert(placed(d, 0, ks, o.kp, lg, ps, offs) && stops_at(d, ks, o.kp, lg, offs, e, stop)) by {
        reveal(walked);
        reveal(walk_placed);
    }
    reveal(placed);
    reveal(stops_at);
    let y = if i < offs.len() { offs[i] } else { stop };
    assert forall|j: int| 0 <= j < i implies lies_before(o, d, y, #[trigger] ps[j]) by {
        assert(offs[j] < y);
        lemma_opened_lies(o, d, offs[j], ps[j]);
    }
    if let Some((c, h)) = e {
        lemma_refused_lies(o, d, stop, c, h);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_left_turn(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain, took: Seq<bool>, offs: Seq<nat>, stop: nat, i: int)
    requires
        opens_ready(o),
        qs_keys_discarded(o),
        left_out(o, n, d, path, now, off, p, took, offs, stop, i),
    ensures
        turn_lost(o, n, d, path, now, off, p, opened_by(o, d, now), took, i),
{
    lemma_in_front(o, d, now, offs, stop, i);
    reveal(turn_lost);
}

proof fn lemma_marked_more(ps: Seq<SpecPlain>, took: Seq<bool>, h: SpecPlain)
    requires
        took.len() == ps.len(),
    ensures
        marked(ps.push(h), took.push(false)) == marked(ps, took),
{
    assert(took.push(false).drop_last() =~= took);
    lemma_marked_same(ps, ps.push(h), took);
}

proof fn lemma_marked_same(ps: Seq<SpecPlain>, qs: Seq<SpecPlain>, took: Seq<bool>)
    requires
        forall|i: int| 0 <= i < took.len() ==> #[trigger] ps[i] == qs[i],
    ensures
        marked(ps, took) == marked(qs, took),
    decreases took.len(),
{
    if took.len() > 0 {
        lemma_marked_same(ps, qs, took.drop_last());
        assert(ps[took.len() - 1] == qs[took.len() - 1]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_error_turn(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, h: SpecPlain, took: Seq<bool>, offs: Seq<nat>, stop: nat)
    requires
        opens_ready(o),
        qs_keys_discarded(o),
        error_out(o, n, d, path, now, h, took, offs, stop),
    ensures
        turn_lost(o, n, d, path, now, stop, h, opened_by(o, d, now).push(h), took.push(false), opened_by(o, d, now).len() as int),
        errs_at(o, d, stop),
        h.frames == Seq::<quic::frame::SpecFrame>::empty(),
{
    let ps = opened_by(o, d, now);
    let i = ps.len() as int;
    lemma_in_front(o, d, now, offs, stop, i);
    lemma_marked_more(ps, took, h);
    lemma_error_bare(o, d, now, offs, stop);
    reveal(turn_lost);
    assert forall|j: int| 0 <= j < i implies lies_before(o, d, stop, #[trigger] ps.push(h)[j]) by {
        assert(ps.push(h)[j] == ps[j]);
    }
}

proof fn lemma_error_bare(o: SpecQuicServer, d: Seq<u8>, now: u64, offs: Seq<nat>, stop: nat)
    requires
        walked(o, d, now, offs, stop),
    ensures
        error_by(o, d, now) matches Some((_, h)) ==> h.frames == Seq::<quic::frame::SpecFrame>::empty(),
{
    let (ks, lg) = (rx_keys(o.keys, opens_1rtt(o.h3s.conn)), largest3(o.h3s.conn));
    if let Some((c, h)) = error_by(o, d, now) {
        assert(refused_at(d, stop, ks, o.kp, lg, c, h)) by {
            reveal(walked);
            reveal(walk_placed);
            reveal(stops_at);
        }
        lemma_kind_at(d, stop, h.kind, keys_at(ks, o.kp, d, stop, h.kind, lg[space_idx(h.kind)]), lg[space_idx(h.kind)]);
    }
}

/// `unmet`, with the places.
#[verifier::spinoff_prover]
pub proof fn lemma_why_unmet(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain, bad: bool)
    requires
        opens_ready(o),
        qs_keys_discarded(o),
        unmet(o, n, d, path, now, off, p, bad),
    ensures
        why_unmet(o, n, d, path, now, off, p),
{
    reveal(unmet);
    reveal(why_unmet);
    if n.h3s.conn.v_phase_spec() is Open && !past_limit(o, d, now) {
        if !bad && exists|took: Seq<bool>, offs: Seq<nat>, stop: nat, i: int| #[trigger] left_out(o, n, d, path, now, off, p, took, offs, stop, i) {
            let (took, offs, stop, i) = choose|took: Seq<bool>, offs: Seq<nat>, stop: nat, i: int| #[trigger] left_out(o, n, d, path, now, off, p, took, offs, stop, i);
            lemma_left_turn(o, n, d, path, now, off, p, took, offs, stop, i);
        } else {
            let (h, took, offs, stop) = choose|h: SpecPlain, took: Seq<bool>, offs: Seq<nat>, stop: nat| #[trigger]
                error_out(o, n, d, path, now, h, took, offs, stop) && (stop < off || stop == off && h == SpecPlain { frames: h.frames, ..p });
            lemma_error_turn(o, n, d, path, now, h, took, offs, stop);
        }
    }
}

} // verus!
