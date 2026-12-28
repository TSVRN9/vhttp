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
#[cfg(verus_keep_ghost)]
use quic::walk_own::*;
use quic::aead::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::opened::*;
use quic::api_spec::pipe_step::{largest3, opens_1rtt};
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes_flat::{heads, placed_all};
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

/// Packet `i` of `ps`, `p`, lies at `off` of `d`, all to the connection ID of the first packet of `d`; those processed before it in `ps` lie in front of it, `took` marks the ones the log took, and `p` was left out for
/// one of the reasons that `dropped_for` knows.
#[verifier::opaque]
pub open spec fn turn_lost(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain, ps: Seq<SpecPlain>, took: Seq<bool>, i: int) -> bool {
    let c = o.h3s.conn;
    &&& took.len() == ps.len() && 0 <= i < ps.len() && ps[i] == p && !took[i]
    &&& (got_pkts(o.log) + marked(ps, took)).is_prefix_of(got_pkts(n.log))
    &&& dropped_for(c, n.h3s.conn, path, d.len() as usize, rx_time(c, now), ps, took, i)
    &&& forall|j: int| 0 <= j < i && #[trigger] took[j] ==> lies_before(o, d, off, ps[j])
    &&& forall|j: int| 0 <= j <= i ==> first_id(d, (#[trigger] ps[j]).dcid)
}

/// The packet at `off` is in error, or breaks the rules of key updates (RFC 9001 §6.2, §6.4), which only a 1-RTT packet can.
pub open spec fn errs_at(v: SpecQuicServer, d: Seq<u8>, off: nat) -> bool {
    exists|q: SpecPlain, b: bool| #[trigger] lies_at(v, d, off, q, b) && (b || q.kind is OneRtt)
}

/// `q` is `p`, or its header alone.
pub open spec fn same_head(p: SpecPlain, q: SpecPlain) -> bool {
    q == p || q == SpecPlain { frames: Seq::empty(), ..p }
}

/// Before the packet at `off` has its turn only those in front of it had theirs, whether it opens or is in error: each is judged at its turn.
pub open spec fn judged_after(d: Seq<u8>, off: nat, bad: bool) -> nat {
    off
}

/// Why the packet `p` at `off` is not in the log.
#[verifier::opaque]
pub open spec fn why_unmet(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain, bad: bool) -> bool {
    ||| !(n.h3s.conn.v_phase_spec() is Open)
    ||| past_limit(o, d, now)
    ||| passed_by(d, off)
    ||| exists|q: SpecPlain, ps: Seq<SpecPlain>, took: Seq<bool>, i: int| #[trigger] turn_lost(o, n, d, path, now, judged_after(d, off, bad), q, ps, took, i) && same_head(p, q)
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

proof fn lemma_three(o: SpecQuicServer)
    requires
        opens_ready(o),
    ensures
        o.keys.len() == 3,
{
    reveal(opens_ready);
    reveal(rx_ready);
}

proof fn lemma_left_turn(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain, bad: bool, took: Seq<bool>, offs: Seq<nat>, i: int)
    requires
        opens_ready(o),
        qs_keys_discarded(o),
        left_out(o, n, d, path, now, off, p, bad, took, offs, i),
    ensures
        turn_lost(o, n, d, path, now, off, p, heads(listed_by(o, d, now)).take(took.len() as int), took, i),
        bad ==> p.frames == Seq::<quic::frame::SpecFrame>::empty(),
{
    hide(listed_by);
    hide(over_by);
    let all = listed_by(o, d, now);
    let ps = heads(all).take(took.len() as int);
    assert(placed_all(cx_of(o, d, now), 0, o.kp, all, offs)) by {
        reveal(walked_all);
    }
    assert(took.len() <= all.len());
    assert forall|j: int| 0 <= j < took.len() && (#[trigger] all[j]).1 implies !took[j] by {
        assert(!took[j] || !all[j].1);
    }
    lemma_listed_front(o, d, now, offs, took, off, p, bad, i);
    assert((got_pkts(o.log) + marked(ps, took)).is_prefix_of(got_pkts(n.log)));
    assert(dropped_for(o.h3s.conn, n.h3s.conn, path, d.len() as usize, rx_time(o.h3s.conn, now), ps, took, i));
    reveal(turn_lost);
}

/// What was processed before entry `i` of the list lies in front of it.
#[verifier::spinoff_prover]
proof fn lemma_listed_front(o: SpecQuicServer, d: Seq<u8>, now: u64, offs: Seq<nat>, took: Seq<bool>, off: nat, p: SpecPlain, bad: bool, i: int)
    requires
        opens_ready(o),
        qs_keys_discarded(o),
        placed_all(cx_of(o, d, now), 0, o.kp, listed_by(o, d, now), offs),
        took.len() <= listed_by(o, d, now).len(),
        0 <= i < took.len() && offs[i] == off && listed_by(o, d, now)[i] == (p, bad),
        forall|j: int| 0 <= j < took.len() && (#[trigger] listed_by(o, d, now)[j]).1 ==> !took[j],
    ensures
        ({
            let ps = heads(listed_by(o, d, now)).take(took.len() as int);
            &&& ps.len() == took.len() && ps[i] == p
            &&& forall|j: int| 0 <= j < i && #[trigger] took[j] ==> lies_before(o, d, off, ps[j])
            &&& forall|j: int| 0 <= j <= i ==> first_id(d, (#[trigger] ps[j]).dcid)
        }),
        bad ==> p.frames == Seq::<quic::frame::SpecFrame>::empty(),
{
    hide(listed_by);
    hide(opened_at);
    hide(refused_at);
    let (ks, lg) = (rx_keys(o.keys, opens_1rtt(o.h3s.conn)), largest3(o.h3s.conn));
    let all = listed_by(o, d, now);
    let ps = heads(all).take(took.len() as int);
    assert forall|j: int| 0 <= j < i && #[trigger] took[j] implies lies_before(o, d, off, ps[j]) by {
        assert(!all[j].1);
        assert(ps[j] == all[j].0);
        assert(offs[j] < offs[i]);
        lemma_opened_lies(o, d, offs[j], ps[j]);
    }
    assert forall|j: int| 0 <= j <= i implies first_id(d, (#[trigger] ps[j]).dcid) by {
        assert(ps[j] == all[j].0);
    }
    if bad {
        assert(all[i].1);
        let c = choose|c: u64| #[trigger] refused_at(d, off, ks, o.kp, lg, c, p);
        lemma_refused_bare(d, off, ks, o.kp, lg, c, p);
    }
}

/// A header in error has no frames.
proof fn lemma_refused_bare(d: Seq<u8>, off: nat, ks: Seq<Option<SpecKeyPair>>, kp: Option<quic::api_spec::p4d::SpecKeyPhase>, lg: Seq<Option<u64>>, c: u64, h: SpecPlain)
    requires
        refused_at(d, off, ks, kp, lg, c, h),
    ensures
        h.frames == Seq::<quic::frame::SpecFrame>::empty(),
{
    lemma_kind_at(d, off, h.kind, keys_at(ks, kp, d, off, h.kind, lg[space_idx(h.kind)]), lg[space_idx(h.kind)]);
}

/// `unmet`, with the places.
pub proof fn lemma_why_unmet(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, off: nat, p: SpecPlain, bad: bool)
    requires
        opens_ready(o),
        qs_keys_discarded(o),
        unmet(o, n, d, path, now, off, p, bad),
    ensures
        why_unmet(o, n, d, path, now, off, p, bad),
{
    reveal(unmet);
    reveal(why_unmet);
    if n.h3s.conn.v_phase_spec() is Open && !past_limit(o, d, now) && !passed_by(d, off) {
        let (q, b, took, offs, i) = choose|q: SpecPlain, b: bool, took: Seq<bool>, offs: Seq<nat>, i: int| #[trigger] left_out(o, n, d, path, now, off, q, b, took, offs, i)
            && entry_of(q, b, p, bad);
        lemma_left_turn(o, n, d, path, now, off, q, b, took, offs, i);
        assert(same_head(p, q));
        assert(turn_lost(o, n, d, path, now, judged_after(d, off, bad), q, heads(listed_by(o, d, now)).take(took.len() as int), took, i));
    }
}

} // verus!
