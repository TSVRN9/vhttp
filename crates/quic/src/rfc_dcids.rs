//! Under which of the client's connection IDs a datagram goes (RFC 9000 §5.1.2, §7.2, §19.16), read off the packets received and sent: a
//! long header's Destination Connection ID is the one the client's first Initial came from; a 1-RTT packet of an open connection goes
//! under one that is not retired, so a RETIRE_CONNECTION_ID in it is for another number; and a close goes under one the client gave.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use crate::api_spec::cid_hist::{cid_at, cid_chain, cid_held, cid_joined, cid_once, cid_parted, cid_rebound, cid_reuse_ok, cid_tied, ids_home};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_step::conn_step_poll_transmit;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::{unfold, v_transmit_ok};
#[cfg(verus_keep_ghost)]
use crate::cid::peer_has_cid;
#[cfg(verus_keep_ghost)]
use crate::conn::rxq_of;
#[allow(unused_imports)]
use crate::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
#[allow(unused_imports)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::rfc_cids::{gave, gives, peer_tied, rets_tied, told_prior};
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{conn_tied, ends_of, frames_of, log_frames, q_tied, rx_of};
#[cfg(verus_keep_ghost)]
use crate::rfc_tokens::{id_told, lemma_rtt_prior, recorded_told, rtt_heard, tokens_given};

verus! {

/// The connection has a record of the client's ID `c`.
pub open spec fn on_record(v: SpecConn, c: Seq<u8>) -> bool {
    exists|s: u64| #[trigger] v.cids.peer_cids.received_cids().dom().contains(s) && v.cids.peer_cids.received_cids()[s].0 == c
}

/// Each path sends under an ID on record, while the connection is open under one in use.
#[verifier::opaque]
pub open spec fn dcids_theirs(v: SpecConn) -> bool {
    !(v.lc.lc.phase_spec() is Closed) ==> forall|q: PathId| #[trigger] v.paths.paths.has(q) ==> (v.paths.paths.path(q).dcid matches Some(c)
        ==> on_record(v, c) && (v.lc.lc.phase_spec() is Open ==> peer_has_cid(v.cids.peer_cids.entries(), c)))
}

/// The client gave `c`: in its first Initial, or in a frame of a packet processed.
pub open spec fn theirs(v: SpecConn, c: Seq<u8>) -> bool {
    c == v.hs.ids@.client_scid || exists|s: u64, t: Seq<u8>| #[trigger] id_told(v.rx_log, s, c, t)
}

/// It gave `c` as its number `s`, and nothing received or sent retires that number.
pub open spec fn unretired(v: SpecConn, s: u64, c: Seq<u8>) -> bool {
    let g = frames_of(rx_of(v.rx_log));
    &&& exists|t: Option<Seq<u8>>| #[trigger] gave(v.hs.ids@.client_scid, g, s, c, t)
    &&& s >= told_prior(g)
    &&& !log_frames(v.out_log).contains(SpecFrame::RetireConnectionId(s))
}

/// Packet `p` goes under an ID of the client's, one of an open connection under one not retired.
pub open spec fn sent_under(v: SpecConn, p: SpecOutPacket) -> bool {
    &&& p.kind is OneRtt || p.dcid == v.hs.ids@.client_scid
    &&& theirs(v, p.dcid)
    &&& v.v_phase_spec() is Open ==> exists|s: u64| #[trigger] unretired(v, s, p.dcid)
}

proof fn lemma_theirs(v: SpecConn, c: Seq<u8>)
    requires
        conn_tied(v),
        on_record(v, c),
    ensures
        theirs(v, c),
{
    reveal(recorded_told);
    let m = v.cids.peer_cids.received_cids();
    let s = choose|s: u64| #[trigger] m.dom().contains(s) && m[s].0 == c;
    if let Some(t) = m[s].1 {
        assert(id_told(v.rx_log, s, c, t@));
    }
}

proof fn lemma_unretired(v: SpecConn, c: Seq<u8>)
    requires
        conn_tied(v),
        v.v_phase_spec() is Open,
        peer_has_cid(v.cids.peer_cids.entries(), c),
    ensures
        exists|s: u64| #[trigger] unretired(v, s, c),
{
    let (q, g, l) = (v.cids.peer_cids, frames_of(rx_of(v.rx_log)), log_frames(v.out_log));
    let e = q.entries();
    let k = choose|k: int| 0 <= k < e.len() && (#[trigger] e[k]).1@ == c;
    assert(rxq_of(v).peer_cids == q);
    assert(peer_tied(ends_of(v).cs, rxq_of(v).cid_limit, g, q) && rets_tied(l, q)) by {
        reveal(q_tied);
    }
    reveal(peer_tied);
    reveal(rets_tied);
    q.lemma_wf();
    let s = e[k].0;
    assert(q.received_cids().dom().contains(s));
    assert(gave(ends_of(v).cs, g, s, c, crate::rfc_cids::tok_view(q.received_cids()[s].1)));
    assert(unretired(v, s, c));
}

/// Before the handshake completes, no ID is retired.
proof fn lemma_first_unretired(v: SpecConn, complete: bool)
    requires
        conn_tied(v),
        v.v_phase_spec() is Open,
        !complete,
        rtt_heard(complete, v.rx_log),
    ensures
        unretired(v, 0, v.hs.ids@.client_scid),
{
    let (q, g, l) = (v.cids.peer_cids, frames_of(rx_of(v.rx_log)), log_frames(v.out_log));
    lemma_rtt_prior(v.rx_log);
    assert(rxq_of(v).peer_cids == q);
    assert(peer_tied(ends_of(v).cs, rxq_of(v).cid_limit, g, q) && rets_tied(l, q)) by {
        reveal(q_tied);
    }
    reveal(peer_tied);
    reveal(rets_tied);
    assert(gave(v.hs.ids@.client_scid, g, 0, v.hs.ids@.client_scid, None));
}

proof fn lemma_transmit_parts(o: SpecConn, v: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        conn_step_poll_transmit(o, v, now, Some(d)),
    ensures
        v.v_dcid_unshared(d),
        v.v_phase_spec() is Open <==> o.v_phase_spec() is Open,
        !(v.v_phase_spec() is Closed),
        v_transmit_ok(o, v, d),
{
    hide(v_transmit_ok);
    unfold::lemma_unfold_v_send_ends(v, o, true);
    unfold::lemma_unfold_v_close_sent(v, o, crate::datagram::out_datagram_len(d));
    unfold::lemma_unfold_v_phase_spec(v);
    unfold::lemma_unfold_v_phase_spec(o);
}

/// A long header goes only before the handshake completes (RFC 9001 §4.9).
#[verifier::spinoff_prover]
proof fn lemma_long_live(o: SpecConn, v: SpecConn, d: SpecOutDatagram, j: int)
    requires
        v_transmit_ok(o, v, d),
        conn_inv(o),
        0 <= j < d.packets.len(),
        !(d.packets[j].kind is OneRtt),
    ensures
        !o.live.complete,
{
    let k = d.packets[j].kind;
    unfold::lemma_unfold_v_transmit_ok(o, v, d);
    unfold::lemma_unfold_v_tx_keyed(o, k);
    unfold::lemma_unfold_v_tx_live(o, k);
    unfold::lemma_unfold_v_live(o, k);
    unfold::lemma_unfold_v_live(o, PacketKind::OneRtt);
    assert(o.v_live(PacketKind::OneRtt) ==> !o.v_live(PacketKind::Initial) && !o.v_live(PacketKind::Handshake));
}

/// Of each packet of a datagram that the connection sent.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_under(o: SpecConn, v: SpecConn, now: u64, d: SpecOutDatagram, j: int)
    requires
        conn_step_poll_transmit(o, v, now, Some(d)),
        conn_inv(v),
        o.v_phase_spec() is Open ==> conn_inv(o),
        0 <= j < d.packets.len(),
    ensures
        sent_under(v, d.packets[j]),
        v.v_phase_spec() is Open <==> o.v_phase_spec() is Open,
        !(v.v_phase_spec() is Closed),
{
    let p = d.packets[j];
    assert(conn_tied(v) && dcids_theirs(v));
    lemma_transmit_parts(o, v, now, d);
    unfold::lemma_unfold_v_dcid_unshared(v, d);
    unfold::lemma_unfold_v_phase_spec(v);
    if p.kind is OneRtt {
        unfold::lemma_unfold_v_dcid_held(v, d.path, p.dcid);
        assert(on_record(v, p.dcid) && (v.v_phase_spec() is Open ==> peer_has_cid(v.cids.peer_cids.entries(), p.dcid))) by {
            reveal(dcids_theirs);
            assert(v.paths.paths.has(d.path) && v.paths.paths.path(d.path).dcid == Some(p.dcid));
        }
        lemma_theirs(v, p.dcid);
        if v.v_phase_spec() is Open {
            lemma_unretired(v, p.dcid);
        }
    } else {
        if v.v_phase_spec() is Open {
            lemma_long_live(o, v, d, j);
            assert(tokens_given(o));
            lemma_first_unretired(v, o.live.complete);
        }
    }
}

// ---- More than one address (RFC 9000 §9.5).

/// The client gave `c` as its number `s`.
pub open spec fn was_given(v: SpecConn, s: u64, c: Seq<u8>) -> bool {
    exists|t: Option<Seq<u8>>| #[trigger] gave(v.hs.ids@.client_scid, frames_of(rx_of(v.rx_log)), s, c, t)
}

/// ... under one number.
pub open spec fn given_once(v: SpecConn, c: Seq<u8>) -> bool {
    forall|s: u64, t: u64| #[trigger] was_given(v, s, c) && #[trigger] was_given(v, t, c) ==> s == t
}

/// Frame `x` of packet `i` of `l`, among all their frames.
pub proof fn lemma_rx_there(l: Seq<RxPkt>, i: int, x: int) -> (k: int)
    requires
        0 <= i < l.len(),
        0 <= x < l[i].p.frames.len(),
    ensures
        0 <= k < frames_of(rx_of(l)).len(),
        frames_of(rx_of(l))[k] == l[i].p.frames[x],
    decreases l.len(),
{
    let b = l.drop_last();
    if i == l.len() - 1 {
        rx_of(b).len() + x
    } else {
        lemma_rx_there(b, i, x)
    }
}

/// What the connection has on record, the client gave; also of one that is closed.
proof fn lemma_record_given(v: SpecConn, s: u64)
    requires
        conn_tied(v),
        v.cids.peer_cids.received_cids().dom().contains(s),
    ensures
        was_given(v, s, v.cids.peer_cids.received_cids()[s].0),
{
    reveal(recorded_told);
    let (c, x) = v.cids.peer_cids.received_cids()[s];
    let (cs, g) = (v.hs.ids@.client_scid, frames_of(rx_of(v.rx_log)));
    if let Some(t) = x {
        assert(id_told(v.rx_log, s, c, t@));
        let (i, j) = choose|i: int, j: int| #[trigger] crate::rfc_tokens::id_at(v.rx_log, i, j, s, c, t@);
        let k = lemma_rx_there(v.rx_log, i, j);
        assert(gives(g[k], s, c, t@));
        assert(gave(cs, g, s, c, Some(t@)));
    } else {
        assert(gave(cs, g, s, c, None));
    }
}

/// The connection has it under one number too.
proof fn lemma_once(v: SpecConn, c: Seq<u8>)
    requires
        conn_tied(v),
        given_once(v, c),
    ensures
        cid_once(v.cids.peer_cids.received_cids(), c),
{
    let rc = v.cids.peer_cids.received_cids();
    assert forall|s: u64, t: u64| #[trigger] rc.dom().contains(s) && #[trigger] rc.dom().contains(t) && rc[s].0 == c && rc[t].0 == c implies s == t by {
        lemma_record_given(v, s);
        lemma_record_given(v, t);
    }
}

/// Two packets that went on two paths under one ID of the client's, not empty and given once: the client's own packets lead from the one path
/// to the other (`cid_hist::cid_chain`).
#[verifier::spinoff_prover]
pub proof fn lemma_one_chain(v: SpecConn, i: int, a: int, j: int, b: int) -> (ch: Seq<PathId>)
    requires
        conn_inv(v),
        0 <= i < v.out_log.len() && 0 <= a < v.out_log[i].packets.len(),
        0 <= j < v.out_log.len() && 0 <= b < v.out_log[j].packets.len(),
        v.out_log[i].packets[a].dcid == v.out_log[j].packets[b].dcid,
        v.out_log[i].packets[a].dcid.len() > 0,
        given_once(v, v.out_log[i].packets[a].dcid),
        v.out_log[i].path != v.out_log[j].path,
    ensures
        cid_chain(v.paths.paths, v.out_log[i].packets[a].dcid, ch, v.out_log[i].path, v.out_log[j].path),
{
    let c = v.out_log[i].packets[a].dcid;
    assert(conn_tied(v) && cid_reuse_ok(v));
    lemma_once(v, c);
    reveal(cid_reuse_ok);
    choose|ch: Seq<PathId>| #[trigger] cid_chain(v.paths.paths, c, ch, v.out_log[i].path, v.out_log[j].path)
}

// ---- Every ID of the client's is some path's (RFC 9000 §9.3, §9.5).

/// The client gave `c` as its number `s`, which names no other ID, and did not tell us to retire it.
pub open spec fn has_given(v: SpecConn, s: u64, c: Seq<u8>) -> bool {
    &&& was_given(v, s, c) && s >= told_prior(frames_of(rx_of(v.rx_log)))
    &&& forall|d: Seq<u8>| #[trigger] was_given(v, s, d) ==> d == c
}

/// The connection has it, active.
#[verifier::spinoff_prover]
pub proof fn lemma_given_active(v: SpecConn, s: u64, c: Seq<u8>) -> (k: int)
    requires
        conn_tied(v),
        v.v_phase_spec() is Open,
        has_given(v, s, c),
    ensures
        0 <= k < v.cids.peer_cids.entries().len() && v.cids.peer_cids.entries()[k].1@ == c,
{
    unfold::lemma_unfold_v_phase_spec(v);
    let (q, g, l) = (v.cids.peer_cids, frames_of(rx_of(v.rx_log)), log_frames(v.out_log));
    let cs = v.hs.ids@.client_scid;
    assert(rxq_of(v).peer_cids == q);
    assert(peer_tied(ends_of(v).cs, rxq_of(v).cid_limit, g, q) && rets_tied(l, q)) by {
        reveal(q_tied);
    }
    let t = choose|t: Option<Seq<u8>>| #[trigger] gave(cs, g, s, c, t);
    assert(q.received_cids().dom().contains(s)) by {
        if s == 0 && c == cs && t is None {
            crate::rfc_cids::lemma_given_first(ends_of(v).cs, rxq_of(v).cid_limit, g, q);
        } else {
            let i = choose|i: int| 0 <= i < g.len() && t is Some && gives(#[trigger] g[i], s, c, t->0);
            crate::rfc_cids::lemma_given_there(ends_of(v).cs, rxq_of(v).cid_limit, g, q, i);
        }
    }
    reveal(peer_tied);
    q.lemma_wf();
    let d = q.received_cids()[s].0;
    assert(gave(cs, g, s, d, crate::rfc_cids::tok_view(q.received_cids()[s].1)));
    assert(was_given(v, s, d));
    assert(crate::cid::peer_has_seq(q.entries(), s));
    choose|k: int| 0 <= k < q.entries().len() && (#[trigger] q.entries()[k]).0 == s
}

/// The client gave the zero-length ID, so each of several paths can be sent to (`conn_paths::sends_empty`).
#[verifier::spinoff_prover]
pub proof fn lemma_empty_everywhere(v: SpecConn, s: u64, x: PathId)
    requires
        conn_inv(v),
        v.paths.paths.has(x) && x != v.paths.paths.active_spec(),
        v.v_phase_spec() is Open,
        has_given(v, s, Seq::empty()),
    ensures
        crate::api_spec::conn_paths::sends_empty(v.paths.paths),
{
    let k = lemma_given_active(v, s, Seq::empty());
    let (q, ps) = (v.cids.peer_cids, v.paths.paths);
    assert(q.wf()) by {
        reveal(q_tied);
        reveal(peer_tied);
        assert(conn_tied(v));
    }
    q.lemma_wf();
    assert(q.zero_len_spec());
    unfold::lemma_unfold_v_phase_spec(v);
    ps.lemma_wf();
    let a = ps.active_spec();
    assert(dcids_theirs(v));
    reveal(dcids_theirs);
    assert(ps.has(a));
    assert(ids_home(v));
    reveal(ids_home);
    let d = ps.path(a).dcid->0;
    let i = choose|i: int| 0 <= i < q.entries().len() && (#[trigger] q.entries()[i]).1@ == d;
    assert(q.entries()[i].1@.len() == 0);
}

/// Two parts of `ids_home`.
proof fn lemma_used_at(v: SpecConn, i: int)
    requires
        ids_home(v),
        v.lc.lc.phase_spec() is Open,
        0 <= i < v.cids.peer_cids.entries().len(),
        v.cids.peer_cids.entries()[i].3,
        cid_tied(v.cids.peer_cids.received_cids(), v.cids.peer_cids.entries()[i].1@),
    ensures
        exists|r: PathId| #[trigger] cid_at(v.paths.paths, r, v.cids.peer_cids.entries()[i].1@),
{
    reveal(ids_home);
    let (ps, e, rc) = (v.paths.paths, v.cids.peer_cids.entries(), v.cids.peer_cids.received_cids());
    assert(forall|k: int| 0 <= k < e.len() && (#[trigger] e[k]).3 && cid_tied(rc, e[k].1@) ==> exists|r: PathId| #[trigger] cid_at(ps, r, e[k].1@));
}

proof fn lemma_held_at(v: SpecConn, q: PathId, i: int)
    requires
        ids_home(v),
        v.lc.lc.phase_spec() is Open,
        0 <= i < v.cids.peer_cids.entries().len(),
        cid_held(v.paths.paths, q, v.cids.peer_cids.entries()[i].1@),
        cid_tied(v.cids.peer_cids.received_cids(), v.cids.peer_cids.entries()[i].1@),
    ensures
        exists|r: PathId| #[trigger] cid_at(v.paths.paths, r, v.cids.peer_cids.entries()[i].1@),
{
    reveal(ids_home);
    let (ps, e, rc) = (v.paths.paths, v.cids.peer_cids.entries(), v.cids.peer_cids.received_cids());
    assert(forall|p: PathId, k: int| 0 <= k < e.len() && #[trigger] cid_held(ps, p, e[k].1@) && cid_tied(rc, e[k].1@) ==> exists|r: PathId| #[trigger] cid_at(ps, r, e[k].1@));
}

/// An ID that the client gave once, with none unused: some path sends with it now.
#[verifier::spinoff_prover]
pub proof fn lemma_at_some(v: SpecConn, s: u64, c: Seq<u8>) -> (r: PathId)
    requires
        conn_inv(v),
        v.v_phase_spec() is Open,
        has_given(v, s, c),
        given_once(v, c),
        c.len() > 0,
        crate::api_spec::conn_paths::ids_spent(v.cids.peer_cids.entries()),
    ensures
        cid_at(v.paths.paths, r, c),
{
    let k = lemma_given_active(v, s, c);
    lemma_once(v, c);
    unfold::lemma_unfold_v_phase_spec(v);
    assert(ids_home(v));
    reveal(ids_home);
    let e = v.cids.peer_cids.entries();
    assert(e[k].3 && e[k].1@ == c && cid_tied(v.cids.peer_cids.received_cids(), c));
    lemma_used_at(v, k);
    assert(exists|r: PathId| #[trigger] cid_at(v.paths.paths, r, c));
    choose|r: PathId| #[trigger] cid_at(v.paths.paths, r, c)
}

/// An ID that went out on path `p`, which sends with another now: the client used one ID of ours on it and on some other path.
#[verifier::spinoff_prover]
pub proof fn lemma_left_shared(v: SpecConn, s: u64, i: int, j: int) -> (w: PathId)
    requires
        conn_inv(v),
        v.v_phase_spec() is Open,
        0 <= i < v.out_log.len() && 0 <= j < v.out_log[i].packets.len(),
        has_given(v, s, v.out_log[i].packets[j].dcid),
        given_once(v, v.out_log[i].packets[j].dcid),
        v.out_log[i].packets[j].dcid.len() > 0,
        v.paths.paths.path(v.out_log[i].path).dcid != Some(v.out_log[i].packets[j].dcid),
    ensures
        w != v.out_log[i].path && v.paths.paths.ever(v.out_log[i].path) && v.paths.paths.ever(w) && cid_rebound(v.paths.paths, v.out_log[i].path, w),
{
    let (ps, p, c) = (v.paths.paths, v.out_log[i].path, v.out_log[i].packets[j].dcid);
    let k = lemma_given_active(v, s, c);
    lemma_once(v, c);
    unfold::lemma_unfold_v_phase_spec(v);
    assert(ids_home(v));
    reveal(ids_home);
    let e = v.cids.peer_cids.entries();
    assert(cid_held(ps, p, c) && cid_tied(v.cids.peer_cids.received_cids(), c) && e[k].1@ == c);
    assert(cid_held(ps, p, e[k].1@));
    lemma_held_at(v, p, k);
    let r = choose|r: PathId| #[trigger] cid_at(ps, r, c);
    assert(cid_at(ps, r, c));
    assert(cid_held(ps, r, c));
    assert(cid_joined(ps, c));
    reveal(cid_joined);
    let only = |x: PathId| x == p;
    assert(cid_parted(ps, c, only, p, r));
    let (u, w) = choose|u: PathId, w: PathId| #![trigger cid_held(ps, u, c), cid_held(ps, w, c)]
        cid_held(ps, u, c) && cid_held(ps, w, c) && only(u) && !only(w) && cid_rebound(ps, u, w);
    w
}

// ---- What the statement refuses.

/// A packet under an ID that the client told us to retire.
pub proof fn lemma_retired_rejects(v: SpecConn, s: u64, c: Seq<u8>)
    requires
        s < told_prior(frames_of(rx_of(v.rx_log))),
    ensures
        !unretired(v, s, c),
{
}

/// And one whose number we retired, in the same packet or before it (RFC 9000 §19.16).
pub proof fn lemma_retiring_rejects(v: SpecConn, s: u64, c: Seq<u8>)
    requires
        log_frames(v.out_log).contains(SpecFrame::RetireConnectionId(s)),
    ensures
        !unretired(v, s, c),
{
}

} // verus!
