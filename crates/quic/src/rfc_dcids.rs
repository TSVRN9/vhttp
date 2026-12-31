//! Under which of the client's connection IDs a datagram goes (RFC 9000 §5.1.2, §7.2, §19.16), read off the packets received and sent: a
//! long header's Destination Connection ID is the one the client's first Initial came from; a 1-RTT packet of an open connection goes
//! under one that is not retired, so a RETIRE_CONNECTION_ID in it is for another number; and a close goes under one the client gave.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use crate::api_spec::cid_hist::{cid_chain, cid_once, cid_rebound, cid_reuse_ok, cid_tied, lemma_same_rejects};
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
use crate::rfc_cids::{gave, peer_tied, rets_tied, told_prior};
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

/// P14's non-vacuity: a datagram with a 1-RTT packet under an ID that the client gave once and that another path holds too is not one the
/// server sends, where no reuse of our IDs by the client leads from the datagram's path to any other.
pub proof fn lemma_shared_unjoined_rejects(v: SpecConn, d: SpecOutDatagram, i: int, r: PathId)
    requires
        0 <= i < d.packets.len(),
        d.packets[i].kind is OneRtt,
        cid_tied(v.cids.peer_cids.received_cids(), d.packets[i].dcid),
        r != d.path,
        v.paths.paths.has(r),
        v.paths.paths.path(r).dcid == Some(d.packets[i].dcid),
        forall|x: PathId| x != d.path ==> !#[trigger] cid_rebound(v.paths.paths, d.path, x),
    ensures
        !v.v_dcid_unshared(d),
{
    unfold::lemma_unfold_v_dcid_unshared(v, d);
    unfold::lemma_unfold_v_dcid_held(v, d.path, d.packets[i].dcid);
    lemma_same_rejects(v.paths.paths, d.path, r);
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

/// A frame of a packet processed is one of the frames received.
proof fn lemma_frame_there(l: Seq<RxPkt>, i: int, x: int) -> (k: int)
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
        frames_of(rx_of(b)).len() + x
    } else {
        lemma_frame_there(b, i, x)
    }
}

/// An ID on record was given, open or not.
#[verifier::spinoff_prover]
pub proof fn lemma_record_given(v: SpecConn, s: u64)
    requires
        conn_tied(v),
        v.cids.peer_cids.received_cids().dom().contains(s),
    ensures
        was_given(v, s, v.cids.peer_cids.received_cids()[s].0),
{
    let (r, g) = (v.cids.peer_cids.received_cids()[s], frames_of(rx_of(v.rx_log)));
    assert(tokens_given(v));
    reveal(recorded_told);
    if let Some(t) = r.1 {
        assert(id_told(v.rx_log, s, r.0, t@));
        let (i, x) = choose|i: int, x: int| #[trigger] crate::rfc_tokens::id_at(v.rx_log, i, x, s, r.0, t@);
        let k = lemma_frame_there(v.rx_log, i, x);
        assert(crate::rfc_cids::gives(g[k], s, r.0, t@));
        assert(gave(v.hs.ids@.client_scid, g, s, r.0, Some(t@)));
    } else {
        assert(gave(v.hs.ids@.client_scid, g, s, r.0, None));
    }
}

/// Two packets that went on two paths under one ID of the client's, not empty and given once: the client's own packets lead from the one path
/// to the other (`cid_hist::cid_chain`). Of a connection that has closed too.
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
    let rc = v.cids.peer_cids.received_cids();
    assert(cid_once(rc, c)) by {
        assert forall|s: u64, t: u64| #[trigger] rc.dom().contains(s) && #[trigger] rc.dom().contains(t) && rc[s].0 == c && rc[t].0 == c implies s == t by {
            lemma_record_given(v, s);
            lemma_record_given(v, t);
            assert(was_given(v, s, c) && was_given(v, t, c));
        }
    }
    reveal(cid_reuse_ok);
    choose|ch: Seq<PathId>| #[trigger] cid_chain(v.paths.paths, c, ch, v.out_log[i].path, v.out_log[j].path)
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
