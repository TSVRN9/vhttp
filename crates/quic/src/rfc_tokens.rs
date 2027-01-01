//! Where the client's stateless reset tokens come from (RFC 9000 §10.3.1, §19.15): each token the connection has, and each
//! that the shell's table holds for it, was in a NEW_CONNECTION_ID frame of a packet it processed (`tokens_given`), open or not.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold;
#[cfg(verus_keep_ghost)]
use crate::conn::{
    conn_counted, conn_frames_judged, frame_retires_below, frames_run, gate_moves, given_by, lemma_given_at, lemma_given_run, packet_runs, packet_settles, packet_stops, packet_taken,
    packets_from, recorded_as, rxq_of, RxQ, frame_ends, frames_end,
};
#[allow(unused_imports)]
use crate::datagram::{PathId, SpecOutDatagram, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::datagram::plain_wf;
#[cfg(verus_keep_ghost)]
use crate::payload::frames_received;
#[allow(unused_imports)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{conn_rx_logged, log_frames, packet_got, packets_got, rx_logged_by, rx_time};
#[cfg(verus_keep_ghost)]
use crate::rfc_cids::{gave, gives};
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{above_all, again_at, frames_of, gave_in, pkt_cut, pkt_retires_again, rx_of};
#[cfg(verus_keep_ghost)]
use crate::cid_went::gone_under;
#[cfg(verus_keep_ghost)]
use crate::rfc_resets::used_sent;
#[cfg(verus_keep_ghost)]
use crate::cid::sent_on;
#[cfg(verus_keep_ghost)]
use crate::cid_went::gone_on;
#[cfg(verus_keep_ghost)]
use crate::rfc_given::{floor_zero, ids_given, lemma_given_none, lemma_given_ran, lemma_given_stands};

verus! {

/// Frame `f` gives a connection ID with the stateless reset token `t`.
pub open spec fn has_token(f: SpecFrame, t: Seq<u8>) -> bool {
    f matches SpecFrame::NewConnectionId { reset_token, .. } && reset_token == t
}

/// Frame `j` of packet `i` of `l` does.
pub open spec fn token_at(l: Seq<RxPkt>, i: int, j: int, t: Seq<u8>) -> bool {
    0 <= i < l.len() && 0 <= j < l[i].p.frames.len() && has_token(l[i].p.frames[j], t)
}

/// One of the packets `l` has a NEW_CONNECTION_ID frame with the token `t`.
pub open spec fn token_told(l: Seq<RxPkt>, t: Seq<u8>) -> bool {
    exists|i: int, j: int| #[trigger] token_at(l, i, j, t)
}

/// Frame `j` of packet `i` of `l` gives the connection ID `c`, number `s`, with the token `t`.
pub open spec fn id_at(l: Seq<RxPkt>, i: int, j: int, s: u64, c: Seq<u8>, t: Seq<u8>) -> bool {
    0 <= i < l.len() && 0 <= j < l[i].p.frames.len() && crate::rfc_cids::gives(l[i].p.frames[j], s, c, t)
}

/// One of the packets `l` has the NEW_CONNECTION_ID frame.
pub open spec fn id_told(l: Seq<RxPkt>, s: u64, c: Seq<u8>, t: Seq<u8>) -> bool {
    exists|i: int, j: int| #[trigger] id_at(l, i, j, s, c, t)
}

/// Every connection ID recorded came in one of the packets `l`, with its token, or is the client's first, `cs`, which has none.
#[verifier::opaque]
pub open spec fn recorded_told(cs: Seq<u8>, q: crate::cid::PeerCids, l: Seq<RxPkt>) -> bool {
    forall|s: u64| #[trigger] q.received_cids().dom().contains(s) ==> match q.received_cids()[s].1 {
        Some(t) => id_told(l, s, q.received_cids()[s].0, t@),
        None => s == 0 && q.received_cids()[s].0 == cs,
    }
}

/// No 1-RTT packet is processed before the handshake is complete (RFC 9001 §5.7), and the frames of each other are of its level's.
#[verifier::opaque]
pub open spec fn rtt_heard(complete: bool, l: Seq<RxPkt>) -> bool {
    !complete ==> forall|i: int| 0 <= i < l.len() ==> !((#[trigger] l[i]).p.kind is OneRtt) && frames_received(l[i].p.frames, l[i].p.kind)
}

proof fn lemma_id_token(l: Seq<RxPkt>, s: u64, c: Seq<u8>, t: Seq<u8>)
    requires
        id_told(l, s, c, t),
    ensures
        token_told(l, t),
{
    let (i, j) = choose|i: int, j: int| #[trigger] id_at(l, i, j, s, c, t);
    assert(token_at(l, i, j, t));
}

proof fn lemma_id_more(l: Seq<RxPkt>, a: Seq<RxPkt>, s: u64, c: Seq<u8>, t: Seq<u8>)
    requires
        id_told(l, s, c, t),
    ensures
        id_told(l + a, s, c, t),
{
    let (i, j) = choose|i: int, j: int| #[trigger] id_at(l, i, j, s, c, t);
    assert((l + a)[i] == l[i]);
    assert(id_at(l + a, i, j, s, c, t));
}

/// No frame of the packets `l` asked for more to be retired than `q` has (RFC 9000 §19.15).
#[verifier::opaque]
pub open spec fn floor_told(q: crate::cid::PeerCids, l: Seq<RxPkt>) -> bool {
    forall|i: int, j: int|
        0 <= i < l.len() && 0 <= j < l[i].p.frames.len() ==> frame_retires_below(#[trigger] l[i].p.frames[j], q.largest_rpt_spec())
}

/// Every RETIRE_CONNECTION_ID sent is for an ID below `q`'s Retire Prior To.
#[verifier::opaque]
pub open spec fn rets_below(out: Seq<SpecOutDatagram>, q: crate::cid::PeerCids) -> bool {
    forall|x: u64| #[trigger] log_frames(out).contains(SpecFrame::RetireConnectionId(x)) ==> x < q.largest_rpt_spec()
}

/// The packets whose every frame was acted on: all of them, but for the last once the connection has ended, which may be
/// the one that ended it (the frames behind its error were not).
pub open spec fn whole_log(v: SpecConn) -> Seq<RxPkt> {
    if v.v_phase_spec() is Open || v.rx_log.len() == 0 {
        v.rx_log
    } else {
        v.rx_log.drop_last()
    }
}

/// Every token registered for the connection, too.
#[verifier::opaque]
pub open spec fn registered_told(v: SpecConn) -> bool {
    forall|t: [u8; 16]| #[trigger] v.cids.tokens_registered.contains(t) ==> token_told(v.rx_log, t@)
}

pub open spec fn tokens_given(v: SpecConn) -> bool {
    &&& rtt_heard(v.live.complete, v.rx_log)
    &&& recorded_told(v.hs.ids@.client_scid, v.cids.peer_cids, v.rx_log)
    &&& registered_told(v)
    &&& floor_told(v.cids.peer_cids, whole_log(v))
    // Open, `rfc_cids::rets_tied` says it.
    &&& !(v.v_phase_spec() is Open) ==> rets_below(v.out_log, v.cids.peer_cids)
    // Open, every ID given is recorded or to be retired (`rfc_given`).
    &&& v.v_phase_spec() is Open ==> ids_given(v.cids.peer_cids, v.rx_log)
}

/// No call but the CID poll changes the tokens registered, and that one takes those of the connection IDs in use; and a complete handshake
/// stays so.
pub open spec fn tokens_moved(o: SpecConn, n: SpecConn) -> bool {
    &&& n.cids.tokens_registered == o.cids.tokens_registered || n.v_tokens_in_sync()
    &&& o.live.complete ==> n.live.complete
}

/// So nothing told us to retire an ID by then.
pub proof fn lemma_rtt_prior(l: Seq<RxPkt>)
    requires
        rtt_heard(false, l),
    ensures
        crate::rfc_cids::told_prior(crate::rfc_conn::frames_of(crate::rfc_conn::rx_of(l))) == 0,
    decreases l.len(),
{
    reveal(rtt_heard);
    if l.len() > 0 {
        let (b, x) = (l.drop_last(), l.last());
        assert(rtt_heard(false, b)) by {
            assert forall|i: int| 0 <= i < b.len() implies !((#[trigger] b[i]).p.kind is OneRtt) && frames_received(b[i].p.frames, b[i].p.kind) by {
                assert(b[i] == l[i]);
            }
        }
        lemma_rtt_prior(b);
        let (g, fs) = (crate::rfc_conn::frames_of(crate::rfc_conn::rx_of(b)), x.p.frames);
        assert(l[l.len() - 1] == x);
        assert forall|i: int| 0 <= i < fs.len() implies !(#[trigger] fs[i] is NewConnectionId) by {}
        lemma_prior_plain(g, fs);
        assert(crate::rfc_conn::frames_of(crate::rfc_conn::rx_of(l)) =~= g + fs);
    } else {
        assert(crate::rfc_conn::frames_of(crate::rfc_conn::rx_of(l)) =~= Seq::<SpecFrame>::empty());
    }
}

proof fn lemma_prior_plain(g: Seq<SpecFrame>, fs: Seq<SpecFrame>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !(#[trigger] fs[i] is NewConnectionId),
    ensures
        crate::rfc_cids::told_prior(g + fs) == crate::rfc_cids::told_prior(g),
    decreases fs.len(),
{
    if fs.len() == 0 {
        assert(g + fs =~= g);
    } else {
        let b = fs.drop_last();
        assert forall|i: int| 0 <= i < b.len() implies !(#[trigger] b[i] is NewConnectionId) by {
            assert(b[i] == fs[i]);
        }
        lemma_prior_plain(g, b);
        assert((g + fs).drop_last() =~= g + b);
        assert((g + fs).last() == fs[fs.len() - 1]);
    }
}

proof fn lemma_told_more(l: Seq<RxPkt>, a: Seq<RxPkt>, t: Seq<u8>)
    requires
        token_told(l, t),
    ensures
        token_told(l + a, t),
{
    let (i, j) = choose|i: int, j: int| #[trigger] token_at(l, i, j, t);
    assert((l + a)[i] == l[i]);
    assert(token_at(l + a, i, j, t));
}

proof fn lemma_floor_more(q: crate::cid::PeerCids, l: Seq<RxPkt>, q2: crate::cid::PeerCids)
    requires
        floor_told(q, l),
        q.largest_rpt_spec() <= q2.largest_rpt_spec(),
    ensures
        floor_told(q2, l),
{
    reveal(floor_told);
    assert forall|i: int, j: int| 0 <= i < l.len() && 0 <= j < l[i].p.frames.len() implies frame_retires_below(#[trigger] l[i].p.frames[j], q2.largest_rpt_spec()) by {
        assert(frame_retires_below(l[i].p.frames[j], q.largest_rpt_spec()));
    }
}

proof fn lemma_floor_push(q: crate::cid::PeerCids, l: Seq<RxPkt>, x: RxPkt)
    requires
        floor_told(q, l),
        forall|j: int| 0 <= j < x.p.frames.len() ==> frame_retires_below(#[trigger] x.p.frames[j], q.largest_rpt_spec()),
    ensures
        floor_told(q, l.push(x)),
{
    reveal(floor_told);
    let l2 = l.push(x);
    assert forall|i: int, j: int| 0 <= i < l2.len() && 0 <= j < l2[i].p.frames.len() implies frame_retires_below(#[trigger] l2[i].p.frames[j], q.largest_rpt_spec()) by {
        if i < l.len() {
            assert(l2[i] == l[i]);
        } else {
            assert(l2[i] == x);
        }
    }
}

proof fn lemma_floor_less(q: crate::cid::PeerCids, l: Seq<RxPkt>)
    requires
        floor_told(q, l),
        l.len() > 0,
    ensures
        floor_told(q, l.drop_last()),
{
    reveal(floor_told);
    let l2 = l.drop_last();
    assert forall|i: int, j: int| 0 <= i < l2.len() && 0 <= j < l2[i].p.frames.len() implies frame_retires_below(#[trigger] l2[i].p.frames[j], q.largest_rpt_spec()) by {
        assert(l2[i] == l[i]);
    }
}

proof fn lemma_recorded_more(cs: Seq<u8>, q: crate::cid::PeerCids, l: Seq<RxPkt>, a: Seq<RxPkt>, q2: crate::cid::PeerCids)
    requires
        recorded_told(cs, q, l),
        q2.received_cids() == q.received_cids(),
    ensures
        recorded_told(cs, q2, l + a),
{
    reveal(recorded_told);
    assert forall|s: u64| #[trigger] q2.received_cids().dom().contains(s) && q2.received_cids()[s].1 is Some implies id_told(l + a, s, q2.received_cids()[s].0,
        (q2.received_cids()[s].1->0)@) by {
        assert(q.received_cids().dom().contains(s));
        lemma_id_more(l, a, s, q.received_cids()[s].0, (q.received_cids()[s].1->0)@);
    }
}

/// The tokens registered are told if those recorded are.
proof fn lemma_registered(o: SpecConn, n: SpecConn, a: Seq<RxPkt>)
    requires
        registered_told(o),
        recorded_told(n.hs.ids@.client_scid, n.cids.peer_cids, n.rx_log),
        n.rx_log == o.rx_log + a,
        tokens_moved(o, n),
        n.cids.peer_cids.wf(),
    ensures
        registered_told(n),
{
    reveal(registered_told);
    assert forall|t: [u8; 16]| #[trigger] n.cids.tokens_registered.contains(t) implies token_told(n.rx_log, t@) by {
        if n.cids.tokens_registered == o.cids.tokens_registered {
            lemma_told_more(o.rx_log, a, t@);
        } else {
            let q = n.cids.peer_cids;
            let e = q.entries();
            unfold::lemma_unfold_v_tokens_in_sync(n);
            assert(crate::cid::reset_match(e, t@));
            let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).4 != 0 && crate::cid::tok_is(e[i].2, t@);
            q.lemma_wf();
            reveal(recorded_told);
            assert(q.received_cids().dom().contains(e[i].0));
            assert(q.received_cids()[e[i].0] == (e[i].1@, e[i].2));
            lemma_id_token(n.rx_log, e[i].0, e[i].1@, t@);
        }
    }
}

/// The client gave each token the connection looks for, open or not.
pub proof fn lemma_matched_told(v: SpecConn, t: Seq<u8>)
    requires
        tokens_given(v),
        v.cids.peer_cids.wf(),
        v.v_reset_matches(t),
    ensures
        token_told(v.rx_log, t),
{
    let q = v.cids.peer_cids;
    let e = q.entries();
    unfold::lemma_unfold_v_reset_matches(v, t);
    let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).4 != 0 && crate::cid::tok_is(e[i].2, t);
    q.lemma_wf();
    reveal(recorded_told);
    assert(q.received_cids().dom().contains(e[i].0));
    assert(q.received_cids()[e[i].0] == (e[i].1@, e[i].2));
    lemma_id_token(v.rx_log, e[i].0, e[i].1@, t);
}

/// The token that a connection looks for on a path, open or not (RFC 9000 §10.3.1): the client gave it with an ID that a datagram went under on that
/// path.
pub proof fn lemma_held_given_on(v: SpecConn, t: Seq<u8>, p: u64) -> (r: (int, int, u64, Seq<u8>))
    requires
        tokens_given(v),
        v.cids.peer_cids.wf(),
        used_sent(v),
        v.v_reset_matches_on(t, p),
    ensures
        0 <= r.0 < v.rx_log.len(),
        0 <= r.1 < v.rx_log[r.0].p.frames.len(),
        v.rx_log[r.0].p.frames[r.1] matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && seq == r.2 && cid == r.3 && reset_token == t,
        gone_on(v.out_log, r.3, p),
{
    let q = v.cids.peer_cids;
    let e = q.entries();
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_reset_matches_on(v, t, p);
    let k = choose|k: int| 0 <= k < e.len() && sent_on((#[trigger] e[k]).4, p) && crate::cid::tok_is(e[k].2, t);
    let (s, x) = (e[k].0, (e[k].1@, e[k].2));
    q.lemma_wf();
    assert(q.received_cids().dom().contains(s));
    assert(q.received_cids()[s] == x);
    reveal(recorded_told);
    assert(id_told(v.rx_log, s, x.0, t));
    let (i, j) = choose|i: int, j: int| #[trigger] id_at(v.rx_log, i, j, s, x.0, t);
    assert(gone_on(v.out_log, e[k].1@, p)) by {
        reveal(used_sent);
    }
    (i, j, s, e[k].1@)
}

/// So the handshake of such a connection is complete: the frame that gave it the token is of a 1-RTT packet, and none is
/// processed before (RFC 9001 §5.7).
pub proof fn lemma_held_complete(v: SpecConn, t: Seq<u8>, p: u64)
    requires
        tokens_given(v),
        v.cids.peer_cids.wf(),
        used_sent(v),
        v.v_reset_matches_on(t, p),
    ensures
        v.v_live(crate::payload::PacketKind::OneRtt),
{
    let (i, j, s, c) = lemma_held_given_on(v, t, p);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(v, crate::payload::PacketKind::OneRtt);
    if !v.live.complete {
        reveal(rtt_heard);
        let x = v.rx_log[i].p;
        assert(!(x.kind is OneRtt) && frames_received(x.frames, x.kind));
        assert(x.frames[j] is NewConnectionId);
    }
}

/// A connection that has ended and still looks for the token `t` (RFC 9000 §10.3.1): the client gave it with an ID that
/// a datagram went under, we sent no RETIRE_CONNECTION_ID for that, and no frame acted on for certain (`whole_log`)
/// told us to.
pub proof fn lemma_held_given(v: SpecConn, t: Seq<u8>) -> (r: (int, int, u64, Seq<u8>))
    requires
        tokens_given(v),
        v.cids.peer_cids.wf(),
        used_sent(v),
        v.v_reset_matches(t),
        !(v.v_phase_spec() is Open),
    ensures
        0 <= r.0 < v.rx_log.len(),
        0 <= r.1 < v.rx_log[r.0].p.frames.len(),
        v.rx_log[r.0].p.frames[r.1] matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && seq == r.2 && cid == r.3 && reset_token == t,
        gone_under(v.out_log, r.3),
        !log_frames(v.out_log).contains(SpecFrame::RetireConnectionId(r.2)),
        forall|i: int, j: int|
            0 <= i < whole_log(v).len() && 0 <= j < whole_log(v)[i].p.frames.len() ==> frame_retires_below(#[trigger] whole_log(v)[i].p.frames[j], r.2),
{
    let q = v.cids.peer_cids;
    let e = q.entries();
    unfold::lemma_unfold_v_reset_matches(v, t);
    let k = choose|k: int| 0 <= k < e.len() && (#[trigger] e[k]).4 != 0 && crate::cid::tok_is(e[k].2, t);
    let (s, x) = (e[k].0, (e[k].1@, e[k].2));
    q.lemma_wf();
    assert(s >= q.largest_rpt_spec());
    assert(q.received_cids().dom().contains(s));
    assert(q.received_cids()[s] == x);
    reveal(recorded_told);
    assert(id_told(v.rx_log, s, x.0, t));
    let (i, j) = choose|i: int, j: int| #[trigger] id_at(v.rx_log, i, j, s, x.0, t);
    assert(gone_under(v.out_log, e[k].1@)) by {
        reveal(used_sent);
    }
    reveal(rets_below);
    reveal(floor_told);
    assert forall|i2: int, j2: int|
        0 <= i2 < whole_log(v).len() && 0 <= j2 < whole_log(v)[i2].p.frames.len() implies frame_retires_below(#[trigger] whole_log(v)[i2].p.frames[j2], s) by {
        assert(frame_retires_below(whole_log(v)[i2].p.frames[j2], q.largest_rpt_spec()));
    }
    (i, j, s, e[k].1@)
}

/// A step that processes no packet.
pub proof fn lemma_tokens_kept(o: SpecConn, n: SpecConn)
    requires
        tokens_given(o),
        n.cids.peer_cids.received_cids() == o.cids.peer_cids.received_cids(),
        n.cids.peer_cids.wf(),
        n.cids.peer_cids.largest_rpt_spec() == o.cids.peer_cids.largest_rpt_spec(),
        // None retired with its path meanwhile.
        n.v_phase_spec() is Open ==> forall|s: u64| s >= n.cids.peer_cids.largest_rpt_spec() ==> #[trigger] n.cids.peer_cids.evicted(s)
            == o.cids.peer_cids.evicted(s),
        n.rx_log == o.rx_log,
        tokens_moved(o, n),
        n.hs.ids@.client_scid == o.hs.ids@.client_scid,
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        o.v_phase_spec() is Open && !(n.v_phase_spec() is Open) ==> rets_below(o.out_log, o.cids.peer_cids),
        // What is sent once it has ended retires nothing.
        !(n.v_phase_spec() is Open) ==> forall|x: u64| #[trigger] log_frames(n.out_log).contains(SpecFrame::RetireConnectionId(x))
            ==> log_frames(o.out_log).contains(SpecFrame::RetireConnectionId(x)),
    ensures
        tokens_given(n),
{
    reveal(rtt_heard);
    if n.v_phase_spec() is Open {
        lemma_given_stands(o.cids.peer_cids, n.cids.peer_cids, o.rx_log);
    }
    let z = Seq::<RxPkt>::empty();
    assert(o.rx_log + z =~= o.rx_log);
    lemma_recorded_more(o.hs.ids@.client_scid, o.cids.peer_cids, o.rx_log, z, n.cids.peer_cids);
    lemma_registered(o, n, z);
    lemma_floor_more(o.cids.peer_cids, whole_log(o), n.cids.peer_cids);
    if o.v_phase_spec() is Open && !(n.v_phase_spec() is Open) && o.rx_log.len() > 0 {
        lemma_floor_less(n.cids.peer_cids, o.rx_log);
    }
    if !(n.v_phase_spec() is Open) {
        reveal(rets_below);
        assert forall|x: u64| #[trigger] log_frames(n.out_log).contains(SpecFrame::RetireConnectionId(x)) implies x < n.cids.peer_cids.largest_rpt_spec() by {
            assert(log_frames(o.out_log).contains(SpecFrame::RetireConnectionId(x)));
        }
    }
}

/// Nothing received: the client's first connection ID has no token.
pub proof fn lemma_tokens_new(v: SpecConn)
    requires
        v.cids.tokens_registered.len() == 0,
        v.rx_log.len() == 0,
        v.cids.peer_cids.received_cids() == Map::<u64, (Seq<u8>, Option<[u8; 16]>)>::empty().insert(0u64, (v.hs.ids@.client_scid, None)),
        v.rx_log.len() == 0,
        v.out_log.len() == 0,
        floor_zero(v.cids.peer_cids),
    ensures
        tokens_given(v),
{
    reveal(recorded_told);
    reveal(registered_told);
    reveal(rtt_heard);
    reveal(floor_told);
    reveal(rets_below);
    assert(log_frames(v.out_log) =~= Seq::<SpecFrame>::empty());
    lemma_given_none(v.cids.peer_cids, v.rx_log);
}

/// Frame `j` of packet `i` is among the frames of `l`.
proof fn lemma_in_frames(l: Seq<RxPkt>, i: int, j: int) -> (m: int)
    requires
        0 <= i < l.len(),
        0 <= j < l[i].p.frames.len(),
    ensures
        0 <= m < frames_of(rx_of(l)).len(),
        frames_of(rx_of(l))[m] == l[i].p.frames[j],
    decreases l.len(),
{
    let b = rx_of(l.drop_last());
    if i == l.len() - 1 {
        b.len() + j
    } else {
        assert(l.drop_last()[i] == l[i]);
        lemma_in_frames(l.drop_last(), i, j)
    }
}

/// A record of what was given is of an ID that `master`'s `gave` has, under its own number.
proof fn lemma_recorded_gave(cs: Seq<u8>, q: crate::cid::PeerCids, l: Seq<RxPkt>, s: u64) -> (t: Option<Seq<u8>>)
    requires
        recorded_told(cs, q, l),
        q.received_cids().dom().contains(s),
    ensures
        gave(cs, frames_of(rx_of(l)), s, q.received_cids()[s].0, t),
{
    reveal(recorded_told);
    let c = q.received_cids()[s].0;
    match q.received_cids()[s].1 {
        Some(tk) => {
            let (i, j) = choose|i: int, j: int| #[trigger] id_at(l, i, j, s, c, tk@);
            let m = lemma_in_frames(l, i, j);
            assert(gives(frames_of(rx_of(l))[m], s, c, tk@));
            Some(tk@)
        },
        None => None,
    }
}

/// An open connection that a datagram leaves Closed had its last packet's NEW_CONNECTION_ID repeat what the client had given.
pub proof fn lemma_closed_again(o: SpecConn, n: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>)
    requires
        tokens_given(o),
        o.v_phase_spec() is Open,
        n.v_phase_spec() is Closed,
        conn_frames_judged(o, n, path, len, ps, err),
        conn_rx_logged(o, n, path, len, now, ps, err),
        forall|i: int| 0 <= i < ps.len() ==> plain_wf(#[trigger] ps[i]),
    ensures
        pkt_retires_again(o.hs.ids@.client_scid, n.rx_log),
{
    reveal(conn_frames_judged);
    assert(ps.len() > 0);
    reveal(conn_rx_logged);
    let (v0, k, v, a) = choose|v0: SpecConn, k: int, v: SpecConn, a: Seq<RxPkt>| #[trigger] rx_logged_by(o, n, path, len, now, ps, err, v0, k, v, a);
    let (cs, l, t, sent, first) = (o.hs.ids@.client_scid, o.rx_log, rx_time(o, now), o.out_log.len(), ps[0].dcid);
    assert(k < ps.len());
    reveal(packet_stops);
    reveal(frames_end);
    let p = ps[k];
    let (j, m) = choose|j: int, m: RxQ| #[trigger] frame_ends(rxq_of(v), p.kind, p.dcid, p.frames, j, m, None, false);
    assert(rxq_of(v0) == rxq_of(o));
    assert(v0.cids.peer_cids == o.cids.peer_cids) by { assert(rxq_of(v0).peer_cids == rxq_of(o).peer_cids); }
    assert forall|i: int| 0 <= i < k implies plain_wf(#[trigger] ps.take(k)[i]) by {
        assert(ps.take(k)[i] == ps[i]);
    }
    lemma_recorded_ran(cs, l, v0, path, len, t, sent, first, ps.take(k), v, a);
    let x = RxPkt { path, now: t, sent, p };
    let y = pkt_cut(x, j);
    lemma_given_run(rxq_of(v), p.kind, p.dcid, p.frames.take(j), m);
    assert(rxq_of(v).peer_cids == v.cids.peer_cids);
    lemma_recorded_packet(cs, v.cids.peer_cids, l + a, y, m.peer_cids);
    let l1 = n.rx_log;
    assert(l1 =~= (l + a).push(x));
    assert(l1.last() == x);
    assert(l1.drop_last() =~= l + a);
    let l2 = (l + a).push(y);
    let f = p.frames[j];
    let rc = m.peer_cids.received_cids();
    assert(gave_in(cs, l2, f)) by {
        let seq = f->NewConnectionId_seq;
        let cid = f->NewConnectionId_cid;
        let s = if rc.dom().contains(seq) { seq } else { choose|s: u64| #[trigger] rc.dom().contains(s) && rc[s].0 == cid };
        let tk = lemma_recorded_gave(cs, m.peer_cids, l2, s);
        assert(gave(cs, frames_of(rx_of(l2)), s, rc[s].0, tk));
    }
    // the frame asked to retire more than any processed before it
    assert(above_all(l2, f)) by {
        lemma_floor_more(v.cids.peer_cids, l + a, m.peer_cids);
        lemma_floor_push(m.peer_cids, l + a, y);
        let r = f->NewConnectionId_retire_prior_to;
        assert(r > m.peer_cids.largest_rpt_spec());
        reveal(floor_told);
        assert forall|i: int, k: int| 0 <= i < l2.len() && 0 <= k < l2[i].p.frames.len() implies frame_retires_below(#[trigger] l2[i].p.frames[k], (r - 1) as u64) by {
            assert(frame_retires_below(l2[i].p.frames[k], m.peer_cids.largest_rpt_spec()));
        }
    }
    assert(again_at(cs, l1, j));
    reveal(pkt_retires_again);
}

/// The packet `x`, whose frames gave what is new.
proof fn lemma_recorded_packet(cs: Seq<u8>, q: crate::cid::PeerCids, l: Seq<RxPkt>, x: RxPkt, q2: crate::cid::PeerCids)
    requires
        recorded_told(cs, q, l),
        given_by(q, x.p.frames, q2),
    ensures
        recorded_told(cs, q2, l.push(x)),
        q.largest_rpt_spec() <= q2.largest_rpt_spec(),
{
    lemma_recorded_more(cs, q, l, seq![x], q);
    let l2 = l.push(x);
    assert(l + seq![x] =~= l2);
    reveal(recorded_told);
    assert(q.largest_rpt_spec() <= q2.largest_rpt_spec()) by {
        reveal(given_by);
    }
    assert forall|s: u64| #[trigger] q2.received_cids().dom().contains(s) implies match q2.received_cids()[s].1 {
        Some(t) => id_told(l2, s, q2.received_cids()[s].0, t@),
        None => s == 0 && q2.received_cids()[s].0 == cs,
    } by {
        let j = lemma_given_at(q, x.p.frames, q2, s);
        if recorded_as(q, s, q2.received_cids()[s]) {
            assert(q.received_cids().dom().contains(s));
        } else {
            assert(l2[l.len() as int] == x);
            assert(id_at(l2, l.len() as int, j, s, q2.received_cids()[s].0, (q2.received_cids()[s].1->0)@));
        }
    }
}

/// The packets `add` ran.
proof fn lemma_recorded_ran(cs: Seq<u8>, l: Seq<RxPkt>, v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn, add: Seq<RxPkt>)
    requires
        recorded_told(cs, v.cids.peer_cids, l),
        packets_got(v, path, len, now, sent, first, ps, v2, add),
        floor_told(v.cids.peer_cids, l),
        forall|i: int| 0 <= i < ps.len() ==> plain_wf(#[trigger] ps[i]),
    ensures
        v2.live.complete == v.live.complete,
        rtt_heard(v.live.complete, add),
        recorded_told(cs, v2.cids.peer_cids, l + add),
        floor_told(v2.cids.peer_cids, l + add),
        v.cids.peer_cids.largest_rpt_spec() <= v2.cids.peer_cids.largest_rpt_spec(),
    decreases ps.len(),
{
    reveal(packets_got);
    reveal(rtt_heard);
    if ps.len() > 0 {
        assert(plain_wf(ps.last()));
        assert forall|i: int| 0 <= i < ps.len() - 1 implies plain_wf(#[trigger] ps.drop_last()[i]) by {
            assert(ps.drop_last()[i] == ps[i]);
        }
    }
    if ps.len() == 0 {
        assert(l + add =~= l);
    } else {
        let y = ps.last();
        let (m, a) = choose|m: SpecConn, a: Seq<RxPkt>|
            packets_got(v, path, len, now, sent, first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, now, sent, first, y, v2, a, add);
        lemma_recorded_ran(cs, l, v, path, len, now, sent, first, ps.drop_last(), m, a);
        reveal(packet_runs);
        assert(packet_taken(m, path, len, first, y) ==> (y.kind is OneRtt ==> m.live.complete)) by {
            unfold::lemma_unfold_v_gate_spec(m, path, len, y);
        }
        reveal(gate_moves);
        if packet_taken(m, path, len, first, y) {
            let q = choose|q: RxQ| #[trigger] frames_run(rxq_of(m), y.kind, y.dcid, y.frames, q) && packet_settles(y.kind, q, rxq_of(v2));
            lemma_given_run(rxq_of(m), y.kind, y.dcid, y.frames, q);
            let x = RxPkt { path, now, sent, p: y };
            lemma_recorded_packet(cs, m.cids.peer_cids, l + a, x, q.peer_cids);
            assert((l + a).push(x) =~= l + add);
            lemma_recorded_more(cs, q.peer_cids, l + add, Seq::empty(), v2.cids.peer_cids);
            assert((l + add) + Seq::<RxPkt>::empty() =~= l + add);
            lemma_floor_more(m.cids.peer_cids, l + a, q.peer_cids);
            lemma_floor_push(q.peer_cids, l + a, x);
            lemma_floor_more(q.peer_cids, l + add, v2.cids.peer_cids);
        }
    }
}

proof fn lemma_rets_more(out: Seq<SpecOutDatagram>, q: crate::cid::PeerCids, q2: crate::cid::PeerCids)
    requires
        rets_below(out, q),
        q.largest_rpt_spec() <= q2.largest_rpt_spec(),
    ensures
        rets_below(out, q2),
{
    reveal(rets_below);
}

/// `on_datagram`, whether or not the connection is open after it.
pub proof fn lemma_tokens_dgram(o: SpecConn, n: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>)
    requires
        tokens_given(o),
        o.v_phase_spec() is Open,
        conn_frames_judged(o, n, path, len, ps, err),
        conn_rx_logged(o, n, path, len, now, ps, err),
        n.cids.tokens_registered == o.cids.tokens_registered,
        o.cids.peer_cids.wf(),
        n.cids.peer_cids.wf(),
        n.hs.ids@.client_scid == o.hs.ids@.client_scid,
        o.live.complete ==> n.live.complete,
        forall|i: int| 0 <= i < ps.len() ==> plain_wf(#[trigger] ps[i]),
        rets_below(o.out_log, o.cids.peer_cids),
        n.out_log == o.out_log,
    ensures
        tokens_given(n),
{
    reveal(conn_rx_logged);
    reveal(rtt_heard);
    let cs = o.hs.ids@.client_scid;
    let l = o.rx_log;
    if ps.len() == 0 {
        assert(n.cids.peer_cids.received_cids() == o.cids.peer_cids.received_cids()) by { reveal(conn_frames_judged); }
        assert(n.cids.peer_cids.largest_rpt_spec() == o.cids.peer_cids.largest_rpt_spec()) by { reveal(conn_frames_judged); }
        assert(n.v_phase_spec() is Open ==> forall|s: u64| #[trigger] n.cids.peer_cids.evicted(s) == o.cids.peer_cids.evicted(s)) by {
            reveal(conn_frames_judged);
        }
        lemma_tokens_kept(o, n);
    } else {
        let (v0, k, v, a) = choose|v0: SpecConn, k: int, v: SpecConn, a: Seq<RxPkt>| #[trigger] rx_logged_by(o, n, path, len, now, ps, err, v0, k, v, a);
        let (t, sent, first) = (rx_time(o, now), o.out_log.len(), ps[0].dcid);
        assert(rxq_of(v0) == rxq_of(o));
        assert(v0.cids.peer_cids == o.cids.peer_cids) by { assert(rxq_of(v0).peer_cids == rxq_of(o).peer_cids); }
        assert forall|i: int| 0 <= i < k implies plain_wf(#[trigger] ps.take(k)[i]) by {
            assert(ps.take(k)[i] == ps[i]);
        }
        lemma_recorded_ran(cs, l, v0, path, len, t, sent, first, ps.take(k), v, a);
        if n.v_phase_spec() is Open {
            lemma_given_ran(l, v0, path, len, t, sent, first, ps.take(k), v, a);
        }
        if k < ps.len() && !(n.v_phase_spec() is Open) {
            let x = RxPkt { path, now: t, sent, p: ps[k] };
            assert(given_by(v.cids.peer_cids, ps[k].frames, n.cids.peer_cids)) by { reveal(packet_stops); }
            assert(plain_wf(ps[k]));
            assert(ps[k].kind is OneRtt ==> v.live.complete) by {
                reveal(packet_stops);
                unfold::lemma_unfold_v_gate_spec(v, path, len, ps[k]);
            }
            lemma_recorded_packet(cs, v.cids.peer_cids, l + a, x, n.cids.peer_cids);
            assert((l + a).push(x) =~= l + a.push(x));
            lemma_registered(o, n, a.push(x));
            assert(n.rx_log.drop_last() =~= l + a);
            lemma_floor_more(v.cids.peer_cids, l + a, n.cids.peer_cids);
            lemma_rets_more(o.out_log, o.cids.peer_cids, n.cids.peer_cids);
        } else {
            assert(n.cids.peer_cids.received_cids() == v.cids.peer_cids.received_cids() && n.cids.peer_cids.largest_rpt_spec() == v.cids.peer_cids.largest_rpt_spec()
                && (n.v_phase_spec() is Open ==> n.cids.peer_cids == v.cids.peer_cids)) by {
                reveal(packet_stops);
                if n.v_phase_spec() is Open {
                    assert(rxq_of(n).peer_cids == rxq_of(v).peer_cids);
                }
            }
            lemma_recorded_more(cs, v.cids.peer_cids, l + a, Seq::empty(), n.cids.peer_cids);
            assert((l + a) + Seq::<RxPkt>::empty() =~= l + a);
            if n.v_phase_spec() is Open {
                assert(n.rx_log =~= l + a);
            }
            lemma_registered(o, n, a);
            lemma_floor_more(v.cids.peer_cids, l + a, n.cids.peer_cids);
            if !(n.v_phase_spec() is Open) && n.rx_log.len() > 0 {
                lemma_floor_less(n.cids.peer_cids, l + a);
            }
            lemma_rets_more(o.out_log, o.cids.peer_cids, n.cids.peer_cids);
        }
    }
}

} // verus!
