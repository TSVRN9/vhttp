//! Where the client's stateless reset tokens come from (RFC 9000 §10.3.1, §19.15): each token the connection has, and each
//! that the shell's table holds for it, was in a NEW_CONNECTION_ID frame of a packet it processed (`tokens_given`), open or not.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold;
#[cfg(verus_keep_ghost)]
use crate::conn::{
    conn_counted, conn_frames_judged, frame_gives, frame_retires_below, frames_run, given_by, lemma_given_at, lemma_given_run, packet_runs, packet_settles, packet_stops, packet_taken,
    packets_from, recorded_as, rxq_of, RxQ,
};
#[allow(unused_imports)]
use crate::datagram::{PathId, SpecOutDatagram, SpecPlain};
#[allow(unused_imports)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{conn_rx_logged, log_frames, packet_got, packets_got, rx_logged_by, rx_time};
#[cfg(verus_keep_ghost)]
use crate::cid_went::gone_under;
#[cfg(verus_keep_ghost)]
use crate::rfc_resets::used_sent;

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

/// Frame `j` of packet `i` of `l` gave the ID and token `x` as number `s`.
pub open spec fn gave_at(l: Seq<RxPkt>, i: int, j: int, s: u64, x: (Seq<u8>, Option<[u8; 16]>)) -> bool {
    0 <= i < l.len() && 0 <= j < l[i].p.frames.len() && frame_gives(l[i].p.frames[j], s, x)
}

/// One of the packets `l` gave it.
pub open spec fn gave(l: Seq<RxPkt>, s: u64, x: (Seq<u8>, Option<[u8; 16]>)) -> bool {
    exists|i: int, j: int| #[trigger] gave_at(l, i, j, s, x)
}

/// Every ID the connection has recorded with a token came so in one of the packets `l`.
#[verifier::opaque]
pub open spec fn recorded_told(q: crate::cid::PeerCids, l: Seq<RxPkt>) -> bool {
    forall|s: u64| #[trigger] q.received_cids().dom().contains(s) ==> (q.received_cids()[s].1 is Some ==> gave(l, s, q.received_cids()[s]))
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
    &&& recorded_told(v.cids.peer_cids, v.rx_log)
    &&& registered_told(v)
    &&& floor_told(v.cids.peer_cids, whole_log(v))
    // Open, `rfc_cids::rets_tied` says it.
    &&& !(v.v_phase_spec() is Open) ==> rets_below(v.out_log, v.cids.peer_cids)
}

/// No call but the CID poll changes the tokens registered, and that one takes those of the connection IDs in use.
pub open spec fn tokens_moved(o: SpecConn, n: SpecConn) -> bool {
    n.cids.tokens_registered == o.cids.tokens_registered || n.v_tokens_in_sync()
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

proof fn lemma_gave_more(l: Seq<RxPkt>, a: Seq<RxPkt>, s: u64, x: (Seq<u8>, Option<[u8; 16]>))
    requires
        gave(l, s, x),
    ensures
        gave(l + a, s, x),
{
    let (i, j) = choose|i: int, j: int| #[trigger] gave_at(l, i, j, s, x);
    assert((l + a)[i] == l[i]);
    assert(gave_at(l + a, i, j, s, x));
}

/// What gave an ID and its token told the token.
proof fn lemma_gave_token(l: Seq<RxPkt>, s: u64, x: (Seq<u8>, Option<[u8; 16]>), t: Seq<u8>)
    requires
        gave(l, s, x),
        crate::cid::tok_is(x.1, t),
    ensures
        token_told(l, t),
{
    let (i, j) = choose|i: int, j: int| #[trigger] gave_at(l, i, j, s, x);
    assert(token_at(l, i, j, t));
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

proof fn lemma_recorded_more(q: crate::cid::PeerCids, l: Seq<RxPkt>, a: Seq<RxPkt>, q2: crate::cid::PeerCids)
    requires
        recorded_told(q, l),
        q2.received_cids() == q.received_cids(),
    ensures
        recorded_told(q2, l + a),
{
    reveal(recorded_told);
    assert forall|s: u64| #[trigger] q2.received_cids().dom().contains(s) && q2.received_cids()[s].1 is Some implies gave(l + a, s, q2.received_cids()[s]) by {
        assert(q.received_cids().dom().contains(s));
        lemma_gave_more(l, a, s, q.received_cids()[s]);
    }
}

/// The tokens registered are told if those recorded are.
proof fn lemma_registered(o: SpecConn, n: SpecConn, a: Seq<RxPkt>)
    requires
        registered_told(o),
        recorded_told(n.cids.peer_cids, n.rx_log),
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
            let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).4 && crate::cid::tok_is(e[i].2, t@);
            q.lemma_wf();
            reveal(recorded_told);
            assert(q.received_cids().dom().contains(e[i].0));
            assert(q.received_cids()[e[i].0] == (e[i].1@, e[i].2));
            lemma_gave_token(n.rx_log, e[i].0, (e[i].1@, e[i].2), t@);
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
    let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).4 && crate::cid::tok_is(e[i].2, t);
    q.lemma_wf();
    reveal(recorded_told);
    assert(q.received_cids().dom().contains(e[i].0));
    assert(q.received_cids()[e[i].0] == (e[i].1@, e[i].2));
    lemma_gave_token(v.rx_log, e[i].0, (e[i].1@, e[i].2), t);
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
    let k = choose|k: int| 0 <= k < e.len() && (#[trigger] e[k]).4 && crate::cid::tok_is(e[k].2, t);
    let (s, x) = (e[k].0, (e[k].1@, e[k].2));
    q.lemma_wf();
    assert(s >= q.largest_rpt_spec());
    assert(q.received_cids().dom().contains(s));
    assert(q.received_cids()[s] == x);
    reveal(recorded_told);
    assert(gave(v.rx_log, s, x));
    let (i, j) = choose|i: int, j: int| #[trigger] gave_at(v.rx_log, i, j, s, x);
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

/// Frame `j` of packet `i` received gave the ID `c`, as number `s`, with the token `t`; a datagram went under it, we sent no RETIRE_CONNECTION_ID for
/// it, and no frame acted on for certain (`whole_log`) told us to.
pub open spec fn token_held(v: SpecConn, i: int, j: int, s: u64, c: Seq<u8>, t: Seq<u8>) -> bool {
    &&& 0 <= i < v.rx_log.len() && 0 <= j < v.rx_log[i].p.frames.len()
    &&& v.rx_log[i].p.frames[j] matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && seq == s && cid == c && reset_token == t
    &&& gone_under(v.out_log, c)
    &&& !log_frames(v.out_log).contains(SpecFrame::RetireConnectionId(s))
    &&& forall|x: int, y: int|
        0 <= x < whole_log(v).len() && 0 <= y < whole_log(v)[x].p.frames.len() ==> frame_retires_below(#[trigger] whole_log(v)[x].p.frames[y], s)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# An endpoint MUST NOT check for any stateless reset tokens associated
//# with connection IDs it has not used or for connection IDs that have
//# been retired.
/// The connection `v`, which has ended, had `t` for the token of such an ID when it did. All of it is of its logs, which stay.
#[verifier::opaque]
pub open spec fn held_told(v: SpecConn, t: Seq<u8>) -> bool {
    exists|i: int, j: int, s: u64, c: Seq<u8>| #[trigger] token_held(v, i, j, s, c, t)
}

/// A connection that has ended looks for no other token.
pub proof fn lemma_held_told(v: SpecConn, t: Seq<u8>)
    requires
        tokens_given(v),
        v.cids.peer_cids.wf(),
        used_sent(v),
        v.v_reset_matches(t),
        !(v.v_phase_spec() is Open),
    ensures
        held_told(v, t),
{
    let (i, j, s, c) = lemma_held_given(v, t);
    assert(token_held(v, i, j, s, c, t));
    reveal(held_told);
}

/// It says so as long as its logs stay.
pub proof fn lemma_held_still(o: SpecConn, n: SpecConn, t: Seq<u8>)
    requires
        held_told(o, t),
        !(o.v_phase_spec() is Open),
        !(n.v_phase_spec() is Open),
        n.rx_log == o.rx_log,
        n.out_log == o.out_log,
    ensures
        held_told(n, t),
{
    reveal(held_told);
    let (i, j, s, c) = choose|i: int, j: int, s: u64, c: Seq<u8>| #[trigger] token_held(o, i, j, s, c, t);
    assert(whole_log(n) == whole_log(o));
    assert(token_held(n, i, j, s, c, t));
}

/// The token of an ID that nothing was sent with is none that is held.
pub proof fn lemma_held_unused_rejects(v: SpecConn, i: int, j: int, s: u64, c: Seq<u8>, t: Seq<u8>)
    requires
        !gone_under(v.out_log, c),
    ensures
        !token_held(v, i, j, s, c, t),
{
}

/// A step that processes no packet.
pub proof fn lemma_tokens_kept(o: SpecConn, n: SpecConn)
    requires
        tokens_given(o),
        n.cids.peer_cids.received_cids() == o.cids.peer_cids.received_cids(),
        n.cids.peer_cids.wf(),
        n.cids.peer_cids.largest_rpt_spec() == o.cids.peer_cids.largest_rpt_spec(),
        n.rx_log == o.rx_log,
        tokens_moved(o, n),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        o.v_phase_spec() is Open && !(n.v_phase_spec() is Open) ==> rets_below(o.out_log, o.cids.peer_cids),
        // What is sent once it has ended retires nothing.
        !(n.v_phase_spec() is Open) ==> forall|x: u64| #[trigger] log_frames(n.out_log).contains(SpecFrame::RetireConnectionId(x))
            ==> log_frames(o.out_log).contains(SpecFrame::RetireConnectionId(x)),
    ensures
        tokens_given(n),
{
    let z = Seq::<RxPkt>::empty();
    assert(o.rx_log + z =~= o.rx_log);
    lemma_recorded_more(o.cids.peer_cids, o.rx_log, z, n.cids.peer_cids);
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
        v.cids.peer_cids.received_cids() == Map::<u64, (Seq<u8>, Option<[u8; 16]>)>::empty().insert(0u64, (v.hs.ids@.client_scid, None)),
        v.rx_log.len() == 0,
        v.out_log.len() == 0,
    ensures
        tokens_given(v),
{
    reveal(recorded_told);
    reveal(registered_told);
    reveal(floor_told);
    reveal(rets_below);
    assert(log_frames(v.out_log) =~= Seq::<SpecFrame>::empty());
}

/// The packet `x`, whose frames gave what is new.
proof fn lemma_recorded_packet(q: crate::cid::PeerCids, l: Seq<RxPkt>, x: RxPkt, q2: crate::cid::PeerCids)
    requires
        recorded_told(q, l),
        given_by(q, x.p.frames, q2),
    ensures
        recorded_told(q2, l.push(x)),
        q.largest_rpt_spec() <= q2.largest_rpt_spec(),
{
    lemma_recorded_more(q, l, seq![x], q);
    let l2 = l.push(x);
    assert(l + seq![x] =~= l2);
    reveal(recorded_told);
    assert(q.largest_rpt_spec() <= q2.largest_rpt_spec()) by {
        reveal(given_by);
    }
    assert forall|s: u64| #[trigger] q2.received_cids().dom().contains(s) && q2.received_cids()[s].1 is Some implies gave(l2, s, q2.received_cids()[s]) by {
        let j = lemma_given_at(q, x.p.frames, q2, s);
        if recorded_as(q, s, q2.received_cids()[s]) {
            assert(q.received_cids().dom().contains(s));
        } else {
            assert(l2[l.len() as int] == x);
            assert(gave_at(l2, l.len() as int, j, s, q2.received_cids()[s]));
        }
    }
}

/// The packets `add` ran.
proof fn lemma_recorded_ran(l: Seq<RxPkt>, v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn, add: Seq<RxPkt>)
    requires
        recorded_told(v.cids.peer_cids, l),
        packets_got(v, path, len, now, sent, first, ps, v2, add),
        floor_told(v.cids.peer_cids, l),
    ensures
        recorded_told(v2.cids.peer_cids, l + add),
        floor_told(v2.cids.peer_cids, l + add),
        v.cids.peer_cids.largest_rpt_spec() <= v2.cids.peer_cids.largest_rpt_spec(),
    decreases ps.len(),
{
    reveal(packets_got);
    if ps.len() == 0 {
        assert(l + add =~= l);
    } else {
        let y = ps.last();
        let (m, a) = choose|m: SpecConn, a: Seq<RxPkt>|
            packets_got(v, path, len, now, sent, first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, now, sent, first, y, v2, a, add);
        lemma_recorded_ran(l, v, path, len, now, sent, first, ps.drop_last(), m, a);
        reveal(packet_runs);
        if packet_taken(m, path, len, first, y) {
            let q = choose|q: RxQ| #[trigger] frames_run(rxq_of(m), y.kind, y.dcid, y.frames, q) && packet_settles(y.kind, q, rxq_of(v2));
            lemma_given_run(rxq_of(m), y.kind, y.dcid, y.frames, q);
            let x = RxPkt { path, now, sent, p: y };
            lemma_recorded_packet(m.cids.peer_cids, l + a, x, q.peer_cids);
            assert((l + a).push(x) =~= l + add);
            lemma_recorded_more(q.peer_cids, l + add, Seq::empty(), v2.cids.peer_cids);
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
        n.cids.peer_cids.wf(),
        rets_below(o.out_log, o.cids.peer_cids),
        n.out_log == o.out_log,
    ensures
        tokens_given(n),
{
    reveal(conn_rx_logged);
    let l = o.rx_log;
    if ps.len() == 0 {
        assert(n.cids.peer_cids.received_cids() == o.cids.peer_cids.received_cids()) by { reveal(conn_frames_judged); }
        assert(n.cids.peer_cids.largest_rpt_spec() == o.cids.peer_cids.largest_rpt_spec()) by { reveal(conn_frames_judged); }
        lemma_tokens_kept(o, n);
    } else {
        let (v0, k, v, a) = choose|v0: SpecConn, k: int, v: SpecConn, a: Seq<RxPkt>| #[trigger] rx_logged_by(o, n, path, len, now, ps, err, v0, k, v, a);
        let (t, sent, first) = (rx_time(o, now), o.out_log.len(), ps[0].dcid);
        assert(rxq_of(v0) == rxq_of(o));
        assert(v0.cids.peer_cids == o.cids.peer_cids) by { assert(rxq_of(v0).peer_cids == rxq_of(o).peer_cids); }
        lemma_recorded_ran(l, v0, path, len, t, sent, first, ps.take(k), v, a);
        if k < ps.len() && !(n.v_phase_spec() is Open) {
            let x = RxPkt { path, now: t, sent, p: ps[k] };
            assert(given_by(v.cids.peer_cids, ps[k].frames, n.cids.peer_cids)) by { reveal(packet_stops); }
            lemma_recorded_packet(v.cids.peer_cids, l + a, x, n.cids.peer_cids);
            assert((l + a).push(x) =~= l + a.push(x));
            lemma_registered(o, n, a.push(x));
            assert(n.rx_log.drop_last() =~= l + a);
            lemma_floor_more(v.cids.peer_cids, l + a, n.cids.peer_cids);
            lemma_rets_more(o.out_log, o.cids.peer_cids, n.cids.peer_cids);
        } else {
            assert(n.cids.peer_cids.received_cids() == v.cids.peer_cids.received_cids() && n.cids.peer_cids.largest_rpt_spec() == v.cids.peer_cids.largest_rpt_spec()) by {
                reveal(packet_stops);
                if n.v_phase_spec() is Open {
                    assert(rxq_of(n).peer_cids == rxq_of(v).peer_cids);
                }
            }
            lemma_recorded_more(v.cids.peer_cids, l + a, Seq::empty(), n.cids.peer_cids);
            assert((l + a) + Seq::<RxPkt>::empty() =~= l + a);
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
