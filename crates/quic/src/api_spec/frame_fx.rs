//! What a received frame does (RFC 9000 §13.1: "all frames contained in the packet have been processed"): one relation
//! per frame over the connection's view, and their chain over a packet's frames. The recovery's part (ACK, §9.4's reset)
//! is `rx_rec_steps`' (conn/rx_rec.rs), a refusal's `conn_close_refused`'s (conn/rfcq.rs). Spec only.
use vstd::prelude::*;

use super::conn_view::*;
#[cfg(verus_keep_ghost)]
use crate::cid::{cids_raised, local_has_seq, peer_clash, peer_has_seq, peer_same, rpt_applied};
use crate::cid::{LocalCids, PeerCids};
use crate::frame::SpecFrame;
use crate::lifecycle::Phase;
use crate::datagram::SpecPlain;
use crate::datagram::PathId;
use crate::path::PathState;
#[cfg(verus_keep_ghost)]
use crate::path::{MAX_PATHS, MAX_RESPONSES};
use crate::path::Paths;
#[cfg(verus_keep_ghost)]
use crate::recv_stream::event_views;
#[cfg(verus_keep_ghost)]
use crate::streams::{frame_post, is_stream_layer_frame};

verus! {

/// Only marks of use differ: `n` holds `o`'s CIDs, retirements and largest Retire Prior To.
#[verifier::opaque]
pub open spec fn marks_only(o: PeerCids, n: PeerCids) -> bool {
    &&& n.entries().len() == o.entries().len()
    &&& forall|i: int| 0 <= i < o.entries().len() ==> {
        &&& (#[trigger] n.entries()[i]).0 == o.entries()[i].0
        &&& n.entries()[i].1@ == o.entries()[i].1@
        &&& n.entries()[i].2 == o.entries()[i].2
        &&& o.entries()[i].3 ==> n.entries()[i].3
    }
    &&& n.zero_len_spec() == o.zero_len_spec()
    &&& n.received_cids() == o.received_cids()
    &&& n.largest_rpt_spec() == o.largest_rpt_spec()
    &&& n.retire_pending_spec() == o.retire_pending_spec()
    &&& n.retire_unacked_spec() == o.retire_unacked_spec()
}

pub proof fn lemma_marks_refl(o: PeerCids)
    ensures
        marks_only(o, o),
{
    reveal(marks_only);
}

/// Marks of use judge no NEW_CONNECTION_ID.
pub proof fn lemma_marks_ids(o: PeerCids, n: PeerCids)
    requires
        marks_only(o, n),
    ensures
        crate::conn::peer_ids_same(o, n),
{
    reveal(marks_only);
}

pub proof fn lemma_marks_trans(a: PeerCids, b: PeerCids, c: PeerCids)
    requires
        marks_only(a, b),
        marks_only(b, c),
    ensures
        marks_only(a, c),
{
    reveal(marks_only);
    assert forall|i: int| 0 <= i < a.entries().len() implies {
        &&& (#[trigger] c.entries()[i]).0 == a.entries()[i].0
        &&& c.entries()[i].1@ == a.entries()[i].1@
        &&& c.entries()[i].2 == a.entries()[i].2
        &&& a.entries()[i].3 ==> c.entries()[i].3
    } by {
        assert(b.entries()[i].0 == a.entries()[i].0);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
//# A receiver
//# MUST ignore any Retire Prior To fields that do not increase the
//# largest received Retire Prior To value.
/// NEW_CONNECTION_ID taken into `o`: a repeat, or a sequence number already below the largest Retire Prior To, that
/// raises no Retire Prior To changes nothing; else the CID is active, those below `rpt` are not, and each sequence number
/// the raise passed is queued for RETIRE_CONNECTION_ID. A CID we retired with its path comes back in no repeat: only the
/// Retire Prior To counts.
pub open spec fn new_cid_taken(o: PeerCids, n: PeerCids, seq: u64, rpt: u64, cid: Seq<u8>, tok: Seq<u8>) -> bool {
    let same = peer_same(o.entries(), seq, cid, tok);
    &&& !o.zero_len_spec()
    &&& !peer_clash(o.entries(), seq, cid, tok)
    &&& if (same && rpt <= o.largest_rpt_spec()) || (!same && seq < o.largest_rpt_spec()) {
        n == o
    } else if !same && o.evicted(seq) {
        if rpt <= o.largest_rpt_spec() {
            n == o
        } else {
            cids_raised(o, n, rpt)
        }
    } else {
        &&& n.largest_rpt_spec() == if rpt > o.largest_rpt_spec() { rpt } else { o.largest_rpt_spec() }
        &&& forall|s: u64| #[trigger]
            peer_has_seq(n.entries(), s) <==> (s == seq || (peer_has_seq(o.entries(), s) && s >= rpt))
        &&& rpt_applied(o, n, seq, cid, tok, rpt)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
//# Receipt of a RETIRE_CONNECTION_ID frame containing a sequence number
//# greater than any previously sent to the peer MUST be treated as a
//# connection error of type PROTOCOL_VIOLATION.
/// RETIRE_CONNECTION_ID taken: of a sequence number we sent and not the packet's own DCID's, which is then no active one
/// of ours.
pub open spec fn retire_taken(o: LocalCids, n: LocalCids, seq: u64, dcid: Seq<u8>) -> bool {
    &&& seq <= o.max_sent_spec()
    &&& forall|i: int| 0 <= i < o.active_spec().len() && (#[trigger] o.active_spec()[i]).0 == seq ==> o.active_spec()[i].1@ != dcid
    &&& !local_has_seq(n.active_spec(), seq)
}

/// Every validated path of `b` was one of `a` and validated there.
pub open spec fn none_validated(a: SpecConn, b: SpecConn) -> bool {
    forall|q: PathId| #[trigger] b.paths.paths.has(q) && b.paths.paths.state_spec(q) is Validated
        ==> a.paths.paths.has(q) && a.paths.paths.state_spec(q) is Validated
}

/// The streams are as they were, or gone with a close.
pub open spec fn streams_still(a: SpecConn, b: SpecConn) -> bool {
    b.streams.streams == a.streams.streams || b.streams.streams is None
}

/// Frame `f` of a packet to `dcid` on `path` was processed (`Ok`), taking `a` to `b`.
#[verifier::opaque]
pub open spec fn frame_fx(a: SpecConn, b: SpecConn, path: PathId, dcid: Seq<u8>, f: SpecFrame) -> bool {
    &&& f is Padding || f is Ping ==> b == a
    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.2
    //# The draining state is entered once an endpoint receives a
    //# CONNECTION_CLOSE frame, which indicates that its peer is closing or
    //# draining.
    &&& f is ConnectionClose ==> b.lc.lc.phase_spec() is Draining
    &&& is_stream_layer_frame(f) ==> (a.streams.streams matches Some(s0) && b.streams.streams matches Some(s1)
        && frame_post(s0, s1, f, event_views(a.streams.events), event_views(b.streams.events), Ok(())))
    // §4.1, §4.6: no other frame gives credit.
    &&& !is_stream_layer_frame(f) ==> streams_still(a, b)
    &&& f matches SpecFrame::NewConnectionId { seq, retire_prior_to, cid, reset_token } ==> exists|m: PeerCids| #[trigger]
        marks_only(m, b.cids.peer_cids) && new_cid_taken(a.cids.peer_cids, m, seq, retire_prior_to, cid, reset_token)
    &&& f matches SpecFrame::RetireConnectionId(s) ==> retire_taken(a.cids.local_cids, b.cids.local_cids, s, dcid)
    // §8.2.2: the response is owed on the path the challenge arrived on, unless `MAX_RESPONSES` are.
    &&& f matches SpecFrame::PathChallenge(d) ==> (a.paths.paths.path(path).responses.len() < MAX_RESPONSES ==> {
        let (ra, rb) = (a.paths.paths.path(path).responses, b.paths.paths.path(path).responses);
        rb.len() == ra.len() + 1 && rb.drop_last() == ra && rb.last()@ == d
    })
    // §8.2.3: only the path whose outstanding challenge carried this data is validated.
    // No other frame validates a path (§8.1; the handshake path: `packet_recorded`).
    &&& !(f is PathResponse) ==> forall|q: PathId| #[trigger] a.paths.paths.has(q) && b.paths.paths.state_spec(q) is Validated
        ==> a.paths.paths.state_spec(q) is Validated
    &&& f matches SpecFrame::PathResponse(d) ==> forall|q: PathId| #[trigger] a.paths.paths.has(q)
        && !(a.paths.paths.state_spec(q) is Validated) && b.paths.paths.state_spec(q) is Validated
        ==> (a.paths.paths.path(q).challenge matches Some((x, _, _)) && x@ == d && !a.paths.paths.path(q).owed)
}

/// The frames `fs` of one packet processed in order, each by `frame_fx`, from `a` to `b`.
#[verifier::opaque]
pub open spec fn frames_fx(a: SpecConn, b: SpecConn, path: PathId, dcid: Seq<u8>, fs: Seq<SpecFrame>) -> bool
    decreases fs.len(),
{
    if fs.len() == 0 {
        b == a
    } else {
        // The trigger is not the recursive call: Verus does not match that one through the fuel.
        exists|m: SpecConn| frames_fx(a, m, path, dcid, fs.drop_last()) && #[trigger] frame_fx(m, b, path, dcid, fs.last())
    }
}

pub proof fn lemma_frames_fx_nil(a: SpecConn, path: PathId, dcid: Seq<u8>)
    ensures
        frames_fx(a, a, path, dcid, Seq::<SpecFrame>::empty()),
{
    reveal(frames_fx);
}

pub proof fn lemma_frames_fx_push(a: SpecConn, m: SpecConn, b: SpecConn, path: PathId, dcid: Seq<u8>, fs: Seq<SpecFrame>, f: SpecFrame)
    requires
        frames_fx(a, m, path, dcid, fs),
        frame_fx(m, b, path, dcid, f),
    ensures
        frames_fx(a, b, path, dcid, fs.push(f)),
{
    let t = fs.push(f);
    assert(t.drop_last() =~= fs);
    assert(t.last() == f);
    reveal(frames_fx);
    assert(frames_fx(a, m, path, dcid, t.drop_last()) && frame_fx(m, b, path, dcid, t.last()));
}

/// The frames of a packet processed in order: all of them, unless one ended the connection (a CONNECTION_CLOSE; §5.1.2's
/// silent close).
#[verifier::opaque]
pub open spec fn frames_done(a: SpecConn, b: SpecConn, path: PathId, dcid: Seq<u8>, fs: Seq<SpecFrame>) -> bool {
    exists|n: int| 0 <= n <= fs.len() && #[trigger] frames_fx(a, b, path, dcid, fs.take(n)) && (b.lc.lc.phase_spec() is Open ==> n == fs.len())
}

pub proof fn lemma_frames_done(a: SpecConn, b: SpecConn, path: PathId, dcid: Seq<u8>, fs: Seq<SpecFrame>, n: int)
    requires
        0 <= n <= fs.len(),
        frames_fx(a, b, path, dcid, fs.take(n)),
        b.lc.lc.phase_spec() is Open ==> n == fs.len(),
    ensures
        frames_done(a, b, path, dcid, fs),
{
    reveal(frames_done);
}

/// A packet whose frames were all processed, taking the connection to `m`, was then recorded for acknowledgment; nothing
/// the frames did is undone.
#[verifier::opaque]
pub open spec fn packet_recorded(m: SpecConn, b: SpecConn, p: SpecPlain) -> bool {
    &&& b.v_recv(p.kind).received_pns().contains(p.pn)
    &&& b.lc.lc == m.lc.lc
    &&& b.streams.streams == m.streams.streams
    &&& b.streams.events == m.streams.events
    &&& b.cids.local_cids == m.cids.local_cids
    &&& marks_only(m.cids.peer_cids, b.cids.peer_cids)
    // §8.1: only a Handshake packet, and only the handshake's own path.
    &&& forall|q: PathId| #[trigger] m.paths.paths.has(q) && b.paths.paths.state_spec(q) is Validated
        && !(m.paths.paths.state_spec(q) is Validated) ==> p.kind is Handshake && q == m.hs.hs_path
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
//# A packet MUST NOT be acknowledged until packet protection has been
//# successfully removed and all frames contained in the packet have been
//# processed.
/// Packet `p` processed: its frames, then its record.
#[verifier::opaque]
pub open spec fn packet_fx(a: SpecConn, b: SpecConn, path: PathId, p: SpecPlain) -> bool {
    exists|m: SpecConn| #[trigger] frames_done(a, m, path, p.dcid, p.frames) && if m.lc.lc.phase_spec() is Open {
        packet_recorded(m, b, p)
    } else {
        b == m
    }
}

pub proof fn lemma_packet_fx(a: SpecConn, m: SpecConn, b: SpecConn, path: PathId, p: SpecPlain)
    requires
        frames_done(a, m, path, p.dcid, p.frames),
        m.lc.lc.phase_spec() is Open ==> packet_recorded(m, b, p),
        !(m.lc.lc.phase_spec() is Open) ==> b == m,
    ensures
        packet_fx(a, b, path, p),
{
    reveal(packet_fx);
}

/// Only the clock, the paths and the recovery's slots moved: a datagram counted (§8.1), its path admitted (§9), not yet
/// validated.
pub open spec fn path_only(a: SpecConn, b: SpecConn) -> bool {
    &&& b == (SpecConn { now: b.now, paths: b.paths, rs: b.rs, ..a })
    &&& none_validated(a, b)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# When an endpoint issues a connection ID, it MUST accept packets that
//# carry this connection ID for the duration of the connection or until
//# its peer invalidates the connection ID via a RETIRE_CONNECTION_ID
//# frame (Section 19.16).
/// The path table takes no path under `path`: it is full, or the ID's slot is in use or past it (`Paths::insert`).
pub open spec fn no_slot(ps: Paths, path: PathId) -> bool {
    ps.ids().len() >= MAX_PATHS || !ps.fresh_id(path)
}

/// Packet `p` of a datagram whose first packet went to `first`: dropped, with nothing changed, if §12.2 or the gate says
/// so (`v_gate_spec`: its level's keys, our active CID, no duplicate, room for its challenges) or its new path finds the
/// table full; else processed.
#[verifier::opaque]
pub open spec fn one_fx(a: SpecConn, b: SpecConn, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain) -> bool {
    if !(p.dcid == first && a.v_gate_spec(path, len, p)) {
        b == a
    } else {
        ||| b == a && !a.paths.paths.has(path) && no_slot(a.paths.paths, path)
        ||| exists|m: SpecConn| path_only(a, m) && #[trigger] packet_fx(m, b, path, p)
    }
}

pub proof fn lemma_one_fx(a: SpecConn, m: SpecConn, b: SpecConn, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain)
    requires
        p.dcid == first,
        a.v_gate_spec(path, len, p),
        path_only(a, m),
        packet_fx(m, b, path, p),
    ensures
        one_fx(a, b, path, len, first, p),
{
    reveal(one_fx);
}

/// A packet dropped: §12.2 or the gate says so, or its new path finds the table full.
pub proof fn lemma_one_fx_still(a: SpecConn, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain)
    requires
        !(p.dcid == first && a.v_gate_spec(path, len, p)) || !a.paths.paths.has(path) && no_slot(a.paths.paths, path),
    ensures
        one_fx(a, a, path, len, first, p),
{
    reveal(one_fx);
}

/// The packets `ps` of a datagram, each by `one_fx`, in order.
#[verifier::opaque]
pub open spec fn pkts_fx(a: SpecConn, b: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>) -> bool
    decreases ps.len(),
{
    if ps.len() == 0 {
        b == a
    } else {
        exists|m: SpecConn| pkts_fx(a, m, path, len, first, ps.drop_last()) && #[trigger] one_fx(m, b, path, len, first, ps.last())
    }
}

pub proof fn lemma_pkts_fx_nil(a: SpecConn, path: PathId, len: usize, first: Seq<u8>)
    ensures
        pkts_fx(a, a, path, len, first, Seq::<SpecPlain>::empty()),
{
    reveal(pkts_fx);
}

pub proof fn lemma_pkts_fx_push(a: SpecConn, m: SpecConn, b: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, p: SpecPlain)
    requires
        pkts_fx(a, m, path, len, first, ps),
        one_fx(m, b, path, len, first, p),
    ensures
        pkts_fx(a, b, path, len, first, ps.push(p)),
{
    let t = ps.push(p);
    assert(t.drop_last() =~= ps);
    assert(t.last() == p);
    reveal(pkts_fx);
    assert(pkts_fx(a, m, path, len, first, t.drop_last()) && one_fx(m, b, path, len, first, t.last()));
}

/// The packets processed in order from `a`: all of them, unless one ended the connection or found the path table full.
#[verifier::opaque]
pub open spec fn pkts_done(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>) -> bool {
    exists|n: int| 0 <= n <= ps.len() && #[trigger] pkts_fx(a, b, path, len, ps[0].dcid, ps.take(n)) && (n == ps.len()
        || !(b.lc.lc.phase_spec() is Open) || !b.paths.paths.has(path) && no_slot(b.paths.paths, path))
}

pub proof fn lemma_pkts_done(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, n: int)
    requires
        0 <= n <= ps.len(),
        pkts_fx(a, b, path, len, ps[0].dcid, ps.take(n)),
        n == ps.len() || !(b.lc.lc.phase_spec() is Open) || !b.paths.paths.has(path) && no_slot(b.paths.paths, path),
    ensures
        pkts_done(a, b, path, len, ps),
{
    reveal(pkts_done);
}

/// §12.2, §13.1: a datagram on an open connection. Counted, then its packets processed in order; or it closes the
/// connection with an error (whose reason `conn_close_refused` gives). `l`: the log of the packets is apart (`conn_rx_logged`).
#[verifier::opaque]
pub open spec fn dgram_fx(old: SpecConn, new: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>) -> bool {
    if old.lc.lc.phase_spec() is Open && packets.len() > 0 {
        ||| new.lc.lc.phase_spec() is Closing && new.streams.streams is None
        ||| exists|a: SpecConn, l: Seq<RxPkt>| path_only(old, a) && #[trigger] pkts_done(a, SpecConn { rx_log: l, ..new }, path, len, packets)
    } else {
        streams_still(old, new)
    }
}

/// `dgram_fx` reads no log: `c` is `b` but for the logs' own fields.
pub proof fn lemma_fx_relogged(a: SpecConn, b: SpecConn, c: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>)
    requires
        dgram_fx(a, b, path, len, packets),
        c == (SpecConn { rx_log: c.rx_log, ..b }),
    ensures
        dgram_fx(a, c, path, len, packets),
{
    reveal(dgram_fx);
    if a.lc.lc.phase_spec() is Open && packets.len() > 0 && !(b.lc.lc.phase_spec() is Closing && b.streams.streams is None) {
        let (x, l) = choose|x: SpecConn, l: Seq<RxPkt>| path_only(a, x) && #[trigger] pkts_done(x, SpecConn { rx_log: l, ..b }, path, len, packets);
        assert(pkts_done(x, SpecConn { rx_log: l, ..c }, path, len, packets));
    }
}

} // verus!
