//! What each received frame does to the connection (T4): the code it closes the connection
//! with, if it breaks a rule of RFC 9000 (`frame_stop`), else how what later frames are judged by moves (`frame_moves`);
//! and the run of a packet's frames in order (`frames_run`, `frames_out`). `None` means the frame closes nothing, so
//! each clause that names `frame_stop` is the RFC's MUST and its converse.
use super::*;
// Spec-only names: erased in a plain build.
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_paths::{ids_stand, path_followed, paths_stand, reaches};
use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::v_count_ch;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold::{self, lemma_unfold_v_gate_spec};
#[cfg(verus_keep_ghost)]
use crate::cid::{local_has_seq, peer_clash, peer_has_seq, peer_same, tok_is};
#[allow(unused_imports)]
use crate::cid::{LocalCids, LocalEntry, PeerCids};
#[allow(unused_imports)]
use crate::codes::{CONNECTION_ID_LIMIT_ERROR, CRYPTO_BUFFER_EXCEEDED, FINAL_SIZE_ERROR, FLOW_CONTROL_ERROR, PROTOCOL_VIOLATION};
#[cfg(verus_keep_ghost)]
use crate::crypto_stream::crypto_allowed_err;
#[allow(unused_imports)]
use crate::crypto_stream::CryptoStream;
#[cfg(verus_keep_ghost)]
use crate::streams::{frame_stream_id, rfc_stream_frame_check, rx_trace_after, stop_ins};
#[allow(unused_imports)]
use crate::streams::Streams;

verus! {

broadcast use crate::api_spec::conn_paths::lemma_homes_refl;

/// What a received frame is judged by: per space the packet numbers not yet sent, per level the CRYPTO frames received,
/// the streams (what each received, the limits sent), and both sides' connection IDs.
pub ghost struct RxQ {
    pub pn_i: u64,
    pub pn_h: u64,
    pub pn_1: u64,
    pub crx_i: CryptoStream,
    pub crx_h: CryptoStream,
    pub crx_1: CryptoStream,
    /// Initial and Handshake not discarded (RFC 9001 §4.9).
    pub live_i: bool,
    pub live_h: bool,
    pub streams: Option<Streams>,
    pub local_cids: LocalCids,
    pub peer_cids: PeerCids,
    pub cid_limit: u64,
}

impl RxQ {
    pub open spec fn next_pn(self, k: PacketKind) -> u64 {
        match k {
            PacketKind::Initial => self.pn_i,
            PacketKind::Handshake => self.pn_h,
            PacketKind::OneRtt => self.pn_1,
        }
    }

    pub open spec fn crx(self, k: PacketKind) -> CryptoStream {
        match k {
            PacketKind::Initial => self.crx_i,
            PacketKind::Handshake => self.crx_h,
            PacketKind::OneRtt => self.crx_1,
        }
    }

    /// Frames of level `k` may still come.
    pub open spec fn opens(self, k: PacketKind) -> bool {
        match k {
            PacketKind::Initial => self.live_i,
            PacketKind::Handshake => self.live_h,
            PacketKind::OneRtt => true,
        }
    }
}

/// `RxQ` of a connection's view.
pub open spec fn rxq_of(v: SpecConn) -> RxQ {
    RxQ {
        pn_i: v.spaces.sent_i.next_pn,
        pn_h: v.spaces.sent_h.next_pn,
        pn_1: v.spaces.sent_1.next_pn,
        crx_i: v.crypto.crx_i,
        crx_h: v.crypto.crx_h,
        crx_1: v.crypto.crx_1,
        live_i: v.live.live_i,
        live_h: v.live.live_h,
        streams: v.streams.streams,
        local_cids: v.cids.local_cids,
        peer_cids: v.cids.peer_cids,
        cid_limit: v.hs.local_tp.active_connection_id_limit,
    }
}

/// A STREAM-layer frame: the direction, creation and limit table (§4.6, §19.4 to §19.13), then for STREAM and
/// RESET_STREAM the final size (§4.5) and the limits sent (§4.1). A stream forgotten after its final size is known
/// judges nothing (§4.5: "Generating these errors is not mandatory").
pub open spec fn stream_stop(s: Streams, f: SpecFrame) -> Option<u64> {
    match rfc_stream_frame_check(s.ids_spec(), f) {
        Some(c) => Some(c),
        None => if !s.fc_judged(f) {
            None
        } else if s.final_size_bad(frame_stream_id(f)->0, f) {
            Some(FINAL_SIZE_ERROR)
        } else if s.flow_bad(frame_stream_id(f)->0, f) {
            Some(FLOW_CONTROL_ERROR)
        } else {
            None
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
//# An endpoint that is sending packets with a zero-length Destination
//# Connection ID MUST treat receipt of a NEW_CONNECTION_ID frame as a
//# connection error of type PROTOCOL_VIOLATION.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# After processing a NEW_CONNECTION_ID frame and
//# adding and retiring active connection IDs, if the number of active
//# connection IDs exceeds the value advertised in its
//# active_connection_id_limit transport parameter, an endpoint MUST
//# close the connection with an error of type CONNECTION_ID_LIMIT_ERROR.
pub open spec fn new_cid_stop(p: PeerCids, limit: u64, seq: u64, rpt: u64, cid: Seq<u8>, token: Seq<u8>) -> Option<u64> {
    if p.zero_len_spec() || peer_clash(p.entries(), seq, cid, token) {
        Some(PROTOCOL_VIOLATION)
    } else if !peer_same(p.entries(), seq, cid, token) && p.cid_limit_hit(seq, rpt, limit) {
        Some(CONNECTION_ID_LIMIT_ERROR)
    } else {
        None
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
//# Receipt of a RETIRE_CONNECTION_ID frame containing a sequence number
//# greater than any previously sent to the peer MUST be treated as a
//# connection error of type PROTOCOL_VIOLATION.
pub open spec fn retire_stop(l: LocalCids, dcid: Seq<u8>, seq: u64) -> Option<u64> {
    if seq > l.max_sent_spec() || exists|i: int|
        0 <= i < l.active_spec().len() && (#[trigger] l.active_spec()[i]).0 == seq && l.active_spec()[i].1@ == dcid {
        Some(PROTOCOL_VIOLATION)
    } else {
        None
    }
}

/// `new_cid_stop`'s frame taken: the client gave `cid` with `seq`, and we retire every sequence number below the largest
/// Retire Prior To (§5.1.2), each it passes queued for a RETIRE_CONNECTION_ID (§19.15). One already below it, or a repeat,
/// is not recorded again.
pub open spec fn new_cid_moves(p: PeerCids, limit: u64, seq: u64, rpt: u64, cid: Seq<u8>, token: Seq<u8>, p2: PeerCids) -> bool {
    let (m, m2) = (p.received_cids(), p2.received_cids());
    &&& p2.wf()
    &&& p.entries().len() <= limit ==> p2.entries().len() <= limit
    &&& p2.zero_len_spec() == p.zero_len_spec()
    &&& p2.largest_rpt_spec() == if rpt > p.largest_rpt_spec() { rpt } else { p.largest_rpt_spec() }
    &&& p2.retire_pending_spec() == p.retire_pending_spec() + crate::cid::seq_range(p.largest_rpt_spec(), rpt)
    &&& p2.retire_unacked_spec() == p.retire_unacked_spec()
    &&& p2.acked() == p.acked()
    &&& forall|s: u64| s >= p2.largest_rpt_spec() ==> #[trigger] p2.evicted(s) == p.evicted(s)
    // One sent with stays marked so, until it is to be retired (RFC 9000 §10.3.1).
    &&& forall|s: u64| s >= p2.largest_rpt_spec() && crate::cid_went::went(p.entries(), s) ==> #[trigger] crate::cid_went::went(p2.entries(), s)
    &&& forall|s: u64, x: u64| #![trigger crate::cid_went::went_on(p2.entries(), s, x)] s >= p2.largest_rpt_spec() && crate::cid_went::went_on(p.entries(), s, x)
        ==> crate::cid_went::went_on(p2.entries(), s, x)
    &&& if peer_has_seq(p.entries(), seq) || seq < p.largest_rpt_spec() || p.evicted(seq) {
        m2 == m
    } else {
        &&& m2.dom() == m.dom().insert(seq)
        &&& forall|s: u64| s != seq && #[trigger] m.dom().contains(s) ==> m2[s] == m[s]
        &&& m2[seq].0 == cid && tok_is(m2[seq].1, token)
    }
}

/// `PeerCids::on_new_cid` took the frame, leaving `p1`; which IDs are in use then changed (split from `on_cid_frame` for the
/// rlimit).
pub(super) proof fn lemma_new_cid_moves(p: PeerCids, limit: u64, seq: u64, rpt: u64, cid: Seq<u8>, token: [u8; 16], p1: PeerCids, p2: PeerCids)
    requires
        p.wf(),
        p1.wf(),
        p2.wf(),
        peer_ids_same(p1, p2),
        p.entries().len() <= limit ==> p1.entries().len() <= limit,
        p1.zero_len_spec() == p.zero_len_spec(),
        p1.acked() == p.acked(),
        p1.largest_rpt_spec() == if rpt > p.largest_rpt_spec() { rpt } else { p.largest_rpt_spec() },
        p1.retire_pending_spec() == p.retire_pending_spec() + crate::cid::seq_range(p.largest_rpt_spec(), rpt),
        p1.retire_unacked_spec() == p.retire_unacked_spec(),
        p2.retire_pending_spec() == p1.retire_pending_spec() && p2.retire_unacked_spec() == p1.retire_unacked_spec(),
        forall|s: u64| s >= p1.largest_rpt_spec() ==> #[trigger] p1.evicted(s) == p.evicted(s),
        crate::cid::cids_step(p.entries(), p.received_cids(), p1.entries(), p1.received_cids()),
        p1.received_cids() == if peer_has_seq(p.entries(), seq) || seq < p.largest_rpt_spec() || p.evicted(seq) {
            p.received_cids()
        } else {
            p.received_cids().insert(seq, (cid, Some(token)))
        },
    ensures
        new_cid_moves(p, limit, seq, rpt, cid, token@, p2),
{
    crate::rfc_cids::lemma_entries_len(p1, p2);
    crate::cid_went::lemma_new_went(p, p1);
    p.lemma_wf();
    let m = p.received_cids();
    if !(peer_has_seq(p.entries(), seq) || seq < p.largest_rpt_spec() || p.evicted(seq)) {
        assert(p2.received_cids().dom() =~= m.dom().insert(seq));
    }
    assert forall|s: u64| s >= p2.largest_rpt_spec() implies #[trigger] p2.evicted(s) == p.evicted(s) by {
        assert(p2.evicted(s) == p1.evicted(s));
    }
}

/// Frame `f` is the NEW_CONNECTION_ID of the ID and token `x`, with number `s`.
pub open spec fn frame_gives(f: SpecFrame, s: u64, x: (Seq<u8>, Option<[u8; 16]>)) -> bool {
    f matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && seq == s && cid == x.0 && tok_is(x.1, reset_token)
}

/// Every connection ID that `p2` records, with its token, `p` records too, or one of the frames `fs` gave it.
#[verifier::opaque]
pub open spec fn given_by(p: PeerCids, fs: Seq<SpecFrame>, p2: PeerCids) -> bool {
    // Retire Prior To only rises (§19.15).
    &&& p.largest_rpt_spec() <= p2.largest_rpt_spec()
    &&& forall|s: u64| #[trigger] p2.received_cids().dom().contains(s) ==> recorded_as(p, s, p2.received_cids()[s]) || exists|i: int|
        0 <= i < fs.len() && #[trigger] frame_gives(fs[i], s, p2.received_cids()[s])
}

/// A NEW_CONNECTION_ID frame `f` asks for no more to be retired than what is below `b`.
pub open spec fn frame_retires_below(f: SpecFrame, b: u64) -> bool {
    f matches SpecFrame::NewConnectionId { retire_prior_to, .. } ==> retire_prior_to <= b
}

/// `p` records the ID and token `x` as number `s`.
pub open spec fn recorded_as(p: PeerCids, s: u64, x: (Seq<u8>, Option<[u8; 16]>)) -> bool {
    p.received_cids().dom().contains(s) && p.received_cids()[s] == x
}

pub proof fn lemma_given_same(p: PeerCids, fs: Seq<SpecFrame>, p2: PeerCids)
    requires
        p2.received_cids() == p.received_cids(),
        p2.largest_rpt_spec() == p.largest_rpt_spec(),
    ensures
        given_by(p, fs, p2),
{
    reveal(given_by);
}

/// What frame `n` gave comes after what the first `n` did.
pub proof fn lemma_given_on(p: PeerCids, fs: Seq<SpecFrame>, n: int, p1: PeerCids, p2: PeerCids)
    requires
        0 <= n < fs.len(),
        given_by(p, fs.take(n), p1),
        given_by(p1, seq![fs[n]], p2),
    ensures
        given_by(p, fs.take(n + 1), p2),
        given_by(p, fs, p2),
{
    lemma_given_in(p, fs, n, p1, p2, fs);
    lemma_given_in(p, fs, n, p1, p2, fs.take(n + 1));
}

/// The ID that `p2` records as number `s`: `p` has it, or the frame at the index returned gave it.
pub proof fn lemma_given_at(p: PeerCids, fs: Seq<SpecFrame>, p2: PeerCids, s: u64) -> (i: int)
    requires
        given_by(p, fs, p2),
        p2.received_cids().dom().contains(s),
    ensures
        recorded_as(p, s, p2.received_cids()[s]) || (0 <= i < fs.len() && frame_gives(fs[i], s, p2.received_cids()[s])),
{
    reveal(given_by);
    if recorded_as(p, s, p2.received_cids()[s]) {
        0
    } else {
        choose|i: int| 0 <= i < fs.len() && #[trigger] frame_gives(fs[i], s, p2.received_cids()[s])
    }
}

proof fn lemma_given_in(p: PeerCids, fs: Seq<SpecFrame>, n: int, p1: PeerCids, p2: PeerCids, gs: Seq<SpecFrame>)
    requires
        0 <= n < fs.len(),
        given_by(p, fs.take(n), p1),
        given_by(p1, seq![fs[n]], p2),
        n < gs.len(),
        forall|i: int| 0 <= i <= n ==> #[trigger] gs[i] == fs[i],
    ensures
        given_by(p, gs, p2),
{
    reveal(given_by);
    let (m, m1, m2) = (p.received_cids(), p1.received_cids(), p2.received_cids());
    let (a, b) = (fs.take(n), seq![fs[n]]);
    assert forall|s: u64| #[trigger] m2.dom().contains(s) && !(m.dom().contains(s) && m[s] == m2[s]) implies exists|i: int|
        0 <= i < gs.len() && #[trigger] frame_gives(gs[i], s, m2[s]) by {
        let k = lemma_given_at(p1, b, p2, s);
        if 0 <= k < b.len() && frame_gives(b[k], s, m2[s]) {
            assert(gs[n] == fs[n]);
            assert(frame_gives(gs[n], s, m2[s]));
        } else {
            let i = lemma_given_at(p, a, p1, s);
            assert(gs[i] == fs[i]);
            assert(frame_gives(gs[i], s, m2[s]));
        }
    }
}

/// The frames that ran gave what they left recorded.
pub proof fn lemma_given_run(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, q2: RxQ)
    requires
        frames_run(q, k, dcid, fs, q2),
    ensures
        given_by(q.peer_cids, fs, q2.peer_cids),
        forall|j: int| 0 <= j < fs.len() ==> frame_retires_below(#[trigger] fs[j], q2.peer_cids.largest_rpt_spec()),
    decreases fs.len(),
{
    reveal(frames_run);
    if fs.len() == 0 {
        lemma_given_same(q.peer_cids, fs, q2.peer_cids);
    } else {
        let n = fs.len() - 1;
        let m = choose|m: RxQ| frames_run(q, k, dcid, fs.drop_last(), m) && #[trigger] frame_runs(m, k, dcid, fs.last(), q2);
        lemma_given_run(q, k, dcid, fs.drop_last(), m);
        assert(given_by(m.peer_cids, seq![fs[n]], q2.peer_cids)) by {
            reveal(frame_moves);
            reveal(given_by);
            assert(seq![fs[n]][0] == fs[n]);
            assert forall|s: u64| #[trigger] q2.peer_cids.received_cids().dom().contains(s) && !(m.peer_cids.received_cids().dom().contains(s) && m.peer_cids.received_cids()[s] == q2.peer_cids.received_cids()[s])
                implies frame_gives(seq![fs[n]][0], s, q2.peer_cids.received_cids()[s]) by {}
        }
        assert(fs.drop_last() =~= fs.take(n));
        lemma_given_on(q.peer_cids, fs, n, m.peer_cids, q2.peer_cids);
        assert(m.peer_cids.largest_rpt_spec() <= q2.peer_cids.largest_rpt_spec()) by { reveal(given_by); }
        assert forall|j: int| 0 <= j < fs.len() implies frame_retires_below(#[trigger] fs[j], q2.peer_cids.largest_rpt_spec()) by {
            if j < n {
                assert(fs.drop_last()[j] == fs[j]);
            } else {
                reveal(frame_moves);
            }
        }
    }
}

/// `new_cid_moves`, of the frame alone.
pub proof fn lemma_given_new(p: PeerCids, limit: u64, seq: u64, rpt: u64, cid: Seq<u8>, token: Seq<u8>, p2: PeerCids)
    requires
        new_cid_moves(p, limit, seq, rpt, cid, token, p2),
    ensures
        given_by(p, seq![SpecFrame::NewConnectionId { seq, retire_prior_to: rpt, cid, reset_token: token }], p2),
{
    reveal(given_by);
    let f = SpecFrame::NewConnectionId { seq, retire_prior_to: rpt, cid, reset_token: token };
    let (m, m2) = (p.received_cids(), p2.received_cids());
    assert(seq![f][0] == f);
    assert forall|s: u64| #[trigger] m2.dom().contains(s) && !(m.dom().contains(s) && m[s] == m2[s]) implies frame_gives(seq![f][0], s, m2[s]) by {}
}

/// Which of the client's connection IDs are in use may change, nothing it gave does.
pub open spec fn peer_uses(p: PeerCids, p2: PeerCids) -> bool {
    p2.wf() && peer_ids_held(p, p2)
}

/// Our connection IDs retired and issued; none sent.
pub open spec fn local_moves(l: LocalCids, l2: LocalCids) -> bool {
    &&& l2.wf()
    &&& l2.sent_spec() == l.sent_spec()
    &&& l2.issued()[0] == l.issued()[0]
    // no ID of ours comes to count as sent
    &&& crate::api_spec::conn_marks::local_marks(l, l2)
}

/// Our connection IDs in use stay in use, and one that comes into use is newly issued.
pub open spec fn local_adds(l: LocalCids, l2: LocalCids) -> bool {
    &&& l.next_seq_spec() <= l2.next_seq_spec()
    &&& forall|e: LocalEntry| l.active_spec().contains(e) ==> #[trigger] l2.active_spec().contains(e)
    &&& forall|e: LocalEntry| #[trigger] l2.active_spec().contains(e) ==> l.active_spec().contains(e) || e.0 >= l.next_seq_spec()
    &&& crate::cid::ids_stay(l, l2)
    // one that comes into use is queued for the peer
    &&& crate::api_spec::conn_marks::local_marks(l, l2)
}

/// Of our connection IDs in use only number `seq` ends, and one that comes into use is newly issued.
pub open spec fn local_retires(l: LocalCids, seq: u64, l2: LocalCids) -> bool {
    &&& forall|e: LocalEntry| l.active_spec().contains(e) && e.0 != seq ==> #[trigger] l2.active_spec().contains(e)
    &&& forall|e: LocalEntry| #[trigger] l2.active_spec().contains(e) ==> l.active_spec().contains(e) && e.0 != seq || e.0 >= l.next_seq_spec()
    &&& forall|s: u64| #[trigger] crate::cid::id_ended(l2, s) ==> crate::cid::id_ended(l, s) || s == seq
    &&& forall|s: u64| #[trigger] crate::cid::id_ended(l, s) ==> crate::cid::id_ended(l2, s)
    // the one named is in use no longer
    &&& crate::cid::id_ended(l2, seq)
}

/// One ID issued (`LocalCids::issue`) after `m`, which `local_adds` to `l`.
pub proof fn lemma_local_adds(l: LocalCids, m: LocalCids, l2: LocalCids)
    requires
        local_adds(l, m),
        l2.active_spec().len() == m.active_spec().len() + 1,
        l2.active_spec().drop_last() == m.active_spec(),
        l2.active_spec().last().0 == m.next_seq_spec(),
        l2.next_seq_spec() == m.next_seq_spec() + 1,
        l2.issued().len() == m.issued().len() + 1,
        m.issued().len() == m.next_seq_spec(),
        l2.pending_spec() == m.pending_spec().push(m.next_seq_spec()),
    ensures
        local_adds(l, l2),
{
    assert forall|s: u64| #[trigger] crate::api_spec::conn_marks::id_out(l2, s) implies crate::api_spec::conn_marks::id_out(m, s) by {
        let (a, b, q) = (m.active_spec(), l2.active_spec(), m.pending_spec());
        assert(l2.pending_spec()[q.len() as int] == m.next_seq_spec());
        if q.contains(s) {
            let j = choose|j: int| 0 <= j < q.len() && q[j] == s;
            assert(l2.pending_spec()[j] == s);
        }
        let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]).0 == s;
        assert(i < a.len());
        assert(a[i] == b[i]);
    }
    assert(crate::cid::ids_stay(l, l2)) by {
        reveal(crate::cid::ids_stay);
        assert forall|s: u64| #[trigger] crate::cid::id_ended(l2, s) implies crate::cid::id_ended(l, s) by {
            let (a, b) = (m.active_spec(), l2.active_spec());
            assert(b[b.len() - 1].0 == m.next_seq_spec());
            if local_has_seq(a, s) {
                let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).0 == s;
                assert(b[i] == a[i]);
            }
            assert(crate::cid::id_ended(m, s));
        }
        assert forall|s: u64| #[trigger] crate::cid::id_ended(l, s) implies crate::cid::id_ended(l2, s) by {
            assert(crate::cid::id_ended(m, s));
            let (a, b) = (m.active_spec(), l2.active_spec());
            if local_has_seq(b, s) {
                let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]).0 == s;
                if i < a.len() {
                    assert(a[i] == b.drop_last()[i]);
                }
            }
        }
    }
    let (a, b) = (m.active_spec(), l2.active_spec());
    assert forall|e: LocalEntry| l.active_spec().contains(e) implies #[trigger] b.contains(e) by {
        assert(a.contains(e));
        let i = choose|i: int| 0 <= i < a.len() && a[i] == e;
        assert(b[i] == e);
    }
    assert forall|e: LocalEntry| #[trigger] b.contains(e) implies l.active_spec().contains(e) || e.0 >= l.next_seq_spec() by {
        let i = choose|i: int| 0 <= i < b.len() && b[i] == e;
        if i < a.len() {
            assert(a[i] == e);
            assert(a.contains(e));
        }
    }
}

/// RETIRE_CONNECTION_ID `seq` (`LocalCids::on_retire`, to `m`), then the IDs that replace it.
pub proof fn lemma_local_retires(l: LocalCids, seq: u64, i: int, m: LocalCids, l2: LocalCids)
    requires
        l.wf(),
        0 <= i < l.active_spec().len(),
        l.active_spec()[i].0 == seq,
        m.active_spec() == l.active_spec().remove(i),
        m.next_seq_spec() == l.next_seq_spec(),
        m.ever_spec() == l.ever_spec(),
        !local_has_seq(m.active_spec(), seq),
        forall|x: u64| #[trigger] m.pending_spec().contains(x) <==> l.pending_spec().contains(x) && x != seq,
        local_adds(m, l2),
    ensures
        local_retires(l, seq, l2),
        crate::api_spec::conn_marks::local_marks(l, l2),
{
    assert forall|s: u64| #[trigger] crate::api_spec::conn_marks::id_out(m, s) implies crate::api_spec::conn_marks::id_out(l, s) by {
        let (a, b) = (l.active_spec(), m.active_spec());
        let j = choose|j: int| 0 <= j < b.len() && (#[trigger] b[j]).0 == s;
        assert(a[if j < i { j } else { j + 1 }] == b[j]);
        assert(m.pending_spec().contains(s) <==> l.pending_spec().contains(s) && s != seq);
    }
    assert forall|s: u64| #[trigger] crate::cid::id_ended(l2, s) implies crate::cid::id_ended(l, s) || s == seq by {
        reveal(crate::cid::ids_stay);
        assert(crate::cid::id_ended(m, s));
        if local_has_seq(l.active_spec(), s) && s != seq {
            let (a, b) = (l.active_spec(), m.active_spec());
            let j = choose|j: int| 0 <= j < a.len() && (#[trigger] a[j]).0 == s;
            assert(b[if j < i { j } else { j - 1 }] == a[j]);
        }
    }
    assert forall|s: u64| #[trigger] crate::cid::id_ended(l, s) implies crate::cid::id_ended(l2, s) by {
        reveal(crate::cid::ids_stay);
        assert(!local_has_seq(m.active_spec(), s)) by {
            if local_has_seq(m.active_spec(), s) {
                let (a, b) = (l.active_spec(), m.active_spec());
                let j = choose|j: int| 0 <= j < b.len() && (#[trigger] b[j]).0 == s;
                assert(a[if j < i { j } else { j + 1 }] == b[j]);
            }
        }
        assert(crate::cid::id_ended(m, s));
    }
    assert(crate::cid::id_ended(l2, seq)) by {
        reveal(crate::cid::ids_stay);
        l.lemma_wf();
        assert(l.active_spec()[i].0 == seq);
        assert(crate::cid::id_ended(m, seq));
    }
    let (a, b) = (l.active_spec(), m.active_spec());
    assert forall|e: LocalEntry| a.contains(e) && e.0 != seq implies #[trigger] l2.active_spec().contains(e) by {
        let j = choose|j: int| 0 <= j < a.len() && a[j] == e;
        assert(b[if j < i { j } else { j - 1 }] == e);
        assert(b.contains(e));
    }
    assert forall|e: LocalEntry| #[trigger] l2.active_spec().contains(e) implies a.contains(e) && e.0 != seq || e.0 >= l.next_seq_spec() by {
        if b.contains(e) {
            let j = choose|j: int| 0 <= j < b.len() && b[j] == e;
            assert(a[if j < i { j } else { j + 1 }] == e);
        }
    }
}

/// The code the frame `f`, in a packet of kind `k` sent to `dcid`, closes the connection with; `None` if it breaks no
/// rule.
#[verifier::opaque]
pub open spec fn frame_stop(q: RxQ, k: PacketKind, dcid: Seq<u8>, f: SpecFrame) -> Option<u64> {
    match f {
        SpecFrame::Ack(a) => if a.largest >= q.next_pn(k) {
            Some(PROTOCOL_VIOLATION)
        } else {
            None
        },
        SpecFrame::Crypto { offset, data } => if crypto_allowed_err(q.crx(k), offset, data.len(), CRYPTO_BUFFER_EXCEEDED) {
            Some(CRYPTO_BUFFER_EXCEEDED)
        } else {
            None
        },
        SpecFrame::NewConnectionId { seq, retire_prior_to, cid, reset_token } => new_cid_stop(
            q.peer_cids,
            q.cid_limit,
            seq,
            retire_prior_to,
            cid,
            reset_token,
        ),
        SpecFrame::RetireConnectionId(seq) => retire_stop(q.local_cids, dcid, seq),
        _ => if is_stream_layer_frame(f) && q.streams is Some {
            stream_stop(q.streams->0, f)
        } else {
            None
        },
    }
}

/// The CRYPTO frame at `offset` joins those received, unless it is empty or all of it was read before.
pub open spec fn crypto_moves(s: CryptoStream, offset: u64, data: Seq<u8>, s2: CryptoStream) -> bool {
    &&& s2.wf()
    &&& if offset + data.len() <= s.base_spec() || data.len() == 0 {
        s2 == s
    } else {
        s2.inserted_frames() == s.inserted_frames().push((offset as nat, data)) && s2.base_spec() == s.base_spec()
    }
}

/// No CRYPTO frame received at any level: TLS may have read, and a teardown slot been freed.
pub open spec fn conn_ins_kept(o: SpecConn, c: SpecConn) -> bool {
    &&& c.crypto.crx_i.inserted_frames() == o.crypto.crx_i.inserted_frames()
    &&& c.crypto.crx_h.inserted_frames() == o.crypto.crx_h.inserted_frames()
    &&& c.crypto.crx_1.inserted_frames() == o.crypto.crx_1.inserted_frames()
}

pub open spec fn conn_crx_ok(v: SpecConn) -> bool {
    v.crypto.crx_i.wf() && v.crypto.crx_h.wf() && v.crypto.crx_1.wf()
}

/// A CRYPTO frame is refused only past §7.5's floor.
pub open spec fn past_floor(q: RxQ, k: PacketKind, f: SpecFrame) -> bool {
    f matches SpecFrame::Crypto { offset, data } ==> crate::crypto_stream::crypto_floor_exceeded(q.crx(k), offset, data)
}

/// A STREAM-layer frame `f` that broke no rule: its stream takes it, no other receives anything, and no limit we sent
/// nor any stream of ours changes. A STOP_SENDING resets our sending part with its code (§3.5).
pub open spec fn streams_move(s: Streams, f: SpecFrame, s2: Streams) -> bool {
    &&& forall|j: u64| #[trigger] s2.rx_trace(j) == rx_trace_after(s, f, Ok(()), j) + stop_ins(s, s2, f, j)
    &&& forall|j: u64| #[trigger] s.is_removed(j) ==> s2.is_removed(j)
    &&& forall|j: u64| #[trigger] s2.is_removed(j) && !s.is_removed(j) ==> frame_stream_id(f) == Some(j)
    &&& crate::streams::peer_limits_kept(s, s2)
    &&& forall|j: u64| #[trigger] s2.rx_window(j) == s.rx_window(j)
    &&& crate::streams::local_uni_kept(s, s2)
    &&& crate::streams::stop_resets(s, s2, f, Ok(()))
    // §4.1, §4.6: a credit frame joins the client's credit, nothing else does, and no byte sent is forgotten.
    &&& s2.grants_spec() == crate::streams::grants_after(s.grants_spec(), f)
    &&& crate::streams::ends_up(s, s2)
    // §13.3: receiving tells the client nothing.
    &&& crate::streams::told_same(s, s2)
    &&& s2.wf()
}

/// From `q`, the frame `f` of a packet of kind `k` broke no rule and left the connection open, judged by `q2` next. A
/// PATH_RESPONSE may take a peer's connection ID into use for the path it validates.
#[verifier::opaque]
pub open spec fn frame_moves(q: RxQ, k: PacketKind, f: SpecFrame, q2: RxQ) -> bool {
    match f {
        SpecFrame::Crypto { offset, data } => {
            &&& crypto_moves(q.crx(k), offset, data, q2.crx(k))
            &&& q2 == match k {
                PacketKind::Initial => RxQ { crx_i: q2.crx_i, ..q },
                PacketKind::Handshake => RxQ { crx_h: q2.crx_h, ..q },
                PacketKind::OneRtt => RxQ { crx_1: q2.crx_1, ..q },
            }
        },
        SpecFrame::NewConnectionId { seq, retire_prior_to, cid, reset_token } => {
            &&& q2 == (RxQ { peer_cids: q2.peer_cids, ..q })
            &&& new_cid_moves(q.peer_cids, q.cid_limit, seq, retire_prior_to, cid, reset_token, q2.peer_cids)
        },
        SpecFrame::PathResponse(_) => q2 == (RxQ { peer_cids: q2.peer_cids, ..q }) && peer_uses(q.peer_cids, q2.peer_cids),
        SpecFrame::RetireConnectionId(seq) => q2 == (RxQ { local_cids: q2.local_cids, ..q }) && local_moves(q.local_cids, q2.local_cids)
            && local_retires(q.local_cids, seq, q2.local_cids),
        // §10.2.2: the connection drains, and no frame after it is judged.
        SpecFrame::ConnectionClose { .. } => false,
        _ => if is_stream_layer_frame(f) {
            &&& q2 == (RxQ { streams: q2.streams, ..q })
            &&& q.streams matches Some(s) && q2.streams matches Some(s2) && streams_move(s, f, s2)
        } else {
            q2 == q
        },
    }
}

/// `f` broke no rule and moved `q` to `q2`.
pub open spec fn frame_runs(q: RxQ, k: PacketKind, dcid: Seq<u8>, f: SpecFrame, q2: RxQ) -> bool {
    frame_stop(q, k, dcid, f) is None && frame_moves(q, k, f, q2)
}

/// The frames `fs` of a packet of kind `k` sent to `dcid`, in order from `q`: none broke a rule, and `q2` is reached.
#[verifier::opaque]
pub open spec fn frames_run(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, q2: RxQ) -> bool
    decreases fs.len(),
{
    if fs.len() == 0 {
        q2 == q
    } else {
        exists|m: RxQ| frames_run(q, k, dcid, fs.drop_last(), m) && #[trigger] frame_runs(m, k, dcid, fs.last(), q2)
    }
}

/// The peer has us retire connection IDs it gave (RFC 9000 §19.15: a Retire Prior To above zero).
pub open spec fn retires(f: SpecFrame) -> bool {
    f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && retire_prior_to > 0
}

/// `f` gives a sequence number or a connection ID that `rc`, what the client has given, holds already.
pub open spec fn frame_repeats(rc: Map<u64, (Seq<u8>, Option<[u8; 16]>)>, f: SpecFrame) -> bool {
    f matches SpecFrame::NewConnectionId { seq, cid, .. } && (rc.dom().contains(seq) || exists|s: u64| #[trigger] rc.dom().contains(s) && rc[s].0 == cid)
}

/// `f` asks to retire more than was asked before: its Retire Prior To is above `floor`, the largest had (RFC 9000 §19.15).
pub open spec fn raises(floor: u64, f: SpecFrame) -> bool {
    f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && retire_prior_to > floor
}

/// `raises` and `frame_repeats` of what stood before `f`, as one fact: what `on_frame_b`'s loop carries (rlimit).
#[verifier::opaque]
pub open spec fn may_end_ids(p: PeerCids, f: SpecFrame) -> bool {
    raises(p.largest_rpt_spec(), f) && frame_repeats(p.received_cids(), f)
}

/// Frame `n` of `fs` is the first to end the connection: with the code `x`, or (`None`) breaking no rule, by the
/// peer's own CONNECTION_CLOSE (`drains`: the connection then drains, §10.2.2) or, for a connection ID frame that has us retire
/// others, for want of one to use, which sends nothing.
pub open spec fn frame_ends(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, n: int, m: RxQ, x: Option<u64>, drains: bool) -> bool {
    &&& 0 <= n < fs.len()
    &&& frames_run(q, k, dcid, fs.take(n), m)
    &&& frame_stop(m, k, dcid, fs[n]) == x
    &&& crate::frame::frame_wf(fs[n])
    &&& x is Some ==> past_floor(m, k, fs[n])
    &&& x is None ==> if drains { fs[n] is ConnectionClose } else { retires(fs[n]) && raises(m.peer_cids.largest_rpt_spec(), fs[n])
        && frame_repeats(m.peer_cids.received_cids(), fs[n]) }
}

#[verifier::opaque]
pub open spec fn frames_end(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, x: Option<u64>, drains: bool) -> bool {
    exists|n: int, m: RxQ| #[trigger] frame_ends(q, k, dcid, fs, n, m, x, drains)
}

pub proof fn lemma_frames_none(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>)
    ensures
        frames_run(q, k, dcid, fs.take(0), q),
{
    reveal(frames_run);
}

pub proof fn lemma_frames_next(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, n: int, m: RxQ, q2: RxQ)
    requires
        0 <= n < fs.len(),
        frames_run(q, k, dcid, fs.take(n), m),
        frame_stop(m, k, dcid, fs[n]) is None,
        frame_moves(m, k, fs[n], q2),
    ensures
        frames_run(q, k, dcid, fs.take(n + 1), q2),
{
    reveal(frames_run);
    let a = fs.take(n + 1);
    assert(a.drop_last() =~= fs.take(n));
    assert(a.last() == fs[n]);
    assert(frame_runs(m, k, dcid, a.last(), q2));
}

pub proof fn lemma_frames_end(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, n: int, m: RxQ, x: Option<u64>, drains: bool)
    requires
        frame_ends(q, k, dcid, fs, n, m, x, drains),
    ensures
        frames_end(q, k, dcid, fs, x, drains),
{
    reveal(frames_end);
}

/// A frame that ran and has us retire ends the run silently, should the packet's end find no ID to send with.
pub proof fn lemma_frames_may_strand(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, n: int, m: RxQ)
    requires
        0 <= n < fs.len(),
        frames_run(q, k, dcid, fs.take(n), m),
        frame_stop(m, k, dcid, fs[n]) is None,
        crate::frame::frame_wf(fs[n]),
        retires(fs[n]),
        raises(m.peer_cids.largest_rpt_spec(), fs[n]),
        frame_repeats(m.peer_cids.received_cids(), fs[n]),
    ensures
        frames_end(q, k, dcid, fs, None, false),
{
    lemma_frames_end(q, k, dcid, fs, n, m, None, false);
}

/// No frame ends the Initial level.
proof fn lemma_run_live(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, q2: RxQ)
    requires
        frames_run(q, k, dcid, fs, q2),
    ensures
        q2.live_i == q.live_i,
    decreases fs.len(),
{
    reveal(frames_run);
    if fs.len() > 0 {
        let (a, f) = (fs.drop_last(), fs.last());
        let m = choose|m: RxQ| frames_run(q, k, dcid, a, m) && #[trigger] frame_runs(m, k, dcid, f, q2);
        lemma_run_live(q, k, dcid, a, m);
        reveal(frame_moves);
    }
}

/// The frames of an Initial or Handshake packet change no connection ID of ours, end no level and answer no path.
pub(crate) proof fn lemma_run_long(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, q2: RxQ)
    requires
        !(k is OneRtt),
        crate::payload::frames_received(fs, k),
        frames_run(q, k, dcid, fs, q2),
    ensures
        q2.local_cids == q.local_cids,
        q2.live_i == q.live_i,
        q2.live_h == q.live_h,
        challenges_in(fs).len() == 0,
    decreases fs.len(),
{
    reveal(frames_run);
    if fs.len() > 0 {
        let (a, f) = (fs.drop_last(), fs.last());
        let m = choose|m: RxQ| frames_run(q, k, dcid, a, m) && #[trigger] frame_runs(m, k, dcid, f, q2);
        assert(f == fs[fs.len() - 1]);
        assert forall|i: int| 0 <= i < a.len() implies a[i] == fs[i] by {}
        lemma_run_long(q, k, dcid, a, m);
        reveal(frame_moves);
        assert(!(f is RetireConnectionId) && !(f is PathChallenge));
    }
}

// ---- A datagram's packets ----

/// What the end of a packet of kind `k` leaves of `q`: migration may change the client's connection IDs in use, and a client's
/// first Handshake packet discards the Initial level (RFC 9001 §4.9.1), whose CRYPTO stream then judges nothing.
pub open spec fn packet_settles(k: PacketKind, q: RxQ, q2: RxQ) -> bool {
    &&& q2 == (RxQ { peer_cids: q2.peer_cids, crx_i: q2.crx_i, live_i: q2.live_i, ..q })
    &&& if k is Handshake { !q2.live_i } else { q2.crx_i == q.crx_i && q2.live_i == q.live_i }
    &&& q2.local_cids == q.local_cids
    &&& peer_uses(q.peer_cids, q2.peer_cids)
}

/// What the packet `p`, received on `path` and processed from `v` to `v2`, leaves of what the datagram's next one is taken
/// by (RFC 9000 §12.2: as if it came in its own datagram). `p`'s number joins its space's. But for a 1-RTT packet, the last
/// of any datagram (it has no Length), the gate stands: for another space's packets as it was, unless `p` discarded the
/// Initial level (RFC 9001 §4.9.1), and for its own space's but for what that space's record now counts as a duplicate.
#[verifier::opaque]
pub open spec fn gate_follows(v: SpecConn, path: PathId, p: SpecPlain, v2: SpecConn) -> bool {
    &&& v2.v_recv(p.kind).received_pns() == v.v_recv(p.kind).received_pns().insert(p.pn)
    &&& !(p.kind is OneRtt) ==> forall|len: usize, h: SpecPlain| {
        &&& h.kind != p.kind && !(h.kind is Initial && !v2.live.live_i) ==> #[trigger] v2.v_gate_spec(path, len, h) == v.v_gate_spec(path, len, h)
        &&& h.kind == p.kind && v.v_gate_spec(path, len, h) && !v2.v_recv(p.kind).is_duplicate_spec(h.pn) ==> v2.v_gate_spec(path, len, h)
    }
}

/// The connection `v` processes the packet `p` of a datagram of `len` bytes on `path` whose first packet has the
/// Destination Connection ID `first` (§12.2); any other packet is dropped.
pub open spec fn packet_taken(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain) -> bool {
    p.dcid == first && v.v_gate_spec(path, len, p)
}

/// What the gate (`v_gate_spec`) reads of `v`, after the packet `p` on `path` was processed: the keys and IDs of the
/// handshake as they were, `p`'s number recorded, as of the connection's clock, and no other, its PATH_CHALLENGEs owed; and
/// the ACK owed for `p` iff it elicits one (`RecvPns::noted`), every other space's left as it was, but that of an Initial
/// level `p` discarded. (Our own connection IDs and the Initial
/// keys are in `rxq_of`.) So no later packet of the datagram can be called dropped, or taken, for a reason made up.
#[verifier::opaque]
pub open spec fn gate_moves(v: SpecConn, path: PathId, p: SpecPlain, v2: SpecConn) -> bool {
    &&& v2.hs == v.hs
    &&& v2.live.complete == v.live.complete
    &&& v2.v_now_spec() == v.v_now_spec()
    &&& v2.v_recv(p.kind).grew_by(v.v_recv(p.kind), p.pn, v.v_now_spec())
    &&& v2.v_recv(p.kind).noted(v.v_recv(p.kind), p.pn, v.v_now_spec(), crate::payload::frames_elicit(p.frames))
    &&& forall|j: PacketKind| j != p.kind && !(j is Initial && p.kind is Handshake) ==> #[trigger] v2.v_recv(j) == v.v_recv(j)
    &&& p.kind is Handshake ==> v2.v_recv(PacketKind::Initial).received_pns() == v.v_recv(PacketKind::Initial).received_pns()
    &&& p.kind is Handshake ==> v2.v_recv(PacketKind::Initial).holds_as(v.v_recv(PacketKind::Initial))
    &&& p.kind is Handshake ==> v2.v_recv(PacketKind::Initial) == v.v_recv(PacketKind::Initial) || !v2.v_live(PacketKind::Initial)
    &&& v2.v_has_path(path)
    &&& v2.paths.paths.path(path).responses.len() == (if v.v_has_path(path) {
        v.paths.paths.path(path).responses.len()
    } else {
        0
    }) + v_count_ch(p.frames)
    &&& p.kind is OneRtt && v2.v_recv(p.kind).largest_spec() == Some(p.pn) ==> path_followed(v2.paths.paths, path, p.frames, v2.cids.peer_cids, v2.hs.hs_path)
}

/// `p` was dropped, or its frames ran, none breaking a rule or ending the connection; `v2` is the state after it.
#[verifier::opaque]
pub open spec fn packet_runs(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain, v2: SpecConn) -> bool {
    if packet_taken(v, path, len, first, p) {
        &&& exists|m: RxQ| #[trigger] frames_run(rxq_of(v), p.kind, p.dcid, p.frames, m) && packet_settles(p.kind, m, rxq_of(v2))
        &&& gate_moves(v, path, p, v2)
        &&& gate_follows(v, path, p, v2)
    } else {
        v2 == v
    }
}

/// The path table takes no path `path`: it is full, or a path it let go had that ID or a later one of its slot.
pub open spec fn no_room(v: SpecConn, path: PathId) -> bool {
    !v.v_has_path(path) && (v.paths.paths.ids().len() >= crate::path::MAX_PATHS || !v.paths.paths.fresh_id(path))
}

/// `v2` takes the packets of a datagram of `len` bytes on `path` that `v` does, from the same record of packet numbers.
pub open spec fn gate_kept(v: SpecConn, v2: SpecConn, path: PathId, len: usize) -> bool {
    &&& v2.v_has_path(path) == v.v_has_path(path)
    &&& no_room(v2, path) == no_room(v, path)
    &&& forall|k: PacketKind| #[trigger] v2.v_recv(k) == v.v_recv(k)
    &&& forall|p: SpecPlain| #[trigger] v2.v_gate_spec(path, len, p) == v.v_gate_spec(path, len, p)
}

/// The gate reads neither the clock nor a path's traffic nor a challenge of ours, only the PATH_CHALLENGEs a path owes.
pub proof fn lemma_gate_kept(v: SpecConn, v2: SpecConn, path: PathId, len: usize)
    requires
        v2.hs == v.hs,
        v2.live == v.live,
        v2.cids.local_cids == v.cids.local_cids,
        v2.spaces.recv_i == v.spaces.recv_i,
        v2.spaces.recv_h == v.spaces.recv_h,
        v2.spaces.recv_1 == v.spaces.recv_1,
        v2.paths.paths.has(path) == v.paths.paths.has(path),
        no_room(v2, path) == no_room(v, path),
        v.paths.paths.has(path) ==> v2.paths.paths.path(path).responses == v.paths.paths.path(path).responses,
    ensures
        gate_kept(v, v2, path, len),
        gate_reads(v, v2, path),
{
    unfold::lemma_unfold_v_has_path(v, path);
    unfold::lemma_unfold_v_has_path(v2, path);
    assert forall|k: PacketKind| #[trigger] v2.v_recv(k) == v.v_recv(k) by {
        unfold::lemma_unfold_v_recv(v, k);
        unfold::lemma_unfold_v_recv(v2, k);
    }
    assert forall|p: SpecPlain| #[trigger] v2.v_gate_spec(path, len, p) == v.v_gate_spec(path, len, p) by {
        lemma_unfold_v_gate_spec(v, path, len, p);
        lemma_unfold_v_gate_spec(v2, path, len, p);
        assert(v2.v_recv(p.kind) == v.v_recv(p.kind));
    }
}

/// What the packet that closed the connection for good leaves of the record of the client's IDs `p2`: every frame of it ran and
/// `p2` is as they left it (a close for want of an ID is decided after the last, `settle_stranding`), but where a frame of it was in error
/// or was the client's CONNECTION_CLOSE, behind which nothing ran.
pub open spec fn ran_or_ended(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, p2: PeerCids) -> bool {
    ||| exists|m: RxQ| #[trigger] frames_run(q, k, dcid, fs, m) && m.peer_cids == p2
    ||| exists|x: u64| #[trigger] frames_end(q, k, dcid, fs, Some(x), false)
    ||| frames_end(q, k, dcid, fs, None, true)
}

/// `p` was taken and stopped the datagram: a frame of it broke a rule and the connection closes with that code; or the
/// connection ended without one (`frame_ends`); or its path could not be added and the datagram is dropped (§9).
#[verifier::opaque]
pub open spec fn packet_stops(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain, v2: SpecConn) -> bool {
    &&& packet_taken(v, path, len, first, p)
    &&& match v2.v_phase_spec() {
        Phase::Closing => v2.v_close_spec() matches Some((app, c, why)) && !app && why == Seq::<u8>::empty()
            && frames_end(rxq_of(v), p.kind, p.dcid, p.frames, Some(c), false),
        Phase::Open => no_room(v, path) && gate_kept(v, v2, path, len) && rxq_of(v2) == rxq_of(v),
        ph => v2.v_close_spec() is None && frames_end(rxq_of(v), p.kind, p.dcid, p.frames, None, ph is Draining),
    }
    &&& !(v2.v_phase_spec() is Open) ==> given_by(v.cids.peer_cids, p.frames, v2.cids.peer_cids)
    &&& v2.v_phase_spec() is Closed ==> ran_or_ended(rxq_of(v), p.kind, p.dcid, p.frames, v2.cids.peer_cids)
}

/// A frame closes with a code of its own, never KEY_UPDATE_ERROR, which only a packet's opening gives (RFC 9001 §6).
#[verifier::spinoff_prover]
pub proof fn lemma_stops_no_update(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain, v2: SpecConn)
    requires
        packet_stops(v, path, len, first, p, v2),
        !(v2.v_phase_spec() is Open),
    ensures
        !crate::taken_mark::closed_for_update(v2.v_close_spec()),
{
    reveal(packet_stops);
    if v2.v_phase_spec() is Closing && v2.v_close_spec() is Some {
        let c = (v2.v_close_spec()->0).1;
        reveal(frames_end);
        let (n, m) = choose|n: int, m: RxQ| #[trigger] frame_ends(rxq_of(v), p.kind, p.dcid, p.frames, n, m, Some(c), false);
        reveal(frame_stop);
        assert(frame_stop(m, p.kind, p.dcid, p.frames[n]) != Some(crate::codes::KEY_UPDATE_ERROR));
    }
}

/// The packets `ps`, in order from `v`, none stopping the datagram; `v2` is reached.
#[verifier::opaque]
pub open spec fn packets_run(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn) -> bool
    decreases ps.len(),
{
    if ps.len() == 0 {
        v2 == v
    } else {
        exists|m: SpecConn| packets_run(v, path, len, first, ps.drop_last(), m) && #[trigger] packet_runs(m, path, len, first, ps.last(), v2)
    }
}

/// `packets_run`, and `took` marks the packets processed: each that the gate passed as the ones before it left the connection, and
/// no other.
#[verifier::opaque]
pub open spec fn marks_run(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, v2: SpecConn) -> bool
    decreases ps.len(),
{
    &&& took.len() == ps.len()
    &&& if ps.len() == 0 {
        v2 == v
    } else {
        exists|m: SpecConn| marks_run(v, path, len, first, ps.drop_last(), took.drop_last(), m) && #[trigger] packet_runs(m, path, len, first, ps.last(), v2)
            && took.last() == packet_taken(m, path, len, first, ps.last())
    }
}

/// `packets_from`, and `took` marks the packets processed: those the gate passed (`marks_run`) and the one that ended the
/// connection. A packet whose path could not be added is not processed (RFC 9000 §9), nor is any after the one that stopped
/// the datagram.
pub open spec fn marks_from(v0: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, n: int, v: SpecConn, new: SpecConn, err: Option<(u64, SpecPlain)>,
    took: Seq<bool>) -> bool {
    &&& packets_from(v0, path, len, ps, n, v, new, err)
    &&& marks_run(v0, path, len, ps[0].dcid, ps.take(n), took.take(n), v)
    &&& forall|i: int| n <= i < took.len() ==> #[trigger] took[i] == (i == n && !(new.v_phase_spec() is Open))
}

/// No packet stopped the datagram, and the connection closed: the packet in error is why, and it could have been processed after
/// those that `took` marks: an Initial packet is one of the client's first (`first_fits`). A packet stopped it, and the connection
/// closed: a frame of one that `took` marks is why.
pub open spec fn err_new(old: SpecConn, new: SpecConn, len: usize, ps: Seq<SpecPlain>, n: int, err: Option<(u64, SpecPlain)>, took: Seq<bool>) -> bool {
    &&& n == ps.len() && new.v_phase_spec() is Closing ==> (err matches Some((_, h)) && new.v_refused_new(old, ps, took, h) && first_fits(old, len, h))
    &&& n < ps.len() && new.v_phase_spec() is Closing ==> closed_by_taken(old, new, ps, took)
}

/// `ConnApi::on_datagram`'s clause on which packets of `ps` are processed: `took` marks exactly those the gate passes, up to the
/// one that ends the connection.
#[verifier::opaque]
pub open spec fn conn_marked(old: SpecConn, new: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>) -> bool {
    &&& took.len() == ps.len()
    &&& if old.v_phase_spec() is Open && ps.len() > 0 {
        exists|v0: SpecConn, n: int, v: SpecConn| conn_counted(old, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, n, v, new, err, took)
            && err_new(old, new, len, ps, n, err, took)
    } else {
        forall|i: int| 0 <= i < took.len() ==> !#[trigger] took[i]
    }
    &&& conn_firsts(old, new, len, ps, err, took)
    // a datagram without packets leaves the path (RFC 9000 §9.3)
    &&& new.v_phase_spec() is Open && ps.len() == 0 ==> new.paths.paths.active_spec() == old.paths.paths.active_spec()
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
//# A server MUST discard an Initial packet that is carried in a UDP
//# datagram with a payload that is smaller than the smallest allowed
//# maximum datagram size of 1200 bytes.
/// `p`, if an Initial packet, came in a datagram large enough (`len`) and names the source the client's first packet did
/// (RFC 9000 §7.2).
pub open spec fn first_fits(c: SpecConn, len: usize, p: SpecPlain) -> bool {
    p.kind is Initial ==> len >= MIN_INITIAL_DATAGRAM && p.scid == c.hs.ids@.client_scid
}

/// So does each Initial packet that `took` marks, and the packet the connection closed for, if not one of those.
pub open spec fn conn_firsts(old: SpecConn, new: SpecConn, len: usize, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>) -> bool {
    &&& forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> first_fits(old, len, ps[i])
    &&& old.v_phase_spec() is Open && new.v_phase_spec() is Closing ==> closed_by_taken(old, new, ps, took) || (err matches Some((_, h)) && first_fits(
        old,
        len,
        h,
    ) && initial_first(ps, took, h))
}

/// A frame of a packet `took` marks is why the connection closed.
pub open spec fn closed_by_taken(old: SpecConn, new: SpecConn, ps: Seq<SpecPlain>, took: Seq<bool>) -> bool {
    new.v_close_spec() matches Some((_, c, _)) && exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && packet_refused(old.v_out_log(), ps[i], c)
}

/// The gate asks it.
pub proof fn lemma_gate_first(c: SpecConn, path: PathId, len: usize, p: SpecPlain)
    requires
        c.v_gate_spec(path, len, p),
    ensures
        first_fits(c, len, p),
{
    lemma_unfold_v_gate_spec(c, path, len, p);
}

/// The packets a run marks fit the client's first, a Handshake packet among them came on the handshake's path, and the run keeps the
/// client's IDs and that path.
pub proof fn lemma_marks_first_fit(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, v2: SpecConn)
    requires
        marks_run(v, path, len, first, ps, took, v2),
    ensures
        v2.hs.ids == v.hs.ids,
        v2.hs.hs_path == v.hs.hs_path,
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> first_fits(v, len, ps[i]),
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake ==> path == v.hs.hs_path,
    decreases ps.len(),
{
    reveal(marks_run);
    if ps.len() > 0 {
        let (qs, t, p) = (ps.drop_last(), took.drop_last(), ps.last());
        let m = choose|m: SpecConn| marks_run(v, path, len, first, qs, t, m) && #[trigger] packet_runs(m, path, len, first, p, v2)
            && took.last() == packet_taken(m, path, len, first, p);
        lemma_marks_first_fit(v, path, len, first, qs, t, m);
        assert(v2.hs.ids == m.hs.ids && v2.hs.hs_path == m.hs.hs_path) by {
            reveal(packet_runs);
            reveal(gate_moves);
        }
        if packet_taken(m, path, len, first, p) {
            lemma_gate_first(m, path, len, p);
            lemma_unfold_v_gate_spec(m, path, len, p);
        }
        assert forall|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake implies path == v.hs.hs_path by {
            if i < t.len() {
                assert(t[i]);
                assert(qs[i] == ps[i]);
            }
        }
        assert forall|i: int| 0 <= i < took.len() && #[trigger] took[i] implies first_fits(v, len, ps[i]) by {
            if i < t.len() {
                assert(t[i]);
                assert(qs[i] == ps[i]);
            }
        }
    }
}

pub proof fn lemma_marks_next(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, n: int, took: Seq<bool>, m: SpecConn, v2: SpecConn)
    requires
        0 <= n < ps.len(),
        marks_run(v, path, len, first, ps.take(n), took, m),
        packet_runs(m, path, len, first, ps[n], v2),
    ensures
        marks_run(v, path, len, first, ps.take(n + 1), took.push(packet_taken(m, path, len, first, ps[n])), v2),
{
    let t = packet_taken(m, path, len, first, ps[n]);
    let (a, b) = (ps.take(n + 1), took.push(t));
    assert(took.len() == n) by { reveal(marks_run); }
    assert(a.drop_last() =~= ps.take(n));
    assert(b.drop_last() =~= took);
    assert(a.last() == ps[n] && b.last() == t);
    assert(packet_runs(m, path, len, first, a.last(), v2));
    reveal_with_fuel(marks_run, 1);
}

pub proof fn lemma_marks_run(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, v2: SpecConn)
    requires
        marks_run(v, path, len, first, ps, took, v2),
    ensures
        packets_run(v, path, len, first, ps, v2),
        took.len() == ps.len(),
    decreases ps.len(),
{
    reveal(marks_run);
    reveal(packets_run);
    if ps.len() > 0 {
        let m = choose|m: SpecConn| marks_run(v, path, len, first, ps.drop_last(), took.drop_last(), m) && #[trigger] packet_runs(m, path, len, first, ps.last(), v2)
            && took.last() == packet_taken(m, path, len, first, ps.last());
        lemma_marks_run(v, path, len, first, ps.drop_last(), took.drop_last(), m);
    }
}

/// The first packet of a datagram on a path the connection knows is processed exactly if the gate passes it.
pub proof fn lemma_first_marked(old: SpecConn, new: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        conn_marked(old, new, path, len, ps, err, took),
        old.v_phase_spec() is Open,
        old.v_has_path(path),
        ps.len() > 0,
    ensures
        took[0] == old.v_gate_spec(path, len, ps[0]),
{
    reveal(conn_marked);
    let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(old, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, n, v, new, err, took);
    if n == 0 {
        assert(v == v0) by { reveal(marks_run); }
        reveal(packet_stops);
    } else {
        assert(took.take(n)[0] == took[0] && ps.take(n)[0] == ps[0]);
        lemma_marks_first(v0, path, len, ps[0].dcid, ps.take(n), took.take(n), v);
    }
}

/// The datagram's last packet, processed, was the 1-RTT packet of the highest number: the connection is on its path, or could not go there, or
/// the packet only probed (RFC 9000 §9.3).
pub proof fn lemma_last_followed(old: SpecConn, new: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        conn_marked(old, new, path, len, ps, err, took),
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Open,
        ps.len() > 0,
        took.last(),
        ps.last().kind is OneRtt,
        new.v_recv(PacketKind::OneRtt).largest_spec() == Some(ps.last().pn),
    ensures
        path_followed(new.paths.paths, path, ps.last().frames, new.cids.peer_cids, new.hs.hs_path),
{
    reveal(conn_marked);
    let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(old, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, n, v, new, err, took);
    let e = ps.len() - 1;
    if n <= e {
        assert(took[e] == (e == n && !(new.v_phase_spec() is Open)));
    }
    assert(ps.take(n) =~= ps && took.take(n) =~= took);
    reveal(marks_run);
    let m = choose|m: SpecConn| marks_run(v0, path, len, ps[0].dcid, ps.drop_last(), took.drop_last(), m) && #[trigger] packet_runs(m, path, len, ps[0].dcid, ps.last(), v)
        && took.last() == packet_taken(m, path, len, ps[0].dcid, ps.last());
    reveal(packet_runs);
    reveal(gate_moves);
    assert(new.v_recv(PacketKind::OneRtt) == v.v_recv(PacketKind::OneRtt));
    crate::api_spec::conn_paths::lemma_followed_stand(new.paths.paths, v.paths.paths, path, ps.last().frames, new.cids.peer_cids, v.cids.peer_cids, v.hs.hs_path);
}

proof fn lemma_marks_first(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, v2: SpecConn)
    requires
        marks_run(v, path, len, first, ps, took, v2),
        ps.len() > 0,
    ensures
        took[0] == packet_taken(v, path, len, first, ps[0]),
    decreases ps.len(),
{
    reveal(marks_run);
    let m = choose|m: SpecConn| marks_run(v, path, len, first, ps.drop_last(), took.drop_last(), m) && #[trigger] packet_runs(m, path, len, first, ps.last(), v2)
        && took.last() == packet_taken(m, path, len, first, ps.last());
    if ps.len() > 1 {
        lemma_marks_first(v, path, len, first, ps.drop_last(), took.drop_last(), m);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
//# a server MUST discard Initial keys when it first
//# successfully processes a Handshake packet.
// scope: Thus, a client MUST discard Initial keys when it first sends a Handshake packet and: the client's half; this is the server.
/// Of the packets of `ps` that `took` marks, no Initial comes after a Handshake one: its keys are gone, in the same datagram too.
pub open spec fn initials_first(ps: Seq<SpecPlain>, took: Seq<bool>) -> bool {
    forall|i: int, j: int| 0 <= i < j < took.len() && #[trigger] took[i] && #[trigger] took[j] && ps[i].kind is Handshake ==> !(ps[j].kind is Initial)
}

proof fn lemma_marks_first_kind(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, v2: SpecConn)
    requires
        marks_run(v, path, len, first, ps, took, v2),
    ensures
        initials_first(ps, took),
        took.len() == ps.len(),
        (exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake) ==> !v2.live.live_i,
    decreases ps.len(),
{
    reveal(marks_run);
    if ps.len() > 0 {
        let (qs, t, n) = (ps.drop_last(), took.drop_last(), ps.len() - 1);
        let m = choose|m: SpecConn| marks_run(v, path, len, first, qs, t, m) && #[trigger] packet_runs(m, path, len, first, ps.last(), v2)
            && took.last() == packet_taken(m, path, len, first, ps.last());
        lemma_marks_first_kind(v, path, len, first, qs, t, m);
        reveal(packet_runs);
        unfold::lemma_unfold_v_gate_spec(m, path, len, ps.last());
        assert forall|i: int, j: int| 0 <= i < j < took.len() && #[trigger] took[i] && #[trigger] took[j] && ps[i].kind is Handshake implies !(ps[j].kind is Initial) by {
            assert(t[i] && qs[i].kind is Handshake);
            if j < n {
                assert(t[j] && qs[j] == ps[j]);
            }
        }
        if exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake {
            let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake;
            if i < n {
                assert(t[i] && qs[i].kind is Handshake);
                if packet_taken(m, path, len, first, ps.last()) {
                    let q = choose|q: RxQ| #[trigger] frames_run(rxq_of(m), ps.last().kind, ps.last().dcid, ps.last().frames, q) && packet_settles(ps.last().kind, q, rxq_of(v2));
                    lemma_run_live(rxq_of(m), ps.last().kind, ps.last().dcid, ps.last().frames, q);
                }
            }
        }
    }
}

/// `initials_first` of a datagram given to `on_datagram`.
pub proof fn lemma_marked_initials(old: SpecConn, new: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        conn_marked(old, new, path, len, ps, err, took),
    ensures
        initials_first(ps, took),
{
    reveal(conn_marked);
    if old.v_phase_spec() is Open && ps.len() > 0 {
        let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(old, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, n, v, new, err, took);
        let (qs, t) = (ps.take(n), took.take(n));
        lemma_marks_first_kind(v0, path, len, ps[0].dcid, qs, t, v);
        assert forall|i: int, j: int| 0 <= i < j < took.len() && #[trigger] took[i] && #[trigger] took[j] && ps[i].kind is Handshake implies !(ps[j].kind is Initial) by {
            assert(t[i] && qs[i] == ps[i]);
            if j < n {
                assert(t[j] && qs[j] == ps[j]);
            } else {
                assert(j == n);
                reveal(packet_stops);
                unfold::lemma_unfold_v_gate_spec(v, path, len, ps[n]);
            }
        }
    }
}

/// No Initial packet is refused after a Handshake one of its datagram: its keys are gone.
pub open spec fn initial_first(ps: Seq<SpecPlain>, took: Seq<bool>, h: SpecPlain) -> bool {
    h.kind is Initial ==> forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> !(ps[i].kind is Handshake)
}

/// `initial_first` of a packet that the gate passes after those of `ps`.
pub proof fn lemma_err_first(v0: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, v: SpecConn, took: Seq<bool>, h: SpecPlain)
    requires
        marks_run(v0, path, len, first, ps, took, v),
        v.v_gate_spec(path, len, h),
    ensures
        initial_first(ps, took, h),
{
    lemma_marks_first_kind(v0, path, len, first, ps, took, v);
    unfold::lemma_unfold_v_gate_spec(v, path, len, h);
}

/// `v0` is `old` with the datagram counted (§8.1): it takes and judges as `old` does.
pub open spec fn conn_counted(old: SpecConn, path: PathId, len: usize, v0: SpecConn) -> bool {
    &&& rxq_of(v0) == rxq_of(old)
    &&& v0.v_phase_spec() is Open
    &&& v0.v_pns_keyed(old)
    &&& gate_kept(old, v0, path, len)
    &&& no_room(v0, path) == no_room(old, path)
    &&& gate_reads(old, v0, path)
    &&& v0.paths.paths.active_spec() == old.paths.paths.active_spec()
}

/// What the gate reads beside the records of packet numbers and our connection IDs is as in `v`.
pub open spec fn gate_reads(v: SpecConn, v2: SpecConn, path: PathId) -> bool {
    v2.hs == v.hs && v2.live == v.live && owed_ch(v2, path) == owed_ch(v, path)
}

/// The PATH_CHALLENGEs of `path` not answered yet.
pub open spec fn owed_ch(v: SpecConn, path: PathId) -> nat {
    if v.v_has_path(path) {
        v.paths.paths.path(path).responses.len()
    } else {
        0
    }
}

/// The connection closed with `err`, the packet pipeline's error.
pub open spec fn ended_by(new: SpecConn, err: Option<u64>) -> bool {
    new.v_phase_spec() is Closing && (err matches Some(c) && new.v_close_spec() == Some((false, c, Seq::<u8>::empty())))
}

/// The packet in error is one to process, not one to discard: it has the first packet's destination `first` (RFC 9000
/// §12.2) and passes the gate as `v` stands, after the packets before it.
pub open spec fn err_taken(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, err: Option<(u64, SpecPlain)>) -> bool {
    err matches Some((_, h)) && h.dcid == first && v.v_gate_spec(path, len, h)
}

/// No packet was processed from `b` to `a`, nor did the connection's clock move, nor the connection to another path.
pub open spec fn rx_same(a: SpecConn, b: SpecConn) -> bool {
    &&& a.v_pns_keyed(b) && a.v_now_spec() == b.v_now_spec() && paths_stand(a.paths.paths, b.paths.paths)
    &&& ids_stand(a.cids.peer_cids, b.cids.peer_cids) && a.hs.hs_path == b.hs.hs_path
}

pub proof fn lemma_pns_chain(a: SpecConn, b: SpecConn, c: SpecConn)
    ensures
        a.v_pns_keyed(a),
        a.v_pns_keyed(b) && b.v_pns_keyed(c) && b.v_phase_spec() is Open ==> a.v_pns_keyed(c),
        // one that is not open any more is held only to the numbers and the IDs
        a.v_pns_same(b) && b.v_pns_same(c) && !(a.v_phase_spec() is Open) ==> a.v_pns_same(c),
{
    use crate::api_spec::conn_vocab::unfold::*;
    lemma_unfold_v_pns_same(a, a);
    lemma_unfold_v_pns_same(a, b);
    lemma_unfold_v_pns_same(b, c);
    lemma_unfold_v_pns_same(a, c);
    lemma_unfold_v_keyed_same(a, a);
    lemma_unfold_v_keyed_same(a, b);
    lemma_unfold_v_keyed_same(b, c);
    lemma_unfold_v_keyed_same(a, c);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
}

/// The first `n` packets ran from `v0` to `v`; packet `n` stopped the datagram, or there is none and the connection is
/// open but for the pipeline's own error (`conn_error_ends`). Left open, `new` takes the next packet as `v` would.
pub open spec fn packets_from(v0: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, n: int, v: SpecConn, new: SpecConn, err: Option<(u64, SpecPlain)>) -> bool {
    &&& 0 <= n <= ps.len()
    &&& packets_run(v0, path, len, ps[0].dcid, ps.take(n), v)
    &&& v.v_phase_spec() is Open
    &&& new.v_phase_spec() is Open ==> rx_same(new, v)
    &&& if n < ps.len() {
        packet_stops(v, path, len, ps[0].dcid, ps[n], new)
    } else {
        if new.v_phase_spec() is Open {
            rxq_of(new) == rxq_of(v) && gate_kept(v, new, path, len)
        } else {
            &&& ended_by(new, error_code_v(err)) && err_taken(v, path, len, ps[0].dcid, err)
            &&& new.cids.peer_cids.received_cids() == v.cids.peer_cids.received_cids()
            &&& new.cids.peer_cids.largest_rpt_spec() == v.cids.peer_cids.largest_rpt_spec()
            // Nor is a token or a mark touched: the reset token at the datagram's end is still looked for (§10.3.1).
            &&& new.cids.peer_cids == v.cids.peer_cids
            // ... nor a packet number taken for the one in error
            &&& new.v_pns_same(v)
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# The receiver of coalesced QUIC packets MUST
//# individually process each QUIC packet and separately acknowledge
//# them, as if they were received as the payload of different UDP
//# datagrams.
/// `ConnApi::on_datagram`'s clause on the frames (T4): the packets are processed in order, each frame judged by
/// `frame_stop` in the state the frames before it left (`frame_moves`), and the first to break a rule closes the
/// connection with that rule's code. A datagram without packets leaves what the next frame is judged by. A connection no longer open
/// takes nothing.
#[verifier::opaque]
pub open spec fn conn_frames_judged(old: SpecConn, new: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>) -> bool {
    &&& old.v_phase_spec() is Open && ps.len() > 0 ==> exists|v0: SpecConn, n: int, v: SpecConn| conn_counted(old, path, len, v0)
        && #[trigger] packets_from(v0, path, len, ps, n, v, new, err)
    &&& new.v_phase_spec() is Open && ps.len() == 0 ==> rxq_of(new) == rxq_of(old) && gate_kept(old, new, path, len)
        && (old.v_phase_spec() is Open ==> new.v_pns_keyed(old))
    &&& old.v_phase_spec() is Open && !(new.v_phase_spec() is Open) && ps.len() == 0 ==> ended_by(new, error_code_v(err)) && err_taken(
        old, path, len, (err->0).1.dcid, err) && new.cids.peer_cids == old.cids.peer_cids && new.v_pns_same(old)
        && new.cids.peer_cids.received_cids() == old.cids.peer_cids.received_cids()
        && new.cids.peer_cids.largest_rpt_spec() == old.cids.peer_cids.largest_rpt_spec()
    &&& !(old.v_phase_spec() is Open) ==> new.cids.peer_cids.received_cids() == old.cids.peer_cids.received_cids()
        && new.cids.peer_cids.largest_rpt_spec() == old.cids.peer_cids.largest_rpt_spec()
    // ... nor a token or a mark: it looks for the reset tokens it looked for (RFC 9000 §10.3.1)
    &&& !(old.v_phase_spec() is Open) ==> new.cids.peer_cids == old.cids.peer_cids
    // nor does it take a path: one that is closing, draining or closed holds the paths it held (RFC 9000 §10.2)
    &&& !(old.v_phase_spec() is Open) ==> new.paths.paths.ids() == old.paths.paths.ids()
    // §10.2.1: a closing connection owes its close again to the bytes of a datagram on a path it has, and to nothing else.
    &&& len == 0 || !old.v_has_path(path) ==> conn_owed_kept(old, new)
}

pub proof fn lemma_packets_none(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>)
    ensures
        packets_run(v, path, len, first, ps.take(0), v),
{
    reveal(packets_run);
}

pub proof fn lemma_packets_next(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, n: int, m: SpecConn, v2: SpecConn)
    requires
        0 <= n < ps.len(),
        packets_run(v, path, len, first, ps.take(n), m),
        packet_runs(m, path, len, first, ps[n], v2),
    ensures
        packets_run(v, path, len, first, ps.take(n + 1), v2),
{
    reveal(packets_run);
    let a = ps.take(n + 1);
    assert(a.drop_last() =~= ps.take(n));
    assert(a.last() == ps[n]);
    assert(packet_runs(m, path, len, first, a.last(), v2));
}

pub proof fn lemma_frames_judged(old: SpecConn, new: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, v0: SpecConn, n: int, v: SpecConn, err: Option<(u64, SpecPlain)>)
    requires
        old.v_phase_spec() is Open,
        ps.len() > 0,
        conn_counted(old, path, len, v0),
        packets_from(v0, path, len, ps, n, v, new, err),
    ensures
        conn_frames_judged(old, new, path, len, ps, err),
{
    reveal(conn_frames_judged);
}

/// A datagram without packets has no frame to judge.
pub proof fn lemma_judged_empty(old: SpecConn, new: SpecConn, path: PathId, len: usize, err: Option<(u64, SpecPlain)>)
    requires
        !(old.v_phase_spec() is Open) ==> new.cids.peer_cids.received_cids() == old.cids.peer_cids.received_cids()
            && new.cids.peer_cids.largest_rpt_spec() == old.cids.peer_cids.largest_rpt_spec(),
        !(old.v_phase_spec() is Open) ==> new.cids.peer_cids == old.cids.peer_cids,
        !(old.v_phase_spec() is Open) ==> new.paths.paths.ids() == old.paths.paths.ids(),
        len == 0 || !old.v_has_path(path) ==> conn_owed_kept(old, new),
        if new.v_phase_spec() is Open {
            rxq_of(new) == rxq_of(old) && gate_kept(old, new, path, len) && (old.v_phase_spec() is Open ==> new.v_pns_keyed(old))
        } else {
            old.v_phase_spec() is Open ==> ended_by(new, error_code_v(err)) && err_taken(old, path, len, (err->0).1.dcid, err)
                && new.cids.peer_cids == old.cids.peer_cids && new.v_pns_same(old)
                && new.cids.peer_cids.received_cids() == old.cids.peer_cids.received_cids()
                && new.cids.peer_cids.largest_rpt_spec() == old.cids.peer_cids.largest_rpt_spec()
        },
    ensures
        conn_frames_judged(old, new, path, len, Seq::empty(), err),
{
    reveal(conn_frames_judged);
}

/// A datagram of one packet with one frame, taken and breaking no rule.
pub proof fn lemma_judged_one(old: SpecConn, new: SpecConn, path: PathId, len: usize, p: SpecPlain)
    requires
        conn_cids_ok(new),
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Open,
        old.v_gate_spec(path, len, p),
        !(p.kind is Handshake),
        p.frames.len() == 1,
        frame_runs(rxq_of(old), p.kind, p.dcid, p.frames[0], rxq_of(new)),
        gate_moves(old, path, p, new),
        gate_follows(old, path, p, new),
    ensures
        conn_frames_judged(old, new, path, len, seq![p], None),
        conn_marked(old, new, path, len, seq![p], None, seq![true]),
        conn_counted(old, path, len, old),
        packets_from(old, path, len, seq![p], 1, new, new, None),
        packet_runs(old, path, len, p.dcid, p, new),
{
    lemma_pns_chain(old, old, old);
    lemma_pns_chain(new, new, new);
    let (q, q2, ps) = (rxq_of(old), rxq_of(new), seq![p]);
    lemma_frames_none(q, p.kind, p.dcid, p.frames);
    lemma_frames_next(q, p.kind, p.dcid, p.frames, 0, q, q2);
    assert(p.frames.take(1) =~= p.frames);
    lemma_packets_none(old, path, len, p.dcid, ps);
    assert(packet_runs(old, path, len, p.dcid, ps[0], new)) by {
        reveal(packet_runs);
        crate::cid::lemma_stay_same(q2.local_cids, q2.local_cids);
        assert(packet_settles(p.kind, q2, q2));
    }
    lemma_packets_next(old, path, len, p.dcid, ps, 0, old, new);
    assert(packets_from(old, path, len, ps, 1, new, new, None));
    let (none, one) = (Seq::<bool>::empty(), seq![true]);
    assert(marks_run(old, path, len, p.dcid, ps.take(0), none, old)) by { reveal(marks_run); }
    lemma_marks_next(old, path, len, p.dcid, ps, 0, none, old, new);
    assert(none.push(true) =~= one.take(1));
    assert(marks_from(old, path, len, ps, 1, new, new, None, one));
    lemma_gate_first(old, path, len, p);
    reveal(conn_marked);
    lemma_frames_judged(old, new, path, len, ps, old, 1, new, None);
}

pub proof fn lemma_challenges_len(fs: Seq<SpecFrame>)
    ensures
        challenges_in(fs).len() == v_count_ch(fs),
    decreases fs.len(),
{
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_count_ch(fs);
    if fs.len() > 0 {
        lemma_challenges_len(fs.drop_last());
    }
}

/// `r` is the verdict `x`.
pub open spec fn stops_with(r: Result<(), u64>, x: Option<u64>) -> bool {
    match x {
        Some(c) => r == Err::<(), u64>(c),
        None => r is Ok,
    }
}

impl Connection {
    /// `rxq_of` the connection's view (`lemma_rxq`).
    pub open(super) spec fn rxq(&self) -> RxQ {
        RxQ {
            pn_i: self.rs.store(PacketKind::Initial).next_pn_spec(),
            pn_h: self.rs.store(PacketKind::Handshake).next_pn_spec(),
            pn_1: self.rs.store(PacketKind::OneRtt).next_pn_spec(),
            crx_i: self.crx_i,
            crx_h: self.crx_h,
            crx_1: self.crx_1,
            live_i: self.live_i,
            live_h: self.live_h,
            streams: self.streams,
            local_cids: self.local_cids,
            peer_cids: self.peer_cids,
            cid_limit: self.local_tp.active_connection_id_limit,
        }
    }

    pub(super) proof fn lemma_rxq(&self)
        ensures
            rxq_of(self.view_spec()) == self.rxq(),
    {
    }

    /// `conn_ins_kept` of the connection.
    pub(super) open(super) spec fn ins_kept(o: Connection, c: Connection) -> bool {
        &&& c.crx_i.inserted_frames() == o.crx_i.inserted_frames()
        &&& c.crx_h.inserted_frames() == o.crx_h.inserted_frames()
        &&& c.crx_1.inserted_frames() == o.crx_1.inserted_frames()
    }

    /// An op on the paths and the peer's connection IDs: the CRYPTO received and the CIDs issued are left alone.
    pub(super) open(super) spec fn crx_kept(o: Connection, c: Connection) -> bool {
        &&& c.crx_i == o.crx_i
        &&& c.crx_h == o.crx_h
        &&& c.crx_1 == o.crx_1
        &&& c.local_cids == o.local_cids
        // §19.15: the RETIRE_CONNECTION_IDs owed for a Retire Prior To.
        &&& c.peer_cids.retire_pending_spec() == o.peer_cids.retire_pending_spec()
        &&& c.peer_cids.retire_unacked_spec() == o.peer_cids.retire_unacked_spec()
    }

    /// What one frame did (`on_frame_b`): its verdict is the result, and one that ended nothing moved the connection
    /// by `frame_moves`.
    #[verifier::opaque]
    pub(super) open(super) spec fn frame_judged(o: Connection, c: Connection, k: PacketKind, dcid: Seq<u8>, f: SpecFrame, r: Result<(), u64>) -> bool {
        &&& stops_with(r, frame_stop(o.rxq(), k, dcid, f))
        &&& crate::frame::frame_wf(f)
        // An error's close is the caller's, unless the frame's own handler made it.
        &&& r is Err ==> c.phase_spec() is Open || c.phase_spec() is Closing
        &&& r is Err ==> past_floor(o.rxq(), k, f)
        &&& r is Ok && c.phase_spec() is Open ==> frame_moves(o.rxq(), k, f, c.rxq())
        &&& r is Ok && !(c.phase_spec() is Open) ==> (if c.phase_spec() is Draining { f is ConnectionClose } else {
            retires(f) && raises(o.peer_cids.largest_rpt_spec(), f) && frame_repeats(o.peer_cids.received_cids(), f) }) && c.close_spec() is None
        // What an ended connection has of the client's connection IDs, the client gave too.
        &&& !(r is Ok && c.phase_spec() is Open) ==> given_by(o.peer_cids, seq![f], c.peer_cids)
    }

    /// A frame that breaks no rule and moves at most the peer's connection IDs in use, and only for a PATH_RESPONSE.
    pub(super) proof fn lemma_judged_still(o: Connection, c: Connection, f: SpecFrame, r: Result<(), u64>)
        requires
            crate::frame::frame_wf(f),
            r is Ok,
            f is Padding || f is Ping || f is HandshakeDone || f is PathResponse || f is ConnectionClose,
            f is ConnectionClose ==> c.phase_spec() is Draining && c.close_spec() is None,
            f is PathResponse ==> peer_uses(o.peer_cids, c.peer_cids),
            f is ConnectionClose ==> c.peer_cids == o.peer_cids,
            !(f is ConnectionClose) ==> c.phase_spec() is Open && c.rxq() == (RxQ { peer_cids: c.peer_cids, ..o.rxq() })
                && (f is PathResponse || c.peer_cids == o.peer_cids),
        ensures
            forall|k: PacketKind, d: Seq<u8>| #[trigger] Connection::frame_judged(o, c, k, d, f, r),
    {
        reveal(Connection::frame_judged);
        reveal(given_by);
        reveal(frame_stop);
        reveal(frame_moves);
    }

    pub(super) proof fn lemma_judged_crypto(o: Connection, c: Connection, k: PacketKind, offset: u64, data: Seq<u8>, r: Result<(), u64>)
        requires
            crate::frame::frame_wf(SpecFrame::Crypto { offset, data }),
            stops_with(r, if crypto_allowed_err(o.crx_spec(k), offset, data.len(), CRYPTO_BUFFER_EXCEEDED) { Some(CRYPTO_BUFFER_EXCEEDED) } else { None }),
            r is Ok ==> c == (Connection { crx_i: c.crx_i, crx_h: c.crx_h, crx_1: c.crx_1, ..o }) && crypto_moves(o.rxq().crx(k), offset, data, c.rxq().crx(k))
                && (forall|j: PacketKind| j != k ==> #[trigger] c.rxq().crx(j) == o.rxq().crx(j)),
            r is Err ==> c.phase_spec() is Open || c.phase_spec() is Closing,
            r is Err ==> crate::crypto_stream::crypto_floor_exceeded(o.crx_spec(k), offset, data),
            c.peer_cids == o.peer_cids,
            r is Ok ==> c.phase_spec() is Open,
        ensures
            forall|d: Seq<u8>| #[trigger] Connection::frame_judged(o, c, k, d, SpecFrame::Crypto { offset, data }, r),
    {
        reveal(Connection::frame_judged);
        reveal(given_by);
        reveal(frame_stop);
        reveal(frame_moves);
        assert(o.crx_spec(k) == o.rxq().crx(k));
        if r is Ok {
            assert(k == PacketKind::Initial || c.rxq().crx(PacketKind::Initial) == o.rxq().crx(PacketKind::Initial));
            assert(k == PacketKind::Handshake || c.rxq().crx(PacketKind::Handshake) == o.rxq().crx(PacketKind::Handshake));
            assert(k == PacketKind::OneRtt || c.rxq().crx(PacketKind::OneRtt) == o.rxq().crx(PacketKind::OneRtt));
        }
    }

    pub(super) proof fn lemma_judged_stream(o: Connection, c: Connection, f: SpecFrame, ev0: Seq<crate::recv_stream::SpecStreamEvent>, ev1: Seq<crate::recv_stream::SpecStreamEvent>, r: Result<(), u64>)
        requires
            crate::frame::frame_wf(f),
            is_stream_layer_frame(f),
            o.streams matches Some(s) && s.wf(),
            c.streams matches Some(s) ==> s.wf(),
            r is Err ==> c.phase_spec() is Open || c.phase_spec() is Closing,
            c.peer_cids == o.peer_cids,
            r is Ok ==> c.phase_spec() is Open && c.streams is Some && c.rxq() == (RxQ { streams: c.streams, ..o.rxq() }),
            r is Ok ==> crate::streams::frame_post(o.streams->0, c.streams->0, f, ev0, ev1, r) && crate::streams::peer_limits_kept(o.streams->0, c.streams->0)
                && crate::streams::inits_kept(o.streams->0, c.streams->0) && crate::streams::local_uni_kept(o.streams->0, c.streams->0)
                && crate::streams::told_same(o.streams->0, c.streams->0),
            r == match rfc_stream_frame_check(o.streams->0.ids_spec(), f) {
                Some(e) => Err::<(), u64>(e),
                None => crate::streams::rx_outcome(o.streams->0, f),
            },
        ensures
            forall|k: PacketKind, d: Seq<u8>| #[trigger] Connection::frame_judged(o, c, k, d, f, r),
    {
        reveal(Connection::frame_judged);
        reveal(given_by);
        reveal(frame_stop);
        reveal(frame_moves);
        let s = o.streams->0;
        if s.fc_judged(f) {
            s.theorem_stream_fc(f);
        }
    }

    /// What a packet's frames did (`on_frames_b`): all ran from the state before to the one after, or one ended the
    /// connection, with the result's code if it broke a rule.
    #[verifier::opaque]
    pub(super) open(super) spec fn frames_judged(o: Connection, c: Connection, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, r: Result<(), u64>) -> bool {
        &&& r matches Err(e) ==> frames_end(o.rxq(), k, dcid, fs, Some(e), false)
        &&& r is Err ==> c.phase_spec() is Open || c.phase_spec() is Closing
        &&& r is Ok && c.phase_spec() is Open ==> frames_run(o.rxq(), k, dcid, fs, c.rxq())
        &&& r is Ok && !(c.phase_spec() is Open) ==> frames_end(o.rxq(), k, dcid, fs, None, c.phase_spec() is Draining) && c.close_spec() is None
        &&& !(r is Ok && c.phase_spec() is Open) ==> given_by(o.peer_cids, fs, c.peer_cids)
    }

    /// Frame `n` ran after the first `n` did (one turn of `on_frames_b`).
    pub(super) proof fn lemma_frames_turn(o: Connection, a: Connection, c: Connection, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, n: int, r: Result<(), u64>)
        requires
            0 <= n < fs.len(),
            frames_run(o.rxq(), k, dcid, fs.take(n), a.rxq()),
            Connection::frame_judged(a, c, k, dcid, fs[n], r),
        ensures
            r is Ok && c.phase_spec() is Open ==> frames_run(o.rxq(), k, dcid, fs.take(n + 1), c.rxq()),
            r is Err || !(c.phase_spec() is Open) ==> Connection::frames_judged(o, c, k, dcid, fs, r),
    {
        reveal(Connection::frame_judged);
        reveal(Connection::frames_judged);
        if r is Ok && c.phase_spec() is Open {
            lemma_frames_next(o.rxq(), k, dcid, fs, n, a.rxq(), c.rxq());
        } else {
            let x = match r {
                Err(e) => Some(e),
                Ok(_) => None,
            };
            lemma_frames_end(o.rxq(), k, dcid, fs, n, a.rxq(), x, r is Ok && c.phase_spec() is Draining);
            lemma_given_run(o.rxq(), k, dcid, fs.take(n), a.rxq());
            lemma_given_on(o.peer_cids, fs, n, a.peer_cids, c.peer_cids);
        }
    }

    pub(super) proof fn lemma_frames_all(o: Connection, c: Connection, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>)
        requires
            frames_run(o.rxq(), k, dcid, fs.take(fs.len() as int), c.rxq()),
            c.phase_spec() is Open,
        ensures
            Connection::frames_judged(o, c, k, dcid, fs, Ok(())),
    {
        reveal(Connection::frames_judged);
        assert(fs.take(fs.len() as int) =~= fs);
    }

    /// What packet `p` did (`on_packet_b`), once taken.
    #[verifier::opaque]
    pub(super) open(super) spec fn packet_judged(o: Connection, c: Connection, p: SpecPlain, r: Result<(), u64>) -> bool {
        &&& r matches Err(e) ==> frames_end(o.rxq(), p.kind, p.dcid, p.frames, Some(e), false)
        &&& r is Err ==> c.phase_spec() is Open || c.phase_spec() is Closing
        &&& r is Ok && c.phase_spec() is Open ==> exists|m: RxQ| #[trigger] frames_run(o.rxq(), p.kind, p.dcid, p.frames, m)
            && packet_settles(p.kind, m, c.rxq())
        &&& r is Ok && !(c.phase_spec() is Open) ==> !(c.phase_spec() is Closing) && c.close_spec() is None
            && frames_end(o.rxq(), p.kind, p.dcid, p.frames, None, c.phase_spec() is Draining)
        &&& !(r is Ok && c.phase_spec() is Open) ==> given_by(o.peer_cids, p.frames, c.peer_cids)
    }

    pub(super) proof fn lemma_packet_judged(o: Connection, m: Connection, c: Connection, p: SpecPlain, r: Result<(), u64>, res: Result<(), u64>)
        requires
            Connection::frames_judged(o, m, p.kind, p.dcid, p.frames, r),
            m.close_carried(r),
            match r {
                Err(e) => res == Err::<(), u64>(e),
                Ok(_) => res is Ok,
            },
            r is Ok && m.phase_spec() is Open ==> packet_settles(p.kind, m.rxq(), c.rxq()) && c.phase_spec() is Open,
            !(r is Ok && m.phase_spec() is Open) ==> c == m,
        ensures
            Connection::packet_judged(o, c, p, res),
    {
        reveal(Connection::frames_judged);
        reveal(Connection::packet_judged);
    }

    /// `on_counted_one_b`'s clause: the packet ran or was dropped (`Some`), or it stopped the datagram.
    #[verifier::opaque]
    pub(super) open(super) spec fn one_judged(o: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain, r: Option<bool>) -> bool {
        &&& r is Some ==> packet_runs(o.view_spec(), path, len, first, p, c.view_spec())
        &&& r is None ==> packet_stops(o.view_spec(), path, len, first, p, c.view_spec())
        &&& r is None && c.phase_spec() is Open ==> rx_same(c.view_spec(), o.view_spec())
    }

    pub(super) proof fn lemma_one_dropped(o: Connection, path: PathId, len: usize, first: Seq<u8>, p: PlainPacket, kn: bool)
        requires
            !(p@.dcid == first && o.gate_spec(path, len, &p)),
        ensures
            Connection::one_judged(o, o, path, len, first, p@, Some(kn)),
    {
        reveal(Connection::one_judged);
        reveal(packet_runs);
        super::bridge::lemma_bridge_gate_spec();
    }

    /// What a packet that stopped the datagram leaves: no path for it, or a close with a code and no reason phrase.
    pub(super) proof fn lemma_one_stopped(o: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain, r: Option<bool>)
        requires
            Connection::one_judged(o, c, path, len, first, p, r),
        ensures
            r is None && c.phase_spec() is Open ==> !c.paths.has(path),
            r is None && c.phase_spec() is Closing ==> (c.close_spec() matches Some((false, _, why)) && why == Seq::<u8>::empty()),
    {
        reveal(Connection::one_judged);
        reveal(packet_stops);
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_pns_keyed();
        super::bridge::lemma_bridge_now_spec();
        super::bridge::lemma_bridge_close_spec();
        super::bridge::lemma_bridge_closes();
        super::bridge::lemma_bridge_has_path();
    }

    /// What a packet processed leaves of what the gate reads (`gate_moves`): `o` had room for its PATH_CHALLENGEs.
    pub(super) proof fn lemma_gate_moved(o: Connection, b: Connection, c: Connection, path: PathId, len: usize, p: PlainPacket)
        requires
            o.gate_spec(path, len, &p),
            // `b`: the path added first, if it was new.
            forall|j: PacketKind| #[trigger] b.recv(j) == o.recv(j),
            Connection::recv_moved(b, c, p.kind, p.pn, crate::payload::frames_elicit(p@.frames)),
            Connection::recv_others(b, c, p.kind),
            b.now == o.now,
            c.now == o.now,
            Connection::dgram_frame(o, c),
            Connection::packet_took(o, c, path, p@, true),
            c.paths.has(path),
        ensures
            gate_moves(o.view_spec(), path, p@, c.view_spec()),
    {
        reveal(gate_moves);
        reveal(Connection::recv_moved);
        reveal(Connection::dgram_frame);
        reveal(Connection::packet_took);
        reveal(paths_took);
        super::bridge::lemma_bridge_recv();
        super::bridge::lemma_bridge_live();
        super::bridge::lemma_bridge_has_path();
        super::bridge::lemma_bridge_count_ch_at(p.frames@);
        super::bridge::lemma_bridge_now_spec();
        assert(b.recv(p.kind) == o.recv(p.kind) && b.recv(PacketKind::Initial) == o.recv(PacketKind::Initial));
        lemma_challenges_len(p@.frames);
        assert(c.view_spec().hs == o.view_spec().hs);
        let (a, w) = (known_path(o.paths, path), c.paths.path(path));
        assert(path_took(a, w, challenges_in(p@.frames), p@.frames, path == o.hs_path));
        assert(data_views(w.responses).len() == w.responses.len());
        assert(data_views(a.responses).len() == a.responses.len());
        assert forall|j: PacketKind| j != p.kind && !(j is Initial && p.kind is Handshake) implies #[trigger] c.view_spec().v_recv(j) == o.view_spec().v_recv(j) by {
            assert(b.recv(j) == o.recv(j));
            assert(c.recv(j) == b.recv(j));
        }
    }

    pub(super) proof fn lemma_gate_taken(o: Connection, path: PathId, len: usize, first: Seq<u8>, p: PlainPacket)
        ensures
            packet_taken(o.view_spec(), path, len, first, p@) == (p@.dcid == first && o.gate_spec(path, len, &p)),
    {
        super::bridge::lemma_bridge_gate_spec();
        assert(o.view_spec().v_gate_spec(path, len, p@) == o.gate_spec(path, len, &p));
    }

    /// Packet `pn` of space `k` recorded, an ACK owed for it iff it `elicits` one, and nothing else in any space but, by a Handshake packet, the Initial one's discard.
    #[verifier::opaque]
    pub(super) open(super) spec fn recv_moved(o: Connection, c: Connection, k: PacketKind, pn: u64, elicits: bool) -> bool {
        &&& c.recv(k).grew_by(o.recv(k), pn, o.now)
        &&& c.recv(k).noted(o.recv(k), pn, o.now, elicits)
        &&& forall|j: PacketKind| j != k && !(j is Initial && k is Handshake) ==> #[trigger] c.recv(j) == o.recv(j)
        &&& k is Handshake ==> c.recv(PacketKind::Initial).received_pns() == o.recv(PacketKind::Initial).received_pns()
        &&& k is Handshake ==> c.recv(PacketKind::Initial).holds_as(o.recv(PacketKind::Initial))
    }

    /// The packet's path could not be added.
    pub(super) proof fn lemma_one_refused(o: Connection, path: PathId, len: usize, first: Seq<u8>, p: PlainPacket)
        requires
            p@.dcid == first && o.gate_spec(path, len, &p),
            o.phase_spec() is Open,
            !o.paths.has(path),
            o.paths.ids().len() >= crate::path::MAX_PATHS || !o.paths.fresh_id(path),
        ensures
            Connection::one_judged(o, o, path, len, first, p@, None),
    {
        reveal(Connection::one_judged);
        reveal(packet_stops);
        super::bridge::lemma_bridge_gate_spec();
        super::bridge::lemma_bridge_has_path();
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_pns_keyed();
        super::bridge::lemma_bridge_now_spec();
    }

    /// `gate_follows` of a packet that ran, its path added if it was new (`b`).
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_gate_follows(o: Connection, b: Connection, c: Connection, path: PathId, p: SpecPlain, r: Result<(), u64>)
        requires
            o.paths.wf(),
            c.paths.has(path),
            b.rxq() == o.rxq(),
            forall|k: PacketKind| #[trigger] b.recv(k) == o.recv(k),
            Connection::dgram_frame(o, c),
            Connection::packet_took(o, c, path, p, true),
            Connection::recv_others(b, c, p.kind),
            Connection::packet_judged(b, c, p, r),
            r is Ok,
            c.phase_spec() is Open,
            crate::payload::frames_received(p.frames, p.kind),
        ensures
            gate_follows(o.view_spec(), path, p, c.view_spec()),
    {
        reveal(gate_follows);
        reveal(Connection::dgram_frame);
        reveal(Connection::packet_took);
        reveal(Connection::packet_judged);
        reveal(paths_took);
        super::bridge::lemma_bridge_recv();
        let (v, v2) = (o.view_spec(), c.view_spec());
        assert(v2.v_recv(p.kind).received_pns() == v.v_recv(p.kind).received_pns().insert(p.pn)) by {
            assert(v2.v_recv(p.kind) == c.recv(p.kind) && v.v_recv(p.kind) == o.recv(p.kind));
        }
        if !(p.kind is OneRtt) {
            let m = choose|m: RxQ| #[trigger] frames_run(b.rxq(), p.kind, p.dcid, p.frames, m) && packet_settles(p.kind, m, c.rxq());
            lemma_run_long(b.rxq(), p.kind, p.dcid, p.frames, m);
            assert(challenges_in(p.frames).len() == 0);
            let (r0, r1) = (known_path(o.paths, path).responses, c.paths.path(path).responses);
            assert(path_took(known_path(o.paths, path), c.paths.path(path), challenges_in(p.frames), p.frames, path == o.hs_path));
            assert(r0.len() <= MAX_RESPONSES) by {
                o.paths.lemma_wf();
                if o.paths.has(path) {
                    assert(crate::path::path_ok(o.paths.path(path)));
                }
            }
            assert(data_views(r1).len() == r1.len() && data_views(r0).len() == r0.len());
            assert forall|len: usize, h: SpecPlain| {
                &&& h.kind != p.kind && !(h.kind is Initial && !v2.live.live_i) ==> #[trigger] v2.v_gate_spec(path, len, h) == v.v_gate_spec(path, len, h)
                &&& h.kind == p.kind && v.v_gate_spec(path, len, h) && !v2.v_recv(p.kind).is_duplicate_spec(h.pn) ==> v2.v_gate_spec(path, len, h)
            } by {
                lemma_unfold_v_gate_spec(v, path, len, h);
                lemma_unfold_v_gate_spec(v2, path, len, h);
                assert(v2.v_recv(h.kind) == c.recv(h.kind) && v.v_recv(h.kind) == o.recv(h.kind));
                assert(b.recv(h.kind) == o.recv(h.kind));
            }
        }
    }

    /// The record of every space but `k`'s, and but for a discarded Initial level's, is as in `o`.
    pub(super) open(super) spec fn recv_others(o: Connection, c: Connection, k: PacketKind) -> bool {
        forall|j: PacketKind| j != k && !(j is Initial && !c.live_i) ==> #[trigger] c.recv(j) == o.recv(j)
    }

    /// The packet was taken, its path added if it was new (`b`), and processed to `c`, closed if a frame broke a rule.
    pub(super) proof fn lemma_one_taken(o: Connection, b: Connection, m: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, p: PlainPacket, r: Result<(), u64>, res: Option<bool>)
        requires
            p@.dcid == first && o.gate_spec(path, len, &p),
            b.rxq() == o.rxq(),
            Connection::packet_judged(b, m, p@, r),
            r is Err && (m.phase_spec() is Open || m.phase_spec() is Closing) ==> c.phase_spec() is Closing,
            r matches Err(e) ==> c.phase_spec() is Closing ==> c.close_spec() == Some((false, e, Seq::<u8>::empty())),
            r is Ok ==> c == m || !(m.phase_spec() is Open) && c.phase_spec() == m.phase_spec() && c.close_spec() == m.close_spec(),
            c.peer_cids == m.peer_cids,
            c.phase_spec() is Closed ==> ran_or_ended(b.rxq(), p.kind, p@.dcid, p@.frames, c.peer_cids),
            res is Some <==> r is Ok && m.phase_spec() is Open,
            res is Some ==> gate_moves(o.view_spec(), path, p@, c.view_spec()),
            res is Some ==> gate_follows(o.view_spec(), path, p@, c.view_spec()),
        ensures
            Connection::one_judged(o, c, path, len, first, p@, res),
    {
        reveal(Connection::one_judged);
        reveal(Connection::packet_judged);
        reveal(packet_runs);
        reveal(packet_stops);
        super::bridge::lemma_bridge_gate_spec();
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_pns_keyed();
        super::bridge::lemma_bridge_now_spec();
        super::bridge::lemma_bridge_close_spec();
        super::bridge::lemma_bridge_closes();
        o.lemma_rxq();
        c.lemma_rxq();
    }

    /// `on_counted_pkts_b`'s clause: every packet ran, or one stopped the datagram.
    #[verifier::opaque]
    pub(super) open(super) spec fn pkts_judged(o: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, r: Option<bool>) -> bool {
        &&& r is Some ==> packets_run(o.view_spec(), path, len, first, ps, c.view_spec())
        &&& r is None ==> exists|n: int, v: SpecConn| 0 <= n < ps.len() && packets_run(o.view_spec(), path, len, first, ps.take(n), v)
            && v.v_phase_spec() is Open && (c.phase_spec() is Open ==> rx_same(c.view_spec(), v)) && #[trigger] packet_stops(v, path, len, first, ps[n], c.view_spec())
    }

    pub(super) proof fn lemma_pkts_turn(o: Connection, a: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, n: int, r: Option<bool>)
        requires
            0 <= n < ps.len(),
            packets_run(o.view_spec(), path, len, first, ps.take(n), a.view_spec()),
            a.phase_spec() is Open,
            Connection::one_judged(a, c, path, len, first, ps[n], r),
        ensures
            r is Some ==> packets_run(o.view_spec(), path, len, first, ps.take(n + 1), c.view_spec()),
            r is None ==> Connection::pkts_judged(o, c, path, len, first, ps, r),
    {
        reveal(Connection::one_judged);
        reveal(Connection::pkts_judged);
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_pns_keyed();
        super::bridge::lemma_bridge_now_spec();
        if r is Some {
            lemma_packets_next(o.view_spec(), path, len, first, ps, n, a.view_spec(), c.view_spec());
        }
    }

    pub(super) proof fn lemma_pkts_all(o: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, r: Option<bool>)
        requires
            r is Some,
            packets_run(o.view_spec(), path, len, first, ps.take(ps.len() as int), c.view_spec()),
        ensures
            Connection::pkts_judged(o, c, path, len, first, ps, r),
    {
        reveal(Connection::pkts_judged);
        assert(ps.take(ps.len() as int) =~= ps);
    }

    /// `ended_by` and `err_taken` on the connection, `m` before the close.
    pub(super) open(super) spec fn err_ended(m: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, err: Option<(u64, SpecPlain)>) -> bool {
        c.phase_spec() is Closing && c.peer_cids == m.peer_cids && c.peer_cids.received_cids() == m.peer_cids.received_cids() && c.peer_cids.largest_rpt_spec() == m.peer_cids.largest_rpt_spec() && err_taken(m.view_spec(), path, len, first, err) && c.view_spec().v_pns_same(m.view_spec()) && (err matches Some((e, _)) && c.close_spec() == Some((false, e, Seq::<u8>::empty())))
    }

    /// The datagram, from its count on: `m` after the packets, `c` after the pipeline's error.
    pub(super) proof fn lemma_dgram_judged(o: Connection, m: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, r: Option<bool>, err: Option<(u64, SpecPlain)>)
        requires
            o.phase_spec() is Open,
            ps.len() > 0,
            Connection::pkts_judged(o, m, path, len, ps[0].dcid, ps, r),
            r is None ==> c == m,
            r is Some ==> m.phase_spec() is Open && (if c.phase_spec() is Open { c == m } else { Connection::err_ended(m, c, path, len, ps[0].dcid, err) }),
        ensures
            conn_frames_judged(o.view_spec(), c.view_spec(), path, len, ps, err),
    {
        reveal(Connection::pkts_judged);
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_pns_keyed();
        super::bridge::lemma_bridge_now_spec();
        super::bridge::lemma_bridge_close_spec();
        super::bridge::lemma_bridge_closes();
        let f = ps[0].dcid;
        let (n, v) = if r is Some {
            m.lemma_rxq();
            c.lemma_rxq();
            assert(ps.take(ps.len() as int) =~= ps);
            (ps.len() as int, m.view_spec())
        } else {
            choose|n: int, v: SpecConn| 0 <= n < ps.len() && packets_run(o.view_spec(), path, len, f, ps.take(n), v)
                && v.v_phase_spec() is Open && (c.phase_spec() is Open ==> rx_same(c.view_spec(), v)) && #[trigger] packet_stops(v, path, len, f, ps[n], c.view_spec())
        };
        assert(packets_from(o.view_spec(), path, len, ps, n, v, c.view_spec(), err));
        lemma_frames_judged(o.view_spec(), c.view_spec(), path, len, ps, o.view_spec(), n, v, err);
    }

    /// A datagram without packets, whose error, if any, left the connection open or closed it.
    pub(super) proof fn lemma_dgram_empty(o: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>)
        requires
            o.phase_spec() is Open,
            ps.len() == 0,
            o.phase_spec() is Open,
            if c.phase_spec() is Open { c == o } else { Connection::err_ended(o, c, path, len, (err->0).1.dcid, err) },
        ensures
            conn_frames_judged(o.view_spec(), c.view_spec(), path, len, ps, err),
    {
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_pns_keyed();
        super::bridge::lemma_bridge_now_spec();
        super::bridge::lemma_bridge_close_spec();
        super::bridge::lemma_bridge_closes();
        o.lemma_rxq();
        c.lemma_rxq();
        lemma_judged_empty(o.view_spec(), c.view_spec(), path, len, err);
        assert(ps =~= Seq::<SpecPlain>::empty());
    }

    /// The challenges of a move (`ask_moved`), after the packets, change nothing of the verdict.
    pub(super) proof fn lemma_judged_asked(o: Connection, m: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>)
        requires
            c.rxq() == m.rxq(),
            c.lc == m.lc,
            c.pns_keyed(m),
            c.now == m.now,
            paths_stand(c.paths, m.paths),
            c.peer_cids == m.peer_cids && c.hs_path == m.hs_path,
            c.paths.ids() == m.paths.ids(),
            gate_kept(m.view_spec(), c.view_spec(), path, len),
            conn_frames_judged(o.view_spec(), m.view_spec(), path, len, ps, err),
        ensures
            conn_frames_judged(o.view_spec(), c.view_spec(), path, len, ps, err),
    {
        lemma_pns_chain(c.view_spec(), m.view_spec(), o.view_spec());
        reveal(conn_frames_judged);
        reveal(packet_stops);
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_pns_keyed();
        super::bridge::lemma_bridge_now_spec();
        super::bridge::lemma_bridge_close_spec();
        super::bridge::lemma_bridge_closes();
        super::bridge::lemma_bridge_has_path();
        m.lemma_rxq();
        c.lemma_rxq();
        if o.phase_spec() is Open && ps.len() > 0 {
            let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(o.view_spec(), path, len, v0)
                && #[trigger] packets_from(v0, path, len, ps, n, v, m.view_spec(), err);
            lemma_pns_chain(c.view_spec(), m.view_spec(), v);
            if paths_stand(m.paths, v.paths.paths) {
                crate::api_spec::conn_paths::lemma_stand(m.paths, c.paths, v.paths.paths);
            }
            assert(packets_from(v0, path, len, ps, n, v, c.view_spec(), err));
        }
    }

    /// `lemma_judged_asked` for the marks.
    pub(super) proof fn lemma_marked_asked(o: Connection, m: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
        requires
            c.rxq() == m.rxq(),
            c.lc == m.lc,
            c.pns_keyed(m),
            c.now == m.now,
            paths_stand(c.paths, m.paths),
            c.peer_cids == m.peer_cids && c.hs_path == m.hs_path,
            c.issued_g@ == m.issued_g@,
            gate_kept(m.view_spec(), c.view_spec(), path, len),
            conn_marked(o.view_spec(), m.view_spec(), path, len, ps, err, took),
        ensures
            conn_marked(o.view_spec(), c.view_spec(), path, len, ps, err, took),
    {
        reveal(conn_marked);
        reveal(packet_stops);
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_pns_keyed();
        super::bridge::lemma_bridge_now_spec();
        super::bridge::lemma_bridge_close_spec();
        super::bridge::lemma_bridge_closes();
        super::bridge::lemma_bridge_has_path();
        m.lemma_rxq();
        c.lemma_rxq();
        if o.phase_spec() is Open && ps.len() > 0 {
            let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(o.view_spec(), path, len, v0)
                && #[trigger] marks_from(v0, path, len, ps, n, v, m.view_spec(), err, took) && err_new(o.view_spec(), m.view_spec(), len, ps, n, err, took);
            lemma_pns_chain(c.view_spec(), m.view_spec(), v);
            if paths_stand(m.paths, v.paths.paths) {
                crate::api_spec::conn_paths::lemma_stand(m.paths, c.paths, v.paths.paths);
            }
            assert(packets_from(v0, path, len, ps, n, v, c.view_spec(), err));
            assert(marks_from(v0, path, len, ps, n, v, c.view_spec(), err, took));
            assert(err_new(o.view_spec(), c.view_spec(), len, ps, n, err, took)) by {
                super::bridge::lemma_bridge_refused_new();
            }
        }
    }

    /// `lemma_judged_counted` for the marks.
    pub(super) proof fn lemma_marked_counted(o: Connection, s: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
        requires
            s.rxq() == o.rxq(),
            s.phase_spec() == o.phase_spec(),
            s.pns_keyed(o),
            s.paths.has(path) == o.paths.has(path),
            s.paths.active_spec() == o.paths.active_spec(),
            gate_kept(o.view_spec(), s.view_spec(), path, len),
            gate_reads(o.view_spec(), s.view_spec(), path),
            no_room(s.view_spec(), path) == no_room(o.view_spec(), path),
            s.live_i == o.live_i,
            s.live_h == o.live_h,
            s.complete == o.complete,
            s.odcid_spec() == o.odcid_spec(),
            conn_marked(s.view_spec(), c.view_spec(), path, len, ps, err, took),
            s.ids == o.ids,
            s.out_log() == o.out_log(),
        ensures
            conn_marked(o.view_spec(), c.view_spec(), path, len, ps, err, took),
    {
        reveal(conn_marked);
        super::bridge::lemma_bridge_out_log();
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_pns_keyed();
        super::bridge::lemma_bridge_now_spec();
        super::bridge::lemma_bridge_has_path();
        o.lemma_rxq();
        s.lemma_rxq();
        if o.phase_spec() is Open && ps.len() > 0 {
            let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(s.view_spec(), path, len, v0)
                && #[trigger] marks_from(v0, path, len, ps, n, v, c.view_spec(), err, took) && err_new(s.view_spec(), c.view_spec(), len, ps, n, err, took);
            lemma_pns_chain(v0, s.view_spec(), o.view_spec());
            assert(conn_counted(o.view_spec(), path, len, v0));
            assert(err_new(o.view_spec(), c.view_spec(), len, ps, n, err, took)) by {
                super::bridge::lemma_bridge_refused_new();
            }
        }
    }

    /// The count before the packets changes neither what is taken nor what it is judged by.
    pub(super) proof fn lemma_judged_counted(o: Connection, s: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>)
        requires
            s.rxq() == o.rxq(),
            s.phase_spec() == o.phase_spec(),
            s.lc.owed_spec() == o.lc.owed_spec(),
            s.pns_keyed(o),
            s.paths.has(path) == o.paths.has(path),
            s.paths.ids() == o.paths.ids(),
            s.paths.active_spec() == o.paths.active_spec(),
            gate_kept(o.view_spec(), s.view_spec(), path, len),
            gate_reads(o.view_spec(), s.view_spec(), path),
            no_room(s.view_spec(), path) == no_room(o.view_spec(), path),
            conn_frames_judged(s.view_spec(), c.view_spec(), path, len, ps, err),
        ensures
            conn_frames_judged(o.view_spec(), c.view_spec(), path, len, ps, err),
    {
        lemma_pns_chain(c.view_spec(), s.view_spec(), o.view_spec());
        reveal(conn_frames_judged);
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_pns_keyed();
        super::bridge::lemma_bridge_now_spec();
        super::bridge::lemma_bridge_has_path();
        o.lemma_rxq();
        s.lemma_rxq();
        if o.phase_spec() is Open && ps.len() > 0 {
            let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(s.view_spec(), path, len, v0)
                && #[trigger] packets_from(v0, path, len, ps, n, v, c.view_spec(), err);
            lemma_pns_chain(v0, s.view_spec(), o.view_spec());
            assert(conn_counted(o.view_spec(), path, len, v0));
        }
    }
}

} // verus!
