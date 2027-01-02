//! What a client's frames may and must end the connection with, over the whole connection: the packets received
//! (`rx_log`, whose frames are `g`, each with its packet's number space and Destination Connection ID) and the datagrams
//! sent (`log`) only.
//! `frame_must` is a MUST, or a SHOULD this server treats as one; `frame_may` holds every code an RFC allows.
//! `conn_tied` says that a connection judges the next frame as they do: each step keeps it, so it holds of every state
//! a run reaches.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::ack::{ack_contains, ack_range, spec_ack_smallest, SpecAck};
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::acks::{got_tied, lemma_got_new, lemma_got_same};
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::owed::{acks_tied, debts_kept, lemma_acks_dgram, lemma_acks_kept, lemma_acks_new, lemma_acks_told};
#[cfg(verus_keep_ghost)]
use crate::api_spec::refusals::{lemma_rec_dgram, lemma_rec_new, lemma_rec_same, lemma_rec_sent, rec_tied};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold;
#[cfg(verus_keep_ghost)]
use crate::api_spec::p9c::close_carries;
#[cfg(verus_keep_ghost)]
use crate::api_spec::credit::{credit_ok, lemma_credit_close, lemma_credit_new, lemma_credit_open, lemma_credit_same};
#[cfg(verus_keep_ghost)]
use crate::cid_went::{cid_given, log_given, log_marked};
#[cfg(verus_keep_ghost)]
use crate::cid::{ids_in_step, PEER_CID_CAP};
#[allow(unused_imports)]
use crate::codes::*;
#[cfg(verus_keep_ghost)]
use crate::conn::{
    ids_of, conn_cids_ok, conn_close_kept, conn_counted, conn_frames_judged, ended_by, conn_ids_left, conn_ids_sent, conn_judges_kept, error_code_v, conn_no_revival, conn_peer_inv, conn_peer_step, conn_rec_kept, frame_ends, frame_moves, frame_runs, frame_stop, frames_end, frames_run, gate_kept, in_tail, log_pns, marks_from, marks_run,
    packet_runs, packet_settles, packet_stops, packet_taken, sent_frames, packets_from, past_floor, packets_pns, packets_run, plain_frames, pns_built,
    peer_tp_stands, polled_placed, polled_streams, ran_or_ended, rxq_of, RxQ,
};
#[allow(unused_imports)]
use crate::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
#[allow(unused_imports)]
use crate::frame::SpecFrame;
#[allow(unused_imports)]
use crate::lifecycle::Phase;
#[allow(unused_imports)]
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::rfc_cids::*;
#[cfg(verus_keep_ghost)]
use crate::rfc_close::*;
#[cfg(verus_keep_ghost)]
use crate::rfc_crypto::*;
#[cfg(verus_keep_ghost)]
use crate::rfc_given::{ids_given, lemma_given_ran, lemma_given_stop};
#[cfg(verus_keep_ghost)]
use crate::rfc_tokens::{lemma_tokens_dgram, lemma_tokens_kept, lemma_tokens_new, rets_below, tokens_given, tokens_moved};
#[cfg(verus_keep_ghost)]
use crate::streams::{end_counted, ends_counted, frame_held, is_stream_layer_frame};
#[allow(unused_imports)]
use crate::tp::SpecTp;

verus! {

/// What the handshake fixes: the transport parameters we sent, and the client's handshake connection ID.
pub ghost struct Ends {
    pub us: SpecTp,
    pub cs: Seq<u8>,
}

pub open spec fn ends_of(v: SpecConn) -> Ends {
    Ends { us: v.hs.local_tp@, cs: v.hs.ids@.client_scid }
}

/// A frame received, with the kind of its packet and the Destination Connection ID the packet names.
pub ghost struct RxFr {
    pub k: PacketKind,
    pub dcid: Seq<u8>,
    pub f: SpecFrame,
}

/// The frames `fs` of a packet of kind `k` sent to `dcid`.
pub open spec fn rx_frames(k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>) -> Seq<RxFr> {
    Seq::new(fs.len(), |i: int| RxFr { k, dcid, f: fs[i] })
}

pub open spec fn pkt_frames(x: RxPkt) -> Seq<RxFr> {
    rx_frames(x.p.kind, x.p.dcid, x.p.frames)
}

/// The packet, with its first `n` frames only.
pub open spec fn pkt_cut(x: RxPkt, n: int) -> RxPkt {
    RxPkt { p: SpecPlain { frames: x.p.frames.take(n), ..x.p }, ..x }
}

/// The frames of the packets `l`, in order.
pub open spec fn rx_of(l: Seq<RxPkt>) -> Seq<RxFr>
    decreases l.len(),
{
    if l.len() == 0 {
        Seq::empty()
    } else {
        rx_of(l.drop_last()) + pkt_frames(l.last())
    }
}

pub proof fn lemma_rx_cat(a: Seq<RxPkt>, b: Seq<RxPkt>)
    ensures
        rx_of(a + b) == rx_of(a) + rx_of(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(rx_of(a) + Seq::<RxFr>::empty() =~= rx_of(a));
    } else {
        lemma_rx_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(rx_of(a + b) =~= rx_of(a) + rx_of(b));
    }
}

pub open spec fn frames_of(g: Seq<RxFr>) -> Seq<SpecFrame> {
    Seq::new(g.len(), |i: int| g[i].f)
}

/// Every frame sent, in order.
pub open spec fn log_frames(log: Seq<SpecOutDatagram>) -> Seq<SpecFrame>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        log_frames(log.drop_last()) + sent_frames(log.last().packets)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
//# An endpoint SHOULD treat receipt of an acknowledgment for a packet it
//# did not send as a connection error of type PROTOCOL_VIOLATION, if it
//# is able to detect the condition.
/// `a`, received in space `k`, acknowledges a packet not sent.
pub open spec fn acks_unsent(log: Seq<SpecOutDatagram>, k: PacketKind, a: SpecAck) -> bool {
    exists|pn: u64| #[trigger] ack_contains(a, pn) && !log_pns(log, k).contains(pn)
}

/// Received after `g`, when `log` had been sent, `x` must end the connection, `c` a code for it.
pub open spec fn frame_must(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, x: RxFr, c: u64) -> bool {
    match x.f {
        SpecFrame::Ack(a) => c == PROTOCOL_VIOLATION && acks_unsent(log, x.k, a),
        SpecFrame::NewConnectionId { .. } => new_cid_must(p.cs, p.us.active_connection_id_limit, frames_of(g), x.f, c),
        SpecFrame::RetireConnectionId(seq) => retire_must(log_frames(log), seq, c),
        _ => is_stream_layer_frame(x.f) && stream_must(p.us, frames_of(g), log_frames(log), x.f, c),
    }
}

/// The same, `c` any code an RFC allows for it.
pub open spec fn frame_may(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, x: RxFr, c: u64) -> bool {
    match x.f {
        SpecFrame::Ack(a) => c == PROTOCOL_VIOLATION && acks_unsent(log, x.k, a),
        SpecFrame::NewConnectionId { .. } => {
            &&& new_cid_may(p.cs, p.us.active_connection_id_limit, frames_of(g), x.f, c)
            &&& p.us.active_connection_id_limit <= PEER_CID_CAP
            &&& rets_told(log_frames(log), frames_of(g))
        },
        SpecFrame::RetireConnectionId(seq) => retire_may(p.us.initial_source_connection_id, log_frames(log), x.dcid, seq, c),
        SpecFrame::Crypto { .. } => crypto_may(g, x, c),
        _ => is_stream_layer_frame(x.f) && stream_may(p.us, frames_of(g), log_frames(log), x.f, c),
    }
}

/// None of the frames `g2` has past `g` must end the connection.
pub open spec fn none_must(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, g2: Seq<RxFr>) -> bool {
    &&& g.len() <= g2.len() && g2.take(g.len() as int) == g
    &&& forall|i: int, c: u64| g.len() <= i < g2.len() ==> !#[trigger] frame_must(p, g2.take(i), log, g2[i], c)
}

// ---- The tie ----

pub open spec fn no_stream_frame(s: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> !is_stream_layer_frame(#[trigger] s[i])
}

/// `q` judges a frame by what `g` and `log` say: the packets sent, numbered from 0 with no gap; and the streams, once
/// the client's transport parameters made them.
#[verifier::opaque]
pub open spec fn q_tied(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, q: RxQ) -> bool {
    &&& forall|k: PacketKind| pns_built(#[trigger] log_pns(log, k), 0, q.next_pn(k))
    &&& match q.streams {
        Some(t) => streams_tied(p.us, frames_of(g), log_frames(log), t),
        None => no_stream_frame(frames_of(g)) && no_stream_frame(log_frames(log)),
    }
    &&& cids_tied(p, frames_of(g), log_frames(log), q)
    &&& levels_tied(g, q)
    // RFC 9000 §10.3.1: an ID that a datagram went under is marked so (cid_went.rs), and every one is the client's.
    &&& log_marked(log, q.peer_cids)
    &&& log_given(log, q.peer_cids.received_cids())
}

/// The CRYPTO stream of each level not discarded.
pub open spec fn levels_tied(g: Seq<RxFr>, q: RxQ) -> bool {
    forall|k: PacketKind| q.opens(k) ==> crypto_tied(g, k, #[trigger] q.crx(k))
}

/// A step that receives no CRYPTO frame: TLS may have read, and a level may be discarded, for good.
pub open spec fn levels_kept(q: RxQ, q2: RxQ) -> bool {
    forall|k: PacketKind| q2.opens(k) ==> q.opens(k) && #[trigger] q2.crx(k).wf() && q2.crx(k).inserted_frames() == q.crx(k).inserted_frames()
}

proof fn lemma_levels_kept(g: Seq<RxFr>, q: RxQ, q2: RxQ)
    requires
        levels_tied(g, q),
        levels_kept(q, q2),
    ensures
        levels_tied(g, q2),
{
    assert forall|k: PacketKind| q2.opens(k) implies crypto_tied(g, k, #[trigger] q2.crx(k)) by {
        assert(q2.crx(k).wf());
        assert(crypto_tied(g, k, q.crx(k)));
        lemma_crypto_kept(g, k, q.crx(k), q2.crx(k));
    }
}

/// Each level of a new connection.
pub open spec fn levels_fresh(q: RxQ) -> bool {
    forall|k: PacketKind| #[trigger] q.crx(k).wf() && q.crx(k).inserted_frames().len() == 0
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# When an endpoint issues a connection ID, it MUST accept packets that
//# carry this connection ID for the duration of the connection or until
//# its peer invalidates the connection ID via a RETIRE_CONNECTION_ID
//# frame (Section 19.16).
/// Each ID of ours in use no longer was retired by one of the frames `a`, and none that they retired is in use.
#[verifier::opaque]
pub open spec fn ids_gone(a: Seq<SpecFrame>, l: crate::cid::LocalCids) -> bool {
    &&& forall|s: u64| #[trigger] crate::cid::id_ended(l, s) ==> a.contains(SpecFrame::RetireConnectionId(s))
    // and each that one of them named is
    &&& forall|s: u64| #[trigger] a.contains(SpecFrame::RetireConnectionId(s)) ==> crate::cid::id_ended(l, s)
}

proof fn lemma_gone_stay(a: Seq<SpecFrame>, l: crate::cid::LocalCids, l2: crate::cid::LocalCids)
    requires
        ids_gone(a, l),
        crate::cid::ids_stay(l, l2),
    ensures
        ids_gone(a, l2),
{
    reveal(ids_gone);
    reveal(crate::cid::ids_stay);
}

/// One more frame received.
proof fn lemma_gone_frame(a: Seq<SpecFrame>, l: crate::cid::LocalCids, f: SpecFrame, l2: crate::cid::LocalCids)
    requires
        ids_gone(a, l),
        f matches SpecFrame::RetireConnectionId(x) ==> crate::conn::local_retires(l, x, l2),
        !(f is RetireConnectionId) ==> l2 == l,
    ensures
        ids_gone(a.push(f), l2),
{
    reveal(ids_gone);
    let b = a.push(f);
    assert(b[a.len() as int] == f);
    assert forall|s: u64| #[trigger] b.contains(SpecFrame::RetireConnectionId(s)) implies crate::cid::id_ended(l2, s) by {
        let i = choose|i: int| 0 <= i < b.len() && b[i] == SpecFrame::RetireConnectionId(s);
        if i < a.len() {
            assert(a[i] == b[i]);
            assert(a.contains(SpecFrame::RetireConnectionId(s)));
        }
    }
    assert forall|s: u64| #[trigger] crate::cid::id_ended(l2, s) implies b.contains(SpecFrame::RetireConnectionId(s)) by {
        if crate::cid::id_ended(l, s) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == SpecFrame::RetireConnectionId(s);
            assert(b[i] == a[i]);
        }
    }
}

/// Both sides' connection IDs, by the frames received (`a`) and sent (`s`).
pub open spec fn cids_tied(p: Ends, a: Seq<SpecFrame>, s: Seq<SpecFrame>, q: RxQ) -> bool {
    &&& q.cid_limit == p.us.active_connection_id_limit <= PEER_CID_CAP
    &&& peer_tied(p.cs, q.cid_limit, a, q.peer_cids)
    &&& local_tied(p.us.initial_source_connection_id, s, q.local_cids)
    &&& ids_gone(a, q.local_cids)
    &&& rets_tied(s, q.peer_cids)
}

/// They stand over a step that receives and sends no connection ID frame.
proof fn lemma_cids_kept(p: Ends, a: Seq<SpecFrame>, s: Seq<SpecFrame>, old: SpecConn, new: SpecConn)
    requires
        cids_tied(p, a, s, rxq_of(old)),
        conn_cids_ok(old),
        conn_cids_ok(new),
        conn_ids_left(old, new),
        ends_of(new) == ends_of(old),
    ensures
        cids_tied(p, a, s, rxq_of(new)),
{
    lemma_peer_kept(p.cs, rxq_of(old).cid_limit, a, old.cids.peer_cids, new.cids.peer_cids);
    lemma_local_kept(p.us.initial_source_connection_id, s, old.cids.local_cids, new.cids.local_cids);
    lemma_gone_stay(a, old.cids.local_cids, new.cids.local_cids);
    lemma_rets_held(s, old.cids.peer_cids, new.cids.peer_cids);
}

/// The records of a new connection.
pub open spec fn conn_cids_fresh(v: SpecConn) -> bool {
    let (l, q) = (v.cids.local_cids, v.cids.peer_cids);
    &&& conn_cids_ok(v)
    &&& l.sent_spec().len() == 0
    &&& forall|s: u64| !#[trigger] crate::cid::id_ended(l, s)
    &&& ends_of(v).us.initial_source_connection_id == Some(l.issued()[0])
    &&& q.entries().len() <= ends_of(v).us.active_connection_id_limit <= PEER_CID_CAP
    &&& q.zero_len_spec() == (ends_of(v).cs.len() == 0)
    &&& q.largest_rpt_spec() == 0
    &&& none_evicted(q)
    &&& q.received_cids() == Map::<u64, (Seq<u8>, Option<[u8; 16]>)>::empty().insert(0u64, (ends_of(v).cs, None))
}

proof fn lemma_levels_fresh(v: SpecConn)
    requires
        levels_fresh(rxq_of(v)),
        v.rx_log.len() == 0,
    ensures
        levels_tied(rx_of(v.rx_log), rxq_of(v)),
{
    let q = rxq_of(v);
    assert(rx_of(v.rx_log) =~= Seq::<RxFr>::empty());
    assert forall|k: PacketKind| q.opens(k) implies crypto_tied(rx_of(v.rx_log), k, #[trigger] q.crx(k)) by {
        assert(q.crx(k).wf());
        lemma_crypto_new(k, q.crx(k));
    }
}

proof fn lemma_cids_fresh(v: SpecConn)
    requires
        conn_cids_fresh(v),
        v.out_log.len() == 0,
        v.rx_log.len() == 0,
    ensures
        cids_tied(ends_of(v), frames_of(rx_of(v.rx_log)), log_frames(v.out_log), rxq_of(v)),
{
    assert(frames_of(rx_of(v.rx_log)) =~= Seq::<SpecFrame>::empty());
    lemma_peer_new(ends_of(v).cs, rxq_of(v).cid_limit, v.cids.peer_cids);
    lemma_rets_new(log_frames(v.out_log), v.cids.peer_cids);
    lemma_local_new(ends_of(v).us.initial_source_connection_id, v.cids.local_cids);
    reveal(ids_gone);
}

/// What was received was judged as the RFCs say (`conn_lawful`), and while the connection is open the next frame will be
/// (`q_tied`). The NEW_CONNECTION_ID frames sent are those our connection IDs' record has, open or not (`ids_logged`), and
/// every datagram was within the client's credit when it was sent (`credit_ok`). The packets it may acknowledge are packets of the
/// log (`got_tied`), each that asks for an acknowledgment had one or is owed it (`acks_tied`), and the numbers it refuses are refused for
/// what the two logs say (`rec_tied`). The client gave every token it has, open or not (`tokens_given`).
pub open spec fn conn_tied(v: SpecConn) -> bool {
    &&& conn_cids_ok(v)
    &&& ids_logged(v)
    &&& conn_lawful(v)
    &&& credit_ok(v)
    &&& tokens_given(v)
    &&& v.v_phase_spec() is Open ==> q_tied(ends_of(v), rx_of(v.rx_log), v.out_log, rxq_of(v))
    &&& v.v_phase_spec() is Open ==> got_tied(v)
    &&& v.v_phase_spec() is Open ==> acks_tied(v)
    &&& v.v_phase_spec() is Open ==> rec_tied(v)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
//# An endpoint sends a NEW_CONNECTION_ID frame (type=0x18) to provide its
//# peer with alternative connection IDs that can be used to break
//# linkability when migrating connections;
/// Each connection ID issued after the handshake's went to the client in a NEW_CONNECTION_ID of a datagram sent, or waits for one
/// (`cids_clear`: then only while none fits). A frame reported lost waits again (`ids_report`).
pub open spec fn new_ids_owed(v: SpecConn) -> bool {
    forall|s: u64| 1 <= s < v.cids.issued_g.len() ==> #[trigger] v.cids.local_cids.pending_spec().contains(s)
        || ids_of(log_frames(v.out_log)).contains((s, v.cids.issued_g[s as int]))
}

/// The client was given the connection ID `c` as number `s`: with our long headers (0), or in a NEW_CONNECTION_ID frame.
pub open spec fn id_given(v: SpecConn, s: u64, c: Seq<u8>) -> bool {
    s == 0 && ends_of(v).us.initial_source_connection_id == Some(c) || ids_of(log_frames(v.out_log)).contains((s, c))
}

/// An ID the client was given, and has not retired, is one the open connection takes packets for (RFC 9000 §5.1.1).
pub proof fn lemma_given_active(v: SpecConn, s: u64, c: Seq<u8>)
    requires
        conn_tied(v),
        v.v_phase_spec() is Open,
        id_given(v, s, c),
        !frames_of(rx_of(v.rx_log)).contains(SpecFrame::RetireConnectionId(s)),
    ensures
        crate::cid::local_has_cid(v.cids.local_cids.active_spec(), c),
{
    reveal(q_tied);
    reveal(ids_gone);
    reveal(local_tied);
    let l = v.cids.local_cids;
    l.lemma_wf();
    if ids_of(log_frames(v.out_log)).contains((s, c)) {
        l.lemma_sent_issued(s, c);
    }
    l.lemma_id_held(s);
}

/// A NEW_CONNECTION_ID numbered `s` is among `g`.
pub open spec fn said_number(g: Seq<SpecFrame>, s: u64) -> bool {
    exists|i: int| 0 <= i < g.len() && (#[trigger] g[i] matches SpecFrame::NewConnectionId { seq, .. } && seq == s)
}

/// A frame of each number in `ids_of(g)` is in `g`.
proof fn lemma_ids_frame(g: Seq<SpecFrame>, s: u64, c: Seq<u8>)
    requires
        ids_of(g).contains((s, c)),
    ensures
        exists|i: int| 0 <= i < g.len() && (#[trigger] g[i] matches SpecFrame::NewConnectionId { seq, .. } && seq == s),
    decreases g.len(),
{
    let d = g.drop_last();
    if g.last() matches SpecFrame::NewConnectionId { seq, .. } && seq == s {
        assert(g[g.len() - 1] == g.last());
    } else {
        assert(ids_of(d).contains((s, c))) by {
            let i = choose|i: int| 0 <= i < ids_of(g).len() && ids_of(g)[i] == (s, c);
            if g.last() is NewConnectionId {
                assert(i < ids_of(d).len());
                assert(ids_of(d)[i] == ids_of(g)[i]);
            }
        }
        lemma_ids_frame(d, s, c);
        let i = choose|i: int| 0 <= i < d.len() && (#[trigger] d[i] matches SpecFrame::NewConnectionId { seq, .. } && seq == s);
        assert(g[i] == d[i]);
    }
}

/// An open connection with no NEW_CONNECTION_ID frame waiting: every number issued went out in one, and none that the client retired is
/// in use (RFC 9000 §5.1.1, §5.1.2).
pub proof fn lemma_ids_said(v: SpecConn)
    requires
        conn_tied(v),
        v.v_phase_spec() is Open,
        v.cids.local_cids.pending_spec().len() == 0,
    ensures
        v.cids.local_cids.wf(),
        v.cids.local_cids.ever_spec().len() == v.cids.local_cids.issued().len(),
        forall|i: int, j: int| 0 <= i < j < v.cids.local_cids.active_spec().len() ==> (#[trigger] v.cids.local_cids.active_spec()[i]).0 < (
        #[trigger] v.cids.local_cids.active_spec()[j]).0,
        forall|s: u64| #[trigger] crate::cid::local_has_seq(v.cids.local_cids.active_spec(), s) ==> !frames_of(rx_of(v.rx_log)).contains(
            SpecFrame::RetireConnectionId(s),
        ),
        forall|s: u64| 1 <= s < v.cids.local_cids.issued().len() ==> #[trigger] said_number(log_frames(v.out_log), s),
{
    reveal(q_tied);
    reveal(ids_gone);
    reveal(local_tied);
    let l = v.cids.local_cids;
    l.lemma_all_sent();
    assert forall|s: u64| 1 <= s < l.issued().len() implies #[trigger] said_number(log_frames(v.out_log), s) by {
        assert(l.sent_spec().contains((s, l.issued()[s as int])));
        lemma_ids_frame(log_frames(v.out_log), s, l.issued()[s as int]);
    }
}

/// The entry in use that has the ID is that number's.
pub proof fn lemma_given_number(v: SpecConn, s: u64, c: Seq<u8>, e: crate::cid::LocalEntry)
    requires
        conn_tied(v),
        v.v_phase_spec() is Open,
        id_given(v, s, c),
        v.cids.local_cids.active_spec().contains(e),
        e.1@ == c,
    ensures
        e.0 == s,
{
    reveal(q_tied);
    reveal(local_tied);
    let l = v.cids.local_cids;
    l.lemma_wf();
    if ids_of(log_frames(v.out_log)).contains((s, c)) {
        l.lemma_sent_issued(s, c);
    }
    l.lemma_active_number(e, s);
}

/// What it refuses: such an ID out of use.
pub proof fn lemma_given_dropped_rejects(v: SpecConn, s: u64, c: Seq<u8>)
    requires
        v.v_phase_spec() is Open,
        id_given(v, s, c),
        !frames_of(rx_of(v.rx_log)).contains(SpecFrame::RetireConnectionId(s)),
        !crate::cid::local_has_cid(v.cids.local_cids.active_spec(), c),
    ensures
        !conn_tied(v),
{
    if conn_tied(v) {
        lemma_given_active(v, s, c);
    }
}

/// Of every state a connection reaches (`conn_tied` is in `conn_inv`).
pub proof fn lemma_new_ids_owed(v: SpecConn)
    requires
        conn_tied(v),
    ensures
        new_ids_owed(v),
{
    reveal(ids_logged);
    v.cids.local_cids.lemma_issued_owed();
}

/// What the invariant refuses: an ID issued and marked as sent that no datagram has given the client.
pub proof fn lemma_new_id_forgotten_rejects(v: SpecConn, s: u64)
    requires
        1 <= s < v.cids.issued_g.len(),
        !v.cids.local_cids.pending_spec().contains(s),
        !ids_of(log_frames(v.out_log)).contains((s, v.cids.issued_g[s as int])),
    ensures
        !conn_tied(v),
{
    if conn_tied(v) {
        lemma_new_ids_owed(v);
    }
}

/// The NEW_CONNECTION_ID frames in the datagrams sent are those our record has, and are numbered as RFC 9000 §5.1.1 has it:
/// each repeats an earlier one or has the next sequence number, whatever was lost, retired or received.
#[verifier::opaque]
pub open spec fn ids_logged(v: SpecConn) -> bool {
    &&& v.cids.local_cids.sent_spec() == ids_of(log_frames(v.out_log))
    &&& ids_in_step(ids_of(log_frames(v.out_log)))
}

/// The walk down an ACK's ranges never goes up.
proof fn lemma_smallest_le(s0: int, r: Seq<(u64, u64)>)
    ensures
        spec_ack_smallest(s0, r) <= s0,
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_smallest_le(s0, r.drop_last());
    }
}

/// No range of an ACK reaches past its Largest Acknowledged.
proof fn lemma_range_le(a: SpecAck, i: int)
    requires
        -1 <= i < a.ranges.len(),
    ensures
        ack_range(a, i).1 <= a.largest,
{
    if i >= 0 {
        lemma_smallest_le(a.largest - a.first_range, a.ranges.take(i));
    }
}

/// With no gap in the numbers sent, an ACK is for a packet not sent iff its Largest Acknowledged is not below the next.
proof fn lemma_acks_unsent(log: Seq<SpecOutDatagram>, k: PacketKind, a: SpecAck, next: u64)
    requires
        pns_built(log_pns(log, k), 0, next),
    ensures
        a.largest >= next ==> acks_unsent(log, k, a),
        acks_unsent(log, k, a) ==> a.largest >= next,
{
    let l = log_pns(log, k);
    if a.largest >= next {
        assert(ack_range(a, -1).1 == a.largest);
        assert(ack_contains(a, a.largest));
        assert(!l.contains(a.largest));
    }
    if acks_unsent(log, k, a) {
        let pn = choose|pn: u64| #[trigger] ack_contains(a, pn) && !l.contains(pn);
        let i = choose|i: int| -1 <= i < a.ranges.len() && (#[trigger] ack_range(a, i)).0 <= pn <= ack_range(a, i).1;
        lemma_range_le(a, i);
        if pn < next {
            assert(l[pn as int] == pn);
        }
    }
}

/// `frame_stop` in a tied state is the RFC's: its code is one `frame_may` allows.
pub proof fn lemma_stop_may(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, q: RxQ, x: RxFr, c: u64)
    requires
        q_tied(p, g, log, q),
        frame_stop(q, x.k, x.dcid, x.f) == Some(c),
        crate::frame::frame_wf(x.f),
        past_floor(q, x.k, x.f),
        q.opens(x.k),
    ensures
        frame_may(p, g, log, x, c),
{
    reveal(q_tied);
    reveal(frame_stop);
    if let SpecFrame::Ack(a) = x.f {
        assert(pns_built(log_pns(log, x.k), 0, q.next_pn(x.k)));
        lemma_acks_unsent(log, x.k, a, q.next_pn(x.k));
    } else if x.f is NewConnectionId {
        lemma_new_cid_may(p.cs, q.cid_limit, frames_of(g), q.peer_cids, x.f, c);
        lemma_rets_told(p.cs, q.cid_limit, frames_of(g), log_frames(log), q.peer_cids);
    } else if let SpecFrame::RetireConnectionId(seq) = x.f {
        lemma_retire_may(p.us.initial_source_connection_id, log_frames(log), q.local_cids, x.dcid, seq, c);
    } else if let SpecFrame::Crypto { offset, data } = x.f {
        assert(crypto_tied(g, x.k, q.crx(x.k)));
        lemma_crypto_may(g, q.crx(x.k), x, offset, data);
    } else {
        lemma_streams_judge(p.us, frames_of(g), log_frames(log), q.streams->0, x.f);
    }
}

/// A frame that ran broke no MUST, and leaves a tied state.
pub proof fn lemma_frame_ran(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, q: RxQ, x: RxFr, q2: RxQ)
    requires
        q.opens(x.k),
        q_tied(p, g, log, q),
        frame_runs(q, x.k, x.dcid, x.f, q2),
    ensures
        q_tied(p, g.push(x), log, q2),
        q2.opens(x.k),
        forall|c: u64| !#[trigger] frame_must(p, g, log, x, c),
{
    reveal(q_tied);
    reveal(frame_stop);
    reveal(frame_moves);
    let (a, s) = (frames_of(g), log_frames(log));
    assert(frames_of(g.push(x)) =~= a.push(x.f));
    assert(forall|k: PacketKind| q2.next_pn(k) == q.next_pn(k));
    if let SpecFrame::Ack(ack) = x.f {
        assert(pns_built(log_pns(log, x.k), 0, q.next_pn(x.k)));
        lemma_acks_unsent(log, x.k, ack, q.next_pn(x.k));
    }
    if is_stream_layer_frame(x.f) {
        let t = q.streams->0;
        lemma_streams_judge(p.us, a, s, t, x.f);
        lemma_tied_frame(p.us, a, s, t, x.f, q2.streams->0);
    } else if let Some(t) = q.streams {
        lemma_tied_other(p.us, a, s, t, x.f);
    }
    if x.f is NewConnectionId {
        assert(q.peer_cids.wf()) by { reveal(peer_tied); }
        crate::cid_went::lemma_marked_ran(log, q.peer_cids, q.cid_limit, x.f->NewConnectionId_seq, x.f->retire_prior_to, x.f->NewConnectionId_cid, x.f->reset_token, q2.peer_cids);
        lemma_new_cid_ran(p.cs, q.cid_limit, a, q.peer_cids, x.f, q2.peer_cids);
        lemma_rets_ran(s, q.peer_cids, q.cid_limit, x.f->NewConnectionId_seq, x.f->retire_prior_to, x.f->NewConnectionId_cid, x.f->reset_token, q2.peer_cids);
    } else {
        lemma_peer_other(p.cs, q.cid_limit, a, q.peer_cids, x.f);
        if x.f is PathResponse {
            lemma_peer_kept(p.cs, q.cid_limit, a.push(x.f), q.peer_cids, q2.peer_cids);
            lemma_rets_held(s, q.peer_cids, q2.peer_cids);
            crate::cid_went::lemma_marked_kept(log, q.peer_cids, q2.peer_cids);
        }
    }
    lemma_gone_frame(a, q.local_cids, x.f, q2.local_cids);
    if let SpecFrame::RetireConnectionId(seq) = x.f {
        lemma_retire_ran(p.us.initial_source_connection_id, s, q.local_cids, x.dcid, seq);
        lemma_local_kept(p.us.initial_source_connection_id, s, q.local_cids, q2.local_cids);
    }
    assert forall|k: PacketKind| q2.opens(k) implies crypto_tied(g.push(x), k, #[trigger] q2.crx(k)) by {
        assert(crypto_tied(g, k, q.crx(k)));
        if x.f is Crypto && k == x.k {
            lemma_crypto_ran(g, q.crx(k), x, x.f->Crypto_offset, x.f->Crypto_data, q2.crx(k));
        } else {
            lemma_crypto_other(g, k, q.crx(k), x);
        }
    }
}

/// `none_must` of one more frame.
proof fn lemma_none_next(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, m: Seq<RxFr>, x: RxFr)
    requires
        none_must(p, g, log, m),
        forall|c: u64| !#[trigger] frame_must(p, m, log, x, c),
    ensures
        none_must(p, g, log, m.push(x)),
{
    let g2 = m.push(x);
    assert(g2.take(g.len() as int) =~= m.take(g.len() as int));
    assert forall|i: int, c: u64| g.len() <= i < g2.len() implies !#[trigger] frame_must(p, g2.take(i), log, g2[i], c) by {
        if i < m.len() {
            assert(g2.take(i) =~= m.take(i));
            assert(!frame_must(p, m.take(i), log, m[i], c));
        } else {
            assert(g2.take(i) =~= m);
        }
    }
}

pub proof fn lemma_none_refl(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>)
    ensures
        none_must(p, g, log, g),
{
    assert(g.take(g.len() as int) =~= g);
}

pub proof fn lemma_none_trans(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, m: Seq<RxFr>, g2: Seq<RxFr>)
    requires
        none_must(p, g, log, m),
        none_must(p, m, log, g2),
    ensures
        none_must(p, g, log, g2),
{
    assert(g2.take(g.len() as int) =~= g2.take(m.len() as int).take(g.len() as int));
    assert forall|i: int, c: u64| g.len() <= i < g2.len() implies !#[trigger] frame_must(p, g2.take(i), log, g2[i], c) by {
        if i < m.len() {
            assert(g2.take(i) =~= g2.take(m.len() as int).take(i));
            assert(g2.take(m.len() as int)[i] == g2[i]);
            assert(!frame_must(p, m.take(i), log, m[i], c));
        }
    }
}

/// The frames of a packet that all ran.
pub proof fn lemma_frames_ran(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, q2: RxQ)
    requires
        q.opens(k),
        q_tied(p, g, log, q),
        frames_run(q, k, dcid, fs, q2),
    ensures
        q_tied(p, g + rx_frames(k, dcid, fs), log, q2),
        q2.opens(k),
        none_must(p, g, log, g + rx_frames(k, dcid, fs)),
    decreases fs.len(),
{
    reveal(frames_run);
    if fs.len() == 0 {
        assert(g + rx_frames(k, dcid, fs) =~= g);
        lemma_none_refl(p, g, log);
    } else {
        let m = choose|m: RxQ| frames_run(q, k, dcid, fs.drop_last(), m) && #[trigger] frame_runs(m, k, dcid, fs.last(), q2);
        lemma_frames_ran(p, g, log, q, k, dcid, fs.drop_last(), m);
        let gm = g + rx_frames(k, dcid, fs.drop_last());
        let x = RxFr { k, dcid, f: fs.last() };
        lemma_frame_ran(p, gm, log, m, x, q2);
        lemma_none_next(p, g, log, gm, x);
        assert(g + rx_frames(k, dcid, fs) =~= gm.push(x));
    }
}

/// `packets_run`, with the packets `add` it processed: those it did not drop.
#[verifier::opaque]
pub open spec fn packets_got(v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn, add: Seq<RxPkt>) -> bool
    decreases ps.len(),
{
    if ps.len() == 0 {
        v2 == v && add.len() == 0
    } else {
        exists|m: SpecConn, a: Seq<RxPkt>|
            packets_got(v, path, len, now, sent, first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, now, sent, first, ps.last(), v2, a, add)
    }
}

/// `packet_runs`, taking the packets processed from `a` to `add`.
pub open spec fn packet_got(m: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, p: SpecPlain, v2: SpecConn, a: Seq<RxPkt>, add: Seq<RxPkt>) -> bool {
    &&& packet_runs(m, path, len, first, p, v2)
    &&& add == if packet_taken(m, path, len, first, p) { a.push(RxPkt { path, now, sent, p }) } else { a }
}

/// A packet of a level discarded is dropped.
proof fn lemma_taken_opens(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain)
    requires
        packet_taken(v, path, len, first, p),
    ensures
        rxq_of(v).opens(p.kind),
{
    unfold::lemma_unfold_v_gate_spec(v, path, len, p);
}

/// Every packet taken is logged with the count of the datagrams sent before.
proof fn lemma_got_sent(v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn, add: Seq<RxPkt>)
    requires
        packets_got(v, path, len, now, sent, first, ps, v2, add),
    ensures
        forall|i: int| 0 <= i < add.len() ==> (#[trigger] add[i]).sent == sent,
    decreases ps.len(),
{
    reveal(packets_got);
    if ps.len() > 0 {
        let (m, a) = choose|m: SpecConn, a: Seq<RxPkt>|
            packets_got(v, path, len, now, sent, first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, now, sent, first, ps.last(), v2, a, add);
        lemma_got_sent(v, path, len, now, sent, first, ps.drop_last(), m, a);
    }
}

/// What a datagram brought was received when all that `old` had sent was sent, and moved the idle timer.
pub proof fn lemma_logged_between(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>)
    requires
        conn_rx_logged(old, new, path, len, now, ps, err),
        new.out_log == old.out_log,
        new.v_now_spec() == rx_time(old, now),
        exists|took: Seq<bool>| #[trigger] new.v_dgram_in(old, ps, took, err) && (new.v_phase_spec() is Open ==> new.v_dgram_took(old, path, ps, took))
            && conn_took_logged(old, new, path, len, now, ps, err, took),
    ensures
        crate::conn::rx_between(old, new),
        crate::conn::idle_went(old, new),
        new.v_phase_spec() is Open ==> rx_timed(old, new, rx_time(old, now)),
{
    let took = choose|took: Seq<bool>| #[trigger] new.v_dgram_in(old, ps, took, err) && (new.v_phase_spec() is Open ==> new.v_dgram_took(old, path, ps, took))
        && conn_took_logged(old, new, path, len, now, ps, err, took);
    lemma_dgram_idle(old, new, path, len, now, ps, err, took);
    reveal(conn_rx_logged);
    if old.v_phase_spec() is Open && ps.len() > 0 {
        let (v0, n, v, a) = choose|v0: SpecConn, n: int, v: SpecConn, a: Seq<RxPkt>| #[trigger] rx_logged_by(old, new, path, len, now, ps, err, v0, n, v, a);
        lemma_got_sent(v0, path, len, rx_time(old, now), old.out_log.len(), ps[0].dcid, ps.take(n), v, a);
        let x = a.push(RxPkt { path, now: rx_time(old, now), sent: old.out_log.len(), p: ps[n] });
        assert(forall|i: int| 0 <= i < x.len() ==> (#[trigger] x[i]).sent == old.out_log.len());
    }
}

/// None of the packets' frames broke a MUST, and the state after them is tied.
proof fn lemma_packets_ran(p: Ends, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn, add: Seq<RxPkt>)
    requires
        q_tied(p, rx_of(l), log, rxq_of(v)),
        packets_got(v, path, len, now, sent, first, ps, v2, add),
    ensures
        q_tied(p, rx_of(l + add), log, rxq_of(v2)),
        none_must(p, rx_of(l), log, rx_of(l + add)),
        forall|i: int| 0 <= i < add.len() ==> (#[trigger] add[i]).sent == sent,
    decreases ps.len(),
{
    reveal(packets_got);
    if ps.len() == 0 {
        assert(l + add =~= l);
        lemma_none_refl(p, rx_of(l), log);
    } else {
        let y = ps.last();
        let (m, a) = choose|m: SpecConn, a: Seq<RxPkt>|
            packets_got(v, path, len, now, sent, first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, now, sent, first, y, v2, a, add);
        lemma_packets_ran(p, l, log, v, path, len, now, sent, first, ps.drop_last(), m, a);
        reveal(packet_runs);
        if packet_taken(m, path, len, first, y) {
            let q = choose|q: RxQ| #[trigger] frames_run(rxq_of(m), y.kind, y.dcid, y.frames, q) && packet_settles(y.kind, q, rxq_of(v2));
            let g = rx_of(l + a);
            lemma_taken_opens(m, path, len, first, y);
            lemma_frames_ran(p, g, log, rxq_of(m), y.kind, y.dcid, y.frames, q);
            assert((l + add).drop_last() =~= l + a);
            assert(rx_of(l + add) == g + pkt_frames(RxPkt { path, now, sent, p: y }));
            assert(q_tied(p, rx_of(l + add), log, rxq_of(v2))) by {
                reveal(q_tied);
                let q2 = rxq_of(v2);
                lemma_peer_kept(p.cs, q.cid_limit, frames_of(rx_of(l + add)), q.peer_cids, q2.peer_cids);
                lemma_rets_held(log_frames(log), q.peer_cids, q2.peer_cids);
                crate::cid_went::lemma_marked_kept(log, q.peer_cids, q2.peer_cids);
                assert forall|k: PacketKind| q2.opens(k) implies crypto_tied(rx_of(l + add), k, #[trigger] q2.crx(k)) by {
                    assert(crypto_tied(rx_of(l + add), k, q.crx(k)));
                }
            }
            lemma_none_trans(p, rx_of(l), log, g, rx_of(l + add));
        }
    }
}

// ---- The invariant: every frame received was judged as the RFCs say ----

/// None of the frames of the packets `l` broke a MUST, each judged by the frames before it and what had been sent, nor was one the peer's
/// CONNECTION_CLOSE.
pub open spec fn all_judged(p: Ends, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>) -> bool {
    &&& forall|i: int| 0 <= i < l.len() ==> pkt_judged(p, #[trigger] l.take(i), log, l[i])
    &&& none_closes(l)
}

/// No CONNECTION_CLOSE among the first `n` frames of `fs`.
pub open spec fn unclosed(fs: Seq<SpecFrame>, n: int) -> bool {
    forall|i: int| 0 <= i < n && i < fs.len() ==> !(#[trigger] fs[i] is ConnectionClose)
}

pub open spec fn pkt_judged(p: Ends, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, x: RxPkt) -> bool {
    x.sent <= log.len() && none_must(p, rx_of(l), log.take(x.sent as int), rx_of(l) + pkt_frames(x))
}

/// Over the packets received and the datagrams sent: `end` is the frame of the last packet that ended the connection, if
/// a frame did, and the code recorded is one for it, with no reason text (no code: the connection closed silently). No
/// frame before it, and none at all if `end` is `None`, broke a MUST. The peer's CONNECTION_CLOSE came with that packet or not at all;
/// and if we have a close of our own to send, behind the frame that broke the rule (RFC 9000 §10.2.2: else we send nothing).
pub open spec fn lawful_at(v: SpecConn, end: Option<int>) -> bool {
    let (p, l, log) = (ends_of(v), v.rx_log, v.out_log);
    match end {
        None => all_judged(p, l, log),
        Some(j) => {
            let (l0, x) = (l.drop_last(), l.last());
            &&& !(v.v_phase_spec() is Open)
            &&& l.len() > 0 && 0 <= j < x.p.frames.len() && x.sent <= log.len()
            &&& all_judged(p, l0, log)
            &&& match v.v_close_spec() {
                Some((app, c, why)) => !app && why == Seq::<u8>::empty() && unclosed(x.p.frames, j + 1) && rx_judged(p, rx_of(l0), log.take(x.sent as int), pkt_frames(pkt_cut(x, j + 1)), Some(c)),
                None => rx_judged(p, rx_of(l0), log.take(x.sent as int), pkt_frames(pkt_cut(x, j + 1)), None),
            }
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-11
//# An endpoint that detects an error SHOULD signal the existence of that
//# error to its peer.
/// D1 and D2 (docs/master-theorem.md) for frames, of every state a connection reaches: a frame that breaks a MUST was the last
/// one processed, and ended the connection with a code an RFC gives for it.
#[verifier::opaque]
pub open spec fn conn_lawful(v: SpecConn) -> bool {
    &&& exists|end: Option<int>| #[trigger] lawful_at(v, end)
    &&& v.v_phase_spec() is Open ==> none_closes(v.rx_log)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.2
//# An endpoint that receives a
//# CONNECTION_CLOSE frame MAY send a single packet containing a
//# CONNECTION_CLOSE frame before entering the draining state
/// None of the packets processed has the peer's CONNECTION_CLOSE: so of every connection that is open.
pub open spec fn none_closes(l: Seq<RxPkt>) -> bool {
    forall|i: int| 0 <= i < l.len() ==> !#[trigger] pkt_closes(l[i])
}

/// `conn_lawful` says so.
pub proof fn lemma_open_unclosed(v: SpecConn)
    requires
        conn_lawful(v),
        v.v_phase_spec() is Open,
    ensures
        none_closes(v.rx_log),
{
    reveal(conn_lawful);
}

pub proof fn lemma_judged_longer(p: Ends, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, log2: Seq<SpecOutDatagram>)
    requires
        all_judged(p, l, log),
        log.len() <= log2.len() && log2.take(log.len() as int) == log,
    ensures
        all_judged(p, l, log2),
{
    assert forall|i: int| 0 <= i < l.len() implies pkt_judged(p, #[trigger] l.take(i), log2, l[i]) by {
        assert(pkt_judged(p, l.take(i), log, l[i]));
        assert(log2.take(l[i].sent as int) =~= log.take(l[i].sent as int));
    }
}

/// A step that receives no packet, and keeps the close of a connection that had ended.
pub proof fn lemma_lawful_kept(old: SpecConn, new: SpecConn)
    requires
        conn_lawful(old),
        conn_close_kept(old, new),
        new.rx_log == old.rx_log,
        old.out_log.len() <= new.out_log.len() && new.out_log.take(old.out_log.len() as int) == old.out_log,
        ends_of(new) == ends_of(old),
    ensures
        conn_lawful(new),
{
    reveal(conn_lawful);
    let end = choose|end: Option<int>| #[trigger] lawful_at(old, end);
    let (p, l) = (ends_of(old), old.rx_log);
    match end {
        None => lemma_judged_longer(p, l, old.out_log, new.out_log),
        Some(_) => {
            lemma_judged_longer(p, l.drop_last(), old.out_log, new.out_log);
            let n = l.last().sent as int;
            assert(new.out_log.take(n) =~= old.out_log.take(n));
        },
    }
    assert(lawful_at(new, end));
}

/// `lemma_lawful_kept` of a step that sends nothing.
pub proof fn lemma_lawful_same(old: SpecConn, new: SpecConn)
    requires
        conn_lawful(old),
        conn_close_kept(old, new),
        new.rx_log == old.rx_log,
        new.out_log == old.out_log,
        ends_of(new) == ends_of(old),
    ensures
        conn_lawful(new),
{
    assert(new.out_log.take(old.out_log.len() as int) =~= old.out_log);
    lemma_lawful_kept(old, new);
}

/// While the connection is open no frame has ended it.
pub proof fn lemma_lawful_open(v: SpecConn)
    requires
        conn_lawful(v),
        v.v_phase_spec() is Open,
    ensures
        all_judged(ends_of(v), v.rx_log, v.out_log),
{
    reveal(conn_lawful);
}

pub proof fn lemma_lawful_new(v: SpecConn)
    requires
        v.rx_log.len() == 0,
    ensures
        conn_lawful(v),
{
    reveal(conn_lawful);
    assert(lawful_at(v, None));
}

/// The packets `l0 + a`, `a` received when all of `log` had been sent.
proof fn lemma_judged_more(p: Ends, l0: Seq<RxPkt>, a: Seq<RxPkt>, log: Seq<SpecOutDatagram>)
    requires
        all_judged(p, l0, log),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).sent == log.len(),
        none_must(p, rx_of(l0), log, rx_of(l0 + a)),
        none_closes(a),
    ensures
        all_judged(p, l0 + a, log),
    decreases a.len(),
{
    let l = l0 + a;
    assert(log.take(log.len() as int) =~= log);
    if a.len() == 0 {
        assert(l =~= l0);
    } else {
        let (b, x) = (a.drop_last(), a.last());
        lemma_rx_cat(l0, b);
        assert(l.drop_last() =~= l0 + b);
        assert(l.last() == x);
        let (g0, g1, g2) = (rx_of(l0), rx_of(l0 + b), rx_of(l));
        assert(g2 == g1 + pkt_frames(x));
        assert(g2.take(g1.len() as int) =~= g1);
        lemma_none_split(p, g0, log, g1, g2);
        assert forall|i: int| 0 <= i < b.len() implies (#[trigger] b[i]).sent == log.len() by {
            assert(b[i] == a[i]);
        }
        lemma_judged_more(p, l0, b, log);
        assert(a[a.len() - 1].sent == log.len());
        assert forall|i: int| 0 <= i < l.len() implies pkt_judged(p, #[trigger] l.take(i), log, l[i]) by {
            if i < l.len() - 1 {
                assert(l.take(i) =~= (l0 + b).take(i));
                assert(l[i] == (l0 + b)[i]);
                assert(pkt_judged(p, (l0 + b).take(i), log, (l0 + b)[i]));
            } else {
                assert(l.take(i) =~= l0 + b);
            }
        }
    }
}

/// `none_must` from `g0` to `g2`, cut at `g1`.
proof fn lemma_none_split(p: Ends, g0: Seq<RxFr>, log: Seq<SpecOutDatagram>, g1: Seq<RxFr>, g2: Seq<RxFr>)
    requires
        none_must(p, g0, log, g2),
        g0.len() <= g1.len() <= g2.len(),
        g2.take(g1.len() as int) == g1,
    ensures
        none_must(p, g0, log, g1),
        none_must(p, g1, log, g2),
{
    assert(g1.take(g0.len() as int) =~= g2.take(g0.len() as int));
    assert forall|i: int, c: u64| g0.len() <= i < g1.len() implies !#[trigger] frame_must(p, g1.take(i), log, g1[i], c) by {
        assert(g1.take(i) =~= g2.take(i));
        assert(!frame_must(p, g2.take(i), log, g2[i], c));
    }
}

// ---- How each step of a connection keeps it ----

/// Received after `g` when `log` had been sent, none of the frames `add` broke a MUST; but if one closed the connection
/// (`end`, the code) it is the last, and the code is one for it.
pub open spec fn rx_judged(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, add: Seq<RxFr>, end: Option<u64>) -> bool {
    match end {
        None => none_must(p, g, log, g + add),
        Some(c) => add.len() > 0 && none_must(p, g, log, g + add.drop_last()) && frame_may(p, g + add.drop_last(), log, add.last(), c),
    }
}

/// `on_datagram`'s clause on what it processed: `rx_log` grows by exactly the packets it did not drop (`packets_from`),
/// the last of them the one that ended the connection, if one did.
#[verifier::opaque]
pub open spec fn conn_rx_logged(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>) -> bool {
    if old.v_phase_spec() is Open && ps.len() > 0 {
        exists|v0: SpecConn, n: int, v: SpecConn, a: Seq<RxPkt>| #[trigger] rx_logged_by(old, new, path, len, now, ps, err, v0, n, v, a)
    } else {
        new.rx_log == old.rx_log
    }
}

/// The connection's clock (RFC 9000 §13.2.5 counts an ACK's delay on it) as a datagram that came at `now` is processed.
pub open spec fn rx_time(old: SpecConn, now: u64) -> u64 {
    crate::api_spec::ld_run::clamped(now, old.v_now_spec())
}

pub open spec fn rx_logged_by(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, v0: SpecConn, n: int, v: SpecConn, a: Seq<RxPkt>) -> bool {
    &&& conn_counted(old, path, len, v0)
    &&& packets_from(v0, path, len, ps, n, v, new, err)
    &&& packets_got(v0, path, len, rx_time(old, now), old.out_log.len(), ps[0].dcid, ps.take(n), v, a)
    &&& new.rx_log == old.rx_log + if n < ps.len() && !(new.v_phase_spec() is Open) { a.push(RxPkt { path, now: rx_time(old, now), sent: old.out_log.len(), p: ps[n] }) } else { a }
}

/// The peer closed with this packet: it has a CONNECTION_CLOSE frame.
pub open spec fn pkt_closes(x: RxPkt) -> bool {
    exists|i: int| 0 <= i < x.p.frames.len() && (#[trigger] x.p.frames[i]) is ConnectionClose
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.2
//# The draining state is entered once an endpoint receives a
//# CONNECTION_CLOSE frame, which indicates that its peer is closing or
//# draining.
/// `on_datagram`'s clause on the end of a connection: it processes a packet only of an open one, none after a packet with
/// the peer's CONNECTION_CLOSE, and that packet leaves the connection open no more. A connection that had ended keeps
/// the close it had. So over a run no packet is processed after the one that ended the connection, and no close is made
/// for one. (That each packet processed is in the log is `conn_rx_logged`.)
#[verifier::opaque]
pub open spec fn conn_ends_last(old: SpecConn, new: SpecConn) -> bool {
    let (l0, l1) = (old.rx_log, new.rx_log);
    &&& !(old.v_phase_spec() is Open) ==> l1 == l0 && !(new.v_phase_spec() is Open) && conn_close_kept(old, new)
    &&& l0.len() <= l1.len() && l1.take(l0.len() as int) == l0
    &&& forall|i: int| l0.len() <= i < l1.len() && #[trigger] pkt_closes(l1[i]) ==> i == l1.len() - 1 && !(new.v_phase_spec() is Open)
    // RFC 9000 §5.1.2: it is left with no ID to send with only by a packet that retires and repeats.
    &&& old.v_phase_spec() is Open && new.v_phase_spec() is Closed ==> pkt_retires_again(old.hs.ids@.client_scid, l1)
}

/// The peer's CONNECTION_CLOSE is no frame that leaves the connection running.
proof fn lemma_run_unclosed(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, q2: RxQ, i: int)
    requires
        frames_run(q, k, dcid, fs, q2),
        0 <= i < fs.len(),
    ensures
        !(fs[i] is ConnectionClose),
    decreases fs.len(),
{
    reveal(frames_run);
    reveal(frame_moves);
    let m = choose|m: RxQ| frames_run(q, k, dcid, fs.drop_last(), m) && #[trigger] frame_runs(m, k, dcid, fs.last(), q2);
    if i < fs.len() - 1 {
        lemma_run_unclosed(q, k, dcid, fs.drop_last(), m, i);
        assert(fs.drop_last()[i] == fs[i]);
    }
}

/// Nor is a packet that ran one of the peer's close.
proof fn lemma_got_unclosed(v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn, add: Seq<RxPkt>)
    requires
        packets_got(v, path, len, now, sent, first, ps, v2, add),
    ensures
        forall|i: int| 0 <= i < add.len() ==> !#[trigger] pkt_closes(add[i]),
    decreases ps.len(),
{
    reveal(packets_got);
    if ps.len() > 0 {
        let y = ps.last();
        let (m, a) = choose|m: SpecConn, a: Seq<RxPkt>|
            packets_got(v, path, len, now, sent, first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, now, sent, first, y, v2, a, add);
        lemma_got_unclosed(v, path, len, now, sent, first, ps.drop_last(), m, a);
        reveal(packet_runs);
        if packet_taken(m, path, len, first, y) {
            let q = choose|q: RxQ| #[trigger] frames_run(rxq_of(m), y.kind, y.dcid, y.frames, q) && packet_settles(y.kind, q, rxq_of(v2));
            assert forall|i: int| 0 <= i < add.len() implies !#[trigger] pkt_closes(add[i]) by {
                if i < a.len() {
                    assert(add[i] == a[i]);
                } else if pkt_closes(add[i]) {
                    let j = choose|j: int| 0 <= j < y.frames.len() && (#[trigger] y.frames[j]) is ConnectionClose;
                    lemma_run_unclosed(rxq_of(m), y.kind, y.dcid, y.frames, q, j);
                }
            }
        }
    }
}

/// `conn_ends_last` from what `on_datagram` logs.
pub proof fn lemma_ends_last(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>)
    requires
        conn_rx_logged(old, new, path, len, now, ps, err),
        conn_no_revival(old, new),
        old.v_phase_spec() is Open && new.v_phase_spec() is Closed ==> pkt_retires_again(old.hs.ids@.client_scid, new.rx_log),
    ensures
        conn_ends_last(old, new),
{
    reveal(conn_rx_logged);
    reveal(conn_ends_last);
    let (l0, l1) = (old.rx_log, new.rx_log);
    if old.v_phase_spec() is Open && ps.len() > 0 {
        let (v0, n, v, a) = choose|v0: SpecConn, n: int, v: SpecConn, a: Seq<RxPkt>| #[trigger] rx_logged_by(old, new, path, len, now, ps, err, v0, n, v, a);
        lemma_got_unclosed(v0, path, len, rx_time(old, now), old.out_log.len(), ps[0].dcid, ps.take(n), v, a);
        assert(l1.take(l0.len() as int) =~= l0);
        assert forall|i: int| l0.len() <= i < l1.len() && #[trigger] pkt_closes(l1[i]) implies i == l1.len() - 1 && !(new.v_phase_spec() is Open) by {
            if i < l0.len() + a.len() {
                assert(l1[i] == a[i - l0.len()]);
            }
        }
    } else {
        assert(l1.take(l0.len() as int) =~= l0);
    }
}

/// A datagram's packets make an open connection drain only by the peer's CONNECTION_CLOSE, in the last one processed.
pub proof fn lemma_drained_closed(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>)
    requires
        conn_rx_logged(old, new, path, len, now, ps, err),
        conn_frames_judged(old, new, path, len, ps, err),
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Draining,
    ensures
        new.rx_log.len() > old.rx_log.len(),
        pkt_closes(new.rx_log.last()),
{
    reveal(conn_frames_judged);
    assert(ps.len() > 0);
    reveal(conn_rx_logged);
    let (v0, n, v, a) = choose|v0: SpecConn, n: int, v: SpecConn, a: Seq<RxPkt>| #[trigger] rx_logged_by(old, new, path, len, now, ps, err, v0, n, v, a);
    assert(n < ps.len());
    reveal(packet_stops);
    reveal(frames_end);
    let p = ps[n];
    let (j, m) = choose|j: int, m: RxQ| #[trigger] crate::conn::frame_ends(rxq_of(v), p.kind, p.dcid, p.frames, j, m, None, true);
    assert(new.rx_log.last().p == p);
    assert(p.frames[j] is ConnectionClose);
}

/// The peer has us retire connection IDs with this packet.
pub open spec fn pkt_retires(x: RxPkt) -> bool {
    exists|i: int| 0 <= i < x.p.frames.len() && crate::conn::retires(#[trigger] x.p.frames[i])
}

/// `f` gives a sequence number or a connection ID that the client had given by the packets `l`, its first being `cs`.
pub open spec fn gave_in(cs: Seq<u8>, l: Seq<RxPkt>, f: SpecFrame) -> bool {
    f matches SpecFrame::NewConnectionId { seq, cid, .. } && exists|s: u64, c: Seq<u8>, t: Option<Seq<u8>>|
        #[trigger] gave(cs, frames_of(rx_of(l)), s, c, t) && (s == seq || c == cid)
}

/// The Retire Prior To of `f` is above that of every frame of the packets `l`.
pub open spec fn above_all(l: Seq<RxPkt>, f: SpecFrame) -> bool {
    f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && forall|i: int, k: int|
        0 <= i < l.len() && 0 <= k < l[i].p.frames.len() ==> crate::conn::frame_retires_below(#[trigger] l[i].p.frames[k], (retire_prior_to - 1) as u64)
}

/// Frame `j` of the last packet of `l` has us retire connection IDs, more than any frame before it did, and repeats a number
/// or an ID given before it.
pub open spec fn again_at(cs: Seq<u8>, l: Seq<RxPkt>, j: int) -> bool {
    &&& 0 <= j < l.last().p.frames.len()
    &&& crate::conn::retires(l.last().p.frames[j])
    &&& above_all(l.drop_last().push(pkt_cut(l.last(), j)), l.last().p.frames[j])
    &&& gave_in(cs, l.drop_last().push(pkt_cut(l.last(), j)), l.last().p.frames[j])
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1
//# As a trivial example, this means the same connection ID
//# MUST NOT be issued more than once on the same connection.
/// The last packet has us retire more connection IDs than was asked before, with a frame that gives no new one: it repeats a
/// number, or an ID. A frame processed before, sent again, asks for no more.
#[verifier::opaque]
pub open spec fn pkt_retires_again(cs: Seq<u8>, l: Seq<RxPkt>) -> bool {
    l.len() > 0 && exists|j: int| #[trigger] again_at(cs, l, j)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.2
//# Upon receipt of an increased Retire Prior To field, the peer MUST
//# stop using the corresponding connection IDs and retire them with
//# RETIRE_CONNECTION_ID frames before adding the newly provided
//# connection ID to the set of active connection IDs.
/// They end an open connection without a word only by having us retire the last connection ID to send to, in the last one processed.
pub proof fn lemma_closed_retires(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>)
    requires
        conn_rx_logged(old, new, path, len, now, ps, err),
        conn_frames_judged(old, new, path, len, ps, err),
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Closed,
    ensures
        new.rx_log.len() > old.rx_log.len(),
        pkt_retires(new.rx_log.last()),
{
    reveal(conn_frames_judged);
    assert(ps.len() > 0);
    reveal(conn_rx_logged);
    let (v0, n, v, a) = choose|v0: SpecConn, n: int, v: SpecConn, a: Seq<RxPkt>| #[trigger] rx_logged_by(old, new, path, len, now, ps, err, v0, n, v, a);
    assert(n < ps.len());
    reveal(packet_stops);
    reveal(frames_end);
    let p = ps[n];
    let (j, m) = choose|j: int, m: RxQ| #[trigger] crate::conn::frame_ends(rxq_of(v), p.kind, p.dcid, p.frames, j, m, None, false);
    assert(new.rx_log.last().p == p);
    assert(crate::conn::retires(p.frames[j]));
}

/// The packets of `ps` that `took` marks, in order, as `rx_log` keeps them.
pub open spec fn marked_pkts(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>) -> Seq<RxPkt>
    decreases took.len(),
{
    if took.len() == 0 {
        Seq::empty()
    } else {
        let a = marked_pkts(path, now, sent, ps, took.drop_last());
        if took.last() { a.push(RxPkt { path, now, sent, p: ps[took.len() - 1] }) } else { a }
    }
}

/// Loss recovery took the frames of the packets marked in order, all of them, or of the last packet the first few (`kinds_upto`),
/// at the call's time.
pub open spec fn ld_cut(old: SpecConn, new: SpecConn, ps: Seq<SpecPlain>, took: Seq<bool>) -> bool {
    crate::api_spec::ld_frames::kinds_upto(old.ld, new.ld, ps, took, new.now, new.v_peer_ack_tp_spec())
}

/// `on_datagram`'s clause on the packets it processed: `took` marks each packet the gate passes, as the packets before it left
/// the connection, up to the one that ends the connection, and no other (`conn_marked`); and `rx_log` grows by exactly
/// the packets marked, loss recovery took the ACK frames of no other (`ld_from`), and a path they validated is so by one of them
/// (`paths_by`).
#[verifier::opaque]
pub open spec fn conn_took_logged(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>) -> bool {
    &&& crate::conn::conn_marked(old, new, path, len, ps, err, took)
    &&& new.rx_log == old.rx_log + marked_pkts(path, rx_time(old, now), old.out_log.len(), ps, took)
    // RFC 9001 §6.1, RFC 9002 A.7: what was acknowledged is by one of them.
    &&& crate::api_spec::ld_from::ld_from(old.ld, new.ld, crate::api_spec::ld_from::took_set(ps, took))
    // ... and it took their frames in order, up to the one that ended the connection.
    &&& ld_cut(old, new, ps, took)
    // RFC 9000 §8.1, §8.2.3: a path validated is so by one of them.
    &&& crate::api_spec::path_by::paths_by(old.paths.paths, new.paths.paths, path, crate::api_spec::path_by::taken_set(ps, took))
    // RFC 9000 §9: the packets processed came on a path the connection holds.
    &&& crate::api_spec::path_by::path_held(old.paths.paths, new.paths.paths, path, took.contains(true))
    // RFC 9000 §8.2.2: the challenges that arrived are of them, each once.
    &&& crate::api_spec::chals_by::chals_by(old.paths.paths, new.paths.paths, path, ps, took)
}

/// A packet is marked where one is logged, and it is logged as of now.
pub proof fn lemma_marked_some(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    ensures
        marked_pkts(path, now, sent, ps, took).len() > 0 <==> took.contains(true),
        forall|i: int| 0 <= i < marked_pkts(path, now, sent, ps, took).len() ==> (#[trigger] marked_pkts(path, now, sent, ps, took)[i]).now == now,
    decreases took.len(),
{
    if took.len() > 0 {
        let t = took.drop_last();
        lemma_marked_some(path, now, sent, ps, t);
        if took.contains(true) {
            let i = took.index_of(true);
            assert(i < t.len() ==> t[i]);
        }
        if t.contains(true) {
            assert(took[t.index_of(true)]);
        }
        if took.last() {
            assert(took[took.len() - 1]);
        }
    }
}

/// The packets processed from `old` to `new`, if any, were as of `t`, each of them.
pub open spec fn rx_timed(old: SpecConn, new: SpecConn, t: u64) -> bool {
    &&& old.rx_log.len() <= new.rx_log.len()
    &&& forall|i: int| 0 <= i < old.rx_log.len() ==> #[trigger] new.rx_log[i] == old.rx_log[i]
    &&& forall|i: int| old.rx_log.len() <= i < new.rx_log.len() ==> (#[trigger] new.rx_log[i]).now == t
    &&& old.rx_log.len() == new.rx_log.len() ==> new.rx_log == old.rx_log
}

/// A datagram moves the idle timer as `idle_went` has it.
pub proof fn lemma_dgram_idle(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        conn_took_logged(old, new, path, len, now, ps, err, took),
        new.v_phase_spec() is Open ==> new.v_dgram_took(old, path, ps, took),
        new.v_now_spec() == rx_time(old, now),
    ensures
        crate::conn::idle_went(old, new),
        new.v_phase_spec() is Open ==> rx_timed(old, new, rx_time(old, now)),
{
    reveal(conn_took_logged);
    unfold::lemma_unfold_v_phase_spec(new);
    unfold::lemma_unfold_v_now_spec(new);
    if new.v_phase_spec() is Open {
        unfold::lemma_unfold_v_dgram_took(new, old, path, ps, took);
        lemma_marked_some(path, rx_time(old, now), old.out_log.len(), ps, took);
    }
}

/// `marked_pkts` reads the packets marked, and no other.
proof fn lemma_marked_same(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, qs: Seq<SpecPlain>, took: Seq<bool>)
    requires
        forall|i: int| 0 <= i < took.len() ==> #[trigger] ps[i] == qs[i],
    ensures
        marked_pkts(path, now, sent, ps, took) == marked_pkts(path, now, sent, qs, took),
    decreases took.len(),
{
    if took.len() > 0 {
        lemma_marked_same(path, now, sent, ps, qs, took.drop_last());
        assert(ps[took.len() - 1] == qs[took.len() - 1]);
    }
}

/// No packet marked from `n` on: those marked are the first `n`'s.
proof fn lemma_marked_tail(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, n: int)
    requires
        0 <= n <= took.len(),
        forall|i: int| n <= i < took.len() ==> !#[trigger] took[i],
    ensures
        marked_pkts(path, now, sent, ps, took) == marked_pkts(path, now, sent, ps, took.take(n)),
    decreases took.len(),
{
    if n == took.len() {
        assert(took.take(n) =~= took);
    } else {
        let t = took.drop_last();
        assert forall|i: int| n <= i < t.len() implies !#[trigger] t[i] by {
            assert(!took[i]);
        }
        lemma_marked_tail(path, now, sent, ps, t, n);
        assert(t.take(n) =~= took.take(n));
        assert(!took[took.len() - 1]);
    }
}

/// The first packet marked comes first, and no more are logged than there are packets.
pub proof fn lemma_marked_first(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    ensures
        marked_pkts(path, now, sent, ps, took).len() <= took.len(),
        took.len() > 0 && took[0] ==> marked_pkts(path, now, sent, ps, took).len() > 0 && marked_pkts(path, now, sent, ps, took)[0] == (RxPkt { path, now, sent, p: ps[0] }),
        (forall|i: int| 0 <= i < took.len() ==> #[trigger] took[i]) ==> marked_pkts(path, now, sent, ps, took).len() == took.len(),
    decreases took.len(),
{
    if took.len() > 0 {
        let t = took.drop_last();
        lemma_marked_first(path, now, sent, ps, t);
        if t.len() > 0 {
            assert(t[0] == took[0]);
        } else {
            assert(marked_pkts(path, now, sent, ps, t).len() == 0);
        }
        if forall|i: int| 0 <= i < took.len() ==> #[trigger] took[i] {
            assert forall|i: int| 0 <= i < t.len() implies #[trigger] t[i] by {
                assert(took[i]);
            }
            assert(took[took.len() - 1]);
        }
    }
}

/// A run marks exactly the packets it logs.
proof fn lemma_marks_got(v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, v2: SpecConn)
    requires
        marks_run(v, path, len, first, ps, took, v2),
    ensures
        packets_got(v, path, len, now, sent, first, ps, v2, marked_pkts(path, now, sent, ps, took)),
    decreases ps.len(),
{
    reveal(marks_run);
    reveal(packets_got);
    if ps.len() > 0 {
        let (qs, t) = (ps.drop_last(), took.drop_last());
        let m = choose|m: SpecConn| marks_run(v, path, len, first, qs, t, m) && #[trigger] packet_runs(m, path, len, first, ps.last(), v2)
            && took.last() == packet_taken(m, path, len, first, ps.last());
        lemma_marks_got(v, path, len, now, sent, first, qs, t, m);
        crate::conn::lemma_marks_run(v, path, len, first, qs, t, m);
        lemma_marked_same(path, now, sent, ps, qs, t);
        assert(packet_got(m, path, len, now, sent, first, ps.last(), v2, marked_pkts(path, now, sent, qs, t), marked_pkts(path, now, sent, ps, took)));
    }
}

/// The packets processed, for `on_datagram_b` to log: `new` is the connection before it does.
pub proof fn lemma_rx_logged(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>) -> (l: Seq<RxPkt>)
    requires
        conn_frames_judged(old, new, path, len, ps, err),
        crate::conn::conn_marked(old, new, path, len, ps, err, took),
        crate::api_spec::ld_from::ld_from(old.ld, new.ld, crate::api_spec::ld_from::took_set(ps, took)),
        ld_cut(old, new, ps, took),
        crate::api_spec::path_by::paths_by(old.paths.paths, new.paths.paths, path, crate::api_spec::path_by::taken_set(ps, took)),
        crate::api_spec::path_by::path_held(old.paths.paths, new.paths.paths, path, took.contains(true)),
        crate::api_spec::chals_by::chals_by(old.paths.paths, new.paths.paths, path, ps, took),
    ensures
        conn_frames_judged(old, SpecConn { rx_log: l, ..new }, path, len, ps, err),
        conn_rx_logged(old, SpecConn { rx_log: l, ..new }, path, len, now, ps, err),
        conn_took_logged(old, SpecConn { rx_log: l, ..new }, path, len, now, ps, err, took),
{
    reveal(conn_rx_logged);
    reveal(conn_took_logged);
    reveal(crate::conn::conn_marked);
    reveal(conn_frames_judged);
    let (sent, t0) = (old.out_log.len(), rx_time(old, now));
    assert forall|l: Seq<RxPkt>| new.v_pns_same(old) implies #[trigger] (SpecConn { rx_log: l, ..new }).v_pns_same(old) by {
        unfold::lemma_unfold_v_pns_same(new, old);
        unfold::lemma_unfold_v_pns_same(SpecConn { rx_log: l, ..new }, old);
    }
    assert forall|l: Seq<RxPkt>| #[trigger] (SpecConn { rx_log: l, ..new }).v_peer_ack_tp_spec() == new.v_peer_ack_tp_spec() by {
        unfold::lemma_unfold_v_peer_ack_tp_spec(new);
        unfold::lemma_unfold_v_peer_ack_tp_spec(SpecConn { rx_log: l, ..new });
        unfold::lemma_unfold_v_peer_mad_spec(new);
        unfold::lemma_unfold_v_peer_mad_spec(SpecConn { rx_log: l, ..new });
    }
    assert forall|l: Seq<RxPkt>| new.v_pns_keyed(old) && new.v_phase_spec() is Open implies #[trigger] (SpecConn { rx_log: l, ..new }).v_pns_keyed(old) by {
        unfold::lemma_unfold_v_pns_same(new, old);
        unfold::lemma_unfold_v_pns_same(SpecConn { rx_log: l, ..new }, old);
        unfold::lemma_unfold_v_keyed_same(new, old);
        unfold::lemma_unfold_v_keyed_same(SpecConn { rx_log: l, ..new }, old);
        unfold::lemma_unfold_v_closes(new);
        unfold::lemma_unfold_v_closes(SpecConn { rx_log: l, ..new });
        unfold::lemma_unfold_v_phase_spec(SpecConn { rx_log: l, ..new });
        unfold::lemma_unfold_v_phase_spec(new);
    }
    if old.v_phase_spec() is Open && ps.len() > 0 {
        let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(old, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, n, v, new, err, took)
            && crate::conn::err_new(old, new, len, ps, n, err, took);
        let a = marked_pkts(path, t0, sent, ps.take(n), took.take(n));
        lemma_marks_got(v0, path, len, t0, sent, ps[0].dcid, ps.take(n), took.take(n), v);
        let l = old.rx_log + if n < ps.len() && !(new.v_phase_spec() is Open) { a.push(RxPkt { path, now: t0, sent, p: ps[n] }) } else { a };
        assert(l == old.rx_log + marked_pkts(path, t0, sent, ps, took)) by {
            lemma_marked_same(path, t0, sent, ps, ps.take(n), took.take(n));
            if n < ps.len() && !(new.v_phase_spec() is Open) {
                let t = took.take(n + 1);
                lemma_marked_tail(path, t0, sent, ps, took, n + 1);
                assert(t.drop_last() =~= took.take(n));
                assert(took[n]);
                assert(t.last());
            } else {
                lemma_marked_tail(path, t0, sent, ps, took, n);
            }
        }
        let new2 = SpecConn { rx_log: l, ..new };
        lemma_log_unread(new, new2, path, len);
        assert(packets_from(v0, path, len, ps, n, v, new2, err)) by {
            crate::conn::lemma_pns_chain(new2, new, v);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_pns_same(new, v);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_pns_same(new2, v);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_pns_same(new2, new);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_keyed_same(new2, new);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(new);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(new2);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(new);
            reveal(packet_stops);
        }
        assert(rx_logged_by(old, new2, path, len, now, ps, err, v0, n, v, a));
        assert(marks_from(v0, path, len, ps, n, v, new2, err, took));
        assert(crate::conn::err_new(old, new2, len, ps, n, err, took)) by {
            if let Some((_, h)) = err {
                unfold::lemma_unfold_v_refused_new(new, old, ps, took, h);
                unfold::lemma_unfold_v_refused_new(new2, old, ps, took, h);
                unfold::lemma_unfold_v_live(new, h.kind);
                unfold::lemma_unfold_v_live(new2, h.kind);
            }
        }
        l
    } else {
        lemma_log_unread(new, SpecConn { rx_log: old.rx_log, ..new }, path, len);
        lemma_marked_tail(path, t0, sent, ps, took, 0);
        assert(old.rx_log + marked_pkts(path, t0, sent, ps, took.take(0)) =~= old.rx_log);
        old.rx_log
    }
}

/// Not open, or no packet: nothing is logged.
pub proof fn lemma_logged_none(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>)
    requires
        !(old.v_phase_spec() is Open) || ps.len() == 0,
        !(old.v_phase_spec() is Open && new.v_phase_spec() is Closing),
        new.v_phase_spec() is Open && ps.len() == 0 ==> new.paths.paths.active_spec() == old.paths.paths.active_spec(),
        new.rx_log == old.rx_log,
        new.ld == old.ld,
        crate::api_spec::path_by::paths_by(old.paths.paths, new.paths.paths, path, ISet::empty()),
        crate::api_spec::path_by::path_held(old.paths.paths, new.paths.paths, path, false),
    ensures
        conn_rx_logged(old, new, path, len, now, ps, err),
        conn_took_logged(old, new, path, len, now, ps, err, Seq::new(ps.len(), |i: int| false)),
{
    reveal(conn_rx_logged);
    reveal(conn_took_logged);
    reveal(crate::conn::conn_marked);
    crate::api_spec::path_by::lemma_by_self(old.paths.paths, path, ISet::empty());
    let (took, sent) = (Seq::new(ps.len(), |i: int| false), old.out_log.len());
    crate::api_spec::ld_from::lemma_from_refl(old.ld, crate::api_spec::ld_from::took_set(ps, took));
    crate::api_spec::ld_frames::lemma_idle_refl(old.ld);
    crate::api_spec::ld_frames::lemma_kinds_none(old.ld, new.ld, ps, took, new.now, new.v_peer_ack_tp_spec());
    crate::api_spec::path_by::lemma_by_cat(old.paths.paths, old.paths.paths, new.paths.paths, path, ISet::empty(), ISet::empty(), crate::api_spec::path_by::taken_set(ps, took));
    crate::api_spec::chals_by::lemma_chals_none(old.paths.paths, new.paths.paths, path, path, ps, took);
    lemma_marked_tail(path, rx_time(old, now), sent, ps, took, 0);
    assert(old.rx_log + marked_pkts(path, rx_time(old, now), sent, ps, took.take(0)) =~= old.rx_log);
}

/// `lemma_judged_one`, logged.
pub proof fn lemma_logged_one(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, p: SpecPlain)
    requires
        conn_cids_ok(new),
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Open,
        old.v_gate_spec(path, len, p),
        !(p.kind is Handshake),
        p.frames.len() == 1,
        frame_runs(rxq_of(old), p.kind, p.dcid, p.frames[0], rxq_of(new)),
        crate::api_spec::path_by::paths_by(old.paths.paths, new.paths.paths, path, crate::api_spec::path_by::taken_set(seq![p], seq![true])),
        crate::api_spec::path_by::path_held(old.paths.paths, new.paths.paths, path, true),
        crate::api_spec::chals_by::chals_by(old.paths.paths, new.paths.paths, path, seq![p], seq![true]),
        crate::conn::gate_moves(old, path, p, new),
        crate::conn::gate_follows(old, path, p, new),
        crate::api_spec::ld_from::ld_from(old.ld, new.ld, crate::api_spec::ld_from::took_set(seq![p], seq![true])),
        ld_cut(old, new, seq![p], seq![true]),
        new.rx_log == old.rx_log.push(RxPkt { path, now: rx_time(old, now), sent: old.out_log.len(), p }),
    ensures
        conn_frames_judged(old, new, path, len, seq![p], None),
        conn_rx_logged(old, new, path, len, now, seq![p], None),
        conn_took_logged(old, new, path, len, now, seq![p], None, seq![true]),
{
    crate::conn::lemma_judged_one(old, new, path, len, p);
    reveal(conn_rx_logged);
    let ps = seq![p];
    let a = seq![RxPkt { path, now: rx_time(old, now), sent: old.out_log.len(), p }];
    assert(packets_got(old, path, len, rx_time(old, now), old.out_log.len(), p.dcid, ps.take(1), new, a)) by {
        reveal(packets_got);
        let e = Seq::<RxPkt>::empty();
        let none = Seq::<SpecPlain>::empty();
        assert(packets_got(old, path, len, rx_time(old, now), old.out_log.len(), p.dcid, none, old, e));
        assert(ps.take(1).drop_last() =~= none);
        assert(ps.take(1).last() == p);
        assert(e.push(RxPkt { path, now: rx_time(old, now), sent: old.out_log.len(), p }) =~= a);
        assert(packet_got(old, path, len, rx_time(old, now), old.out_log.len(), p.dcid, p, new, e, a));
    }
    assert(old.rx_log + a =~= new.rx_log);
    assert(rx_logged_by(old, new, path, len, now, ps, None, old, 1, new, a));
    assert(conn_took_logged(old, new, path, len, now, ps, None, seq![true])) by {
        reveal(conn_took_logged);
        reveal_with_fuel(marked_pkts, 2);
        assert(marked_pkts(path, rx_time(old, now), old.out_log.len(), ps, seq![true]) =~= a);
    }
}

/// A packet marked is in what the log grew by, as received on `path`.
pub proof fn lemma_marked_has(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, p: SpecPlain) -> (k: int)
    requires
        crate::api_spec::path_by::taken_set(ps, took).contains(p),
    ensures
        0 <= k < marked_pkts(path, now, sent, ps, took).len(),
        marked_pkts(path, now, sent, ps, took)[k] == (RxPkt { path, now, sent, p }),
    decreases took.len(),
{
    let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i] == p;
    let t = took.drop_last();
    if i == took.len() - 1 {
        marked_pkts(path, now, sent, ps, t).len() as int
    } else {
        assert(t[i] && ps[i] == p);
        lemma_marked_has(path, now, sent, ps, t, p)
    }
}

/// RFC 9000 §8.1, §8.2.3: event `n` of path `q` validated it in this step, so the log has the packet that did: a Handshake packet
/// received on that path, or one with the PATH_RESPONSE. An ID of ours used there is a packet's too (§9.5).
pub open spec fn validated_by(old: SpecConn, new: SpecConn, path: PathId, q: PathId, e: crate::amp::AmpEv, k: int) -> bool {
    &&& old.rx_log.len() <= k < new.rx_log.len()
    &&& new.rx_log[k].path == path
    &&& match e {
        crate::amp::AmpEv::Validated => q == path && new.rx_log[k].p.kind is Handshake,
        crate::amp::AmpEv::Answered(x) => new.rx_log[k].p.frames.contains(SpecFrame::PathResponse(x@)),
        crate::amp::AmpEv::Used(x) => new.rx_log[k].p.dcid == x,
        _ => false,
    }
}

/// The log goes on, with packets of this datagram's path.
pub proof fn lemma_took_rx(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        conn_took_logged(old, new, path, len, now, ps, err, took),
    ensures
        old.rx_log.len() <= new.rx_log.len(),
        new.rx_log.take(old.rx_log.len() as int) == old.rx_log,
        forall|k: int| old.rx_log.len() <= k < new.rx_log.len() ==> (#[trigger] new.rx_log[k]).path == path && new.rx_log[k].now == rx_time(old, now),
        !(old.v_phase_spec() is Open) ==> new.rx_log == old.rx_log,
{
    reveal(conn_took_logged);
    let m = marked_pkts(path, rx_time(old, now), old.out_log.len(), ps, took);
    lemma_marked_path(path, rx_time(old, now), old.out_log.len(), ps, took);
    assert(new.rx_log.take(old.rx_log.len() as int) =~= old.rx_log);
    assert forall|k: int| old.rx_log.len() <= k < new.rx_log.len() implies (#[trigger] new.rx_log[k]).path == path && new.rx_log[k].now == rx_time(
        old,
        now,
    ) by {
        assert(new.rx_log[k] == m[k - old.rx_log.len()]);
    }
    if !(old.v_phase_spec() is Open) {
        reveal(crate::conn::conn_marked);
        lemma_marked_tail(path, rx_time(old, now), old.out_log.len(), ps, took, 0);
        assert(marked_pkts(path, rx_time(old, now), old.out_log.len(), ps, took.take(0)).len() == 0);
        assert(new.rx_log =~= old.rx_log);
    }
}

proof fn lemma_marked_path(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    ensures
        forall|k: int| 0 <= k < marked_pkts(path, now, sent, ps, took).len() ==> (#[trigger] marked_pkts(path, now, sent, ps, took)[k]).path == path
            && marked_pkts(path, now, sent, ps, took)[k].now == now,
    decreases took.len(),
{
    if took.len() > 0 {
        lemma_marked_path(path, now, sent, ps, took.drop_last());
    }
}

/// Packets logged came on a path the connection holds, and a path new to it is held.
pub proof fn lemma_took_held(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        conn_took_logged(old, new, path, len, now, ps, err, took),
    ensures
        crate::api_spec::path_by::path_held(old.paths.paths, new.paths.paths, path, new.rx_log.len() > old.rx_log.len()),
{
    reveal(conn_took_logged);
    if !took.contains(true) {
        assert forall|i: int| 0 <= i < took.len() implies !#[trigger] took[i] by {}
        lemma_marked_tail(path, rx_time(old, now), old.out_log.len(), ps, took, 0);
        assert(marked_pkts(path, rx_time(old, now), old.out_log.len(), ps, took.take(0)).len() == 0);
    } else {
        lemma_marked_some(path, rx_time(old, now), old.out_log.len(), ps, took);
    }
}

pub proof fn lemma_validated_by(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>,
    q: PathId, n: int) -> (k: int)
    requires
        conn_took_logged(old, new, path, len, now, ps, err, took),
        crate::api_spec::path_heard::tr(old.paths.paths, q).len() <= n < crate::api_spec::path_heard::tr(new.paths.paths, q).len(),
        crate::api_spec::path_heard::tr(new.paths.paths, q)[n] is Validated || crate::api_spec::path_heard::tr(new.paths.paths, q)[n] is Answered
            || crate::api_spec::path_heard::tr(new.paths.paths, q)[n] is Used,
    ensures
        validated_by(old, new, path, q, crate::api_spec::path_heard::tr(new.paths.paths, q)[n], k),
{
    reveal(conn_took_logged);
    reveal(crate::api_spec::path_by::paths_by);
    let e = crate::api_spec::path_heard::tr(new.paths.paths, q)[n];
    let src = crate::api_spec::path_by::taken_set(ps, took);
    assert(crate::api_spec::path_by::ev_by(e, q, path, src));
    let p = match e {
        crate::amp::AmpEv::Answered(x) => choose|p: SpecPlain| #[trigger] src.contains(p) && p.frames.contains(SpecFrame::PathResponse(x@)),
        crate::amp::AmpEv::Used(x) => choose|p: SpecPlain| #[trigger] src.contains(p) && p.dcid == x,
        _ => choose|p: SpecPlain| #[trigger] src.contains(p) && p.kind is Handshake,
    };
    old.rx_log.len() + lemma_marked_has(path, rx_time(old, now), old.out_log.len(), ps, took, p)
}

/// Nothing the frames are judged by reads the log.
proof fn lemma_log_unread(v: SpecConn, v2: SpecConn, path: PathId, len: usize)
    requires
        v2 == (SpecConn { rx_log: v2.rx_log, ..v }),
    ensures
        v2.v_phase_spec() == v.v_phase_spec(),
        v2.v_close_spec() == v.v_close_spec(),
        crate::conn::gate_kept(v, v2, path, len),
        rxq_of(v2) == rxq_of(v),
{
    unfold::lemma_unfold_v_phase_spec(v);
    unfold::lemma_unfold_v_phase_spec(v2);
    unfold::lemma_unfold_v_close_spec(v);
    unfold::lemma_unfold_v_close_spec(v2);
    unfold::lemma_unfold_v_has_path(v, path);
    unfold::lemma_unfold_v_has_path(v2, path);
    crate::conn::lemma_gate_kept(v, v2, path, len);
}

/// What a datagram's packets did, by the RFCs: `new.rx_log` is `old`'s and more, none of the new frames broke a MUST;
/// but if one ended the connection, it is frame `j` of the last packet, and the code it closed with is one for it. With
/// no such frame, only the error `err` of a packet that did not parse ends it.
pub open spec fn rx_step_ok(old: SpecConn, new: SpecConn, err: Option<u64>, j: Option<int>) -> bool {
    let (p, log, l0, l1) = (ends_of(old), old.out_log, old.rx_log, new.rx_log);
    match j {
        None => {
            &&& l0.len() <= l1.len() && l1.take(l0.len() as int) == l0
            &&& none_must(p, rx_of(l0), log, rx_of(l1))
            &&& new.v_phase_spec() is Open || ended_by(new, err)
        },
        Some(j) => {
            &&& !(new.v_phase_spec() is Open)
            &&& l0.len() < l1.len() && l1.take(l0.len() as int) == l0 && 0 <= j < l1.last().p.frames.len()
            &&& rx_judged(p, rx_of(l0), log, rx_of(l1.skip(l0.len() as int).drop_last().push(pkt_cut(l1.last(), j + 1))), if new.v_phase_spec() is Closing {
                Some((new.v_close_spec()->0).1)
            } else {
                None
            })
        },
    }
}

/// `on_datagram`'s clause for D1 and D2 (docs/master-theorem.md): every frame received while the connection was open is
/// judged as the RFCs say, over the packets received and the datagrams sent.
#[verifier::opaque]
pub open spec fn conn_frames_lawful(old: SpecConn, new: SpecConn, err: Option<u64>) -> bool {
    old.v_phase_spec() is Open ==> exists|j: Option<int>| #[trigger] rx_step_ok(old, new, err, j)
}

/// A step without a frame, that leaves the connection open.
pub proof fn lemma_lawful_none(old: SpecConn, new: SpecConn)
    requires
        new.rx_log == old.rx_log,
        new.v_phase_spec() is Open || !(old.v_phase_spec() is Open),
    ensures
        conn_frames_lawful(old, new, None),
        forall|path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>|
            #[trigger] conn_closed_why(old, new, path, len, now, ps, err),
{
    reveal(conn_closed_why);
    reveal(conn_frames_lawful);
    if old.v_phase_spec() is Open {
        lemma_none_refl(ends_of(old), rx_of(old.rx_log), old.out_log);
        assert(new.rx_log.take(old.rx_log.len() as int) =~= old.rx_log);
        assert(rx_step_ok(old, new, None, None));
    }
}

/// The frame that ended the connection with a code is no CONNECTION_CLOSE, nor is one before it.
proof fn lemma_end_unclosed(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, n: int, m: RxQ, x: Option<u64>, drains: bool)
    requires
        frame_ends(q, k, dcid, fs, n, m, x, drains),
        x is Some,
    ensures
        unclosed(fs, n + 1),
{
    assert forall|i: int| 0 <= i < n + 1 && i < fs.len() implies !(#[trigger] fs[i] is ConnectionClose) by {
        if i < n {
            lemma_run_unclosed(q, k, dcid, fs.take(n), m, i);
            assert(fs.take(n)[i] == fs[i]);
        } else {
            reveal(frame_stop);
        }
    }
}

/// The frames of a packet up to the one that ended the connection.
proof fn lemma_frames_ended(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, x: Option<u64>, drains: bool) -> (n: int)
    requires
        q.opens(k),
        q_tied(p, g, log, q),
        frames_end(q, k, dcid, fs, x, drains),
    ensures
        0 <= n < fs.len(),
        rx_judged(p, g, log, rx_frames(k, dcid, fs.take(n + 1)), x),
        x is Some ==> unclosed(fs, n + 1),
{
    reveal(frames_end);
    let (n, m) = choose|n: int, m: RxQ| #[trigger] frame_ends(q, k, dcid, fs, n, m, x, drains);
    if x is Some {
        lemma_end_unclosed(q, k, dcid, fs, n, m, x, drains);
    }
    lemma_frames_ran(p, g, log, q, k, dcid, fs.take(n), m);
    let (a, b) = (rx_frames(k, dcid, fs.take(n)), rx_frames(k, dcid, fs.take(n + 1)));
    let y = RxFr { k, dcid, f: fs[n] };
    assert(b =~= a.push(y));
    assert(b.drop_last() =~= a);
    match x {
        Some(c) => {
            lemma_stop_may(p, g + a, log, m, y, c);
        },
        None => {
            if y.f is NewConnectionId {
                reveal(q_tied);
                reveal(frame_stop);
                lemma_new_cid_no_must(p.cs, m.cid_limit, frames_of(g + a), m.peer_cids, y.f);
            }
            assert forall|c: u64| !#[trigger] frame_must(p, g + a, log, y, c) by {}
            lemma_none_next(p, g, log, g + a, y);
            assert(g + b =~= (g + a).push(y));
        },
    }
    n
}

/// `rx_judged` after frames that all ran.
proof fn lemma_judged_after(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, a: Seq<RxFr>, b: Seq<RxFr>, end: Option<u64>)
    requires
        none_must(p, g, log, g + a),
        rx_judged(p, g + a, log, b, end),
    ensures
        rx_judged(p, g, log, a + b, end),
{
    if end is Some {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(g + (a + b.drop_last()) =~= (g + a) + b.drop_last());
        lemma_none_trans(p, g, log, g + a, g + (a + b).drop_last());
    } else {
        assert(g + (a + b) =~= (g + a) + b);
        lemma_none_trans(p, g, log, g + a, g + (a + b));
    }
}

/// Open, what is sent retires nothing but what the client's Retire Prior To covers (`rets_tied`).
pub proof fn lemma_rets_below(v: SpecConn)
    requires
        conn_tied(v),
    ensures
        v.v_phase_spec() is Open ==> rets_below(v.out_log, v.cids.peer_cids),
{
    if v.v_phase_spec() is Open {
        reveal(q_tied);
        reveal(cids_tied);
        reveal(crate::rfc_cids::rets_tied);
        reveal(rets_below);
        let (s, q) = (log_frames(v.out_log), v.cids.peer_cids);
        assert forall|x: u64| #[trigger] s.contains(SpecFrame::RetireConnectionId(x)) implies x < q.largest_rpt_spec() by {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == SpecFrame::RetireConnectionId(x);
            assert(s[i] matches SpecFrame::RetireConnectionId(y) && y == x);
        }
    }
}

/// `on_datagram`: the frames taken are judged as the RFCs say, and the next frame after them will be.
pub proof fn lemma_dgram_tied(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>) -> (j: Option<int>)
    requires
        new.cids.tokens_registered == old.cids.tokens_registered,
        old.live.complete ==> new.live.complete,
        forall|i: int| 0 <= i < ps.len() ==> crate::datagram::plain_wf(#[trigger] ps[i]),
        new.v_now_spec() == rx_time(old, now),
        conn_cids_ok(new),
        conn_tied(old),
        old.v_phase_spec() is Open,
        conn_frames_judged(old, new, path, len, ps, err),
        conn_rx_logged(old, new, path, len, now, ps, err),
        new.out_log == old.out_log,
        new.cids.local_cids.sent_spec() == old.cids.local_cids.sent_spec(),
        ends_of(new) == ends_of(old),
        peer_tp_stands(old, new),
    ensures
        rx_step_ok(old, new, error_code_v(err), j),
        conn_frames_lawful(old, new, error_code_v(err)),
        conn_tied(new),
        new.v_phase_spec() is Closed ==> pkt_retires_again(old.hs.ids@.client_scid, new.rx_log),
{
    lemma_rets_below(old);
    lemma_tokens_dgram(old, new, path, len, now, ps, err);
    if new.v_phase_spec() is Closed {
        crate::rfc_tokens::lemma_closed_again(old, new, path, len, now, ps, err);
    }
    if ps.len() == 0 {
        lemma_dgram_tied_empty(old, new, path, len, now, ps, err);
        return None;
    }
    let (v0, n, v, a) = choose|v0: SpecConn, n: int, v: SpecConn, a: Seq<RxPkt>| #[trigger] rx_logged_by(old, new, path, len, now, ps, err, v0, n, v, a);
    assert(rx_logged_by(old, new, path, len, now, ps, err, v0, n, v, a)) by { reveal(conn_rx_logged); }
    if n < ps.len() && !(new.v_phase_spec() is Open) {
        Some(lemma_dgram_tied_ended(old, new, path, len, now, ps, err, v0, n, v, a))
    } else {
        lemma_dgram_tied_all(old, new, path, len, now, ps, err, v0, n, v, a);
        None
    }
}

/// The record of the client's IDs is whole: it holds what each frame received gave, but what Retire Prior To took, and it has dropped
/// none and has number 0.
pub open spec fn record_whole(v: SpecConn) -> bool {
    let q = v.cids.peer_cids;
    &&& q.wf()
    &&& ids_given(q, v.rx_log)
    &&& none_evicted(q)
    &&& q.largest_rpt_spec() == 0 ==> q.received_cids().dom().contains(0)
}

/// An open connection has it whole.
pub proof fn lemma_open_record(v: SpecConn)
    requires
        conn_tied(v),
        v.v_phase_spec() is Open,
    ensures
        record_whole(v),
{
    let (q, g) = (v.cids.peer_cids, frames_of(rx_of(v.rx_log)));
    assert(q.wf() && ids_given(q, v.rx_log)) by {
        reveal(q_tied);
    }
    assert(none_evicted(q) && (q.largest_rpt_spec() == 0 ==> q.received_cids().dom().contains(0))) by {
        reveal(q_tied);
        reveal(peer_tied);
        lemma_zero_given(g);
    }
}

/// A frame of `p` was in error, or was the client's CONNECTION_CLOSE: what stood behind it was not read.
pub open spec fn stopped_short(p: SpecPlain) -> bool {
    ||| exists|q: RxQ, x: u64| #[trigger] frames_end(q, p.kind, p.dcid, p.frames, Some(x), false)
    ||| exists|q: RxQ| #[trigger] frames_end(q, p.kind, p.dcid, p.frames, None, true)
}

proof fn lemma_zero_given(g: Seq<SpecFrame>)
    ensures
        given_seqs(g).contains(0),
    decreases g.len(),
{
    if g.len() > 0 {
        lemma_zero_given(g.drop_last());
    }
}

/// An open connection that a datagram closed for good, and for want of no more than an ID, keeps its record of the client's whole: the
/// frames behind the one that retired the last of them ran too (`settle_stranding`).
#[verifier::spinoff_prover]
pub proof fn lemma_closed_record(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>)
    requires
        conn_tied(old),
        old.v_phase_spec() is Open,
        conn_rx_logged(old, new, path, len, now, ps, err),
        conn_frames_judged(old, new, path, len, ps, err),
        new.v_phase_spec() is Closed,
    ensures
        new.rx_log.len() > old.rx_log.len(),
        record_whole(new) || stopped_short(new.rx_log.last().p),
{
    reveal(conn_frames_judged);
    assert(ps.len() > 0);
    reveal(conn_rx_logged);
    let (v0, n, v, a) = choose|v0: SpecConn, n: int, v: SpecConn, a: Seq<RxPkt>| #[trigger] rx_logged_by(old, new, path, len, now, ps, err, v0, n, v, a);
    assert(n < ps.len());
    reveal(packet_stops);
    let (p, log, l0) = (ends_of(old), old.out_log, old.rx_log);
    let (first, t, y) = (ps[0].dcid, rx_time(old, now), ps[n]);
    let x = RxPkt { path, now: t, sent: log.len(), p: y };
    assert(new.rx_log =~= (l0 + a).push(x));
    assert(new.rx_log.last() == x);
    assert(rxq_of(v0) == rxq_of(old));
    assert(q_tied(p, rx_of(l0), log, rxq_of(v0)) && v0.cids.peer_cids.wf() && ids_given(v0.cids.peer_cids, l0)) by {
        reveal(q_tied);
    }
    assert(ran_or_ended(rxq_of(v), y.kind, y.dcid, y.frames, new.cids.peer_cids));
    if !stopped_short(y) {
        assert(exists|m: RxQ| #[trigger] frames_run(rxq_of(v), y.kind, y.dcid, y.frames, m) && m.peer_cids == new.cids.peer_cids) by {
            assert forall|x: u64| !#[trigger] frames_end(rxq_of(v), y.kind, y.dcid, y.frames, Some(x), false) by {
                if frames_end(rxq_of(v), y.kind, y.dcid, y.frames, Some(x), false) {
                    assert(stopped_short(y));
                }
            }
            if frames_end(rxq_of(v), y.kind, y.dcid, y.frames, None, true) {
                assert(stopped_short(y));
            }
        }
        let m = choose|m: RxQ| #[trigger] frames_run(rxq_of(v), y.kind, y.dcid, y.frames, m) && m.peer_cids == new.cids.peer_cids;
        lemma_packets_ran(p, l0, log, v0, path, len, t, log.len(), first, ps.take(n), v, a);
        lemma_given_ran(l0, v0, path, len, t, log.len(), first, ps.take(n), v, a);
        lemma_taken_opens(v, path, len, first, y);
        lemma_given_stop(rxq_of(v), x, m, l0 + a);
        let g = rx_of(l0 + a);
        lemma_frames_ran(p, g, log, rxq_of(v), y.kind, y.dcid, y.frames, m);
        let g2 = frames_of(g + rx_frames(y.kind, y.dcid, y.frames));
        assert(peer_tied(p.cs, m.cid_limit, g2, m.peer_cids)) by {
            reveal(q_tied);
        }
        lemma_zero_given(g2);
        reveal(peer_tied);
        assert(record_whole(new));
    }
}

/// `lemma_dgram_tied` of a datagram with no packet opened.
proof fn lemma_dgram_tied_empty(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>)
    requires
        tokens_given(new),
        new.v_now_spec() == rx_time(old, now),
        conn_cids_ok(new),
        conn_tied(old),
        old.v_phase_spec() is Open,
        conn_frames_judged(old, new, path, len, ps, err),
        conn_rx_logged(old, new, path, len, now, ps, err),
        new.out_log == old.out_log,
        new.cids.local_cids.sent_spec() == old.cids.local_cids.sent_spec(),
        ends_of(new) == ends_of(old),
        peer_tp_stands(old, new),
        ps.len() == 0,
    ensures
        rx_step_ok(old, new, error_code_v(err), None),
        conn_frames_lawful(old, new, error_code_v(err)),
        conn_tied(new),
{
    new.cids.local_cids.lemma_wf();
    reveal(ids_logged);
    let (p, log, l0, l1) = (ends_of(old), old.out_log, old.rx_log, new.rx_log);
    reveal(conn_frames_judged);
    reveal(conn_rx_logged);
    reveal(conn_frames_lawful);
    reveal(conn_lawful);
    lemma_none_refl(p, rx_of(l0), log);
    assert(l1.take(l0.len() as int) =~= l0);
    lemma_credit_same(old, new);
    assert(rx_step_ok(old, new, error_code_v(err), None));
    assert(lawful_at(new, None)) by { lemma_lawful_open(old); }
    if new.v_phase_spec() is Open {
        lemma_got_same(old, new);
        assert(debts_kept(old, new));
        lemma_acks_kept(old, new);
        lemma_rec_same(old, new);
    }
}

/// A frame of the last packet received ended the connection, with the code it closed with (`lawful_at`).
#[verifier::opaque]
pub open spec fn frame_ended(v: SpecConn) -> bool {
    exists|j: int| #[trigger] lawful_at(v, Some(j))
}

/// It says so as long as the connection receives no packet and keeps its close.
pub proof fn lemma_frame_ended_kept(old: SpecConn, new: SpecConn)
    requires
        frame_ended(old),
        !(old.v_phase_spec() is Open),
        crate::conn::conn_why_kept(old, new),
        crate::conn::log_grown(old.out_log, new.out_log),
    ensures
        frame_ended(new),
{
    reveal(frame_ended);
    let j = choose|j: int| #[trigger] lawful_at(old, Some(j));
    let (p, l) = (ends_of(old), old.rx_log);
    assert(new.out_log.take(old.out_log.len() as int) =~= old.out_log);
    lemma_judged_longer(p, l.drop_last(), old.out_log, new.out_log);
    let n = l.last().sent as int;
    assert(new.out_log.take(n) =~= old.out_log.take(n));
    assert(lawful_at(new, Some(j)));
}

/// `on_datagram`'s clause on why a datagram closed the connection: a frame of the last packet it processed (`frame_ended`), one that
/// its code is for, or the
/// packet in error, which could have been processed after those, an Initial one as `first_fits` has it and after no Handshake one
/// (`initial_first`), nor after the client's own close (`none_closes`).
#[verifier::opaque]
pub open spec fn conn_closed_why(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>) -> bool {
    &&& old.v_phase_spec() is Open && new.v_phase_spec() is Closing && ps.len() > 0 ==> forall|took: Seq<bool>|
        #[trigger] conn_took_logged(old, new, path, len, now, ps, err, took) ==> closed_why_of(old, new, len, ps, err, took)
    // no packet was processed: none had to end the connection, and none was the client's own close
    &&& old.v_phase_spec() is Open && new.v_phase_spec() is Closing && ps.len() == 0 ==> all_judged(ends_of(new), new.rx_log, new.out_log)
        && none_closes(new.rx_log)
}

/// A frame ended the connection, one of a packet processed; or the packet in error did, and then no frame processed had to, nor was
/// one the peer's CONNECTION_CLOSE (`all_judged`, `none_closes`).
pub open spec fn closed_why_of(old: SpecConn, new: SpecConn, len: usize, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>) -> bool {
    ||| frame_ended(new) && crate::conn::closed_by_taken(old, new, ps, took)
    ||| ended_by(new, error_code_v(err)) && new.v_refused_new(old, ps, took, (err->0).1) && crate::conn::first_fits(old, len, (err->0).1)
        && crate::conn::initial_first(ps, took, (err->0).1) && none_closes(new.rx_log) && all_judged(ends_of(new), new.rx_log, new.out_log)
}

pub proof fn lemma_closed_why(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>)
    requires
        new.v_now_spec() == rx_time(old, now),
        conn_cids_ok(new),
        tokens_given(new),
        conn_tied(old),
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Closing,
        conn_frames_judged(old, new, path, len, ps, err),
        conn_rx_logged(old, new, path, len, now, ps, err),
        new.out_log == old.out_log,
        new.cids.local_cids.sent_spec() == old.cids.local_cids.sent_spec(),
        ends_of(new) == ends_of(old),
        peer_tp_stands(old, new),
    ensures
        conn_closed_why(old, new, path, len, now, ps, err),
{
    reveal(conn_closed_why);
    if ps.len() > 0 {
        assert forall|took: Seq<bool>| #[trigger] conn_took_logged(old, new, path, len, now, ps, err, took) implies closed_why_of(old, new, len, ps, err, took) by {
            lemma_closed_why_by(old, new, path, len, now, ps, err, took);
        }
    } else {
        reveal(conn_rx_logged);
        lemma_lawful_open(old);
        assert(new.rx_log == old.rx_log);
        lemma_open_unclosed(old);
    }
}

/// The frame that ended the connection is one its code is for (`conn::frame_refused`).
#[verifier::spinoff_prover]
proof fn lemma_ended_refused(old: SpecConn, new: SpecConn, j: int)
    requires
        conn_tied(old),
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Closing,
        new.v_close_spec() is Some,
        lawful_at(new, Some(j)),
        new.rx_log.last().sent == old.out_log.len(),
        new.out_log == old.out_log,
    ensures
        crate::conn::packet_refused(old.v_out_log(), new.rx_log.last().p, (new.v_close_spec()->0).1),
{
    let (log, x, c) = (old.out_log, new.rx_log.last(), (new.v_close_spec()->0).1);
    unfold::lemma_unfold_v_out_log(old);
    assert(log.take(log.len() as int) =~= log);
    let y = RxFr { k: x.p.kind, dcid: x.p.dcid, f: x.p.frames[j] };
    let fs = pkt_frames(pkt_cut(x, j + 1));
    assert(fs.last() == y);
    let g = rx_of(new.rx_log.drop_last()) + fs.drop_last();
    assert(frame_may(ends_of(new), g, log, y, c));
    if let SpecFrame::Ack(a) = y.f {
        let next = rxq_of(old).next_pn(y.k);
        assert(pns_built(log_pns(log, y.k), 0, next)) by {
            reveal(q_tied);
        }
        lemma_acks_unsent(log, y.k, a, next);
        crate::conn::lemma_ack_largest_rfc(log, y.k, a.largest, next);
    }
    assert(crate::conn::frame_refused(log, y.k, y.f, c));
    crate::conn::lemma_packet_refused(log, x.p, j, c);
}

#[verifier::spinoff_prover]
proof fn lemma_closed_why_by(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        new.v_now_spec() == rx_time(old, now),
        conn_cids_ok(new),
        tokens_given(new),
        conn_tied(old),
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Closing,
        conn_frames_judged(old, new, path, len, ps, err),
        conn_took_logged(old, new, path, len, now, ps, err, took),
        new.out_log == old.out_log,
        new.cids.local_cids.sent_spec() == old.cids.local_cids.sent_spec(),
        ends_of(new) == ends_of(old),
        peer_tp_stands(old, new),
        ps.len() > 0,
    ensures
        closed_why_of(old, new, len, ps, err, took),
{
    reveal(conn_took_logged);
    reveal(crate::conn::conn_marked);
    let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(old, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, n, v, new, err, took)
        && crate::conn::err_new(old, new, len, ps, n, err, took);
    if n < ps.len() {
        let (sent, t0) = (old.out_log.len(), rx_time(old, now));
        let a = marked_pkts(path, t0, sent, ps.take(n), took.take(n));
        lemma_marks_got(v0, path, len, t0, sent, ps[0].dcid, ps.take(n), took.take(n), v);
        lemma_marked_same(path, t0, sent, ps, ps.take(n), took.take(n));
        let t = took.take(n + 1);
        lemma_marked_tail(path, t0, sent, ps, took, n + 1);
        assert(t.drop_last() =~= took.take(n));
        assert(took[n]);
        assert(t.last());
        assert(new.rx_log =~= old.rx_log + a.push(RxPkt { path, now: t0, sent, p: ps[n] }));
        assert(rx_logged_by(old, new, path, len, now, ps, err, v0, n, v, a));
        assert(conn_rx_logged(old, new, path, len, now, ps, err)) by { reveal(conn_rx_logged); }
        let j = lemma_dgram_tied_ended(old, new, path, len, now, ps, err, v0, n, v, a);
        reveal(frame_ended);
        assert(lawful_at(new, Some(j)));
        assert(new.v_close_spec() is Some) by {
            reveal(packet_stops);
        }
        lemma_ended_refused(old, new, j);
        assert(took[n] && crate::conn::packet_refused(old.v_out_log(), ps[n], (new.v_close_spec()->0).1));
    } else {
        assert(ps.take(n) =~= ps && took.take(n) =~= took);
        crate::conn::lemma_err_first(v0, path, len, ps[0].dcid, ps, v, took, (err->0).1);
        let (sent, t0) = (old.out_log.len(), rx_time(old, now));
        let a = marked_pkts(path, t0, sent, ps, took);
        lemma_marks_got(v0, path, len, t0, sent, ps[0].dcid, ps, took, v);
        lemma_lawful_open(old);
        lemma_got_unclosed(v0, path, len, t0, sent, ps[0].dcid, ps, v, a);
        assert forall|i: int| 0 <= i < new.rx_log.len() implies !#[trigger] pkt_closes(new.rx_log[i]) by {
            if i >= old.rx_log.len() {
                assert(new.rx_log[i] == a[i - old.rx_log.len()]);
            } else {
                assert(new.rx_log[i] == old.rx_log[i]);
            }
        }
        assert(new.rx_log =~= old.rx_log + a);
        assert(rx_logged_by(old, new, path, len, now, ps, err, v0, n, v, a));
        assert(conn_rx_logged(old, new, path, len, now, ps, err)) by { reveal(conn_rx_logged); }
        lemma_dgram_tied_all(old, new, path, len, now, ps, err, v0, n, v, a);
    }
}

/// `lemma_dgram_tied` where packet `n` ended the connection.
#[verifier::spinoff_prover]
proof fn lemma_dgram_tied_ended(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>,
    v0: SpecConn, n: int, v: SpecConn, a: Seq<RxPkt>) -> (j: int)
    requires
        tokens_given(new),
        new.v_now_spec() == rx_time(old, now),
        conn_cids_ok(new),
        conn_tied(old),
        old.v_phase_spec() is Open,
        conn_frames_judged(old, new, path, len, ps, err),
        conn_rx_logged(old, new, path, len, now, ps, err),
        new.out_log == old.out_log,
        new.cids.local_cids.sent_spec() == old.cids.local_cids.sent_spec(),
        ends_of(new) == ends_of(old),
        peer_tp_stands(old, new),
        ps.len() > 0,
        rx_logged_by(old, new, path, len, now, ps, err, v0, n, v, a),
        n < ps.len() && !(new.v_phase_spec() is Open),
    ensures
        rx_step_ok(old, new, error_code_v(err), Some(j)),
        lawful_at(new, Some(j)),
        conn_frames_lawful(old, new, error_code_v(err)),
        conn_tied(new),
{
    new.cids.local_cids.lemma_wf();
    reveal(ids_logged);
    let (p, log, l0, l1) = (ends_of(old), old.out_log, old.rx_log, new.rx_log);
    reveal(conn_frames_judged);
    reveal(conn_rx_logged);
    reveal(conn_frames_lawful);
    reveal(conn_lawful);
    let first = ps[0].dcid;
    if new.v_phase_spec() is Open {
        crate::api_spec::acks::lemma_got_dgram(old, v0, v, new, path, len, rx_time(old, now), log.len(), first, ps.take(n), a);
        lemma_rec_dgram(old, v0, v, new, path, len, rx_time(old, now), log.len(), first, ps.take(n), a);
    }
    lemma_lawful_open(old);
    lemma_packets_ran(p, l0, log, v0, path, len, rx_time(old, now), log.len(), first, ps.take(n), v, a);
    lemma_got_unclosed(v0, path, len, rx_time(old, now), log.len(), first, ps.take(n), v, a);
    assert(l1.take(l0.len() as int) =~= l0);
    lemma_credit_same(old, new);
    reveal(packet_stops);
    let y = ps[n];
    let x = if new.v_phase_spec() is Closing { Some((new.v_close_spec()->0).1) } else { None };
    let g = rx_of(l0 + a);
    lemma_taken_opens(v, path, len, first, y);
    let j = lemma_frames_ended(p, g, log, rxq_of(v), y.kind, y.dcid, y.frames, x, new.v_phase_spec() is Draining);
    let last = RxPkt { path, now: rx_time(old, now), sent: log.len(), p: y };
    let c = pkt_cut(last, j + 1);
    lemma_rx_cat(l0, a);
    lemma_judged_after(p, rx_of(l0), log, rx_of(a), pkt_frames(c), x);
    assert(l1.skip(l0.len() as int).drop_last() =~= a);
    assert(a.push(c).drop_last() =~= a);
    assert(l1.last() == last);
    assert(l1.take(l0.len() as int) =~= l0);
    assert(rx_step_ok(old, new, error_code_v(err), Some(j)));
    assert(l1.drop_last() =~= l0 + a);
    lemma_judged_more(p, l0, a, log);
    assert(log.take(log.len() as int) =~= log);
    assert(lawful_at(new, Some(j)));
    j
}

/// `lemma_dgram_tied` where every packet was gone through.
proof fn lemma_dgram_tied_all(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>,
    v0: SpecConn, n: int, v: SpecConn, a: Seq<RxPkt>)
    requires
        tokens_given(new),
        new.v_now_spec() == rx_time(old, now),
        conn_cids_ok(new),
        conn_tied(old),
        old.v_phase_spec() is Open,
        conn_frames_judged(old, new, path, len, ps, err),
        conn_rx_logged(old, new, path, len, now, ps, err),
        new.out_log == old.out_log,
        new.cids.local_cids.sent_spec() == old.cids.local_cids.sent_spec(),
        ends_of(new) == ends_of(old),
        peer_tp_stands(old, new),
        ps.len() > 0,
        rx_logged_by(old, new, path, len, now, ps, err, v0, n, v, a),
        !(n < ps.len() && !(new.v_phase_spec() is Open)),
    ensures
        rx_step_ok(old, new, error_code_v(err), None),
        conn_frames_lawful(old, new, error_code_v(err)),
        conn_tied(new),
        all_judged(ends_of(new), new.rx_log, new.out_log),
{
    new.cids.local_cids.lemma_wf();
    reveal(ids_logged);
    let (p, log, l0, l1) = (ends_of(old), old.out_log, old.rx_log, new.rx_log);
    reveal(conn_frames_judged);
    reveal(conn_rx_logged);
    reveal(conn_frames_lawful);
    reveal(conn_lawful);
    let first = ps[0].dcid;
    if new.v_phase_spec() is Open {
        crate::api_spec::acks::lemma_got_dgram(old, v0, v, new, path, len, rx_time(old, now), log.len(), first, ps.take(n), a);
        assert(gate_kept(v, new, path, len) && rxq_of(new) == rxq_of(v)) by { reveal(packet_stops); }
        lemma_acks_dgram(old, v0, v, new, path, len, rx_time(old, now), first, ps.take(n), a);
        lemma_rec_dgram(old, v0, v, new, path, len, rx_time(old, now), log.len(), first, ps.take(n), a);
    }
    lemma_lawful_open(old);
    lemma_packets_ran(p, l0, log, v0, path, len, rx_time(old, now), log.len(), first, ps.take(n), v, a);
    lemma_got_unclosed(v0, path, len, rx_time(old, now), log.len(), first, ps.take(n), v, a);
    assert(l1.take(l0.len() as int) =~= l0);
    lemma_credit_same(old, new);
    reveal(packet_stops);
    assert(l1.take(l0.len() as int) =~= l0);
    assert(rx_step_ok(old, new, error_code_v(err), None));
    lemma_judged_more(p, l0, a, log);
    assert(lawful_at(new, None));
    lemma_got_unclosed(v0, path, len, rx_time(old, now), log.len(), first, ps.take(n), v, a);
}

/// Any step that neither receives nor sends a frame.
pub proof fn lemma_kept_tied(old: SpecConn, new: SpecConn)
    requires
        tokens_moved(old, new),
        new.v_phase_spec() is Open ==> new.v_pns_same(old),
        new.v_phase_spec() is Open ==> debts_kept(old, new),
        conn_close_kept(old, new),
        new.v_phase_spec() is Open ==> levels_kept(rxq_of(old), rxq_of(new)),
        conn_cids_ok(new),
        conn_ids_left(old, new),
        conn_tied(old),
        new.v_phase_spec() is Open ==> old.v_phase_spec() is Open && new.v_tx_pns_same(old) && (old.streams.streams is Some ==> new.streams.streams is Some),
        new.out_log == old.out_log,
        new.rx_log == old.rx_log,
        ends_of(new) == ends_of(old),
        peer_tp_stands(old, new),
        new.streams.streams matches Some(s) ==> s.wf(),
        crate::conn::conn_judged(old, new),
    ensures
        conn_tied(new),
{
    lemma_rets_below(old);
    lemma_tokens_kept(old, new);
    if new.v_phase_spec() is Open {
        lemma_got_same(old, new);
        lemma_acks_kept(old, new);
        lemma_rec_same(old, new);
    }
    new.cids.local_cids.lemma_wf();
    reveal(ids_logged);
    lemma_lawful_same(old, new);
    assert(new.rx_log.take(old.rx_log.len() as int) =~= old.rx_log);
    lemma_credit_same(old, new);
    if new.v_phase_spec() is Open {
        reveal(q_tied);
        let (p, log, g) = (ends_of(old), old.out_log, rx_of(old.rx_log));
        lemma_cids_kept(p, frames_of(g), log_frames(log), old, new);
        crate::cid_went::lemma_marked_kept(old.out_log, old.cids.peer_cids, new.cids.peer_cids);
        lemma_levels_kept(g, rxq_of(old), rxq_of(new));
        lemma_rxq_pns(old);
        lemma_rxq_pns(new);
        assert forall|k: PacketKind| pns_built(#[trigger] log_pns(log, k), 0, rxq_of(new).next_pn(k)) by {
            assert(new.v_sent(k).next_pn_spec() == old.v_sent(k).next_pn_spec());
        }
        match (old.streams.streams, new.streams.streams) {
            (Some(s0), Some(s1)) => lemma_tied_kept(p.us, frames_of(g), log_frames(log), s0, s1),
            (None, Some(s1)) => {
                lemma_tied_others(p, frames_of(g), s1);
                lemma_tied_plain(p.us, frames_of(g), Seq::empty(), s1, log_frames(log));
                assert(Seq::<SpecFrame>::empty() + log_frames(log) =~= log_frames(log));
            },
            _ => {},
        }
    }
}

/// `lemma_kept_tied` from an op's clauses.
pub proof fn lemma_op_tied(old: SpecConn, new: SpecConn)
    requires
        tokens_moved(old, new),
        new.v_phase_spec() is Open ==> new.v_pns_same(old),
        new.v_phase_spec() is Open ==> debts_kept(old, new),
        new.v_phase_spec() is Open ==> levels_kept(rxq_of(old), rxq_of(new)),
        conn_cids_ok(new),
        conn_ids_left(old, new),
        conn_tied(old),
        conn_peer_inv(new),
        conn_no_revival(old, new),
        conn_rec_kept(old, new),
        crate::conn::conn_judged(old, new),
        new.out_log == old.out_log,
        new.rx_log == old.rx_log,
        ends_of(new) == ends_of(old),
        peer_tp_stands(old, new),
    ensures
        conn_tied(new),
{
    reveal(conn_rec_kept);
    lemma_kept_tied(old, new);
}

/// The same of a step whose frame keeps the spaces (`backlog_step`).
pub proof fn lemma_same_pns_tied(old: SpecConn, new: SpecConn)
    requires
        tokens_moved(old, new),
        new.v_phase_spec() is Open ==> new.v_pns_same(old),
        new.v_phase_spec() is Open ==> debts_kept(old, new),
        conn_close_kept(old, new),
        new.v_phase_spec() is Open ==> levels_kept(rxq_of(old), rxq_of(new)),
        conn_cids_ok(new),
        conn_ids_left(old, new),
        conn_tied(old),
        new.streams.streams matches Some(s) ==> s.wf(),
        new.v_phase_spec() is Open ==> old.v_phase_spec() is Open && (old.streams.streams is Some ==> new.streams.streams is Some),
        crate::conn::conn_judged(old, new),
        new.spaces == old.spaces,
        new.out_log == old.out_log,
        new.rx_log == old.rx_log,
        ends_of(new) == ends_of(old),
        peer_tp_stands(old, new),
    ensures
        conn_tied(new),
{
    lemma_rxq_pns(old);
    lemma_rxq_pns(new);
    assert forall|k: PacketKind| #[trigger] new.v_sent(k).next_pn_spec() == old.v_sent(k).next_pn_spec() by {
        assert(rxq_of(new).next_pn(k) == rxq_of(old).next_pn(k));
    }
    lemma_kept_tied(old, new);
}

/// The same, of an op that leaves the streams.
pub proof fn lemma_still_tied(old: SpecConn, new: SpecConn)
    requires
        tokens_moved(old, new),
        new.v_phase_spec() is Open ==> new.v_pns_same(old),
        new.v_phase_spec() is Open ==> debts_kept(old, new),
        conn_close_kept(old, new),
        new.v_phase_spec() is Open ==> levels_kept(rxq_of(old), rxq_of(new)),
        conn_cids_ok(new),
        conn_ids_left(old, new),
        conn_tied(old),
        new.v_phase_spec() is Open ==> old.v_phase_spec() is Open,
        conn_rec_kept(old, new),
        new.streams.streams == old.streams.streams,
        new.out_log == old.out_log,
        new.rx_log == old.rx_log,
        ends_of(new) == ends_of(old),
        peer_tp_stands(old, new),
    ensures
        conn_tied(new),
{
    lemma_rets_below(old);
    lemma_tokens_kept(old, new);
    if new.v_phase_spec() is Open {
        lemma_got_same(old, new);
        lemma_acks_kept(old, new);
        lemma_rec_same(old, new);
    }
    new.cids.local_cids.lemma_wf();
    reveal(ids_logged);
    lemma_lawful_same(old, new);
    assert(new.rx_log.take(old.rx_log.len() as int) =~= old.rx_log);
    lemma_credit_same(old, new);
    reveal(conn_rec_kept);
    reveal(q_tied);
    if new.v_phase_spec() is Open {
        lemma_cids_kept(ends_of(old), frames_of(rx_of(old.rx_log)), log_frames(old.out_log), old, new);
        crate::cid_went::lemma_marked_kept(old.out_log, old.cids.peer_cids, new.cids.peer_cids);
        lemma_levels_kept(rx_of(old.rx_log), rxq_of(old), rxq_of(new));
    }
    lemma_rxq_pns(old);
    lemma_rxq_pns(new);
    assert forall|k: PacketKind| new.v_phase_spec() is Open implies pns_built(#[trigger] log_pns(new.out_log, k), 0, rxq_of(new).next_pn(k)) by {
        assert(new.v_sent(k).next_pn_spec() == old.v_sent(k).next_pn_spec());
        assert(pns_built(log_pns(old.out_log, k), 0, rxq_of(old).next_pn(k)));
    }
}

/// Frames of other layers received before the streams were made.
proof fn lemma_tied_others(p: Ends, a: Seq<SpecFrame>, t: crate::streams::Streams)
    requires
        streams_tied(p.us, Seq::empty(), Seq::empty(), t),
        no_stream_frame(a),
    ensures
        streams_tied(p.us, a, Seq::empty(), t),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a =~= Seq::<SpecFrame>::empty());
    } else {
        lemma_tied_others(p, a.drop_last(), t);
        assert(!is_stream_layer_frame(a[a.len() - 1]));
        lemma_tied_other(p.us, a.drop_last(), Seq::empty(), t, a.last());
        assert(a.drop_last().push(a.last()) =~= a);
    }
}

/// The next packet numbers a frame is judged by are the view's.
pub proof fn lemma_rxq_pns(v: SpecConn)
    ensures
        forall|k: PacketKind| #[trigger] rxq_of(v).next_pn(k) == v.v_sent(k).next_pn_spec(),
{
    assert forall|k: PacketKind| #[trigger] rxq_of(v).next_pn(k) == v.v_sent(k).next_pn_spec() by {
        unfold::lemma_unfold_v_sent(v, k);
    }
}

/// A datagram's frames: others, then exactly the stream frames polled.
proof fn lemma_polled_split(ps: Seq<SpecOutPacket>, polled: Seq<SpecFrame>) -> (a: Seq<SpecFrame>)
    requires
        ps.len() == 0 ==> polled.len() == 0,
        forall|m: int| 0 <= m < ps.len() - 1 ==> no_stream_frame((#[trigger] ps[m]).frames),
        ps.len() > 0 ==> in_tail(polled, ps.last().frames, 0),
    ensures
        sent_frames(ps) == a + polled_streams(polled),
        no_stream_frame(a),
{
    if ps.len() == 0 {
        assert(polled_streams(polled) =~= Seq::<SpecFrame>::empty());
        assert(Seq::<SpecFrame>::empty() + polled_streams(polled) =~= Seq::<SpecFrame>::empty());
        Seq::empty()
    } else {
        lemma_plain_packets(ps.drop_last());
        let f = ps.last().frames;
        let q = polled_streams(polled);
        let n = f.len() - q.len();
        let a = sent_frames(ps.drop_last()) + f.take(n);
        assert(f =~= f.take(n) + q);
        assert(sent_frames(ps) =~= a + q);
        a
    }
}

proof fn lemma_plain_packets(ps: Seq<SpecOutPacket>)
    requires
        forall|m: int| 0 <= m < ps.len() ==> no_stream_frame((#[trigger] ps[m]).frames),
    ensures
        no_stream_frame(sent_frames(ps)),
    decreases ps.len(),
{
    if ps.len() > 0 {
        assert forall|m: int| 0 <= m < ps.drop_last().len() implies no_stream_frame((#[trigger] ps.drop_last()[m]).frames) by {
            assert(ps.drop_last()[m] == ps[m]);
        }
        lemma_plain_packets(ps.drop_last());
        assert(no_stream_frame(ps[ps.len() - 1].frames));
    }
}

/// A new connection: nothing sent or received, no packet number taken, no streams.
pub proof fn lemma_new_tied(v: SpecConn)
    requires
        v.cids.tokens_registered.len() == 0,
        forall|k: PacketKind| (#[trigger] v.v_recv(k)).received_pns() == Set::<u64>::empty() && v.v_recv(k).min_kept() == 0
            && v.v_recv(k).unreported() == Set::<u64>::empty(),
        v.v_recv(PacketKind::OneRtt).top() is None,
        forall|k: PacketKind| (#[trigger] v.v_recv(k)).first_unacked() is None,
        levels_fresh(rxq_of(v)),
        conn_cids_fresh(v),
        v.out_log.len() == 0,
        v.rx_log.len() == 0,
        v.streams.streams is None,
        forall|k: PacketKind| #[trigger] v.v_sent(k).next_pn_spec() == 0,
    ensures
        conn_tied(v),
{
    crate::rfc_given::lemma_floor_zero(v.cids.peer_cids);
    lemma_tokens_new(v);
    lemma_got_new(v);
    lemma_acks_new(v);
    lemma_rec_new(v);
    v.cids.local_cids.lemma_wf();
    reveal(ids_logged);
    lemma_lawful_new(v);
    lemma_credit_new(v);
    reveal(q_tied);
    lemma_cids_fresh(v);
    assert(v.out_log =~= Seq::empty());
    crate::cid_went::lemma_marked_new(v.cids.peer_cids);
    assert(v.cids.local_cids.sent_spec() =~= ids_of(log_frames(v.out_log)));
    lemma_levels_fresh(v);
    lemma_rxq_pns(v);
}

/// Nothing sent or received, and streams, if any, as `Streams::new` made them.
pub proof fn lemma_fresh_tied(v: SpecConn)
    requires
        v.cids.tokens_registered.len() == 0,
        forall|k: PacketKind| (#[trigger] v.v_recv(k)).received_pns() == Set::<u64>::empty() && v.v_recv(k).min_kept() == 0
            && v.v_recv(k).unreported() == Set::<u64>::empty(),
        v.v_recv(PacketKind::OneRtt).top() is None,
        forall|k: PacketKind| (#[trigger] v.v_recv(k)).first_unacked() is None,
        levels_fresh(rxq_of(v)),
        conn_cids_fresh(v),
        v.out_log.len() == 0,
        v.rx_log.len() == 0,
        v.streams.streams matches Some(t) ==> streams_tied(ends_of(v).us, Seq::empty(), Seq::empty(), t),
        v.spaces.sent_i.next_pn == 0,
        v.spaces.sent_h.next_pn == 0,
        v.spaces.sent_1.next_pn == 0,
    ensures
        conn_tied(v),
{
    crate::rfc_given::lemma_floor_zero(v.cids.peer_cids);
    lemma_tokens_new(v);
    lemma_got_new(v);
    lemma_acks_new(v);
    lemma_rec_new(v);
    v.cids.local_cids.lemma_wf();
    reveal(ids_logged);
    lemma_lawful_new(v);
    lemma_credit_new(v);
    reveal(q_tied);
    lemma_cids_fresh(v);
    assert(v.out_log =~= Seq::empty());
    crate::cid_went::lemma_marked_new(v.cids.peer_cids);
    assert(v.cids.local_cids.sent_spec() =~= ids_of(log_frames(v.out_log)));
    lemma_levels_fresh(v);
    assert(log_frames(v.out_log) =~= Seq::<SpecFrame>::empty());
    assert(frames_of(rx_of(v.rx_log)) =~= Seq::<SpecFrame>::empty());
}

/// `poll_transmit` that sends nothing.
pub proof fn lemma_unsent_tied(old: SpecConn, new: SpecConn)
    requires
        tokens_moved(old, new),
        new.v_phase_spec() is Open ==> new.v_pns_same(old),
        new.v_phase_spec() is Open ==> debts_kept(old, new),
        new.v_phase_spec() is Open ==> levels_kept(rxq_of(old), rxq_of(new)),
        conn_cids_ok(new),
        conn_ids_sent(old, new, None),
        conn_tied(old),
        conn_no_revival(old, new),
        conn_peer_inv(new),
        old.v_phase_spec() is Open ==> new.v_send_ends(old, false),
        new.out_log == old.out_log,
        new.rx_log == old.rx_log,
        ends_of(new) == ends_of(old),
        peer_tp_stands(old, new),
        new.polled.len() == 0,
        crate::conn::conn_credits_sent(old, new),
        conn_peer_step(old, new),
    ensures
        conn_tied(new),
{
    lemma_rets_below(old);
    lemma_tokens_kept(old, new);
    if new.v_phase_spec() is Open {
        lemma_got_same(old, new);
        lemma_acks_kept(old, new);
        lemma_rec_same(old, new);
    }
    new.cids.local_cids.lemma_wf();
    reveal(ids_logged);
    lemma_lawful_same(old, new);
    assert(new.rx_log.take(old.rx_log.len() as int) =~= old.rx_log);
    lemma_credit_same(old, new);
    assert(old.cids.local_cids.sent_spec() + Seq::<(u64, Seq<u8>)>::empty() =~= old.cids.local_cids.sent_spec());
    if new.v_phase_spec() is Open {
        reveal(q_tied);
        let (p, log, g) = (ends_of(old), old.out_log, frames_of(rx_of(old.rx_log)));
        unfold::lemma_unfold_v_phase_spec(new);
        lemma_rets_none(old.cids.peer_cids, new.cids.peer_cids);
        lemma_cids_kept(p, g, log_frames(log), old, new);
        crate::cid_went::lemma_marked_kept(old.out_log, old.cids.peer_cids, new.cids.peer_cids);
        lemma_levels_kept(rx_of(old.rx_log), rxq_of(old), rxq_of(new));
        lemma_rxq_pns(old);
        lemma_rxq_pns(new);
        assert(new.v_tx_pns_same(old));
        assert forall|k: PacketKind| pns_built(#[trigger] log_pns(log, k), 0, rxq_of(new).next_pn(k)) by {
            assert(new.v_sent(k).next_pn_spec() == old.v_sent(k).next_pn_spec());
            assert(pns_built(log_pns(log, k), 0, rxq_of(old).next_pn(k)));
        }
        assert(new.polled =~= Seq::<SpecFrame>::empty());
        if let (Some(t), Some(t2)) = (old.streams.streams, new.streams.streams) {
            lemma_tied_sent(p.us, g, log_frames(log), t, t2, new.polled);
            assert(log_frames(log) + new.polled =~= log_frames(log));
        }
    }
}

/// Packets whose frames are all closes retire nothing.
proof fn lemma_closes_retire_none(ps: Seq<SpecOutPacket>, x: u64)
    requires
        forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> #[trigger] ps[i].frames[j] is ConnectionClose,
    ensures
        !sent_frames(ps).contains(SpecFrame::RetireConnectionId(x)),
    decreases ps.len(),
{
    let f = SpecFrame::RetireConnectionId(x);
    if ps.len() > 0 {
        let (p, last) = (ps.drop_last(), ps.last().frames);
        assert forall|i: int, j: int| 0 <= i < p.len() && 0 <= j < p[i].frames.len() implies #[trigger] p[i].frames[j] is ConnectionClose by {
            assert(p[i] == ps[i]);
        }
        lemma_closes_retire_none(p, x);
        let s = sent_frames(p);
        assert forall|k: int| 0 <= k < (s + last).len() implies (s + last)[k] != f by {
            if k < s.len() {
                assert(s.contains(s[k]));
            } else {
                assert(ps[ps.len() - 1].frames[k - s.len()] is ConnectionClose);
            }
        }
    }
}

/// A datagram that closes retires nothing.
proof fn lemma_close_retires(v: SpecConn, d: SpecOutDatagram)
    requires
        crate::api_spec::p9c::close_carries(v, d),
    ensures
        forall|x: u64| !(#[trigger] sent_frames(d.packets).contains(SpecFrame::RetireConnectionId(x))),
{
    assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies #[trigger] d.packets[i].frames[j] is ConnectionClose by {
    }
    assert forall|x: u64| !(#[trigger] sent_frames(d.packets).contains(SpecFrame::RetireConnectionId(x))) by {
        lemma_closes_retire_none(d.packets, x);
    }
}

/// What goes out once it has ended retires nothing: the log has the RETIRE_CONNECTION_ID frames it had.
proof fn lemma_sent_retires_none(old: SpecConn, new: SpecConn, d: SpecOutDatagram)
    requires
        crate::api_spec::p9c::close_carries(old, d),
        new.out_log == old.out_log.push(d),
    ensures
        forall|x: u64| #[trigger] log_frames(new.out_log).contains(SpecFrame::RetireConnectionId(x))
            ==> log_frames(old.out_log).contains(SpecFrame::RetireConnectionId(x)),
{
    lemma_close_retires(old, d);
    assert(new.out_log.drop_last() =~= old.out_log);
    assert(log_frames(new.out_log) == log_frames(old.out_log) + sent_frames(d.packets));
    assert forall|x: u64| #[trigger] log_frames(new.out_log).contains(SpecFrame::RetireConnectionId(x)) implies log_frames(old.out_log).contains(SpecFrame::RetireConnectionId(x)) by {
        let f = SpecFrame::RetireConnectionId(x);
        let (l, sent) = (log_frames(old.out_log), sent_frames(d.packets));
        let k = choose|k: int| 0 <= k < (l + sent).len() && (l + sent)[k] == f;
        if k < l.len() {
            assert(l[k] == f);
        } else {
            assert(sent[k - l.len()] == f);
            assert(sent.contains(f));
        }
    }
}

/// `poll_transmit`: the limits it raised are those its frames advertise, and its packet numbers follow the last.
pub proof fn lemma_sent_tied(old: SpecConn, new: SpecConn, d: SpecOutDatagram)
    requires
        tokens_moved(old, new),
        new.v_phase_spec() is Open ==> new.v_pns_same(old),
        new.v_phase_spec() is Open ==> old.v_now_spec() <= new.v_now_spec() && forall|k: PacketKind| (#[trigger] new.v_recv(k)).wf(),
        new.v_phase_spec() is Open ==> forall|k: PacketKind| #[trigger] crate::conn::acks_told(old.v_recv(k), new.v_recv(k), k, d.packets),
        conn_close_kept(old, new),
        new.v_phase_spec() is Open ==> levels_kept(rxq_of(old), rxq_of(new)),
        conn_cids_ok(new),
        conn_ids_sent(old, new, Some(d)),
        conn_tied(old),
        new.v_phase_spec() is Open ==> old.v_phase_spec() is Open && (old.streams.streams is Some <==> new.streams.streams is Some),
        new.out_log == old.out_log.push(d),
        new.rx_log == old.rx_log,
        ends_of(new) == ends_of(old),
        peer_tp_stands(old, new),
        new.streams.streams matches Some(s) ==> s.wf(),
        forall|k: PacketKind| pns_built(#[trigger] packets_pns(d.packets, k), old.v_sent(k).next_pn_spec(), new.v_sent(k).next_pn_spec()),
        polled_placed(new.polled, d),
        crate::conn::conn_credits_sent(old, new),
        crate::streams::frames_held(new.streams.streams, new.polled),
        conn_peer_inv(new),
        new.hs.peer_tp == old.hs.peer_tp,
        !(new.v_phase_spec() is Open) ==> close_carries(old, d),
        new.v_phase_spec() is Open ==> crate::api_spec::acks::conn_acks_told(old, new, Some(d)),
        new.v_phase_spec() is Open ==> crate::api_spec::acks::frames_retire(sent_frames(d.packets), old.cids.peer_cids),
        new.v_phase_spec() is Open ==> forall|k: PacketKind| #[trigger] crate::conn::acks_told(old.v_recv(k), new.v_recv(k), k, d.packets),
        crate::conn::sent_marked(new, Some(d)),
        new.v_phase_spec() is Open ==> cid_given(new.cids.peer_cids.received_cids(), d.packets[0].dcid),
    ensures
        conn_tied(new),
{
    lemma_rets_below(old);
    if !(new.v_phase_spec() is Open) {
        lemma_sent_retires_none(old, new, d);
    }
    lemma_tokens_kept(old, new);
    if new.v_phase_spec() is Open {
        lemma_got_same(old, new);
        assert forall|k: PacketKind| rxq_of(new).opens(k) implies #[trigger] rxq_of(old).opens(k) by {
            assert(rxq_of(new).crx(k).wf());
        }
        lemma_acks_told(old, new, d);
        lemma_rec_sent(old, new, d);
    }
    new.cids.local_cids.lemma_wf();
    reveal(ids_logged);
    assert(new.out_log.take(old.out_log.len() as int) =~= old.out_log);
    lemma_lawful_kept(old, new);
    assert(new.out_log.drop_last() =~= old.out_log);
    crate::conn::lemma_ids_cat(log_frames(old.out_log), sent_frames(d.packets));
    if new.v_phase_spec() is Open {
        reveal(q_tied);
        let (p, l0, l1) = (ends_of(old), old.out_log, new.out_log);
        lemma_rxq_pns(old);
        lemma_rxq_pns(new);
        assert(l1.drop_last() =~= l0);
        assert forall|k: PacketKind| pns_built(#[trigger] log_pns(l1, k), 0, rxq_of(new).next_pn(k)) by {
            assert(pns_built(log_pns(l0, k), 0, rxq_of(old).next_pn(k)));
            assert(pns_built(packets_pns(d.packets, k), old.v_sent(k).next_pn_spec(), new.v_sent(k).next_pn_spec()));
            assert(log_pns(l1, k) == log_pns(l0, k) + packets_pns(d.packets, k));
        }
        lemma_peer_kept(p.cs, rxq_of(old).cid_limit, frames_of(rx_of(old.rx_log)), old.cids.peer_cids, new.cids.peer_cids);
        unfold::lemma_unfold_v_phase_spec(new);
        assert(none_evicted(old.cids.peer_cids)) by { reveal(peer_tied); }
        assert(none_evicted(new.cids.peer_cids)) by { reveal(peer_tied); }
        crate::cid_went::lemma_marked_sent(l0, d, old.cids.peer_cids, new.cids.peer_cids);
        lemma_rets_sent(log_frames(l0), old.cids.peer_cids, sent_frames(d.packets), new.cids.peer_cids);
        lemma_levels_kept(rx_of(old.rx_log), rxq_of(old), rxq_of(new));
        lemma_local_sent(p.us.initial_source_connection_id, log_frames(l0), old.cids.local_cids, sent_frames(d.packets), new.cids.local_cids);
        lemma_gone_stay(frames_of(rx_of(old.rx_log)), old.cids.local_cids, new.cids.local_cids);
        assert(log_frames(l1) == log_frames(l0) + sent_frames(d.packets));
        let a = lemma_polled_split(d.packets, new.polled);
        let (s, g1) = (log_frames(l0), frames_of(rx_of(old.rx_log)));
        let q = polled_streams(new.polled);
        assert(log_frames(l1) =~= (s + a) + q);
        if let Some(t) = old.streams.streams {
            lemma_tied_plain(p.us, g1, s, t, a);
            if new.polled.len() > 0 && new.polled[0] is HandshakeDone {
                crate::streams::lemma_credits_undone(t, new.streams.streams->0, new.polled);
            }
            assert(ends_counted(new.streams.streams->0, q)) by {
                reveal(end_counted);
                let h = if new.polled.len() > 0 && new.polled[0] is HandshakeDone { 1int } else { 0 };
                assert forall|i: int| 0 <= i < q.len() implies end_counted(new.streams.streams->0, #[trigger] q[i]) by {
                    assert(q[i] == new.polled[i + h]);
                    assert(frame_held(new.streams.streams, new.polled[i + h]));
                }
            }
            lemma_tied_sent(p.us, g1, s + a, t, new.streams.streams->0, q);
        }
        lemma_credit_open(old, new);
    } else {
        lemma_credit_close(old, new, d);
    }
}

} // verus!
