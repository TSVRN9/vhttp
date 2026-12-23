//! What a sent frame may still say once its stream is over, and how many connection IDs may be out (docs/areas, mastercheck):
//! RFC 9000 §3.3 and §5.1.1.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::get::sends::{frame_fine, lemma_reply_frame, roomy_for, said};
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::request::{rfc_request_stream, ReqError};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::cc_on_lost;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// Our side of request stream `id` is in "Data Recvd": the client acknowledged a packet that held all of it, end included.
pub open spec fn all_acked(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).f == (SpecFrame::Stream {
        stream_id: id,
        offset: 0,
        data: l.out[id],
        fin: true,
    }) && is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.3
//# A sender MUST NOT send any of these frames from a terminal state
//# ("Data Recvd" or "Reset Recvd").
/// MM-85: a response the client has acknowledged to its end may be sent again and again: `frame_ok` looks at no acknowledgement.
/// (`frame_fine` is `frame_ok`, and `said` is `answered`; `all` is what the connection will have sent.)
pub proof fn lemma_sent_after_all_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, pn: u64, to: Addr, data: Seq<u8>, all: nat)
    requires
        all_acked(h, l, a, 0),
        said(h, cfg, l, a, 0),
        l.out[0] == data,
        !reset_by(s, 0),
        roomy_for(their_tp(tls(h, cfg, l, a).1), frames_in(h, a), 0, data.len(), all),
        high_all(s.push(Fr { k: PacketKind::OneRtt, pn, now: 0, peer: arbitrary(), f: SpecFrame::Stream { stream_id: 0, offset: 0, data, fin: true } }))
            == all,
    ensures
        frame_fine(h, cfg, l, a, s, PacketKind::OneRtt, pn, to, SpecFrame::Stream { stream_id: 0, offset: 0, data, fin: true }),
{
    lemma_reply_frame(h, cfg, l, a, s, pn, to, data, all);
}

/// MM-85: and it may be reset after that, if the client asked for a stop.
pub proof fn lemma_reset_after_all_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, id: u64, c: u64)
    requires
        id % 4 == 0,
        all_acked(h, l, a, id),
        !reset_by(s, id),
        times_in(frames_in(h, a), SpecFrame::StopSending { stream_id: id, error_code: c }) > 0,
        high(s, id) <= u64::MAX,
    ensures
        frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::ResetStream { stream_id: id, error_code: c, final_size: high(s, id) as u64 }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# An endpoint MAY
//# send connection IDs that temporarily exceed a peer's limit if the
//# NEW_CONNECTION_ID frame also requires the retirement of any excess,
//# by including a sufficiently large value in the Retire Prior To field.
/// MM-86, too strict: a server that has the client replace all its IDs at once is refused, for the ones to be retired count.
pub proof fn lemma_replacing_id_refused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, seq: u64, cid: Seq<
    u8,
>, token: Seq<u8>)
    requires
        our_seqs(s, frames_in(h, a)).len() >= their_tp(tls(h, cfg, l, a).1).active_connection_id_limit,
        !our_seqs(s, frames_in(h, a)).contains(seq),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::NewConnectionId { seq, retire_prior_to: seq, cid, reset_token: token }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.4
//# Endpoints MAY ignore the
//# loss of Handshake, 0-RTT, and 1-RTT packets that might have arrived
//# before the peer had packet protection keys to process those packets.
/// MM-89, too strict: the window is NewReno's to the byte. A lost Handshake packet always cuts it, whatever keys the client had, and a
/// server that ignores the loss, or has another controller (RFC 9002 §7 lets it), is refused once it sends more.
pub proof fn lemma_early_loss_counts(h: Seq<Ev>, a: Seq<Act>, to: Addr, pn: u64)
    requires
        find_pkt(pkts(h, a), PacketKind::Handshake, pn) matches Some(x) && x.to == to && x.counts && !too_old(h, a, x),
    ensures
        cc(h, a.push(Act::Lost { k: PacketKind::Handshake, pn }), to) == cc_on_lost(
            cc(h, a, to),
            record_of(find_pkt(pkts(h, a), PacketKind::Handshake, pn)->Some_0),
            time_of(h, a),
        ),
{
    assert(a.push(Act::Lost { k: PacketKind::Handshake, pn }).drop_last() =~= a);
}

/// The findings of this file, for `account::lemma_account_findings`.
pub proof fn lemma_closed_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, to: Addr, id: u64, c: u64)
{
    let s = frames_out(h, a);
    let ev = tls(h, cfg, l, a).1;
    let data = l.out[0];
    let all = high_all(s.push(Fr { k: PacketKind::OneRtt, pn, now: 0, peer: arbitrary(), f: SpecFrame::Stream { stream_id: 0, offset: 0, data, fin: true } }));
    if all_acked(h, l, a, 0) && said(h, cfg, l, a, 0) && !reset_by(s, 0) && roomy_for(their_tp(ev), frames_in(h, a), 0, data.len(), all) {
        lemma_sent_after_all_acked(h, cfg, l, a, s, pn, to, data, all);
    }
    if id % 4 == 0 && all_acked(h, l, a, id) && !reset_by(s, id) && high(s, id) <= u64::MAX && times_in(
        frames_in(h, a),
        SpecFrame::StopSending { stream_id: id, error_code: c },
    ) > 0 {
        lemma_reset_after_all_acked(h, cfg, l, a, s, k, pn, to, id, c);
    }
    if find_pkt(pkts(h, a), PacketKind::Handshake, pn) matches Some(x) && x.to == to && x.counts && !too_old(h, a, x) {
        lemma_early_loss_counts(h, a, to, pn);
    }
    if !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && may_go(h, cfg, l, a) && hs_complete(h, cfg, l, a) && (id as int) < s.len()
        && s[id as int].f is HandshakeDone && ack_got(h, a, s[id as int].k, s[id as int].pn) && (forall|i: int|
        0 <= i < s.len() && (#[trigger] s[i]).f is HandshakeDone ==> is_lost(a, s[i].k, s[i].pn)) {
        crate::critic::debt::lemma_acknowledged_is_owed(h, cfg, l, a, Some(c), id as int);
    }
    let m = pn as int;
    if m < a.len() && current_path(h, cfg, l, a.take(m)) == to && current_path(h, cfg, l, a.take(m + 1)) != to && current_path(h, cfg, l, a)
        == current_path(h, cfg, l, a.take(m + 1)) && validated(h, a, current_path(h, cfg, l, a)) && (forall|n: int, b: bool|
        m <= n < a.len() ==> !#[trigger] challenged(h, a, n, to, b)) {
        crate::critic::debt::lemma_left_path_unasked(h, cfg, l, a, Some(c), m, to);
    }
    if stopped_by(s, id) {
        crate::critic::debt::lemma_lost_stop_forgotten(h, cfg, l, a, Some(c), id, 0);
    }
    if reset_by(s, id) && !carried_by(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id) && !stopped_by(
        frames_in(h, a),
        id,
    ) && !reset_by(frames_in(h, a), id) && !(rfc_request_stream(read_bytes(h, a, id), h3_read(a, id).1).1 matches Some(ReqError::Stream(_))) {
        crate::critic::debt::lemma_lost_reset_forgotten(h, cfg, l, a, Some(c), id, 0);
    }
    if our_seqs(s, frames_in(h, a)).len() >= their_tp(ev).active_connection_id_limit && !our_seqs(s, frames_in(h, a)).contains(id) {
        lemma_replacing_id_refused(h, cfg, l, a, s, k, pn, to, id, Seq::empty(), Seq::empty());
    }
}

} // verus!
