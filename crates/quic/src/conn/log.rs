//! What `wf` says of the ghost log.

use super::*;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::log_frames;
#[cfg(verus_keep_ghost)]
use crate::api_spec::grants::{end_on, lemma_high_cat, lemma_high_le, lemma_on_where, on_stream, rfc_high};
#[cfg(verus_keep_ghost)]
use crate::api_spec::sent_log::{reset_of, same_code, resets_ok, unblocked};

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed};

/// The `Sent` sizes of an amplification trace, in order.
pub open spec fn sent_entries(t: Seq<AmpEv>) -> Seq<nat>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        match t.last() {
            AmpEv::Sent(n) => sent_entries(t.drop_last()).push(n),
            _ => sent_entries(t.drop_last()),
        }
    }
}

/// The lengths of the datagrams logged on path `q`, in order.
pub open spec fn log_sends(log: Seq<SpecOutDatagram>, q: PathId) -> Seq<nat>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else if log.last().path == q {
        log_sends(log.drop_last(), q).push(out_datagram_len(log.last()))
    } else {
        log_sends(log.drop_last(), q)
    }
}

/// The packet numbers of the packets of kind `k`, in order.
pub open spec fn packets_pns(s: Seq<SpecOutPacket>, k: PacketKind) -> Seq<u64>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s.last().kind == k {
        packets_pns(s.drop_last(), k).push(s.last().pn)
    } else {
        packets_pns(s.drop_last(), k)
    }
}

/// The packet numbers of space `k` across the log, in order.
pub open spec fn log_pns(log: Seq<SpecOutDatagram>, k: PacketKind) -> Seq<u64>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        log_pns(log.drop_last(), k) + packets_pns(log.last().packets, k)
    }
}

/// Nothing in the packet but an ACK and padding.
pub open spec fn only_acks(p: SpecOutPacket) -> bool {
    forall|j: int| 0 <= j < p.frames.len() ==> #[trigger] p.frames[j] is Ack || p.frames[j] is Padding
}

/// `p`, of space `k`, opens with an ACK of every packet number `r` had not reported.
pub open spec fn ack_tells(p: SpecOutPacket, k: PacketKind, r: RecvPns) -> bool {
    &&& p.kind == k
    &&& p.frames.len() > 0
    &&& p.frames[0] matches SpecFrame::Ack(a) && forall|u: u64| #[trigger] r.unreported().contains(u) ==> ack_contains(a, u)
}

/// What sending the packets `s` does to space `k`'s receive state, `r0` before and `r1` after: nothing, or they carry
/// an ACK of all it had not reported. So no owed ACK is forgotten without being sent (then `acks_later` bounds its
/// delay). A packet of nothing but an ACK needs an ack-eliciting packet received since the last ACK, and leaves none.
//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# Since packets containing only ACK frames are not congestion
//# controlled, an endpoint MUST NOT send more than one such packet in
//# response to receiving an ack-eliciting packet.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# An endpoint MUST NOT send a non-ack-eliciting packet in response to a
//# non-ack-eliciting packet, even if there are packet gaps that precede
//# the received packet.
#[verifier::opaque]
pub open spec fn acks_told(r0: RecvPns, r1: RecvPns, k: PacketKind, s: Seq<SpecOutPacket>) -> bool {
    &&& r1 == r0 || {
        &&& !r1.ack_only_allowed_spec()
        &&& r1.unreported() == Set::<u64>::empty()
        &&& exists|i: int| 0 <= i < s.len() && ack_tells(#[trigger] s[i], k, r0)
    }
    &&& forall|i: int| 0 <= i < s.len() && (#[trigger] s[i]).kind == k && only_acks(s[i]) ==> r0.ack_only_allowed_spec()
}

/// Packets none of which is a lone ACK of `k`, and a receive state left alone.
pub proof fn lemma_told_same(r: RecvPns, k: PacketKind, s: Seq<SpecOutPacket>)
    requires
        forall|i: int| 0 <= i < s.len() && (#[trigger] s[i]).kind == k ==> !only_acks(s[i]),
    ensures
        acks_told(r, r, k, s),
{
    reveal(acks_told);
}

/// `p` joins `s`: at most one lone ACK, since one leaves none allowed.
pub proof fn lemma_told_push(r0: RecvPns, rc: RecvPns, r1: RecvPns, k: PacketKind, s: Seq<SpecOutPacket>, p: SpecOutPacket)
    requires
        acks_told(r0, rc, k, s),
        acks_told(rc, r1, k, seq![p]),
    ensures
        acks_told(r0, r1, k, s.push(p)),
{
    reveal(acks_told);
    let t = s.push(p);
    let one = seq![p];
    assert(one[0] == p);
    assert(t[s.len() as int] == p);
    if rc != r0 {
        let i = choose|i: int| 0 <= i < s.len() && ack_tells(#[trigger] s[i], k, r0);
        assert(ack_tells(t[i], k, r0));
    } else if r1 != r0 {
        assert(ack_tells(t[s.len() as int], k, r0));
    }
    assert forall|i: int| 0 <= i < t.len() && (#[trigger] t[i]).kind == k && only_acks(t[i]) implies r0.ack_only_allowed_spec() by {
        if i < s.len() {
            assert(t[i] == s[i]);
        } else {
            assert(one[0].kind == k && only_acks(one[0]));
        }
    }
}

/// Only the packets' kinds and frames are read: padding changes neither.
pub proof fn lemma_told_padded(r0: RecvPns, r1: RecvPns, k: PacketKind, s: Seq<SpecOutPacket>, t: Seq<SpecOutPacket>)
    requires
        acks_told(r0, r1, k, s),
        t.len() == s.len(),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] t[i]).kind == s[i].kind && t[i].frames == s[i].frames,
    ensures
        acks_told(r0, r1, k, t),
{
    reveal(acks_told);
    if r1 != r0 {
        let i = choose|i: int| 0 <= i < s.len() && ack_tells(#[trigger] s[i], k, r0);
        assert(ack_tells(t[i], k, r0));
    }
    assert forall|i: int| 0 <= i < t.len() && (#[trigger] t[i]).kind == k && only_acks(t[i]) implies r0.ack_only_allowed_spec() by {
        assert(s[i].kind == k && only_acks(s[i]));
    }
}

/// No frame of `fs` carries stream data or a final size, or reports a limit reached.
pub open spec fn no_stream_data(fs: Seq<SpecFrame>) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> !(#[trigger] fs[j] is Stream) && !(fs[j] is ResetStream) && !is_blocked(fs[j])
}

/// Every STREAM frame of `fs` ends within its stream's bytes sent, which are within the peer's limits in `st` (`tx_ok`;
/// their sum within MAX_DATA is `Streams::wf`), and a RESET_STREAM's final size is its stream's bytes sent. No streams, no
/// stream data.
#[verifier::opaque]
pub open spec fn frames_within(st: Option<Streams>, fs: Seq<SpecFrame>) -> bool {
    match st {
        Some(x) => forall|j: int| 0 <= j < fs.len() ==> tx_ok(x, #[trigger] fs[j]),
        None => no_stream_data(fs),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# Senders MUST NOT send data in excess of either limit.
/// The packets `s` stay within the peer's flow control limits as the streams `st` hold them after the send.
#[verifier::opaque]
pub open spec fn within_limits(st: Option<Streams>, s: Seq<SpecOutPacket>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> frames_within(st, (#[trigger] s[i]).frames)
}

pub proof fn lemma_no_data_within(st: Option<Streams>, fs: Seq<SpecFrame>)
    requires
        no_stream_data(fs),
    ensures
        frames_within(st, fs),
{
    reveal(frames_within);
}

/// A long-header packet carries no stream data, so any streams' limits hold for it.
pub proof fn lemma_long_within(st: Option<Streams>, s: Seq<SpecOutPacket>)
    requires
        forall|i: int| 0 <= i < s.len() ==> !((#[trigger] s[i]).kind is OneRtt) && frames_sendable(s[i].frames, s[i].kind),
    ensures
        within_limits(st, s),
{
    reveal(within_limits);
    assert forall|i: int| 0 <= i < s.len() implies frames_within(st, (#[trigger] s[i]).frames) by {
        let fs = s[i].frames;
        assert forall|j: int| 0 <= j < fs.len() implies !(#[trigger] fs[j] is Stream) && !(fs[j] is ResetStream) && !is_blocked(fs[j]) by {
            assert(frame_permitted(spec_frame_type(fs[j]), s[i].kind));
            if let SpecFrame::Stream { offset, fin, .. } = fs[j] {
                lemma_stream_type_bits(if offset > 0 { 4 } else { 0 }, if fin { 1 } else { 0 });
            }
        }
        lemma_no_data_within(st, fs);
    }
}

pub proof fn lemma_within_push(st: Option<Streams>, s: Seq<SpecOutPacket>, p: SpecOutPacket)
    requires
        within_limits(st, s),
        frames_within(st, p.frames),
    ensures
        within_limits(st, s.push(p)),
{
    reveal(within_limits);
    let t = s.push(p);
    assert forall|i: int| 0 <= i < t.len() implies frames_within(st, (#[trigger] t[i]).frames) by {
        if i < s.len() {
            assert(t[i] == s[i]);
        }
    }
}

/// The bytes sent on stream `id`, as `st` counts them.
pub open spec fn sent_on(st: Option<Streams>, id: u64) -> nat {
    match st {
        Some(s) if s.ends_spec().contains_key(id) => s.ends_spec()[id],
        _ => 0,
    }
}

/// `st` counts what stream `id` sent.
pub open spec fn sent_known(st: Option<Streams>, id: u64) -> bool {
    st matches Some(s) && s.ends_spec().contains_key(id)
}

/// `within_limits`' packets are on streams `st` counts.
pub proof fn lemma_within_known(st: Option<Streams>, s: Seq<SpecOutPacket>, id: u64)
    requires
        within_limits(st, s),
        st matches Some(x) ==> x.wf(),
        on_stream(packets_frames(s), id),
    ensures
        sent_known(st, id),
{
    lemma_pkts_within(st, s);
    reveal(frames_within);
    let i = lemma_on_where(packets_frames(s), id);
    let f = packets_frames(s)[i];
    if let Some(x) = st {
        x.lemma_send_limits();
        assert(tx_ok(x, f));
        assert(x.tx_part(id) is Some ==> x.ends_spec().contains_key(id));
    }
}

/// `within_limits`' packets end within what `st` counts sent.
pub proof fn lemma_within_high(st: Option<Streams>, s: Seq<SpecOutPacket>, id: u64)
    requires
        within_limits(st, s),
        st matches Some(x) ==> x.wf(),
    ensures
        rfc_high(packets_frames(s), id) <= sent_on(st, id),
    decreases s.len(),
{
    if s.len() > 0 {
        reveal(within_limits);
        reveal(frames_within);
        let q = s.drop_last();
        let fs = s.last().frames;
        assert forall|i: int| 0 <= i < q.len() implies frames_within(st, (#[trigger] q[i]).frames) by {
            assert(q[i] == s[i]);
        }
        lemma_within_high(st, q, id);
        assert(frames_within(st, s[s.len() - 1].frames));
        if let Some(x) = st {
            x.lemma_send_limits();
            assert forall|i: int| 0 <= i < fs.len() implies end_on(#[trigger] fs[i], id) <= sent_on(st, id) by {
                assert(tx_ok(x, fs[i]));
                assert(x.tx_part(id) is Some ==> x.ends_spec().contains_key(id));
            }
        }
        lemma_high_le(fs, id, sent_on(st, id));
        lemma_high_cat(packets_frames(q), fs, id);
    }
}

/// Every RESET_STREAM of `fs` is of a stream `st` has reset, with its code.
#[verifier::opaque]
pub open spec fn resets_of(st: Option<Streams>, fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i] matches SpecFrame::ResetStream { stream_id, error_code, .. } ==> (st matches Some(s) && s.send_reset(
        stream_id,
    ) && s.reset_code(stream_id) == Some(error_code)))
}

/// A frame of one of the packets is a frame of theirs.
pub proof fn lemma_pkts_has(s: Seq<SpecOutPacket>, m: int, n: int) -> (i: int)
    requires
        0 <= m < s.len(),
        0 <= n < s[m].frames.len(),
    ensures
        0 <= i < packets_frames(s).len(),
        packets_frames(s)[i] == s[m].frames[n],
    decreases s.len(),
{
    let q = s.drop_last();
    if m == s.len() - 1 {
        packets_frames(q).len() + n
    } else {
        assert(q[m] == s[m]);
        lemma_pkts_has(q, m, n)
    }
}

/// `within_limits` of each frame of the packets.
pub proof fn lemma_pkts_within(st: Option<Streams>, s: Seq<SpecOutPacket>)
    requires
        within_limits(st, s),
    ensures
        frames_within(st, packets_frames(s)),
    decreases s.len(),
{
    reveal(frames_within);
    if s.len() > 0 {
        let q = s.drop_last();
        assert(within_limits(st, q)) by {
            reveal(within_limits);
            assert forall|i: int| 0 <= i < q.len() implies frames_within(st, (#[trigger] q[i]).frames) by {
                assert(q[i] == s[i]);
            }
        }
        lemma_pkts_within(st, q);
        assert(frames_within(st, s[s.len() - 1].frames)) by {
            reveal(within_limits);
        }
    }
}

/// The largest offset grows with the frames.
proof fn lemma_high_take(fs: Seq<SpecFrame>, i: int, id: u64)
    requires
        0 <= i <= fs.len(),
    ensures
        rfc_high(fs.take(i), id) <= rfc_high(fs, id),
{
    assert(fs.take(i) + fs.skip(i) =~= fs);
    lemma_high_cat(fs.take(i), fs.skip(i), id);
}

/// `parts::wf_sent` over a datagram logged with every frame owed. A reset stream sent no data since the last one, so its
/// RESET_STREAM's final size, the bytes sent, is how far the log reaches.
pub(super) proof fn lemma_sent_push(
    st: Option<Streams>,
    log: Seq<SpecOutDatagram>,
    d: SpecOutDatagram,
    polled: Seq<SpecFrame>,
    owe: Seq<SpecFrame>,
    polled1: Seq<SpecFrame>,
    owe1: Seq<SpecFrame>,
    no_peer_tp: bool,
)
    requires
        parts::wf_sent(st, log, polled, owe, no_peer_tp),
        parts::wf_ends(st, log, no_peer_tp),
        st matches Some(s) ==> s.wf(),
        within_limits(st, d.packets),
        owe.len() == 0 || polled_placed(polled, d),
        owe1.len() == 0,
    ensures
        parts::wf_sent(st, log.push(d), polled1, owe1, no_peer_tp),
{
    assert(unblocked(log_frames(log.push(d)))) by {
        reveal(parts::wf_sent);
        let (a, b) = (log_frames(log), packets_frames(d.packets));
        assert(log.push(d).drop_last() =~= log);
        lemma_pkts_within(st, d.packets);
        reveal(frames_within);
        assert forall|i: int| 0 <= i < (a + b).len() implies !is_blocked(#[trigger] (a + b)[i]) by {
            if i < a.len() {
                assert((a + b)[i] == a[i]);
            } else {
                assert((a + b)[i] == b[i - a.len()]);
                if let Some(s) = st {
                    assert(tx_ok(s, b[i - a.len()]));
                }
            }
        }
    }
    reveal(parts::wf_sent);
    reveal(parts::wf_ends);
    reveal(resets_of);
    let (a, b) = (log_frames(log), packets_frames(d.packets));
    let fs = log_frames(log.push(d));
    assert(log.push(d).drop_last() =~= log);
    assert(fs == a + b);
    lemma_pkts_within(st, d.packets);
    reveal(frames_within);
    if let Some(s) = st {
        s.lemma_send_limits();
        // A STREAM frame owed is in the datagram.
        assert forall|j: u64, m: nat| #[trigger] data_to(owe, j, m) implies data_to(b, j, m) by {
            let i = choose|i: int| 0 <= i < owe.len() && (#[trigger] owe[i] matches SpecFrame::Stream { stream_id, offset, data, .. } && stream_id
                == j && m <= offset + data.len());
            let q = choose|q: int| 0 <= q < polled.len() && polled[q] == owe[i];
            lemma_polled_in(polled, d);
            assert(frame_in_datagram(d, polled[q]));
            let (x, y) = choose|x: int, y: int|
                0 <= x < d.packets.len() && 0 <= y < d.packets[x].frames.len() && #[trigger] d.packets[x].frames[y] == polled[q];
            let k = lemma_pkts_has(d.packets, x, y);
            assert(b[k] == owe[i]);
        }
        assert forall|j: u64| #[trigger] sent_up_to(s, j) <= rfc_high(fs, j) by {
            lemma_high_cat(a, b, j);
            if data_to(owe, j, sent_up_to(s, j)) {
                assert(data_to(b, j, sent_up_to(s, j)));
                lemma_data_high(b, j, sent_up_to(s, j));
            }
        }
        assert forall|i: int| 0 <= i < fs.len() implies (#[trigger] fs[i] matches SpecFrame::ResetStream { stream_id, final_size, .. } ==> final_size
            == rfc_high(fs.take(i), stream_id)) by {
            if i < a.len() {
                assert(fs[i] == a[i] && fs.take(i) =~= a.take(i));
            } else if let SpecFrame::ResetStream { stream_id: id, final_size, .. } = fs[i] {
                let k = i - a.len();
                assert(fs[i] == b[k]);
                assert(tx_ok(s, b[k]));
                assert(s.tx_part(id) is Some ==> s.ends_spec().contains_key(id));
                assert(final_size == sent_up_to(s, id));
                // No data owed: a STREAM frame in the datagram is of a stream not reset.
                if data_to(owe, id, sent_up_to(s, id)) {
                    assert(data_to(b, id, sent_up_to(s, id)));
                    let z = choose|z: int| 0 <= z < b.len() && (#[trigger] b[z] matches SpecFrame::Stream { stream_id, offset, data, .. } && stream_id
                        == id && sent_up_to(s, id) <= offset + data.len());
                    assert(tx_ok(s, b[z]));
                }
                assert(fs.take(i) =~= a + b.take(k));
                lemma_high_cat(a, b.take(k), id);
                lemma_high_take(b, k, id);
                lemma_within_high(st, d.packets, id);
                assert(rfc_high(a, id) <= sent_on(st, id));
            }
        }
        assert forall|i: int, k: int| 0 <= k < i < fs.len() implies (#[trigger] fs[i] matches SpecFrame::Stream { stream_id, .. } ==> !reset_of(
            #[trigger] fs[k],
            stream_id,
        )) by {
            if i < a.len() {
                assert(fs[i] == a[i] && fs[k] == a[k]);
            } else if let SpecFrame::Stream { stream_id: id, .. } = fs[i] {
                assert(tx_ok(s, b[i - a.len()]));
                if k < a.len() {
                    assert(fs[k] == a[k]);
                } else {
                    assert(tx_ok(s, b[k - a.len()]));
                }
            }
        }
        assert forall|i: int| 0 <= i < fs.len() implies (#[trigger] fs[i] matches SpecFrame::ResetStream { stream_id, error_code, .. } ==> s.send_reset(stream_id)
            && s.reset_code(stream_id) == Some(error_code)) by {
            if i < a.len() {
                assert(fs[i] == a[i]);
            } else {
                assert(tx_ok(s, b[i - a.len()]));
            }
        }
        assert forall|i: int, k: int| 0 <= k < i < fs.len() implies same_code(#[trigger] fs[k], #[trigger] fs[i]) by {}
    } else {
        assert forall|i: int| a.len() <= i < fs.len() implies !(#[trigger] fs[i] is ResetStream) && !(fs[i] is Stream) by {
            assert(fs[i] == b[i - a.len()]);
        }
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] fs[i] == a[i] && fs.take(i) =~= a.take(i) by {}
    }
}

/// A frame that reaches `m` puts the largest offset there.
proof fn lemma_data_high(fs: Seq<SpecFrame>, j: u64, m: nat)
    requires
        data_to(fs, j, m),
    ensures
        m <= rfc_high(fs, j),
    decreases fs.len(),
{
    let i = choose|i: int| 0 <= i < fs.len() && (#[trigger] fs[i] matches SpecFrame::Stream { stream_id, offset, data, .. } && stream_id == j && m
        <= offset + data.len());
    let q = fs.drop_last();
    if i < q.len() {
        assert(q[i] == fs[i]);
        lemma_data_high(q, j, m);
    }
}

/// Padding changes no frame.
pub proof fn lemma_within_same(a: Option<Streams>, b: Option<Streams>, s: Seq<SpecOutPacket>, t: Seq<SpecOutPacket>)
    requires
        within_limits(a, s),
        b == a,
        t.len() == s.len(),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] t[i]).frames == s[i].frames,
    ensures
        within_limits(b, t),
{
    reveal(within_limits);
    reveal(frames_within);
    assert forall|i: int| 0 <= i < t.len() implies frames_within(b, (#[trigger] t[i]).frames) by {
        assert(frames_within(a, s[i].frames));
    }
}

/// Strictly increasing, and below `next` (the space's next packet number).
pub open spec fn pns_ok(s: Seq<u64>, next: u64) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]
    &&& forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] < next
}

/// The end of space `k`'s packet numbers. A space numbers its packets from 0 without a gap, and each of Initial and
/// Handshake has one key for its whole life, so its next number is the count of packets sealed under that key: it ends at
/// AEAD_AES_128_GCM's confidentiality limit. 1-RTT ends at 2^62 - 1 (RFC 9000 §12.3); its keys are counted by the key phase.
pub open spec fn pn_end(k: PacketKind) -> u64 {
    match k {
        PacketKind::OneRtt => PN_MAX,
        _ => AEAD_CONF_LIMIT,
    }
}

/// `pn_end`, executable.
pub fn pn_end_of(k: PacketKind) -> (r: u64)
    ensures
        r == pn_end(k),
{
    match k {
        PacketKind::OneRtt => PN_MAX,
        _ => AEAD_CONF_LIMIT,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.3
//# An endpoint MUST initiate a key update (Section 6) prior to exceeding
//# any limit set for the AEAD that is in use.
/// Over every datagram ever sent, at most the confidentiality limit of packets under the Initial key, and under the Handshake
/// key. Neither can be updated, so the connection ends first (`poll_transmit`).
pub open spec fn hs_sealed_ok(log: Seq<SpecOutDatagram>) -> bool {
    &&& log_pns(log, PacketKind::Initial).len() <= crate::api_spec::p4d::conf_limit()
    &&& log_pns(log, PacketKind::Handshake).len() <= crate::api_spec::p4d::conf_limit()
}

/// Strictly increasing numbers below `next` are at most `next` many.
pub proof fn lemma_pns_len(s: Seq<u64>, next: u64)
    requires
        pns_ok(s, next),
    ensures
        s.len() <= next,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert(forall|i: int| 0 <= i < t.len() ==> t[i] == s[i]);
        lemma_pns_len(t, s.last());
    }
}

/// Some active peer CID we have used is `c`. An unused one is held by no path, so `use_next()`
/// gives a new destination its own CID, and every CID we send with has its token in
/// `used_tokens()`.
pub open spec fn used_cid(e: Seq<PeerEntry>, c: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).1@ == c && e[i].3
}

/// `cid_updates` carries our CIDs only; `poll_cid_updates` adds the token updates.
pub open spec fn cids_only(s: Seq<CidUpdate>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] is Add || s[i] is Remove
}

/// The most updates `cid_updates` holds between polls. An `Add` goes out per CID we issue
/// and a `Remove` per CID the peer retires (RFC 9000 §5.1.1, §19.16), at most `ISSUE_CAP_LIFETIME` each over the
/// connection's life. Add the original DCID's `Add` at accept and its `Remove` when the Initial keys go
/// (`cid_upd_room`). The queue is reserved at this capacity (`accept`), and `poll_cid_updates` empties it without
/// releasing the buffer.
pub const CID_UPDATES_CAP: usize = 2 + 2 * ISSUE_CAP_LIFETIME;

/// What bounds `cid_updates`' length: the original DCID's `Add` and, while Initial keys live, its pending `Remove`
/// (1, then 2 once it is pushed); an `Add` per sequence number issued; a `Remove` per one retired (issued, not active).
pub open spec fn cid_upd_room(live_i: bool, l: LocalCids) -> int {
    (if live_i { 1int } else { 2int }) + 2 * l.next_seq_spec() - l.active_spec().len()
}

/// Each queued CID is at most `MAX_CID_LEN` bytes (the original DCID; ours are 8), so a payload fits its allocation.
pub open spec fn cid_payloads_ok(s: Seq<CidUpdate>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() && #[trigger] s[i] is Add ==> s[i]->Add_0@.len() <= MAX_CID_LEN
    &&& forall|i: int| 0 <= i < s.len() && #[trigger] s[i] is Remove ==> s[i]->Remove_0@.len() <= MAX_CID_LEN
}

/// No `AddToken` precedes a `RemoveToken`: otherwise a connection briefly holds more than
/// `PEER_CID_CAP` tokens, and with every connection at the cap `AddToken` fails at `MAX_TOKENS`.
pub open spec fn removes_before_adds(s: Seq<CidUpdate>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < s.len() && #[trigger] s[i] is AddToken ==> !(#[trigger] s[j] is RemoveToken)
}

/// Each token update in `s` is a real change from `before` to `after`.
pub open spec fn tokens_changed(s: Seq<CidUpdate>, before: Seq<[u8; 16]>, after: Seq<[u8; 16]>) -> bool {
    forall|i: int|
        0 <= i < s.len() ==> match #[trigger] s[i] {
            CidUpdate::RemoveToken(t) => before.contains(t) && !after.contains(t),
            CidUpdate::AddToken(t) => after.contains(t) && !before.contains(t),
            _ => true,
        }
}

/// `s` holds a token update for every change from `before` to `after`.
pub open spec fn tokens_covered(s: Seq<CidUpdate>, before: Seq<[u8; 16]>, after: Seq<[u8; 16]>) -> bool {
    &&& forall|i: int|
        0 <= i < before.len() && !after.contains(before[i]) ==> s.contains(
            CidUpdate::RemoveToken(#[trigger] before[i]),
        )
    &&& forall|i: int|
        0 <= i < after.len() && !before.contains(after[i]) ==> s.contains(
            CidUpdate::AddToken(#[trigger] after[i]),
        )
}

/// The reason phrase a close keeps: its first 64 bytes (`Lifecycle::enter_closing`'s cap).
pub open spec fn reason_cap(r: Seq<u8>) -> Seq<u8> {
    r.take(if r.len() > 64 { 64int } else { r.len() as int })
}

} // verus!
