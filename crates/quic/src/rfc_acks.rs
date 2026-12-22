//! ACK and RETIRE_CONNECTION_ID frames sent, over the packets received (`SpecConn::rx_log`) and the datagrams sent (`SpecConn::out_log`): every
//! packet number an ACK frame names had been received, in the same space, when the frame was sent (RFC 9000 §13.1), and every connection ID retired had been given,
//! or been told to be retired, by then (§5.1.2, §19.16).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::ack::ack_contains;
use crate::api_spec::conn_view::{RxPkt, SpecConn};
#[allow(unused_imports)]
use crate::cid::PeerCids;
#[cfg(verus_keep_ghost)]
use crate::datagram::SpecOutDatagram;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::sent_log::{acks_known, acks_sound, dgram_acks, dgram_retires, frames_retire, pkt_acks, retires_sound};
#[cfg(verus_keep_ghost)]
use crate::rfc_cids::{gave, gives, peer_tied, told_prior};
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{frames_of, pkt_frames, rx_of};
use crate::frame::SpecFrame;
use crate::payload::PacketKind;

verus! {

/// Packet `n` of space `k` was received and processed when at most `upto` datagrams had been sent.
pub open spec fn rx_by(l: Seq<RxPkt>, k: PacketKind, n: u64, upto: int) -> bool {
    exists|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind == k && l[j].p.pn == n && l[j].sent <= upto
}

/// Packet `n` of space `k` was received.
pub open spec fn rx_has(l: Seq<RxPkt>, k: PacketKind, n: u64) -> bool {
    exists|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind == k && l[j].p.pn == n
}

/// The spaces' received histories, `i`, `h` and `o`, hold numbers of packets of `l` only.
pub open spec fn got_in(l: Seq<RxPkt>, i: Set<u64>, h: Set<u64>, o: Set<u64>) -> bool {
    &&& forall|n: u64| #[trigger] i.contains(n) ==> rx_has(l, PacketKind::Initial, n)
    &&& forall|n: u64| #[trigger] h.contains(n) ==> rx_has(l, PacketKind::Handshake, n)
    &&& forall|n: u64| #[trigger] o.contains(n) ==> rx_has(l, PacketKind::OneRtt, n)
}

/// `got_in` of a connection.
pub open spec fn conn_got_in(v: SpecConn) -> bool {
    got_in(v.rx_log, v.v_recv(PacketKind::Initial).received_pns(), v.v_recv(PacketKind::Handshake).received_pns(),
        v.v_recv(PacketKind::OneRtt).received_pns())
}

/// Frame `f` gives us the connection ID `q`, or has us retire it.
pub open spec fn retires(f: SpecFrame, q: u64) -> bool {
    f matches SpecFrame::NewConnectionId { seq, retire_prior_to, .. } && (seq == q || q < retire_prior_to)
}

/// The client gave us the connection ID `q` (0: in its first packets), or told us to retire it, when at most `upto`
/// datagrams had been sent. No Retire Prior To is above its frame's sequence number, so `q` is none the client
/// must refuse (RFC 9000 §19.16).
pub open spec fn retire_by(l: Seq<RxPkt>, q: u64, upto: int) -> bool {
    q == 0 || exists|j: int, i: int| 0 <= j < l.len() && 0 <= i < l[j].p.frames.len() && retires(#[trigger] l[j].p.frames[i], q)
        && l[j].sent <= upto
}

/// Frame `f` of a packet of space `k`, sent after `m` datagrams, acknowledges only packets received by then, and retires
/// only a connection ID given or told to be retired by then.
pub open spec fn ack_after(l: Seq<RxPkt>, k: PacketKind, f: SpecFrame, m: int) -> bool {
    &&& f matches SpecFrame::Ack(a) ==> forall|n: u64| #[trigger] ack_contains(a, n) ==> rx_by(l, k, n, m)
    &&& f matches SpecFrame::RetireConnectionId(q) ==> retire_by(l, q, m)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
//# A packet MUST NOT be acknowledged until packet protection has been
//# successfully removed and all frames contained in the packet have been
//# processed.
/// Every ACK frame ever sent acknowledges only packets received, in its space, before it was sent, and every
/// RETIRE_CONNECTION_ID is for an ID given or told to be retired before.
#[verifier::opaque]
pub open spec fn acks_after(log: Seq<SpecOutDatagram>, l: Seq<RxPkt>) -> bool {
    forall|m: int, x: int, y: int|
        0 <= m < log.len() && 0 <= x < log[m].packets.len() && 0 <= y < log[m].packets[x].frames.len()
            ==> ack_after(l, log[m].packets[x].kind, #[trigger] log[m].packets[x].frames[y], m)
}

/// More packets received.
pub proof fn lemma_acks_after_rx(log: Seq<SpecOutDatagram>, l: Seq<RxPkt>, l2: Seq<RxPkt>)
    requires
        acks_after(log, l),
        l.len() <= l2.len() && l2.take(l.len() as int) == l,
    ensures
        acks_after(log, l2),
{
    reveal(acks_after);
    assert forall|m: int, x: int, y: int|
        0 <= m < log.len() && 0 <= x < log[m].packets.len() && 0 <= y < log[m].packets[x].frames.len() implies ack_after(
        l2,
        log[m].packets[x].kind,
        #[trigger] log[m].packets[x].frames[y],
        m,
    ) by {
        let (k, f) = (log[m].packets[x].kind, log[m].packets[x].frames[y]);
        assert(ack_after(l, k, f, m));
        if let SpecFrame::Ack(a) = f {
            assert forall|n: u64| #[trigger] ack_contains(a, n) implies rx_by(l2, k, n, m) by {
                assert(rx_by(l, k, n, m));
                let j = choose|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind == k && l[j].p.pn == n && l[j].sent <= m;
                assert(l2.take(l.len() as int)[j] == l2[j]);
            }
        }
        if let SpecFrame::RetireConnectionId(q) = f {
            assert(retire_by(l, q, m));
            if q != 0 {
                let (j, i) = choose|j: int, i: int| 0 <= j < l.len() && 0 <= i < l[j].p.frames.len() && retires(#[trigger] l[j].p.frames[i], q)
                    && l[j].sent <= m;
                assert(l2.take(l.len() as int)[j] == l2[j]);
                assert(retires(l2[j].p.frames[i], q));
            }
        }
    }
}

/// A frame of the packets `l` is one of some packet of it.
proof fn lemma_rx_frame(l: Seq<RxPkt>, i: int) -> (r: (int, int))
    requires
        0 <= i < rx_of(l).len(),
    ensures
        0 <= r.0 < l.len() && 0 <= r.1 < l[r.0].p.frames.len() && l[r.0].p.frames[r.1] == frames_of(rx_of(l))[i],
    decreases l.len(),
{
    let a = rx_of(l.drop_last());
    assert(l.len() > 0);
    if i < a.len() {
        let r = lemma_rx_frame(l.drop_last(), i);
        assert(rx_of(l)[i] == a[i]);
        r
    } else {
        assert(rx_of(l)[i] == pkt_frames(l.last())[i - a.len()]);
        (l.len() - 1, i - a.len())
    }
}

/// Some frame told us of the largest Retire Prior To.
proof fn lemma_told_at(g: Seq<SpecFrame>, q: u64) -> (i: int)
    requires
        q < told_prior(g),
    ensures
        0 <= i < g.len() && g[i] is NewConnectionId && q < g[i]->retire_prior_to,
    decreases g.len(),
{
    if g.last() is NewConnectionId && q < g.last()->retire_prior_to {
        g.len() - 1
    } else {
        lemma_told_at(g.drop_last(), q)
    }
}

/// What a tied record may retire, the client gave or told us to retire.
pub proof fn lemma_retire_told(cs: Seq<u8>, limit: u64, l: Seq<RxPkt>, p: PeerCids, q: u64, upto: int)
    requires
        peer_tied(cs, limit, frames_of(rx_of(l)), p),
        p.may_retire(q),
        forall|j: int| 0 <= j < l.len() ==> (#[trigger] l[j]).sent <= upto,
    ensures
        retire_by(l, q, upto),
{
    reveal(peer_tied);
    let g = frames_of(rx_of(l));
    if q < told_prior(g) {
        let i = lemma_told_at(g, q);
        let (j, n) = lemma_rx_frame(l, i);
        assert(retires(l[j].p.frames[n], q));
    } else if q != 0 {
        let x = p.received_cids()[q];
        assert(gave(cs, g, q, x.0, crate::rfc_cids::tok_view(x.1)));
        let t = crate::rfc_cids::tok_view(x.1);
        let i = choose|i: int| 0 <= i < g.len() && t is Some && gives(#[trigger] g[i], q, x.0, t->0);
        let (j, n) = lemma_rx_frame(l, i);
        assert(retires(l[j].p.frames[n], q));
    }
}

/// The datagram `d` sent, its ACK frames for packets in the received histories.
pub proof fn lemma_acks_after_tx(v: SpecConn, log0: Seq<SpecOutDatagram>, d: SpecOutDatagram)
    requires
        acks_after(log0, v.rx_log),
        v.out_log == log0.push(d),
        acks_known(v),
        conn_got_in(v),
        forall|x: int, y: int| 0 <= x < d.packets.len() && 0 <= y < d.packets[x].frames.len() ==> ((#[trigger] d.packets[x].frames[y]) matches
            SpecFrame::RetireConnectionId(q) ==> retire_by(v.rx_log, q, log0.len() as int)),
        forall|j: int| 0 <= j < v.rx_log.len() ==> (#[trigger] v.rx_log[j]).sent <= log0.len(),
    ensures
        acks_after(v.out_log, v.rx_log),
{
    reveal(acks_after);
    reveal(acks_known);
    let (log, l) = (v.out_log, v.rx_log);
    assert forall|m: int, x: int, y: int|
        0 <= m < log.len() && 0 <= x < log[m].packets.len() && 0 <= y < log[m].packets[x].frames.len() implies ack_after(
        l,
        log[m].packets[x].kind,
        #[trigger] log[m].packets[x].frames[y],
        m,
    ) by {
        let p = log[m].packets[x];
        let (k, f) = (p.kind, p.frames[y]);
        if m < log0.len() {
            assert(log[m] == log0[m]);
            assert(ack_after(l, log0[m].packets[x].kind, log0[m].packets[x].frames[y], m));
        } else if let SpecFrame::Ack(a) = f {
            assert(dgram_acks(log[m], v.v_recv(PacketKind::Initial).received_pns(), v.v_recv(PacketKind::Handshake).received_pns(),
                v.v_recv(PacketKind::OneRtt).received_pns()));
            assert(pkt_acks(p, v.v_recv(k).received_pns()));
            assert forall|n: u64| #[trigger] ack_contains(a, n) implies rx_by(l, k, n, m) by {
                assert(ack_contains(p.frames[y]->Ack_0, n));
                assert(rx_has(l, k, n));
                let j = choose|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind == k && l[j].p.pn == n;
                assert(l[j].sent <= m);
            }
        } else {
            assert(p.frames[y] == d.packets[x].frames[y]);
        }
    }
}

} // verus!
