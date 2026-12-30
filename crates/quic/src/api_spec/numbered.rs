//! RFC 9000 §12.3, §17.1: a connection skips no packet number. Of every state it reaches short of Closed (`conn_inv`): the packets
//! of each space, over every datagram it sent, have the numbers from 0 up to the space's next one, each once (`numbered`). So a space whose
//! numbers are used up has sent that many packets, and an end for want of a number shows in the log (`lemma_end_count`).
use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::conn_vocab::unfold::lemma_unfold_v_sent;
#[cfg(verus_keep_ghost)]
use super::conn_vocab::unfold::lemma_unfold_v_tx_live;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_pn_spent, conn_rec_kept, log_pns, packets_pns, pn_end, pns_built};
use crate::datagram::SpecOutDatagram;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# Subsequent packets sent in the same packet number
//# space MUST increase the packet number by at least one.
/// The numbers of space `k`'s packets sent are 0 up to its next one, in order and without a gap. Not said of a Closed connection, which
/// numbers nothing more: the poll that closes it for want of a number may have numbered packets that went nowhere.
#[verifier::opaque]
pub open spec fn numbered(v: SpecConn) -> bool {
    !(v.v_phase_spec() is Closed) ==> forall|k: PacketKind| pns_built(#[trigger] log_pns(v.out_log, k), 0, v.v_sent(k).next_pn_spec())
}

/// Nothing sent.
pub proof fn lemma_numbered_new(v: SpecConn)
    requires
        v.out_log.len() == 0,
        forall|k: PacketKind| #[trigger] v.v_sent(k).next_pn_spec() == 0,
    ensures
        numbered(v),
{
    reveal(numbered);
    assert forall|k: PacketKind| pns_built(#[trigger] log_pns(v.out_log, k), 0, v.v_sent(k).next_pn_spec()) by {
        assert(v.v_sent(k).next_pn_spec() == 0);
    }
}

/// A step that sends nothing.
pub proof fn lemma_numbered_kept(o: SpecConn, n: SpecConn)
    requires
        numbered(o),
        n.out_log == o.out_log,
        !(n.v_phase_spec() is Closed) ==> !(o.v_phase_spec() is Closed) && (n.v_tx_pns_same(o) || conn_rec_kept(o, n) || n.spaces == o.spaces),
    ensures
        numbered(n),
{
    reveal(numbered);
    reveal(conn_rec_kept);
    if !(n.v_phase_spec() is Closed) {
        assert forall|k: PacketKind| pns_built(#[trigger] log_pns(n.out_log, k), 0, n.v_sent(k).next_pn_spec()) by {
            lemma_unfold_v_sent(o, k);
            lemma_unfold_v_sent(n, k);
            assert(n.v_sent(k).next_pn_spec() == o.v_sent(k).next_pn_spec());
            assert(pns_built(log_pns(o.out_log, k), 0, o.v_sent(k).next_pn_spec()));
        }
    }
}

/// A datagram: its packets have the next numbers.
pub proof fn lemma_numbered_sent(o: SpecConn, n: SpecConn, d: SpecOutDatagram)
    requires
        numbered(o),
        !(o.v_phase_spec() is Closed),
        n.out_log == o.out_log.push(d),
        forall|k: PacketKind| pns_built(#[trigger] packets_pns(d.packets, k), o.v_sent(k).next_pn_spec(), n.v_sent(k).next_pn_spec()),
    ensures
        numbered(n),
{
    reveal(numbered);
    assert(n.out_log.drop_last() =~= o.out_log);
    assert forall|k: PacketKind| pns_built(#[trigger] log_pns(n.out_log, k), 0, n.v_sent(k).next_pn_spec()) by {
        assert(pns_built(log_pns(o.out_log, k), 0, o.v_sent(k).next_pn_spec()));
        assert(pns_built(packets_pns(d.packets, k), o.v_sent(k).next_pn_spec(), n.v_sent(k).next_pn_spec()));
        assert(log_pns(n.out_log, k) == log_pns(o.out_log, k) + packets_pns(d.packets, k));
    }
}

/// How many packets a space has sent at least, once it can number no packet more: a level's keys below 1-RTT seal 2^23 (RFC 9001
/// §6.6); a 1-RTT number needs more than four bytes (RFC 9000 §17.1) no sooner than 2^31 of them.
pub open spec fn spent_count(k: PacketKind) -> nat {
    match k {
        PacketKind::OneRtt => 0x8000_0000,
        _ => pn_end(k) as nat,
    }
}

/// Some space has sent so many packets, as `out` logs them.
pub open spec fn spent_all(out: Seq<SpecOutDatagram>) -> bool {
    exists|k: PacketKind| #[trigger] log_pns(out, k).len() >= spent_count(k)
}

/// What was sent stays sent.
pub proof fn lemma_spent_grown(a: Seq<SpecOutDatagram>, b: Seq<SpecOutDatagram>)
    requires
        crate::conn::log_grown(a, b),
    ensures
        spent_all(a) ==> spent_all(b),
{
    if spent_all(a) {
        let k = choose|k: PacketKind| #[trigger] log_pns(a, k).len() >= spent_count(k);
        lemma_pns_grown(a, b, k);
        assert(log_pns(b, k).len() >= spent_count(k));
    }
}

proof fn lemma_pns_grown(a: Seq<SpecOutDatagram>, b: Seq<SpecOutDatagram>, k: PacketKind)
    requires
        crate::conn::log_grown(a, b),
    ensures
        log_pns(a, k).len() <= log_pns(b, k).len(),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by {
            assert(b[i] == a[i]);
        }
        lemma_pns_grown(a, c, k);
    }
}

/// Of a view `v` whose space `k` can number no packet more.
pub proof fn lemma_no_pn_count(v: SpecConn, k: PacketKind)
    requires
        numbered(v),
        !(v.v_phase_spec() is Closed),
        v.v_no_pn(k),
    ensures
        log_pns(v.out_log, k).len() >= spent_count(k),
{
    reveal(numbered);
    reveal(SpecConn::v_no_pn);
    assert(pns_built(log_pns(v.out_log, k), 0, v.v_sent(k).next_pn_spec()));
    assert(pow2(32) == 0x1_0000_0000) by {
        vstd::arithmetic::power2::lemma2_to64();
    }
}

/// What a call that sends nothing keeps of a connection that is not open (`conn_rec_kept`): it does not open again, and while it closes, no
/// space in use goes, takes a number or hears of a larger acknowledged one. Transitive.
#[verifier::opaque]
pub open spec fn shut_kept(o: SpecConn, n: SpecConn) -> bool {
    !(o.v_phase_spec() is Open) ==> !(n.v_phase_spec() is Open) && (n.v_phase_spec() is Closing ==> o.v_phase_spec() is Closing
        && n.v_tx_frozen(o) && n.v_tx_pns_same(o))
}

pub proof fn lemma_shut_kept(o: SpecConn, n: SpecConn)
    requires
        crate::conn::conn_rec_kept(o, n),
    ensures
        shut_kept(o, n),
{
    reveal(shut_kept);
    reveal(crate::conn::conn_rec_kept);
}

/// The pump's step (`backlog_step`) moves no phase and no space.
pub proof fn lemma_shut_backlog(o: SpecConn, n: SpecConn)
    requires
        crate::api_spec::conn_step::conn_step_backlog_step(o, n),
    ensures
        shut_kept(o, n),
{
    reveal(shut_kept);
    SpecConn::lemma_backlog_tx(o, n);
}

/// Nor does a record processed (`count_record`).
pub proof fn lemma_shut_counted(o: SpecConn, n: SpecConn)
    requires
        crate::api_spec::conn_record::conn_step_counted(o, n),
    ensures
        shut_kept(o, n),
{
    reveal(shut_kept);
    SpecConn::lemma_counted_tx(o, n);
}

pub proof fn lemma_shut_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        shut_kept(a, b),
        shut_kept(b, c),
    ensures
        shut_kept(a, c),
{
    reveal(shut_kept);
    if !(a.v_phase_spec() is Open) && c.v_phase_spec() is Closing {
        assert forall|k: PacketKind| (#[trigger] c.v_sent(k)).largest_acked_spec() == a.v_sent(k).largest_acked_spec() && (a.v_tx_live(k)
            ==> c.v_tx_live(k)) by {
            assert(b.v_sent(k).largest_acked_spec() == a.v_sent(k).largest_acked_spec());
        }
        assert forall|k: PacketKind| #[trigger] c.v_sent(k).next_pn_spec() == a.v_sent(k).next_pn_spec() by {
            assert(b.v_sent(k).next_pn_spec() == a.v_sent(k).next_pn_spec());
        }
    }
}

/// So a closing connection that could number no packet in some space cannot after it.
pub proof fn lemma_dry_stays(o: SpecConn, n: SpecConn)
    requires
        shut_kept(o, n),
        o.v_phase_spec() is Closing && n.v_phase_spec() is Closing,
        o.v_pn_dry(),
    ensures
        n.v_pn_dry(),
{
    reveal(shut_kept);
    let k = choose|k: PacketKind| #[trigger] o.v_tx_live(k) && o.v_no_pn(k);
    assert(n.v_sent(k).largest_acked_spec() == o.v_sent(k).largest_acked_spec() && n.v_tx_live(k));
    assert(n.v_sent(k).next_pn_spec() == o.v_sent(k).next_pn_spec());
    super::conn_vocab::unfold::lemma_unfold_v_no_pn(o, k);
    super::conn_vocab::unfold::lemma_unfold_v_no_pn(n, k);
}

/// Space `k` could number no packet more, by the largest number acknowledged that `o` had, or that `n` has, and it took no number
/// between them; one in use.
pub open spec fn dry_space(o: SpecConn, n: SpecConn, k: PacketKind) -> bool {
    &&& o.v_no_pn(k) || n.v_no_pn(k) && n.v_sent(k).next_pn_spec() == o.v_sent(k).next_pn_spec()
    &&& !(k is OneRtt) ==> o.v_live(k) || n.v_live(k)
}

/// A poll that closes the connection found a space that had sent all it could number.
pub proof fn lemma_end_count(o: SpecConn, n: SpecConn)
    requires
        numbered(o),
        !(o.v_phase_spec() is Closed),
        n.v_phase_spec() is Closed,
        o.v_phase_spec() is Open ==> n.v_send_ends(o, false),
        !(o.v_phase_spec() is Open) ==> n.v_tx_pns_same(o),
        crate::conn::conn_tx_ended(o, n),
        crate::api_spec::conn_step::frame_poll_transmit(o, n),
    ensures
        spent_all(o.out_log),
        // which space: one in use that could number no packet more, by the largest number acknowledged that `o` had, or, of
        // an `o` not open, that `n` has; the space took no number
        exists|k: PacketKind| #[trigger] dry_space(o, n, k),
{
    super::conn_vocab::unfold::lemma_unfold_v_phase_spec(o);
    super::conn_vocab::unfold::lemma_unfold_v_phase_spec(n);
    if o.v_phase_spec() is Open {
        let k = choose|k: PacketKind| (o.v_tx_live(k) || n.v_tx_live(k)) && #[trigger] o.v_no_pn(k);
        lemma_no_pn_count(o, k);
        lemma_unfold_v_tx_live(o, k);
        lemma_unfold_v_tx_live(n, k);
        assert(dry_space(o, n, k));
    } else {
        let k = choose|k: PacketKind| #[trigger] conn_pn_spent(n, k);
        assert(n.v_sent(k).next_pn_spec() == o.v_sent(k).next_pn_spec());
        reveal(numbered);
        assert(pns_built(log_pns(o.out_log, k), 0, o.v_sent(k).next_pn_spec()));
        assert(pow2(32) == 0x1_0000_0000) by {
            vstd::arithmetic::power2::lemma2_to64();
        }
        assert(log_pns(o.out_log, k).len() >= spent_count(k));
        lemma_unfold_v_tx_live(n, k);
        super::conn_vocab::unfold::lemma_unfold_v_no_pn(n, k);
        assert(dry_space(o, n, k));
    }
}

/// What it refuses: a number passed over.
pub proof fn lemma_gap_rejects(v: SpecConn, k: PacketKind)
    requires
        !(v.v_phase_spec() is Closed),
        log_pns(v.out_log, k).len() < v.v_sent(k).next_pn_spec(),
    ensures
        !numbered(v),
{
    reveal(numbered);
    if numbered(v) {
        assert(pns_built(log_pns(v.out_log, k), 0, v.v_sent(k).next_pn_spec()));
    }
}

} // verus!
