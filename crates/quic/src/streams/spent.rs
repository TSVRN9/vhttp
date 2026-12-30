//! **A peer with no credit left was given more, unless something of it waits** (RFC 9000 §4.2: a receiver does not wait to be asked).
//! Where no stream lags (`recv_stream::lagging`: no gap, and no byte delivered that the application has not taken), the peer's count of
//! the connection's credit is below the largest limit it was told or will be (`wf_spent`); of one stream, `recv_stream::spent_ok`, in
//! `entry_ok`. So an update that `master::owes_data` or `owes_stream_data` asks for is always sent or waiting to be.
//! It holds because every byte taken after the peer used all its credit raises the limit (`RecvCredit::lemma_consumed_room`), and a frame
//! that raises the count leaves a gap or hands bytes over.
use super::*;
use vstd::prelude::*;

verus! {

pub(super) open spec fn entry_lags(e: Entry) -> bool {
    e.recv matches Some(r) && lagging(r.rfc())
}

/// No stream lags.
pub(super) open spec fn none_lags(entries: Seq<Entry>) -> bool {
    forall|i: int| 0 <= i < entries.len() ==> !entry_lags(#[trigger] entries[i])
}

/// `Streams::wf`'s credit of the peer: `counted` of it used.
#[verifier::opaque]
pub(super) open spec fn wf_spent(entries: Seq<Entry>, cr: RecvCredit, counted: u64) -> bool {
    none_lags(entries) && counted > 0 ==> counted < cr.advertised() || cr.advertised() == cr.cap_spec()
}

/// One entry replaced by one that lags if it did, the credit and its use as they were.
pub(super) proof fn lemma_spent_update(a: Seq<Entry>, i: int, ne: Entry, cr: RecvCredit, counted: u64)
    requires
        wf_spent(a, cr, counted),
        0 <= i < a.len(),
        entry_lags(a[i]) ==> entry_lags(ne),
    ensures
        wf_spent(a.update(i, ne), cr, counted),
{
    reveal(wf_spent);
    let b = a.update(i, ne);
    if none_lags(b) {
        assert forall|k: int| 0 <= k < a.len() implies !entry_lags(#[trigger] a[k]) by {
            assert(!entry_lags(b[k]));
        }
    }
}

/// A frame to entry `i`: the stream lags, or retired `dt` of credit, or neither lagged before nor counts more.
pub(super) proof fn lemma_spent_fed(a: Seq<Entry>, i: int, ne: Entry, cr0: RecvCredit, cr1: RecvCredit, c0: u64, c1: u64, dt: u64)
    requires
        wf_spent(a, cr0, c0),
        cr1.wf(),
        cr1.advertised() >= cr0.advertised(),
        cr1.cap_spec() == cr0.cap_spec(),
        dt > 0 ==> c1 < cr1.advertised() || cr1.advertised() == cr1.cap_spec(),
        0 <= i < a.len(),
        entry_lags(ne) || dt > 0 || !entry_lags(a[i]) && c1 == c0,
    ensures
        wf_spent(a.update(i, ne), cr1, c1),
{
    reveal(wf_spent);
    cr1.lemma_wf();
    let b = a.update(i, ne);
    if none_lags(b) && c1 > 0 {
        assert(!entry_lags(b[i]));
        if dt == 0 {
            assert forall|k: int| 0 <= k < a.len() implies !entry_lags(#[trigger] a[k]) by {
                assert(k != i ==> !entry_lags(b[k]));
            }
        }
    }
}

/// An entry more.
pub(super) proof fn lemma_spent_insert(a: Seq<Entry>, r: int, e: Entry, cr: RecvCredit, counted: u64)
    requires
        wf_spent(a, cr, counted),
        0 <= r <= a.len(),
    ensures
        wf_spent(a.insert(r, e), cr, counted),
{
    reveal(wf_spent);
    let b = a.insert(r, e);
    if none_lags(b) {
        assert forall|k: int| 0 <= k < a.len() implies !entry_lags(#[trigger] a[k]) by {
            let m = if k < r { k } else { k + 1 };
            assert(!entry_lags(b[m]));
        }
    }
}

/// An entry that does not lag gone.
pub(super) proof fn lemma_spent_remove(a: Seq<Entry>, i: int, cr: RecvCredit, counted: u64)
    requires
        wf_spent(a, cr, counted),
        0 <= i < a.len(),
        !entry_lags(a[i]),
    ensures
        wf_spent(a.remove(i), cr, counted),
{
    reveal(wf_spent);
    let b = a.remove(i);
    if none_lags(b) {
        assert forall|k: int| 0 <= k < a.len() implies !entry_lags(#[trigger] a[k]) by {
            if k != i {
                let m = if k < i { k } else { k - 1 };
                assert(!entry_lags(b[m]));
            }
        }
    }
}

/// An update sent, or one queued that is no smaller.
pub(super) proof fn lemma_spent_told(a: Seq<Entry>, cr0: RecvCredit, cr1: RecvCredit, counted: u64)
    requires
        wf_spent(a, cr0, counted),
        cr1.wf(),
        cr1.advertised() >= cr0.advertised(),
        cr1.cap_spec() == cr0.cap_spec(),
    ensures
        wf_spent(a, cr1, counted),
{
    reveal(wf_spent);
    cr1.lemma_wf();
}

/// A stream that ended and was taken whole does not lag.
pub(super) proof fn lemma_done_lags_not(e: Entry, rxb: u64, rxu: u64)
    requires
        entry_ok(e, rxb, rxu),
        e.recv matches Some(r) ==> terminal(r.rfc().state) && recv_queued(r.rfc()).len() == 0,
    ensures
        !entry_lags(e),
{
    if let Some(r) = e.recv {
        let s = r.rfc();
        lemma_recv_inv(r.id_spec(), r.window_spec(), r.trace());
        assert(data_of(recv_queued(s)) =~= Seq::<u8>::empty());
        if s.state is DataRead {
            let m = rfc_received(s.ins);
            assert(!m.contains_key(s.high));
            lemma_contiguous_le(m, s.high);
        }
    }
}

} // verus!
