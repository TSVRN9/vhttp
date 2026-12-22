//! Serializability, stated on what clients saw: a transaction is the sequence of its calls with their results, and it is
//! legal at `m` if running it alone from `m` gives those very results. A database is strictly serializable when every
//! commit is legal at the committed map of that moment and turns it into `after`: the commit order is the serial order.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::bytes::*;

verus! {

/// One call inside a transaction, with its result.
pub ghost enum TxEv {
    Get(Bytes, Option<Bytes>),
    Scan(Bytes, Option<Bytes>, Seq<(Bytes, Bytes)>),
    Write(Write),
}

pub open spec fn lookup(m: KvMap, k: Bytes) -> Option<Bytes> {
    if m.contains_key(k) {
        Some(m[k])
    } else {
        None
    }
}

/// The map after the calls, started alone at `m`.
pub open spec fn after(m: KvMap, evs: Seq<TxEv>) -> KvMap
    decreases evs.len(),
{
    if evs.len() == 0 {
        m
    } else {
        let p = after(m, evs.drop_last());
        match evs.last() {
            TxEv::Write(w) => apply1(p, w),
            _ => p,
        }
    }
}

/// Every result is the one the calls would have had, started alone at `m`.
pub open spec fn legal(m: KvMap, evs: Seq<TxEv>) -> bool
    decreases evs.len(),
{
    evs.len() == 0 || {
        let p = after(m, evs.drop_last());
        &&& legal(m, evs.drop_last())
        &&& match evs.last() {
            TxEv::Get(k, r) => r == lookup(p, k),
            TxEv::Scan(lo, hi, s) => is_scan(s, p, lo, hi),
            TxEv::Write(_) => true,
        }
    }
}

/// The writes among the calls, in order.
pub open spec fn writes_of(evs: Seq<TxEv>) -> Seq<Write>
    decreases evs.len(),
{
    if evs.len() == 0 {
        Seq::empty()
    } else {
        match evs.last() {
            TxEv::Write(w) => writes_of(evs.drop_last()).push(w),
            _ => writes_of(evs.drop_last()),
        }
    }
}

pub proof fn lemma_after_writes(m: KvMap, evs: Seq<TxEv>)
    ensures
        after(m, evs) == apply(m, writes_of(evs)),
    decreases evs.len(),
{
    if evs.len() > 0 {
        lemma_after_writes(m, evs.drop_last());
        if let TxEv::Write(w) = evs.last() {
            let ws = writes_of(evs.drop_last());
            assert(ws.push(w).drop_last() =~= ws);
        }
    }
}

/// A run of committed transactions from `m`, in commit order.
pub open spec fn serial(m: KvMap, txs: Seq<Seq<TxEv>>) -> bool
    decreases txs.len(),
{
    txs.len() == 0 || (serial(m, txs.drop_last()) && legal(serial_end(m, txs.drop_last()), txs.last()))
}

pub open spec fn serial_end(m: KvMap, txs: Seq<Seq<TxEv>>) -> KvMap
    decreases txs.len(),
{
    if txs.len() == 0 {
        m
    } else {
        after(serial_end(m, txs.drop_last()), txs.last())
    }
}

} // verus!
