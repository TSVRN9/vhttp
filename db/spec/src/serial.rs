//! What a transaction is, on what its client saw: the sequence of its calls with their results. It is legal at `m` if
//! running it alone from `m` gives those very results, and then turns `m` into `after(m, calls)`. `db_txn::history` says with
//! these two what a serial order of many transactions is.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::bytes::*;

verus! {

/// One call inside a transaction, with its result.
pub ghost enum TxEv {
    Get(Bytes, Option<Bytes>),
    Scan(Bytes, Option<Bytes>, Seq<(Bytes, Bytes)>),
    Write(Write),
    /// Every write after the first `n` calls is taken back. The answers given since stay given.
    Undo(nat),
}

/// The calls whose writes stand after an `Undo(n)` that follows `evs`.
pub open spec fn undone(evs: Seq<TxEv>, n: nat) -> Seq<TxEv> {
    if n < evs.len() {
        evs.take(n as int)
    } else {
        evs
    }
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
            TxEv::Undo(n) => after(m, undone(evs.drop_last(), n)),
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
            TxEv::Write(_) | TxEv::Undo(_) => true,
        }
    }
}

} // verus!
