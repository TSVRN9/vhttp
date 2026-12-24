//! Where a step's new log entries come from: each packet from the datagram the step was given, taken up after the log it began
//! with, and each call of TLS under the step's own draw. So a caller that keeps the history of its datagrams and draws can say,
//! of every entry, which of them it names.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_held::*;
use super::qs_taken::*;
use super::qs_view::*;
use crate::glue::*;

verus! {

/// Entry `e`, logged in a step that began at `n` entries: a packet is `d`'s, a call of TLS drew `rt`, and no connection is born.
pub open spec fn heard(e: TlsCall, n: nat, d: Option<Seq<u8>>, rt: Seq<u8>) -> bool {
    match e {
        TlsCall::Got { d: x, seen, .. } => d == Some(x) && seen >= n,
        TlsCall::Bad { d: x, seen, .. } => d == Some(x) && seen >= n,
        TlsCall::Fed { rand, .. } => rand == rt,
        TlsCall::Born { .. } => false,
        _ => true,
    }
}

/// `b` is `a` and then what a step given the datagram `d`, if any, and TLS's draw `rt` logged.
#[verifier::opaque]
pub open spec fn log_by(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Option<Seq<u8>>, rt: Seq<u8>) -> bool {
    &&& log_ext(a, b)
    &&& forall|i: int| a.len() <= i < b.len() ==> heard(#[trigger] b[i], a.len(), d, rt)
}

/// `log` is that of a connection the client's datagram `d` opened, in a step that drew `rt` for TLS: it is born with the
/// Destination Connection ID of `d`'s first Initial (RFC 9001 §5.2), and its first packet is one for that ID (`first_entry`).
#[verifier::opaque]
pub open spec fn born_by(log: Seq<TlsCall>, d: Seq<u8>, rt: Seq<u8>) -> bool {
    crate::cids::initial_od(d) matches Some(od) && log_by(seq![TlsCall::Born { odcid: od }], log, Some(d), rt) && first_entry(log, od)
}

/// The datagram kept for a refeed (D13).
pub open spec fn stashed(v: SpecQuicServer) -> Option<Seq<u8>> {
    match v.stash {
        Some((d, _)) => Some(d),
        None => None,
    }
}

pub proof fn lemma_by_refl(a: Seq<TlsCall>, d: Option<Seq<u8>>, rt: Seq<u8>)
    ensures
        log_by(a, a, d, rt),
{
    reveal(log_by);
    lemma_ext_refl(a);
}

/// An entry of TLS's own.
pub proof fn lemma_by_push(a: Seq<TlsCall>, e: TlsCall, rt: Seq<u8>)
    requires
        heard(e, a.len(), None, rt),
    ensures
        log_by(a, a.push(e), None, rt),
{
    reveal(log_by);
    lemma_ext_push(a, e);
}

pub proof fn lemma_by_trans(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>, d: Option<Seq<u8>>, rt: Seq<u8>)
    requires
        log_by(a, b, d, rt) || log_by(a, b, None, rt),
        log_by(b, c, d, rt) || log_by(b, c, None, rt),
    ensures
        log_by(a, c, d, rt),
{
    reveal(log_by);
    lemma_ext_trans(a, b, c);
    assert forall|i: int| a.len() <= i < c.len() implies heard(#[trigger] c[i], a.len(), d, rt) by {
        reveal(log_ext);
        if i < b.len() {
            assert(c[i] == b[i]);
        }
    }
}

/// A longer log begins with the same packet.
pub proof fn lemma_first_by(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Option<Seq<u8>>, rt: Seq<u8>, od: Seq<u8>)
    requires
        first_entry(a, od),
        log_by(a, b, d, rt) || log_by(a, b, None, rt),
    ensures
        first_entry(b, od),
{
    reveal(first_entry);
    reveal(log_by);
    reveal(log_ext);
    assert(b[1] == a[1]);
}

/// The entries of a datagram.
pub proof fn lemma_rx_by(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>, rt: Seq<u8>)
    requires
        rx_ext(a, b, d),
    ensures
        log_by(a, b, Some(d), rt),
{
    reveal(rx_ext);
    reveal(log_by);
    assert forall|i: int| a.len() <= i < b.len() implies heard(#[trigger] b[i], a.len(), Some(d), rt) by {
        assert(rx_from(b[i], d));
    }
}

} // verus!
