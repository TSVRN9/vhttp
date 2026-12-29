//! Where each datagram of a life went, by its connection's log: `amps.rs` carries `outs_went` over each unit, so that what quic says of the
//! paths of two datagrams (`cid_hist::cid_reuse_ok`, RFC 9000 §9.5) is so of the addresses they went to (`one_road.rs`).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::amps::unsent_from;
use crate::exact::*;
use crate::heard::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::recs::addrs_grew;
use crate::theorem::*;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::{PathId, SpecOutDatagram};

verus! {

/// The datagram `x` is entry `k` of the log, and went to the address of the entry's path.
pub open spec fn went_at(h: Seq<Ev>, x: Act, log: Seq<SpecOutDatagram>, m: Map<PathId, Addr>, k: int) -> bool {
    &&& 0 <= k < log.len()
    &&& x matches Act::Sent { at, ps, .. } && ps == log[k].packets && m.contains_pair(log[k].path, ev_peer(h[at]))
}

/// So of every datagram sent.
#[verifier::opaque]
pub open spec fn outs_went(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>) -> bool {
    forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Sent ==> exists|k: int| #[trigger] went_at(h, a[i], c.out_log, m, k)
}

pub proof fn lemma_went_none(h: Seq<Ev>, c: SpecConn, m: Map<PathId, Addr>)
    ensures
        outs_went(h, Seq::empty(), c, m),
{
    reveal(outs_went);
}

/// A step that sends nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_went_fed(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: SpecConn, c2: SpecConn, m: Map<PathId, Addr>, m2: Map<PathId, Addr>)
    requires
        outs_went(h, a, c, m),
        a.is_prefix_of(b),
        unsent_from(b, a.len() as int),
        c2.out_log == c.out_log,
        addrs_grew(m, m2),
    ensures
        outs_went(h, b, c2, m2),
{
    reveal(outs_went);
    assert forall|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Sent implies exists|k: int| #[trigger] went_at(h, b[i], c2.out_log, m2, k) by {
        assert(i < a.len());
        assert(b.take(a.len() as int)[i] == b[i]);
        let k = choose|k: int| #[trigger] went_at(h, a[i], c.out_log, m, k);
        assert(m.contains_key(c.out_log[k].path));
        assert(went_at(h, b[i], c2.out_log, m2, k));
    }
}

/// The datagram `d`, sent to its path's address.
#[verifier::spinoff_prover]
pub proof fn lemma_went_sent(h: Seq<Ev>, a: Seq<Act>, x: Act, c: SpecConn, c2: SpecConn, d: SpecOutDatagram, m: Map<PathId, Addr>)
    requires
        outs_went(h, a, c, m),
        c2.out_log == c.out_log.push(d),
        x is Sent,
        x->Sent_ps == d.packets,
        m.contains_pair(d.path, ev_peer(h[x->Sent_at])),
    ensures
        outs_went(h, a.push(x), c2, m),
{
    reveal(outs_went);
    let b = a.push(x);
    assert forall|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Sent implies exists|k: int| #[trigger] went_at(h, b[i], c2.out_log, m, k) by {
        if i < a.len() {
            assert(b[i] == a[i]);
            let k = choose|k: int| #[trigger] went_at(h, a[i], c.out_log, m, k);
            assert(c2.out_log[k] == c.out_log[k]);
            assert(went_at(h, b[i], c2.out_log, m, k));
        } else {
            assert(went_at(h, x, c2.out_log, m, c.out_log.len() as int));
        }
    }
}

/// `outs_went` refuses a datagram that went elsewhere than its path.
pub proof fn lemma_went_rejects(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>, i: int)
    requires
        0 <= i < a.len(),
        a[i] is Sent,
        forall|p: PathId| #[trigger] m.contains_key(p) ==> m[p] != ev_peer(h[a[i]->Sent_at]),
    ensures
        !outs_went(h, a, c, m),
{
    reveal(outs_went);
    if outs_went(h, a, c, m) {
        let k = choose|k: int| #[trigger] went_at(h, a[i], c.out_log, m, k);
        assert(m.contains_key(c.out_log[k].path));
    }
}

} // verus!
