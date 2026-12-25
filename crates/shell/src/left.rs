//! Why a packet of a datagram given to an open connection was left out, in the words of its life's acts (master clause E4, `passed_over`): what
//! `quic::api_spec::refusals::dropped_for` says of the connection's two logs, said of the acts that the unit had done when the packet's turn came.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closing_frame::{lemma_took_last, took};
use crate::heard::*;
use crate::master::*;
use crate::master::opened::*;
use crate::outs::*;
use crate::record::*;
use crate::theorem::*;
use quic::api_spec::conn_view::RxPkt;
#[cfg(verus_keep_ghost)]
use quic::api_spec::refusals::*;
use quic::datagram::{PathId, SpecPlain};
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::marked_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::got_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_drops::marked;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// The connection `q`, whose life had done `a`, took a datagram and is then `n`, its life having done `b`: it sent nothing.
#[verifier::opaque]
pub open spec fn heard_on(h: Seq<Ev>, q: SpecQuicServer, n: SpecQuicServer, a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& a.is_prefix_of(b)
    &&& took(h, a, q.h3s.conn.rx_log) && took(h, b, n.h3s.conn.rx_log)
    &&& sent_as(a, q.h3s.conn.out_log) && sent_as(b, q.h3s.conn.out_log)
}

/// The connection's record of the packets it processed when packet `i` of the datagram had its turn.
pub open spec fn rx_then(q: SpecQuicServer, path: PathId, t: u64, ps: Seq<SpecPlain>, taken: Seq<bool>, i: int) -> Seq<RxPkt> {
    q.h3s.conn.rx_log + marked_pkts(path, t, q.h3s.conn.out_log.len(), ps, taken.take(i))
}

/// The packets that a datagram gave the logs, by the marks up to `i`.
pub open spec fn given_so_far(q: SpecQuicServer, n: SpecQuicServer, ps: Seq<SpecPlain>, taken: Seq<bool>) -> bool {
    &&& taken.len() == ps.len()
    &&& (q.h3s.conn.rx_log.map_values(|x: RxPkt| x.p) + marked(ps, taken)).is_prefix_of(n.h3s.conn.rx_log.map_values(|x: RxPkt| x.p))
}

pub proof fn lemma_marked_plain(path: PathId, t: u64, s: nat, ps: Seq<SpecPlain>, taken: Seq<bool>)
    ensures
        marked_pkts(path, t, s, ps, taken).map_values(|x: RxPkt| x.p) == marked(ps, taken),
    decreases taken.len(),
{
    let f = |x: RxPkt| x.p;
    if taken.len() == 0 {
        assert(marked_pkts(path, t, s, ps, taken).map_values(f) =~= marked(ps, taken));
    } else {
        let u = taken.drop_last();
        lemma_marked_plain(path, t, s, ps, u);
        assert(marked_pkts(path, t, s, ps, taken).map_values(f) =~= marked(ps, taken));
    }
}

pub proof fn lemma_marked_upto(ps: Seq<SpecPlain>, taken: Seq<bool>, i: int)
    requires
        0 <= i <= taken.len(),
    ensures
        marked(ps, taken.take(i)).is_prefix_of(marked(ps, taken)),
    decreases taken.len(),
{
    if i == taken.len() {
        assert(taken.take(i) =~= taken);
    } else {
        let u = taken.drop_last();
        lemma_marked_upto(ps, u, i);
        assert(u.take(i) =~= taken.take(i));
        assert(marked(ps, u).is_prefix_of(marked(ps, taken)));
    }
}

/// Fewer acts took fewer packets.
proof fn lemma_took_fewer(h: Seq<Ev>, b: Seq<Act>, x: int, y: int)
    requires
        0 <= x < y <= b.len(),
        b[x] is Opened,
    ensures
        got_pkts(raw(h, b.take(x))).len() < got_pkts(raw(h, b.take(y))).len(),
    decreases y,
{
    let c = b.take(y);
    assert(c.drop_last() =~= b.take(y - 1));
    assert(raw(h, c).drop_last() =~= raw(h, c.drop_last()));
    assert(raw(h, c).last() == raw1(h, b[y - 1]));
    if x < y - 1 {
        lemma_took_fewer(h, b, x, y - 1);
    }
}

/// The last of the acts by which the connection had processed the packets marked up to `i`.
#[verifier::spinoff_prover]
pub proof fn lemma_left_cut(h: Seq<Ev>, q: SpecQuicServer, n: SpecQuicServer, a: Seq<Act>, b: Seq<Act>, path: PathId, t: u64, ps: Seq<SpecPlain>, taken: Seq<bool>, i: int) -> (x: int)
    requires
        heard_on(h, q, n, a, b),
        given_so_far(q, n, ps, taken),
        0 <= i <= taken.len(),
    ensures
        a.len() <= x <= b.len(),
        took(h, b.take(x), rx_then(q, path, t, ps, taken, i)),
        sent_as(b.take(x), q.h3s.conn.out_log),
        x < b.len() ==> b[x] is Opened,
{
    reveal(heard_on);
    let f = |x: RxPkt| x.p;
    let (r0, r1) = (q.h3s.conn.rx_log, n.h3s.conn.rx_log);
    let r = rx_then(q, path, t, ps, taken, i);
    lemma_marked_plain(path, t, q.h3s.conn.out_log.len(), ps, taken.take(i));
    lemma_marked_upto(ps, taken, i);
    let e = r0.len() + marked(ps, taken.take(i)).len();
    assert(r.map_values(f) =~= r0.map_values(f) + marked(ps, taken.take(i)));
    assert(r1.take(e as int).map_values(f) =~= r.map_values(f)) by {
        let g = r0.map_values(f) + marked(ps, taken);
        assert forall|j: int| 0 <= j < e implies r1.map_values(f)[j] == #[trigger] r.map_values(f)[j] by {
            assert(g[j] == r1.map_values(f)[j]);
        }
    }
    let x = lemma_acts_cut(h, b, r1, e as int);
    let z = a.len() as int;
    assert(b.take(z) =~= a);
    if x < z {
        lemma_took_fewer(h, b, x, z);
        assert(false);
    }
    assert(sent_as(b.take(x), q.h3s.conn.out_log)) by {
        assert(b.take(x) =~= a + b.take(x).skip(z));
        assert(b =~= b.take(x) + b.skip(x));
        lemma_sents_more(a, b.take(x).skip(z));
        lemma_sents_more(b.take(x), b.skip(x));
        assert(sents(b.take(x)) =~= sents(a));
    }
    x
}

/// A number that the connection refused, by its logs then, was opened, or the record that the acts give has no room for it.
#[verifier::spinoff_prover]
pub proof fn lemma_left_number(h: Seq<Ev>, q: SpecQuicServer, n: SpecQuicServer, a: Seq<Act>, b: Seq<Act>, path: PathId, t: u64, ps: Seq<SpecPlain>, taken: Seq<bool>, i: int,
    k: PacketKind, pn: u64) -> (x: int)
    requires
        heard_on(h, q, n, a, b),
        given_so_far(q, n, ps, taken),
        0 <= i <= taken.len(),
        refused_for(rx_then(q, path, t, ps, taken, i), q.h3s.conn.out_log, k, pn),
    ensures
        a.len() <= x <= b.len(),
        was_opened(b.take(x), k, pn) || full_record(h, b.take(x), k, pn),
        x < b.len() ==> b[x] is Opened,
{
    let x = lemma_left_cut(h, q, n, a, b, path, t, ps, taken, i);
    lemma_refused_acts(h, b.take(x), rx_then(q, path, t, ps, taken, i), q.h3s.conn.out_log, k, pn);
    x
}

} // verus!
