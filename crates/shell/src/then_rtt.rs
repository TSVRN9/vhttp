//! The round-trip estimate by the history until a clock read: acts of the first `g.len()` events give by them what they give by the whole
//! history, and to a life what they give to another with the same transport parameters, for a client at one address. What an end is bounded
//! by is proved over a run; the premise judges a life and the history until a clock read.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home::*;
use crate::master::*;
use crate::still::{all_within, lemma_folds_then, within};
use crate::theorem::*;
use crate::uses_ended::lemma_pkts_then;
use quic::api_spec::conn_api::SpecPathRtt;
use quic::payload::PacketKind;

verus! {

/// The acts begin with a packet, as a connection's do.
pub open spec fn begins(a: Seq<Act>) -> bool {
    a.len() > 0 ==> a[0] is Opened || a[0] is Refused
}

/// What the first `n` frames of `o`, taken after `q`, make of the round trip and of the packets is by either history the same.
#[verifier::opaque]
pub closed spec fn same_upto(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, q: Seq<Act>, o: Act, n: int) -> bool {
    &&& forall|to: Addr| #[trigger] rtt_acked(g, cfg, m, q, o, n, to) == rtt_acked(h, cfg, l, q, o, n, to)
    &&& forall|y: Pkt| #[trigger] fate(g, cfg, m, q, o, n, y) == fate(h, cfg, l, q, o, n, y)
    &&& news(g, cfg, m, q, o, n) == news(h, cfg, l, q, o, n)
    &&& news_eliciting(g, cfg, m, q, o, n) == news_eliciting(h, cfg, l, q, o, n)
}

/// What the history gives of `q` and of the clock is by either the same.
#[verifier::opaque]
pub closed spec fn same_folds(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, q: Seq<Act>, o: Act) -> bool {
    &&& pkts(g, q) == pkts(h, q)
    &&& frames_in(g, q) == frames_in(h, q)
    &&& tls(g, cfg, m, q) == tls(h, cfg, l, q)
    &&& time_of(g, q.push(o)) == time_of(h, q.push(o))
    &&& current_path(g, cfg, m, q) == current_path(h, cfg, l, q)
    &&& forall|to: Addr| #[trigger] rtt(g, cfg, m, q, to) == rtt(h, cfg, l, q, to)
    &&& forall|y: Pkt| #[trigger] too_old(g, q, y) == too_old(h, q, y)
}

#[verifier::spinoff_prover]
proof fn lemma_acked_step(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, q: Seq<Act>, o: Act, n: int)
    requires
        l.tp == m.tp,
        o is Opened,
        same_folds(h, g, cfg, l, m, q, o),
        0 < n ==> same_upto(h, g, cfg, l, m, q, o, n - 1),
        forall|to: Addr| !#[trigger] confirms(g, q.push(cut_to(o, n)), to),
        forall|to: Addr| !#[trigger] confirms(h, q.push(cut_to(o, n)), to),
    ensures
        forall|to: Addr| #[trigger] rtt_acked(g, cfg, m, q, o, n, to) == rtt_acked(h, cfg, l, q, o, n, to),
{
    hide(too_old);
    hide(confirms);
    hide(tls);
    hide(pkts);
    hide(time_of);
    reveal(same_folds);
    reveal(same_upto);
    assert forall|to: Addr| #[trigger] rtt_acked(g, cfg, m, q, o, n, to) == rtt_acked(h, cfg, l, q, o, n, to) by {
        assert(rtt(g, cfg, m, q, to) == rtt(h, cfg, l, q, to));
        if 0 < n <= o->Opened_p.frames.len() {
            assert(rtt_acked(g, cfg, m, q, o, n - 1, to) == rtt_acked(h, cfg, l, q, o, n - 1, to));
            if let quic::frame::SpecFrame::Ack(a) = o->Opened_p.frames[n - 1] {
                if let Some(y) = find_pkt(pkts(h, q), o->Opened_p.kind, a.largest) {
                    assert(too_old(g, q, y) == too_old(h, q, y));
                    assert(fate(g, cfg, m, q, o, n - 1, y) == fate(h, cfg, l, q, o, n - 1, y));
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_fate_step(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, q: Seq<Act>, o: Act, n: int)
    requires
        l.tp == m.tp,
        o is Opened,
        same_folds(h, g, cfg, l, m, q, o),
        0 < n ==> same_upto(h, g, cfg, l, m, q, o, n - 1),
        forall|to: Addr| #[trigger] rtt_acked(g, cfg, m, q, o, n, to) == rtt_acked(h, cfg, l, q, o, n, to),
    ensures
        forall|y: Pkt| #[trigger] fate(g, cfg, m, q, o, n, y) == fate(h, cfg, l, q, o, n, y),
{
    hide(time_of);
    hide(pkts);
    hide(tls);
    reveal(same_folds);
    reveal(same_upto);
    assert forall|y: Pkt| #[trigger] fate(g, cfg, m, q, o, n, y) == fate(h, cfg, l, q, o, n, y) by {
        if 0 < n <= o->Opened_p.frames.len() {
            assert(fate(g, cfg, m, q, o, n - 1, y) == fate(h, cfg, l, q, o, n - 1, y));
            let cur = current_path(h, cfg, l, q);
            assert(rtt_acked(g, cfg, m, q, o, n, cur) == rtt_acked(h, cfg, l, q, o, n, cur));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_news_step(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, q: Seq<Act>, o: Act, n: int)
    requires
        l.tp == m.tp,
        o is Opened,
        same_folds(h, g, cfg, l, m, q, o),
        forall|y: Pkt| #[trigger] fate(g, cfg, m, q, o, n, y) == fate(h, cfg, l, q, o, n, y),
    ensures
        news(g, cfg, m, q, o, n) == news(h, cfg, l, q, o, n),
        news_eliciting(g, cfg, m, q, o, n) == news_eliciting(h, cfg, l, q, o, n),
{
    hide(pkts);
    hide(tls);
    reveal(same_folds);
    if 0 <= n < o->Opened_p.frames.len() {
        let f = o->Opened_p.frames[n];
        let k = o->Opened_p.kind;
        let ps = pkts(h, q);
        assert(pkts(g, q) == ps);
        if news(h, cfg, l, q, o, n) {
            let i = choose|i: int| 0 <= i < pkts(h, q).len() && #[trigger] pkts(h, q)[i].counts && names_pkt(f, k, pkts(h, q)[i]) && fate(h, cfg, l, q, o, n, pkts(h, q)[i]) is None;
            assert(fate(g, cfg, m, q, o, n, ps[i]) == fate(h, cfg, l, q, o, n, ps[i]));
            assert(fate(g, cfg, m, q, o, n, ps[i]) is None && pkts(g, q)[i].counts);
        }
        if news(g, cfg, m, q, o, n) {
            let i = choose|i: int| 0 <= i < pkts(g, q).len() && #[trigger] pkts(g, q)[i].counts && names_pkt(f, k, pkts(g, q)[i]) && fate(g, cfg, m, q, o, n, pkts(g, q)[i]) is None;
            assert(fate(h, cfg, l, q, o, n, ps[i]) is None && pkts(h, q)[i].counts);
        }
        if news_eliciting(h, cfg, l, q, o, n) {
            let i = choose|i: int| 0 <= i < pkts(h, q).len() && #[trigger] pkts(h, q)[i].eliciting && names_pkt(f, k, pkts(h, q)[i]) && fate(h, cfg, l, q, o, n, pkts(h, q)[i]) is None;
            assert(fate(g, cfg, m, q, o, n, ps[i]) is None && pkts(g, q)[i].eliciting);
        }
        if news_eliciting(g, cfg, m, q, o, n) {
            let i = choose|i: int| 0 <= i < pkts(g, q).len() && #[trigger] pkts(g, q)[i].eliciting && names_pkt(f, k, pkts(g, q)[i]) && fate(g, cfg, m, q, o, n, pkts(g, q)[i]) is None;
            assert(fate(h, cfg, l, q, o, n, ps[i]) is None && pkts(h, q)[i].eliciting);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_folds_same(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, q: Seq<Act>, o: Act, x: Addr)
    requires
        l.tp == m.tp,
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(q.push(o), g.len() as int),
        homebody(h, q, x),
        begins(q),
        forall|to: Addr| #[trigger] rtt(g, cfg, m, q, to) == rtt(h, cfg, l, q, to),
    ensures
        same_folds(h, g, cfg, l, m, q, o),
{
    hide(too_old);
    hide(tls);
    hide(pkts);
    hide(time_of);
    hide(frames_in);
    reveal(same_folds);
    let len = g.len() as int;
    lemma_within_front(q, o, len);
    lemma_folds_then(h, g, cfg, m, q);
    lemma_folds_then(h, g, cfg, l, q.push(o));
    crate::strip::lemma_blind_tls(h, cfg, m, l, q);
    crate::strip::lemma_blind_tls(h, cfg, l, l, q);
    lemma_pkts_then(h, g, q);
    lemma_path_then(h, g, cfg, l, m, q, x);
    lemma_home_then(h, g, q, x);
    assert forall|y: Pkt| #[trigger] too_old(g, q, y) == too_old(h, q, y) by {
        lemma_home_old(h, q, x, y);
        lemma_home_old(g, q, x, y);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_upto_then(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, q: Seq<Act>, o: Act, n: int, x: Addr)
    requires
        l.tp == m.tp,
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(q.push(o), g.len() as int),
        o is Opened,
        home_act(h, o, x),
        homebody(h, q, x),
        begins(q),
        0 <= n <= o->Opened_p.frames.len(),
    ensures
        same_upto(h, g, cfg, l, m, q, o, n),
    decreases q.len(), 1nat, if n < 0 { 0nat } else { n as nat },
{
    hide(confirms);
    hide(all_within);
    if 0 < n {
        lemma_upto_then(h, g, cfg, l, m, q, o, n - 1, x);
    }
    lemma_within_front(q, o, g.len() as int);
    lemma_rtt_then_all(h, g, cfg, l, m, q, x);
    lemma_folds_same(h, g, cfg, l, m, q, o, x);
    assert forall|to: Addr| !#[trigger] confirms(g, q.push(cut_to(o, n)), to) by {
        lemma_confirms_not(h, g, q, o, n, g.len() as int, x, to);
    }
    assert forall|to: Addr| !#[trigger] confirms(h, q.push(cut_to(o, n)), to) by {
        lemma_confirms_not(h, g, q, o, n, g.len() as int, x, to);
    }
    lemma_acked_step(h, g, cfg, l, m, q, o, n);
    lemma_fate_step(h, g, cfg, l, m, q, o, n);
    lemma_news_step(h, g, cfg, l, m, q, o, n);
    reveal(same_upto);
}

/// The round trip to each address.
proof fn lemma_rtt_then_all(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, x: Addr)
    requires
        l.tp == m.tp,
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        homebody(h, a, x),
        begins(a),
    ensures
        forall|to: Addr| #[trigger] rtt(g, cfg, m, a, to) == rtt(h, cfg, l, a, to),
    decreases a.len(), 0nat, 0nat,
{
    hide(all_within);
    if a.len() > 0 {
        let (q, o) = (a.drop_last(), a.last());
        assert(q.push(o) =~= a);
        lemma_home_push(h, q, o, x);
        lemma_within_front(q, o, g.len() as int);
        assert(begins(q)) by {
            if q.len() > 0 {
                assert(q[0] == a[0]);
            }
        }
        lemma_rtt_then_all(h, g, cfg, l, m, q, x);
        if o is Opened {
            lemma_upto_then(h, g, cfg, l, m, q, o, o->Opened_p.frames.len() as int, x);
        }
        reveal(same_upto);
        assert forall|to: Addr| #[trigger] rtt(g, cfg, m, a, to) == rtt(h, cfg, l, a, to) by {
            assert(rtt(g, cfg, m, q, to) == rtt(h, cfg, l, q, to));
            assert(a.drop_last() == q && a.last() == o);
            if o is Opened {
                let n = o->Opened_p.frames.len() as int;
                assert(rtt_acked(g, cfg, m, q, o, n, to) == rtt_acked(h, cfg, l, q, o, n, to));
                assert(rtt(g, cfg, m, a, to) == rtt_acked(g, cfg, m, q, o, n, to));
                assert(rtt(h, cfg, l, a, to) == rtt_acked(h, cfg, l, q, o, n, to));
            }
        }
    }
}

/// **The round trip by the history until a clock read is that by the whole history.**
pub proof fn lemma_rtt_then(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, x: Addr, to: Addr)
    requires
        l.tp == m.tp,
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        homebody(h, a, x),
        begins(a),
    ensures
        rtt(g, cfg, m, a, to) == rtt(h, cfg, l, a, to),
{
    lemma_rtt_then_all(h, g, cfg, l, m, a, x);
}

proof fn lemma_within_front(q: Seq<Act>, o: Act, n: int)
    requires
        all_within(q.push(o), n),
    ensures
        all_within(q, n),
        within(o, n),
{
    reveal(all_within);
    let a = q.push(o);
    assert forall|i: int| 0 <= i < q.len() implies within(#[trigger] q[i], n) by {
        assert(a[i] == q[i]);
    }
    assert(a[q.len() as int] == o);
}

/// One address by either history.
pub proof fn lemma_home_then(h: Seq<Ev>, g: Seq<Ev>, a: Seq<Act>, x: Addr)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        homebody(h, a, x),
    ensures
        homebody(g, a, x),
{
    reveal(homebody);
    assert forall|i: int| 0 <= i < a.len() implies home_act(g, #[trigger] a[i], x) by {
        assert(within(a[i], g.len() as int));
        assert(home_act(h, a[i], x));
    }
}

proof fn lemma_confirms_not(h: Seq<Ev>, g: Seq<Ev>, q: Seq<Act>, o: Act, n: int, len: int, x: Addr, to: Addr)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        len == g.len(),
        all_within(q.push(o), len),
        o is Opened,
        home_act(h, o, x),
        homebody(h, q, x),
        0 <= n <= o->Opened_p.frames.len(),
    ensures
        !confirms(g, q.push(cut_to(o, n)), to),
        !confirms(h, q.push(cut_to(o, n)), to),
{
    lemma_within_front(q, o, len);
    let z = cut_to(o, n);
    assert(home_act(h, z, x)) by {
        assert(no_reply(z->Opened_p.frames)) by {
            let p = o->Opened_p;
            assert forall|i: int| 0 <= i < z->Opened_p.frames.len() implies !((#[trigger] z->Opened_p.frames[i]) is PathResponse) by {
                assert(z->Opened_p.frames[i] == p.frames[i]);
            }
        }
    }
    let b = q.push(z);
    lemma_home_push(h, q, z, x);
    assert(all_within(b, len)) by {
        assert forall|i: int| 0 <= i < b.len() implies within(#[trigger] b[i], len) by {
            if i < q.len() {
                assert(b[i] == q[i]);
                assert(within(q[i], len));
            }
        }
    }
    lemma_home_then(h, g, b, x);
    lemma_home_confirms(h, b, x, to);
    lemma_home_confirms(g, b, x, to);
}

/// The path after `q` is by either history the one address.
proof fn lemma_path_then(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, q: Seq<Act>, x: Addr)
    requires
        l.tp == m.tp,
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(q, g.len() as int),
        homebody(h, q, x),
        begins(q),
    ensures
        current_path(g, cfg, m, q) == current_path(h, cfg, l, q),
{
    lemma_home_then(h, g, q, x);
    if q.len() > 0 {
        lemma_home_path(h, cfg, l, q, x);
        lemma_home_path(g, cfg, m, q, x);
    }
}

} // verus!
