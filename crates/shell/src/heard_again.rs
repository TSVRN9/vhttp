//! RFC 9000 §10.2.1 over the lives: a connection that has sent its CONNECTION_CLOSE sends it again only when a datagram of its own came since.
//! quic says it of each call: a closing connection comes to owe a close only by bytes received on a path it has (`conn_fed`), and a poll sends
//! one only if it is owed, and pays it (`close_polled`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{lemma_out_idle, unsent_from};
use crate::blind::{lemma_blind_came_same, lemma_same_at};
use crate::blind_timely::lemma_strip_shut;
use crate::lives::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::SpecConn;
use quic::conn::{conn_owed_kept, no_close};
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::lifecycle::phase_le;

verus! {

/// After the last datagram the acts `a` sent, and among the first `n` events, one came that is life `j`'s.
pub open spec fn came_again(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>) -> bool {
    exists|r: int| last_sent(a) < r < n && 0 <= r < h.len() && (#[trigger] h[r]) is Recv && o.contains_key(r) && o[r] == j
}

/// Connection `c`, whose life `j` did `a`: open, it has sent no close; closing, it owes one more only for a datagram that came since the last.
#[verifier::opaque]
pub open spec fn owes_again(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, c: SpecConn) -> bool {
    &&& c.v_phase_spec() is Open ==> closed_by_us(h, a) is None
    &&& c.v_phase_spec() is Closing && c.lc.lc.owed_spec() && closed_by_us(h, a) is Some ==> came_again(h, o, j, n, a)
}

/// Act `x`, after `a`, is no close said again unasked.
pub open spec fn again_let(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, x: Act) -> bool {
    x matches Act::Sent { at, .. } ==> closed_by_us(h, a) is Some ==> came_again(h, o, j, at, a)
}

/// A life that did nothing.
pub proof fn lemma_again_none(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, c: SpecConn)
    ensures
        owes_again(h, o, j, n, Seq::empty(), c),
{
    reveal(owes_again);
}

/// More events and more owners.
pub proof fn lemma_again_more(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, n: int, n2: int, a: Seq<Act>)
    requires
        came_again(h, o, j, n, a),
        o.submap_of(o2),
        n <= n2,
    ensures
        came_again(h, o2, j, n2, a),
{
    let r = choose|r: int| last_sent(a) < r < n && 0 <= r < h.len() && (#[trigger] h[r]) is Recv && o.contains_key(r) && o[r] == j;
    assert(o2.dom().contains(r) && o2[r] == o[r]);
}

/// Acts that send nothing.
proof fn lemma_shut_idle(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        unsent_from(b, a.len() as int),
    ensures
        closed_by_us(h, b) == closed_by_us(h, a),
        last_sent(b) == last_sent(a),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let q = b.drop_last();
        assert(!(b[b.len() - 1] is Sent));
        assert(a.is_prefix_of(q)) by {
            assert(q.take(a.len() as int) =~= b.take(a.len() as int));
        }
        assert(unsent_from(q, a.len() as int)) by {
            assert forall|i: int| a.len() <= i < q.len() implies !((#[trigger] q[i]) is Sent) by {
                assert(b[i] == q[i]);
            }
        }
        lemma_shut_idle(h, a, q);
    }
}

/// A step that sends nothing: `path`, if any, received `len` bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_again_fed(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, n: int, n2: int, a: Seq<Act>, a2: Seq<Act>, c: SpecConn, c2: SpecConn,
    path: Option<PathId>, len: nat)
    requires
        owes_again(h, o, j, n, a, c),
        o.submap_of(o2),
        n <= n2,
        conn_fed(c, c2, path, len),
        a.is_prefix_of(a2) && unsent_from(a2, a.len() as int),
        path is Some && len > 0 && closed_by_us(h, a) is Some ==> came_again(h, o2, j, n2, a),
    ensures
        owes_again(h, o2, j, n2, a2, c2),
{
    reveal(owes_again);
    lemma_shut_idle(h, a, a2);
    assert((c2.v_phase_spec() is Open ==> c.v_phase_spec() is Open) && (path is None || len == 0 ==> conn_owed_kept(c, c2))) by {
        reveal(conn_fed);
        reveal(quic::api_spec::echoes::echoes_fed);
    }
    if came_again(h, o, j, n, a) {
        lemma_again_more(h, o, o2, j, n, n2, a);
    }
    if came_again(h, o2, j, n2, a) {
        let r = choose|r: int| last_sent(a) < r < n2 && 0 <= r < h.len() && (#[trigger] h[r]) is Recv && o2.contains_key(r) && o2[r] == j;
        assert(last_sent(a2) < r);
    }
}

/// A datagram of no close.
proof fn lemma_frames_shut(now: u64, to: Addr, ps: Seq<SpecOutPacket>)
    requires
        forall|i: int, k: int| 0 <= i < ps.len() && 0 <= k < ps[i].frames.len() ==> !(#[trigger] ps[i].frames[k] is ConnectionClose),
    ensures
        last_close(frames_of(now, to, ps)) is None,
{
    if last_close(frames_of(now, to, ps)) is Some {
        let r = crate::close_said::lemma_last_of(now, to, ps);
        assert(ps[r.0].frames[r.1] is ConnectionClose);
    }
}

/// One datagram sent, as the first `n` events allowed.
#[verifier::spinoff_prover]
pub proof fn lemma_again_sent(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, c: SpecConn, c2: SpecConn, dg: SpecOutDatagram, now: u64, at: int,
    gens: Seq<nat>)
    requires
        owes_again(h, o, j, n, a, c),
        conn_polled(c, c2, Some(dg), now),
        n <= at,
    ensures
        owes_again(h, o, j, n, a.push(Act::Sent { at, ps: dg.packets, gens }), c2),
        again_let(h, o, j, a, Act::Sent { at, ps: dg.packets, gens }),
{
    reveal(owes_again);
    reveal(close_polled);
    let b = a.push(Act::Sent { at, ps: dg.packets, gens });
    assert(b.drop_last() =~= a);
    if c.v_phase_spec() is Open {
        lemma_frames_shut(0, arbitrary(), dg.packets);
    } else if closed_by_us(h, a) is Some {
        lemma_again_more(h, o, o, j, n, at, a);
    }
}

/// The acts of a life are of events of the history.
pub proof fn lemma_sent_within(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>)
    requires
        forall|i: int, at: int| 0 <= i < a.len() && #[trigger] takes(a[i], at) ==> 0 <= at < h.len(),
        a.len() > 0,
        exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Sent,
    ensures
        0 <= last_sent(a) < h.len(),
    decreases a.len(),
{
    if let Act::Sent { at, .. } = a.last() {
        assert(takes(a[a.len() - 1], at));
    } else {
        let q = a.drop_last();
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Sent;
        assert(q[i] is Sent);
        assert forall|i: int, at: int| 0 <= i < q.len() && #[trigger] takes(q[i], at) implies 0 <= at < h.len() by {
            assert(takes(a[i], at));
        }
        lemma_sent_within(h, o, j, q);
    }
}

/// A life that closed sent something.
pub proof fn lemma_shut_sent(h: Seq<Ev>, a: Seq<Act>)
    requires
        closed_by_us(h, a) is Some,
    ensures
        exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Sent,
    decreases a.len(),
{
    let q = a.drop_last();
    if closed_by_us(h, q) is Some {
        lemma_shut_sent(h, q);
        let i = choose|i: int| 0 <= i < q.len() && (#[trigger] q[i]) is Sent;
        assert(a[i] is Sent);
    } else {
        assert(a[a.len() - 1] is Sent);
    }
}

/// The datagram `h[n]`, life `j`'s, came after all that the life did in the history `h0` before it.
pub proof fn lemma_came_now(h: Seq<Ev>, h0: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, l: Life, j: int, n2: int)
    requires
        owns(h0, o, l, j),
        closed_by_us(h, l.acts) is Some,
        h0.len() < n2 <= h.len(),
        h[h0.len() as int] is Recv,
        o2.contains_key(h0.len() as int) && o2[h0.len() as int] == j,
    ensures
        came_again(h, o2, j, n2, l.acts),
{
    lemma_shut_sent(h, l.acts);
    lemma_sent_within(h0, o, j, l.acts);
    assert(h[h0.len() as int] is Recv);
}

/// Acts of loss recovery close nothing and send nothing.
proof fn lemma_strip_last(a: Seq<Act>)
    ensures
        last_sent(strip(a)) == last_sent(a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_strip_last(a.drop_last());
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(a.drop_last()));
        }
    }
}

/// `closes_kept` of a life with loss recovery's acts too.
#[verifier::spinoff_prover]
pub proof fn lemma_blind_closes(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        closes_kept(h, l),
    ensures
        closes_kept(h, m),
{
    hide(came_for);
    hide(life_timed);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, .. } ==> closed_by_us(h, m.acts.take(i)) is Some
        ==> heard_since(h, m, m.acts.take(i), at)) by {
        if let Act::Sent { at, .. } = m.acts[i] {
            let n = lemma_same_at(h, cfg, l, m, i);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(l.acts[n] == m.acts[i]);
            lemma_strip_shut(h, a);
            lemma_strip_shut(h, b);
            lemma_strip_last(a);
            lemma_strip_last(b);
            if closed_by_us(h, b) is Some {
                assert(heard_since(h, l, a, at));
                let r = choose|r: int| last_sent(a) < r < at && (#[trigger] h[r]) is Recv && came_for(h, l, r);
                lemma_blind_came_same(h, l, m, r);
                assert(h[r] is Recv);
            }
        }
    }
}

} // verus!
