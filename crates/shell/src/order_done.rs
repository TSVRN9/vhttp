//! Nothing that recovery decided is left undone (`master::settled`; RFC 9002 A.7, §6.1; master clause B7), on whatever path: after the acts
//! and before each clock's reading, packet and datagram in them. `act_ok::order_left` asks the first of a client that moved.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::*;
use crate::master::*;
use crate::paths_carry::{lemma_turned_pkts, shut};
use crate::paths_view::decides;
use crate::pathed::{lemma_turned_decided, turned};
use crate::ruling::*;
use crate::settling::*;
use crate::theorem::*;
use crate::woven::*;

verus! {

/// Before each clock's reading, packet and datagram of `a`, the last packet's verdicts are all out.
#[verifier::opaque]
pub open spec fn all_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|m: int| 0 <= m < a.len() && ((#[trigger] a[m]) is Tick || a[m] is Opened || a[m] is Sent) ==> over(h, cfg, l, a.take(m))
}

#[verifier::opaque]
pub open spec fn done(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    over(h, cfg, l, a) && all_over(h, cfg, l, a)
}

/// What `done` gives of the acts before a turning act.
pub proof fn lemma_done_settled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        done(h, cfg, l, a),
        0 <= n < a.len(),
        a[n] is Tick || a[n] is Opened || a[n] is Sent,
    ensures
        settled(h, cfg, l, a.take(n)),
{
    reveal(done);
    reveal(all_over);
    lemma_over_settled(h, cfg, l, a.take(n));
}

/// ... and after all of them.
pub proof fn lemma_done_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        done(h, cfg, l, a),
    ensures
        settled(h, cfg, l, a),
{
    reveal(done);
    lemma_over_settled(h, cfg, l, a);
}

/// `all_over` one act on.
proof fn lemma_over_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        all_over(h, cfg, l, a),
        y is Tick || y is Opened || y is Sent ==> over(h, cfg, l, a),
    ensures
        all_over(h, cfg, l, a.push(y)),
{
    reveal(all_over);
    let b = a.push(y);
    assert forall|m: int| 0 <= m < b.len() && ((#[trigger] b[m]) is Tick || b[m] is Opened || b[m] is Sent) implies over(h, cfg, l, b.take(m)) by {
        if m < a.len() {
            assert(b.take(m) =~= a.take(m));
            assert(b[m] == a[m]);
        } else {
            assert(b.take(m) =~= a);
        }
    }
}

/// An act that opens and sends nothing.
pub proof fn lemma_done_flat(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        done(h, cfg, l, a),
        !(y is Opened) && !(y is Sent),
    ensures
        done(h, cfg, l, a.push(y)),
{
    reveal(done);
    lemma_over_push(h, cfg, l, a, y);
    assert(over(h, cfg, l, a.push(y))) by {
        let b = a.push(y);
        reveal(over);
        lemma_unopened_push(h, cfg, l, a, y);
        lemma_one_more(a, y);
        assert(b.drop_last() =~= a);
        assert(pkts(h, b) =~= pkts(h, a));
        assert forall|j: int| 0 <= j < pkts(h, b).len() && (#[trigger] pkts(h, b)[j]).counts && !decided(b, pkts(h, b)[j].k, pkts(h, b)[j].pn)
            implies fated(h, cfg, l, b, pkts(h, b)[j]) is None by {
            assert(pkts(h, b)[j] == pkts(h, a)[j]);
        }
    }
}

/// ... and any number of them.
pub proof fn lemma_done_flats(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>)
    requires
        done(h, cfg, l, a),
        forall|v: int| 0 <= v < ys.len() ==> !((#[trigger] ys[v]) is Opened) && !(ys[v] is Sent),
    ensures
        done(h, cfg, l, a + ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|v: int| 0 <= v < zs.len() implies !((#[trigger] zs[v]) is Opened) && !(zs[v] is Sent) by {
            assert(zs[v] == ys[v]);
        }
        lemma_done_flats(h, cfg, l, a, zs);
        let y = ys[ys.len() - 1];
        assert((a + zs).push(y) =~= a + ys);
        lemma_done_flat(h, cfg, l, a + zs, y);
    }
}

/// A datagram sent.
pub proof fn lemma_done_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        done(h, cfg, l, a),
        y is Sent,
        risen(h, a, seq![y]),
    ensures
        done(h, cfg, l, a.push(y)),
{
    reveal(done);
    lemma_over_push(h, cfg, l, a, y);
    lemma_over_sent(h, cfg, l, a, y);
}

/// Acts that open nothing, whatever they send above every number named before them.
pub proof fn lemma_done_unopened(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: Seq<Act>)
    requires
        done(h, cfg, l, a),
        forall|v: int| 0 <= v < t.len() ==> !((#[trigger] t[v]) is Opened),
        risen(h, a, t),
    ensures
        done(h, cfg, l, a + t),
        frames_in(h, a + t) == frames_in(h, a),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(a + t =~= a);
    } else {
        let (zs, y) = (t.drop_last(), t.last());
        assert(t =~= zs.push(y));
        assert forall|v: int| 0 <= v < zs.len() implies !((#[trigger] zs[v]) is Opened) by {
            assert(zs[v] == t[v]);
        }
        assert(risen(h, a, zs) && risen(h, a, seq![y])) by {
            lemma_risen_split(h, a, zs, y);
        }
        lemma_done_unopened(h, cfg, l, a, zs);
        let b = a + zs;
        assert(b.push(y) =~= a + t);
        assert(b.push(y).drop_last() =~= b);
        assert(!(t[t.len() - 1] is Opened));
        if y is Sent {
            lemma_risen_frames(h, a, b, seq![y]);
            lemma_done_sent(h, cfg, l, b, y);
        } else {
            lemma_done_flat(h, cfg, l, b, y);
        }
    }
}

/// `risen` reads of the acts the numbers that their frames named.
proof fn lemma_risen_frames(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, xs: Seq<Act>)
    requires
        risen(h, a, xs),
        frames_in(h, b) == frames_in(h, a),
    ensures
        risen(h, b, xs),
{
    reveal(risen);
}

/// A packet and what recovery did with it.
pub proof fn lemma_done_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, ys: Seq<Act>)
    requires
        done(h, cfg, l, a),
        o is Opened,
        forall|v: int| 0 <= v < ys.len() ==> decides(#[trigger] ys[v]),
        over(h, cfg, l, a.push(o) + ys),
    ensures
        done(h, cfg, l, a.push(o) + ys),
{
    reveal(done);
    lemma_over_push(h, cfg, l, a, o);
    lemma_over_flats(h, cfg, l, a.push(o), ys);
}

proof fn lemma_over_flats(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>)
    requires
        all_over(h, cfg, l, a),
        forall|v: int| 0 <= v < ys.len() ==> decides(#[trigger] ys[v]),
    ensures
        all_over(h, cfg, l, a + ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|v: int| 0 <= v < zs.len() implies decides(#[trigger] zs[v]) by {
            assert(zs[v] == ys[v]);
        }
        lemma_over_flats(h, cfg, l, a, zs);
        assert(decides(ys[ys.len() - 1]));
        assert((a + zs).push(ys.last()) =~= a + ys);
        lemma_over_push(h, cfg, l, a + zs, ys.last());
    }
}

/// Acts that send no datagram have sent no packet.
proof fn lemma_unsent(h: Seq<Ev>, a: Seq<Act>)
    requires
        forall|v: int| 0 <= v < a.len() ==> !((#[trigger] a[v]) is Sent),
    ensures
        pkts(h, a) == Seq::<Pkt>::empty(),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|v: int| 0 <= v < b.len() implies !((#[trigger] b[v]) is Sent) by {
            assert(b[v] == a[v]);
        }
        lemma_unsent(h, b);
        assert(!(a[a.len() - 1] is Sent));
        assert(pkts(h, a) =~= pkts(h, b));
    }
}

pub proof fn lemma_done_unsent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        forall|v: int| 0 <= v < a.len() ==> !((#[trigger] a[v]) is Sent),
    ensures
        done(h, cfg, l, a),
{
    reveal(done);
    reveal(over);
    reveal(all_over);
    lemma_unsent(h, a);
    assert forall|m: int| 0 <= m < a.len() implies over(h, cfg, l, #[trigger] a.take(m)) by {
        let b = a.take(m);
        assert forall|v: int| 0 <= v < b.len() implies !((#[trigger] b[v]) is Sent) by {
            assert(b[v] == a[v]);
        }
        lemma_unsent(h, b);
    }
}

/// Acts that open nothing leave `fated` as it was.
proof fn lemma_fated_shut(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, x: Pkt)
    requires
        0 <= i <= a.len(),
        shut(a, i),
    ensures
        fated(h, cfg, l, a, x) == fated(h, cfg, l, a.take(i), x),
    decreases a.len() - i,
{
    if i == a.len() {
        assert(a.take(i) =~= a);
    } else {
        let b = a.drop_last();
        assert(b.push(a.last()) =~= a);
        assert(!(a[a.len() - 1] is Opened));
        lemma_unopened_push(h, cfg, l, b, a.last());
        assert(shut(b, i)) by {
            assert forall|v: int| i <= v < b.len() implies !((#[trigger] b[v]) is Opened) by {
                assert(b[v] == a[v]);
            }
        }
        lemma_fated_shut(h, cfg, l, b, i, x);
        assert(b.take(i) =~= a.take(i));
    }
}

/// A path said after the last packet opened changes nothing that it decided.
proof fn lemma_over_turned(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr)
    requires
        0 <= i <= a.len(),
        shut(a, i),
        over(h, cfg, l, a),
    ensures
        over(h, cfg, l, turned(a, i, to)),
{
    let b = turned(a, i, to);
    lemma_turned_pkts(h, a, i, to);
    lemma_turned_decided(h, a, i, to);
    assert(shut(b, i)) by {
        assert forall|v: int| i <= v < b.len() implies !((#[trigger] b[v]) is Opened) by {
            if v > i {
                assert(b[v] == a[v - 1]);
            }
        }
    }
    assert(b.take(i) =~= a.take(i));
    reveal(over);
    assert forall|j: int| 0 <= j < pkts(h, b).len() && (#[trigger] pkts(h, b)[j]).counts && !decided(b, pkts(h, b)[j].k, pkts(h, b)[j].pn)
        implies fated(h, cfg, l, b, pkts(h, b)[j]) is None by {
        let x = pkts(h, a)[j];
        assert(!decided(a, x.k, x.pn));
        lemma_fated_shut(h, cfg, l, a, i, x);
        lemma_fated_shut(h, cfg, l, b, i, x);
    }
}

pub proof fn lemma_done_turned(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr)
    requires
        0 <= i <= a.len(),
        shut(a, i),
        done(h, cfg, l, a),
    ensures
        done(h, cfg, l, turned(a, i, to)),
{
    reveal(done);
    lemma_over_turned(h, cfg, l, a, i, to);
    let b = turned(a, i, to);
    assert(all_over(h, cfg, l, b)) by {
        reveal(all_over);
        assert forall|m: int| 0 <= m < b.len() && ((#[trigger] b[m]) is Tick || b[m] is Opened || b[m] is Sent) implies over(h, cfg, l, b.take(m)) by {
            if m < i {
                assert(b.take(m) =~= a.take(m));
                assert(b[m] == a[m]);
            } else {
                assert(m > i);
                let c = a.take(m - 1);
                assert(b[m] == a[m - 1]);
                assert(b.take(m) =~= turned(c, i, to));
                assert(shut(c, i)) by {
                    assert forall|v: int| i <= v < c.len() implies !((#[trigger] c[v]) is Opened) by {
                        assert(c[v] == a[v]);
                    }
                }
                lemma_over_turned(h, cfg, l, c, i, to);
            }
        }
    }
}

} // verus!
