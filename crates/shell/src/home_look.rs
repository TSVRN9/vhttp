//! `master::lost_together`'s second arm (RFC 9002 B.8: one look for losses, whatever the controller did between the two `Lost` acts). On the
//! server's own acts it asks no more than the first: two such losses have only losses between (`looked`), so `home_judged`'s pairs
//! (`one_run`) are all that `persistent_judged` judges (`lemma_judged_looked`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_judged::{judged_in_run, one_run, seen_in_run};
use crate::master::*;
use crate::theorem::*;
use quic::api_spec::conn_api::SpecPathRtt;
use quic::payload::PacketKind;

verus! {

/// Acts `m` and `n` of `a` lost packets of one space by one look for losses: the second arm, of the two acts alone.
pub open spec fn one_look(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int, n: int, x: Pkt, y: Pkt) -> bool {
    &&& still_between(a, m, n)
    &&& loser(h, cfg, l, a, m, x) == loser(h, cfg, l, a, n, y)
    &&& loser(h, cfg, l, a, m, x) is None ==> due_lost(h, cfg, l, a, m, x) && due_lost(h, cfg, l, a, n, y)
}

/// Act `m` of `a` declares packet `x` lost.
pub open spec fn loses(a: Seq<Act>, m: int, x: Pkt) -> bool {
    0 <= m < a.len() && (a[m] matches Act::Lost { k, pn, .. } && k == x.k && pn == x.pn)
}

/// Every act from `m` to `n` is a loss.
pub open spec fn losses_between(a: Seq<Act>, m: int, n: int) -> bool {
    forall|i: int| m <= i <= n || n <= i <= m ==> (#[trigger] a[i]) is Lost
}

/// Two packets sent in one space that one look lost have only losses between.
#[verifier::opaque]
pub open spec fn looked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|m: int, n: int, i: int, j: int| #![trigger one_look(h, cfg, l, a, m, n, pkts(h, a)[i], pkts(h, a)[j])] 0 <= i < pkts(h, a).len() && 0 <= j < pkts(h, a).len()
        && one_look(h, cfg, l, a, m, n, pkts(h, a)[i], pkts(h, a)[j]) && loses(a, m, pkts(h, a)[i]) && loses(a, n, pkts(h, a)[j]) && pkts(h, a)[i].k == pkts(h, a)[j].k
        ==> losses_between(a, m, n)
}

/// What a look reads of the first `b` acts stays in a longer list.
proof fn lemma_one_look_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, ys: Seq<Act>, m: int, n: int, x: Pkt, y: Pkt)
    requires
        0 <= m < b.len(),
        0 <= n < b.len(),
        one_look(h, cfg, l, b, m, n, x, y),
    ensures
        one_look(h, cfg, l, b + ys, m, n, x, y),
{
    let a = b + ys;
    assert(a.take(m) =~= b.take(m));
    assert(a.take(n) =~= b.take(n));
    assert(still_between(a, m, n)) by {
        assert forall|i: int| m <= i <= n || n <= i <= m implies !((#[trigger] a[i]) is Tick || a[i] is Opened || a[i] is Sent) by {
            assert(a[i] == b[i]);
        }
    }
}

/// So a beginning of a looked list is looked.
pub proof fn lemma_looked_take(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int)
    requires
        looked(h, cfg, l, a),
        0 <= t <= a.len(),
    ensures
        looked(h, cfg, l, a.take(t)),
{
    reveal(looked);
    let b = a.take(t);
    assert(b + a.skip(t) =~= a);
    crate::judged_run::lemma_pkts_cat(h, b, a.skip(t));
    assert forall|m: int, n: int, i: int, j: int| #![trigger one_look(h, cfg, l, b, m, n, pkts(h, b)[i], pkts(h, b)[j])] 0 <= i < pkts(h, b).len() && 0 <= j < pkts(h, b).len()
        && one_look(h, cfg, l, b, m, n, pkts(h, b)[i], pkts(h, b)[j]) && loses(b, m, pkts(h, b)[i]) && loses(b, n, pkts(h, b)[j]) && pkts(h, b)[i].k == pkts(h, b)[j].k
        implies losses_between(b, m, n) by {
        let (x, y) = (pkts(h, a)[i], pkts(h, a)[j]);
        assert(pkts(h, b)[i] == x && pkts(h, b)[j] == y);
        lemma_one_look_on(h, cfg, l, b, a.skip(t), m, n, x, y);
        assert(a[m] == b[m] && a[n] == b[n]);
        assert(loses(a, m, x) && loses(a, n, y));
        assert(losses_between(a, m, n));
        assert forall|e: int| m <= e <= n || n <= e <= m implies (#[trigger] b[e]) is Lost by {
            assert(b[e] == a[e]);
        }
    }
}

/// On such acts, two packets of one space lost together are lost with only losses between.
pub proof fn lemma_together_run(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, j: int)
    requires
        looked(h, cfg, l, a),
        0 <= i < pkts(h, a).len(),
        0 <= j < pkts(h, a).len(),
        pkts(h, a)[i].k == pkts(h, a)[j].k,
        lost_together(h, cfg, l, a, pkts(h, a)[i], pkts(h, a)[j]),
    ensures
        one_run(a, pkts(h, a)[i], pkts(h, a)[j]),
{
    reveal(looked);
    reveal(one_run);
    let (x, y) = (pkts(h, a)[i], pkts(h, a)[j]);
    let (m, n) = choose|m: int, n: int| 0 <= m < a.len() && 0 <= n < a.len() && (#[trigger] a[m] matches Act::Lost { k, pn, .. } && k == x.k && pn == x.pn) && (
    #[trigger] a[n] matches Act::Lost { k, pn, .. } && k == y.k && pn == y.pn) && {
        ||| forall|i: int| m <= i <= n || n <= i <= m ==> (#[trigger] a[i]) is Lost
        ||| still_between(a, m, n) && loser(h, cfg, l, a, m, x) == loser(h, cfg, l, a, n, y) && (loser(h, cfg, l, a, m, x) is None ==> due_lost(
            h,
            cfg,
            l,
            a,
            m,
            x,
        ) && due_lost(h, cfg, l, a, n, y))
    };
    if !losses_between(a, m, n) {
        assert(one_look(h, cfg, l, a, m, n, x, y));
        assert(loses(a, m, x) && loses(a, n, y));
    }
    assert(losses_between(a, m, n));
}

/// So each pair that `persistent_judged` judges is one that `home_judged` proves.
pub proof fn lemma_judged_looked(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, to: Addr, i: int, j: int)
    requires
        looked(h, cfg, l, b),
        persistent_judged(h, cfg, l, b, to, i, j),
    ensures
        judged_in_run(h, cfg, l, b, to, i, j),
{
    lemma_together_run(h, cfg, l, b, i, j);
}

pub proof fn lemma_seen_looked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, i: int, j: int)
    requires
        looked(h, cfg, l, a),
        persistent_seen(h, cfg, l, a, to, i, j),
    ensures
        seen_in_run(h, cfg, l, a, to, i, j),
{
    let n = choose|n: int| 0 < n <= a.len() && #[trigger] persistent_judged(h, cfg, l, a.take(n), to, i, j);
    lemma_looked_take(h, cfg, l, a, n);
    lemma_judged_looked(h, cfg, l, a.take(n), to, i, j);
    assert(judged_in_run(h, cfg, l, a.take(n), to, i, j));
}

} // verus!
