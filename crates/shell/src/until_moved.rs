//! Loss recovery's clauses of a client that changes its address, up to the last datagram that went out before the first one from elsewhere
//! came (RFC 9002 §5, §6, §7; carryover mm-rec-paths). `home_*.rs` has them at every view of a run at which the client had stayed at one address; a
//! life is cut here at a datagram sent, and what came before it is such a view (`before_moved`). So of a life of several addresses all is
//! proved that is proved of a life of one, while it was one.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::fits_run::*;
use crate::home::*;
use crate::home_end::*;
use crate::home_full::*;
use crate::home_room::*;
use crate::home_rtt::*;
use crate::home_run::lemma_home_strip;
use crate::judged_run::*;
use crate::lives::*;
use crate::home_ack::apart_all;
use crate::home_fits::act_fits;
use crate::master::*;
use crate::outs::*;
use crate::plain::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// The first `m` acts of `l` end with a datagram sent, and until then the client was at `x` alone: every datagram that came for the connection
/// before was from there, and no packet opened answers a path challenge.
pub open spec fn home_until(h: Seq<Ev>, l: Life, x: Addr, m: int) -> bool {
    &&& 0 < m <= l.acts.len() && l.acts[m - 1] is Sent
    &&& forall|at: int| 0 <= at < l.acts[m - 1]->Sent_at && at < h.len() && #[trigger] h[at] is Recv && came_for(h, l, at) ==> ev_peer(h[at]) == x
    &&& homebody(h, l.acts.take(m), x)
}

/// What is proved of the first acts `a` of `l`, all of them while the client was at `x`: `ruled_right` of each, `grows_met`, `probes_let`, and that
/// each datagram fits its window or is a probe.
#[verifier::opaque]
pub open spec fn young_had(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, a: Seq<Act>) -> bool {
    all_right(h, cfg, l, a) && probes_upto(h, cfg, l, a) && grows_upto(h, cfg, l, a) && all_fits(h, cfg, l, x, a)
}

/// Of every client, until it moves.
#[verifier::opaque]
pub open spec fn before_moved(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|x: Addr, m: int| #[trigger] home_until(h, l, x, m) ==> young_had(h, cfg, l, x, l.acts.take(m))
}

/// The client was at `x` alone until the first `m` acts were done: it stayed there (`one_address`), or it moved later (`home_until`).
#[verifier::opaque]
pub open spec fn young_at(h: Seq<Ev>, l: Life, x: Addr, m: int) -> bool {
    home_until(h, l, x, m) || m == l.acts.len() && one_address(h, l, x)
}

/// Act `n` of `l` was done while the client was at one address: loss recovery's clauses are proved of it (of the others: carryover mm-rec-paths).
pub open spec fn stays_to(h: Seq<Ev>, l: Life, n: int) -> bool {
    exists|x: Addr, m: int| n < m && #[trigger] young_at(h, l, x, m)
}

/// ... and after it the connection did more than close.
pub open spec fn goes_past(h: Seq<Ev>, l: Life, n: int) -> bool {
    exists|x: Addr, m: int| n < m && #[trigger] young_at(h, l, x, m) && !quits(l.acts.take(m), n)
}

/// What is proved, of every act done while the client was at one address.
#[verifier::opaque]
pub open spec fn young_all(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|x: Addr, m: int| #[trigger] young_at(h, l, x, m) ==> young_had(h, cfg, l, x, l.acts.take(m))
}

/// What `probes_let` and `grows_met` say of act `n`.
#[verifier::opaque]
pub open spec fn met_now(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    &&& l.acts[n] is Pto ==> probe_let(h, cfg, l, l.acts.take(n))
    &&& l.acts[n] matches Act::Counted { k, pn, grow } ==> grow ==> is_acked(l.acts.take(n), k, pn) && window_met(h, cfg, l, l.acts.take(n), k, pn)
}

/// The clauses of a client that stayed at one address, in one.
#[verifier::spinoff_prover]
pub proof fn lemma_young_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr)
    requires
        one_address(h, l, x),
        rulings_kept(h, cfg, l),
        probes_let(h, cfg, l),
        grows_met(h, cfg, l),
        all_fits(h, cfg, l, x, l.acts),
    ensures
        young_had(h, cfg, l, x, l.acts),
{
    reveal(young_had);
    assert(all_right(h, cfg, l, l.acts)) by {
        reveal(rulings_kept);
        reveal(all_right);
    }
    assert(probes_upto(h, cfg, l, l.acts)) by {
        reveal(probes_let);
        reveal(probes_upto);
    }
    assert(grows_upto(h, cfg, l, l.acts)) by {
        reveal(grows_met);
        reveal(grows_upto);
    }
}

/// A client that stayed did so until it moved.
#[verifier::spinoff_prover]
pub proof fn lemma_moved_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr)
    requires
        young_had(h, cfg, l, x, l.acts),
        one_address(h, l, x),
        l.acts[0] is Opened || l.acts[0] is Refused,
    ensures
        before_moved(h, cfg, l),
{
    reveal(before_moved);
    assert forall|y: Addr, m: int| #[trigger] home_until(h, l, y, m) implies young_had(h, cfg, l, y, l.acts.take(m)) by {
        assert(home_act(h, l.acts.take(m)[0], y)) by {
            reveal(homebody);
        }
        assert(l.acts.take(m)[0] == l.acts[0]);
        lemma_young_cut(h, cfg, l, x, l.acts, m);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_young_all(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        before_moved(h, cfg, l),
        rulings_kept(h, cfg, l),
        forall|x: Addr| #[trigger] one_address(h, l, x) ==> probes_let(h, cfg, l) && grows_met(h, cfg, l) && all_fits(h, cfg, l, x, l.acts),
    ensures
        young_all(h, cfg, l),
{
    reveal(young_all);
    assert forall|x: Addr, m: int| #[trigger] young_at(h, l, x, m) implies young_had(h, cfg, l, x, l.acts.take(m)) by {
        reveal(young_at);
        if home_until(h, l, x, m) {
            reveal(before_moved);
        } else {
            lemma_young_one(h, cfg, l, x);
            assert(l.acts.take(m) =~= l.acts);
        }
    }
}

/// Act `n`: where the client was, and what is proved of the act.
#[verifier::spinoff_prover]
pub proof fn lemma_young_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> (x: Addr)
    requires
        young_all(h, cfg, l),
        stays_to(h, l, n),
        0 <= n < l.acts.len(),
    ensures
        homebody(h, l.acts.take(n), x),
        act_fits(h, cfg, l, x, l.acts.take(n), l.acts[n]),
        met_now(h, cfg, l, n),
        !(l.acts[n] is Tick || l.acts[n] is Opened || l.acts[n] is Sent) ==> ruled_right(h, cfg, l, l.acts, n),
{
    let (x, m) = choose|x: Addr, m: int| n < m && #[trigger] young_at(h, l, x, m);
    let f = l.acts.take(m);
    assert(m <= l.acts.len() && homebody(h, f, x)) by {
        reveal(young_at);
        reveal(homebody);
        if !home_until(h, l, x, m) {
            assert(f =~= l.acts);
        }
    }
    assert(young_had(h, cfg, l, x, f)) by {
        reveal(young_all);
    }
    assert(f.take(n) =~= l.acts.take(n));
    assert(f[n] == l.acts[n]);
    assert(l.acts.take(n).is_prefix_of(f));
    lemma_home_take(h, l.acts.take(n), f, x);
    reveal(young_had);
    reveal(all_fits);
    assert(act_fits(h, cfg, l, x, f.take(n), f[n]));
    assert(met_now(h, cfg, l, n)) by {
        reveal(met_now);
        reveal(probes_upto);
        reveal(grows_upto);
    }
    assert(ruled_right(h, cfg, l, f, n)) by {
        reveal(all_right);
    }
    x
}

/// Before act `n` all that the last packet decided is done, unless the connection ends.
#[verifier::spinoff_prover]
pub proof fn lemma_young_turn(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        young_all(h, cfg, l),
        goes_past(h, l, n),
        0 <= n < l.acts.len(),
        l.acts[n] is Tick || l.acts[n] is Opened || l.acts[n] is Sent,
    ensures
        settled(h, cfg, l, l.acts.take(n)) || ending(h, cfg, l, l.acts.take(n)),
{
    let (x, m) = choose|x: Addr, m: int| n < m && #[trigger] young_at(h, l, x, m) && !quits(l.acts.take(m), n);
    let f = l.acts.take(m);
    assert(m <= l.acts.len()) by {
        reveal(young_at);
    }
    assert(young_had(h, cfg, l, x, f)) by {
        reveal(young_all);
    }
    assert(f.take(n) =~= l.acts.take(n));
    assert(f[n] == l.acts[n]);
    assert(ruled_right(h, cfg, l, f, n)) by {
        reveal(young_had);
        reveal(all_right);
    }
}

/// The clauses of the first `f` acts are those of fewer.
#[verifier::spinoff_prover]
pub proof fn lemma_young_cut(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, f: Seq<Act>, m: int)
    requires
        young_had(h, cfg, l, x, f),
        0 <= m <= f.len(),
    ensures
        young_had(h, cfg, l, x, f.take(m)),
{
    reveal(young_had);
    let a = f.take(m);
    assert forall|i: int| 0 <= i < m implies #[trigger] a.take(i) == f.take(i) && a[i] == f[i] by {
        assert(a.take(i) =~= f.take(i));
    }
    assert(all_right(h, cfg, l, a)) by {
        reveal(all_right);
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] ruled_right(h, cfg, l, a, i) by {
            assert(ruled_right(h, cfg, l, f, i));
            assert(a.take(i) == f.take(i));
            if quits(f, i) {
                assert(quits(a, i)) by {
                    assert forall|n: int| i <= n < a.len() implies a[n] == f[n] by {}
                }
            }
        }
    }
    assert(probes_upto(h, cfg, l, a)) by {
        reveal(probes_upto);
        assert forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Pto implies probe_let(h, cfg, l, a.take(i)) by {
            assert(a.take(i) == f.take(i) && f[i] is Pto);
        }
    }
    assert(grows_upto(h, cfg, l, a)) by {
        reveal(grows_upto);
        assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Counted { k, pn, grow } ==> grow ==> is_acked(a.take(i), k, pn) && window_met(h, cfg, l, a.take(i), k, pn)) by {
            assert(a.take(i) == f.take(i) && f[i] == a[i]);
        }
    }
    assert(all_fits(h, cfg, l, x, a)) by {
        reveal(all_fits);
        assert forall|i: int| 0 <= i < a.len() implies act_fits(h, cfg, l, x, a.take(i), #[trigger] a[i]) by {
            assert(a.take(i) == f.take(i) && f[i] == a[i]);
        }
    }
}

// =====================================================================================================================
// The transmit that sent the last of them
// =====================================================================================================================

/// The unit in which life `j` came to its act `m - 1`, a datagram sent, is a transmit of its slot.
#[verifier::spinoff_prover]
proof fn lemma_cut_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, m: int) -> (i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        whole_of(run, units, k).len() == led_of(run, units, k).0.ls.len(),
        0 < m <= whole_of(run, units, k)[j].len(),
        whole_of(run, units, k)[j][m - 1] is Sent,
    ensures
        0 <= i < k,
        units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j,
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        j < led_of(run, units, i).0.ls.len() ==> whole_of(run, units, i)[j].len() < m,
        m <= whole_of(run, units, i + 1)[j].len(),
    decreases k,
{
    hide(server_ok_run);
    let i = k - 1;
    if k == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0);
        return 0;
    }
    let g = whole_of(run, units, k)[j];
    let old_has = j < led_of(run, units, i).0.ls.len();
    if old_has && m <= whole_of(run, units, i)[j].len() {
        lemma_wholes_upto(h, cfg, run, units, i, k);
        lemma_wholes_upto(h, cfg, run, units, i, i);
        assert(whole_of(run, units, i).len() == led_of(run, units, i).0.ls.len()) by {
            reveal(wholes);
        }
        assert(whole_of(run, units, i)[j].is_prefix_of(g));
        lemma_cut_unit(h, cfg, run, units, i, j, m)
    } else {
        if !(units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j) {
            crate::sent_on::lemma_other_unsent(h, cfg, run, units, i, j);
            assert(g[m - 1] is Sent);
        }
        i
    }
}

/// What it sent, it sent after what the history had.
#[verifier::spinoff_prover]
proof fn lemma_cut_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j,
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        led_of(run, units, i + 1).0.ls.len() == led_of(run, units, i).0.ls.len(),
        whole_of(run, units, i)[j].len() < m <= whole_of(run, units, i + 1)[j].len(),
        whole_of(run, units, i + 1)[j][m - 1] is Sent,
    ensures
        run[i].hist.len() <= whole_of(run, units, i + 1)[j][m - 1]->Sent_at,
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let fs = whole_of(run, units, i);
    let n = w.ls[j].acts.len() as int;
    let xs = w2.ls[j].acts.skip(n);
    lemma_unit_at(h, cfg, run, units, i);
    let q = |y: Act| !(y is Opened) && (y is Sent ==> old.hist.len() <= y->Sent_at);
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
        lemma_unit_grew(h, old, u, new, w, w2, j);
        assert(n <= w2.ls[j].acts.len());
        crate::home_end::lemma_transmit_acts(h, cfg, run, units, i, j);
        assert(sends_new(old, new, w, w2)) by {
            reveal(unit_at);
        }
        assert forall|v: int, a: Seq<Act>| 0 <= v < xs.len() && !is_rec(xs[v]) implies q(#[trigger] moved(a, xs[v])) by {
            assert(xs[v] == w2.ls[j].acts[n + v]);
            assert(w2.ls[j].acts[n + v] is Sent);
        }
    }
    assert(whole_of(run, units, i + 1) == whole_next(old, u, new, w, w2, fs));
    crate::sent_on::lemma_gained(h, old, u, new, w, w2, fs, j, q);
    reveal(goes_on);
    assert(q(whole_of(run, units, i + 1)[j][m - 1]));
}

proof fn lemma_sub_has(a: Map<int, int>, b: Map<int, int>, k: int)
    requires
        a.submap_of(b),
        a.contains_key(k),
    ensures
        b.contains_key(k) && a[k] == b[k],
{
    assert(a.dom().contains(k));
}

/// After it the client had stayed.
#[verifier::spinoff_prover]
proof fn lemma_cut_stayed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, l: Life, x: Addr, m: int, o: Map<int, int>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j,
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        led_of(run, units, i + 1).0.ls.len() == led_of(run, units, i).0.ls.len(),
        whole_of(run, units, i)[j].len() < m <= whole_of(run, units, i + 1)[j].len(),
        whole_of(run, units, i + 1)[j].is_prefix_of(l.acts),
        home_until(h, l, x, m),
        led_of(run, units, i + 1).0.owner.submap_of(o),
        forall|at: int| #[trigger] o.contains_key(at) && o[at] == j && 0 <= at < h.len() && h[at] is Recv ==> came_for(h, l, at),
    ensures
        stayed(h, led_of(run, units, i + 1).0, j, x),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let (b, g) = (whole_of(run, units, i)[j], whole_of(run, units, i + 1)[j]);
    assert(g[m - 1] == l.acts[m - 1]);
    lemma_cut_after(h, cfg, run, units, i, j, m);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i + 1);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    crate::home_end::lemma_transmit_acts(h, cfg, run, units, i, j);
    assert(unit_ok(old, u, new) && world_ok(new, w2) && new.hist.is_prefix_of(h) && w.ls[j].acts.is_prefix_of(w2.ls[j].acts)) by {
        reveal(unit_at);
        lemma_unit_grew(h, old, u, new, w, w2, j);
    }
    assert(homebody(h, b, x)) by {
        assert(b.is_prefix_of(g)) by {
            reveal(wholes);
            assert(whole_of(run, units, i)[j] == b);
        }
        assert(b.is_prefix_of(l.acts.take(m)));
        lemma_home_take(h, b, l.acts.take(m), x);
    }
    let (p, p2) = (w.ls[j].acts, w2.ls[j].acts);
    assert(homebody(h, p, x)) by {
        assert(strip(b) == strip(p)) by {
            reveal(wholes);
        }
        lemma_home_strip(h, b, x);
        lemma_home_strip(h, p, x);
        lemma_plain_upto(h, cfg, run, units, i);
        assert(plain_acts(p)) by {
            reveal(all_plain);
        }
        reveal(plain_acts);
        assert forall|v: int| 0 <= v < p.len() implies !(#[trigger] p[v] is Path) by {
            assert(!is_rec(p[v]));
        }
    }
    assert(homebody(h, p2, x)) by {
        reveal(homebody);
        assert forall|v: int| 0 <= v < p2.len() implies home_act(h, #[trigger] p2[v], x) by {
            if v < p.len() {
                assert(p2[v] == p[v]);
            }
        }
    }
    assert forall|at: int| #[trigger] w2.owner.contains_key(at) && w2.owner[at] == j && h[at] is Recv implies ev_peer(h[at]) == x by {
        assert(0 <= at < new.hist.len());
        assert(h[at] == new.hist[at]);
        lemma_sub_has(w2.owner, o, at);
        if at >= old.hist.len() {
            crate::taken::lemma_unit_adds(old, u, new);
        }
    }
    reveal(stayed);
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// What a life's owner has at a view it has at the end.
#[verifier::spinoff_prover]
proof fn lemma_owner_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= k <= units.len(),
    ensures
        led_of(run, units, i).0.owner.submap_of(led_of(run, units, k).0.owner),
    decreases k - i,
{
    hide(server_ok_run);
    if i < k {
        lemma_owner_end(h, cfg, run, units, i, k - 1);
        lemma_owner_up(h, cfg, run, units, k - 1);
        let (a, b, c) = (led_of(run, units, i).0.owner, led_of(run, units, k - 1).0.owner, led_of(run, units, k).0.owner);
        assert forall|e: int| #[trigger] a.dom().contains(e) implies c.dom().contains(e) && a[e] == c[e] by {
            assert(b.dom().contains(e));
        }
    }
}

/// What `home_*.rs` has of a view at which the client had stayed.
#[verifier::spinoff_prover]
proof fn lemma_young_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, k: int, j: int, x: Addr, o: Map<int, int>)
    requires
        server_ok_run(h, cfg, run, units),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ms),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, j, x),
        led_of(run, units, k).0.owner.submap_of(o),
        homebody(h, whole_of(run, units, k)[j], x),
        whole_of(run, units, k)[j].len() > 0 ==> whole_of(run, units, k)[j][0] is Opened || whole_of(run, units, k)[j][0] is Refused,
        apart_all(pkts(h, whole_of(run, units, k)[j])),
        forall|at: int| #[trigger] o.contains_key(at) && o[at] == j && 0 <= at < h.len() && h[at] is Recv ==> came_for(h, ms[j], at),
    ensures
        young_had(h, cfg, ms[j], x, whole_of(run, units, k)[j]),
{
    hide(server_ok_run);
    let f = whole_of(run, units, k)[j];
    lemma_right_upto(h, cfg, ms, run, units, k, j, x);
    lemma_fits_upto(h, cfg, ms, run, units, k, j, x);
    lemma_roomy_upto(h, cfg, run, units, k, j, x, o);
    lemma_probes_upto(h, cfg, ms[j], f, o, j, x);
    crate::home_used::lemma_met_upto(h, cfg, ms, run, units, k, j, x);
    assert(all_met(h, cfg, ms[j], f, x)) by {
        reveal(crate::home_used::view_met);
    }
    lemma_grows_upto(h, cfg, ms[j], f, x);
    reveal(young_had);
}

/// One life, cut at one datagram.
#[verifier::spinoff_prover]
proof fn lemma_young_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, j: int, x: Addr, m: int, o: Map<int, int>)
    requires
        server_ok_run(h, cfg, run, units),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        o == led_of(run, units, units.len() as int).0.owner,
        tps_as(led_of(run, units, units.len() as int).0, ms),
        0 <= j < led_of(run, units, units.len() as int).0.ls.len(),
        ms[j].acts == whole_of(run, units, units.len() as int)[j],
        ms[j].acts.len() > 0 ==> ms[j].acts[0] is Opened || ms[j].acts[0] is Refused,
        apart_all(pkts(h, ms[j].acts)),
        forall|at: int| #[trigger] o.contains_key(at) && o[at] == j && 0 <= at < h.len() && h[at] is Recv ==> came_for(h, ms[j], at),
        home_until(h, ms[j], x, m),
    ensures
        young_had(h, cfg, ms[j], x, ms[j].acts.take(m)),
{
    hide(server_ok_run);
    let (l, n) = (ms[j], units.len() as int);
    lemma_wholes_upto(h, cfg, run, units, n, n);
    assert(whole_of(run, units, n).len() == led_of(run, units, n).0.ls.len()) by {
        reveal(wholes);
    }
    let i = lemma_cut_unit(h, cfg, run, units, n, j, m);
    let k = i + 1;
    crate::home_end::lemma_transmit_acts(h, cfg, run, units, i, j);
    lemma_wholes_upto(h, cfg, run, units, k, n);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(whole_of(run, units, k).len() == led_of(run, units, k).0.ls.len()) by {
        reveal(wholes);
    }
    let g = whole_of(run, units, k)[j];
    assert(g.is_prefix_of(l.acts));
    lemma_owner_end(h, cfg, run, units, k, n);
    lemma_cut_stayed(h, cfg, run, units, i, j, l, x, m, o);
    lemma_tps_end(h, cfg, run, units, ms, k, n);
    assert(homebody(h, g, x)) by {
        lemma_view_home(h, cfg, run, units, k, j, x, l, m);
    }
    assert(apart_all(pkts(h, g))) by {
        assert(l.acts.take(g.len() as int) =~= g);
        crate::act_ok::lemma_pkts_prefix(h, l.acts, g.len() as int);
        crate::home_full::lemma_apart_first(pkts(h, g), pkts(h, l.acts));
    }
    assert(g.len() > 0 && g[0] == l.acts[0]);
    lemma_young_view(h, cfg, run, units, ms, k, j, x, o);
    lemma_young_cut(h, cfg, l, x, g, m);
    assert(g.take(m) =~= l.acts.take(m));
}

/// The whole acts of a life that stayed are home, up to a cut; what the same transmit sent past it opened nothing.
#[verifier::spinoff_prover]
proof fn lemma_view_home(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, x: Addr, l: Life, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 < k <= units.len(),
        units[k - 1] is Transmit && led_of(run, units, k - 1).0.who[units[k - 1]->Transmit_slot] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        led_of(run, units, k - 1).0.ls.len() == led_of(run, units, k).0.ls.len(),
        whole_of(run, units, k)[j].is_prefix_of(l.acts),
        whole_of(run, units, k - 1)[j].len() < m <= whole_of(run, units, k)[j].len(),
        homebody(h, l.acts.take(m), x),
        stayed(h, led_of(run, units, k).0, j, x),
    ensures
        homebody(h, whole_of(run, units, k)[j], x),
{
    hide(server_ok_run);
    let i = k - 1;
    let (old, u, new) = (run[i], units[i], run[k]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
    let fs = whole_of(run, units, i);
    let (b, g) = (fs[j], whole_of(run, units, k)[j]);
    let n = w.ls[j].acts.len() as int;
    let xs = w2.ls[j].acts.skip(n);
    lemma_unit_at(h, cfg, run, units, i);
    let q = |y: Act| !(y is Opened) && !(y is Refused) && !(y is Dropped) && !(y is Path);
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
        lemma_unit_grew(h, old, u, new, w, w2, j);
        assert(n <= w2.ls[j].acts.len());
        crate::home_end::lemma_transmit_acts(h, cfg, run, units, i, j);
        assert forall|v: int, a: Seq<Act>| 0 <= v < xs.len() && !is_rec(xs[v]) implies q(#[trigger] moved(a, xs[v])) by {
            assert(xs[v] == w2.ls[j].acts[n + v]);
            assert(w2.ls[j].acts[n + v] is Sent);
        }
    }
    assert(whole_of(run, units, k) == whole_next(old, u, new, w, w2, fs));
    crate::sent_on::lemma_gained(h, old, u, new, w, w2, fs, j, q);
    reveal(goes_on);
    reveal(homebody);
    let c = l.acts.take(m);
    assert forall|v: int| 0 <= v < g.len() implies home_act(h, #[trigger] g[v], x) by {
        if v < b.len() {
            assert(c[v] == g[v]);
        } else {
            assert(q(g[v]));
        }
    }
}

proof fn lemma_tps_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ms),
    ensures
        tps_as(led_of(run, units, i).0, ms),
    decreases k - i,
{
    hide(server_ok_run);
    if i < k {
        lemma_tps_back(h, cfg, ms, run, units, k - 1);
        lemma_tps_end(h, cfg, run, units, ms, i, k - 1);
    }
}

/// Of each whole life at the end of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_before_moved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
    ensures
        before_moved(h, cfg, whole(run, units, ls)[j]),
{
    hide(server_ok_run);
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    let o = led_of(run, units, n).0.owner;
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    lemma_let_owner(h, cfg, run, units, ls);
    lemma_timed_of(h, cfg, ls, j);
    lemma_timed_of(h, cfg, ms, j);
    lemma_let_came(h, ls, ms, o, j);
    crate::home_full::lemma_rise_apart(h, ms[j]);
    if ms[j].acts.len() > 0 {
        assert(same_life(ls[j], ms[j])) by {
            reveal(same_lives);
        }
        assert(ticks_ok(h, ls[j]));
        reveal(same_life);
        lemma_strip_len(ls[j].acts);
        lemma_strip_len(ms[j].acts);
        assert(blank(ms[j].acts[0]) == blank(ls[j].acts[0]));
    }
    assert forall|x: Addr, m: int| #[trigger] home_until(h, ms[j], x, m) implies young_had(h, cfg, ms[j], x, ms[j].acts.take(m)) by {
        lemma_young_of(h, cfg, run, units, ms, j, x, m, o);
    }
    reveal(before_moved);
}

} // verus!
