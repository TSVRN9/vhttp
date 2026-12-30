//! What a view's facts of every path (`paths_packet::view_all`, `ledger`) owe to no induction, and what keeps them (row mm-rec-paths,
//! docs/areas/cl-recpaths.md): the ledger holds of every view of every run; the act that says the connection is elsewhere
//! (`fits_run::roaded`) changes none of them; so a delivered datagram gives them of the whole acts its unit wrote.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::paths_q::queue_ok;
#[cfg(verus_keep_ghost)]
use crate::paths_q_ack::{age_ok, flying_ok, lemma_queue_as, lemma_queue_ok_as, queued};
use crate::decided::{agrees, all_judged, decided};
#[cfg(verus_keep_ghost)]
use crate::decided::lemma_agrees_as;
use crate::exact::*;
use crate::fits_run::roaded;
use crate::home_rtt::tps_as;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::paths_fated::*;
use crate::paths_heard::*;
use crate::paths_packet::*;
use crate::paths_win::win_all;
#[cfg(verus_keep_ghost)]
use crate::paths_home::same_cwnd;
#[cfg(verus_keep_ghost)]
use crate::pathed::{lemma_turned_judged, last_opened, lemma_last_opened, lemma_pathed_judged, lemma_turned_decided, lemma_turned_frames, lemma_turned_last, on_road, pathed, road, turned};
use crate::recs::{flights, recs_told, tied};
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::ld_run::{LdRun, LdState};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The ledger, of every view
// =====================================================================================================================

/// At every view of every run, of every open slot with a life: recovery's records are the life's packets and the acts say of them what
/// recovery's state does.
#[verifier::spinoff_prover]
pub proof fn lemma_ledger_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let r = run[k].slots[c].q.h3s.conn.ld;
            ledger(h, whole_of(run, units, k)[j], r, r.steps.len() as int, run[k].slots[c].addrs)
        }),
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
    if k == 0 {
        assert(led_of(run, units, k).0.who =~= Map::<ConnId, int>::empty());
    }
    let j = w.who[c];
    let s = run[k];
    let (r, m) = (s.slots[c].q.h3s.conn.ld, s.slots[c].addrs);
    lemma_unit_at(h, cfg, run, units, k - 1);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(world_ok(s, w) && recs_told(s, w) && s.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    lemma_told_last(h, s, w, c);
    assert(0 <= j < w.ls.len() && fs.len() == w.ls.len()) by {
        reveal(wholes);
    }
    let a = fs[j];
    lemma_whole_flights(h, w.ls, fs, j);
    lemma_judged_upto(h, cfg, run, units, k);
    assert(agrees(a, r, r.steps.len() as int) && all_judged(h, a)) by {
        reveal(judged_at);
    }
    assert(r.steps.take(r.steps.len() as int) =~= r.steps);
}

// =====================================================================================================================
// The act that says where the connection is
// =====================================================================================================================

/// No act of `a` from the `i`th on opened a packet.
pub open spec fn shut(a: Seq<Act>, i: int) -> bool {
    forall|v: int| i <= v < a.len() ==> !((#[trigger] a[v]) is Opened)
}

proof fn lemma_shut_back(a: Seq<Act>, i: int)
    requires
        0 <= i < a.len(),
        shut(a, i),
    ensures
        shut(a.drop_last(), i),
        !(a.last() is Opened),
        a.drop_last().push(a.last()) == a,
{
    assert forall|v: int| i <= v < a.drop_last().len() implies !((#[trigger] a.drop_last()[v]) is Opened) by {
        assert(a.drop_last()[v] == a[v]);
    }
    assert(a[a.len() - 1] == a.last());
    assert(a.drop_last().push(a.last()) =~= a);
}

pub proof fn lemma_turned_pkts(h: Seq<Ev>, a: Seq<Act>, i: int, to: Addr)
    requires
        0 <= i <= a.len(),
    ensures
        pkts(h, turned(a, i, to)) == pkts(h, a),
    decreases a.len(),
{
    lemma_turned_last(a, i, to);
    if i == a.len() {
        assert(a.push(Act::Path { to }).drop_last() =~= a);
        assert(pkts(h, a.push(Act::Path { to })) =~= pkts(h, a));
    } else {
        let c = turned(a.drop_last(), i, to);
        lemma_turned_pkts(h, a.drop_last(), i, to);
        assert(c.push(a.last()).drop_last() =~= c);
    }
}

/// The addresses are confirmed where they were: both at a packet opened among the first `i` acts.
proof fn lemma_turned_takes(h: Seq<Ev>, a: Seq<Act>, i: int, to: Addr, n: int, x: Addr)
    requires
        0 < i <= a.len(),
        shut(a, i),
    ensures
        0 <= n <= i ==> turned(a, i, to).take(n) == a.take(n),
        i < n <= turned(a, i, to).len() ==> !confirms(h, turned(a, i, to).take(n), x),
        i < n <= a.len() ==> !confirms(h, a.take(n), x),
{
    let b = turned(a, i, to);
    lemma_turned_last(a, i, to);
    if 0 <= n <= i {
        assert(b.take(n) =~= a.take(n));
    }
    if i < n <= b.len() {
        if n == i + 1 {
            assert(b.take(n).last() == (Act::Path { to }));
        } else {
            assert(b.take(n).last() == a[n - 2]);
            assert(!(a[n - 2] is Opened));
        }
    }
    if i < n <= a.len() {
        assert(a.take(n).last() == a[n - 1]);
        assert(!(a[n - 1] is Opened));
    }
}

proof fn lemma_turned_drop(h: Seq<Ev>, a: Seq<Act>, i: int, to: Addr, x: Pkt)
    requires
        0 < i <= a.len(),
    ensures
        before_drop(h, turned(a, i, to), x) == before_drop(h, a, x),
{
    hide(before_drop);
    hide(turned);
    hide(pkts);
    hide(find_pkt);
    if before_drop(h, turned(a, i, to), x) {
        lemma_drop_back(h, a, i, to, x);
    }
    if before_drop(h, a, x) {
        lemma_drop_on(h, a, i, to, x);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_drop_back(h: Seq<Ev>, a: Seq<Act>, i: int, to: Addr, x: Pkt)
    requires
        0 < i <= a.len(),
        before_drop(h, turned(a, i, to), x),
    ensures
        before_drop(h, a, x),
{
    hide(pkts);
    hide(find_pkt);
    let b = turned(a, i, to);
    let n = choose|n: int| 0 <= n < b.len() && #[trigger] b[n] == (Act::Dropped { to: x.to }) && find_pkt(pkts(h, b.take(n)), x.k, x.pn) is Some;
    let v = lemma_turned_index(h, a, i, to, n);
    assert(a[v] == b[n]);
}

#[verifier::spinoff_prover]
proof fn lemma_drop_on(h: Seq<Ev>, a: Seq<Act>, i: int, to: Addr, x: Pkt)
    requires
        0 < i <= a.len(),
        before_drop(h, a, x),
    ensures
        before_drop(h, turned(a, i, to), x),
{
    hide(pkts);
    hide(find_pkt);
    let b = turned(a, i, to);
    let v = choose|v: int| 0 <= v < a.len() && #[trigger] a[v] == (Act::Dropped { to: x.to }) && find_pkt(pkts(h, a.take(v)), x.k, x.pn) is Some;
    let n = if v < i { v } else { v + 1 };
    lemma_turned_last(a, i, to);
    let w = lemma_turned_index(h, a, i, to, n);
    assert(w == v);
    assert(b[n] == a[v]);
}

/// Where an act of `turned` that is not the new one was, and what was sent before it.
proof fn lemma_turned_index(h: Seq<Ev>, a: Seq<Act>, i: int, to: Addr, n: int) -> (v: int)
    requires
        0 < i <= a.len(),
        0 <= n <= a.len(),
    ensures
        n != i ==> v == (if n < i { n } else { n - 1 }) && turned(a, i, to)[n] == a[v] && pkts(h, turned(a, i, to).take(n)) == pkts(h, a.take(v)),
        n == i ==> turned(a, i, to)[n] == (Act::Path { to }),
{
    let b = turned(a, i, to);
    let v = if n < i { n } else { n - 1 };
    if n < i {
        assert(b.take(n) =~= a.take(n));
        assert(b[n] == a[n]);
    } else if n > i {
        assert(b.take(n) =~= turned(a.take(n - 1), i, to));
        lemma_turned_pkts(h, a.take(n - 1), i, to);
        assert(b[n] == a[n - 1]);
    } else {
        assert(b[n] == (Act::Path { to }));
    }
    v
}

#[verifier::spinoff_prover]
pub proof fn lemma_turned_old(h: Seq<Ev>, a: Seq<Act>, i: int, to: Addr, x: Pkt)
    requires
        0 < i <= a.len(),
        shut(a, i),
    ensures
        too_old(h, turned(a, i, to), x) == too_old(h, a, x),
{
    hide(find_pkt);
    hide(pkts);
    hide(confirms);
    hide(before_drop);
    hide(turned);
    let b = turned(a, i, to);
    lemma_turned_last(a, i, to);
    lemma_turned_drop(h, a, i, to, x);
    if exists|n: int| 0 <= n <= b.len() && #[trigger] confirms(h, b.take(n), x.to) && find_pkt(pkts(h, b.take(n)), x.k, x.pn) is Some {
        let n = choose|n: int| 0 <= n <= b.len() && #[trigger] confirms(h, b.take(n), x.to) && find_pkt(pkts(h, b.take(n)), x.k, x.pn) is Some;
        lemma_turned_takes(h, a, i, to, n, x.to);
        assert(confirms(h, a.take(n), x.to));
    }
    if exists|n: int| 0 <= n <= a.len() && #[trigger] confirms(h, a.take(n), x.to) && find_pkt(pkts(h, a.take(n)), x.k, x.pn) is Some {
        let n = choose|n: int| 0 <= n <= a.len() && #[trigger] confirms(h, a.take(n), x.to) && find_pkt(pkts(h, a.take(n)), x.k, x.pn) is Some;
        lemma_turned_takes(h, a, i, to, n, x.to);
        assert(confirms(h, b.take(n), x.to));
    }
}

/// The window and the round trip of `x` are what they were.
#[verifier::spinoff_prover]
pub proof fn lemma_turned_paths(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr, x: Addr)
    requires
        0 < i <= a.len(),
        shut(a, i),
    ensures
        cc(h, turned(a, i, to), x) == cc(h, a, x),
        rtt(h, cfg, l, turned(a, i, to), x) == rtt(h, cfg, l, a, x),
    decreases a.len(),
{
    lemma_turned_last(a, i, to);
    if i == a.len() {
        let b = a.push(Act::Path { to });
        assert(b.drop_last() =~= a);
        assert(b.last() == (Act::Path { to }));
        assert(!confirms(h, b, x));
        assert(cc(h, b, x) == cc(h, a, x));
        assert(rtt(h, cfg, l, b, x) == rtt(h, cfg, l, a, x));
    } else {
        let (d, y) = (a.drop_last(), a.last());
        let e = turned(d, i, to);
        lemma_shut_back(a, i);
        lemma_turned_paths(h, cfg, l, d, i, to, x);
        lemma_turned_after(h, cfg, l, d, e, y, x, i, to);
    }
}

/// ... an act that opens no packet, put on both.
#[verifier::spinoff_prover]
proof fn lemma_turned_after(h: Seq<Ev>, cfg: SpecConfig, l: Life, d: Seq<Act>, e: Seq<Act>, y: Act, x: Addr, i: int, to: Addr)
    requires
        0 < i <= d.len(),
        shut(d, i),
        e == turned(d, i, to),
        !(y is Opened),
        cc(h, e, x) == cc(h, d, x),
        rtt(h, cfg, l, e, x) == rtt(h, cfg, l, d, x),
    ensures
        cc(h, e.push(y), x) == cc(h, d.push(y), x),
        rtt(h, cfg, l, e.push(y), x) == rtt(h, cfg, l, d.push(y), x),
{
    let (b, c) = (d.push(y), e.push(y));
    assert(b.drop_last() =~= d);
    assert(c.drop_last() =~= e);
    assert(b.last() == y && c.last() == y);
    assert(!confirms(h, b, x) && !confirms(h, c, x));
    lemma_turned_pkts(h, d, i, to);
    lemma_turned_decided(h, d, i, to);
    if y is Counted {
        let (k, pn) = (y->Counted_k, y->Counted_pn);
        assert(is_acked(e, k, pn) == is_acked(d, k, pn));
        if let Some(z) = find_pkt(pkts(h, d), k, pn) {
            lemma_turned_old(h, d, i, to, z);
        }
    }
}

/// `view_all` and `ledger` of the acts `a` are those of the acts with the act that says where the connection is, after the last packet
/// opened (RFC 9000 §9.5).
#[verifier::spinoff_prover]
pub proof fn lemma_roaded_view(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, new: SpecServer, c: ConnId, a: Seq<Act>, n: int, s: LdState, r: LdRun, v: int, m: Map<PathId, Addr>)
    requires
        0 <= n,
        view_all(h, cfg, l, a, s, m),
        ledger(h, a, r, v, m),
    ensures
        view_all(h, cfg, l, roaded(old, new, c, a, n), s, m),
        ledger(h, roaded(old, new, c, a, n), r, v, m),
        queued(h, a, s, m) ==> queued(h, roaded(old, new, c, a, n), s, m),
{
    if on_road(old, new, c) {
        let (from, to) = (road(old, c), road(new, c));
        let b = pathed(new.hist, a, n, from, to);
        lemma_pathed_judged(h, new.hist, a, n, from, to);
        reveal(pathed);
        lemma_last_opened(a, n);
        let i = last_opened(a, n);
        if b != a {
            assert(b == turned(a, i, to));
            assert(shut(a, i));
            lemma_turned_view(h, cfg, l, a, i, to, s, m);
            lemma_turned_decided(h, a, i, to);
            lemma_turned_queued(h, a, i, to, s, m);
        }
        assert(agrees(b, r, v));
    }
}

/// The act that says where the connection is leaves the controller's queue: it confirms, drops and acknowledges nothing.
#[verifier::spinoff_prover]
proof fn lemma_turned_queued(h: Seq<Ev>, a: Seq<Act>, i: int, to: Addr, s: LdState, m: Map<PathId, Addr>)
    requires
        0 < i <= a.len(),
        shut(a, i),
    ensures
        queued(h, a, s, m) ==> queued(h, turned(a, i, to), s, m),
{
    hide(too_old);
    hide(pkts);
    hide(find_pkt);
    hide(queue_ok);
    hide(flying_ok);
    if queued(h, a, s, m) {
        let b = turned(a, i, to);
        lemma_turned_pkts(h, a, i, to);
        lemma_turned_last(a, i, to);
        assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) == is_acked(a, k, pn) by {
            assert(b.len() == a.len() + 1 && b[i] == (Act::Path { to }));
            if is_acked(b, k, pn) {
                let x = choose|x: int| 0 <= x < b.len() && ((#[trigger] b[x]) matches Act::Acked { k: k2, pn: p, .. } && k2 == k && p == pn);
                assert(x != i);
                assert(b[x] == a[if x < i { x } else { x - 1 }]);
            }
            if is_acked(a, k, pn) {
                let x = choose|x: int| 0 <= x < a.len() && ((#[trigger] a[x]) matches Act::Acked { k: k2, pn: p, .. } && k2 == k && p == pn);
                assert(a[x] == b[if x < i { x } else { x + 1 }]);
            }
        }
        assert forall|p: PathId, e: u32, x: Pkt| m.contains_key(p) && s.v.cc.contains_key(p) && m[p] == x.to && find_pkt(pkts(h, a), x.k, x.pn) is Some
            && #[trigger] age_ok(h, a, s, p, e, x) implies age_ok(h, b, s, p, e, x) by {
            lemma_turned_old(h, a, i, to, x);
        }
        lemma_queue_as(h, a, b, s, s, m);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_turned_view(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr, s: LdState, m: Map<PathId, Addr>)
    requires
        0 < i <= a.len(),
        shut(a, i),
        view_all(h, cfg, l, a, s, m),
    ensures
        view_all(h, cfg, l, turned(a, i, to), s, m),
        pkts(h, turned(a, i, to)) == pkts(h, a),
{
    let b = turned(a, i, to);
    lemma_turned_pkts(h, a, i, to);
    lemma_turned_frames(h, a, i, to);
    lemma_turned_decided(h, a, i, to);
    assert(rtt_all(h, cfg, l, b, s, m) && win_all(h, b, s, m)) by {
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == rtt(h, cfg, l, b, m[p])
            && same_cwnd(cc(h, b, m[p]), s.v.cc[p]) by {
            lemma_turned_paths(h, cfg, l, a, i, to, m[p]);
        }
    }
    assert forall|k: PacketKind| s.v.space_gen[#[trigger] quic::api::recovery::sp(k)] == 0 implies space_tab(h, b, k, s, m) by {
        lemma_turned_space(h, a, i, to, k, s, m);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_turned_space(h: Seq<Ev>, a: Seq<Act>, i: int, to: Addr, k: PacketKind, s: LdState, m: Map<PathId, Addr>)
    requires
        0 < i <= a.len(),
        shut(a, i),
        space_tab(h, a, k, s, m),
    ensures
        space_tab(h, turned(a, i, to), k, s, m),
{
    let b = turned(a, i, to);
    lemma_turned_pkts(h, a, i, to);
    lemma_turned_frames(h, a, i, to);
    lemma_turned_decided(h, a, i, to);
    reveal(space_tab);
    let sp = quic::api::recovery::sp(k);
    assert(aloft_tab(h, a, k, s, m, undecided(a)));
    assert forall|v: int| 0 <= v < pkts(h, b).len() && (#[trigger] pkts(h, b)[v]).k == k && pkts(h, b)[v].counts implies undecided(b)(pkts(h, b)[v]) == aloft_at(
        s.fl[sp], pkts(h, b)[v], m) by {
        let x = pkts(h, a)[v];
        assert(undecided(a)(x) == aloft_at(s.fl[sp], x, m));
        assert(decided(b, x.k, x.pn) == decided(a, x.k, x.pn));
    }
    assert forall|y: int| 0 <= y < s.fl[sp].len() implies #[trigger] of_tab(h, b, k, s, m, y) by {
        assert(of_tab(h, a, k, s, m, y));
        reveal(of_tab);
        let r = s.fl[sp][y];
        let v = choose|v: int| 0 <= v < pkts(h, a).len() && (#[trigger] pkts(h, a)[v]).k == k && pkts(h, a)[v].counts && rec_at(r, pkts(h, a)[v], m)
            && (r.epoch == s.v.cc[r.path].epoch) == !too_old(h, a, pkts(h, a)[v]);
        lemma_turned_old(h, a, i, to, pkts(h, a)[v]);
        assert(pkts(h, b)[v] == pkts(h, a)[v]);
    }
}

// =====================================================================================================================
// A delivered datagram
// =====================================================================================================================

/// Every path of the open slot `c` has at view `k` what the acts of its life say (`paths_packet::view_all`): the round trip, the window,
/// and in each space in use the largest number named and in flight what no act decided.
#[verifier::opaque]
pub open spec fn carried(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    view_all(h, cfg, ls[j], whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state(), run[k].slots[c].addrs)
}

/// The controller's queue and what flies are the acts' at view `k` of the open slot `c`.
#[verifier::opaque]
pub open spec fn queued_at(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    queued(h, whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state(), run[k].slots[c].addrs)
}

/// Unit `i` delivers a datagram to the slot `c` (`dg_case`): `carried` after it, from `carried` before and its packets `all_held`.
#[verifier::spinoff_prover]
pub proof fn lemma_dg_whole(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        dg_case(run, units, i, c),
        carried(h, cfg, ls, run, units, i, c),
        dg_of(cfg, ls, run, units, h, i, c).all_held(),
        lasting_new(h, cfg, ls, run, units, i, c),
        pg_queue(h, run, units, i, c),
    ensures
        led_of(run, units, i + 1).0.who.contains_key(c) && led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        carried(h, cfg, ls, run, units, i + 1, c),
{
    hide(server_ok_run);
    let w = led_of(run, units, i).0;
    let j = w.who[c];
    assert(view_all(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs)) by {
        reveal(carried);
    }
    let a = lemma_dg_next(h, cfg, ls, run, units, i, c);
    lemma_carried_dg(h, cfg, ls, run, units, i + 1, c, run[i], run[i + 1], a, whole_of(run, units, i)[j].len() as int);
}

#[verifier::spinoff_prover]
proof fn lemma_carried_dg(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, old: SpecServer, new: SpecServer, a: Seq<Act>, n: int)
    requires
        0 <= n,
        ({
            let j = led_of(run, units, k).0.who[c];
            let r = run[k].slots[c].q.h3s.conn.ld;
            &&& whole_of(run, units, k)[j] == roaded(old, new, c, a, n)
            &&& view_all(h, cfg, ls[j], a, r.now_state(), run[k].slots[c].addrs)
            &&& ledger(h, a, r, r.steps.len() as int, run[k].slots[c].addrs)
        }),
    ensures
        carried(h, cfg, ls, run, units, k, c),
{
    hide(led_of);
    hide(whole_of);
    let j = led_of(run, units, k).0.who[c];
    let r = run[k].slots[c].q.h3s.conn.ld;
    lemma_roaded_view(h, cfg, ls[j], old, new, c, a, n, r.now_state(), r, r.steps.len() as int, run[k].slots[c].addrs);
    reveal(carried);
}

/// ... and the controller's queue and what flies, from before it to after.
#[verifier::spinoff_prover]
pub proof fn lemma_dg_queue(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        dg_case(run, units, i, c),
        carried(h, cfg, ls, run, units, i, c),
        dg_of(cfg, ls, run, units, h, i, c).all_held(),
        queued_at(h, run, units, i, c),
        lasting_new(h, cfg, ls, run, units, i, c),
        pg_queue(h, run, units, i, c),
    ensures
        queued_at(h, run, units, i + 1, c),
{
    hide(server_ok_run);
    hide(queued);
    let j = led_of(run, units, i).0.who[c];
    assert(view_all(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs)) by {
        reveal(carried);
    }
    assert(queued(h, whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs)) by {
        reveal(queued_at);
    }
    let a = lemma_dg_next(h, cfg, ls, run, units, i, c);
    lemma_queue_road(h, cfg, ls, run, units, i + 1, c, run[i], run[i + 1], a, whole_of(run, units, i)[j].len() as int);
}

#[verifier::spinoff_prover]
proof fn lemma_queue_road(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, old: SpecServer, new: SpecServer, a: Seq<Act>, n: int)
    requires
        0 <= n,
        ({
            let j = led_of(run, units, k).0.who[c];
            let r = run[k].slots[c].q.h3s.conn.ld;
            &&& whole_of(run, units, k)[j] == roaded(old, new, c, a, n)
            &&& view_all(h, cfg, ls[j], a, r.now_state(), run[k].slots[c].addrs)
            &&& ledger(h, a, r, r.steps.len() as int, run[k].slots[c].addrs)
            &&& queued(h, a, r.now_state(), run[k].slots[c].addrs)
        }),
    ensures
        queued_at(h, run, units, k, c),
{
    hide(led_of);
    hide(whole_of);
    hide(queued);
    hide(view_all);
    hide(ledger);
    let j = led_of(run, units, k).0.who[c];
    let r = run[k].slots[c].q.h3s.conn.ld;
    lemma_roaded_view(h, cfg, ls[j], old, new, c, a, n, r.now_state(), r, r.steps.len() as int, run[k].slots[c].addrs);
    reveal(queued_at);
}

/// The path act of a timer (`woven::strayed`) stands last and is none of the datagrams: what the ledger and the views read of
/// the acts is the same with it, both ways.
pub proof fn lemma_strayed_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Seq<Act>)
    ensures
        flights(h, strayed(old, u, new, c, g)) == flights(h, g),
        pkts(h, strayed(old, u, new, c, g)) == pkts(h, g),
        forall|x: Addr| #[trigger] cc(h, strayed(old, u, new, c, g), x) == cc(h, g, x),
        forall|x: Addr| #[trigger] rtt(h, cfg, l, strayed(old, u, new, c, g), x) == rtt(h, cfg, l, g, x),
        all_judged(h, strayed(old, u, new, c, g)) == all_judged(h, g),
        forall|r: LdRun, i: int| #[trigger] agrees(strayed(old, u, new, c, g), r, i) == agrees(g, r, i),
{
    if strays(old, u, new, c) && g.len() > 0 {
        let (n, to) = (g.len() as int, road(new, c));
        let y = g.push(Act::Path { to });
        lemma_turned_last(g, n, to);
        lemma_turned_pkts(h, g, n, to);
        lemma_turned_decided(h, g, n, to);
        assert(y.drop_last() =~= g);
        assert forall|x: Addr| #[trigger] cc(h, y, x) == cc(h, g, x) by {
            lemma_turned_paths(h, cfg, l, g, n, to, x);
        }
        assert forall|x: Addr| #[trigger] rtt(h, cfg, l, y, x) == rtt(h, cfg, l, g, x) by {
            lemma_turned_paths(h, cfg, l, g, n, to, x);
        }
        if all_judged(h, g) {
            lemma_turned_judged(h, g, n, to);
        }
        assert(all_judged(h, y) ==> all_judged(h, g)) by {
            reveal(all_judged);
            if all_judged(h, y) {
                assert forall|m: int| 0 <= m < g.len() implies y[m] == #[trigger] g[m] && y.take(m) == g.take(m) by {
                    assert(y.take(m) =~= g.take(m));
                }
            }
        }
        assert forall|r: LdRun, i: int| #[trigger] agrees(y, r, i) == agrees(g, r, i) by {
            if agrees(y, r, i) {
                lemma_agrees_as(y, g, r, i);
            }
            if agrees(g, r, i) {
                lemma_agrees_as(g, y, r, i);
            }
        }
    }
}

/// ... and a view that holds without it holds with it, the controller's queue too.
pub proof fn lemma_strayed_views(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Seq<Act>, s: LdState, m: Map<PathId, Addr>)
    ensures
        view_all(h, cfg, l, g, s, m) ==> view_all(h, cfg, l, strayed(old, u, new, c, g), s, m),
        queue_ok(h, g, s, m) ==> queue_ok(h, strayed(old, u, new, c, g), s, m),
{
    if strays(old, u, new, c) && g.len() > 0 {
        let (n, to) = (g.len() as int, road(new, c));
        lemma_turned_last(g, n, to);
        if view_all(h, cfg, l, g, s, m) {
            lemma_turned_view(h, cfg, l, g, n, to, s, m);
        }
        if queue_ok(h, g, s, m) {
            let y = g.push(Act::Path { to });
            lemma_turned_pkts(h, g, n, to);
            assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(y, k, pn) == is_acked(g, k, pn) by {
                lemma_turned_decided(h, g, n, to);
            }
            assert forall|p: PathId, e: u32, x: Pkt| m.contains_key(p) && s.v.cc.contains_key(p) && m[p] == x.to && find_pkt(pkts(h, g), x.k, x.pn) is Some
                && #[trigger] age_ok(h, g, s, p, e, x) implies age_ok(h, y, s, p, e, x) by {
                lemma_turned_old(h, g, n, to, x);
            }
            lemma_queue_ok_as(h, g, y, s, m);
        }
    }
}

} // verus!
