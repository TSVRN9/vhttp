//! What a datagram adds to the path it goes on, wherever its client is (row mm-rec-paths; RFC 9002 §7): where no record made room since its
//! transmit began, or since its transmit began up to its last packet, a datagram with a packet in flight that is no probe of a PTO fits in the
//! congestion window of its address as the acts before it leave it, and no lost packet is kept from the controller.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::*;
use crate::home::*;
use crate::home_cc::*;
use crate::home_end::lemma_put_all_sent;
use crate::home_fits::*;
use crate::judged_run::*;
use crate::master::*;
use crate::paths_load::lemma_load_to;
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::lost_pending;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::n_sent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{lemma_sents_grow, lemma_sents_take};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::sents;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{carries, flying};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fired::{cut, lemma_cut};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits_on::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_marks::sent_bytes;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_out::owing;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, makes_room};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::{PathId, SpecOutPacket};
use quic::payload::PacketKind;

use crate::paths_win::win_all;

verus! {

/// Recovery's window on each path `m` names is the one the acts `a` have for its address. Only `cwnd`: the rest of `same_window` compares
/// the controller's epoch, which recovery counts up at each validation and the acts do not.
pub open spec fn windows_told(h: Seq<Ev>, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>) -> bool {
    &&& crate::slot_paths::addrs_apart(m)
    &&& forall|q: PathId| #[trigger] m.contains_key(q) ==> s.v.cc.contains_key(q) && s.v.cc[q].cwnd == cc(h, a, m[q]).cwnd
}

/// What a transmit of a life begins with, wherever its client is: the acts `b` stand as recovery's history `r` at its step `o`, each path `m`
/// names with the window they say (`windows_told`).
#[verifier::opaque]
pub open spec fn paths_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>) -> bool {
    &&& starts_at(h, r, true, o, b, xs, m)
    &&& even(h, r, o, b)
    &&& polls_on(r, o)
    &&& owed_by(h, b, r.at(o))
    &&& crate::rooms::rooms_between(h, r, o, b, xs)
    &&& forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent
    &&& windows_told(h, b, r.at(o), m)
    &&& crate::amps::no_drop(b)
    &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, l, b, k) == given_up(r.at(o), k)
}

/// The datagram `n` of `xs` fits the path it goes on, after the acts `f`.
pub open spec fn path_fits(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    ||| none_kept(h, cfg, l, f) && flight_bytes(h, cfg, l, f, ev_peer(h[at])) + ps_flight(ps) <= cc(h, f, ev_peer(h[at])).cwnd
    ||| probes(h, f) > 0 && can_probe(ps)
}

/// Datagrams leave each window as it was.
proof fn lemma_cc_sent(h: Seq<Ev>, b: Seq<Act>, zs: Seq<Act>, to: Addr)
    requires
        forall|i: int| 0 <= i < zs.len() ==> (#[trigger] zs[i]) is Sent,
    ensures
        cc(h, b + zs, to) == cc(h, b, to),
    decreases zs.len(),
{
    if zs.len() == 0 {
        assert(b + zs =~= b);
    } else {
        let ys = zs.drop_last();
        assert forall|i: int| 0 <= i < ys.len() implies (#[trigger] ys[i]) is Sent by {
            assert(ys[i] == zs[i]);
        }
        lemma_cc_sent(h, b, ys, to);
        let a = b + zs;
        assert(a.drop_last() =~= b + ys);
        assert(a.last() == zs[zs.len() - 1]);
        assert(!confirms(h, a, to));
    }
}

/// The history cut at step `p`, where datagram `n` begins, stands beside the acts up to there.
#[verifier::spinoff_prover]
proof fn lemma_cut_stands(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, b: Seq<Act>, xs: Seq<Act>, n: int, f: Seq<Act>, p: int)
    requires
        ld_ok(r),
        tied(sents(r.steps), flights(h, b) + flights(h, xs), m),
        0 <= n <= xs.len(),
        0 <= p <= r.steps.len(),
        n_sent(r, p) == flights(h, b).len() + flights(h, xs.take(n)).len(),
        flights(h, f) == flights(h, b) + flights(h, xs.take(n)),
        agrees(f, r, p),
    ensures
        ld_ok(cut(r, p)),
        cut(r, p).now_state() == r.at(p),
        agrees(f, cut(r, p), cut(r, p).steps.len() as int),
        tied(sents(cut(r, p).steps), flights(h, f), m),
{
    let c = cut(r, p);
    let zs = xs.take(n);
    quic::api_spec::ld_run::lemma_grew_refl(cut(r, 0));
    assert(r.grew(cut(r, 0))) by {
        reveal(LdRun::grew);
        assert(r.steps.take(0) =~= cut(r, 0).steps);
    }
    lemma_cut(cut(r, 0), r, p);
    lemma_agrees_cut(f, r, p);
    lemma_flights_cat(h, b, zs);
    lemma_flights_cat(h, zs, xs.skip(n));
    assert(zs + xs.skip(n) =~= xs);
    let k = n_sent(r, p);
    let fs = flights(h, b) + flights(h, xs);
    lemma_sents_prefix(r.steps, p);
    lemma_tied_take(sents(r.steps), fs, m, k);
    assert(fs.take(k) =~= flights(h, f));
}

/// Where no record made room from step `o` to `p`, path `q`'s window at `p` is the one the acts have, datagrams since or not.
#[verifier::spinoff_prover]
proof fn lemma_path_window(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, p: int, b: Seq<Act>, zs: Seq<Act>, m: Map<PathId, Addr>, q: PathId)
    requires
        ld_ok(r),
        polls_on(r, o),
        0 <= o <= p <= r.steps.len(),
        m.contains_key(q),
        windows_told(h, b, r.at(o), m),
        forall|i: int| 0 <= i < zs.len() ==> (#[trigger] zs[i]) is Sent,
        forall|v: int| o <= v < p ==> !makes_room((#[trigger] r.steps[v]).act),
    ensures
        r.at(p).v.cc.contains_key(q),
        r.at(p).v.cc[q].cwnd == cc(h, b + zs, m[q]).cwnd,
{
    lemma_cc_sent(h, b, zs, m[q]);
    lemma_even_on(r, o, o, p, q);
}

/// Where no record made room from step `o` up to datagram `n`: what path `q`, to the datagram's address, has at its first step, the acts have.
#[verifier::spinoff_prover]
proof fn lemma_path_load(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, q: PathId)
    requires
        paths_from(h, cfg, l, r, o, b, xs, m),
        0 <= n < xs.len(),
        m.contains_key(q),
        o <= stop(r, true, o, xs, n) <= r.steps.len(),
        n_sent(r, stop(r, true, o, xs, n)) == flights(h, b).len() + flights(h, xs.take(n)).len(),
        forall|v: int| o <= v < stop(r, true, o, xs, n) ==> !makes_room((#[trigger] r.steps[v]).act),
    ensures
        ({
            let (p, f) = (stop(r, true, o, xs, n), weave(r, m, true, o, b, xs, n));
            &&& f == b + xs.take(n)
            &&& r.at(p).v.cc.contains_key(q)
            &&& r.at(p).v.cc[q].cwnd == cc(h, f, m[q]).cwnd
            &&& r.at(p).v.cc[q].bytes_in_flight == flight_bytes(h, cfg, l, f, m[q])
            &&& agrees(f, r, p) && all_judged(h, f)
            &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, l, f, k) == given_up(r.at(p), k)
        }),
{
    hide(discarded);
    let p = stop(r, true, o, xs, n);
    let zs = xs.take(n);
    assert(starts_at(h, r, true, o, b, xs, m) && polls_on(r, o) && crate::amps::no_drop(b) && windows_told(h, b, r.at(o), m)) by {
        reveal(paths_from);
    }
    lemma_weave_puts(h, r, m, o, b, xs, n);
    assert forall|i: int| 0 <= i < zs.len() implies (#[trigger] zs[i]) is Sent by {
        assert(zs[i] == xs[i]);
        reveal(paths_from);
    }
    lemma_put_all_sent(b, zs);
    let f = b + zs;
    lemma_judged_weave(h, r, m, true, o, b, xs, m, n);
    assert(ld_ok(r) && 0 <= o && tied(sents(r.steps), flights(h, b) + flights(h, xs), m)) by {
        reveal(starts_at);
    }
    lemma_path_window(h, cfg, l, r, o, p, b, zs, m, q);
    assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, f, k) == given_up(r.at(p), k) by {
        lemma_sent_keys(h, cfg, l, b, zs, k);
        lemma_polls_keys(r, o, p, k);
        assert(discarded(h, cfg, l, b, k) == given_up(r.at(o), k)) by {
            reveal(paths_from);
        }
    }
    assert(crate::amps::no_drop(f)) by {
        assert forall|i: int| 0 <= i < f.len() implies !((#[trigger] f[i]) is Dropped) by {
            if i < b.len() {
                assert(f[i] == b[i]);
            } else {
                assert(f[i] == zs[i - b.len()]);
            }
        }
    }
    lemma_cut_stands(h, r, m, b, xs, n, f, p);
    let c = cut(r, p);
    assert(c.at(c.steps.len() as int) == r.at(p));
    lemma_load_to(h, cfg, l, f, c, m, q);
}

/// What was sent by step `p` is the front of what was sent.
pub proof fn lemma_sents_prefix(s: Seq<quic::api_spec::ld_run::LdStep>, p: int)
    requires
        0 <= p <= s.len(),
    ensures
        sents(s.take(p)).len() <= sents(s).len(),
        sents(s).take(sents(s.take(p)).len() as int) == sents(s.take(p)),
    decreases s.len() - p,
{
    if p < s.len() {
        lemma_sents_prefix(s, p + 1);
        lemma_sents_take(s, p);
        let (a, b) = (sents(s.take(p)), sents(s.take(p + 1)));
        assert(a.is_prefix_of(b));
        assert(sents(s).take(a.len() as int) =~= a) by {
            assert(sents(s).take(b.len() as int) == b);
        }
    } else {
        assert(s.take(p) =~= s);
        assert(sents(s).take(sents(s).len() as int) =~= sents(s));
    }
}

/// The same where records made room on the way: the windows at the datagram's first step are then given (`paths_q_weave`).
#[verifier::spinoff_prover]
proof fn lemma_path_load_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, q: PathId)
    requires
        paths_from(h, cfg, l, r, o, b, xs, m),
        0 <= n < xs.len(),
        m.contains_key(q),
        b.len() > 0 && crate::strip::starts(b),
        o <= stop(r, true, o, xs, n) <= r.steps.len(),
        n_sent(r, stop(r, true, o, xs, n)) == flights(h, b).len() + flights(h, xs.take(n)).len(),
        win_all(h, weave(r, m, true, o, b, xs, n), r.at(stop(r, true, o, xs, n)), m),
    ensures
        ({
            let (p, f) = (stop(r, true, o, xs, n), weave(r, m, true, o, b, xs, n));
            &&& r.at(p).v.cc.contains_key(q)
            &&& r.at(p).v.cc[q].cwnd == cc(h, f, m[q]).cwnd
            &&& r.at(p).v.cc[q].bytes_in_flight == flight_bytes(h, cfg, l, f, m[q])
            &&& agrees(f, r, p) && all_judged(h, f)
            &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, l, f, k) == given_up(r.at(p), k)
        }),
{
    hide(discarded);
    let p = stop(r, true, o, xs, n);
    let f = weave(r, m, true, o, b, xs, n);
    let zs = xs.take(n);
    assert(starts_at(h, r, true, o, b, xs, m) && polls_on(r, o) && crate::amps::no_drop(b) && crate::slot_paths::addrs_apart(m)) by {
        reveal(paths_from);
    }
    assert forall|i: int| 0 <= i < zs.len() implies (#[trigger] zs[i]) is Sent by {
        assert(zs[i] == xs[i]);
        reveal(paths_from);
    }
    assert(r.at(p).v.cc.contains_key(q) && r.at(p).v.cc[q].cwnd == cc(h, f, m[q]).cwnd) by {
        assert(crate::paths_home::same_cwnd(cc(h, f, m[q]), r.at(p).v.cc[q]));
    }
    lemma_judged_weave(h, r, m, true, o, b, xs, m, n);
    assert(ld_ok(r) && 0 <= o && tied(sents(r.steps), flights(h, b) + flights(h, xs), m)) by {
        reveal(starts_at);
    }
    assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, f, k) == given_up(r.at(p), k) by {
        lemma_sent_keys(h, cfg, l, b, zs, k);
        crate::home_fits::lemma_keys_woven(h, cfg, l, r, m, o, b, xs, n, k);
        lemma_polls_keys(r, o, p, k);
        assert(discarded(h, cfg, l, b, k) == given_up(r.at(o), k)) by {
            reveal(paths_from);
        }
    }
    assert(crate::amps::no_drop(b + zs)) by {
        assert forall|i: int| 0 <= i < (b + zs).len() implies !((#[trigger] (b + zs)[i]) is Dropped) by {
            if i < b.len() {
                assert((b + zs)[i] == b[i]);
            } else {
                assert((b + zs)[i] == zs[i - b.len()]);
            }
        }
    }
    crate::home_fits::lemma_woven_flights(h, r, m, o, b, xs, n);
    lemma_weave_strip(r, m, true, o, b, xs, n);
    lemma_put_all_sent(b, zs);
    lemma_strip_cat(b, zs);
    crate::paths_load::lemma_no_drop(f, b + zs);
    lemma_cut_stands(h, r, m, b, xs, n, f, p);
    let c = cut(r, p);
    assert(c.at(c.steps.len() as int) == r.at(p));
    lemma_load_to(h, cfg, l, f, c, m, q);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7
//# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
//# (see Appendix B.2) to be larger than the congestion window, unless
//# the packet is sent on a PTO timer expiration (see Section 6.2) or
//# when entering recovery (see Section 7.3.2).
/// Datagram `n` of a transmit with a packet in flight, where it takes nothing of the records kept for probes, or no record made room up to it.
#[verifier::spinoff_prover]
pub proof fn lemma_path_fits(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        paths_from(h, cfg, l, r, o, b, xs, m),
        0 <= n < xs.len(),
        weighs_any(h, xs[n]->Sent_at as int, xs[n]->Sent_ps),
        !takes_reserve(xs[n]->Sent_ps) || (forall|v: int| o <= v < stop(r, true, o, xs, n) ==> !makes_room((#[trigger] r.steps[v]).act)) || (b.len() > 0
            && crate::strip::starts(b) && win_all(h, weave(r, m, true, o, b, xs, n), r.at(stop(r, true, o, xs, n)), m)),
    ensures
        path_fits(h, cfg, l, weave(r, m, true, o, b, xs, n), xs[n]->Sent_at as int, xs[n]->Sent_ps),
{
    hide(discarded);
    let (ps, at) = (xs[n]->Sent_ps, xs[n]->Sent_at as int);
    let (p, f) = (stop(r, true, o, xs, n), weave(r, m, true, o, b, xs, n));
    let x = ev_peer(h[at]);
    assert(xs[n] is Sent && starts_at(h, r, true, o, b, xs, m) && even(h, r, o, b) && polls_on(r, o) && owed_by(h, b, r.at(o))
        && crate::rooms::rooms_between(h, r, o, b, xs) && windows_told(h, b, r.at(o), m)) by {
        reveal(paths_from);
    }
    assert forall|i: int| 0 <= i < xs.len() implies (#[trigger] xs[i]) is Sent by {
        reveal(paths_from);
    }
    assert(ld_ok(r) && 0 <= o && tied(sents(r.steps), flights(h, b) + flights(h, xs), m)) by {
        reveal(starts_at);
    }
    let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at]), x, ps[i])).counts;
    crate::home_ack::lemma_as_pkt(ps[i], ev_now(h[at]), x);
    let e = crate::home_ack::lemma_flying_at(ps, i);
    let u = lemma_sent_flight(h, r, o, b, xs, m, n);
    lemma_far(h, r, true, o, b, xs, m, n);
    if !unprobing(r, p, u + 1) {
        lemma_probe_let(h, r, o, b, xs, m, n, u);
        lemma_owed_weave(h, r, o, b, xs, m, n);
    } else {
        lemma_no_room(h, r, o, b, xs, p, u, n);
        if !takes_reserve(ps) {
            assert(unprobing(r, u, u + 1)) by {
                reveal(unprobing);
            }
            lemma_no_room_on(r, o, u);
        }
        let q = lemma_datagram_path(h, r, o, b, xs, m, n, u);
        if forall|v: int| o <= v < p ==> !makes_room((#[trigger] r.steps[v]).act) {
            lemma_path_load(h, cfg, l, r, o, b, xs, m, n, q);
        } else {
            assert forall|v: int| o <= v < p && takes_reserve(ps) == false implies !makes_room((#[trigger] r.steps[v]).act) by {}
            lemma_path_load_by(h, cfg, l, r, o, b, xs, m, n, q);
        }
        lemma_fits_on(r, o, p, u, q);
        lemma_none_kept(h, cfg, l, f, r, p);
    }
}

/// The path that datagram `n`'s packets went on: the one to its address.
#[verifier::spinoff_prover]
proof fn lemma_datagram_path(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, u: int) -> (q: PathId)
    requires
        starts_at(h, r, true, o, b, xs, m),
        crate::slot_paths::addrs_apart(m),
        0 <= n < xs.len(),
        xs[n] matches Act::Sent { ps, .. } && flying(ps).len() > 0,
        0 <= stop(r, true, o, xs, n) <= u < r.steps.len(),
        r.steps[u].act is Sent,
        n_sent(r, stop(r, true, o, xs, n)) == flights(h, b).len() + flights(h, xs.take(n)).len(),
        n_sent(r, u) == flights(h, b).len() + flights(h, xs.take(n)).len() + flying(xs[n]->Sent_ps).len() - 1,
    ensures
        m.contains_key(q),
        m[q] == ev_peer(h[xs[n]->Sent_at as int]),
        forall|v: int| stop(r, true, o, xs, n) <= v <= u ==> ((#[trigger] r.steps[v]).act matches LdAct::Sent { r, .. } ==> r.path == q),
{
    let (p, x) = (stop(r, true, o, xs, n), ev_peer(h[xs[n]->Sent_at as int]));
    let k = flying(xs[n]->Sent_ps).len() as int;
    let c = flights(h, b).len() + flights(h, xs.take(n)).len();
    let fs = flights(h, b) + flights(h, xs);
    assert(ld_ok(r) && tied(sents(r.steps), fs, m)) by {
        reveal(starts_at);
    }
    assert forall|j: int| c <= j < c + k implies 0 <= j < fs.len() && (#[trigger] fs[j]).to == x by {
        lemma_flights_cat(h, xs.take(n), seq![xs[n]]);
        lemma_flights_cat(h, xs.take(n + 1), xs.skip(n + 1));
        assert(xs.take(n) + seq![xs[n]] =~= xs.take(n + 1));
        assert(xs.take(n + 1) + xs.skip(n + 1) =~= xs);
        lemma_one_flown(h, xs[n]);
        let g = flights(h, seq![xs[n]]);
        assert(fs =~= flights(h, b) + flights(h, xs.take(n)) + g + flights(h, xs.skip(n + 1)));
        assert(fs[j] == g[j - c]);
    }
    assert forall|v: int| p <= v <= u && (#[trigger] r.steps[v]).act is Sent implies exists|q: PathId| #[trigger] m.contains_key(q) && m[q] == x
        && r.steps[v].act->Sent_r.path == q by {
        lemma_sents_take(r.steps, v);
        lemma_sents_grow(r.steps, p, v);
        lemma_sents_grow(r.steps, v + 1, u + 1);
        lemma_sents_take(r.steps, u);
        lemma_sents_prefix(r.steps, v + 1);
        let j = n_sent(r, v);
        assert(sents(r.steps.take(v + 1)).len() == j + 1);
        assert(c <= j < c + k);
        assert(sents(r.steps)[j] == sents(r.steps.take(v + 1))[j]);
        assert(recorded(sents(r.steps)[j], fs[j], m)) by {
            reveal(tied);
        }
        let w = choose|w: PathId| #[trigger] m.contains_key(w) && m[w] == fs[j].to && carries(sents(r.steps)[j], fs[j].p, path_slot(w), fs[j].t);
        vstd::arithmetic::div_mod::lemma_small_mod(w as nat, quic::path::MAX_PATHS as nat);
        assert(m.contains_key(w));
    }
    assert(r.steps[u].act is Sent);
    let q = choose|q: PathId| #[trigger] m.contains_key(q) && m[q] == x && r.steps[u].act->Sent_r.path == q;
    assert forall|v: int| p <= v <= u implies ((#[trigger] r.steps[v]).act matches LdAct::Sent { r, .. } ==> r.path == q) by {
        if r.steps[v].act is Sent {
            let w = choose|w: PathId| #[trigger] m.contains_key(w) && m[w] == x && r.steps[v].act->Sent_r.path == w;
        }
    }
    q
}

} // verus!
