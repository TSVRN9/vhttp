//! Where a connection sends: each datagram of a life goes to the address its acts name (`on_path`), or only probes another path, or only closes
//! the connection, which the client's packets may have ended since, or which may have given up the wait for an answer from where it was (RFC 9000
//! §9.3, §9.3.2, §10.2.1; `shut_on`). It is of every life of the run, of one address or more.

use vstd::prelude::*;

use crate::exact::{acts_next, led_next, led_of, sent_next};
use crate::fits_run::lemma_unit_unsent;
use crate::home_full::{goes_on, lemma_on_put_all, lemma_on_woven, puts_all, steps_all};
use crate::home_unit::acts_as;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::sent_acts;
use crate::path_told::*;
use crate::pathed::*;
use crate::roads::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::leader;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::route::ConnId;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::path_still::*;
use quictls::qsg::sends::lemma_sent_transmit;

verus! {

/// Every packet is a probing one (§9.1).
pub open spec fn probes_only(ps: Seq<SpecOutPacket>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> probing((#[trigger] ps[i]).frames)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# If the recipient permits the migration, it MUST send subsequent
//# packets to the new peer address
/// The datagram to `to` after the acts `a` goes where they have the connection, or only probes another path, or only closes a connection that may
/// have ended there.
pub open spec fn goes_right(h: Seq<Ev>, a: Seq<Act>, to: Addr, ps: Seq<SpecOutPacket>) -> bool {
    to == on_path(h, a) || probes_only(ps) || only_closes(ps) && (shut_since(a) || waited_out(h, a, to))
}

/// The datagram of the act `x` after `a`.
#[verifier::opaque]
pub open spec fn sent_on(h: Seq<Ev>, a: Seq<Act>, x: Act) -> bool {
    x matches Act::Sent { at, ps, .. } ==> goes_right(h, a, ev_peer(h[at]), ps)
}

/// The same of the send of `h[at]`.
#[verifier::opaque]
pub open spec fn went_on(h: Seq<Ev>, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    goes_right(h, a, ev_peer(h[at]), ps)
}

/// Every act of `f`.
#[verifier::opaque]
pub open spec fn all_on(h: Seq<Ev>, f: Seq<Act>) -> bool {
    forall|n: int| 0 <= n < f.len() ==> sent_on(h, f.take(n), #[trigger] f[n])
}

/// The act `y` is no send, or one from a connection on `x`: to there, or one that only probes; and one that only closes, if it was not open (`on`).
pub open spec fn on_at(h: Seq<Ev>, on: bool, x: Addr, y: Act) -> bool {
    y matches Act::Sent { at, ps, .. } ==> (on || only_closes(ps)) && (ev_peer(h[at]) == x || probes_only(ps))
}

// =====================================================================================================================
// One transmit
// =====================================================================================================================

/// The datagram `d` of a transmit of the slot `s`, to `to`.
pub open spec fn dgram_on(s: SpecSlot, to: Addr, d: SpecOutDatagram) -> bool {
    (s.q.h3s.conn.v_phase_spec() is Open || only_closes(d.packets)) && (to == s.addrs[road_id(s.q)] || probes_only(d.packets))
}

/// The first `i` datagrams of the chain.
#[verifier::spinoff_prover]
proof fn lemma_chain_on(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, i: int)
    requires
        0 <= i <= k,
        chain[0] == s0.q,
        forall|j: int| 0 <= j < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, j),
    ensures
        road_id(chain[i]) == road_id(s0.q),
        s0.q.h3s.conn.v_phase_spec() is Open || !(chain[i].h3s.conn.v_phase_spec() is Open),
        chain[i].h3s.conn.v_out_log().len() == s0.q.h3s.conn.v_out_log().len() + i,
        forall|r: int| 0 <= r < i ==> dgram_on(s0, ev_peer(h[n0 + r]), #[trigger] chain[i].h3s.conn.v_out_log()[s0.q.h3s.conn.v_out_log().len() + r]),
    decreases i,
{
    if i > 0 {
        lemma_chain_on(h, n0, s0, now, paths, chain, k, i - 1);
        assert(sent_at(h, n0, s0, now, paths, chain, i - 1));
        let (a, b) = (chain[i - 1], chain[i]);
        let m = s0.q.h3s.conn.v_out_log().len();
        let e = h[n0 + (i - 1)];
        lemma_still_transmit(a, now, b, Some(paths[i - 1]), e->Sent_bytes);
        lemma_sent_transmit(a, now, b, Some(paths[i - 1]), e->Sent_bytes);
        let (g, f) = (a.h3s.conn.v_out_log(), b.h3s.conn.v_out_log());
        let d = f.last();
        assert(f == g.push(d));
        assert(went_there(a, d));
        assert(dgram_on(s0, ev_peer(e), d)) by {
            if !(a.h3s.conn.v_phase_spec() is Open) {
                assert(quic::conn::only_close(d));
                assert(only_closes(d.packets));
            }
            if d.path != road_id(a) {
                assert forall|j: int| 0 <= j < d.packets.len() implies probing((#[trigger] d.packets[j]).frames) by {
                    assert(quic::api_spec::conn_paths::frames_probe(d.packets[j].frames));
                }
            }
        }
        assert forall|r: int| 0 <= r < i implies dgram_on(s0, ev_peer(h[n0 + r]), #[trigger] f[m + r]) by {
            if r < i - 1 {
                assert(f[m + r] == g[m + r]);
            }
        }
    }
}

/// The acts of a transmit.
#[verifier::spinoff_prover]
proof fn lemma_acts_on(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, gs: Seq<Seq<nat>>, h: Seq<Ev>)
    requires
        sent_ok(old, slot, now, new),
        new.hist.is_prefix_of(h),
    ensures
        ({
            let (n, s) = (old.hist.len() as int, old.slots[slot]);
            let xs = sent_acts(n, s.q, new.slots[slot].q, new.hist.len() - n, gs);
            forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] is Sent && on_at(h, s.q.h3s.conn.v_phase_spec() is Open, road(old, slot), xs[i])
        }),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let (n, s) = (old.hist.len() as int, old.slots[slot]);
    let k = new.hist.len() - n;
    let q = new.slots[slot].q;
    lemma_chain_on(new.hist, n, s, now, paths, chain, k, k);
    assert(chain.last() == chain[k + 1]);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        lemma_sent_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
    }
    let xs = sent_acts(n, s.q, q, k, gs);
    assert forall|i: int| 0 <= i < xs.len() implies #[trigger] xs[i] is Sent && on_at(h, s.q.h3s.conn.v_phase_spec() is Open, road(old, slot), xs[i]) by {
        assert(h[n + i] == new.hist[n + i]);
        assert(dgram_on(s, ev_peer(new.hist[n + i]), q.h3s.conn.v_out_log()[s.q.h3s.conn.v_out_log().len() + i]));
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// Recovery's acts, whatever is asked of the others.
pub proof fn lemma_steps_rec(r: LdRun, addrs: Map<PathId, Addr>, o: int, q: spec_fn(Act) -> bool)
    requires
        forall|y: Act| is_rec(y) && !is_silent(y) ==> #[trigger] q(y),
    ensures
        steps_all(r, addrs, o, q),
{
    reveal(steps_all);
    assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs).contains(y) implies q(y) by {
        let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs);
        lemma_step_rec(r.at(v), r.steps[v].act, r.steps[v].to, addrs);
        let x = choose|x: int| 0 <= x < ys.len() && ys[x] == y;
        assert(is_rec(ys[x]) && !is_silent(ys[x]));
    }
}

/// More acts, none of them a send that the clause has to ask about.
proof fn lemma_all_more(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>)
    requires
        all_on(h, b),
        b.len() <= g.len() && g.take(b.len() as int) == b,
        forall|i: int| b.len() <= i < g.len() ==> !((#[trigger] g[i]) is Sent),
    ensures
        all_on(h, g),
{
    reveal(all_on);
    reveal(sent_on);
    assert forall|n: int| 0 <= n < g.len() implies sent_on(h, g.take(n), #[trigger] g[n]) by {
        if n < b.len() {
            assert(g[n] == b[n]);
            assert(g.take(n) =~= b.take(n));
        }
    }
}

/// The acts of a transmit: none opens a packet, none says where the connection is, and each send is right where it was.
pub open spec fn tx_act(h: Seq<Ev>, on: bool, x: Addr, y: Act) -> bool {
    !(y is Opened) && !is_silent(y) && on_at(h, on, x, y)
}

/// The acts `b` have the connection on `x`, or it is not open and may be there still.
pub open spec fn may_be_on(h: Seq<Ev>, b: Seq<Act>, on: bool, x: Addr) -> bool {
    ||| !on && shut_since(b)
    ||| b.len() > 0 && (on_path(h, b) == x || !on && waited_out(h, b, x))
}

#[verifier::spinoff_prover]
proof fn lemma_all_sent(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, on: bool, x: Addr)
    requires
        all_on(h, b),
        may_be_on(h, b, on, x),
        b.len() <= g.len() && g.take(b.len() as int) == b,
        forall|i: int| b.len() <= i < g.len() ==> tx_act(h, on, x, #[trigger] g[i]) && (on || g[i] is Sent),
    ensures
        all_on(h, g),
{
    reveal(all_on);
    reveal(sent_on);
    let m = b.len() as int;
    assert forall|n: int| 0 <= n < g.len() implies sent_on(h, g.take(n), #[trigger] g[n]) by {
        if n < m {
            assert(g[n] == b[n]);
            assert(g.take(n) =~= b.take(n));
        } else {
            let a = g.take(n);
            assert forall|i: int| m <= i < a.len() implies tx_act(h, on, x, #[trigger] a[i]) && (on || a[i] is Sent) by {
                assert(a[i] == g[i]);
            }
            assert(a.take(m) =~= b);
            assert(b.is_prefix_of(a));
            assert(tx_act(h, on, x, g[n]));
            if !on && shut_since(b) {
                crate::shut_on::lemma_shut_more(b, a);
            } else {
                assert forall|i: int| m <= i < a.len() implies !is_silent(#[trigger] a[i]) && !(a[i] is Opened) by {
                    assert(tx_act(h, on, x, a[i]));
                }
                lemma_still(h, a, m);
                if on_path(h, b) != x {
                    crate::shut_on::lemma_out_more(h, b, a, x);
                }
            }
        }
    }
}

/// The acts that a life gained, of which all have `q`, as recovery's have.
#[verifier::spinoff_prover]
pub proof fn lemma_gained(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int, q: spec_fn(Act) -> bool)
    requires
        unit_at(h, old, u, new, w, w2),
        0 <= j < w2.ls.len(),
        forall|y: Act| is_rec(y) && !is_silent(y) ==> #[trigger] q(y),
        u is Transmit ==> forall|y: Act| q(y) ==> !(#[trigger] is_opened(y)),
        !(u is Transmit) ==> forall|y: Act| is_silent(y) ==> #[trigger] q(y),
        puts_all(w2.ls[j].acts.skip(if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 }), q),
    ensures
        goes_on(if j < w.ls.len() { fs[j] } else { Seq::empty() }, whole_next(old, u, new, w, w2, fs)[j], q),
{
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let xs = w2.ls[j].acts.skip(n);
    let g = whole_next(old, u, new, w, w2, fs)[j];
    if led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
        let c = leader(w2, j);
        assert(w2.who.contains_key(c) && w2.who[c] == j);
        let r = new.slots[c].q.h3s.conn.ld;
        let m = new.slots[c].addrs;
        let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
        crate::home_rtt::lemma_next_pathed(h, old, u, new, w, w2, fs, c);
        let a = woven(r, m, u is Transmit, o, b, xs);
        assert(0 <= o <= r.steps.len()) by {
            if old.slots.contains_key(c) {
                lemma_steps_from(h, old, u, new, w, w2, c);
            }
        }
        lemma_steps_rec(r, m, o, q);
        lemma_on_woven(r, m, u is Transmit, o, b, xs, q);
        reveal(goes_on);
        if on_road(old, new, c) {
            let (of, from, to) = (lapses(old, u, new, c), road(old, c), road(new, c));
            if u is Transmit {
                assert(of =~= ISet::<Addr>::empty());
                assert forall|i: int| b.len() <= i < a.len() implies !((#[trigger] a[i]) is Opened) by {
                    assert(q(a[i]));
                    assert(!is_opened(a[i]));
                }
                lemma_pathed_still(new.hist, a, b.len() as int, from, to);
            } else {
                assert(is_silent(Act::Path { to }) && is_silent(Act::Lapsed { of }));
                lemma_pathed_all(new.hist, a, b.len() as int, of, from, to, q);
            }
        }
    } else {
        assert(g == put_all(b, xs)) by {
            reveal(whole_next);
        }
        lemma_on_put_all(b, xs, q);
    }
}

pub open spec fn is_opened(y: Act) -> bool {
    y is Opened
}

/// The record's steps only grow, and a new one's are all new.
pub proof fn lemma_steps_from(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        old.slots.contains_key(c),
    ensures
        old.slots[c].q.h3s.conn.ld.steps.len() <= new.slots[c].q.h3s.conn.ld.steps.len(),
{
    assert(w.who.contains_key(c)) by {
        reveal(unit_at);
        assert(w.who.dom().contains(c));
    }
    lemma_unit_before(h, old, u, new, w, w2, c);
    reveal(LdRun::grew);
}

/// A unit that is no transmit of the life's own slot sends nothing for it.
#[verifier::spinoff_prover]
pub proof fn lemma_other_unsent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        !(units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j),
    ensures
        ({
            let b = if j < led_of(run, units, i).0.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() };
            let g = whole_of(run, units, i + 1)[j];
            b.len() <= g.len() && g.take(b.len() as int) == b && forall|n: int| b.len() <= n < g.len() ==> !((#[trigger] g[n]) is Sent)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let fs = whole_of(run, units, i);
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let xs = w2.ls[j].acts.skip(n);
    lemma_unit_unsent(h, cfg, run, units, i, j, n);
    lemma_unit_at(h, cfg, run, units, i);
    let q = |y: Act| !(y is Sent) && !(u is Transmit && y is Opened);
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
        if u is Transmit {
            crate::home_end::lemma_transmit_acts(h, cfg, run, units, i, j);
        }
    }
    assert(whole_of(run, units, i + 1) == whole_next(old, u, new, w, w2, fs));
    lemma_gained(h, old, u, new, w, w2, fs, j, q);
    reveal(goes_on);
    let g = whole_of(run, units, i + 1)[j];
    assert forall|n: int| b.len() <= n < g.len() implies !((#[trigger] g[n]) is Sent) by {
        assert(q(g[n]));
    }
}

/// ... and so keeps the clause.
#[verifier::spinoff_prover]
proof fn lemma_other_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        !(units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j),
        j < led_of(run, units, i).0.ls.len() ==> all_on(h, whole_of(run, units, i)[j]),
    ensures
        all_on(h, whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    hide(led_of);
    hide(whole_of);
    let b = if j < led_of(run, units, i).0.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() };
    lemma_other_unsent(h, cfg, run, units, i, j);
    assert(all_on(h, b)) by {
        reveal(all_on);
    }
    lemma_all_more(h, b, whole_of(run, units, i + 1)[j]);
}

/// The acts that the transmit `u` put into the life of its slot are its sends.
#[verifier::spinoff_prover]
pub proof fn lemma_tx_acts(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, h: Seq<Ev>)
    requires
        u is Transmit,
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
    ensures
        tx_facts(h, old, u, new, w, w2),
{
    hide(sent_acts);
    let (c, now) = (u->Transmit_slot, u->Transmit_now);
    assert(sent_ok(old, c, now, new) && new.hist.is_prefix_of(h) && w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len()) by {
        reveal(unit_at);
        assert(w.who.dom().contains(c));
    }
    let n0 = old.hist.len() as int;
    let ys = sent_acts(n0, old.slots[c].q, new.slots[c].q, new.hist.len() - n0, crate::sealed::unit_gens(old, c, now, new));
    let j = w.who[c];
    assert(acts_next(old, u, new, w) == sent_next(old, new, w, c, now)) by {
        reveal(acts_next);
        reveal(crate::exact::moved_next);
    }
    assert(sent_next(old, new, w, c, now).ls[j].acts == w.ls[j].acts + ys);
    assert(w2.ls[j].acts == w.ls[j].acts + ys);
    assert(w2.ls[j].acts.skip(w.ls[j].acts.len() as int) =~= ys);
    reveal(tx_facts);
}

/// What a transmit gives the life of its slot.
#[verifier::opaque]
pub open spec fn tx_facts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World) -> bool {
    let (c, n0) = (u->Transmit_slot, old.hist.len() as int);
    let gs = crate::sealed::unit_gens(old, c, u->Transmit_now, new);
    &&& unit_at(h, old, u, new, w, w2)
    &&& sent_ok(old, c, u->Transmit_now, new)
    &&& new.hist.is_prefix_of(h)
    &&& w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len() && w2.ls.len() == w.ls.len()
    &&& w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int) == sent_acts(n0, old.slots[c].q, new.slots[c].q, new.hist.len() - n0, gs)
}

/// The acts a transmit put in are each right.
#[verifier::spinoff_prover]
proof fn lemma_tx_puts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, on: bool, x: Addr)
    requires
        u is Transmit,
        tx_facts(h, old, u, new, w, w2),
        on == (old.slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open),
        x == road(old, u->Transmit_slot),
    ensures
        puts_all(w2.ls[w.who[u->Transmit_slot]].acts.skip(w.ls[w.who[u->Transmit_slot]].acts.len() as int), |y: Act| tx_act(h, on, x, y)),
{
    hide(sent_ok);
    hide(sent_acts);
    hide(on_at);
    let (c, now, n0) = (u->Transmit_slot, u->Transmit_now, old.hist.len() as int);
    let gs = crate::sealed::unit_gens(old, c, now, new);
    let xs = sent_acts(n0, old.slots[c].q, new.slots[c].q, new.hist.len() - n0, gs);
    assert(sent_ok(old, c, now, new) && new.hist.is_prefix_of(h) && w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int) == xs) by {
        reveal(tx_facts);
    }
    lemma_acts_on(old, c, now, new, gs, h);
    reveal(puts_all);
    assert forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies tx_act(h, on, x, #[trigger] moved(a, xs[i])) by {
        assert(xs[i] is Sent && on_at(h, on, road(old, c), xs[i]));
        assert(moved(a, xs[i]) == xs[i]);
        reveal(on_at);
    }
}

/// ... each of them a send.
#[verifier::spinoff_prover]
proof fn lemma_tx_sends(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        u is Transmit,
        tx_facts(h, old, u, new, w, w2),
    ensures
        ({
            let c = u->Transmit_slot;
            let xs = w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int);
            &&& w.who.contains_key(c)
            &&& forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] is Sent && on_at(h, old.slots[c].q.h3s.conn.v_phase_spec() is Open, road(old, c), xs[i])
        }),
{
    hide(sent_ok);
    hide(sent_acts);
    hide(on_at);
    reveal(tx_facts);
    let c = u->Transmit_slot;
    lemma_acts_on(old, c, u->Transmit_now, new, crate::sealed::unit_gens(old, c, u->Transmit_now, new), h);
}

/// The acts of a transmit after which the connection is open no more are its sends alone.
#[verifier::spinoff_prover]
pub proof fn lemma_tx_plain(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        u is Transmit,
        tx_facts(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w2.who.contains_key(u->Transmit_slot),
        !(new.slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let c = u->Transmit_slot;
            let (b, g) = (fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]]);
            &&& w2.who[c] == w.who[c]
            &&& b.is_prefix_of(g)
            &&& forall|i: int| b.len() <= i < g.len() ==> (#[trigger] g[i]) is Sent && on_at(h, old.slots[c].q.h3s.conn.v_phase_spec() is Open, road(old, c), g[i])
        }),
{
    hide(on_at);
    let c = u->Transmit_slot;
    let j = w.who[c];
    let on = old.slots[c].q.h3s.conn.v_phase_spec() is Open;
    lemma_tx_sends(h, old, u, new, w, w2);
    assert(unit_at(h, old, u, new, w, w2)) by {
        reveal(tx_facts);
    }
    crate::shut_on::lemma_put_one(h, old, u, new, w, w2, fs, c);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_put_sent(h, fs[j], xs, on, road(old, c));
}

proof fn lemma_put_sent(h: Seq<Ev>, b: Seq<Act>, xs: Seq<Act>, on: bool, x: Addr)
    requires
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] is Sent && on_at(h, on, x, xs[i]),
    ensures
        b.is_prefix_of(put_all(b, xs)),
        forall|i: int| b.len() <= i < put_all(b, xs).len() ==> (#[trigger] put_all(b, xs)[i]) is Sent && on_at(h, on, x, put_all(b, xs)[i]),
{
    hide(on_at);
    assert forall|i: int| 0 <= i < xs.len() implies !is_rec(#[trigger] xs[i]) by {
        assert(xs[i] is Sent);
    }
    crate::home_end::lemma_put_all_at(b, xs);
    let g = put_all(b, xs);
    assert forall|i: int| b.len() <= i < g.len() implies (#[trigger] g[i]) is Sent && on_at(h, on, x, g[i]) by {
        assert(blank(g[b.len() + (i - b.len())]) == blank(xs[i - b.len()]));
        assert(xs[i - b.len()] is Sent && on_at(h, on, x, xs[i - b.len()]));
    }
}

/// The transmit of its own slot.
#[verifier::spinoff_prover]
proof fn lemma_own_next(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        u is Transmit,
        tx_facts(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w2.who.contains_key(u->Transmit_slot),
        paths_named(h, old, w, fs),
        crate::shut_on::all_shut(h, old, w, fs),
        all_on(h, fs[w.who[u->Transmit_slot]]),
    ensures
        all_on(h, whole_next(old, u, new, w, w2, fs)[w.who[u->Transmit_slot]]),
{
    let c = u->Transmit_slot;
    let j = w.who[c];
    let b = fs[j];
    let on = old.slots[c].q.h3s.conn.v_phase_spec() is Open;
    let x = road(old, c);
    assert(unit_at(h, old, u, new, w, w2) && w.who.contains_key(c) && 0 <= j < w.ls.len() && w2.ls.len() == w.ls.len() && sent_ok(old, c, u->Transmit_now, new)) by {
        reveal(tx_facts);
    }
    assert(may_be_on(h, b, on, x)) by {
        reveal(paths_named);
        reveal(crate::shut_on::all_shut);
    }
    let g = whole_next(old, u, new, w, w2, fs)[j];
    if new.slots[c].q.h3s.conn.v_phase_spec() is Open {
        assert(on) by {
            lemma_sends_open(old, c, u->Transmit_now, new);
        }
        let q = |y: Act| tx_act(h, on, x, y);
        lemma_tx_puts(h, old, u, new, w, w2, on, x);
        lemma_gained(h, old, u, new, w, w2, fs, j, q);
        assert(b.len() <= g.len() && g.take(b.len() as int) == b && forall|i: int| b.len() <= i < g.len() ==> q(#[trigger] g[i])) by {
            reveal(goes_on);
        }
        assert forall|i: int| b.len() <= i < g.len() implies tx_act(h, on, x, #[trigger] g[i]) && (on || g[i] is Sent) by {
            assert(q(g[i]));
        }
    } else {
        lemma_tx_plain(h, old, u, new, w, w2, fs);
    }
    lemma_all_sent(h, b, g, on, x);
}

proof fn lemma_sends_open(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    let ps = crate::proved_sent::lemma_unit_vals(old, c, now, new);
}

/// ... at its place in the run.
#[verifier::spinoff_prover]
proof fn lemma_own_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j,
        0 <= j < led_of(run, units, i).0.ls.len() ==> all_on(h, whole_of(run, units, i)[j]),
    ensures
        all_on(h, whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_led_acts(run, units, i);
    lemma_whole_next(run, units, i);
    lemma_paths_named(h, cfg, run, units, i);
    crate::shut_on::lemma_all_shut(h, cfg, run, units, i);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_tx_acts(run[i], units[i], run[i + 1], w, w2, h);
    assert(0 <= j < w.ls.len()) by {
        reveal(tx_facts);
    }
    crate::home_end::lemma_transmit_acts(h, cfg, run, units, i, j);
    lemma_own_next(h, run[i], units[i], run[i + 1], w, w2, whole_of(run, units, i));
}

pub proof fn lemma_led_acts(run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        0 <= i,
    ensures
        acts_as(led_of(run, units, i + 1).0, acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0)),
{
    reveal(led_next);
}

proof fn lemma_whole_next(run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        0 <= i,
    ensures
        whole_of(run, units, i + 1) == whole_next(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i)),
{
}

// =====================================================================================================================
// The run
// =====================================================================================================================

pub proof fn lemma_none_on(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, j: int)
    requires
        0 <= j < led_of(run, units, 0).0.ls.len(),
    ensures
        all_on(h, whole_of(run, units, 0)[j]),
{
}

#[verifier::spinoff_prover]
proof fn lemma_on_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        j < led_of(run, units, i).0.ls.len() ==> all_on(h, whole_of(run, units, i)[j]),
    ensures
        all_on(h, whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    if units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j {
        lemma_own_on(h, cfg, run, units, i, j);
    } else {
        lemma_other_on(h, cfg, run, units, i, j);
    }
}

/// The clause of every life at every view.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        all_on(h, whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    if k == 0 {
        lemma_none_on(h, run, units, j);
    } else {
        if j < led_of(run, units, k - 1).0.ls.len() {
            lemma_sent_on(h, cfg, run, units, k - 1, j);
        }
        lemma_on_step(h, cfg, run, units, k - 1, j);
    }
}

pub proof fn lemma_run_is(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        run_ok(h, cfg, run, units),
{
    hide(run_ok);
}

/// ... and of the whole lives at the end.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        crate::exact::lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        all_on(h, whole(run, units, ls)[j].acts),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    assert(ls == led_of(run, units, units.len() as int).0.ls) by {
        reveal(crate::exact::lives_are);
    }
    lemma_run_is(h, cfg, run, units);
    lemma_sent_on(h, cfg, run, units, units.len() as int, j);
}

} // verus!
