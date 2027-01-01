//! Every datagram of every life goes to the address the acts have the connection on, unless it only closes or only probes (RFC 9000
//! §9.3, §9.4; row mm-rec-paths). A transmit's sends go on the connection's active path or hold PATH frames alone
//! (`quic::api_spec::path_heard::goes_active`), the active path is the one the acts are on (`chal_run::sends_settled`), and what the
//! unit puts after the life's acts does not move the client (`chal_went::lemma_went_settled`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_run::{lemma_sent_parts, sends_settled, sends_settled_at};
use crate::chal_unit::{lemma_unit_sent, lemma_went_weave};
use crate::chal_went::{lemma_went_settled, sendish, settled_on, went};
use crate::ending_home::lemma_ending_split;
use crate::exact::*;
use crate::fits_run::{lemma_open_any, lemma_unit_unsent};
use crate::gone_paths::open_one;
use crate::home_end::*;
use crate::home_rtt::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::pathed::{lemma_pathed_still, pathed, road};
use crate::paths_fits_run::{lemma_each_other, of_sends};
use crate::paths_kept::*;
use crate::recs::{all_close, closes_from};
use crate::road_units::{lemma_chain_active, lemma_closed_active, lemma_send_mid};
use crate::road_upto::lemma_seen_time;
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_step_transmit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{goes_active, paths_sent};
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::qs_tx_kp;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// Every packet of `ps` holds probe frames alone.
pub open spec fn all_probing(ps: Seq<SpecOutPacket>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> probing((#[trigger] ps[i]).frames)
}

/// A datagram `ps` to `to` is where it may be after the acts `a`.
pub open spec fn goes_there(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, ps: Seq<SpecOutPacket>) -> bool {
    only_closes(ps) || all_probing(ps) || to == current_path(h, cfg, l, a)
}

/// The act `y`, after the acts `a`, if a datagram.
#[verifier::opaque]
pub open spec fn aim(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act) -> bool {
    y matches Act::Sent { at, ps, .. } ==> goes_there(h, cfg, l, a, ev_peer(h[at as int]), ps)
}

pub open spec fn aiming(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> spec_fn(Seq<Act>, Act) -> bool {
    |f: Seq<Act>, y: Act| aim(h, cfg, l, f, y)
}

/// The conjunct of a life.
pub open spec fn aimed(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, .. } ==> goes_there(h, cfg, l, l.acts.take(i),
        ev_peer(h[at as int]), ps))
}

/// The datagrams `xs`, sent at `now`, each to `to` or of probe frames alone.
pub open spec fn sends_go(h: Seq<Ev>, xs: Seq<Act>, now: u64, to: Addr) -> bool {
    forall|v: int| 0 <= v < xs.len() ==> ((#[trigger] xs[v]) matches Act::Sent { at, ps, .. } && sendish(h, xs[v], now) && (ev_peer(h[at as int]) == to
        || all_probing(ps)))
}

proof fn lemma_aim_unsent(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    ensures
        of_sends(aiming(h, cfg, l)),
{
    assert forall|f: Seq<Act>, y: Act| !(y is Sent) implies #[trigger] aiming(h, cfg, l)(f, y) by {
        reveal(aim);
    }
    assert forall|f: Seq<Act>, y: Act| is_rec(y) implies #[trigger] aiming(h, cfg, l)(f, y) by {
        reveal(aim);
    }
}

// =====================================================================================================================
// One send
// =====================================================================================================================

/// A send goes on the active path of the connection, or is of PATH frames alone.
#[verifier::spinoff_prover]
proof fn lemma_send_goes(a: SpecQuicServer, now: u64, b: SpecQuicServer, p: PathId, out: Seq<u8>)
    requires
        transmit_step(a, now, b, Some(p), out),
    ensures
        p == a.h3s.conn.paths.paths.active_spec() || all_probing(b.h3s.conn.v_out_log().last().packets),
{
    let m = lemma_send_mid(a, now, b, Some(p), out);
    lemma_closed_active(a, m, now, true);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, b.h3s, now, dg) && (Some(p) is Some <==> dg is Some) && (dg matches Some(x)
        ==> Some(p) == Some(x.path));
    reveal(h3s_step_transmit);
    reveal(paths_sent);
    let d = dg->Some_0;
    assert(b.h3s.conn.v_out_log() == m.h3s.conn.v_out_log().push(d));
    assert(goes_active(m.h3s.conn.paths.paths, d));
    if d.path != m.h3s.conn.paths.paths.active_spec() {
        assert forall|i: int| 0 <= i < d.packets.len() implies probing((#[trigger] d.packets[i]).frames) by {
            let fs = d.packets[i].frames;
            assert forall|k: int| 0 <= k < fs.len() implies (#[trigger] fs[k]) is PathChallenge || fs[k] is PathResponse || fs[k] is NewConnectionId
                || fs[k] is Padding by {
                assert(quic::api_spec::path_heard::path_frame(d.packets[i].frames[k]));
            }
        }
    }
}

/// The sends of a transmit from a view where the server is on the address `road(old, c)`.
#[verifier::spinoff_prover]
proof fn lemma_chain_goes(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, xs: Seq<Act>)
    requires
        sends_chain(old, c, now, new, chain, paths),
        new.hist.is_prefix_of(h),
        xs.len() == new.hist.len() - old.hist.len(),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && xs[v]->Sent_at == old.hist.len() + v && xs[v]->Sent_ps
            == chain[v + 1].h3s.conn.v_out_log().last().packets,
    ensures
        sends_go(h, xs, now, road(old, c)),
{
    let (s0, n) = (old.slots[c], old.hist.len() as int);
    let k = xs.len() as int;
    lemma_unit_sent(h, old, c, now, new, chain, paths, xs);
    assert(chain[0] == s0.q);
    assert forall|v: int| 0 <= v < xs.len() implies ((#[trigger] xs[v]) matches Act::Sent { at, ps, .. } && sendish(h, xs[v], now) && (ev_peer(h[at as int])
        == road(old, c) || all_probing(ps))) by {
        assert(xs[v] is Sent);
        assert(sent_at(h, n, s0, now, paths, chain, v));
        lemma_chain_active(h, n, s0, now, paths, chain, k, v);
        lemma_send_goes(chain[v], now, chain[v + 1], paths[v], ev_data(h[n + v]));
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// A transmit's datagrams, woven with recovery's acts, keep the clause: the client stays where the unit found it.
#[verifier::spinoff_prover]
proof fn lemma_aim_sends(
    h: Seq<Ev>, cfg: SpecConfig, l: Life, r: quic::api_spec::ld_run::LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, now: u64,
    g: Seq<Ev>, from: Addr, to: Addr)
    requires
        settled_on(h, cfg, l, b, now, current_path(h, cfg, l, b)),
        sends_go(h, xs, now, current_path(h, cfg, l, b)),
        each_act(aiming(h, cfg, l), b),
    ensures
        each_act(aiming(h, cfg, l), woven(r, m, true, o, b, xs)),
        each_act(aiming(h, cfg, l), pathed(g, woven(r, m, true, o, b, xs), b.len() as int, from, to)),
{
    let p = aiming(h, cfg, l);
    lemma_aim_unsent(h, cfg, l);
    assert forall|v: int| 0 <= v < xs.len() implies p(weave(r, m, true, o, b, xs, v), moved(weave(r, m, true, o, b, xs, v), #[trigger] xs[v])) by {
        let f = weave(r, m, true, o, b, xs, v);
        assert(xs[v] is Sent);
        assert forall|u: int| 0 <= u < xs.len() implies (#[trigger] xs[u]) is Sent && sendish(h, xs[u], now) by {}
        lemma_went_weave(h, r, m, o, b, xs, v, now);
        lemma_went_settled(h, cfg, l, b, f, now, current_path(h, cfg, l, b));
        assert(aim(h, cfg, l, f, xs[v])) by {
            reveal(aim);
        }
    }
    lemma_each_woven(p, r, m, true, o, b, xs);
    let a = woven(r, m, true, o, b, xs);
    let q = |y: Act| y is Opened;
    assert forall|v: int, f: Seq<Act>| 0 <= v < xs.len() implies !q(#[trigger] moved(f, xs[v])) by {
        assert(xs[v] is Sent);
    }
    lemma_woven_past(q, r, m, true, o, b, xs);
    assert forall|v: int| b.len() <= v < a.len() implies !((#[trigger] a[v]) is Opened) by {
        assert(!q(a[v]));
    }
    lemma_pathed_still(g, a, b.len() as int, from, to);
    assert(pathed(g, a, b.len() as int, from, to) == a);
}

/// What the transmit of an open connection goes from, and what it sends.
#[verifier::spinoff_prover]
proof fn lemma_aim_from(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        sends_settled(h, cfg, ls, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (b, l, now) = (whole_of(run, units, i)[j], ls[j], units[i]->Transmit_now);
            &&& 0 <= j < w.ls.len()
            &&& settled_on(h, cfg, l, b, now, current_path(h, cfg, l, b))
            &&& sends_go(h, w2.ls[j].acts.skip(w.ls[j].acts.len() as int), now, current_path(h, cfg, l, b))
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let now = u->Transmit_now;
    assert(open_one(run, units, i, c));
    lemma_seen_time(h, cfg, run, units, i, c);
    let j = w.who[c];
    let (b, l) = (whole_of(run, units, i)[j], ls[j]);
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w) && new.hist.is_prefix_of(h) && old.hist.is_prefix_of(new.hist)) by {
        reveal(unit_at);
    }
    assert(sent_ok(old, c, now, new));
    assert(now == old.last_now);
    assert(road(old, c) == current_path(h, cfg, l, b) && !path_failed(h, cfg, l, b, current_path(h, cfg, l, b))) by {
        assert(sends_settled_at(h, cfg, ls, run, units, i));
        reveal(sends_settled_at);
    }
    lemma_led_recs(h, cfg, run, units, i);
    lemma_transmit_acts(h, cfg, run, units, i, j);
    let w1 = acts_next(old, u, new, w);
    assert(w2.ls[j].acts == w1.ls[j].acts && 0 <= j < w.ls.len()) by {
        reveal(led_next);
        reveal(world_ok);
        assert(w.who.dom().contains(c));
    }
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    lemma_sent_parts(h, old, c, now, new, w, w1, chain, paths, j);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_chain_goes(h, old, c, now, new, chain, paths, xs);
}

/// The transmit of a connection that is open after it.
#[verifier::spinoff_prover]
proof fn lemma_aim_open(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        sends_settled(h, cfg, ls, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, i + 1).0.who.contains_key(c),
        each_act(aiming(h, cfg, ls[led_of(run, units, i).0.who[c]]), whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        each_act(aiming(h, cfg, ls[led_of(run, units, i).0.who[c]]), whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_open_any(h, cfg, run, units, i, c);
    lemma_aim_from(h, cfg, ls, run, units, i, c);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_whole_step(run, units, i);
    let j = w.who[c];
    let (fs, b) = (whole_of(run, units, i), whole_of(run, units, i)[j]);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    lemma_aim_sends(h, cfg, ls[j], new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs, new.slots[c].addrs, u->Transmit_now,
        new.hist, road(old, c), road(new, c));
}

/// Datagrams that only close may go anywhere.
proof fn lemma_aim_closes(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>)
    requires
        each_act(aiming(h, cfg, l), b),
        forall|v: int| 0 <= v < xs.len() ==> ((#[trigger] xs[v]) matches Act::Sent { ps, .. } && all_close(ps)),
    ensures
        each_act(aiming(h, cfg, l), put_all(b, xs)),
{
    let p = aiming(h, cfg, l);
    assert forall|v: int| 0 <= v < xs.len() implies p(put_all(b, xs.take(v)), moved(put_all(b, xs.take(v)), #[trigger] xs[v])) by {
        let ps = xs[v]->Sent_ps;
        assert(only_closes(ps)) by {
            assert(all_close(ps));
        }
        assert(aim(h, cfg, l, put_all(b, xs.take(v)), xs[v])) by {
            reveal(aim);
        }
    }
    lemma_each_puts(p, b, xs, xs.len() as int);
    assert(xs.take(xs.len() as int) =~= xs);
}

/// The transmit of a connection that is not open after it.
#[verifier::spinoff_prover]
proof fn lemma_aim_shut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        sends_settled(h, cfg, ls, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        each_act(aiming(h, cfg, ls[led_of(run, units, i).0.who[c]]), whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        each_act(aiming(h, cfg, ls[led_of(run, units, i).0.who[c]]), whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (b, l) = (whole_of(run, units, i)[j], ls[j]);
    let m = w.ls[j].acts.len() as int;
    let xs = w2.ls[j].acts.skip(m);
    if old.slots[c].q.h3s.conn.v_phase_spec() is Open {
        let y = lemma_ending_split(h, cfg, run, units, i, c);
        let k = if y.n <= m { 0int } else { y.n - m };
        let g = if y.n <= m { b } else { woven(y.r, y.addrs, true, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs.take(k)) };
        if y.n > m {
            lemma_unit_at(h, cfg, run, units, i);
            assert(old.slots.contains_key(c)) by {
                reveal(unit_at);
            }
            lemma_aim_from(h, cfg, ls, run, units, i, c);
            let zs = xs.take(k);
            assert forall|v: int| 0 <= v < zs.len() implies ((#[trigger] zs[v]) matches Act::Sent { at, ps, .. } && sendish(h, zs[v], u->Transmit_now) && (
            ev_peer(h[at as int]) == current_path(h, cfg, l, b) || all_probing(ps))) by {
                assert(zs[v] == xs[v]);
            }
            lemma_aim_sends(h, cfg, l, y.r, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, zs, y.addrs, u->Transmit_now, arbitrary(), arbitrary(),
                arbitrary());
        }
        let us = xs.skip(k);
        assert(xs.skip(0) =~= xs);
        assert(whole_of(run, units, i + 1)[j] == put_all(g, us));
        assert forall|v: int| 0 <= v < us.len() implies ((#[trigger] us[v]) matches Act::Sent { ps, .. } && all_close(ps)) by {
            assert(us[v] == xs[k + v]);
            assert(quit_act(xs[k + v]));
        }
        lemma_aim_closes(h, cfg, l, g, us);
    } else {
        let y = lemma_transmit_ends(h, cfg, run, units, i, c);
        assert(y.n <= m);
        lemma_transmit_acts(h, cfg, run, units, i, j);
        lemma_unit_at(h, cfg, run, units, i);
        assert(!ends_here(old, u, new, w2, j)) by {
            if ends_here(old, u, new, w2, j) {
                lemma_leads(old, u, new, w, w2, h, c);
                reveal(ending_unit);
            }
        }
        assert(!(led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open)) by {
            lemma_leads(old, u, new, w, w2, h, c);
        }
        lemma_put_shape(old, u, new, w, w2, whole_of(run, units, i), j);
        assert forall|v: int| 0 <= v < xs.len() implies ((#[trigger] xs[v]) matches Act::Sent { ps, .. } && all_close(ps)) by {
            assert(xs[v] == w2.ls[j].acts[m + v]);
            reveal(closes_from);
        }
        lemma_aim_closes(h, cfg, l, b, xs);
    }
}

/// The clause at every view, of the lives as they came to be.
#[verifier::spinoff_prover]
proof fn lemma_aim_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        sends_settled(h, cfg, ls, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        each_act(aiming(h, cfg, ls[j]), whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0);
    } else {
        let i = k - 1;
        let (u, w) = (units[i], led_of(run, units, i).0);
        let b = if j < w.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() };
        lemma_tps_back(h, cfg, ls, run, units, i);
        if j < w.ls.len() {
            lemma_aim_upto(h, cfg, ls, run, units, i, j);
        } else {
            reveal(each_act);
        }
        if u is Transmit && w.who[u->Transmit_slot] == j {
            let c = u->Transmit_slot;
            lemma_transmit_acts(h, cfg, run, units, i, j);
            if run[k].slots[c].q.h3s.conn.v_phase_spec() is Open {
                lemma_aim_open(h, cfg, ls, run, units, i, c);
            } else {
                lemma_aim_shut(h, cfg, ls, run, units, i, c);
            }
        } else {
            lemma_aim_unsent(h, cfg, ls[j]);
            lemma_each_other(aiming(h, cfg, ls[j]), h, cfg, run, units, i, j, b);
        }
    }
}

// =====================================================================================================================
// What callers use
// =====================================================================================================================

/// Every datagram of a whole life of a run goes where it may (RFC 9000 §9.3, §9.4).
#[verifier::spinoff_prover]
pub proof fn lemma_aimed_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        sends_settled(h, cfg, ls, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < led_of(run, units, units.len() as int).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
    ensures
        aimed(h, cfg, ls[j]),
{
    hide(server_ok_run);
    lemma_aim_upto(h, cfg, ls, run, units, units.len() as int, j);
    let l = ls[j];
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, .. } ==> goes_there(h, cfg, l, l.acts.take(i),
        ev_peer(h[at as int]), ps)) by {
        reveal(each_act);
        reveal(aim);
        assert(aiming(h, cfg, l)(l.acts.take(i), l.acts[i]));
    }
}

} // verus!
