//! `master::received_ok` over the lives, stated of the run: each packet of a datagram that its connection's life has the keys for is an act of that
//! life, or the statement says why it is not (`quictls::api_spec::qs_met::unmet`). `opens_here.rs` has one connection's side of it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::dropped::{slot_sound, slots_sound};
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::named::{later, lemma_later};
use crate::opens_here::*;
use crate::outs::*;
use crate::taken::{drops_known, lemma_prefix};
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::conn_api::route_spec;
use quic::datagram::{PathId, SpecPlain};
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_acts::*;
use quictls::api_spec::qs_drops::drops_told;
use quictls::api_spec::qs_met::{met, unmet};
use quictls::api_spec::qs_opens::tries_here;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;

verus! {

/// Packet `p` of the datagram `h[at]` is an act of the life, the `m`th or later and before the `e`th.
pub open spec fn act_since(l: Life, m: nat, e: nat, at: int, p: SpecPlain) -> bool {
    exists|i: int| m <= i < e && e <= l.acts.len() && ((#[trigger] l.acts[i]) matches Act::Opened { at: n, p: q, .. } && n == at && q == p)
}

/// Unit `u` gave its datagram to the open connection of slot `c`, which has room for the address it came from.
pub open spec fn gave_to(old: SpecServer, u: Unit, c: ConnId) -> bool {
    &&& u matches Unit::Datagram { d, from, .. } && route_spec(old.route, d) == SpecRoute::Existing(c) && old.slots.contains_key(c) && !paths_full(
        old.slots[c],
        from,
    )
    &&& old.slots[c].q.h3s.conn.v_phase_spec() is Open
}

/// The packet at `off` of the datagram that unit `u` gave slot `c`, whose life is `l` and had done `m` acts: it opens as `p`, or is in error with the
/// header `p` (`bad`), under keys the life has, not discarded, and of a generation that the connection tries. Then it is one of the life's next acts,
/// up to the `e`th, which are the unit's, or the connection has a reason.
pub open spec fn packet_ok(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: nat, e: nat, off: nat, g: nat, p: SpecPlain, bad: bool) -> bool {
    let (d, a) = (u->Datagram_d, l.acts.take(m as int));
    opens_under(h, cfg, l, a, d, off, g, p, bad) && tries_it_here(h, cfg, old.slots[c].q, l, a, d, off, g, p.kind) ==> act_or_why(old, u, new, c, l, m, e, off, p, bad)
}

/// Every packet of the datagram.
#[verifier::opaque]
pub open spec fn packets_ok(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: nat, e: nat) -> bool {
    forall|off: nat, g: nat, p: SpecPlain, bad: bool| #[trigger] packet_ok(h, cfg, old, u, new, c, l, m, e, off, g, p, bad)
}

/// Every datagram given to an open connection: its life is the one that slot leads, `led_of`, with the acts there were then.
#[verifier::opaque]
pub open spec fn packets_met(run: Seq<SpecServer>, units: Seq<Unit>, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|k: int, c: ConnId| 0 <= k < units.len() && #[trigger] gave_to(run[k], units[k], c) ==> {
        let w = led_of(run, units, k).0;
        let j = w.who[c];
        0 <= j < ls.len() && w.ls[j].acts.is_prefix_of(ls[j].acts) && packets_ok(h, cfg, run[k], units[k], run[k + 1], c, ls[j], w.ls[j].acts.len(), led_of(
            run,
            units,
            k + 1,
        ).0.ls[j].acts.len())
    }
}

// ---- an entry is an act ---------------------------------------------------------------------------------------------------

proof fn lemma_got_prefix(log: Seq<TlsCall>, n: int, k: int)
    requires
        0 <= n <= k <= log.len(),
    ensures
        got_pkts(log.take(n)).len() <= got_pkts(log.take(k)).len(),
    decreases k - n,
{
    if n < k {
        assert(log.take(k).drop_last() =~= log.take(k - 1));
        lemma_got_prefix(log, n, k - 1);
    }
}

/// A packet entered since `n` is one of the acts of the entries.
proof fn lemma_entry_act(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat, p: SpecPlain)
    requires
        0 <= n <= k <= log.len(),
        got_pkts(log.take(k)).skip(got_pkts(log.take(n)).len() as int).contains(p),
    ensures
        exists|i: int| 0 <= i < log_acts(log, n, k, at, r, m).len() && ((#[trigger] log_acts(log, n, k, at, r, m)[i]) matches Act::Opened { at: b, p: q, .. } && b == at
            && q == p),
    decreases k - n,
{
    let z = got_pkts(log.take(n)).len() as int;
    let g = got_pkts(log.take(k));
    let x = choose|x: int| 0 <= x < g.skip(z).len() && g.skip(z)[x] == p;
    lemma_got_prefix(log, n, k);
    if n < k {
        let e = log[k - 1];
        let f = got_pkts(log.take(k - 1));
        assert(log.take(k).drop_last() =~= log.take(k - 1));
        assert(log.take(k).last() == e);
        let xs = log_acts(log, n, k - 1, at, r, m);
        let ys = log_acts(log, n, k, at, r, m);
        assert(g == if e is Got { f.push(e->Got_p) } else { f });
        lemma_got_prefix(log, n, k - 1);
        if z + x >= f.len() {
            assert(ys == xs.push(act_of(e, at, r, seen_acts(log, n, e, m))));
            assert(ys[xs.len() as int] is Opened);
        } else {
            assert(g[z + x] == f[z + x]);
            assert(f.skip(z)[x] == p);
            lemma_entry_act(log, n, k - 1, at, r, m, p);
            let i = choose|i: int| 0 <= i < xs.len() && ((#[trigger] xs[i]) matches Act::Opened { at: b, p: q, .. } && b == at && q == p);
            assert(ys[i] == xs[i]);
        }
    } else {
        assert(false);
    }
}

/// The datagram's unit gives the slot's life the acts of the entries.
#[verifier::spinoff_prover]
proof fn lemma_unit_acts(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, c: ConnId)
    requires
        world_ok(old, r.0),
        unit_step(old, u, new),
        gave_to(old, u, c),
        0 <= r.0.who[c] < r.0.ls.len(),
    ensures
        ({
            let j = r.0.who[c];
            let (l, m) = (r.0.ls[j], led_next(old, u, new, at, r).0.ls[j]);
            &&& j < led_next(old, u, new, at, r).0.ls.len()
            &&& (l.acts + heard_more(l, old.slots[c].q.log, new.slots[c].q.log, old.hist.len() as int, draw_ix(old.hist))).is_prefix_of(m.acts)
        }),
{
    let m = moved_next(old, u, new, r.0);
    assert(m == dgram_next(old, u, new, r.0)) by {
        reveal(moved_next);
    }
    crate::h3_told::lemma_moved(old, u, new, r.0);
    reveal(led_next);
}

/// So a packet entered is an act of the life.
#[verifier::spinoff_prover]
pub proof fn lemma_entered_act(l: Life, a: Seq<TlsCall>, b: Seq<TlsCall>, m: Life, z: Life, at: int, r: int, p: SpecPlain)
    requires
        a.is_prefix_of(b),
        got_pkts(b).skip(got_pkts(a).len() as int).contains(p),
        (l.acts + heard_more(l, a, b, at, r)).is_prefix_of(m.acts),
        m.acts.is_prefix_of(z.acts),
    ensures
        act_since(z, l.acts.len(), m.acts.len(), at, p),
{
    let n = a.len() as int;
    assert(b.take(n) =~= a);
    assert(b.take(b.len() as int) =~= b);
    lemma_entry_act(b, n, b.len() as int, at, r, l.acts.len(), p);
    let xs = heard_more(l, a, b, at, r);
    let i = choose|i: int| 0 <= i < xs.len() && ((#[trigger] xs[i]) matches Act::Opened { at: b, p: q, .. } && b == at && q == p);
    let e = l.acts.len() + i;
    assert((l.acts + xs)[e] == xs[i]);
    assert(m.acts[e] == xs[i]);
    assert(z.acts[e] == xs[i]);
}

// ---- one unit ------------------------------------------------------------------------------------------------------------

/// What is known of the slot, its life and the datagram.
#[verifier::opaque]
pub open spec fn given_known(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: Life, z: Life) -> bool {
    let (q, n) = (old.slots[c].q, new.slots[c].q);
    &&& u is Datagram && u->Datagram_d.len() <= MAX_RECV
    &&& slot_told(h, cfg, l, q) && slot_sound(q) && q.h3s.conn.v_phase_spec() is Open
    &&& drops_known(old, c, u->Datagram_d, u->Datagram_from, u->Datagram_now, new) && !paths_full(old.slots[c], u->Datagram_from)
    &&& q.log.is_prefix_of(n.log)
    &&& (l.acts + heard_more(l, q.log, n.log, old.hist.len() as int, draw_ix(old.hist))).is_prefix_of(m.acts)
    &&& m.acts.is_prefix_of(z.acts) && l.odcid == z.odcid && l.tp == z.tp
}

#[verifier::spinoff_prover]
proof fn lemma_unprotect_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, a: Seq<Act>, d: Seq<u8>, off: nat, k: PacketKind, g: nat, lg: Option<u64>)
    requires
        keys_of(h, cfg, l, a, k, g) == keys_of(h, cfg, z, a, k, g),
    ensures
        unprotected(h, cfg, l, a, d, off, k, g, lg) == unprotected(h, cfg, z, a, d, off, k, g, lg),
{
    let ks = |m: Life| Seq::new(3, |i: int| if i == quic::conn::space_idx(k) { keys_of(h, cfg, m, a, k, g) } else { None });
    assert(ks(l) =~= ks(z));
}

/// `opens_under` reads of a life its ID and its transport parameters.
#[verifier::spinoff_prover]
pub proof fn lemma_life_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, a: Seq<Act>, d: Seq<u8>, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        l.odcid == z.odcid && l.tp == z.tp,
    ensures
        opens_under(h, cfg, l, a, d, off, g, p, bad) == opens_under(h, cfg, z, a, d, off, g, p, bad),
        forall|q: SpecQuicServer| #[trigger] tries_it_here(h, cfg, q, l, a, d, off, g, p.kind) == tries_it_here(h, cfg, q, z, a, d, off, g, p.kind),
{
    hide(keys_of);
    hide(unprotected);
    reveal(opens_under);
    reveal(tries_it_here);
    crate::sealed::lemma_keys_life(h, cfg, l, z, a);
    crate::sealed::lemma_tls_life(h, cfg, l, z, a);
    lemma_unprotect_life(h, cfg, l, z, a, d, off, p.kind, g, largest_opened(a, p.kind));
}

/// The life did what the packet asks, or the connection has a reason.
pub open spec fn act_or_why(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: nat, e: nat, off: nat, p: SpecPlain, bad: bool) -> bool {
    !bad && act_since(l, m, e, old.hist.len() as int, p) || exists|path: PathId| path_of(old.slots[c], u->Datagram_from, path, new.slots[c]) && #[trigger] unmet(
        old.slots[c].q,
        new.slots[c].q,
        u->Datagram_d,
        path,
        u->Datagram_now,
        off,
        p,
        bad,
    )
}

/// The generation is one that the connection tries.
#[verifier::opaque]
pub open spec fn tries_it_here(h: Seq<Ev>, cfg: SpecConfig, q: SpecQuicServer, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat, g: nat, k: PacketKind) -> bool {
    k is OneRtt ==> tries_here(q, d, off, g, keys_of(h, cfg, l, a, k, g)->0, largest_opened(a, k))
}

#[verifier::spinoff_prover]
pub proof fn lemma_met_act(q: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, l: Life, m: Life, z: Life, at: int, r: int, off: nat, p: SpecPlain, bad: bool)
    requires
        met(q, n, d, path, now, off, p, bad),
        !unmet(q, n, d, path, now, off, p, bad),
        q.log.is_prefix_of(n.log),
        (l.acts + heard_more(l, q.log, n.log, at, r)).is_prefix_of(m.acts),
        m.acts.is_prefix_of(z.acts),
    ensures
        !bad && act_since(z, l.acts.len(), m.acts.len(), at, p),
{
    reveal(met);
    lemma_entered_act(l, q.log, n.log, m, z, at, r, p);
}

#[verifier::spinoff_prover]
proof fn lemma_packet_or(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: Life, z: Life, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        given_known(h, cfg, old, u, new, c, l, m, z),
        opens_under(h, cfg, l, l.acts, u->Datagram_d, off, g, p, bad),
        tries_it_here(h, cfg, old.slots[c].q, l, l.acts, u->Datagram_d, off, g, p.kind),
    ensures
        act_or_why(old, u, new, c, z, l.acts.len(), m.acts.len(), off, p, bad),
{
    reveal(given_known);
    reveal(tries_it_here);
    let (d, from, now) = (u->Datagram_d, u->Datagram_from, u->Datagram_now);
    let (q, n) = (old.slots[c].q, new.slots[c].q);
    let path = choose|path: PathId| path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] drops_told(q, n, d, path, now);
    crate::dropped::lemma_sound_fit(q);
    lemma_life_met(h, cfg, l, q, n, d, path, now, off, g, p, bad);
    if !unmet(q, n, d, path, now, off, p, bad) {
        lemma_met_act(q, n, d, path, now, l, m, z, old.hist.len() as int, draw_ix(old.hist), off, p, bad);
    }
}

pub proof fn lemma_first_acts(a: Seq<Act>, xs: Seq<Act>, m: Seq<Act>, z: Seq<Act>)
    requires
        (a + xs).is_prefix_of(m),
        m.is_prefix_of(z),
    ensures
        a.is_prefix_of(z),
        z.take(a.len() as int) == a,
{
    assert forall|i: int| 0 <= i < a.len() implies z[i] == a[i] by {
        assert((a + xs)[i] == a[i]);
        assert(m[i] == (a + xs)[i]);
    }
    assert(z.take(a.len() as int) =~= a);
}

#[verifier::spinoff_prover]
proof fn lemma_acts_first(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: Life, z: Life)
    requires
        given_known(h, cfg, old, u, new, c, l, m, z),
    ensures
        l.acts.is_prefix_of(z.acts),
        z.acts.take(l.acts.len() as int) == l.acts,
        l.odcid == z.odcid && l.tp == z.tp,
{
    reveal(given_known);
    lemma_first_acts(l.acts, heard_more(l, old.slots[c].q.log, new.slots[c].q.log, old.hist.len() as int, draw_ix(old.hist)), m.acts, z.acts);
}

#[verifier::spinoff_prover]
proof fn lemma_packet_ok(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: Life, z: Life, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        given_known(h, cfg, old, u, new, c, l, m, z),
    ensures
        packet_ok(h, cfg, old, u, new, c, z, l.acts.len(), m.acts.len(), off, g, p, bad),
{
    lemma_acts_first(h, cfg, old, u, new, c, l, m, z);
    lemma_life_same(h, cfg, l, z, l.acts, u->Datagram_d, off, g, p, bad);
    if opens_under(h, cfg, z, l.acts, u->Datagram_d, off, g, p, bad) && tries_it_here(h, cfg, old.slots[c].q, z, l.acts, u->Datagram_d, off, g, p.kind) {
        lemma_packet_or(h, cfg, old, u, new, c, l, m, z, off, g, p, bad);
    }
}

// ---- the run ---------------------------------------------------------------------------------------------------------------

#[verifier::spinoff_prover]
pub proof fn lemma_given_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        gave_to(run[k], units[k], c),
    ensures
        ({
            let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
            let j = w.who[c];
            &&& 0 <= j < ls.len()
            &&& given_known(h, cfg, run[k], units[k], run[k + 1], c, w.ls[j], w2.ls[j], ls[j])
        }),
{
    hide(server_ok_run);
    let (s, u, new, r) = (run[k], units[k], run[k + 1], led_of(run, units, k));
    let (w, w2) = (r.0, led_of(run, units, k + 1).0);
    lemma_led_step(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_later(h, cfg, run, units, k + 1, units.len() as int);
    reveal(lives_are);
    assert(s.slots.dom().contains(c) && w.who.contains_key(c));
    assert(grows(w2.ls, ls)) by {
        reveal(later);
    }
    lemma_unit_acts(s, u, new, place_of(run, units, k), r, c);
    lemma_given_unit(h, cfg, run, units, k, c);
    let l = w.ls[w.who[c]];
    let (q, n) = (s.slots[c].q, new.slots[c].q);
    assert(slot_told(h, cfg, l, q)) by {
        reveal(heard_ok);
        lemma_told_idle(s.hist, h, cfg.chains, l, l, q.log);
    }
    assert(slot_sound(q)) by {
        reveal(slots_sound);
    }
    assert(life_grows(l, w2.ls[w.who[c]]) && life_grows(w2.ls[w.who[c]], ls[w.who[c]]));
    reveal(given_known);
}

/// The unit's own part.
#[verifier::spinoff_prover]
pub proof fn lemma_given_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        gave_to(run[k], units[k], c),
    ensures
        slots_sound(run[k]),
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        run[k].slots[c].q.log.is_prefix_of(run[k + 1].slots[c].q.log),
        units[k]->Datagram_d.len() <= MAX_RECV,
        drops_known(run[k], c, units[k]->Datagram_d, units[k]->Datagram_from, units[k]->Datagram_now, run[k + 1]),
{
    lemma_prefix(h, cfg, run, units, k);
    assert(unit_ok(run[k], units[k], run[k + 1]));
    assert(unit_turn(run[k], units[k]));
    lemma_given_step(run[k], units[k], run[k + 1], c);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
}

#[verifier::spinoff_prover]
proof fn lemma_given_step(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_step(old, u, new),
        gave_to(old, u, c),
    ensures
        old.slots[c].q.log.is_prefix_of(new.slots[c].q.log),
        u->Datagram_d.len() <= MAX_RECV,
        drops_known(old, c, u->Datagram_d, u->Datagram_from, u->Datagram_now, new),
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    crate::taken::lemma_drops_known(old, c, d, from, now, rnd, new);
    let (path, ev) = choose|path: PathId, ev: Seq<quic::h3s_event::AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] quictls::api_spec::qs_step::receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_receive_rx(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_log_prefix(old.slots[c].q.log, new.slots[c].q.log, d, rnd.tls);
}

proof fn lemma_log_prefix(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Seq<u8>, rt: Seq<u8>)
    requires
        quictls::api_spec::qs_heard::log_by(a, b, Some(d), rt),
    ensures
        a.is_prefix_of(b),
{
    reveal(quictls::api_spec::qs_heard::log_by);
    reveal(quictls::api_spec::qs_held::log_ext);
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {}
}

/// Every datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_packets_met(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
    ensures
        packets_met(run, units, h, cfg, ls),
{
    hide(server_ok_run);
    reveal(packets_met);
    assert forall|k: int, c: ConnId| 0 <= k < units.len() && #[trigger] gave_to(run[k], units[k], c) implies ({
        let w = led_of(run, units, k).0;
        let j = w.who[c];
        0 <= j < ls.len() && w.ls[j].acts.is_prefix_of(ls[j].acts) && packets_ok(h, cfg, run[k], units[k], run[k + 1], c, ls[j], w.ls[j].acts.len(), led_of(
            run,
            units,
            k + 1,
        ).0.ls[j].acts.len())
    }) by {
        lemma_given_known(h, cfg, run, units, ls, k, c);
        let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
        let j = w.who[c];
        lemma_datagram_ok(h, cfg, run[k], units[k], run[k + 1], c, w.ls[j], w2.ls[j], ls[j]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_datagram_ok(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: Life, z: Life)
    requires
        given_known(h, cfg, old, u, new, c, l, m, z),
    ensures
        l.acts.is_prefix_of(z.acts),
        packets_ok(h, cfg, old, u, new, c, z, l.acts.len(), m.acts.len()),
{
    lemma_acts_first(h, cfg, old, u, new, c, l, m, z);
    reveal(packets_ok);
    assert forall|off: nat, g: nat, p: SpecPlain, bad: bool| #[trigger] packet_ok(h, cfg, old, u, new, c, z, l.acts.len(), m.acts.len(), off, g, p, bad) by {
        lemma_packet_ok(h, cfg, old, u, new, c, l, m, z, off, g, p, bad);
    }
}

} // verus!
