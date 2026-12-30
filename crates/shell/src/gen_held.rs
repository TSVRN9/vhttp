//! Between a turn's clock read and its datagram, a connection's key generation moves only with a packet sent under it, and no packet comes
//! under newer keys (`held_kp`), by induction over the run: no unit between them takes a datagram up (`calm.rs`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::aead_worn::*;
use crate::came::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::key_early::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::phase::*;
use crate::recovered::chain_of;
use crate::sealed::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::conn_api::route_spec;
use quic::datagram::{PathId, SpecOutPacket};
use quic::h3s_event::AppEvent;
use quic::h3_server_api::SendError;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api::*;
use quictls::api_spec::qs_held::{installed, log_ext};
use quictls::api_spec::qs_kp::qs_updated;
use quictls::api_spec::qs_sealed::*;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_taken::*;
use quictls::api_spec::qs_tls::ran_ok;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::glue::TlsCall;
use quictls::qsg::recs::last_dgram;
use quictls::updates::*;
use tls::flight::Level;

use crate::gens::*;
#[cfg(verus_keep_ghost)]
use crate::received::at_read;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::SpecKeyPhase;
#[cfg(verus_keep_ghost)]
use crate::draws::{draws, draws_once};

verus! {

/// The key phase `kp` of a connection whose life did `a`, when its turn's clock read found `u` the last generation used: no packet came under
/// keys past the next one, and if the life has used a newer generation since, that is the connection's.
pub open spec fn held_kp(u: nat, a: Seq<Act>, kp: Option<SpecKeyPhase>) -> bool {
    kp matches Some(x) ==> (forall|z: (u64, nat)| #[trigger] x.rx.contains(z) ==> z.1 <= u + 1) && (u < gen_used(a) ==> x.gen == gen_used(a))
}

/// So of each clock read of `l` no draw has come after (`drawn_to`, below rank `hi`).
pub open spec fn held_at(l: Life, kp: Option<SpecKeyPhase>, hi: int) -> bool {
    forall|e: int| 0 <= e < l.acts.len() && (#[trigger] l.acts[e]) is Tick && hi <= rank((l.acts[e]->Tick_at + 1, 1)) ==> held_kp(
        gen_used(l.acts.take(e + 1)),
        l.acts,
        kp,
    )
}

#[verifier::opaque]
pub open spec fn all_held(s: SpecServer, w: World, hi: int) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> held_at(w.ls[w.who[c]], s.slots[c].q.kp, hi)
}

/// `gens_told`'s bounds.
proof fn lemma_bounds(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer)
    requires
        gens_told(h, a, q),
    ensures
        kp_installed(q),
        q.kp matches Some(x) ==> gen_used(a) <= x.gen <= gen_used(a) + 1,
{
    reveal(gens_told);
}

/// What was used stays used.
proof fn lemma_used_le(a: Seq<Act>, b: Seq<Act>)
    requires
        crate::recs::unsent(a, b),
    ensures
        gen_used(a) <= gen_used(b),
{
    lemma_used_on(a, b);
}

/// From the key phase `p` to `q`: no new packet, and the generation is the same, or the last the life used.
pub open spec fn kept_to(p: Option<SpecKeyPhase>, q: Option<SpecKeyPhase>, n: nat) -> bool {
    q matches Some(y) ==> match p {
        Some(x) => (forall|z: (u64, nat)| #[trigger] y.rx.contains(z) ==> x.rx.contains(z)) && (y.gen == x.gen || y.gen == n),
        None => y.rx.len() == 0 && y.gen == 0,
    }
}

proof fn lemma_held_on(u: nat, a: Seq<Act>, p: Option<SpecKeyPhase>, b: Seq<Act>, q: Option<SpecKeyPhase>)
    requires
        held_kp(u, a, p),
        gen_used(a) <= gen_used(b),
        p matches Some(x) ==> gen_used(a) <= x.gen <= gen_used(a) + 1,
        q matches Some(y) ==> gen_used(b) <= y.gen <= gen_used(b) + 1,
        kept_to(p, q, gen_used(b)),
    ensures
        held_kp(u, b, q),
{
}

/// A life that goes on, its connection's key phase kept (`kept_to`), its clock reads before `hi2`.
proof fn lemma_held_life(l: Life, m: Life, p: Option<SpecKeyPhase>, q: Option<SpecKeyPhase>, hi: int, hi2: int)
    requires
        held_at(l, p, hi),
        hi <= hi2,
        l.acts.len() <= m.acts.len(),
        forall|i: int| 0 <= i < l.acts.len() ==> #[trigger] m.acts[i] == l.acts[i],
        gen_used(l.acts) <= gen_used(m.acts),
        forall|e: int| l.acts.len() <= e < m.acts.len() && (#[trigger] m.acts[e]) is Tick ==> gen_used(l.acts) <= gen_used(m.acts.take(e + 1)) && (p
            matches Some(x) ==> (q matches Some(y) ==> y.gen == x.gen)),
        p matches Some(x) ==> gen_used(l.acts) <= x.gen <= gen_used(l.acts) + 1,
        q matches Some(y) ==> gen_used(m.acts) <= y.gen <= gen_used(m.acts) + 1,
        q matches Some(y) ==> forall|z: (u64, nat)| #[trigger] y.rx.contains(z) ==> z.1 <= y.gen,
        kept_to(p, q, gen_used(m.acts)),
    ensures
        held_at(m, q, hi2),
{
    assert forall|e: int| 0 <= e < m.acts.len() && (#[trigger] m.acts[e]) is Tick && hi2 <= rank((m.acts[e]->Tick_at + 1, 1)) implies held_kp(
        gen_used(m.acts.take(e + 1)),
        m.acts,
        q,
    ) by {
        if e < l.acts.len() {
            assert(m.acts[e] == l.acts[e]);
            assert(m.acts.take(e + 1) =~= l.acts.take(e + 1));
            assert(held_kp(gen_used(l.acts.take(e + 1)), l.acts, p));
            lemma_held_on(gen_used(l.acts.take(e + 1)), l.acts, p, m.acts, q);
        }
    }
}

/// One send of a transmit unit: the generation moves only with a packet sent under it.
#[verifier::spinoff_prover]
proof fn lemma_held_call(h: Seq<Ev>, a: Seq<Act>, p: SpecQuicServer, now: u64, q: SpecQuicServer, path: PathId, out: Seq<u8>, x: Act)
    requires
        gens_told(h, a, p),
        transmit_step(p, now, q, Some(path), out),
        x matches Act::Sent { ps, gens, .. } && ps == last_dgram(q).packets && gens == gens_from(p, now, last_dgram(q).packets),
    ensures
        gen_used(a) <= gen_used(a.push(x)),
        kept_to(p.kp, q.kp, gen_used(a.push(x))) || !(q.kp matches Some(y) ==> gen_used(a.push(x)) <= y.gen <= gen_used(a.push(x)) + 1),
{
    let ps = last_dgram(q).packets;
    let gens = gens_from(p, now, ps);
    assert(shaped(a)) by {
        reveal(gens_told);
    }
    lemma_bounds(h, a, p);
    lemma_transmit_shape(p, now, q, path, out);
    lemma_used_push(a, x);
    lemma_transmit_went(p, now, q, Some(path), out);
    lemma_transmit_early(p, now, q, Some(path), out);
    quictls::qsg::sends::lemma_sent_transmit(p, now, q, Some(path), out);
    let v = qs_updated(p, now, true);
    let k = ps.len() - 1;
    if q.kp is Some {
        assert(p.kp is Some);
        if kp_sum(v.kp) != kp_sum(p.kp) {
            assert(has_1rtt(ps));
            let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt;
            assert(i == k);
            assert(gens.last() == gen_now(v.kp, ps[k].kind));
            assert(ps.last() == ps[k]);
        }
    }
}

/// The states of a transmit unit, up to the `m`th.
#[verifier::spinoff_prover]
proof fn lemma_held_chain(
    old: SpecServer,
    c: ConnId,
    now: u64,
    new: SpecServer,
    chain: Seq<SpecQuicServer>,
    paths: Seq<PathId>,
    a: Seq<Act>,
    u: nat,
    m: int,
)
    requires
        sends_chain(old, c, now, new, chain, paths),
        chain_of(old, c, now, new) == (chain, paths),
        gens_told(old.hist, a, old.slots[c].q),
        held_kp(u, a, old.slots[c].q.kp),
        0 <= m <= new.hist.len() - old.hist.len(),
    ensures
        held_kp(u, a + chain_acts(old, c, now, new).take(m), chain[m].kp),
        gen_used(a) <= gen_used(a + chain_acts(old, c, now, new).take(m)),
    decreases m,
{
    let xs = chain_acts(old, c, now, new);
    if m == 0 {
        assert(a + xs.take(0) =~= a);
    } else {
        lemma_held_chain(old, c, now, new, chain, paths, a, u, m - 1);
        lemma_chain_told(old, c, now, new, chain, paths, a, m - 1);
        lemma_chain_told(old, c, now, new, chain, paths, a, m);
        lemma_chain_dgram(old, c, now, new, chain, paths, m - 1);
        let n = old.hist.len() as int;
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, m - 1));
        let b = a + xs.take(m - 1);
        assert(xs[m - 1] == (Act::Sent {
            at: n + m - 1,
            ps: last_dgram(chain[m]).packets,
            gens: gens_from(chain[m - 1], now, last_dgram(chain[m]).packets),
        }));
        assert(b.push(xs[m - 1]) =~= a + xs.take(m));
        lemma_held_call(old.hist, b, chain[m - 1], now, chain[m], paths[m - 1], ev_data(new.hist[n + m - 1]), xs[m - 1]);
        lemma_bounds(old.hist, b, chain[m - 1]);
        lemma_bounds(old.hist, b.push(xs[m - 1]), chain[m]);
        lemma_held_on(u, b, chain[m - 1].kp, b.push(xs[m - 1]), chain[m].kp);
    }
}

/// A transmit unit on `c`.
#[verifier::spinoff_prover]
proof fn lemma_held_sent(old: SpecServer, c: ConnId, now: u64, new: SpecServer, l: Life, m: Life, hi: int)
    requires
        sent_ok(old, c, now, new),
        gens_told(old.hist, l.acts, old.slots[c].q),
        gens_told(new.hist, m.acts, new.slots[c].q),
        m.acts == l.acts + chain_acts(old, c, now, new),
        held_at(l, old.slots[c].q.kp, hi),
    ensures
        held_at(m, new.slots[c].q.kp, hi),
{
    let k = new.hist.len() - old.hist.len();
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    let (a, xs, q) = (l.acts, chain_acts(old, c, now, new), new.slots[c].q);
    assert(xs.take(k) =~= xs);
    assert forall|e: int| 0 <= e < m.acts.len() && (#[trigger] m.acts[e]) is Tick && hi <= rank((m.acts[e]->Tick_at + 1, 1)) implies held_kp(
        gen_used(m.acts.take(e + 1)),
        m.acts,
        q.kp,
    ) by {
        if e >= a.len() {
            lemma_chain_sends(old, c, now, new, e - a.len());
            assert(m.acts[e] == xs[e - a.len()]);
        }
        assert(m.acts[e] == a[e]);
        assert(m.acts.take(e + 1) =~= a.take(e + 1));
        let u = gen_used(a.take(e + 1));
        assert(held_kp(u, a, old.slots[c].q.kp));
        lemma_held_chain(old, c, now, new, chain, paths, a, u, k);
        lemma_chain_told(old, c, now, new, chain, paths, a, k);
        if chain[k + 1] != chain[k] {
            lemma_transmit_went(chain[k], now, chain[k + 1], None, Seq::empty());
            lemma_transmit_early(chain[k], now, chain[k + 1], None, Seq::empty());
            lemma_bounds(old.hist, a + xs, chain[k]);
            lemma_bounds(new.hist, m.acts, q);
            lemma_held_on(u, a + xs, chain[k].kp, m.acts, q.kp);
        }
    }
}

/// A transmit unit's acts are all sends.
proof fn lemma_chain_sends(old: SpecServer, c: ConnId, now: u64, new: SpecServer, i: int)
    requires
        0 <= i < chain_acts(old, c, now, new).len(),
    ensures
        chain_acts(old, c, now, new)[i] is Sent,
{
}

/// The key phase of a connection that a unit other than a transmit keeps, and that takes no packet up.
proof fn lemma_went_kept_to(p: SpecQuicServer, q: SpecQuicServer, n: nat)
    requires
        updates_by(p, q, None),
        kp_installed(p),
    ensures
        kept_to(p.kp, q.kp, n),
{
    reveal(kp_went);
    assert(kp_went(p.kp, p.log, q.kp, q.log, None));
    if q.kp is Some {
        let y = q.kp->Some_0;
        assert(kp_sum(q.kp) == kp_sum(p.kp));
        assert forall|z: (u64, nat)| #[trigger] y.rx.contains(z) implies kp_rx(p.kp).contains(z) by {
            assert(kp_rx(q.kp).contains(z));
            assert(came_by(kp_rx(p.kp), q.log, None, z));
        }
        if p.kp is None {
            if y.rx.len() > 0 {
                assert(y.rx.contains(y.rx[0]));
            }
        }
    }
}

/// A quiet unit, for a slot it keeps.
#[verifier::spinoff_prover]
proof fn lemma_held_quiet(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, hi: int, hi2: int)
    requires
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        !(u is Datagram || u is Pump || u is Transmit),
        sends_told(old, w),
        sends_told(new, w2),
        slots_led(old, w),
        slots_led(new, w2),
        grows(w.ls, w2.ls),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        world_ok(old, w),
        world_ok(new, w2),
        w.who.contains_key(c),
        w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        held_at(w.ls[w.who[c]], old.slots[c].q.kp, hi),
        hi <= hi2,
    ensures
        held_at(w2.ls[w2.who[c]], new.slots[c].q.kp, hi2),
{
    let j = w.who[c];
    assert(old.slots.dom().contains(c) && new.slots.dom().contains(c));
    let (l, m, p, q) = (w.ls[j], w2.ls[j], old.slots[c].q, new.slots[c].q);
    assert(gens_told(old.hist, l.acts, p)) by {
        reveal(slots_led);
    }
    assert(gens_told(new.hist, m.acts, q) && early_told(new.hist, m.acts, q)) by {
        reveal(slots_led);
    }
    assert(stash_told(old.hist, w.owner, w.who[c], old.slots[c])) by {
        reveal(heard_ok);
    }
    let d = lemma_slot_went(old, u, new, c, w);
    crate::recs::lemma_unsent(old, new, w, w2, j);
    lemma_bounds(old.hist, l.acts, p);
    lemma_bounds(new.hist, m.acts, q);
    lemma_used_le(l.acts, m.acts);
    lemma_went_kept_to(p, q, gen_used(m.acts));
    assert(life_grows(l, m));
    assert forall|i: int| 0 <= i < l.acts.len() implies #[trigger] m.acts[i] == l.acts[i] by {
        assert(m.acts.take(l.acts.len() as int)[i] == m.acts[i]);
    }
    assert forall|e: int| l.acts.len() <= e < m.acts.len() && (#[trigger] m.acts[e]) is Tick implies gen_used(l.acts) <= gen_used(m.acts.take(e + 1)) && (p.kp
        matches Some(x) ==> (q.kp matches Some(y) ==> y.gen == x.gen)) by {
        let b = m.acts.take(e + 1);
        assert(crate::recs::unsent(l.acts, b)) by {
            assert(b.take(l.acts.len() as int) =~= l.acts);
            assert forall|i: int| l.acts.len() <= i < b.len() implies !(#[trigger] b[i] is Sent) by {
                assert(b[i] == m.acts[i]);
            }
        }
        lemma_used_le(l.acts, b);
        if p.kp is Some && q.kp is Some {
            reveal(kp_went);
            assert(kp_went(p.kp, p.log, q.kp, q.log, None));
            assert(kp_sum(q.kp) == kp_sum(p.kp));
        }
    }
    assert(q.kp matches Some(y) ==> forall|z: (u64, nat)| #[trigger] y.rx.contains(z) ==> z.1 <= y.gen) by {
        reveal(early_told);
    }
    lemma_held_life(l, m, p.kp, q.kp, hi, hi2);
}

/// A unit that takes a datagram or one kept up: no clock read is left that no draw has come after.
#[verifier::spinoff_prover]
proof fn lemma_held_work(old: SpecServer, u: Unit, new: SpecServer, w2: World, p: (int, int), hi: int)
    requires
        unit_ok(old, u, new),
        u is Datagram || u is Pump,
        old.hist.is_prefix_of(new.hist),
        old.hist.len() > 0 && old.hist[0] is Start,
        drew_at(old.hist, u, p),
        world_ok(new, w2),
        hi == rank(p) + 1,
    ensures
        all_held(new, w2, hi),
{
    reveal(all_held);
    crate::came::lemma_turn_at(old.hist, u, p);
    crate::calm::lemma_work_adds(old, u, new, p.0);
    assert(rank((p.0, 1)) < hi);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies held_at(w2.ls[w2.who[c]], new.slots[c].q.kp, hi) by {
        let l = w2.ls[w2.who[c]];
        assert(ticks_ok(new.hist, l));
        assert forall|e: int| 0 <= e < l.acts.len() && (#[trigger] l.acts[e]) is Tick implies rank((l.acts[e]->Tick_at + 1, 1)) < hi by {
            assert(new.hist[l.acts[e]->Tick_at] is Clock);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_held_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        all_held(run[i], led_of(run, units, i).0, drawn_to(run, units, i)),
    ensures
        all_held(run[i + 1], led_of(run, units, i + 1).0, drawn_to(run, units, i + 1)),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let (hi, hi2) = (drawn_to(run, units, i), drawn_to(run, units, i + 1));
    lemma_led_step(h, cfg, run, units, i);
    lemma_wrote_upto(h, cfg, run, units, i);
    lemma_wrote_upto(h, cfg, run, units, i + 1);
    lemma_slots_upto(h, cfg, run, units, i);
    lemma_slots_upto(h, cfg, run, units, i + 1);
    assert(draws_once(run, units));
    lemma_place_of(run, units, i);
    crate::calm::lemma_begun(h, cfg, run, units, i);
    assert(sends_told(old, w) && sends_told(new, w2) && world_ok(new, w2)) by {
        reveal(led_at);
    }
    if u is Datagram || u is Pump {
        lemma_held_work(old, u, new, w2, place_of(run, units, i), hi2);
    } else {
        assert(hi <= hi2);
        if let Unit::Transmit { slot, now } = u {
            lemma_held_sent_unit(old, u, new, place_of(run, units, i), led_of(run, units, i), w, w2, hi, hi2);
        } else {
            assert(w2.who == acts_next(old, u, new, w).who && forall|c: ConnId| #[trigger] w2.who.contains_key(c) && old.slots.contains_key(c) ==> w2.who[c]
                == w.who[c]) by {
                reveal(led_next);
                reveal(acts_next);
            }
            lemma_held_others(old, u, new, w, w2, hi, hi2);
        }
    }
}

/// The transmit unit of one slot.
#[verifier::spinoff_prover]
proof fn lemma_held_sent_unit(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: crate::wrote::Led, w: World, w2: World, hi: int, hi2: int)
    requires
        u is Transmit,
        unit_ok(old, u, new),
        world_ok(old, w),
        world_ok(new, w2),
        slots_led(old, w),
        slots_led(new, w2),
        w == r.0,
        w2 == led_next(old, u, new, at, r).0,
        all_held(old, w, hi),
        hi <= hi2,
    ensures
        all_held(new, w2, hi2),
{
    let (slot, now) = (u->Transmit_slot, u->Transmit_now);
    assert(sent_ok(old, slot, now, new));
    assert(w.who.contains_key(slot)) by {
        assert(old.slots.dom().contains(slot));
        assert(w.who.dom().contains(slot));
    }
    assert(w2.who == w.who && forall|j: int| 0 <= j < w.ls.len() ==> (#[trigger] w2.ls[j]).acts == if j == w.who[slot] {
        w.ls[j].acts + chain_acts(old, slot, now, new)
    } else {
        w.ls[j].acts
    }) by {
        reveal(led_next);
        crate::h3_told::lemma_moved(old, u, new, w);
        reveal(moved_next);
    }
    lemma_held_transmit(old, slot, now, new, w, w2, hi, hi2);
}

/// A transmit unit, every slot.
#[verifier::spinoff_prover]
proof fn lemma_held_transmit(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, w: World, w2: World, hi: int, hi2: int)
    requires
        sent_ok(old, slot, now, new),
        world_ok(old, w),
        slots_led(old, w),
        slots_led(new, w2),
        all_held(old, w, hi),
        hi <= hi2,
        w.who.contains_key(slot),
        w2.who == w.who,
        forall|j: int| 0 <= j < w.ls.len() ==> (#[trigger] w2.ls[j]).acts == if j == w.who[slot] {
            w.ls[j].acts + chain_acts(old, slot, now, new)
        } else {
            w.ls[j].acts
        },
    ensures
        all_held(new, w2, hi2),
{
    reveal(all_held);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies held_at(w2.ls[w2.who[c]], new.slots[c].q.kp, hi2) by {
        assert(w.who.contains_key(c));
        let j = w.who[c];
        assert(held_at(w.ls[j], old.slots[c].q.kp, hi));
        if c == slot {
            assert(gens_told(old.hist, w.ls[j].acts, old.slots[c].q)) by {
                reveal(slots_led);
            }
            assert(gens_told(new.hist, w2.ls[j].acts, new.slots[c].q)) by {
                reveal(slots_led);
            }
            assert(w2.ls[j].acts == w.ls[j].acts + chain_acts(old, slot, now, new));
            lemma_held_sent(old, c, now, new, w.ls[j], w2.ls[j], hi);
        } else {
            assert(old.slots.dom().contains(c));
            assert(new.slots[c] == old.slots[c]);
            assert(w.who[c] != w.who[slot]);
            assert(w2.ls[j].acts == w.ls[j].acts);
        }
    }
}

/// A unit that takes no datagram up and sends none, every slot.
#[verifier::spinoff_prover]
proof fn lemma_held_others(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, hi: int, hi2: int)
    requires
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        !(u is Datagram || u is Pump || u is Transmit),
        sends_told(old, w),
        sends_told(new, w2),
        slots_led(old, w),
        slots_led(new, w2),
        grows(w.ls, w2.ls),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        world_ok(old, w),
        world_ok(new, w2),
        forall|c: ConnId| #[trigger] w2.who.contains_key(c) && old.slots.contains_key(c) ==> w2.who[c] == w.who[c],
        all_held(old, w, hi),
        hi <= hi2,
    ensures
        all_held(new, w2, hi2),
{
    reveal(all_held);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies held_at(w2.ls[w2.who[c]], new.slots[c].q.kp, hi2) by {
        assert(w2.who.dom().contains(c));
        assert(new.slots.dom().contains(c));
        if !old.slots.contains_key(c) {
            let r = crate::compose::lemma_new_slot_accepted(old, u, new, c);
        }
        assert(old.slots.dom().contains(c));
        assert(w.who.contains_key(c));
        assert(held_at(w.ls[w.who[c]], old.slots[c].q.kp, hi));
        lemma_held_quiet(old, u, new, w, w2, c, hi, hi2);
    }
}

/// Before the first unit nobody lives.
#[verifier::spinoff_prover]
proof fn lemma_held_none(run: Seq<SpecServer>, units: Seq<Unit>, hi: int)
    ensures
        all_held(run[0], led_of(run, units, 0).0, hi),
{
    reveal(all_held);
}

/// The lives of view `k` hold.
#[verifier::opaque]
spec fn held_view(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> bool {
    all_held(run[k], led_of(run, units, k).0, drawn_to(run, units, k))
}

/// The run, for an induction that only hands it on.
#[verifier::opaque]
spec fn held_runs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)
}

#[verifier::spinoff_prover]
proof fn lemma_held_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        held_runs(h, cfg, run, units),
        0 <= k < units.len(),
        held_view(run, units, k),
    ensures
        held_view(run, units, k + 1),
{
    hide(server_ok_run);
    reveal(held_runs);
    reveal(held_view);
    lemma_held_next(h, cfg, run, units, k);
}

#[verifier::spinoff_prover]
proof fn lemma_held_all(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        held_runs(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        held_view(run, units, k),
    decreases k,
{
    if k == 0 {
        reveal(held_view);
        lemma_held_none(run, units, drawn_to(run, units, 0));
    } else {
        lemma_held_all(h, cfg, run, units, k - 1);
        lemma_held_step(h, cfg, run, units, k - 1);
    }
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_held_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_held(run[k], led_of(run, units, k).0, drawn_to(run, units, k)),
{
    hide(server_ok_run);
    reveal(held_runs);
    reveal(held_view);
    lemma_held_all(h, cfg, run, units, k);
}

/// When a datagram's unit comes: against the clock read of its turn, act `e` of life `j`.
#[verifier::spinoff_prover]
pub proof fn lemma_held_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        led_of(run, units, k).0.who.contains_key(c),
        0 <= e < led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts.len(),
        led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts[e] == (Act::Tick { at: place_of(run, units, k).0 - 1 }),
    ensures
        ({
            let a = led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts;
            held_kp(gen_used(a.take(e + 1)), a, run[k].slots[c].q.kp)
        }),
{
    hide(server_ok_run);
    lemma_held_upto(h, cfg, run, units, k);
    assert(draws_once(run, units)) by {
        lemma_led_step(h, cfg, run, units, k);
    }
    lemma_place_of(run, units, k);
    assert(place_of(run, units, k).1 <= 1) by {
        lemma_led_step(h, cfg, run, units, k);
        crate::came::lemma_turn_at(run[k].hist, units[k], place_of(run, units, k));
    }
    reveal(all_held);
}

/// The acts at the clock read end with it, and a life that went on from them has it there.
proof fn lemma_read_ends(h: Seq<Ev>, z: Life, at: int, a: Seq<Act>)
    requires
        at_read(h, z, at).is_prefix_of(a),
    ensures
        ({
            let e = at_read(h, z, at).len() - 1;
            &&& 0 <= e < a.len()
            &&& a[e] == (Act::Tick { at: tick_of(h, at) })
            &&& a.take(e + 1) == at_read(h, z, at)
        }),
{
    let b = at_read(h, z, at);
    let e = b.len() - 1;
    assert(a.take(e + 1) =~= b);
    assert(a[e] == b[e]);
}

/// The datagram's unit drew in the turn of the clock read before its event.
proof fn lemma_read_place(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        run[k].hist.is_prefix_of(h),
    ensures
        tick_of(h, at) == place_of(run, units, k).0 - 1,
{
    let r = crate::reaches::lemma_datagram_turn(h, cfg, run, units, k);
}

/// So against the acts at that read, as a life that went on holds them (`received::at_read`).
#[verifier::spinoff_prover]
pub proof fn lemma_held_here(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, z: Life, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        run[k].hist.is_prefix_of(h),
        led_of(run, units, k).0.who.contains_key(c),
        at_read(h, z, at).is_prefix_of(led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts),
    ensures
        held_kp(gen_used(at_read(h, z, at)), led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts, run[k].slots[c].q.kp),
{
    hide(server_ok_run);
    lemma_read_place(h, cfg, run, units, k, at);
    let a = led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts;
    lemma_read_ends(h, z, at, a);
    lemma_held_turn(h, cfg, run, units, k, c, at_read(h, z, at).len() - 1);
}

} // verus!
