//! `master::received_ok` over the lives: what the clauses about a datagram say of a life at the turn's clock read is so of its connection when the
//! datagram's unit comes (`reaches.rs`, `calm.rs`, `since.rs`), and that unit met each packet (`met_run::packets_met`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::calm::*;
use crate::came::*;
use crate::exact::*;
use crate::heard::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::met_run::*;
use crate::named::{later, lemma_later};
use crate::opens_here::*;
use crate::outs::*;
use crate::reaches::*;
use crate::since::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};

verus! {

/// The acts of a life at the clock read before `h[at]`, that read included.
pub open spec fn at_read(h: Seq<Ev>, l: Life, at: int) -> Seq<Act> {
    until_tick(l, tick_of(h, at))->0.push(Act::Tick { at: tick_of(h, at) })
}

/// `until_tick` cuts where the clock read is.
#[verifier::spinoff_prover]
proof fn lemma_cut_at(h: Seq<Ev>, l: Life, m: Life, t: int) -> (e: int)
    requires
        l.acts.is_prefix_of(m.acts),
        ticks_ok(h, m),
        ticked(l, t),
    ensures
        0 <= e < l.acts.len(),
        l.acts[e] == (Act::Tick { at: t }),
        until_tick(m, t) == Some(l.acts.take(e)),
{
    let e = choose|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] == (Act::Tick { at: t });
    assert(m.acts[e] == l.acts[e]);
    let i = choose|i: int| 0 <= i < m.acts.len() && m.acts[i] == (Act::Tick { at: t });
    assert(m.acts[i] == (Act::Tick { at: t }));
    assert(i == e);
    assert(m.acts.take(e) =~= l.acts.take(e));
    e
}

/// The life that slot `c` leads heard nothing between the turn's clock read and the datagram's unit.
#[verifier::spinoff_prover]
pub proof fn lemma_as_read(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        !(h[run[k].hist.len() as int] is Clock),
        lives_are(run, units, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
        ticks_ok(h, ls[j]),
        !over(led_of(run, units, k).0.ls[j]),
        until_tick(ls[j], tick_of(h, run[k].hist.len() as int)) is Some,
    ensures
        ({
            let l = led_of(run, units, k).0.ls[j];
            let a = at_read(h, ls[j], run[k].hist.len() as int);
            &&& j < ls.len() && life_grows(l, ls[j])
            &&& a.len() > 1 && a.is_prefix_of(l.acts) && heard_alike(h, a, l.acts)
            &&& forall|i: int| a.len() <= i < l.acts.len() ==> !is_rx(#[trigger] l.acts[i]) && !(l.acts[i] is Tick)
        }),
{
    let (s, w) = (run[k], led_of(run, units, k).0);
    let r = lemma_turn_facts(h, cfg, run, units, ls, k, j);
    let (l, m) = (w.ls[j], ls[j]);
    let e = lemma_read_there(s, w, h, m, j, r);
    lemma_calm_turn(h, cfg, run, units, k, w.ls, j, e);
    lemma_cut_alike(h, l, m, s.hist.len() as int, e);
}

/// The turn's draw `r`, and the life then.
#[verifier::spinoff_prover]
proof fn lemma_turn_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int) -> (r: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        !(h[run[k].hist.len() as int] is Clock),
        lives_are(run, units, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        turn_at(run[k].hist, r),
        tick_of(h, run[k].hist.len() as int) == r - 1,
        place_of(run, units, k).0 == r,
        world_ok(run[k], led_of(run, units, k).0),
        j < ls.len() && life_grows(led_of(run, units, k).0.ls[j], ls[j]),
{
    hide(server_ok_run);
    let r = lemma_datagram_turn(h, cfg, run, units, k);
    lemma_led_step(h, cfg, run, units, k);
    lemma_lives_then(h, cfg, run, units, ls, k, j);
    r
}

#[verifier::spinoff_prover]
pub proof fn lemma_lives_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        lives_are(run, units, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        j < ls.len() && life_grows(led_of(run, units, k).0.ls[j], ls[j]),
{
    lemma_later(h, cfg, run, units, k, units.len() as int);
    lemma_later_life(run[k].hist.len() as int, led_of(run, units, k).0.ls, led_of(run, units, units.len() as int).0.ls, j);
    reveal(lives_are);
}

proof fn lemma_later_life(n: int, a: Seq<Life>, b: Seq<Life>, j: int)
    requires
        later(n, a, b),
        0 <= j < a.len(),
    ensures
        j < b.len() && life_grows(a[j], b[j]),
{
    reveal(later);
}

/// The turn's clock read is act `e` of the life.
#[verifier::spinoff_prover]
proof fn lemma_read_there(s: SpecServer, w: World, h: Seq<Ev>, m: Life, j: int, r: int) -> (e: int)
    requires
        world_ok(s, w),
        turn_at(s.hist, r),
        0 <= j < w.ls.len(),
        !over(w.ls[j]),
        life_grows(w.ls[j], m),
        ticks_ok(h, m),
        until_tick(m, r - 1) is Some,
    ensures
        0 < e < w.ls[j].acts.len(),
        w.ls[j].acts[e] == (Act::Tick { at: r - 1 }),
        until_tick(m, r - 1) == Some(w.ls[j].acts.take(e)),
        forall|i: int| e < i < w.ls[j].acts.len() ==> !(#[trigger] w.ls[j].acts[i] is Tick),
{
    lemma_ticked_then(s, w, h, m, j, r - 1);
    let e = lemma_cut_at(h, w.ls[j], m, r - 1);
    lemma_last_read(s, w, w.ls[j], j, e, r);
    e
}

proof fn lemma_cut_alike(h: Seq<Ev>, l: Life, m: Life, at: int, e: int)
    requires
        0 < e < l.acts.len(),
        l.acts[e] == (Act::Tick { at: tick_of(h, at) }),
        until_tick(m, tick_of(h, at)) == Some(l.acts.take(e)),
        forall|i: int| e <= i < l.acts.len() ==> !is_rx(#[trigger] l.acts[i]),
    ensures
        at_read(h, m, at) == l.acts.take(e + 1),
        heard_alike(h, at_read(h, m, at), l.acts),
{
    let a = at_read(h, m, at);
    assert(a =~= l.acts.take(e + 1));
    lemma_deaf_norm(h, l.acts, e + 1);
    reveal(heard_alike);
}

proof fn lemma_ticked_then(s: SpecServer, w: World, h: Seq<Ev>, m: Life, j: int, t: int)
    requires
        world_ok(s, w),
        0 <= j < w.ls.len(),
        !over(w.ls[j]),
        life_grows(w.ls[j], m),
        ticks_ok(h, m),
        until_tick(m, t) is Some,
        0 <= t < s.hist.len(),
        s.hist[t] is Clock,
    ensures
        ticked(w.ls[j], t),
{
    let l = w.ls[j];
    let i = choose|i: int| 0 <= i < m.acts.len() && m.acts[i] == (Act::Tick { at: t });
    assert(m.acts[i] == (Act::Tick { at: t }));
    assert(m.acts[0] == l.acts[0]);
    assert(ticks_ok(s.hist, l));
    assert(s.hist[t] is Clock);
}

proof fn lemma_last_read(s: SpecServer, w: World, l: Life, j: int, e: int, r: int)
    requires
        world_ok(s, w),
        0 <= j < w.ls.len(),
        w.ls[j] == l,
        turn_at(s.hist, r),
        0 <= e < l.acts.len(),
        l.acts[e] == (Act::Tick { at: r - 1 }),
    ensures
        e > 0,
        forall|i: int| e < i < l.acts.len() ==> !(#[trigger] l.acts[i] is Tick),
{
    assert(ticks_ok(s.hist, l));
    assert forall|i: int| e < i < l.acts.len() implies !(#[trigger] l.acts[i] is Tick) by {
        if l.acts[i] is Tick {
            let b = l.acts[i]->Tick_at;
            assert(l.acts[e] is Tick);
            assert(r - 1 < b < s.hist.len() && s.hist[b] is Clock);
            assert(b != r);
        }
    }
}

/// A packet of a datagram that reached an open connection was met by it, when it opens under keys of the life's acts at the clock read.
#[verifier::spinoff_prover]
pub proof fn lemma_packet_given(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, off: nat, g: nat, p: SpecPlain,
    bad: bool)
    requires
        packets_met(run, units, h, cfg, ls),
        0 <= k < units.len(),
        gave_to(run[k], units[k], c),
        led_of(run, units, k).0.who[c] == j,
        ({
            let l = led_of(run, units, k).0.ls[j];
            let a = at_read(h, ls[j], run[k].hist.len() as int);
            &&& heard_alike(h, a, l.acts)
            &&& opens_under(h, cfg, ls[j], a, units[k]->Datagram_d, off, g, p, bad)
            &&& tries_it_here(h, cfg, run[k].slots[c].q, ls[j], l.acts, units[k]->Datagram_d, off, g, p.kind)
        }),
    ensures
        act_or_why(
            run[k],
            units[k],
            run[k + 1],
            c,
            ls[j],
            led_of(run, units, k).0.ls[j].acts.len(),
            led_of(run, units, k + 1).0.ls[j].acts.len(),
            off,
            p,
            bad,
        ),
{
    reveal(packets_met);
    let w = led_of(run, units, k).0;
    let l = w.ls[j];
    let m = l.acts.len();
    assert(l.acts.is_prefix_of(ls[j].acts));
    assert(ls[j].acts.take(m as int) =~= l.acts);
    lemma_alike_opens(h, cfg, ls[j], at_read(h, ls[j], run[k].hist.len() as int), l.acts, units[k]->Datagram_d, off, g, p, bad);
    reveal(packets_ok);
    assert(packet_ok(h, cfg, run[k], units[k], run[k + 1], c, ls[j], m, led_of(run, units, k + 1).0.ls[j].acts.len(), off, g, p, bad));
}

} // verus!
