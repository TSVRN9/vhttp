//! Every datagram a life sent left from the server's address that the life began at (master clause B, `master::stays_home`; RFC 9000 §9,
//! §18.2: not from a new one, which a client with `disable_active_migration` may not get). A slot keeps to one address of the server's
//! (`slot_paths::addrs_apart`), for a datagram that came to another finds no path (`theorem::elsewhere`); and that of path 0 is where the
//! life began (`birthplace::homes`). A transmit sends to the slot's addresses alone. By induction over the run.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::birthplace::*;
use crate::credit::*;
use crate::exact::*;
use crate::heard::*;
use crate::lives::*;
use crate::numbers::lemma_unit_silent;
use crate::master::*;
use crate::outs::*;
use crate::slot_paths::{addrs_apart, lemma_slots_on_paths, slots_on_paths};
use crate::theorem::*;
use crate::wrote::*;
use quic::datagram::PathId;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

pub open spec fn lives_home(h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> stays_home(h, #[trigger] ls[j])
}

/// What a transmit on slot `c` sent left from the address of its path 0.
#[verifier::spinoff_prover]
proof fn lemma_sent_from(old: SpecServer, c: ConnId, now: u64, new: SpecServer, at: int)
    requires
        sent_ok(old, c, now, new),
        addrs_apart(old.slots[c].addrs),
        old.hist.len() <= at < new.hist.len(),
    ensures
        ev_peer(new.hist[at]).local == old.slots[c].addrs[0].local,
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, at - old.hist.len()));
}

/// The life goes on, and what it sends anew leaves from home.
proof fn lemma_home_on(h: Seq<Ev>, l: Life, m: Life)
    requires
        stays_home(h, l),
        l.acts.is_prefix_of(m.acts),
        forall|i: int| l.acts.len() <= i < m.acts.len() ==> ((#[trigger] m.acts[i]) matches Act::Sent { at, .. } ==> at_home(h, m.acts, ev_peer(h[at]))),
    ensures
        stays_home(h, m),
{
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, .. } ==> at_home(h, m.acts, ev_peer(h[at]))) by {
        if i < l.acts.len() {
            assert(m.acts[i] == l.acts[i] && m.acts[0] == l.acts[0]);
        }
    }
}

/// A transmit.
#[verifier::spinoff_prover]
proof fn lemma_transmit_home(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        u is Transmit,
        world_ok(old, r.0),
        unit_ok(old, u, new),
        new.hist.is_prefix_of(h),
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
        lives_home(h, r.0.ls),
        homes(h, old, r.0),
        slots_on_paths(old),
    ensures
        lives_home(h, led_next(old, u, new, p, r).0.ls),
{
    let w2 = led_next(old, u, new, p, r).0;
    let c = u->Transmit_slot;
    crate::lifted::lemma_sent_step(old, u, new, p, r);
    let i = r.0.who[c];
    let n = old.hist.len() as int;
    assert(r.0.who.contains_key(c) && forall|j: int| 0 <= j < w2.ls.len() && j != i ==> (#[trigger] w2.ls[j]).acts == r.0.ls[j].acts) by {
        reveal(led_next);
        crate::h3_told::lemma_moved(old, u, new, r.0);
        reveal(moved_next);
        assert(old.slots.dom().contains(c));
        assert(r.0.who.dom().contains(c));
    }
    assert(addrs_apart(old.slots[c].addrs)) by {
        reveal(slots_on_paths);
    }
    assert(home_at(h, old, r.0, c)) by {
        reveal(homes);
    }
    assert forall|j: int| 0 <= j < w2.ls.len() implies stays_home(h, #[trigger] w2.ls[j]) by {
        let (l, m) = (r.0.ls[j], w2.ls[j]);
        assert(life_grows(l, m));
        assert(l.acts.is_prefix_of(m.acts));
        assert forall|e: int| l.acts.len() <= e < m.acts.len() implies ((#[trigger] m.acts[e]) matches Act::Sent { at, .. } ==> at_home(
            h, m.acts, ev_peer(h[at]))) by {
            let at = n + (e - l.acts.len());
            assert(m.acts[e]->Sent_at == at);
            lemma_sent_from(old, c, u->Transmit_now, new, at);
            assert(h[at] == new.hist[at]);
            assert(l.acts.len() > 0);
            assert(m.acts[0] == l.acts[0]);
        }
        lemma_home_on(h, l, m);
    }
}

/// Any other unit.
#[verifier::spinoff_prover]
proof fn lemma_quiet_home(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        !(u is Transmit),
        world_ok(old, r.0),
        unit_ok(old, u, new),
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
        lives_home(h, r.0.ls),
    ensures
        lives_home(h, led_next(old, u, new, p, r).0.ls),
{
    let (ls, ls2) = (r.0.ls, led_next(old, u, new, p, r).0.ls);
    lemma_unit_silent(old, u, new, r.0);
    let w1 = acts_next(old, u, new, r.0);
    assert(ls2.len() == w1.ls.len() && forall|j: int| 0 <= j < ls2.len() ==> (#[trigger] ls2[j]).acts == w1.ls[j].acts) by {
        reveal(led_next);
    }
    assert forall|j: int| 0 <= j < ls2.len() implies stays_home(h, #[trigger] ls2[j]) by {
        assert(sents(w1.ls[j].acts) == sents(ls2[j].acts));
        let l = if j < ls.len() { ls[j] } else { Life { acts: Seq::empty(), ..ls2[j] } };
        if j < ls.len() {
            assert(life_grows(ls[j], ls2[j]));
        }
        assert forall|i: int| l.acts.len() <= i < ls2[j].acts.len() implies !((#[trigger] ls2[j].acts[i]) is Sent) by {
            lemma_none_sent(l.acts, ls2[j].acts, i);
        }
        lemma_home_on(h, l, ls2[j]);
    }
}

/// One unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_home(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        step_of(h, cfg, old, u, new, r, led_next(old, u, new, p, r)),
        lives_home(h, r.0.ls),
        homes(h, old, r.0),
        slots_on_paths(old),
    ensures
        lives_home(h, led_next(old, u, new, p, r).0.ls),
{
    reveal(step_of);
    if u is Transmit {
        lemma_transmit_home(h, old, u, new, p, r);
    } else {
        lemma_quiet_home(h, old, u, new, p, r);
    }
}

/// At every view of a run.
#[verifier::spinoff_prover]
proof fn lemma_home_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        lives_home(h, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_home_upto(h, cfg, run, units, i);
        lemma_step_of(h, cfg, run, units, i);
        lemma_homes(h, cfg, run, units, i);
        lemma_slots_on_paths(h, cfg, run, units, i);
        lemma_unit_home(h, cfg, run[i], units[i], run[k], place_of(run, units, i), led_of(run, units, i));
    }
}

/// `stays_home`.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_home(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
    ensures
        lives_home(h, ls),
{
    hide(server_ok_run);
    lemma_home_upto(h, cfg, run, units, units.len() as int);
    reveal(lives_are);
}

} // verus!
