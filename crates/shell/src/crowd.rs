//! Who fills the server when it refuses a client for want of room (`master::crowded`): but for `retry_hs_at()` (8) of them, senders whose
//! address a token of ours showed, or whose Finished TLS verified (`master::shown`). `share::share_ok` bounds the others at every view of
//! the run; here that is read off the lives. docs/rca/2026-12-26-crowded-by-strangers.md.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::answers::lemma_slot_alive;
#[cfg(verus_keep_ghost)]
use crate::begun::lemma_into;
#[cfg(verus_keep_ghost)]
use crate::dropped::{slot_sound, slots_sound};
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::*;
use crate::named::*;
use crate::outs::*;
use crate::share::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::p10a::*;
use quic::route::{ConnId, MAX_CONNS};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, done_told};
use quictls::api_spec::qs_view::SpecQuicServer;
#[allow(unused_imports)]
use tls::flight::SpecTlsEvent;

verus! {

// =====================================================================================================================
// A handshake that no `unproven` counts began with a token
// =====================================================================================================================

/// The slots in a handshake that are not `unproven` lead lives that a datagram with a valid token began.
#[verifier::opaque]
pub open spec fn tokens_led(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, free: Set<ConnId>) -> bool {
    forall|c: ConnId| #[trigger] handshakes(s).contains(c) && !free.contains(c) ==> w.who.contains_key(c) && token_in(h, cfg, born(w.ls[w.who[c]])) is Valid
}

/// What one unit does to it: a slot that stays keeps its life and does not go back to its handshake; a new one was made for the unit's datagram.
#[verifier::spinoff_prover]
proof fn lemma_tokens_step(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, free: Set<ConnId>, free2: Set<ConnId>)
    requires
        tokens_led(h, cfg, old, w, free),
        world_ok(old, w),
        world_ok(new, w2),
        who_kept(w, w2),
        grows(w.ls, w2.ls),
        forall|c: ConnId| old.slots.contains_key(c) && #[trigger] handshakes(new).contains(c) ==> handshakes(old).contains(c),
        forall|c: ConnId| #[trigger] handshakes(new).contains(c) && !free2.contains(c) ==> if old.slots.contains_key(c) { !free.contains(c) } else { !no_token(old, u) },
        forall|c: ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c) && !no_token(old, u) ==> token_in(h, cfg, old.hist.len() as int) is Valid,
        forall|j: int| w.ls.len() <= j < w2.ls.len() ==> begun_as(old, #[trigger] w2.ls[j]),
    ensures
        tokens_led(h, cfg, new, w2, free2),
{
    reveal(tokens_led);
    assert forall|c: ConnId| #[trigger] handshakes(new).contains(c) && !free2.contains(c) implies w2.who.contains_key(c) && token_in(
        h,
        cfg,
        born(w2.ls[w2.who[c]]),
    ) is Valid by {
        assert(new.slots.dom().contains(c));
        assert(w2.who.dom().contains(c));
        let j = w2.who[c];
        if old.slots.contains_key(c) {
            assert(handshakes(old).contains(c));
            assert(w.who.contains_key(c) && w.who[c] == j);
            assert(life_grows(w.ls[j], w2.ls[j]));
            assert(ticks_ok(old.hist, w.ls[j]));
            assert(w2.ls[j].acts.take(w.ls[j].acts.len() as int)[0] == w.ls[j].acts[0]);
        } else {
            assert(!w.who.dom().contains(c));
            assert(begun_as(old, w2.ls[j]));
        }
    }
}

/// A slot that a unit makes for a datagram with a valid token: the history has the datagram there.
#[verifier::spinoff_prover]
proof fn lemma_token_there(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.cfg == cfg,
        new.hist.is_prefix_of(h),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
        !no_token(old, u),
    ensures
        token_in(h, cfg, old.hist.len() as int) is Valid,
{
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            let n = old.hist.len() as int;
            assert(dispatch_ok(old, d, from, now, rnd, new));
            assert(new.hist.len() > n && new.hist[n] == (Ev::Recv { now, from, bytes: d }));
            assert(h[n] == new.hist[n]);
            assert(initial_of(d) is Some);
        },
        _ => {},
    }
}

/// ... at every view.
#[verifier::spinoff_prover]
proof fn lemma_tokens_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        tokens_led(h, cfg, run[k], led_of(run, units, k).0, unproven(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(tokens_led);
        assert(handshakes(run[0]) =~= Set::<ConnId>::empty());
    } else {
        lemma_tokens_upto(h, cfg, run, units, k - 1);
        let (old, u, new) = (run[k - 1], units[k - 1], run[k - 1 + 1]);
        let r = led_of(run, units, k - 1);
        lemma_led_step(h, cfg, run, units, k - 1);
        lemma_led_recs(h, cfg, run, units, k - 1);
        crate::compose::lemma_run_cfg(h, cfg, run, units, k - 1);
        crate::taken::lemma_prefix(h, cfg, run, units, k);
        let w2 = led_of(run, units, k).0;
        assert(w2 == led_next(old, u, new, place_of(run, units, k - 1), r).0);
        assert forall|j: int| r.0.ls.len() <= j < w2.ls.len() implies begun_as(old, #[trigger] w2.ls[j]) by {
            lemma_new_born(old, u, new, place_of(run, units, k - 1), r, j);
        }
        assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c) && !no_token(old, u) implies token_in(
            h,
            cfg,
            old.hist.len() as int,
        ) is Valid by {
            lemma_token_there(h, cfg, old, u, new, c);
        }
        lemma_no_return(h, cfg, run, units, k - 1);
        lemma_tokens_step(h, cfg, old, u, new, r.0, w2, unproven(run, units, k - 1), unproven(run, units, k));
    }
}

/// A handshake that is over does not begin again.
#[verifier::spinoff_prover]
proof fn lemma_no_return(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        forall|c: ConnId| run[k].slots.contains_key(c) && #[trigger] handshakes(run[k + 1]).contains(c) ==> handshakes(run[k]).contains(c),
{
    assert forall|c: ConnId| run[k].slots.contains_key(c) && #[trigger] handshakes(run[k + 1]).contains(c) implies handshakes(run[k]).contains(c) by {
        assert(conn_ok(run, c));
        reveal(conn_ok);
        assert(run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c));
        crate::compose::lemma_moved_at(cert_names(run[k].cfg), run[k].slots[c].q, run[k + 1].slots[c].q);
    }
}

// =====================================================================================================================
// A slot past its handshake: TLS is over by the acts
// =====================================================================================================================

/// TLS answered that the handshake is complete, by the acts of a slot that has its 1-RTT keys.
#[verifier::spinoff_prover]
proof fn lemma_tls_over(h: Seq<Ev>, cfg: SpecConfig, s: Seq<Ev>, m: Life, l: Life, q: SpecQuicServer)
    requires
        s.is_prefix_of(h),
        slot_told(s, cfg, m, q),
        m.tp == l.tp,
        slot_sound(q),
        !in_handshake(q),
    ensures
        tls_over(h, cfg, l, m.acts),
{
    assert(m.acts.is_prefix_of(m.acts)) by {
        assert(m.acts.take(m.acts.len() as int) =~= m.acts);
    }
    lemma_told_idle(s, h, cfg.chains, m, m, q.log);
    assert(answers(q.log).contains(SpecTlsEvent::Complete)) by {
        lemma_keys_over(q);
    }
    crate::ran::lemma_tls_at(h, cfg, m, q);
    assert(tls(h, cfg, m, m.acts).1 == answers(q.log)) by {
        reveal(crate::ran::tls_at);
    }
    crate::sealed::lemma_tls_life(h, cfg, l, m, m.acts);
}

proof fn lemma_keys_over(q: SpecQuicServer)
    requires
        slot_sound(q),
        !in_handshake(q),
    ensures
        answers(q.log).contains(SpecTlsEvent::Complete),
{
    reveal(slot_sound);
    reveal(done_told);
}

/// The acts a view has of a life are of what came before the view's next event, and where the slot has 1-RTT keys TLS is over by them.
#[verifier::spinoff_prover]
proof fn lemma_over_shown(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, m: Life, l: Life, q: SpecQuicServer)
    requires
        s.cfg == cfg,
        s.hist.is_prefix_of(h),
        slot_told(s.hist, cfg, m, q),
        ticks_ok(s.hist, m),
        life_grows(m, l),
        slot_sound(q),
        !in_handshake(q),
    ensures
        shown(h, cfg, l, s.hist.len() as int),
{
    let n = m.acts.len() as int;
    assert(l.acts.take(n) =~= m.acts);
    assert(tls_over(h, cfg, l, m.acts)) by {
        lemma_tls_over(h, cfg, s.hist, m, l, q);
    }
    assert(done_before(l.acts, n, s.hist.len() as int)) by {
        lemma_came_by(s.hist, cfg, m, q);
        assert forall|i: int| 0 <= i < n && !((#[trigger] l.acts[i]) is Sent) && !(l.acts[i] is Reset) implies before(l.acts[i], s.hist.len() as int) by {
            assert(l.acts.take(n)[i] == m.acts[i]);
        }
    }
}

proof fn lemma_came_by(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer)
    requires
        slot_told(h, cfg, m, q),
        ticks_ok(h, m),
    ensures
        done_before(m.acts, m.acts.len() as int, h.len() as int),
{
    reveal(told_by);
    reveal(acts_in);
}

// =====================================================================================================================
// The count
// =====================================================================================================================

/// A slot that is not `unproven` leads a life that is `shown`.
#[verifier::spinoff_prover]
proof fn lemma_slot_shown(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        slots_sound(run[k]),
        run[k].hist.is_prefix_of(h),
        run[k].slots.contains_key(c),
        !unproven(run, units, k).contains(c),
    ensures
        shown(h, cfg, ls[led_of(run, units, k).0.who[c]], run[k].hist.len() as int),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_slot_alive(h, cfg, run, units, ls, k, c);
    lemma_led_heard(h, cfg, run, units, k);
    let j = w.who[c];
    let (m, l) = (w.ls[j], ls[j]);
    lemma_led_slot(s, w, c);
    if handshakes(s).contains(c) {
        lemma_tokens_upto(h, cfg, run, units, k);
        lemma_token_shown(h, cfg, s, w, unproven(run, units, k), c, l);
    } else {
        crate::compose::lemma_run_cfg(h, cfg, run, units, k);
        assert(slot_sound(s.slots[c].q)) by {
            reveal(slots_sound);
        }
        lemma_over_shown(h, cfg, s, m, l, s.slots[c].q);
    }
}

/// What the lives of a view say of slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_led_slot(s: SpecServer, w: World, c: ConnId)
    requires
        world_ok(s, w),
        heard_ok(s, w),
        s.slots.contains_key(c),
    ensures
        w.who.contains_key(c),
        ticks_ok(s.hist, w.ls[w.who[c]]),
        slot_told(s.hist, s.cfg, w.ls[w.who[c]], s.slots[c].q),
        handshakes(s).contains(c) == in_handshake(s.slots[c].q),
{
    reveal(heard_ok);
    assert(s.slots.dom().contains(c));
    assert(w.who.dom().contains(c));
}

/// The token's arm.
#[verifier::spinoff_prover]
proof fn lemma_token_shown(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, free: Set<ConnId>, c: ConnId, l: Life)
    requires
        tokens_led(h, cfg, s, w, free),
        handshakes(s).contains(c),
        !free.contains(c),
        ticks_ok(s.hist, w.ls[w.who[c]]),
        life_grows(w.ls[w.who[c]], l),
    ensures
        shown(h, cfg, l, s.hist.len() as int),
{
    reveal(tokens_led);
    let m = w.ls[w.who[c]];
    assert(l.acts.take(m.acts.len() as int)[0] == m.acts[0]);
}

/// Of any slots `cs` of a view, all but `retry_hs_at()` lead lives that are `shown`, each its own.
#[verifier::spinoff_prover]
pub proof fn lemma_shown_count(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, cs: Set<ConnId>, js: Set<int>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        slots_sound(run[k]),
        run[k].hist.is_prefix_of(h),
        cs.subset_of(run[k].slots.dom()),
        forall|c: ConnId| #[trigger] cs.contains(c) ==> js.contains(led_of(run, units, k).0.who[c]),
    ensures
        cs.len() <= js.filter(|j: int| shown(h, cfg, ls[j], run[k].hist.len() as int)).len() + retry_hs_at(),
{
    hide(server_ok_run);
    let free = unproven(run, units, k);
    assert(free.len() <= retry_hs_at() && free.finite() && run[k].slots.dom().finite()) by {
        lemma_free_few(h, cfg, run, units, k);
    }
    let w = led_of(run, units, k).0;
    let f = |c: ConnId| w.who[c];
    let n = run[k].hist.len() as int;
    let met = js.filter(|j: int| shown(h, cfg, ls[j], n));
    lemma_led_heard(h, cfg, run, units, k);
    let rest = cs.difference(free);
    vstd::set_lib::lemma_len_subset(cs, run[k].slots.dom());
    vstd::set_lib::lemma_len_subset(cs.intersect(free), free);
    assert(cs.len() == cs.intersect(free).len() + rest.len()) by {
        vstd::set_lib::lemma_set_disjoint_lens(cs.intersect(free), rest);
        assert(cs.intersect(free) + rest =~= cs);
    }
    assert forall|c: ConnId| #[trigger] rest.contains(c) implies met.contains(f(c)) && w.who.contains_key(c) by {
        assert(run[k].slots.dom().contains(c) && cs.contains(c));
        lemma_slot_shown(h, cfg, run, units, ls, k, c);
    }
    lemma_into(rest, met, f);
}

proof fn lemma_free_few(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        unproven(run, units, k).len() <= retry_hs_at(),
        run[k].slots.dom().finite(),
        unproven(run, units, k).finite(),
{
    reveal(share_ok);
    assert(share_at(run, units, k));
    vstd::set_lib::lemma_len_subset(unproven(run, units, k), run[k].slots.dom());
}

} // verus!
