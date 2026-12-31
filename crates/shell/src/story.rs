//! The account the server keeps of itself (docs/master-theorem.md MC-8): the run and the lives, each turn's the last one's and more. The
//! existentials of `server_ok` and `accounted` could name another run at every turn; `accounted_by` names this one, and `goes_on` says
//! that it only grows.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::challenged::*;
#[cfg(verus_keep_ghost)]
use crate::compose::{explained, ran};
use crate::draws::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::issued::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recovered::*;
use crate::strip::*;
#[cfg(verus_keep_ghost)]
use crate::gone_told::run_told;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;

verus! {

/// A run, its units, and the lives of its connections.
pub struct Story {
    pub run: Seq<SpecServer>,
    pub units: Seq<Unit>,
    pub ls: Seq<Life>,
}

impl Story {
    /// The lives with every act, loss recovery's too.
    pub open spec fn whole(self) -> Seq<Life> {
        whole(self.run, self.units, self.ls)
    }
}

/// `y` explains `h` and accounts for it: `server_ok` and `accounted`, of this run and its lives; and the lives keep the conjuncts of the
/// master theorem that are proved, by the names they have there (`master::accounts_proved`, lifted.rs). The same lives with
/// loss recovery's acts among theirs (`woven::whole`) keep all of these too, and
/// the conjuncts on these acts that are proved (`recovery_proved`). Each packet of a datagram given to an open connection that opens under the
/// keys of its life is one of that life's acts, or there is a named reason (`met_run::packets_met`), one that the life's acts and the datagram show
/// (`excused_run::packets_answered`); and so of every datagram of the history, by every life it names, without a word of the run (`heard_out::all_heard_out`),
/// the datagram that began the connection too (`first_out::all_first_heard`), and of the client's Stateless Resets (`reset_out::all_resets_heard`).
#[verifier::opaque]
pub open spec fn accounted_by(h: Seq<Ev>, cfg: SpecConfig, y: Story) -> bool {
    server_ok_run(h, cfg, y.run, y.units) && crate::flushed::polls_end(y.run, y.units, 0, y.units.len() as int) && crate::beside::accounts_beside(h, cfg, y.ls, y.whole()) && same_lives(y.ls, y.whole()) && accounts_proved(h, cfg, y.whole()) && recovery_proved(h, cfg, y.whole()) && lives_told(h, cfg, y.ls) && lives_are(y.run, y.units, y.ls) && recovered(y.run, y.units, h, y.ls) && acts_logged(y.run, y.ls) && conns_told(
        y.run,
        y.run.len() - 1,
        h,
        cfg,
        y.ls,
    ) && crate::h3_run::seen_told(y.run, y.units) && crate::met_run::packets_met(y.run, y.units, h, cfg, y.ls) && crate::excused_run::packets_answered(y.run, y.units, h, cfg, y.ls) && crate::heard_out::all_heard_out(h, cfg, y.ls, y.whole()) && crate::first_out::all_first_heard(h, cfg, y.ls, y.whole())
    // until its handshake is complete a connection is where its client's first datagram came from: at each datagram that names it, by the whole acts
    && crate::early_home::all_early(h, cfg, y.ls, y.whole())
    // and so of the 1-RTT packets in the datagram that completes the handshake: taken up on a second pass, once it is complete
    && crate::second_out::all_second_heard(h, cfg, y.ls, y.whole())
    // and of the client's Stateless Resets whose first bytes name no connection there: each ended the connection it is for
    && crate::reset_out::all_resets_heard(h, cfg, y.ls, y.whole())
    && crate::own_reset::all_own_resets_heard(h, cfg, y.ls, y.whole())
    // and of those behind another connection's ID, of which the connection was told (`Unit::Told`), but where the named one kept it
    && crate::own_reset::all_behind_heard(h, cfg, y.run, y.units, y.ls, y.whole())
    // clause E2 of what was received: at every wait, HTTP/3 and TLS had all of it that came in order
    && crate::used::used_told(cfg, y.run, y.units)
    // and TLS's messages are all in the CRYPTO streams `settled` speaks of
    && crate::used::queued_told(cfg, y.run, y.units)
    // and of the answers: no request that was here was left without its response, unless its stream was reset or output waits
    && crate::no_reply_lost::replies_told(cfg, y.run, y.units)
    // the same of the lives, in the words of `asleep_ok`: at the wait `h[at]`, by the acts `until_tick(ls[j], at)`
    && crate::waited_lives::lives_rest(h, cfg, y.run, y.units, y.ls)
    // and every connection is where its client's newest packet came from; or that path cannot be sent on, and an `Act::Path` says where it is
    && crate::roads::roads_told(y.run, y.units)
}

/// `z` is `y` and what came after it: no step is another, and each life is the one it was, with more acts (`grows`), also of the whole ones.
#[verifier::opaque]
pub open spec fn goes_on(y: Story, z: Story) -> bool {
    y.run.is_prefix_of(z.run) && y.units.is_prefix_of(z.units) && grows(y.ls, z.ls) && grows(y.whole(), z.whole())
}

/// What the server knows of the lives `r` of its run between two turns.
#[verifier::opaque]
pub open spec fn led_ok(run: Seq<SpecServer>, units: Seq<Unit>, r: Led) -> bool {
    r == led_of(run, units, units.len() as int) && led_at(run, units, units.len() as int)
}

/// The units after `units0` begin with a clock read.
pub open spec fn clocked_first(units0: Seq<Unit>, units: Seq<Unit>) -> bool {
    units0.len() < units.len() && (units[units0.len() as int] matches Unit::Observe { e } && e is Clock)
}

pub proof fn lemma_goes_refl(y: Story)
    ensures
        goes_on(y, y),
{
    reveal(goes_on);
    lemma_grows_refl(y.ls);
    lemma_grows_refl(y.whole());
}

pub proof fn lemma_clocked_on(units0: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, t: Option<crate::fair::Turn>)
    requires
        clocked_first(units0, units2),
        ran(run2, units2, run, units, t),
    ensures
        clocked_first(units0, units),
{
    reveal(ran);
    reveal(crate::compose::ran_part);
    assert(units.take(units2.len() as int)[units0.len() as int] == units[units0.len() as int]);
}

pub proof fn lemma_ran_prefix(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, t: Option<crate::fair::Turn>)
    requires
        ran(run0, units0, run, units, t),
    ensures
        run0.is_prefix_of(run) && units0.is_prefix_of(units),
{
    reveal(ran);
    reveal(crate::compose::ran_part);
}

/// What of `server_ok_run` is read here.
pub proof fn lemma_shape(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        run.len() == units.len() + 1,
        run_ok(h, cfg, run, units),
        draws_once(run, units),
{
}

// ---- the account -----------------------------------------------------------------------------------------------------------

/// The lives of a run from its start.
pub proof fn lemma_story_boot(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>) -> (r: Led)
    requires
        explained(v, run, units),
    ensures
        led_ok(run, units, r),
{
    hide(server_ok_run);
    reveal(explained);
    reveal(led_ok);
    lemma_wrote_run(v.hist, v.cfg, run, units);
    lemma_shape(v.hist, v.cfg, run, units);
    led_of(run, units, units.len() as int)
}

/// Lives stay logged in a longer run.
proof fn lemma_logged_on(run0: Seq<SpecServer>, run: Seq<SpecServer>, ls: Seq<Life>)
    requires
        acts_logged(run0, ls),
        run0.is_prefix_of(run),
    ensures
        acts_logged(run, ls),
{
    reveal(acts_logged);
    assert forall|j: int, i: int| #![trigger ls[j].acts[i]] 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() implies (ls[j].acts[i] matches Act::Sent {
        at,
        ps,
        ..
    } ==> logged_in(run, at, ps)) by {
        if let Act::Sent { at, ps, .. } = ls[j].acts[i] {
            assert(logged_in(run0, at, ps));
            let (k, c, m) = choose|k: int, c: quic::route::ConnId, m: int|
                0 <= k < run0.len() - 1 && #[trigger] logged_since(run0[k], run0[k + 1], c, m, at, ps);
            assert(logged_since(run[k], run[k + 1], c, m, at, ps));
        }
    }
}

/// What is told of the connections of the views to `m` is told of them in a longer run.
proof fn lemma_conns_on(run0: Seq<SpecServer>, run: Seq<SpecServer>, m: int, h: Seq<Ev>, cfg: SpecConfig, w: World)
    requires
        0 <= m < run0.len(),
        run0.is_prefix_of(run),
        conns_told(run0, m, h, cfg, w.ls),
        leads_told(run0, m, w),
    ensures
        conns_told(run, m, h, cfg, w.ls),
        leads_told(run, m, w),
{
    reveal(conns_told);
    reveal(leads_told);
    assert forall|k: int, c: quic::route::ConnId| 0 <= k <= m && #[trigger] run[k].slots.contains_key(c) implies exists|j: int, b: int|
        0 <= j < w.ls.len() && #[trigger] conn_told(run, h, cfg, w.ls[j], b, k, c) by {
        assert(run0[k].slots.contains_key(c));
        let (j, b) = choose|j: int, b: int| 0 <= j < w.ls.len() && #[trigger] conn_told(run0, h, cfg, w.ls[j], b, k, c);
        lemma_made_on(run0, run, b, k, c);
        assert(conn_told(run, h, cfg, w.ls[j], b, k, c));
    }
    assert forall|c: quic::route::ConnId| #[trigger] w.who.contains_key(c) implies exists|b: int| #[trigger] made_at(run, b, m, c) && begun_as(
        run[b],
        w.ls[w.who[c]],
    ) by {
        let b = choose|b: int| #[trigger] made_at(run0, b, m, c) && begun_as(run0[b], w.ls[w.who[c]]);
        lemma_made_on(run0, run, b, m, c);
    }
}

proof fn lemma_made_on(run0: Seq<SpecServer>, run: Seq<SpecServer>, b: int, k: int, c: quic::route::ConnId)
    requires
        run0.is_prefix_of(run),
        made_at(run0, b, k, c),
    ensures
        made_at(run, b, k, c),
        run[b] == run0[b] && run[b + 1] == run0[b + 1] && run[k] == run0[k],
{
    assert forall|i: int| b < i <= k implies (#[trigger] run[i]).slots.contains_key(c) by {
        assert(run0[i].slots.contains_key(c));
    }
}

/// What is known of the lives of a run is known of them in a longer one.
proof fn lemma_led_on_longer(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run0.is_prefix_of(run),
        units0.is_prefix_of(units),
        run0.len() == units0.len() + 1,
        led_at(run0, units0, units0.len() as int),
    ensures
        led_at(run, units, units0.len() as int),
        led_of(run, units, units0.len() as int) == led_of(run0, units0, units0.len() as int),
{
    hide(lives_at);
    reveal(led_at);
    let k0 = units0.len() as int;
    let r0 = led_of(run0, units0, k0);
    assert(run[k0] == run0[k0]);
    lemma_led_prefix(run0, units0, run, units, k0);
    lemma_recs_prefix(run0, units0, run, units, k0);
    lemma_logged_on(run0, run, r0.0.ls);
    lemma_conns_on(run0, run, k0, run0[k0].hist, run0[k0].cfg, r0.0);
}

/// The lives a turn on: those there were, and what the turn added.
pub proof fn lemma_story_on(v0: SpecServer, run0: Seq<SpecServer>, units0: Seq<Unit>, r0: Led, v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>)
    -> (r: Led)
    requires
        explained(v0, run0, units0),
        led_ok(run0, units0, r0),
        explained(v, run, units),
        run0.is_prefix_of(run) && units0.is_prefix_of(units),
    ensures
        led_ok(run, units, r),
        goes_on(Story { run: run0, units: units0, ls: r0.0.ls }, Story { run, units, ls: r.0.ls }),
{
    reveal(explained);
    reveal(led_ok);
    lemma_shape(v0.hist, v0.cfg, run0, units0);
    lemma_shape(v.hist, v.cfg, run, units);
    lemma_led_on_longer(run0, units0, run, units);
    lemma_wrote_from(v.hist, v.cfg, run, units, units0.len() as int, units.len() as int);
    let r = led_of(run, units, units.len() as int);
    crate::plain::lemma_whole_grows(v.hist, v.cfg, run0, units0, r0.0.ls, run, units, r.0.ls);
    reveal(goes_on);
    r
}

/// Several stretches of a turn, the first begun by its clock read.
pub proof fn lemma_story_turn(v0: SpecServer, run0: Seq<SpecServer>, units0: Seq<Unit>, r0: Led, run2: Seq<SpecServer>, units2: Seq<Unit>,
    runt: Seq<SpecServer>, unitst: Seq<Unit>, v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, a: Option<crate::fair::Turn>, b: Option<
        crate::fair::Turn,
    >, c: Option<crate::fair::Turn>) -> (r: Led)
    requires
        explained(v0, run0, units0),
        led_ok(run0, units0, r0),
        explained(v, run, units),
        ran(run0, units0, run2, units2, a) && ran(run2, units2, runt, unitst, b) && ran(runt, unitst, run, units, c),
        clocked_first(units0, units2),
    ensures
        led_ok(run, units, r),
        goes_on(Story { run: run0, units: units0, ls: r0.0.ls }, Story { run, units, ls: r.0.ls }),
{
    lemma_ran_prefix(run0, units0, run2, units2, a);
    lemma_ran_prefix(run2, units2, runt, unitst, b);
    lemma_ran_prefix(runt, unitst, run, units, c);
    lemma_clocked_on(units0, run2, units2, runt, unitst, b);
    lemma_clocked_on(units0, runt, unitst, run, units, c);
    lemma_story_on(v0, run0, units0, r0, v, run, units)
}

/// They account for the history.
#[verifier::spinoff_prover]
pub proof fn lemma_story_told(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, r: Led)
    requires
        explained(v, run, units),
        led_ok(run, units, r),
        ids_own(v),
        crate::flushed::flushed(run, units, run.len() - 1),
        crate::fair::one_opener_a_turn(units),
        crate::told_token::all_told(run, units),
    ensures
        accounted_by(v.hist, v.cfg, Story { run, units, ls: r.0.ls }),
        accounted(v.hist, v.cfg),
        run.last() == v,
{
    hide(server_ok_run);
    reveal(explained);
    reveal(accounted_by);
    reveal(led_ok);
    reveal(lives_are);
    reveal(recovered);
    reveal(led_at);
    lemma_shape(v.hist, v.cfg, run, units);
    lemma_lives_late(v, drawn_to(run, units, units.len() as int), r);
    lemma_accounted(v, run, units, r);
    crate::master_proof::lemma_one_clock(v, run, units);
    crate::lifted::lemma_accounts_proved(v.hist, v.cfg, run, units, r.0.ls);
    crate::plain::lemma_whole_proved(v.hist, v.cfg, run, units, r.0.ls);
    crate::flushed::lemma_flushed_polls(run, units, run.len() - 1);
    crate::home_end::lemma_recovery_proved(v.hist, v.cfg, run, units, r.0.ls);
    crate::h3_run::lemma_seen_told(v.hist, v.cfg, run, units);
    crate::met_run::lemma_packets_met(v.hist, v.cfg, run, units, r.0.ls);
    assert(run_told(v.hist, v.cfg, run, units, r.0.ls)) by {
        reveal(run_told);
    }
    crate::excused_run::lemma_packets_answered(v.hist, v.cfg, run, units, r.0.ls);
    crate::heard_out::lemma_all_heard_out(v.hist, v.cfg, run, units, r.0.ls);
    crate::early_home::lemma_all_early(v.hist, v.cfg, run, units, r.0.ls);
    crate::first_out::lemma_all_first_heard(v.hist, v.cfg, run, units, r.0.ls);
    crate::second_out::lemma_all_second_heard(v.hist, v.cfg, run, units, r.0.ls);
    crate::reset_out::lemma_all_resets_heard(v.hist, v.cfg, run, units, r.0.ls);
    crate::own_reset::lemma_all_own_resets_heard(v.hist, v.cfg, run, units, r.0.ls);
    crate::own_reset::lemma_all_behind_heard(v.hist, v.cfg, run, units, r.0.ls);
    crate::used::lemma_used_told(v.hist, v.cfg, run, units);
    crate::used::lemma_queued_told(v.hist, v.cfg, run, units);
    crate::no_reply_lost::lemma_replies_told(v.hist, v.cfg, run, units);
    crate::waited_lives::lemma_lives_rest(v.hist, v.cfg, run, units, r.0.ls);
    crate::roads::lemma_roads_told(v.hist, v.cfg, run, units);
}

} // verus!
