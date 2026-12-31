//! What the account refuses now that the lives of a run are said by equality (`exact.rs`, `recovered.rs`): for each kind of act and
//! each ghost beside the acts, an entry dropped, doubled, moved, changed or invented. The first half needs only the equality; the
//! second reads off the step fn that each kind of unit gives each life its acts, so the equality is not with a list that is itself short.
#![allow(unused_imports)]
use vstd::imap::IMap;
use vstd::prelude::*;

use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recovered::*;
use crate::recs::*;
use crate::story::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::route::{ConnId, SpecRoute};
use quictls::glue::TlsCall;

verus! {

// =====================================================================================================================
// Any one change
// =====================================================================================================================

/// The account `y` with other lives.
pub open spec fn with_lives(y: Story, ls: Seq<Life>) -> Story {
    Story { ls, ..y }
}

/// The account `y` with other acts in life `j`.
pub open spec fn with_acts(y: Story, j: int, acts: Seq<Act>) -> Story {
    with_lives(y, y.ls.update(j, Life { acts, ..y.ls[j] }))
}

/// A run accounts for its history by one list of lives: any other is refused.
pub proof fn lemma_other_lives_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, ls: Seq<Life>)
    requires
        accounted_by(h, cfg, y),
        ls != y.ls,
    ensures
        !accounted_by(h, cfg, with_lives(y, ls)),
{
    reveal(accounted_by);
    if accounted_by(h, cfg, with_lives(y, ls)) {
        lemma_one_account(y.run, y.units, ls, y.ls);
    }
}

proof fn lemma_other_life_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int, l: Life)
    requires
        accounted_by(h, cfg, y),
        0 <= j < y.ls.len(),
        l != y.ls[j],
    ensures
        !accounted_by(h, cfg, with_lives(y, y.ls.update(j, l))),
{
    assert(y.ls.update(j, l)[j] == l);
    lemma_other_lives_rejects(h, cfg, y, y.ls.update(j, l));
}

/// An act of any kind dropped.
pub proof fn lemma_act_dropped_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int, i: int)
    requires
        accounted_by(h, cfg, y),
        0 <= j < y.ls.len(),
        0 <= i < y.ls[j].acts.len(),
    ensures
        !accounted_by(h, cfg, with_acts(y, j, y.ls[j].acts.remove(i))),
{
    assert(y.ls[j].acts.remove(i).len() != y.ls[j].acts.len());
    lemma_other_life_rejects(h, cfg, y, j, Life { acts: y.ls[j].acts.remove(i), ..y.ls[j] });
}

/// An act of any kind invented, anywhere; one that is there already, so doubled, too.
pub proof fn lemma_act_invented_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int, i: int, x: Act)
    requires
        accounted_by(h, cfg, y),
        0 <= j < y.ls.len(),
        0 <= i <= y.ls[j].acts.len(),
    ensures
        !accounted_by(h, cfg, with_acts(y, j, y.ls[j].acts.insert(i, x))),
{
    assert(y.ls[j].acts.insert(i, x).len() != y.ls[j].acts.len());
    lemma_other_life_rejects(h, cfg, y, j, Life { acts: y.ls[j].acts.insert(i, x), ..y.ls[j] });
}

/// An act of any kind changed.
pub proof fn lemma_act_changed_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int, i: int, x: Act)
    requires
        accounted_by(h, cfg, y),
        0 <= j < y.ls.len(),
        0 <= i < y.ls[j].acts.len(),
        x != y.ls[j].acts[i],
    ensures
        !accounted_by(h, cfg, with_acts(y, j, y.ls[j].acts.update(i, x))),
{
    assert(y.ls[j].acts.update(i, x)[i] == x);
    lemma_other_life_rejects(h, cfg, y, j, Life { acts: y.ls[j].acts.update(i, x), ..y.ls[j] });
}

/// An act moved: taken out at `i`, put back at `k`, where another act was.
pub proof fn lemma_act_moved_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int, i: int, k: int)
    requires
        accounted_by(h, cfg, y),
        0 <= j < y.ls.len(),
        0 <= i < y.ls[j].acts.len(),
        0 <= k < y.ls[j].acts.len(),
        y.ls[j].acts[i] != y.ls[j].acts[k],
    ensures
        !accounted_by(h, cfg, with_acts(y, j, y.ls[j].acts.remove(i).insert(k, y.ls[j].acts[i]))),
{
    let a = y.ls[j].acts.remove(i).insert(k, y.ls[j].acts[i]);
    assert(a[k] == y.ls[j].acts[i]);
    lemma_other_life_rejects(h, cfg, y, j, Life { acts: a, ..y.ls[j] });
}

/// A life dropped, or one of no connection put in.
pub proof fn lemma_life_count_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int, l: Life)
    requires
        accounted_by(h, cfg, y),
        0 <= j <= y.ls.len(),
    ensures
        !accounted_by(h, cfg, with_lives(y, y.ls.insert(j, l))),
        j < y.ls.len() ==> !accounted_by(h, cfg, with_lives(y, y.ls.remove(j))),
{
    assert(y.ls.insert(j, l).len() != y.ls.len());
    lemma_other_lives_rejects(h, cfg, y, y.ls.insert(j, l));
    if j < y.ls.len() {
        assert(y.ls.remove(j).len() != y.ls.len());
        lemma_other_lives_rejects(h, cfg, y, y.ls.remove(j));
    }
}

/// What a life wrote on stream `id`, dropped, invented or changed to `d`.
pub proof fn lemma_out_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int, id: u64, d: Seq<u8>)
    requires
        accounted_by(h, cfg, y),
        0 <= j < y.ls.len(),
    ensures
        y.ls[j].out.contains_key(id) ==> !accounted_by(h, cfg, with_lives(y, y.ls.update(j, Life { out: y.ls[j].out.remove(id), ..y.ls[j] }))),
        !(y.ls[j].out.contains_key(id) && y.ls[j].out[id] == d) ==> !accounted_by(
            h,
            cfg,
            with_lives(y, y.ls.update(j, Life { out: y.ls[j].out.insert(id, d), ..y.ls[j] })),
        ),
{
    let m = y.ls[j].out;
    if m.contains_key(id) {
        assert(!m.remove(id).contains_key(id));
        lemma_other_life_rejects(h, cfg, y, j, Life { out: m.remove(id), ..y.ls[j] });
    }
    if !(m.contains_key(id) && m[id] == d) {
        assert(m.insert(id, d).contains_key(id) && m.insert(id, d)[id] == d);
        lemma_other_life_rejects(h, cfg, y, j, Life { out: m.insert(id, d), ..y.ls[j] });
    }
}

/// Where a life's connection ID `n` was drawn, dropped, invented or changed to `x`.
pub proof fn lemma_ids_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int, n: u64, x: (int, int))
    requires
        accounted_by(h, cfg, y),
        0 <= j < y.ls.len(),
    ensures
        y.ls[j].ids.contains_key(n) ==> !accounted_by(h, cfg, with_lives(y, y.ls.update(j, Life { ids: y.ls[j].ids.remove(n), ..y.ls[j] }))),
        !(y.ls[j].ids.contains_key(n) && y.ls[j].ids[n] == x) ==> !accounted_by(
            h,
            cfg,
            with_lives(y, y.ls.update(j, Life { ids: y.ls[j].ids.insert(n, x), ..y.ls[j] })),
        ),
{
    let m = y.ls[j].ids;
    if m.contains_key(n) {
        assert(!m.remove(n).contains_key(n));
        lemma_other_life_rejects(h, cfg, y, j, Life { ids: m.remove(n), ..y.ls[j] });
    }
    if !(m.contains_key(n) && m[n] == x) {
        assert(m.insert(n, x).contains_key(n) && m.insert(n, x)[n] == x);
        lemma_other_life_rejects(h, cfg, y, j, Life { ids: m.insert(n, x), ..y.ls[j] });
    }
}

/// The address that the path challenge drawn at `k` is for, dropped, invented or changed to `to`.
pub proof fn lemma_chals_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int, k: (int, int), to: Addr)
    requires
        accounted_by(h, cfg, y),
        0 <= j < y.ls.len(),
    ensures
        y.ls[j].chals.contains_key(k) ==> !accounted_by(h, cfg, with_lives(y, y.ls.update(j, Life { chals: y.ls[j].chals.remove(k), ..y.ls[j] }))),
        !(y.ls[j].chals.contains_key(k) && y.ls[j].chals[k] == to) ==> !accounted_by(
            h,
            cfg,
            with_lives(y, y.ls.update(j, Life { chals: y.ls[j].chals.insert(k, to), ..y.ls[j] })),
        ),
{
    let m = y.ls[j].chals;
    if m.contains_key(k) {
        assert(!m.remove(k).contains_key(k));
        lemma_other_life_rejects(h, cfg, y, j, Life { chals: m.remove(k), ..y.ls[j] });
    }
    if !(m.contains_key(k) && m[k] == to) {
        assert(m.insert(k, to).contains_key(k) && m.insert(k, to)[k] == to);
        lemma_other_life_rejects(h, cfg, y, j, Life { chals: m.insert(k, to), ..y.ls[j] });
    }
}

// =====================================================================================================================
// What each kind of unit gives a life
// =====================================================================================================================

/// The lives at view `k` of the account's run.
pub open spec fn lives_by(y: Story, k: int) -> World {
    led_of(y.run, y.units, k).0
}

/// How many acts life `j` had done by view `k`.
pub open spec fn done_by(y: Story, k: int, j: int) -> int {
    lives_by(y, k).ls[j].acts.len() as int
}

/// The acts of `y`'s life `j` at `i`, if it has that many.
pub open spec fn act_at(y: Story, j: int, i: int) -> Option<Act> {
    if 0 <= j < y.ls.len() && 0 <= i < y.ls[j].acts.len() { Some(y.ls[j].acts[i]) } else { None }
}

/// The lives after what unit `k` did to the connections.
pub open spec fn moved_by(y: Story, k: int) -> World {
    moved_next(y.run[k], y.units[k], y.run[k + 1], lives_by(y, k))
}

/// The account up to unit `k`: well formed, and the lives after it go on.
proof fn lemma_upto_unit(h: Seq<Ev>, cfg: SpecConfig, y: Story, k: int)
    requires
        accounted_by(h, cfg, y),
        0 <= k < y.units.len(),
    ensures
        world_ok(y.run[k], lives_by(y, k)),
        grows(lives_by(y, k + 1).ls, y.ls),
{
    hide(server_ok_run);
    reveal(accounted_by);
    reveal(lives_are);
    let n = y.units.len() as int;
    assert(y.run.len() == n + 1) by { reveal(server_ok_run) }
    lemma_wrote_upto(h, cfg, y.run, y.units, k);
    assert(world_ok(y.run[k], lives_by(y, k))) by { reveal(led_at) }
    lemma_wrote_upto(h, cfg, y.run, y.units, k + 1);
    lemma_wrote_from(h, cfg, y.run, y.units, k + 1, n);
}

/// Unit `k` of an account: its lives after it are the step fn's, and the account's lives go on from them.
proof fn lemma_unit_of(h: Seq<Ev>, cfg: SpecConfig, y: Story, k: int)
    requires
        accounted_by(h, cfg, y),
        0 <= k < y.units.len(),
    ensures
        world_ok(y.run[k], lives_by(y, k)),
        lives_by(y, k + 1).who == moved_by(y, k).who,
        lives_by(y, k + 1).ls.len() == moved_by(y, k).ls.len(),
        // the unit's acts, then what HTTP/3 read and answered
        forall|j: int| 0 <= j < lives_by(y, k + 1).ls.len() ==> (#[trigger] lives_by(y, k + 1).ls[j]).acts.len() >= moved_by(y, k).ls[j].acts.len(),
        forall|j: int, i: int| #![trigger lives_by(y, k + 1).ls[j].acts[i]] 0 <= j < lives_by(y, k + 1).ls.len() && 0 <= i < moved_by(y, k).ls[j].acts.len()
            ==> lives_by(y, k + 1).ls[j].acts[i] == moved_by(y, k).ls[j].acts[i],
        grows(lives_by(y, k + 1).ls, y.ls),
{
    lemma_upto_unit(h, cfg, y, k);
    reveal(led_next);
    crate::h3_told::lemma_moved(y.run[k], y.units[k], y.run[k + 1], lives_by(y, k));
}

/// A clock read left out of a life that was not over, or put elsewhere than next.
pub proof fn lemma_tick_missing_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, k: int, j: int)
    requires
        0 <= k < y.units.len(),
        y.units[k] matches Unit::Observe { e } && e is Clock,
        0 <= j < lives_by(y, k).ls.len(),
        !over(lives_by(y, k).ls[j]),
        act_at(y, j, done_by(y, k, j)) != Some(Act::Tick { at: y.run[k].hist.len() as int }),
    ensures
        !accounted_by(h, cfg, y),
{
    if accounted_by(h, cfg, y) {
        lemma_unit_of(h, cfg, y, k);
        reveal(moved_next);
        let (m, n) = (lives_by(y, k + 1).ls[j].acts, done_by(y, k, j));
        assert(m[n] == Act::Tick { at: y.run[k].hist.len() as int });
        assert(life_grows(lives_by(y, k + 1).ls[j], y.ls[j]));
    }
}

/// A datagram that the connection of slot `c` sent left out of its life, or there with other packets or key generations, or elsewhere.
pub proof fn lemma_sent_missing_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, k: int, i: int)
    requires
        0 <= k < y.units.len(),
        y.units[k] is Transmit,
        0 <= i < y.run[k + 1].hist.len() - y.run[k].hist.len(),
        ({
            let c = y.units[k]->Transmit_slot;
            let j = lives_by(y, k).who[c];
            &&& lives_by(y, k).who.contains_key(c)
            &&& act_at(y, j, done_by(y, k, j) + i) != Some(
                Act::Sent {
                    at: y.run[k].hist.len() + i,
                    ps: y.run[k + 1].slots[c].q.h3s.conn.v_out_log()[y.run[k].slots[c].q.h3s.conn.v_out_log().len() + i].packets,
                    gens: crate::sealed::unit_gens(y.run[k], c, y.units[k]->Transmit_now, y.run[k + 1])[i],
                },
            )
        }),
    ensures
        !accounted_by(h, cfg, y),
{
    if accounted_by(h, cfg, y) {
        lemma_unit_of(h, cfg, y, k);
        reveal(moved_next);
        let c = y.units[k]->Transmit_slot;
        let j = lives_by(y, k).who[c];
        let xs = sent_acts(y.run[k].hist.len() as int, y.run[k].slots[c].q, y.run[k + 1].slots[c].q, y.run[k + 1].hist.len() - y.run[k].hist.len(), crate::sealed::unit_gens(y.run[k], c, y.units[k]->Transmit_now, y.run[k + 1]));
        assert(lives_by(y, k + 1).ls[j].acts[done_by(y, k, j) + i] == xs[i]);
        assert(life_grows(lives_by(y, k + 1).ls[j], y.ls[j]));
    }
}

/// The end of a connection left out of its life.
pub proof fn lemma_gone_missing_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, k: int, c: ConnId)
    requires
        0 <= k < y.units.len(),
        y.units[k] == (Unit::Slot { c }),
        !y.run[k + 1].slots.contains_key(c),
        lives_by(y, k).who.contains_key(c),
        act_at(y, lives_by(y, k).who[c], done_by(y, k, lives_by(y, k).who[c])) != Some(Act::Gone { at: y.run[k].hist.len() as int }),
    ensures
        !accounted_by(h, cfg, y),
{
    if accounted_by(h, cfg, y) {
        lemma_unit_of(h, cfg, y, k);
        reveal(moved_next);
        let j = lives_by(y, k).who[c];
        assert(lives_by(y, k + 1).ls[j].acts[done_by(y, k, j)] == (Act::Gone { at: y.run[k].hist.len() as int }));
        assert(life_grows(lives_by(y, k + 1).ls[j], y.ls[j]));
    }
}

/// How many entries of `log[n..k]` are acts.
proof fn lemma_count_rises(log: Seq<TlsCall>, n: int, k: int)
    requires
        0 <= n <= k <= log.len(),
    ensures
        count(log.take(n)) <= count(log.take(k)),
    decreases k,
{
    if n < k {
        lemma_count_rises(log, n, k - 1);
        assert(log.take(k).drop_last() =~= log.take(k - 1));
    }
}

/// `log_acts` has every entry kept, each at its place: a packet taken (`Opened`) or refused (`Refused`) and a call of TLS (`Tls`).
proof fn lemma_log_act(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat, x: int)
    requires
        0 <= n <= k <= log.len(),
    ensures
        log_acts(log, n, k, at, r, m).len() == count(log.take(k)) - count(log.take(n)),
        n <= x < k && kept(log[x]) ==> 0 <= count(log.take(x)) - count(log.take(n)) < log_acts(log, n, k, at, r, m).len()
            && log_acts(log, n, k, at, r, m)[count(log.take(x)) - count(log.take(n))] == act_of(log[x], at, r, seen_acts(log, n, log[x], m)),
    decreases k,
{
    if n < k {
        lemma_log_act(log, n, k - 1, at, r, m, x);
        lemma_count_rises(log, n, k - 1);
        assert(log.take(k).drop_last() =~= log.take(k - 1));
        assert(log.take(k).last() == log[k - 1]);
    }
}

/// Where a unit's datagram came in: the one just received, or the one the connection had kept.
pub open spec fn heard_ix(y: Story, k: int, c: ConnId) -> int {
    if y.units[k] is Datagram {
        y.run[k].hist.len() as int
    } else {
        stash_ix(y.run[k].hist, lives_by(y, k).owner, lives_by(y, k).who[c], y.run[k].slots[c])
    }
}

/// Unit `k` made the connection of slot `c`, that was there, take a datagram.
pub open spec fn hears(y: Story, k: int, c: ConnId) -> bool {
    match y.units[k] {
        Unit::Datagram { d, from, now, rnd } => route_spec(y.run[k].route, d) == SpecRoute::Existing(c) && y.run[k].slots.contains_key(c)
            && delivered(y.run[k], c, d, from, now, rnd, y.run[k + 1]),
        Unit::Pump { .. } => pumped(y.run[k], y.units[k], y.run[k + 1]).0 == c,
        _ => false,
    }
}

/// A packet that a connection took or refused, or a call of its TLS, `log[x]` of the log it left, left out of its life, or there with
/// another datagram, offset, generation, packet, error, bytes or draw, or elsewhere.
pub proof fn lemma_heard_missing_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, k: int, c: ConnId, x: int)
    requires
        0 <= k < y.units.len(),
        hears(y, k, c),
        lives_by(y, k).who.contains_key(c),
        y.run[k].slots[c].q.log.len() <= x < y.run[k + 1].slots[c].q.log.len(),
        kept(y.run[k + 1].slots[c].q.log[x]),
        ({
            let (log, n) = (y.run[k + 1].slots[c].q.log, y.run[k].slots[c].q.log.len() as int);
            let j = lives_by(y, k).who[c];
            act_at(y, j, done_by(y, k, j) + count(log.take(x)) - count(log.take(n))) != Some(
                act_of(log[x], heard_ix(y, k, c), draw_ix(y.run[k].hist), seen_acts(log, n, log[x], done_by(y, k, j) as nat)),
            )
        }),
    ensures
        !accounted_by(h, cfg, y),
{
    if accounted_by(h, cfg, y) {
        lemma_unit_of(h, cfg, y, k);
        reveal(moved_next);
        let (log, n) = (y.run[k + 1].slots[c].q.log, y.run[k].slots[c].q.log.len() as int);
        let (j, m) = (lives_by(y, k).who[c], done_by(y, k, lives_by(y, k).who[c]));
        let (at, r) = (heard_ix(y, k, c), draw_ix(y.run[k].hist));
        lemma_log_act(log, n, log.len() as int, at, r, m as nat, x);
        let i = count(log.take(x)) - count(log.take(n));
        let xs = log_acts(log, n, log.len() as int, at, r, m as nat);
        assert(moved_by(y, k).ls[j].acts == lives_by(y, k).ls[j].acts + xs);
        assert(lives_by(y, k + 1).ls[j].acts[m + i] == xs[i]);
        assert(life_grows(lives_by(y, k + 1).ls[j], y.ls[j]));
    }
}

/// The same of the datagram that made the connection: `log[0]` says only that it began, and each entry after it that is an act is one.
pub proof fn lemma_first_missing_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, k: int, x: int)
    requires
        0 <= k < y.units.len(),
        y.units[k] is Datagram,
        shell_route(y.run[k], y.units[k]->Datagram_d, y.units[k]->Datagram_from) is NewInitial,
        y.run[k + 1].slots != y.run[k].slots,
        ({
            let log = y.run[k + 1].slots[new_slot(y.run[k], y.run[k + 1])].q.log;
            &&& 1 <= x < log.len()
            &&& kept(log[x])
            &&& act_at(y, lives_by(y, k).ls.len() as int, count(log.take(x)) - count(log.take(1))) != Some(
                act_of(log[x], y.run[k].hist.len() as int, draw_ix(y.run[k].hist), seen_acts(log, 1, log[x], 0)),
            )
        }),
    ensures
        !accounted_by(h, cfg, y),
{
    if accounted_by(h, cfg, y) {
        lemma_unit_of(h, cfg, y, k);
        reveal(moved_next);
        let log = y.run[k + 1].slots[new_slot(y.run[k], y.run[k + 1])].q.log;
        let (j, n, r) = (lives_by(y, k).ls.len() as int, y.run[k].hist.len() as int, draw_ix(y.run[k].hist));
        lemma_log_act(log, 1, log.len() as int, n, r, 0, x);
        let xs = log_acts(log, 1, log.len() as int, n, r, 0);
        assert(moved_by(y, k).ls[j].acts == xs);
        let i = count(log.take(x)) - count(log.take(1));
        assert(lives_by(y, k + 1).ls[j].acts[i] == xs[i]);
        assert(life_grows(lives_by(y, k + 1).ls[j], y.ls[j]));
    }
}

/// Unit `b` of the run made the connection whose life is the `j`th.
pub open spec fn begins(y: Story, b: int, j: int) -> bool {
    &&& 0 <= b < y.units.len() && y.units[b] is Datagram && y.run[b + 1].slots != y.run[b].slots
    &&& lives_by(y, b).ls.len() == j
    &&& lives_by(y, b + 1).who.contains_key(new_slot(y.run[b], y.run[b + 1])) && lives_by(y, b + 1).who[new_slot(y.run[b], y.run[b + 1])] == j
}

#[verifier::spinoff_prover]
proof fn lemma_begins(h: Seq<Ev>, cfg: SpecConfig, y: Story, k: int, j: int) -> (b: int)
    requires
        accounted_by(h, cfg, y),
        0 <= k <= y.units.len(),
        0 <= j < lives_by(y, k).ls.len(),
    ensures
        b < k,
        begins(y, b, j),
    decreases k,
{
    if j < lives_by(y, k - 1).ls.len() && k > 0 {
        lemma_begins(h, cfg, y, k - 1, j)
    } else {
        lemma_unit_of(h, cfg, y, k - 1);
        reveal(moved_next);
        k - 1
    }
}

/// A life that no step of the run began: one of no connection.
pub proof fn lemma_no_connection_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int)
    requires
        0 <= j < y.ls.len(),
        forall|b: int| !#[trigger] begins(y, b, j),
    ensures
        !accounted_by(h, cfg, y),
{
    if accounted_by(h, cfg, y) {
        assert(y.ls == lives_by(y, y.units.len() as int).ls) by {
            reveal(accounted_by);
            reveal(lives_are);
        }
        let b = lemma_begins(h, cfg, y, y.units.len() as int, j);
        assert(begins(y, b, j));
    }
}

// =====================================================================================================================
// Recovery
// =====================================================================================================================

/// What the statement says of recovery, by itself (its other parts cost the lemma after it).
proof fn lemma_accounts_recovered(h: Seq<Ev>, cfg: SpecConfig, y: Story)
    requires
        accounted_by(h, cfg, y),
    ensures
        lives_are(y.run, y.units, y.ls) && recovered(y.run, y.units, h, y.ls),
{
    reveal(accounted_by);
}

/// An open connection whose own recovery history is not one of what its life sent: a packet in flight dropped, doubled or moved in
/// the history, or in the life. That another history would do does not help (`acts_rec` asked no more).
#[verifier::spinoff_prover]
pub proof fn lemma_own_history_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, c: ConnId, j: int)
    requires
        y.units.len() > 0,
        leader(lives_by(y, y.units.len() as int), j) == c,
        led(lives_by(y, y.units.len() as int), j),
        0 <= j < y.ls.len(),
        y.run[y.units.len() as int].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let s = y.run[y.units.len() as int].slots[c];
            !rec_told(h, y.ls[j].acts, s.q.h3s.conn.ld, s.addrs, y.ls[j].acts.len() as int)
        }),
    ensures
        !accounted_by(h, cfg, y),
{
    if accounted_by(h, cfg, y) {
        lemma_accounts_recovered(h, cfg, y);
        reveal(lives_are);
        reveal(recovered);
        reveal(recs_are);
        let n = y.units.len() as int;
        let x = recs_of(y.run, y.units, n)[j];
        assert(rec_told(h, y.ls[j].acts, x.r, x.addrs, x.n));
    }
}

} // verus!
