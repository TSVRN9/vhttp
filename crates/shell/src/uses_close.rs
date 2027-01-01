//! `Duty::Close` of an open connection, at any clock read: nothing its life took in has to end it (`timely`: a violation ends the connection in
//! the unit that takes it in), so no close is owed. Part of what `uses_rest::lives_asleep_rest` asked (rows owes-lift, moves-lift).
#![allow(unused_imports)]
use crate::strip::{starts, strip};
use vstd::prelude::*;

use crate::blind_rest::alike;
use crate::blind_timely::lemma_must_shut;
use crate::cut_run::{cut, lemma_cut, lemma_cut_lives};
use crate::exact::*;
use crate::outs::lives_told;
use crate::strip::same_lives;
use crate::master::*;
use crate::moves::*;
use crate::owed::known;
use crate::soon::lemma_view_at;
use crate::theorem::*;
use crate::resting::lemma_run_len;
use crate::timely::{lemma_open_at, no_end, tp_known};
use crate::turn_lives::leads;
use crate::wake::timer_of;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// The life that was `j` at view `i` grew into `ls[j]`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_grew_life(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= i <= units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
    ensures
        j < ls.len(),
        life_grows(led_of(run, units, i).0.ls[j], ls[j]),
{
    let len = units.len() as int;
    crate::named::lemma_later(h, cfg, run, units, i, len);
    let (a, b) = (led_of(run, units, i).0.ls, led_of(run, units, len).0.ls);
    assert(ls == b) by {
        reveal(lives_are);
    }
    assert(j < b.len() && life_grows(a[j], b[j])) by {
        reveal(crate::named::later);
        reveal(crate::master::grows);
    }
}

/// A life that wrote what `m` did the start of, where `m` wrote GOAWAYs.
proof fn lemma_wrote_start(l: Life, m: Life)
    requires
        life_grows(l, m),
        crate::parted::wrote_on(m, m),
    ensures
        crate::parted::wrote_on(l, m),
{
    if l.out.contains_key(3) {
        assert(m.out.contains_key(3) && l.out[3].is_prefix_of(m.out[3]));
        let g = choose|g: Seq<u64>| #[trigger] crate::parted::wrote_these(m, g);
        assert(crate::parted::wrote_these(m, g));
    }
}

/// `lemma_grew_life`, and what it wrote on our control stream.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_grew(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= i <= units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
    ensures
        ({
            let l = led_of(run, units, i).0.ls[j];
            &&& j < ls.len()
            &&& l.acts.is_prefix_of(ls[j].acts) && l.tp == ls[j].tp && l.odcid == ls[j].odcid
            &&& crate::parted::wrote_on(l, ls[j])
        }),
{
    lemma_grew_life(h, cfg, run, units, ls, i, j);
    crate::parted::lemma_lift_goaways(h, cfg, run, units, ls, j);
    lemma_wrote_start(led_of(run, units, i).0.ls[j], ls[j]);
}

pub(crate) proof fn lemma_ok_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        run_ok(h, cfg, run, units),
{
    reveal(server_ok_run);
}

/// The run cut at view `i` is a server's run to the history of that view, with the same lives there.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_cut_here(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        run.len() == units.len() + 1,
    ensures
        server_ok_run(run[i].hist, cfg, cut(run, units, i).0, cut(run, units, i).1),
        run_ok(run[i].hist, cfg, cut(run, units, i).0, cut(run, units, i).1),
        led_of(cut(run, units, i).0, cut(run, units, i).1, i) == led_of(run, units, i),
        cut(run, units, i).0[i] == run[i],
        cut(run, units, i).1.len() == i,
{
    lemma_cut(h, cfg, run, units, i);
    lemma_cut_lives(run, units, i, i);
    lemma_ok_run(run[i].hist, cfg, cut(run, units, i).0, cut(run, units, i).1);
}

/// What the open connection of view `i`, led by the life `l`, has: nothing that must end it by the history of that view, and a first
/// datagram.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_no_end_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        run.len() == units.len() + 1,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let l = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]];
            &&& no_end(run[i].hist, cfg, l, l.acts)
            &&& l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused)
        }),
{
    lemma_cut_here(h, cfg, run, units, i);
    let (r2, u2) = cut(run, units, i);
    assert(run[i].slots[c].q.v_conn_spec() == run[i].slots[c].q.h3s.conn);
    lemma_open_at(run[i].hist, cfg, r2, u2, i, c);
}

/// The history of a view names the parameters of a life that had its first datagram by then.
#[verifier::spinoff_prover]
proof fn lemma_first_named(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, m: Life, l: Life)
    requires
        crate::came::all_came(h, cfg, m),
        g.is_prefix_of(h),
        l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused),
        l.acts.is_prefix_of(m.acts),
        l.tp == m.tp,
        crate::heard::acts_in(g, l.acts),
    ensures
        tp_known(g, cfg, l.tp),
{
    reveal(crate::came::all_came);
    reveal(crate::heard::acts_in);
    assert(m.acts[0] == l.acts[0]);
    assert(crate::came::came(h, cfg, m, m.acts.take(0), m.acts[0]));
    let x = l.acts[0];
    let at = if x is Opened { x->Opened_at } else { x->Refused_at };
    assert(crate::tp_ids::ids_told(h, cfg, m.tp, m.odcid, at));
    assert(0 <= at < g.len()) by {
        assert(l.acts[0] == x);
        assert(crate::heard::since_ok(g, l.acts, 0, at, if x is Opened { x->Opened_seen } else { x->Refused_seen }));
    }
    crate::tp_ids::lemma_ids_on(h, g, cfg, m.tp, m.odcid, at);
}

/// Every life came as `act_ok` has it.
pub(crate) proof fn lemma_all_came(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int)
    requires
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        crate::came::all_came(h, cfg, ls[j]),
{
}

/// A life that is `z` but for its acts, by which something must end it, is not one whose own acts, those but for loss recovery's, leave it open.
#[verifier::spinoff_prover]
proof fn lemma_no_close(g: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, a: Seq<Act>, until: Option<u64>, pk: PacketKind)
    requires
        no_end(g, cfg, l, l.acts),
        tp_known(g, cfg, l.tp),
        exists|m: Life| #[trigger] crate::parted::wrote_on(l, m) && m.out == z.out,
        l.tp == z.tp && l.odcid == z.odcid,
        strip(a) == strip(l.acts),
        starts(a) && starts(l.acts),
    ensures
        !owes(g, cfg, z, a, until, Duty::Close(pk)),
{
    let y = Life { acts: l.acts, ..z };
    if must_close(g, cfg, z, a) {
        assert(alike(z, y, a, l.acts));
        lemma_must_shut(g, cfg, z, y, a, l.acts);
        reveal(no_end);
        let m = choose|m: Life| #[trigger] crate::parted::wrote_on(l, m) && m.out == z.out;
        if l.out.contains_key(3) {
            let g2 = choose|g2: Seq<u64>| #[trigger] crate::parted::wrote_these(m, g2);
            assert(crate::parted::wrote_these(y, g2));
        }
        assert(crate::parted::wrote_on(l, y));
    }
    lemma_not_owed(g, cfg, z, a, until, pk);
}

/// Nothing closes what need not close.
#[verifier::spinoff_prover]
proof fn lemma_not_owed(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, pk: PacketKind)
    requires
        !must_close(g, cfg, l, a),
    ensures
        !owes(g, cfg, l, a, until, Duty::Close(pk)),
{
}

/// Life `j` of view `i`, which leads the open connection of slot `c`: nothing that must end it by the history of that view, a first datagram,
/// and it grew into `ls[j]`.
#[verifier::spinoff_prover]
proof fn lemma_open_grown(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, j: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        run.len() == units.len() + 1,
        0 <= i < units.len(),
        leads(run, units, i, c, j),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        0 <= j < ls.len(),
        ({
            let l = led_of(run, units, i).0.ls[j];
            &&& no_end(run[i].hist, cfg, l, l.acts)
            &&& l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused)
            &&& l.acts.is_prefix_of(ls[j].acts) && l.tp == ls[j].tp && l.odcid == ls[j].odcid
            &&& crate::parted::wrote_on(l, ls[j])
        }),
{
    lemma_grew(h, cfg, run, units, ls, i, j);
    lemma_no_end_at(h, cfg, run, units, i, c);
}

/// The history `g` names the parameters of a life whose first datagram it has, and which grew into `ls[j]`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_named_in(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, l: Life)
    requires
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
        g.is_prefix_of(h),
        l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused),
        l.acts.is_prefix_of(ls[j].acts),
        l.tp == ls[j].tp,
        crate::heard::acts_in(g, l.acts),
    ensures
        tp_known(g, cfg, l.tp),
{
    lemma_all_came(h, cfg, ls, j);
    lemma_first_named(h, g, cfg, ls[j], l);
}

/// What the run has of the life that leads the open connection of view `i`, at the history `g` of that view.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_open_facts(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, j: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        run.len() == units.len() + 1,
        0 <= i < units.len(),
        g == run[i].hist,
        g.is_prefix_of(h),
        leads(run, units, i, c, j),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        crate::heard::acts_in(g, led_of(run, units, i).0.ls[j].acts),
    ensures
        0 <= j < ls.len(),
        ({
            let l = led_of(run, units, i).0.ls[j];
            &&& no_end(g, cfg, l, l.acts)
            &&& tp_known(g, cfg, l.tp)
            &&& crate::parted::wrote_on(l, ls[j])
            &&& l.tp == ls[j].tp && l.odcid == ls[j].odcid
        }),
{
    let l = led_of(run, units, i).0.ls[j];
    lemma_open_grown(h, cfg, run, units, ls, i, j, c);
    lemma_named_in(h, g, cfg, ls, j, l);
}

/// The open connection of slot `c`, at a clock read: its life owes no close.
#[verifier::spinoff_prover]
pub proof fn lemma_open_no_close(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, pk: PacketKind)
    requires
        told_ok(t, h, cfg, ls, ms),
        lives_told(h, cfg, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), Duty::Close(pk)),
{
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let l = led_of(run, units, i).0.ls[j];
    let z = ms[j];
    let g = h.take(n);
    lemma_view_parts(t, h, cfg, ls, ms, j, c, k);
    lemma_open_facts(h, g, cfg, run, units, ls, i, j, c);
    assert(ls[j].out == z.out && ls[j].tp == z.tp && ls[j].odcid == z.odcid) by {
        reveal(same_lives);
        reveal(crate::strip::same_life);
    }
    assert(crate::parted::wrote_on(l, ls[j]));
    lemma_no_close(g, cfg, l, z, until_tick(z, n)->0, timer_of(t.r.views[k], c), pk);
    reveal(owing);
}

/// What the lemma needs of the view besides what `lemma_view_at` says.
#[verifier::spinoff_prover]
proof fn lemma_view_parts(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        server_ok_run(h, cfg, t.run, t.units),
        run_ok(h, cfg, t.run, t.units),
        lives_are(t.run, t.units, ls),
        same_lives(ls, ms),
        t.run.len() == t.units.len() + 1,
        0 <= t.at[k] < t.units.len(),
        t.run[t.at[k]] == t.r.views[k],
        0 <= j < ms.len(),
        until_tick(ms[j], pos(t.r, k)) matches Some(a) && strip(a) == strip(led_of(t.run, t.units, t.at[k]).0.ls[j].acts) && starts(a) && starts(
            led_of(t.run, t.units, t.at[k]).0.ls[j].acts,
        ),
        h.take(pos(t.r, k)).is_prefix_of(h),
        h.take(pos(t.r, k)) == t.run[t.at[k]].hist,
        led_of(t.run, t.units, t.at[k]).0.who.contains_key(c) && led_of(t.run, t.units, t.at[k]).0.who[c] == j,
        0 <= j < led_of(t.run, t.units, t.at[k]).0.ls.len(),
        crate::heard::acts_in(h.take(pos(t.r, k)), led_of(t.run, t.units, t.at[k]).0.ls[j].acts),
{
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let v = t.r.views[k];
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    let l = led_of(run, units, i).0.ls[j];
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls) && same_lives(ls, ms)) by {
        reveal(told_ok);
    }
    let g = h.take(n);
    assert(crate::heard::acts_in(g, l.acts)) by {
        assert(crate::heard_step::slot_told(g, cfg, l, v.slots[c].q)) by {
            reveal(known);
        }
        reveal(crate::heard::told_by);
    }
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_run_len(h, cfg, run, units);
    crate::timely::lemma_view_logs(h, cfg, run, units, i);
}

} // verus!
