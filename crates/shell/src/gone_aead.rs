//! A connection whose sends show our close for the AEAD's limits (RFC 9001 §6.6) was closing with it from the unit that ended it on: the
//! close is the glue's own, made in that very call (`quictls` `lemma_one_aead`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closed_h3::{app_step, has_shut, lemma_app_step, lemma_down, lemma_slot_was, lemma_who_next, over_from};
use crate::closed_why::is_closing;
use crate::exact::*;
use crate::gone::*;
use crate::gone_app::{lemma_mute_after, lemma_quiet_after, lemma_shut_at};
use crate::gone_first::ended_first;
use crate::gone_kept::*;
use crate::gone_stop::lemma_still_shut;
use crate::h3_run::{lemma_conns_at, stepped, worlds_on};
use crate::home::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::shut::*;
use crate::theorem::*;
use crate::why_run::*;
use quic::codes::{AEAD_LIMIT_REACHED, APPLICATION_ERROR};
use quic::datagram::PathId;
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::qs_step::transmit_step;
use quictls::closing::lemma_close_kept;
use quic::route::ConnId;

verus! {

/// Closing for the AEAD's limits.
pub open spec fn aead_closing(c: quic::api_spec::conn_view::SpecConn) -> bool {
    c.v_phase_spec() is Closing && (c.v_close_spec() matches Some((app, x, _)) && !app && x == AEAD_LIMIT_REACHED)
}

/// We closed for them.
pub open spec fn closed_aead(h: Seq<Ev>, a: Seq<Act>) -> bool {
    closed_by_us(h, a) == Some((false, AEAD_LIMIT_REACHED))
}

/// The connection that sent such a close records it, and shows that it sent one.
proof fn lemma_recorded_aead(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer)
    requires
        shut_by(sents(a), q.v_conn_spec()),
        sents(a) == sent_log(q),
        closed_aead(h, a),
    ensures
        !(q.h3s.conn.v_phase_spec() is Open),
        q.h3s.conn.v_close_spec() matches Some((app, x, _)) && !app && x == AEAD_LIMIT_REACHED,
        has_shut(q),
{
    let (n, j, i) = crate::close_said::lemma_first_shut(h, a);
    let ps = a[n]->Sent_ps;
    lemma_sent_place(a, n);
    let z = sents(a.take(n)).len() as int;
    assert(recorded(ps, q.v_conn_spec())) by {
        reveal(shut_by);
        assert(recorded(sents(a)[z], q.v_conn_spec()));
    }
    assert(ps[j].frames[i] is ConnectionClose);
    assert(has_close(sents(a)[z]));
}

/// One `transmit` of a connection that had ended: it sends its first close while closing only.
proof fn lemma_one_back(a: SpecQuicServer, now: u64, b: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(a, now, b, r, out),
        !(a.h3s.conn.v_phase_spec() is Open),
    ensures
        !(b.h3s.conn.v_phase_spec() is Open),
        b.h3s.conn.v_close_spec() == a.h3s.conn.v_close_spec(),
        has_shut(b) ==> has_shut(a),
{
    lemma_close_kept(a, b);
    if has_shut(b) {
        let d = lemma_one_sent(a, now, b, r, out);
        lemma_unfold_v_out_log(b.h3s.conn);
        if is_closing(b) || r is Some && has_close(sent_log(b).last()) {
            if !is_closing(b) {
                let ps = sent_log(b).last();
                let (m, x) = choose|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && #[trigger] ps[m].frames[x] is ConnectionClose;
                let d = b.h3s.conn.v_out_log().last();
                assert(ps == d.packets);
                assert(d.packets[m].frames[x] is ConnectionClose);
                assert(!quic::conn::no_close(d));
            }
            quictls::qsg::aead_end::lemma_shut_sent(a, now, b, r, out);
        } else {
            let i = choose|i: int| 0 <= i < sent_log(b).len() && has_close(#[trigger] sent_log(b)[i]);
            assert(sent_log(a)[i] == sent_log(b)[i]);
        }
    }
}

proof fn lemma_chain_back(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, j: int)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        !(chain[0].h3s.conn.v_phase_spec() is Open),
        0 <= j <= paths.len(),
    ensures
        !(chain[j].h3s.conn.v_phase_spec() is Open),
        chain[j].h3s.conn.v_close_spec() == chain[0].h3s.conn.v_close_spec(),
        has_shut(chain[j]) ==> has_shut(chain[0]),
    decreases j,
{
    if j > 0 {
        let i = j - 1;
        lemma_chain_back(old, slot, now, new, chain, paths, i);
        let n0 = old.hist.len() as int;
        assert(sent_at(new.hist, n0, old.slots[slot], now, paths, chain, i));
        lemma_one_back(chain[i], now, chain[i + 1], Some(paths[i]), new.hist[n0 + i]->Sent_bytes);
    }
}

/// A transmit unit.
proof fn lemma_unit_back(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
        !(old.slots[slot].q.h3s.conn.v_phase_spec() is Open),
    ensures
        has_shut(new.slots[slot].q) ==> has_shut(old.slots[slot].q),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = paths.len() as int;
    lemma_chain_back(old, slot, now, new, chain, paths, k);
    assert(chain.last() == chain[k + 1]);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        lemma_one_back(chain[k], now, chain[k + 1], None, Seq::empty());
    }
}

/// A step of a connection that was not open keeps its close, and begins to send none.
#[verifier::spinoff_prover]
proof fn lemma_step_back(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        app_step(old, u, new, w, w2),
        w2.who.contains_key(c),
        new.slots.contains_key(c),
        old.slots.contains_key(c) && !conn_open(old.slots[c].q),
    ensures
        new.slots[c].q.h3s.conn.v_close_spec() == old.slots[c].q.h3s.conn.v_close_spec(),
        has_shut(new.slots[c].q) ==> has_shut(old.slots[c].q),
{
    reveal(app_step);
    lemma_conns_at(old, u, new, c);
    let (o, q) = (old.slots[c].q, new.slots[c].q);
    lemma_close_kept(o, q);
    if u is Transmit && u->Transmit_slot == c {
        reveal(stepped);
        lemma_slot_was(old, u, new, w, w2, c);
        lemma_unit_back(old, c, u->Transmit_now, new);
    } else {
        assert(sent_log(q) == sent_log(o)) by {
            if u is Transmit {
                reveal(stepped);
                assert(q == o);
            }
        }
        if has_shut(q) && !is_closing(q) {
            let i = choose|i: int| 0 <= i < sent_log(q).len() && has_close(#[trigger] sent_log(q)[i]);
            assert(has_close(sent_log(o)[i]));
        }
    }
}

/// ... of a run.
#[verifier::spinoff_prover]
proof fn lemma_view_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        !conn_open(run[k].slots[c].q),
    ensures
        run[k + 1].slots[c].q.h3s.conn.v_close_spec() == run[k].slots[c].q.h3s.conn.v_close_spec(),
        has_shut(run[k + 1].slots[c].q) ==> has_shut(run[k].slots[c].q),
{
    hide(server_ok_run);
    hide(unit_ok);
    hide(led_of);
    hide(has_shut);
    hide(conn_open);
    lemma_who_next(h, cfg, run, units, k, c);
    lemma_app_step(h, cfg, run, units, k);
    lemma_step_back(run[k], units[k], run[k + 1], led_of(run, units, k).0, acts_next(run[k], units[k], run[k + 1], led_of(run, units, k).0), c);
}

/// What the connection shows at view `i` of a close it has, it showed one view before, if it was not open then.
#[verifier::spinoff_prover]
proof fn lemma_shows_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < k < i <= units.len(),
        over_from(run, c, m, i),
        shows(run, c, i, k + 1),
    ensures
        shows(run, c, i, k),
{
    hide(server_ok_run);
    assert(run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c) && !conn_open(run[k].slots[c].q)) by {
        reveal(over_from);
    }
    reveal(shows);
    lemma_view_back(h, cfg, run, units, k, c);
}

/// View `k` shows the close that view `i` has.
#[verifier::opaque]
spec fn shows(run: Seq<SpecServer>, c: ConnId, i: int, k: int) -> bool {
    has_shut(run[k].slots[c].q) && run[k].slots[c].q.h3s.conn.v_close_spec() == run[i].slots[c].q.h3s.conn.v_close_spec()
}

/// ... and so as it left Open.
#[verifier::spinoff_prover]
proof fn lemma_back_to(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < i <= units.len(),
        over_from(run, c, m, i),
        shows(run, c, i, i),
    ensures
        shows(run, c, i, m + 1),
{
    hide(server_ok_run);
    let p = |k: int| shows(run, c, i, k);
    assert forall|k: int| m + 1 <= k < i && p(k + 1) implies #[trigger] p(k) by {
        lemma_shows_before(h, cfg, run, units, m, i, k, c);
    }
    lemma_down(p, m + 1, i);
}

/// The record at view `i` of the close that the life has sent.
#[verifier::spinoff_prover]
proof fn lemma_record_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        closed_aead(h, led_of(run, units, i).0.ls[j].acts),
    ensures
        run[i].slots[c].q.h3s.conn.v_close_spec() matches Some((app, x, _)) && !app && x == AEAD_LIMIT_REACHED,
        shows(run, c, i, i),
{
    hide(server_ok_run);
    hide(led_of);
    hide(has_shut);
    let a = led_of(run, units, i).0.ls[j].acts;
    lemma_shut_at(h, cfg, run, units, i, c);
    lemma_recorded_aead(h, a, run[i].slots[c].q);
    reveal(shows);
}

/// The slot from the unit that ended it on.
#[verifier::spinoff_prover]
proof fn lemma_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        ends_unit(run, m, i, c),
        i < units.len(),
    ensures
        0 <= m < i,
        over_from(run, c, m, i),
        !conn_open(run[m + 1].slots[c].q),
{
    hide(server_ok_run);
    assert forall|k: int| m < k <= i implies (#[trigger] run[k]).slots.contains_key(c) by {
        lemma_slot_between(h, cfg, run, units, m, i, k, c);
    }
    assert forall|k: int| m < k < i implies !conn_open((#[trigger] run[k]).slots[c].q) by {
        lemma_still_shut(h, cfg, run, units, m, i, k, c);
    }
    reveal(over_from);
    lemma_still_shut(h, cfg, run, units, m, i, m + 1, c);
}

/// A connection that was not open, that had sent no close and shows one later, was closing.
proof fn lemma_closing_at(run: Seq<SpecServer>, c: ConnId, i: int, k: int)
    requires
        shows(run, c, i, k),
        forall|z: int| 0 <= z < sent_log(run[k].slots[c].q).len() ==> !has_close(#[trigger] sent_log(run[k].slots[c].q)[z]),
        run[i].slots[c].q.h3s.conn.v_close_spec() matches Some((app, x, _)) && !app && x == AEAD_LIMIT_REACHED,
    ensures
        aead_closing(run[k].slots[c].q.h3s.conn),
{
    reveal(shows);
    let q = run[k].slots[c].q;
    if !is_closing(q) {
        let z = choose|z: int| 0 <= z < sent_log(q).len() && has_close(#[trigger] sent_log(q)[z]);
    }
}

proof fn lemma_bounds(run: Seq<SpecServer>, m: int, i: int, c: ConnId)
    requires
        ends_unit(run, m, i, c),
    ensures
        0 <= m < i,
        run[m].slots.contains_key(c) ==> run[m].slots[c].q.h3s.conn.v_phase_spec() is Open && crate::gone::stays(run, c, m, i),
{
}

/// The life before the unit that ended the connection.
#[verifier::spinoff_prover]
proof fn lemma_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
    ensures
        0 <= m < units.len(),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    hide(server_ok_run);
    hide(led_of);
    hide(ends_unit);
    lemma_bounds(run, m, i, c);
    crate::gone_told::lemma_who_back(h, cfg, run, units, m, i, c);
}

/// What the unit added: the life is the same, and nothing was sent.
#[verifier::spinoff_prover]
proof fn lemma_added(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int, y: Act, l: Life)
    requires
        ended_first(h, cfg, run, units, l, m, c, j, y),
    ensures
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        forall|t: int| led_of(run, units, m).0.ls[j].acts.len() <= t < led_of(run, units, m + 1).0.ls[j].acts.len() ==> !((#[trigger] led_of(run, units,
            m + 1).0.ls[j].acts[t]) is Sent),
{
    hide(led_of);
    lemma_quiet_after(h, cfg, run, units, l, m, c, j, y);
}

/// The close that the life has sent by view `i`, shown right after unit `m`.
#[verifier::spinoff_prover]
proof fn lemma_shown(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        i < units.len(),
        ends_unit(run, m, i, c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        closed_aead(h, led_of(run, units, i).0.ls[j].acts),
    ensures
        run[i].slots[c].q.h3s.conn.v_close_spec() matches Some((app, x, _)) && !app && x == AEAD_LIMIT_REACHED,
        shows(run, c, i, m + 1),
{
    hide(server_ok_run);
    hide(led_of);
    hide(closed_aead);
    hide(ends_unit);
    lemma_over(h, cfg, run, units, m, i, c);
    lemma_record_at(h, cfg, run, units, i, c, j);
    lemma_back_to(h, cfg, run, units, m, i, c);
}

/// Unit `m` ended connection `c` for the last packet that life `j` took, and the life sends a close for the AEAD's limits by view `i`.
#[verifier::spinoff_prover]
pub proof fn lemma_aead_ended(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, j: int, y: Act, l: Life)
    requires
        server_ok_run(h, cfg, run, units),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m).0.ls[j].acts.is_prefix_of(led_of(run, units, m + 1).0.ls[j].acts),
        ended_first(h, cfg, run, units, l, m, c, j, y),
        closed_aead(h, led_of(run, units, i).0.ls[j].acts),
    ensures
        aead_closing(run[m + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    hide(led_of);
    hide(closed_aead);
    lemma_shown(h, cfg, run, units, m, i, c, j);
    lemma_before(h, cfg, run, units, m, i, c, j);
    lemma_added(h, cfg, run, units, m, c, j, y, l);
    lemma_mute_after(h, cfg, run, units, m, c, j);
    lemma_closing_at(run, c, i, m + 1);
}

/// The slot is there from the unit that ended its connection on.
proof fn lemma_slot_between(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        ends_unit(run, m, i, c),
        i < units.len(),
        m < k <= i,
    ensures
        run[k].slots.contains_key(c),
{
    hide(server_ok_run);
    reveal(ends_unit);
}

} // verus!
