//! `excused.rs` over the run: at each datagram given to an open connection its premises hold (`turn_known`), so each packet that opens under
//! keys of the life is one of the life's acts of that unit, or it is `excused`, or the life is over with that datagram.
#![allow(unused_imports)]
use vstd::prelude::*;
use crate::woven::whole;
use crate::moved_over::over_moved;

use crate::amps::{amp_told, amps_told, lemma_amps_upto, slot_amp};
use crate::birthplace::*;
use crate::closing_frame::took;
use crate::credit::*;
use crate::dropped::{lemma_sound_fit, slot_fit, slot_sound, slots_sound};
#[cfg(verus_keep_ghost)]
use crate::echo_from::{echoes_by, lemma_by_at, only_from};
use crate::exact::*;
use crate::excused::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::*;
use crate::left::heard_on;
use crate::lives::*;
use crate::master::errors::first_scid;
use crate::master::*;
use crate::met_run::*;
use crate::opens_here::opens_under;
use crate::outs::*;
use crate::reason_ids::*;
use crate::record::sent_as;
use crate::slot_paths::*;
use crate::sourced::{from_source, lemma_sourced_upto, sourced};
#[cfg(verus_keep_ghost)]
use crate::gone_told::run_told;
use crate::theorem::*;
use crate::whys::*;
use crate::why_run::{all_led, first_rx, led_ok, lemma_led_known};
use crate::worn::{lemma_worn_upto, spared, spared_at};
use crate::wrote::*;
use quic::api::conn::conn_inv;
use quic::conn::no_room;
use quic::datagram::{PathId, SpecPlain};
use quic::path::MAX_PATHS;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::glue::TlsCall;
use quictls::api_spec::qs_acts::{got_places, odcid_of, scid_of};
use quictls::api_spec::qs_link::*;
use quictls::api_spec::qs_met::{past_limit, unmet};
use quictls::api_spec::qs_opens::*;
use quictls::api_spec::qs_step::receive_step;
use quictls::api_spec::qs_view::{qs_keys_discarded, SpecQuicServer};
use quictls::api_spec::qs_where::*;
use quictls::qsg::feds::rx_told;
use quictls::qsg::worn::kept_of;

verus! {

/// What the slot's connection says of its peer and itself is what its life's acts say.
pub proof fn lemma_slot_facts(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        slot_told(h, cfg, l, q),
        slot_fit(q),
        opens_ready(q),
        first_rx(q.log),
        ends_told(q),
        l.acts.len() > 0,
        l.acts[0] is Opened || l.acts[0] is Refused,
    ensures
        slot_facts(h, l, q),
{
    let c = q.h3s.conn;
    assert(quic::rfc_conn::conn_tied(c)) by {
        reveal(slot_fit);
    }
    assert(norm(raw(h, l.acts)) == norm(q.log) && l.odcid == odcid_of(q.log)) by {
        reveal(told_by);
    }
    assert(first_scid(l.acts) == scid_of(q.log)) by {
        reveal(first_rx);
        assert(kept(raw1(h, l.acts[0]))) by {
            reveal(told_by);
            reveal(acts_in);
        }
        crate::tls_judged::lemma_scid_first(h, l.acts, q.log);
    }
    assert(c.hs.ids@.client_scid == scid_of(q.log)) by {
        reveal(ends_told);
    }
    assert(c.hs.ids@.odcid == odcid_of(q.log)) by {
        reveal(opens_ready);
        reveal(rx_ready);
        reveal(taken_same);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_odcid_spec(c);
    }
    reveal(slot_facts);
}

/// The packets that the connection processed are those that the acts opened.
pub proof fn lemma_took_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        slot_told(h, cfg, l, q),
        pkts_told(q),
    ensures
        took(h, l.acts, q.h3s.conn.rx_log),
        rx_same_pkts(q),
        got_places(raw(h, l.acts)) == got_places(q.log),
{
    reveal(told_by);
    reveal(pkts_told);
    lemma_pkts_norm(raw(h, l.acts));
    lemma_pkts_norm(q.log);
    lemma_places_norm(raw(h, l.acts));
    lemma_places_norm(q.log);
}

/// What the logs are compared by keeps the places.
proof fn lemma_places_norm(x: Seq<TlsCall>)
    ensures
        got_places(norm(x)) == got_places(x),
    decreases x.len(),
{
    if x.len() > 0 {
        let (a, e) = (x.drop_last(), x.last());
        assert(a.push(e) =~= x);
        lemma_places_norm(a);
        lemma_norm_push(a, e);
        assert(a.push(e).drop_last() =~= a);
        assert(norm(a).push(plain(e, seen_in(a, e))).drop_last() =~= norm(a));
    }
}

/// The facts of one view of a slot and its life.
#[verifier::opaque]
pub open spec fn view_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot) -> bool {
    &&& slot_told(h, cfg, l, s.q) && led_ok(l, s.q) && sents(l.acts) == sent_log(s.q)
    &&& from_source(l)
    &&& l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused)
}

/// What else is known of the view before the datagram.
#[verifier::opaque]
pub open spec fn slot_ready(h: Seq<Ev>, l: Life, s: SpecSlot) -> bool {
    &&& slot_sound(s.q) && s.q.h3s.conn.v_phase_spec() is Open
    &&& slot_on_paths(s) && crate::slot_paths::addrs_apart(s.addrs)
    &&& forall|p: PathId| #[trigger] s.q.h3s.conn.paths.paths.ever(p) ==> s.addrs.contains_key(p)
    &&& echoes_by(h, l.acts, s.q.h3s.conn, s.addrs)
    &&& s.addrs.contains_key(0) && s.addrs[0] == ev_peer(h[born(l)])
    &&& kept_of(s.q)
}

#[verifier::spinoff_prover]
pub proof fn lemma_view_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
    ensures
        ({
            let w = led_of(run, units, k).0;
            &&& w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len()
            &&& view_known(h, cfg, w.ls[w.who[c]], run[k].slots[c])
        }),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_led_known(h, cfg, run, units, k);
    lemma_sourced_upto(h, cfg, run, units, k);
    crate::begun::lemma_sends_at(h, cfg, run, units, k);
    assert(s.slots.dom().contains(c));
    assert(w.who.dom().contains(c) && w.who.contains_key(c));
    let l = w.ls[w.who[c]];
    assert(slot_told(h, cfg, l, s.slots[c].q)) by {
        reveal(heard_ok);
        lemma_told_idle(s.hist, h, cfg.chains, l, l, s.slots[c].q.log);
    }
    assert(led_ok(l, s.slots[c].q)) by {
        reveal(all_led);
    }
    assert(from_source(l)) by {
        reveal(sourced);
    }
    assert(ticks_ok(s.hist, l));
    reveal(view_known);
}

proof fn lemma_shape(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        run.len() == units.len() + 1,
        run_ok(h, cfg, run, units),
{
}

/// What the inductions over the run say of the view.
#[verifier::opaque]
pub open spec fn run_said(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    amps_told(h, s, w) && homes(h, s, w) && spared_at(s, w) && slots_on_paths(s)
}

pub proof fn lemma_run_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        run_said(h, run[k], led_of(run, units, k).0),
{
    hide(server_ok_run);
    lemma_shape(h, cfg, run, units);
    lemma_amps_upto(h, cfg, run, units, k);
    lemma_homes(h, cfg, run, units, k);
    lemma_worn_upto(h, cfg, run, units, k);
    lemma_slots_on_paths(h, cfg, run, units, k);
    reveal(run_said);
}

proof fn lemma_amp_said(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId)
    requires
        amps_told(h, s, w),
        w.who.contains_key(c),
    ensures
        echoes_by(h, w.ls[w.who[c]].acts, s.slots[c].q.h3s.conn, s.slots[c].addrs),
        forall|p: PathId| #[trigger] s.slots[c].q.h3s.conn.paths.paths.ever(p) ==> s.slots[c].addrs.contains_key(p),
{
    reveal(amps_told);
    assert(slot_amp(h, s, w, c));
    reveal(amp_told);
}

proof fn lemma_kept_said(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId)
    requires
        spared_at(s, w),
        w.who.contains_key(c),
    ensures
        kept_of(s.slots[c].q),
{
    reveal(spared_at);
    assert(spared(w.ls[w.who[c]].acts, s.slots[c].q));
    reveal(spared);
}

pub proof fn lemma_slot_ready(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId)
    requires
        run_said(h, s, w),
        slots_sound(s),
        s.slots.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        w.who.contains_key(c),
    ensures
        slot_ready(h, w.ls[w.who[c]], s.slots[c]),
{
    reveal(run_said);
    lemma_amp_said(h, s, w, c);
    lemma_kept_said(h, s, w, c);
    assert(slot_sound(s.slots[c].q)) by {
        reveal(slots_sound);
    }
    assert(slot_on_paths(s.slots[c]) && crate::slot_paths::addrs_apart(s.slots[c].addrs)) by {
        reveal(slots_on_paths);
    }
    assert(home_at(h, s, w, c)) by {
        reveal(homes);
    }
    reveal(slot_ready);
}

/// One datagram: the premises of `excused.rs`.
#[verifier::spinoff_prover]
pub proof fn lemma_turn_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, s: SpecSlot, t: SpecSlot, from: Addr, path: PathId)
    requires
        view_known(h, cfg, l, s),
        view_known(h, cfg, m, t),
        slot_ready(h, l, s),
        l.acts.is_prefix_of(m.acts),
        l.tp == m.tp,
        sent_log(s.q) == sent_log(t.q),
        path_of(s, from, path, t),
        t.q.h3s.conn.v_phase_spec() is Open,
        only_from(h, m.acts, l.acts.len() as int, from),
    ensures
        turn_known(h, cfg, l, s.q, t.q, m.acts, path, from),
{
    let (q, n) = (s.q, t.q);
    reveal(view_known);
    reveal(slot_ready);
    assert(opens_ready(q)) by {
        reveal(slot_sound);
        lemma_opens_ready(q);
    }
    lemma_sound_fit(q);
    assert(stands(h, cfg, l, q)) by {
        reveal(stands);
    }
    lemma_slot_facts(h, cfg, l, q);
    lemma_took_told(h, cfg, l, q);
    lemma_took_told(h, cfg, m, n);
    assert(heard_on(h, q, n, l.acts, m.acts)) by {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(q.h3s.conn);
        reveal(heard_on);
    }
    assert(heads_from(l.tp, m.acts)) by {
        assert(m.acts.take(m.acts.len() as int) =~= m.acts);
        lemma_heads(m, m.acts, m.acts.len() as int);
    }
    lemma_room(s, path);
    lemma_by_at(h, l.acts, q.h3s.conn, s.addrs, path, from);
    if path != 0 {
        if s.addrs.contains_key(path) {
            assert(s.addrs[path] != s.addrs[0]);
        } else {
            assert(s.addrs[0] != from);
        }
    }
    reveal(turn_known);
}

// ---- one datagram --------------------------------------------------------------------------------------------------------

/// The packet at `off` of the datagram, which opens as `p` under generation `g` of the keys life `l` has after `a` (or is in error there, `bad`): it is
/// one of the life's acts up to `b`; or the life says why it is not (`excused`); or the life was over by then (`was_over`).
pub open spec fn packet_answered(h: Seq<Ev>, cfg: SpecConfig, l: Life, y: Life, a: Seq<Act>, e: nat, at: int, d: Seq<u8>, from: Addr, off: nat, p: SpecPlain, bad: bool) -> bool {
    ||| !bad && act_since(l, a.len(), e, at, p)
    ||| excused(h, cfg, l, a, l.acts.take(e as int), d, from, off, p, bad)
    ||| over_moved(h, cfg, l, y, e as int, at + 1)
}

/// So do the packets there, `there` and `front`.
proof fn lemma_there_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, a: Seq<Act>, d: Seq<u8>)
    requires
        l.odcid == z.odcid && l.tp == z.tp,
    ensures
        forall|x: nat, p: SpecPlain, bad: bool| #[trigger] there(h, cfg, l, a, d, x, p, bad) ==> there(h, cfg, z, a, d, x, p, bad),
        forall|x: nat, p: SpecPlain| #[trigger] front(h, cfg, l, a, d, x, p) ==> front(h, cfg, z, a, d, x, p),
{
    assert forall|x: nat, p: SpecPlain, bad: bool| #[trigger] there(h, cfg, l, a, d, x, p, bad) implies there(h, cfg, z, a, d, x, p, bad) by {
        let g = choose|g: nat| #[trigger] opens_under(h, cfg, l, a, d, x, g, p, bad);
        lemma_life_same(h, cfg, l, z, a, d, x, g, p, bad);
        assert(opens_under(h, cfg, z, a, d, x, g, p, bad));
    }
    assert forall|y: nat, p: SpecPlain| #[trigger] front(h, cfg, l, a, d, y, p) implies front(h, cfg, z, a, d, y, p) by {
        let x = choose|x: nat| x < y && #[trigger] there(h, cfg, l, a, d, x, p, false);
        assert(there(h, cfg, z, a, d, x, p, false));
    }
}

/// And what was turned away.
proof fn lemma_turned_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, from: Addr, off: nat, p: SpecPlain, x: int)
    requires
        turned_at(h, cfg, l, a, b, d, from, off, p, x),
        l.odcid == z.odcid && l.tp == z.tp,
    ensures
        turned_at(h, cfg, z, a, b, d, from, off, p, x),
{
    lemma_there_life(h, cfg, l, z, a, d);
    crate::sealed::lemma_tls_life(h, cfg, l, z, b.take(x));
    reveal(came_to);
}

/// `excused` reads of a life its first act, its ID and its parameters.
pub proof fn lemma_excused_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, b: Seq<Act>, d: Seq<u8>, from: Addr, off: nat, p: SpecPlain, bad: bool)
    requires
        excused(h, cfg, l, l.acts, b, d, from, off, p, bad),
        l.odcid == z.odcid && l.tp == z.tp,
        l.acts.len() > 0,
        l.acts.is_prefix_of(z.acts),
    ensures
        excused(h, cfg, z, l.acts, b, d, from, off, p, bad),
{
    lemma_there_life(h, cfg, l, z, l.acts, d);
    assert(l.acts[0] == z.acts[0]);
    let y = judged_after(d, off, bad);
    if crate::second_out::to_another(d, p.dcid) {
    } else if bad && before_error(h, cfg, l, l.acts, d, off) {
        let (x, q, b2) = choose|x: nat, q: SpecPlain, b2: bool| off < x && #[trigger] there(h, cfg, l, l.acts, d, x, q, b2) && (b2 || q.kind is OneRtt);
        assert(there(h, cfg, z, l.acts, d, x, q, b2));
    } else if exists|x: int| #[trigger] turned_at(h, cfg, l, l.acts, b, d, from, y, p, x) {
        let x = choose|x: int| #[trigger] turned_at(h, cfg, l, l.acts, b, d, from, y, p, x);
        lemma_turned_life(h, cfg, l, z, l.acts, b, d, from, y, p, x);
    }
}

/// The key limit was reached by this datagram: the connection is over.
#[verifier::spinoff_prover]
proof fn lemma_limit_unit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_step(old, u, new),
        gave_to(old, u, c),
        kept_of(old.slots[c].q),
        past_limit(old.slots[c].q, u->Datagram_d, u->Datagram_now),
    ensures
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (path, ev) = choose|path: PathId, ev: Seq<quic::h3s_event::AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    quictls::qsg::limit::lemma_limit_receive(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
}

/// What the run says of the datagram that unit `k` gave slot `c`.
#[verifier::opaque]
pub open spec fn turn_said(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: Life, z: Life, y: Life) -> bool {
    let (s, t) = (old.slots[c], new.slots[c]);
    &&& unit_step(old, u, new) && gave_to(old, u, c)
    &&& view_known(h, cfg, l, s) && view_known(h, cfg, m, t) && slot_ready(h, l, s)
    &&& life_grows(l, m) && life_grows(m, z)
    &&& sent_log(s.q) == sent_log(t.q)
    &&& only_from(h, m.acts, l.acts.len() as int, u->Datagram_from)
    &&& !(t.q.h3s.conn.v_phase_spec() is Open) ==> over_moved(h, cfg, z, y, m.acts.len() as int, old.hist.len() as int + 1)
}

#[verifier::spinoff_prover]
proof fn lemma_reason(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: Life, z: Life, y: Life, path: PathId, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        turn_said(h, cfg, old, u, new, c, l, m, z, y),
        u->Datagram_d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        path_of(old.slots[c], u->Datagram_from, path, new.slots[c]),
        unmet(old.slots[c].q, new.slots[c].q, u->Datagram_d, path, u->Datagram_now, off, p, bad),
        opens_under(h, cfg, l, l.acts, u->Datagram_d, off, g, p, bad),
    ensures
        over_moved(h, cfg, z, y, m.acts.len() as int, old.hist.len() as int + 1) || excused(h, cfg, z, l.acts, m.acts, u->Datagram_d, u->Datagram_from, off, p, bad),
{
    reveal(turn_said);
    let (s, t) = (old.slots[c], new.slots[c]);
    let (d, now, from) = (u->Datagram_d, u->Datagram_now, u->Datagram_from);
    if t.q.h3s.conn.v_phase_spec() is Open {
        assert(kept_of(s.q)) by {
            reveal(slot_ready);
        }
        if past_limit(s.q, d, now) {
            lemma_limit_unit(old, u, new, c);
        }
        lemma_turn_known(h, cfg, l, m, s, t, from, path);
        assert(opens_ready(s.q)) by {
            reveal(turn_known);
        }
        assert(qs_keys_discarded(s.q)) by {
            reveal(slot_ready);
            reveal(slot_sound);
        }
        lemma_why_unmet(s.q, t.q, d, path, now, off, p, bad);
        lemma_excused(h, cfg, l, s.q, t.q, m.acts, d, path, now, from, off, g, p, bad);
        assert(l.acts.len() > 0) by {
            reveal(view_known);
        }
        lemma_excused_life(h, cfg, l, z, m.acts, d, from, off, p, bad);
    }
}

/// A datagram given to a slot is one event of the history.
proof fn lemma_one_event(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        gave_to(old, u, c),
        slots_sound(old),
    ensures
        new.hist.len() == old.hist.len() + 1,
{
}

/// The acts that a datagram given to slot `c` added to its life opened packets of that datagram alone, and sent nothing.
#[verifier::spinoff_prover]
proof fn lemma_unit_from(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, c: ConnId)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        slots_sound(old),
        gave_to(old, u, c),
        0 <= r.0.who[c] < r.0.ls.len(),
        new.hist.is_prefix_of(h),
    ensures
        only_from(h, led_next(old, u, new, at, r).0.ls[r.0.who[c]].acts, r.0.ls[r.0.who[c]].acts.len() as int, u->Datagram_from),
{
    let j = r.0.who[c];
    let (n, dr) = (old.hist.len() as int, draw_ix(old.hist));
    let (l, m, z) = (r.0.ls[j], moved_next(old, u, new, r.0).ls[j], led_next(old, u, new, at, r).0.ls[j]);
    let (x, y) = (old.slots[c].q.log, new.slots[c].q.log);
    let xs = heard_more(l, x, y, n, dr);
    lemma_one_event(old, u, new, c);
    assert(h[n] == new.hist[n]);
    assert(ev_peer(h[n]) == u->Datagram_from);
    assert(m.acts == l.acts + xs && moved_next(old, u, new, r.0).ls.len() == r.0.ls.len()) by {
        assert(moved_next(old, u, new, r.0) == dgram_next(old, u, new, r.0)) by {
            reveal(moved_next);
        }
    }
    crate::h3_told::lemma_moved(old, u, new, r.0);
    assert(crate::h3_told::says(moved_next(old, u, new, r.0).ls, acts_next(old, u, new, r.0).ls));
    let y2 = acts_next(old, u, new, r.0).ls[j];
    assert(crate::h3_told::said_on(m, y2));
    assert(z.acts == y2.acts) by {
        reveal(led_next);
    }
    reveal(only_from);
    assert forall|i: int| l.acts.len() <= i < z.acts.len() implies !((#[trigger] z.acts[i]) is Sent) && (z.acts[i] is Opened ==> ev_peer(h[z.acts[i]->Opened_at]) == u->Datagram_from) by {
        if i < m.acts.len() {
            assert(z.acts[i] == m.acts[i]);
            assert(m.acts[i] == xs[i - l.acts.len()]);
            lemma_log_unsent(y, x.len() as int, y.len() as int, n, dr, l.acts.len());
            if xs[i - l.acts.len()] is Opened {
                crate::opened_from::lemma_act_log(y, x.len() as int, y.len() as int, n, dr, l.acts.len(), i - l.acts.len());
            }
        } else {
            assert(crate::h3_told::is_said(y2.acts[i]));
        }
    }
}

proof fn lemma_log_unsent(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        k <= log.len(),
    ensures
        forall|i: int| 0 <= i < log_acts(log, n, k, at, r, m).len() ==> !((#[trigger] log_acts(log, n, k, at, r, m)[i]) is Sent),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_unsent(log, n, k - 1, at, r, m);
    }
}

/// Unit `k`.
#[verifier::spinoff_prover]
pub proof fn lemma_turn_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        gave_to(run[k], units[k], c),
        slots_sound(run[k]),
        run[k].hist.is_prefix_of(h),
        run[k + 1].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        run[k + 1].cfg == cfg,
    ensures
        ({
            let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
            let j = w.who[c];
            &&& 0 <= j < ls.len()
            &&& turn_said(h, cfg, run[k], units[k], run[k + 1], c, w.ls[j], w2.ls[j], ls[j], whole(run, units, ls)[j])
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    crate::wrote::lemma_led_told(h, cfg, run, units, k);
    lemma_led_step(h, cfg, run, units, k);
    lemma_view_known(h, cfg, run, units, k, c);
    lemma_run_said(h, cfg, run, units, k);
    lemma_slot_ready(h, run[k], w, c);
    let j = w.who[c];
    assert(led_of(run, units, k + 1) == led_next(run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k)));
    lemma_unit_from(h, run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k), c);
    crate::answers::lemma_same_who(run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k), c);
    lemma_view_known(h, cfg, run, units, k + 1, c);
    crate::received::lemma_lives_then(h, cfg, run, units, ls, k + 1, j);
    if !(run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open) {
        crate::moved_over::lemma_over_moved(h, cfg, run, units, ls, k + 1, c, j);
        lemma_one_event(run[k], units[k], run[k + 1], c);
    }
    reveal(turn_said);
}

/// The packet of `packet_answered`, of the unit.
#[verifier::spinoff_prover]
proof fn lemma_packet_answered(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: Life, z: Life, y: Life, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        turn_said(h, cfg, old, u, new, c, l, m, z, y),
        u->Datagram_d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        packets_ok(h, cfg, old, u, new, c, z, l.acts.len(), m.acts.len()),
        opens_under(h, cfg, z, l.acts, u->Datagram_d, off, g, p, bad),
        tries_it_here(h, cfg, old.slots[c].q, z, l.acts, u->Datagram_d, off, g, p.kind),
    ensures
        packet_answered(h, cfg, z, y, l.acts, m.acts.len(), old.hist.len() as int, u->Datagram_d, u->Datagram_from, off, p, bad),
{
    assert(z.acts.take(l.acts.len() as int) =~= l.acts && z.acts.take(m.acts.len() as int) =~= m.acts && l.odcid == z.odcid && l.tp == z.tp) by {
        reveal(turn_said);
    }
    let (d, e) = (u->Datagram_d, m.acts.len());
    assert(act_or_why(old, u, new, c, z, l.acts.len(), e, off, p, bad)) by {
        reveal(packets_ok);
        assert(packet_ok(h, cfg, old, u, new, c, z, l.acts.len(), e, off, g, p, bad));
    }
    if bad || !act_since(z, l.acts.len(), e, old.hist.len() as int, p) {
        let path = choose|path: PathId| path_of(old.slots[c], u->Datagram_from, path, new.slots[c]) && #[trigger] unmet(old.slots[c].q, new.slots[c].q, d, path, u->Datagram_now, off, p, bad);
        lemma_life_same(h, cfg, l, z, l.acts, d, off, g, p, bad);
        lemma_reason(h, cfg, old, u, new, c, l, m, z, y, path, off, g, p, bad);
    }
}

// ---- the run -------------------------------------------------------------------------------------------------------------

/// Every packet of the datagram `d`, given to the connection `q` when its life `l` had done `m` acts, whose acts of that unit end at `e`.
#[verifier::opaque]
pub open spec fn datagram_answered(h: Seq<Ev>, cfg: SpecConfig, q: SpecQuicServer, l: Life, y: Life, m: nat, e: nat, at: int, d: Seq<u8>, from: Addr) -> bool {
    forall|off: nat, g: nat, p: SpecPlain, bad: bool| #[trigger] opens_under(h, cfg, l, l.acts.take(m as int), d, off, g, p, bad) && tries_it_here(h, cfg, q, l, l.acts.take(m as int), d, off, g, p.kind)
        ==> packet_answered(h, cfg, l, y, l.acts.take(m as int), e, at, d, from, off, p, bad)
}

/// Every datagram given to an open connection. What excuses a packet is said of the life's acts and the datagram alone: `met_run::packets_met` says
/// it of the connection's state.
#[verifier::opaque]
pub open spec fn packets_answered(run: Seq<SpecServer>, units: Seq<Unit>, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|k: int, c: ConnId| 0 <= k < units.len() && #[trigger] gave_to(run[k], units[k], c) ==> {
        let j = led_of(run, units, k).0.who[c];
        0 <= j < ls.len() && datagram_answered(
            h,
            cfg,
            run[k].slots[c].q,
            ls[j],
            whole(run, units, ls)[j],
            led_of(run, units, k).0.ls[j].acts.len(),
            led_of(run, units, k + 1).0.ls[j].acts.len(),
            run[k].hist.len() as int,
            units[k]->Datagram_d,
            units[k]->Datagram_from,
        )
    }
}

#[verifier::spinoff_prover]
proof fn lemma_datagram_answered(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: Life, z: Life, y: Life)
    requires
        turn_said(h, cfg, old, u, new, c, l, m, z, y),
        u->Datagram_d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        packets_ok(h, cfg, old, u, new, c, z, l.acts.len(), m.acts.len()),
    ensures
        datagram_answered(h, cfg, old.slots[c].q, z, y, l.acts.len(), m.acts.len(), old.hist.len() as int, u->Datagram_d, u->Datagram_from),
{
    let (d, q) = (u->Datagram_d, old.slots[c].q);
    assert(z.acts.take(l.acts.len() as int) =~= l.acts) by {
        reveal(turn_said);
    }
    assert forall|off: nat, g: nat, p: SpecPlain, bad: bool| #[trigger] opens_under(h, cfg, z, l.acts, d, off, g, p, bad) && tries_it_here(h, cfg, q, z, l.acts, d, off, g, p.kind)
        implies packet_answered(h, cfg, z, y, l.acts, m.acts.len(), old.hist.len() as int, d, u->Datagram_from, off, p, bad) by {
        lemma_packet_answered(h, cfg, old, u, new, c, l, m, z, y, off, g, p, bad);
    }
    reveal(datagram_answered);
}

#[verifier::spinoff_prover]
proof fn lemma_unit_answered(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        packets_met(run, units, h, cfg, ls),
        0 <= k < units.len(),
        gave_to(run[k], units[k], c),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            0 <= j < ls.len() && datagram_answered(
                h,
                cfg,
                run[k].slots[c].q,
                ls[j],
                whole(run, units, ls)[j],
                led_of(run, units, k).0.ls[j].acts.len(),
                led_of(run, units, k + 1).0.ls[j].acts.len(),
                run[k].hist.len() as int,
                units[k]->Datagram_d,
                units[k]->Datagram_from,
            )
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let j = w.who[c];
    lemma_given_unit(h, cfg, run, units, k, c);
    lemma_view_there(h, cfg, run, units, k + 1);
    lemma_turn_said(h, cfg, run, units, ls, k, c);
    assert(packets_ok(h, cfg, run[k], units[k], run[k + 1], c, ls[j], w.ls[j].acts.len(), w2.ls[j].acts.len())) by {
        reveal(packets_met);
    }
    lemma_datagram_answered(h, cfg, run[k], units[k], run[k + 1], c, w.ls[j], w2.ls[j], ls[j], whole(run, units, ls)[j]);
}

pub proof fn lemma_view_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
{
    lemma_shape(h, cfg, run, units);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
}

pub proof fn lemma_packets_answered(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        packets_met(run, units, h, cfg, ls),
    ensures
        packets_answered(run, units, h, cfg, ls),
{
    hide(server_ok_run);
    reveal(packets_answered);
    assert forall|k: int, c: ConnId| 0 <= k < units.len() && #[trigger] gave_to(run[k], units[k], c) implies ({
        let j = led_of(run, units, k).0.who[c];
        0 <= j < ls.len() && datagram_answered(
            h,
            cfg,
            run[k].slots[c].q,
            ls[j],
            whole(run, units, ls)[j],
            led_of(run, units, k).0.ls[j].acts.len(),
            led_of(run, units, k + 1).0.ls[j].acts.len(),
            run[k].hist.len() as int,
            units[k]->Datagram_d,
            units[k]->Datagram_from,
        )
    }) by {
        lemma_unit_answered(h, cfg, run, units, ls, k, c);
    }
}

} // verus!
