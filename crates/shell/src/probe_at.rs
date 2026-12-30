//! At every view, each space that recovery owes a probe of waits for it by the life's whole acts (`master::unprobed`); so whatever a
//! transmit gives up to make room for a probe (RFC 9002 §6.2.4), a probe is owed there.
use vstd::prelude::*;

use crate::acked_run::lemma_acks_count;
use crate::exact::*;
use crate::fated::*;
use crate::heard::*;
use crate::h3_told::*;
use crate::came::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::outs::*;
use crate::wrote::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_log::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::home_tally::{lemma_spaces, lemma_tally_upto, spaces_told, tally_at, tally_slot};
use crate::late::given_too;
use crate::probe_owed::*;
use crate::home_rtt::*;
use crate::outs::sent_acts;
use crate::decided::{agrees, all_judged, sent_by};
use crate::judged_run::*;
use crate::master::*;
use crate::recs::*;
use crate::ruling::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_above::lemma_sent_above;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::{acks, lemma_nameds_on, nameds};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_gone::gone_told;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, lemma_grew_trans, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
use quic::datagram::{PathId, SpecOutPacket, SpecPlain};
use quic::codes::KEY_UPDATE_ERROR;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, got_from, got_ok, may_follow, may_take};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::{born_by, log_by};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, lemma_answered_at, ran_ok, tls_fold};
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::*;
use quictls::glue::TlsCall;

#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at;
use quic::route::{CidUpdate, ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::stashed;
use quic::h3s_event::AppEvent;
use quic::h3_server_api::SendError;
use quic::api_spec::conn_view::SpecConn;

#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_on::conn_on;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::paired;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_quiet;
#[cfg(verus_keep_ghost)]
use quictls::qsg::recs::rec_on;
use crate::home_fired::lemma_heard_ran;
use crate::home_tally::lemma_born_ran;
use crate::settling::tame;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::unfired;
#[cfg(verus_keep_ghost)]
use crate::pathed::{on_road, pathed, road};

verus! {

/// At a view.
#[verifier::opaque]
pub open spec fn owes_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open ==> owes_told(
        h,
        cfg,
        ls[w.who[c]],
        fs[w.who[c]],
        s.slots[c].q.h3s.conn.ld.now_state(),
    )
}

/// The unit's acts are the datagrams it sent.
pub proof fn lemma_acts_sent(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        world_ok(old, w),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len(),
        u is Transmit && u->Transmit_slot == c,
    ensures
        w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int) == sent_acts(
            old.hist.len() as int,
            old.slots[c].q,
            new.slots[c].q,
            new.hist.len() - old.hist.len(),
            crate::sealed::unit_gens(old, c, u->Transmit_now, new),
        ),
{
    reveal(acts_next);
    reveal(moved_next);
    let a = w.ls[w.who[c]].acts;
    let xs = sent_acts(
        old.hist.len() as int,
        old.slots[c].q,
        new.slots[c].q,
        new.hist.len() - old.hist.len(),
        crate::sealed::unit_gens(old, c, u->Transmit_now, new),
    );
    assert((a + xs).skip(a.len() as int) =~= xs);
    let v = acts_next(old, u, new, w);
    assert(0 <= w.who[c] < v.ls.len());
    assert(v.ls[w.who[c]].acts == a + xs);
    assert(w2.ls[w.who[c]].acts == v.ls[w.who[c]].acts);
}

/// A unit that sends nothing for the slot gives no packet of its up.
#[verifier::spinoff_prover]
proof fn lemma_none_evicted(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> old.slots[c].q.h3s.conn.rs is Some,
        !(u matches Unit::Transmit { slot, .. } && slot == c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        forall|v: int| old.slots[c].q.h3s.conn.ld.steps.len() <= v < new.slots[c].q.h3s.conn.ld.steps.len() ==> !((
        #[trigger] new.slots[c].q.h3s.conn.ld.steps[v]).act is Evicted),
{
    lemma_slot_on(old, u, new, c);
    reveal(conn_on);
    reveal(ld_quiet);
}

/// What a unit in which the slot does not hear gives up makes room for a probe.
#[verifier::spinoff_prover]
pub proof fn lemma_made_unit(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>,
    c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        tally_at(h, cfg, ls, old, w, fs),
        owes_at(h, cfg, ls, old, w, fs),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        ls[w.who[c]].tp == w.ls[w.who[c]].tp,
        !hears(old, u, new, c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        made_for(
            h,
            cfg,
            ls[w.who[c]],
            new.slots[c].q.h3s.conn.ld,
            new.slots[c].addrs,
            u is Transmit,
            old.slots[c].q.h3s.conn.ld.steps.len() as int,
            fs[w.who[c]],
            w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int),
        ),
{
    let (j, l) = (w.who[c], ls[w.who[c]]);
    let (e, r, m) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = e.steps.len() as int;
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    assert(rec_at(old.slots[c].q.h3s.conn, old.last_now)) by {
        reveal(conn_rec);
    }
    assert(0 <= o <= r.steps.len() && r.at(o) == e.now_state()) by {
        reveal(LdRun::grew);
    }
    if u is Transmit && u->Transmit_slot == c {
        let now = u->Transmit_now;
        assert(sent_ok(old, c, now, new) && now == old.last_now);
        let gs = crate::sealed::unit_gens(old, c, now, new);
        lemma_acts_sent(old, u, new, w, w2, c);
        lemma_spaced_unit(h, old, c, now, new, gs);
        lemma_open_starts(h, old, u, new, w, w2, fs, c);
        lemma_whole_flights(h, w.ls, fs, j);
        lemma_owes_before(h, cfg, ls, old, w, fs, c);
        lemma_unit_quiet(old, u, new, c);
        lemma_more_quiet(old, u, new, w, w2, c);
        assert(unfired(r, o)) by {
            lemma_tx_unfired(old, u, new, c);
        }
        lemma_made_sent(h, cfg, l, r, m, e, b, xs, m);
    } else {
        lemma_none_evicted(old, u, new, c);
        lemma_made_none(h, cfg, l, r, m, u is Transmit, o, b, xs);
    }
}

/// No PTO fires in a transmit.
proof fn lemma_tx_unfired(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Transmit && u->Transmit_slot == c,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        unfired(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int),
{
    crate::home_unit::lemma_sent_unfired(old, c, u->Transmit_now, new);
}

/// What the view before a unit has of the slot.
#[verifier::spinoff_prover]
pub proof fn lemma_owes_before(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        tally_at(h, cfg, ls, s, w, fs),
        owes_at(h, cfg, ls, s, w, fs),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ls[w.who[c]].tp == w.ls[w.who[c]].tp,
    ensures
        fs[w.who[c]].len() > 0,
        given_too(h, cfg, ls[w.who[c]], fs[w.who[c]], s.slots[c].q.h3s.conn.ld.now_state()),
        owes_told(h, cfg, ls[w.who[c]], fs[w.who[c]], s.slots[c].q.h3s.conn.ld.now_state()),
{
    lemma_tally_use(h, cfg, ls, s, w, fs, c);
    assert(gone_told(s.slots[c].q) && !given_up(s.slots[c].q.h3s.conn.ld.now_state(), PacketKind::OneRtt)) by {
        reveal(tally_at);
        reveal(tally_slot);
    }
    lemma_spaces(h, cfg, ls[w.who[c]], s, w, fs, c);
    reveal(owes_at);
}

/// One unit, of a slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_owes_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        tally_at(h, cfg, ls, old, w, fs),
        owes_at(h, cfg, ls, old, w, fs),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        ls[w.who[c]].tp == w.ls[w.who[c]].tp,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        owes_told(h, cfg, ls[w2.who[c]], whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.slots[c].q.h3s.conn.ld.now_state()),
{
    let (j, l) = (w.who[c], ls[w.who[c]]);
    let (e, r, m) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = e.steps.len() as int;
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    assert(old.slots[c].q.h3s.conn.rs is Some) by {
        reveal(conn_rec);
    }
    assert(r.at(o) == e.now_state()) by {
        reveal(LdRun::grew);
    }
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    lemma_owes_before(h, cfg, ls, old, w, fs, c);
    if hears(old, u, new, c) {
        lemma_heard_ran(old, u, new, c);
        lemma_owes_woven(h, cfg, l, r, m, u is Transmit, o, b, xs, m, false);
    } else {
        lemma_more_quiet(old, u, new, w, w2, c);
        if u is Observe && u->e is Clock {
            assert(unfired(r, o)) by {
                reveal(unfired);
                assert(new.slots == old.slots);
            }
            lemma_owes_woven(h, cfg, l, r, m, u is Transmit, o, b, xs, m, false);
        } else {
            lemma_owes_woven(h, cfg, l, r, m, u is Transmit, o, b, xs, m, true);
        }
    }
    if on_road(old, new, c) {
        crate::pathed_probe::lemma_pathed_owes(new.hist, h, cfg, l, woven(r, m, u is Transmit, o, b, xs), b.len() as int, road(old, c), road(new, c), r.now_state());
        crate::pathed_probe::lemma_strayed_owes(h, cfg, l, old, u, new, c, pathed(new.hist, woven(r, m, u is Transmit, o, b, xs), b.len() as int, road(old, c), road(new, c)), r.now_state());
    }
}

/// One that the datagram made: no PTO has expired.
#[verifier::spinoff_prover]
proof fn lemma_owes_born(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        !w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        owes_told(h, cfg, l, whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.slots[c].q.h3s.conn.ld.now_state()),
{
    let j = w2.who[c];
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let (b, xs) = (Seq::<Act>::empty(), w2.ls[j].acts.skip(0));
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    assert(!old.slots.contains_key(c) && j >= w.ls.len()) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
        assert(!old.slots.dom().contains(c));
    }
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    let o = lemma_born_ran(h, old, u, new, w, w2, c);
    assert(unfired(r, 0)) by {
        reveal(paired);
        reveal(unfired);
    }
    assert(owes_told(h, cfg, l, b, r.at(0))) by {
        reveal(owes_told);
        assert forall|k: PacketKind| quic::api_spec::ld_owed::probe_due(r.at(0), k) implies #[trigger] unprobed(h, cfg, l, b, k) by {
            quic::api_spec::ld_owed::lemma_owes_none(r.first, k);
        }
    }
    lemma_owes_woven(h, cfg, l, r, m, u is Transmit, 0, b, xs, m, false);
}

#[verifier::spinoff_prover]
pub proof fn lemma_owes_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
    ensures
        owes_at(h, cfg, ls, run[k], led_of(run, units, k).0, whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(owes_at);
    } else {
        let i = k - 1;
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        lemma_led_step(h, cfg, run, units, i);
        assert forall|j: int| 0 <= j < w.ls.len() implies (#[trigger] w.ls[j]).tp == ls[j].tp by {
            assert(life_grows(w.ls[j], w2.ls[j]));
        }
        lemma_owes_upto(h, cfg, ls, run, units, i);
        lemma_tally_upto(h, cfg, ls, run, units, i);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_cfg_upto(h, cfg, run, units, i);
        lemma_seen_at(h, cfg, run, units, i);
        let (old, u, new) = (run[i], units[i], run[k]);
        let (fs, gs) = (whole_of(run, units, i), whole_of(run, units, k));
        assert(acts_as(w2, acts_next(old, u, new, w))) by {
            reveal(led_next);
        }
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies owes_told(
            h,
            cfg,
            ls[w2.who[c]],
            gs[w2.who[c]],
            new.slots[c].q.h3s.conn.ld.now_state(),
        ) by {
            if w.who.contains_key(c) {
                lemma_same_who(h, old, u, new, w, w2, c);
                lemma_owes_on(h, cfg, ls, old, u, new, w, w2, fs, c);
            } else {
                lemma_owes_born(h, cfg, ls[w2.who[c]], old, u, new, w, w2, fs, c);
            }
        }
        reveal(owes_at);
    }
}

} // verus!
