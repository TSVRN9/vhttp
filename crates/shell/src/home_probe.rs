//! Probes owed, over a run (`lemma_home_probe`; RFC 9002 §6.2.4): at every view, a space whose probe timeout the whole acts of a life say
//! expired, with no ack-eliciting packet of it sent since, owes a probe in its connection's loss recovery or was given up (`probed.rs`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::acked_run::lemma_acks_count;
use crate::exact::*;
use crate::fated::*;
use crate::heard::*;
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
use crate::decided::{agrees, all_judged, sent_by};
use crate::judged_run::*;
use crate::master::*;
use crate::pathed::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::{acks, lemma_nameds_on, nameds};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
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


use crate::home_rtt::*;
use crate::tally::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::{given_up, lemma_calm_count, lemma_paired_count, paired, ptos, some_early, some_taken};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_last::timed;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::was_got;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_gone::{gone_by, gone_told, hs_got};

use quic::api::ld_timer::LdEnv;
use crate::home_tally::*;
use crate::probed::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::unfired;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_by, LdCause};
#[cfg(verus_keep_ghost)]
use crate::pathed::{on_road, pathed, road};

verus! {

#[verifier::opaque]
pub open spec fn probes_at(s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open ==> probes_told(
        fs[w.who[c]],
        s.slots[c].q.h3s.conn.ld.now_state(),
    )
}

/// In a unit that sends, no PTO expires but by the timer, which sends nothing.
#[verifier::spinoff_prover]
proof fn lemma_sends_unfired(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Transmit,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (r, o) = (new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int);
            unfired(r, o) || no_sends(r, o)
        }),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    assert(!hears(old, u, new, c)) by {
        reveal(hears);
    }
    lemma_unit_quiet(old, u, new, c);
    reveal(fired_right);
    if !unfired(q.h3s.conn.ld, p.h3s.conn.ld.steps.len() as int) {
        let e = choose|e: LdEnv| #[trigger] timed_by(p, q, e);
        reveal(ld_by);
        reveal(no_sends);
    }
}

/// The act that says where the connection is neither runs a timeout nor sends.
proof fn lemma_turned_owed(a: Seq<Act>, i: int, to: Addr, k: PacketKind)
    requires
        0 <= i <= a.len(),
    ensures
        owes_probe(turned(a, i, to), k) == owes_probe(a, k),
    decreases a.len(),
{
    lemma_turned_last(a, i, to);
    if i == a.len() {
        assert(a.push(Act::Path { to }).drop_last() =~= a);
    } else {
        let c = turned(a.drop_last(), i, to);
        lemma_turned_owed(a.drop_last(), i, to, k);
        assert(c.push(a.last()).drop_last() =~= c);
    }
}

/// So the life of an open slot owes the probes that it does without that act, wherever its client is.
proof fn lemma_next_owed(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = w2.who[c];
            let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            same_owed(
                woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, w2.ls[j].acts.skip(n)),
                whole_next(old, u, new, w, w2, fs)[j],
            )
        }),
{
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    let j = w2.who[c];
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
    let a = woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, w2.ls[j].acts.skip(n));
    let i = last_opened(a, b.len() as int);
    lemma_last_opened(a, b.len() as int);
    reveal(pathed);
    assert forall|k: PacketKind| #[trigger] owes_probe(whole_next(old, u, new, w, w2, fs)[j], k) == owes_probe(a, k) by {
        if i > 0 {
            lemma_turned_owed(a, i, road(new, c), k);
        }
        let g = pathed(new.hist, a, b.len() as int, road(old, c), road(new, c));
        if strays(old, u, new, c) && g.len() > 0 {
            lemma_turned_last(g, g.len() as int, road(new, c));
            lemma_turned_owed(g, g.len() as int, road(new, c), k);
        }
    }
}

/// A slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_probe_on(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> probes_told(fs[w.who[c]], old.slots[c].q.h3s.conn.ld.now_state()),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        probes_told(whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.slots[c].q.h3s.conn.ld.now_state()),
{
    let j = w.who[c];
    let (o, n, m) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let z = o.steps.len() as int;
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_owed(h, old, u, new, w, w2, fs, c);
    lemma_whole_flights(h, w.ls, fs, j);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(n.steps.take(z) =~= o.steps && n.at(z) == o.now_state()) by {
        reveal(LdRun::grew);
    }
    assert(even_at(h, n, z, fs[j]));
    if u is Transmit {
        assert(unit_ok(old, u, new)) by {
            reveal(unit_at);
        }
        lemma_sends_unfired(old, u, new, c);
    } else {
        lemma_no_sends(h, n, z, fs[j], xs, m);
    }
    lemma_probe_woven(h, n, u is Transmit, z, fs[j], xs, m);
    if on_road(old, new, c) {
        crate::pathed_probe::lemma_pathed_probes(new.hist, woven(n, m, u is Transmit, z, fs[j], xs), fs[j].len() as int, road(old, c), road(new, c), n.now_state());
        crate::pathed_probe::lemma_strayed_probes(new.hist, old, u, new, c, pathed(new.hist, woven(n, m, u is Transmit, z, fs[j], xs), fs[j].len() as int, road(old, c), road(new, c)), n.now_state());
    }
}

/// A slot that the datagram made.
#[verifier::spinoff_prover]
proof fn lemma_probe_born(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        !w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        probes_told(whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.slots[c].q.h3s.conn.ld.now_state()),
{
    let j = w2.who[c];
    let (n, m, e) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, Seq::<Act>::empty());
    assert(!old.slots.contains_key(c) && j >= w.ls.len()) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
        assert(!old.slots.dom().contains(c));
    }
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_owed(h, old, u, new, w, w2, fs, c);
    assert(ld_ok(n)) by {
        reveal(starts_at);
    }
    let o = lemma_born_ran(h, old, u, new, w, w2, c);
    assert(unfired(n, 0)) by {
        reveal(paired);
        reveal(unfired);
    }
    assert(n.steps.take(0) =~= Seq::<LdStep>::empty());
    assert(even_at(h, n, 0, e)) by {
        reveal(sents);
    }
    lemma_probe_woven(h, n, u is Transmit, 0, e, w2.ls[j].acts.skip(0), m);
}

#[verifier::spinoff_prover]
pub proof fn lemma_probe_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        probes_at(run[k], led_of(run, units, k).0, whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    reveal(probes_at);
    if k > 0 {
        let i = k - 1;
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        lemma_probe_upto(h, cfg, run, units, i);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_cfg_upto(h, cfg, run, units, i);
        lemma_seen_at(h, cfg, run, units, i);
        let (old, u, new) = (run[i], units[i], run[k]);
        let (fs, gs) = (whole_of(run, units, i), whole_of(run, units, k));
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies probes_told(
            gs[w2.who[c]],
            new.slots[c].q.h3s.conn.ld.now_state(),
        ) by {
            if w.who.contains_key(c) {
                lemma_probe_on(h, cfg, old, u, new, w, w2, fs, c);
            } else {
                lemma_probe_born(h, cfg, old, u, new, w, w2, fs, c);
            }
        }
    }
}

/// At view `k`: a probe that the whole acts of the life of slot `c` owe, its loss recovery does.
pub proof fn lemma_home_probe(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, kd: PacketKind)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        owes_probe(whole_of(run, units, k)[led_of(run, units, k).0.who[c]], kd),
    ensures
        ({
            let s = run[k].slots[c].q.h3s.conn.ld.now_state();
            given_up(s, kd) || s.v.probes_owed[sp(kd)] > 0
        }),
{
    hide(server_ok_run);
    lemma_probe_upto(h, cfg, run, units, k);
    reveal(probes_at);
}

} // verus!
