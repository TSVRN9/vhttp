//! `paths_resp::frame_agree` where a datagram begins (row mm-rec-paths, docs/areas/cl-recpaths.md): at the view before it, the
//! slot's path table has a path for each address of the slot and no other (`slot_paths`), a path is validated iff the life's
//! acts validated its address (`paths_valid`), each challenge a path still answers for is one the acts sent there
//! (`lemma_held_asked`), and the handshake's path is validated once a Handshake packet was processed (RFC 9000 §8.1).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, asked_to, lemma_amps_upto, no_drop, slot_amp};
#[cfg(verus_keep_ghost)]
use crate::asks::asks_data;
#[cfg(verus_keep_ghost)]
use quic::api_spec::chals_by::asked_data;
use crate::exact::led_of;
use crate::judged_run::{lemma_unit_at, unit_at};
use crate::lives::*;
use crate::master::*;
use crate::paths_resp::*;
use crate::paths_valid::*;
use crate::roads::open_slot;
use crate::slot_paths::{addrs_apart, lemma_slots_on_paths, slot_on_paths, slots_on_paths};
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::{ld_frame, ld_idle, lemma_idle_cat, lemma_idle_refl};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_resp::{frame_moved, frames_moved, gap, lemma_moved_chain, moved_chain, pkt_end, pkt_moved, taken_facts};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdRun;
#[cfg(verus_keep_ghost)]
use quic::conn::{chal_same, known_path, paths_took};
#[cfg(verus_keep_ghost)]
use quic::payload::frames_received;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::{ack_tp_in, entry_moved, may_gap};
use quictls::glue::TlsCall;
use crate::paths_walk::*;
use quic::amp::validated_in;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::lemma_conn_paths;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::path::Paths;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// A challenge that a path still answers for, the one out or a kept one, went to the path's address (RFC 9000 §8.2.1, §8.2.3).
pub proof fn lemma_held_asked(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: quictls::api_spec::qs_view::SpecQuicServer,
    m: Map<PathId, Addr>, p: PathId, d: [u8; 8])
    requires
        amp_told(h, o, j, n, a, q, m),
        q.h3s.conn.paths.paths.wf(),
        q.h3s.conn.paths.paths.has(p),
        m.contains_key(p),
        quic::path::takes(q.h3s.conn.paths.paths.path(p), d),
    ensures
        asked_to(h, a, d@, m[p]),
{
    reveal(amp_told);
    let ps = q.h3s.conn.paths.paths;
    ps.lemma_wf();
    let y = ps.path(p);
    assert(ps.has(p) && ps.ever(p));
    assert(quic::path::path_ok(y));
    reveal(quic::api_spec::path_run::path_ran);
    let t = y.amp_trace;
    assert(tr(ps, p) == ps.amp_trace(p));
    let i = if quic::path::answers(y, d) {
        quic::api_spec::path_run::lemma_asked(t)
    } else {
        quic::api_spec::path_run::lemma_past_asked(t, d)
    };
    assert(tr(ps, p)[i] == t[i]);
    assert(crate::amps::ev_at(h, a, q.h3s.conn.rx_log, p, tr(ps, p)[i], m));
}

/// Each data a path not yet validated takes is one of the newest sent to its address.
#[verifier::spinoff_prover]
pub proof fn lemma_held_counted(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: quictls::api_spec::qs_view::SpecQuicServer,
    m: Map<PathId, Addr>, p: PathId, d: [u8; 8])
    requires
        amp_told(h, o, j, n, a, q, m),
        q.h3s.conn.paths.paths.wf(),
        q.h3s.conn.paths.paths.has(p),
        m.contains_key(p),
        !(q.h3s.conn.paths.paths.state_spec(p) is Validated),
        quic::path::takes(q.h3s.conn.paths.paths.path(p), d),
    ensures
        answer_counts(h, a, m[p], d@, false),
{
    let ps = q.h3s.conn.paths.paths;
    ps.lemma_wf();
    let y = ps.path(p);
    assert(ps.has(p) && ps.ever(p));
    assert(quic::path::path_ok(y));
    assert(!validated_in(y.amp_trace));
    let k = quic::api_spec::chals_by::lemma_taken_recent(y, d);
    assert(tr(ps, p) == ps.amp_trace(p));
    assert(asks_data(h, a, m[p]) == asked_data(tr(ps, p))) by {
        reveal(amp_told);
        reveal(crate::asks::asks_told);
    }
    let sent = asks_sent_to(h, a, m[p]);
    assert(asks_data(h, a, m[p]).len() == sent.len());
    assert(asks_data(h, a, m[p])[k] == sent[k].0);
}

/// What the acts `a` asked of an address, acts that are the same but for loss recovery's asked too.
proof fn lemma_strip_asked(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, to: Addr)
    requires
        strip(a) == strip(b),
        asked_to(h, a, d, to),
    ensures
        asked_to(h, b, d, to),
{
    crate::blind::lemma_blind_out(h, a);
    crate::blind::lemma_blind_out(h, b);
}

/// What the connection's own invariants say of its table: it is well formed, and the handshake's path is validated once a
/// Handshake packet was processed.
#[verifier::spinoff_prover]
proof fn lemma_sound_table(q: quictls::api_spec::qs_view::SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
        q.h3s.conn.spaces.recv_h.received_pns() != Set::<u64>::empty(),
    ensures
        q.h3s.conn.paths.paths.wf(),
        q.h3s.conn.paths.paths.has(q.h3s.conn.hs.hs_path) ==> q.h3s.conn.paths.paths.state_spec(q.h3s.conn.hs.hs_path) is Validated,
{
    assert(quic::api::conn::conn_inv(q.v_conn_spec())) by {
        reveal(crate::dropped::slot_sound);
    }
    let conn = q.h3s.conn;
    let ps = conn.paths.paths;
    let hs = conn.hs.hs_path;
    assert(quic::api_spec::conn_fed::trs_lawful(q.v_conn_spec()));
    assert(quic::api_spec::road::road_ok(q.v_conn_spec()));
    assert(ps.wf()) by {
        reveal(quic::api_spec::conn_fed::trs_lawful);
    }
    assert(validated_in(tr(ps, hs))) by {
        reveal(quic::api_spec::road::road_ok);
    }
    if ps.has(hs) {
        lemma_state_told(ps, hs);
    }
}

/// A path is Validated iff its history validated it (`path::path_ok`).
proof fn lemma_state_told(ps: Paths, p: PathId)
    requires
        ps.wf(),
        ps.has(p),
    ensures
        ps.state_spec(p) is Validated <==> validated_in(tr(ps, p)),
{
    ps.lemma_wf();
    assert(ps.ever(p));
    assert(quic::path::path_ok(ps.path(p)));
    assert(ps.state_spec(p) == ps.path(p).state && tr(ps, p) == ps.path(p).amp_trace);
}

/// The table's paths are those the slot has addresses for, no two of the same address.
pub proof fn lemma_view_keys(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
        run[k].slots.contains_key(c),
    ensures
        addrs_apart(run[k].slots[c].addrs),
        forall|p: PathId| #[trigger] run[k].slots[c].q.h3s.conn.paths.paths.has(p) <==> run[k].slots[c].addrs.contains_key(p),
{
    let s = run[k].slots[c];
    let m = s.addrs;
    lemma_slots_on_paths(h, cfg, run, units, k);
    assert(slot_on_paths(s) && addrs_apart(m)) by {
        reveal(slots_on_paths);
    }
    lemma_conn_paths(s.q.v_conn_spec());
    assert forall|p: PathId| #[trigger] s.q.h3s.conn.paths.paths.has(p) <==> m.contains_key(p) by {
        assert(m.dom().contains(p) == quic::api_spec::conn_paths::conn_paths(s.q.v_conn_spec()).contains(p));
    }
}

/// The slot's connection keeps its invariants where a datagram begins.
proof fn lemma_view_sound(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram || crate::dropped::slot_sound(run[k].slots[c].q),
        run[k].slots.contains_key(c),
    ensures
        crate::dropped::slot_sound(run[k].slots[c].q),
{
    if units[k] is Datagram {
        assert(unit_ok(run[k], units[k], run[k + 1]));
        assert(crate::dropped::slots_sound(run[k]));
        reveal(crate::dropped::slots_sound);
    }
}

/// A validated path's address, the acts validated; and no other (`paths_valid::lemma_paths_same`).
#[verifier::spinoff_prover]
proof fn lemma_view_valid(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        open_slot(run[k], c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.paths.paths.wf(),
        addrs_apart(run[k].slots[c].addrs),
        forall|p: PathId| #[trigger] run[k].slots[c].q.h3s.conn.paths.paths.has(p) <==> run[k].slots[c].addrs.contains_key(p),
    ensures
        ({
            let (s, a) = (run[k].slots[c], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]);
            forall|p: PathId| #[trigger] s.addrs.contains_key(p) ==> (s.q.h3s.conn.paths.paths.state_spec(p) is Validated <==> validated(h, a, s.addrs[p]))
        }),
{
    hide(server_ok_run);
    lemma_paths_same(h, cfg, run, units, k, c);
    let s = run[k].slots[c];
    let m = s.addrs;
    let ps = s.q.h3s.conn.paths.paths;
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies (ps.state_spec(p) is Validated <==> validated(h, a, m[p])) by {
        assert(ps.has(p));
        lemma_state_told(ps, p);
        assert(validated(h, a, m[p]) <==> path_told(run[k], c, m[p]));
        if path_told(run[k], c, m[p]) {
            let r = choose|r: PathId| #[trigger] m.contains_key(r) && m[r] == m[p] && validated_in(tr(ps, r));
            assert(r == p);
        }
        if validated_in(tr(ps, p)) {
            assert(m.contains_key(p));
            assert(path_told(run[k], c, m[p]));
        }
    }
}

/// Each challenge a path of the table still answers for, the life's acts sent to its address.
#[verifier::spinoff_prover]
proof fn lemma_view_asked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.paths.paths.wf(),
        forall|p: PathId| #[trigger] run[k].slots[c].q.h3s.conn.paths.paths.has(p) <==> run[k].slots[c].addrs.contains_key(p),
    ensures
        ({
            let (s, a) = (run[k].slots[c], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]);
            &&& forall|p: PathId, d: [u8; 8]| s.addrs.contains_key(p) && #[trigger] quic::path::takes(s.q.h3s.conn.paths.paths.path(p), d) ==> asked_to(h, a, d@, s.addrs[p])
            &&& crate::paths_resp::takes_counted(h, a, s.q.h3s.conn.paths.paths, s.addrs)
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let s = run[k].slots[c];
    let (q, m) = (s.q, s.addrs);
    let ps = q.h3s.conn.paths.paths;
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_amps_upto(h, cfg, run, units, k);
    assert(slot_amp(h, run[k], w, c)) by {
        reveal(amps_told);
    }
    lemma_wholes_upto(h, cfg, run, units, k, k);
    if k == 0 {
        assert(w.who =~= Map::<ConnId, int>::empty());
    }
    lemma_unit_at(h, cfg, run, units, k - 1);
    assert(world_ok(run[k], w)) by {
        reveal(unit_at);
    }
    let a = whole_of(run, units, k)[j];
    assert(0 <= j < w.ls.len() && strip(a) == strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    assert forall|p: PathId, d: [u8; 8]| m.contains_key(p) && #[trigger] quic::path::takes(ps.path(p), d) implies asked_to(h, a, d@, m[p]) by {
        assert(ps.has(p));
        lemma_held_asked(h, w.owner, j, run[k].hist.len() as int, w.ls[j].acts, q, m, p, d);
        lemma_strip_asked(h, w.ls[j].acts, a, d@, m[p]);
    }
    assert forall|p: PathId, d: [u8; 8]| m.contains_key(p) && !(ps.state_spec(p) is Validated) && #[trigger] quic::path::takes(ps.path(p), d) implies answer_counts(h, a, m[p],
        d@, false) by {
        assert(ps.has(p));
        lemma_held_counted(h, w.owner, j, run[k].hist.len() as int, w.ls[j].acts, q, m, p, d);
        crate::blind::lemma_blind_asks(h, w.ls[j].acts, m[p]);
        crate::blind::lemma_blind_asks(h, a, m[p]);
    }
}

/// The acts of a life at a view forgot no path (`amps::amp_told`).
#[verifier::spinoff_prover]
pub proof fn lemma_view_no_drop(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        no_drop(whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_amps_upto(h, cfg, run, units, k);
    assert(slot_amp(h, run[k], w, c)) by {
        reveal(amps_told);
    }
    lemma_wholes_upto(h, cfg, run, units, k, k);
    if k == 0 {
        assert(w.who =~= Map::<ConnId, int>::empty());
    }
    lemma_unit_at(h, cfg, run, units, k - 1);
    assert(world_ok(run[k], w)) by {
        reveal(unit_at);
    }
    let a = whole_of(run, units, k)[j];
    assert(0 <= j < w.ls.len() && strip(a) == strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    assert(no_drop(w.ls[j].acts)) by {
        reveal(amp_told);
    }
    crate::paths_load::lemma_no_drop(a, w.ls[j].acts);
}

/// What the table takes and holds counts by the whole acts `a` of a life, as by its acts `b` (`amps::amp_told`), and what counts
/// anywhere by them is eight bytes (`counted::lemma_counted_eight`).
#[verifier::spinoff_prover]
proof fn lemma_counted_whole(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, b: Seq<Act>, a: Seq<Act>, q: quictls::api_spec::qs_view::SpecQuicServer, m: Map<PathId, Addr>)
    requires
        amp_told(h, o, j, n, b, q, m),
        strip(a) == strip(b),
        q.h3s.conn.paths.paths.wf(),
        forall|p: PathId| #[trigger] q.h3s.conn.paths.paths.has(p) <==> m.contains_key(p),
    ensures
        crate::counted::takes_counted(h, a, q.h3s.conn.paths.paths, m),
        forall|x: Addr, y: Seq<u8>| #[trigger] counted_at(h, a, x, y, false) ==> exists|d: [u8; 8]| d@ == y,
{
    let ps = q.h3s.conn.paths.paths;
    assert forall|p: PathId, d: [u8; 8]| m.contains_key(p) && !validated(h, a, m[p]) && #[trigger] quic::path::takes(ps.path(p), d) implies counted_at(h, a, m[p], d@,
        false) by {
        assert(ps.has(p));
        assert(!validated(h, b, m[p])) by {
            if validated(h, b, m[p]) {
                crate::blind::lemma_blind_valid(h, b, a, m[p]);
            }
        }
        crate::counted::lemma_held_counts(h, o, j, n, b, q, m, p, d);
        crate::blind::lemma_blind_asks(h, b, m[p]);
        crate::blind::lemma_blind_asks(h, a, m[p]);
    }
    assert(crate::counted::claims_told(h, a, ps, m)) by {
        reveal(amp_told);
        crate::counted::lemma_held_claims(h, b, q.h3s.conn, m);
        assert forall|x: Addr, d: [u8; 8]| #[trigger] counted_at(h, a, x, d@, false) implies exists|p: PathId| #[trigger] m.contains_key(p) && m[p] == x && ps.has(p)
            && quic::path::recent(ps.path(p), d) by {
            crate::blind::lemma_blind_asks(h, b, x);
            crate::blind::lemma_blind_asks(h, a, x);
            assert(counted_at(h, b, x, d@, false));
        }
        assert forall|p: PathId, d: [u8; 8]| m.contains_key(p) && ps.has(p) && #[trigger] quic::path::recent(ps.path(p), d) implies counted_at(h, a, m[p], d@, false) by {
            crate::blind::lemma_blind_asks(h, b, m[p]);
            crate::blind::lemma_blind_asks(h, a, m[p]);
            assert(counted_at(h, b, m[p], d@, false));
        }
    }
    assert forall|x: Addr, y: Seq<u8>| #[trigger] counted_at(h, a, x, y, false) implies exists|d: [u8; 8]| d@ == y by {
        reveal(amp_told);
        crate::blind::lemma_blind_asks(h, b, x);
        crate::blind::lemma_blind_asks(h, a, x);
        assert(counted_at(h, b, x, y, false));
        let d = crate::counted::lemma_counted_eight(h, b, q.h3s.conn, m, x, y);
    }
    reveal(crate::counted::takes_counted);
}

/// What its paths take, unvalidated yet, counts; and what counts anywhere is eight bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_view_counts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.paths.paths.wf(),
        forall|p: PathId| #[trigger] run[k].slots[c].q.h3s.conn.paths.paths.has(p) <==> run[k].slots[c].addrs.contains_key(p),
    ensures
        ({
            let (s, a) = (run[k].slots[c], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]);
            &&& crate::counted::takes_counted(h, a, s.q.h3s.conn.paths.paths, s.addrs)
            &&& forall|x: Addr, y: Seq<u8>| #[trigger] counted_at(h, a, x, y, false) ==> exists|d: [u8; 8]| d@ == y
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let s = run[k].slots[c];
    let (q, m) = (s.q, s.addrs);
    let ps = q.h3s.conn.paths.paths;
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_amps_upto(h, cfg, run, units, k);
    assert(slot_amp(h, run[k], w, c)) by {
        reveal(amps_told);
    }
    lemma_wholes_upto(h, cfg, run, units, k, k);
    if k == 0 {
        assert(w.who =~= Map::<ConnId, int>::empty());
    }
    lemma_unit_at(h, cfg, run, units, k - 1);
    assert(world_ok(run[k], w)) by {
        reveal(unit_at);
    }
    let a = whole_of(run, units, k)[j];
    assert(0 <= j < w.ls.len() && strip(a) == strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    lemma_counted_whole(h, w.owner, j, run[k].hist.len() as int, w.ls[j].acts, a, q, m);
}

/// The table agrees with the acts at the view before a datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_view_agree(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram || crate::dropped::slot_sound(run[k].slots[c].q),
        run[k].slots.contains_key(c),
        open_slot(run[k], c),
        led_of(run, units, k).0.who.contains_key(c),
        // a Handshake packet was processed
        run[k].slots[c].q.h3s.conn.spaces.recv_h.received_pns() != Set::<u64>::empty(),
    ensures
        ({
            let (s, a) = (run[k].slots[c], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]);
            frame_agree(h, a, s.q.h3s.conn.paths.paths, s.q.h3s.conn.hs.hs_path, s.addrs) && addrs_apart(s.addrs)
        }),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_view_sound(h, cfg, run, units, k, c);
    lemma_sound_table(run[k].slots[c].q);
    lemma_view_keys(h, cfg, run, units, k, c);
    lemma_view_valid(h, cfg, run, units, k, c);
    lemma_view_asked(h, cfg, run, units, k, c);
    lemma_view_counts(h, cfg, run, units, k, c);
}

/// The table is well formed where a datagram begins, whatever the connection processed.
#[verifier::spinoff_prover]
proof fn lemma_table_wf(q: quictls::api_spec::qs_view::SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
    ensures
        q.h3s.conn.paths.paths.wf(),
{
    assert(quic::api::conn::conn_inv(q.v_conn_spec())) by {
        reveal(crate::dropped::slot_sound);
    }
    assert(quic::api_spec::conn_fed::trs_lawful(q.v_conn_spec()));
    assert(q.h3s.conn.paths.paths.wf()) by {
        reveal(quic::api_spec::conn_fed::trs_lawful);
    }
}

/// Before any Handshake packet too, the table agrees with the acts but perhaps on the handshake's path (`near_agree`).
#[verifier::spinoff_prover]
pub proof fn lemma_view_near(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram || crate::dropped::slot_sound(run[k].slots[c].q),
        run[k].slots.contains_key(c),
        open_slot(run[k], c),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let (s, a) = (run[k].slots[c], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]);
            &&& near_agree(h, a, s.q.h3s.conn.paths.paths, s.q.h3s.conn.hs.hs_path, s.addrs) && addrs_apart(s.addrs)
            &&& s.q.h3s.conn.paths.paths.wf()
        }),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_view_sound(h, cfg, run, units, k, c);
    lemma_table_wf(run[k].slots[c].q);
    lemma_view_keys(h, cfg, run, units, k, c);
    lemma_view_valid(h, cfg, run, units, k, c);
    lemma_view_asked(h, cfg, run, units, k, c);
    lemma_view_counts(h, cfg, run, units, k, c);
}

/// An opened packet of no frames answers nothing and asks nothing.
pub(crate) proof fn lemma_opened_none(h: Seq<Ev>, q: Seq<Act>, o: Act)
    requires
        o is Opened,
    ensures
        forall|to: Addr, full: bool| #[trigger] answered_in(h, q.push(cut_to(o, 0)), to, full) == answered_in(h, q, to, full),
        forall|to: Addr| #[trigger] asks_sent_to(h, q.push(cut_to(o, 0)), to) == asks_sent_to(h, q, to),
{
    crate::road_upto::lemma_asks_flat(h, q, cut_to(o, 0));
    assert forall|to: Addr, full: bool| #[trigger] answered_in(h, q.push(cut_to(o, 0)), to, full) == answered_in(h, q, to, full) by {
        crate::road_upto::lemma_answered_push(h, q, cut_to(o, 0), to, full);
        assert(o->Opened_p.frames.take(0) =~= Seq::<SpecFrame>::empty());
    }
}

/// The same where a 1-RTT packet of the datagram's first begins, before any frame of it: an opened packet of no frames changes
/// nothing the table is read against.
pub proof fn lemma_agree_opened(h: Seq<Ev>, q: Seq<Act>, o: Act, pa: Paths, hs: PathId, m: Map<PathId, Addr>)
    requires
        o is Opened,
        o->Opened_p.kind is OneRtt,
        no_drop(q),
        frame_agree(h, q, pa, hs, m),
    ensures
        frame_agree(h, q.push(cut_to(o, 0)), pa, hs, m),
{
    let x = q.push(cut_to(o, 0));
    assert(x.drop_last() =~= q);
    assert(no_drop(x)) by {
        assert forall|i: int| 0 <= i < x.len() implies !((#[trigger] x[i]) is Dropped) by {
            if i < q.len() {
                assert(x[i] == q[i]);
            }
        }
    }
    assert(frames_out(h, x) =~= frames_out(h, q));
    lemma_opened_none(h, q, o);
    assert forall|to: Addr| #[trigger] validated(h, x, to) <==> validated(h, q, to) by {
        crate::amps::lemma_since_all(h, q, to);
        crate::amps::lemma_since_all(h, x, to);
        crate::counted::lemma_answered_push(h, q, cut_to(o, 0), to, false);
        assert forall|d: Seq<u8>| !#[trigger] answered_by(cut_to(o, 0), d) by {}
        let hsq = exists|i: int| 0 <= i < q.len() && ((#[trigger] q[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
        let hsx = exists|i: int| 0 <= i < x.len() && ((#[trigger] x[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
        assert(hsq <==> hsx) by {
            if hsq {
                let i = choose|i: int| 0 <= i < q.len() && ((#[trigger] q[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
                assert(x[i] == q[i]);
            }
            if hsx {
                let i = choose|i: int| 0 <= i < x.len() && ((#[trigger] x[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
                assert(x[i] is Opened);
                assert(i < q.len()) by {
                    if i == q.len() {
                        assert(x[i] == cut_to(o, 0));
                    }
                }
                assert(x[i] == q[i]);
            }
        }
    }
    assert forall|d: Seq<u8>, to: Addr| #[trigger] asked_to(h, x, d, to) == asked_to(h, q, d, to) by {}    assert forall|to: Addr| #[trigger] asks_sent_to(h, x, to) == asks_sent_to(h, q, to) by {
        crate::counted::lemma_asks_unsent_push(h, q, cut_to(o, 0), to);
    }
    assert forall|to: Addr| validated(h, q, to) implies #[trigger] validated(h, x, to) by {}
    crate::counted::lemma_counted_acts(h, q, x, pa, m);
}

// ---- through a datagram's entries (`quictls::api_spec::qs_ran::log_moved`) ----------------------------------------------------

/// `frame_agree` but for the handshake's path, which the table may have validated before the acts have: its Handshake packet is the
/// one in hand (RFC 9000 §8.1, `quic::api_spec::ld_resp::gap`).
pub open spec fn near_agree(h: Seq<Ev>, a: Seq<Act>, pa: Paths, hs: PathId, m: Map<PathId, Addr>) -> bool {
    &&& forall|p: PathId| #[trigger] pa.has(p) <==> m.contains_key(p)
    &&& forall|p: PathId| #[trigger] m.contains_key(p) && validated(h, a, m[p]) ==> pa.state_spec(p) is Validated
    &&& forall|p: PathId| #[trigger] m.contains_key(p) && pa.state_spec(p) is Validated && p != hs ==> validated(h, a, m[p])
    &&& forall|p: PathId, d: [u8; 8]| m.contains_key(p) && #[trigger] quic::path::takes(pa.path(p), d) ==> asked_to(h, a, d@, m[p])
    &&& crate::counted::takes_counted(h, a, pa, m)
}

/// The two acts validate and ask the same: all that the table is read against.
pub open spec fn same_agree(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& forall|to: Addr| #[trigger] validated(h, a, to) == validated(h, b, to)
    &&& forall|d: Seq<u8>, to: Addr| #[trigger] asked_to(h, a, d, to) == asked_to(h, b, d, to)
    &&& forall|to: Addr| #[trigger] asks_sent_to(h, a, to) == asks_sent_to(h, b, to)
}

/// Acts that are the same but for loss recovery's agree the same.
pub proof fn lemma_same_strip(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
    ensures
        same_agree(h, a, b),
{
    assert forall|to: Addr| #[trigger] asks_sent_to(h, a, to) == asks_sent_to(h, b, to) by {
        crate::blind::lemma_blind_asks(h, a, to);
        crate::blind::lemma_blind_asks(h, b, to);
    }
    assert forall|to: Addr| #[trigger] validated(h, a, to) == validated(h, b, to) by {
        if validated(h, a, to) {
            crate::blind::lemma_blind_valid(h, a, b, to);
        }
        if validated(h, b, to) {
            crate::blind::lemma_blind_valid(h, b, a, to);
        }
    }
    assert forall|to: Addr| #[trigger] asks_sent_to(h, a, to) == asks_sent_to(h, b, to) by {
        crate::blind::lemma_blind_asks(h, a, to);
        crate::blind::lemma_blind_asks(h, b, to);
    }
    assert forall|d: Seq<u8>, to: Addr| #[trigger] asked_to(h, a, d, to) == asked_to(h, b, d, to) by {
        if asked_to(h, a, d, to) {
            lemma_strip_asked(h, a, b, d, to);
        }
        if asked_to(h, b, d, to) {
            lemma_strip_asked(h, b, a, d, to);
        }
    }
}

pub proof fn lemma_same_agrees(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, pa: Paths, hs: PathId, m: Map<PathId, Addr>)
    requires
        same_agree(h, a, b),
    ensures
        near_agree(h, a, pa, hs, m) == near_agree(h, b, pa, hs, m),
        frame_agree(h, a, pa, hs, m) == frame_agree(h, b, pa, hs, m),
{
    if crate::counted::takes_counted(h, a, pa, m) {
        crate::counted::lemma_counted_acts(h, a, b, pa, m);
    }
    if crate::counted::takes_counted(h, b, pa, m) {
        assert forall|to: Addr| #[trigger] asks_sent_to(h, a, to) == asks_sent_to(h, b, to) by {}
        crate::counted::lemma_counted_acts(h, b, a, pa, m);
    }
}

/// An act that is no packet taken and none sent validates and asks nothing.
pub proof fn lemma_same_flat(h: Seq<Ev>, q: Seq<Act>, y: Act)
    requires
        y is Tls || y is Refused,
        no_drop(q),
    ensures
        same_agree(h, q.push(y), q),
{
    let x = q.push(y);
    assert(x.drop_last() =~= q);
    assert(no_drop(x)) by {
        assert forall|i: int| 0 <= i < x.len() implies !((#[trigger] x[i]) is Dropped) by {
            if i < q.len() {
                assert(x[i] == q[i]);
            }
        }
    }
    assert(frames_out(h, x) =~= frames_out(h, q));
    assert(frames_in(h, x) =~= frames_in(h, q));
    crate::road_upto::lemma_asks_flat(h, q, y);
    assert forall|to: Addr| #[trigger] validated(h, x, to) == validated(h, q, to) by {
        crate::amps::lemma_since_all(h, q, to);
        crate::amps::lemma_since_all(h, x, to);
        crate::counted::lemma_answered_push(h, q, y, to, false);
        assert forall|d: Seq<u8>| !#[trigger] answered_by(y, d) by {}
        let hsq = exists|i: int| 0 <= i < q.len() && ((#[trigger] q[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
        let hsx = exists|i: int| 0 <= i < x.len() && ((#[trigger] x[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
        assert(hsq <==> hsx) by {
            if hsq {
                let i = choose|i: int| 0 <= i < q.len() && ((#[trigger] q[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
                assert(x[i] == q[i]);
            }
            if hsx {
                let i = choose|i: int| 0 <= i < x.len() && ((#[trigger] x[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
                assert(x[i] is Opened);
                assert(i < q.len()) by {
                    if i == q.len() {
                        assert(x[i] == y);
                    }
                }
                assert(x[i] == q[i]);
            }
        }
    }
    assert forall|d: Seq<u8>, to: Addr| #[trigger] asked_to(h, x, d, to) == asked_to(h, q, d, to) by {}
    assert forall|to: Addr| #[trigger] asks_sent_to(h, x, to) == asks_sent_to(h, q, to) by {
        crate::counted::lemma_asks_unsent_push(h, q, y, to);
    }
}

/// A table that took frames with no PATH_RESPONSE among them agrees as it did: no path but the handshake's newly validated, no
/// challenge newly answered for.
proof fn lemma_quiet_agree(h: Seq<Ev>, a: Seq<Act>, pa: Paths, pb: Paths, hs: PathId, path: PathId, fs: Seq<SpecFrame>, m: Map<PathId, Addr>)
    requires
        paths_took(pa, pb, hs, path, fs),
        forall|j: int| 0 <= j < fs.len() ==> !((#[trigger] fs[j]) is PathResponse),
        forall|p: PathId| #[trigger] pb.has(p) == pa.has(p),
    ensures
        near_agree(h, a, pa, hs, m) ==> near_agree(h, a, pb, hs, m),
        frame_agree(h, a, pa, hs, m) ==> frame_agree(h, a, pb, hs, m),
{
    reveal(paths_took);
    assert forall|p: PathId| #[trigger] pa.has(p) implies chal_same(pa.path(p), pb.path(p)) && (pa.state_spec(p) is Validated ==> pb.state_spec(p) is Validated)
        && (p != hs && pb.state_spec(p) is Validated ==> pa.state_spec(p) is Validated) by {
        assert(pb.has(p));
        assert(known_path(pa, p) == pa.path(p));
    }
    assert forall|p: PathId, d: [u8; 8]| m.contains_key(p) && #[trigger] quic::path::takes(pb.path(p), d) && pa.has(p) implies quic::path::takes(pa.path(p), d) by {}
    if crate::counted::takes_counted(h, a, pa, m) {
        assert forall|p: PathId, d: [u8; 8]| m.contains_key(p) && #[trigger] quic::path::takes(pb.path(p), d) && (forall|x: PathId| #[trigger] pa.has(x) <==> m.contains_key(x))
            implies quic::path::takes(pa.path(p), d) by {
            assert(pa.has(p));
        }
        if forall|x: PathId| #[trigger] pa.has(x) <==> m.contains_key(x) {
            assert forall|p: PathId, d: [u8; 8]| m.contains_key(p) && pa.has(p) && #[trigger] quic::path::recent(pa.path(p), d) implies pb.has(p)
                && quic::path::recent(pb.path(p), d) by {
                assert(chal_same(pa.path(p), pb.path(p)));
            }
            assert forall|p: PathId, d: [u8; 8]| m.contains_key(p) && pb.has(p) && #[trigger] quic::path::recent(pb.path(p), d) implies pa.has(p)
                && quic::path::recent(pa.path(p), d) by {
                assert(pa.has(p));
                assert(chal_same(pa.path(p), pb.path(p)));
            }
            crate::counted::lemma_counted_table(h, a, pa, pb, m);
        }
    }
    if near_agree(h, a, pa, hs, m) {
        assert forall|p: PathId| #[trigger] pb.has(p) <==> m.contains_key(p) by {
            assert(pa.has(p) <==> m.contains_key(p));
        }
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies (validated(h, a, m[p]) ==> pb.state_spec(p) is Validated) && (pb.state_spec(p) is Validated && p != hs
            ==> validated(h, a, m[p])) by {
            assert(pa.has(p));
        }
        assert forall|p: PathId, d: [u8; 8]| m.contains_key(p) && #[trigger] quic::path::takes(pb.path(p), d) implies asked_to(h, a, d@, m[p]) by {
            assert(pa.has(p));
            assert(quic::path::takes(pa.path(p), d));
        }
    }
    if frame_agree(h, a, pa, hs, m) {
        assert forall|p: PathId| #[trigger] pb.has(p) <==> m.contains_key(p) by {
            assert(pa.has(p) <==> m.contains_key(p));
        }
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies (pb.state_spec(p) is Validated <==> validated(h, a, m[p])) by {
            assert(pa.has(p));
        }
        assert forall|p: PathId, d: [u8; 8]| m.contains_key(p) && #[trigger] quic::path::takes(pb.path(p), d) implies asked_to(h, a, d@, m[p]) by {
            assert(pa.has(p));
            assert(quic::path::takes(pa.path(p), d));
        }
        assert(pb.has(hs) ==> pb.state_spec(hs) is Validated) by {
            assert(pa.has(hs) == pb.has(hs));
        }
    }
}

/// A gap between two packets (`ld_resp::gap`, or nothing) keeps both agreements.
proof fn lemma_gap_agree(h: Seq<Ev>, a: Seq<Act>, d: LdRun, e: LdRun, pa: Paths, pb: Paths, hs: PathId, path: PathId, m: Map<PathId, Addr>)
    requires
        may_gap(d, e, pa, pb, hs, path),
        m.contains_key(path),
    ensures
        ld_idle(d, e),
        pa.wf() ==> pb.wf(),
        near_agree(h, a, pa, hs, m) ==> near_agree(h, a, pb, hs, m),
        frame_agree(h, a, pa, hs, m) ==> frame_agree(h, a, pb, hs, m),
{
    assert(pa.wf() ==> pb.wf());
    if gap(d, e, pa, pb, hs, path) && (near_agree(h, a, pa, hs, m) || frame_agree(h, a, pa, hs, m)) {
        assert(pa.has(path));
        assert(pb.ids() == pa.ids());
        assert forall|p: PathId| #[trigger] pb.has(p) == pa.has(p) by {}
        lemma_quiet_agree(h, a, pa, pb, hs, path, Seq::empty(), m);
    }
}

/// Steps no frame decides, at either end of a packet's.
proof fn lemma_told_idle(h: Seq<Ev>, q: Seq<Act>, o: Act, m: Map<PathId, Addr>, r0: LdRun, r: LdRun, e: LdRun, e1: LdRun, n: int, at: u64, tp: AckTp)
    requires
        ld_idle(r0, r),
        frames_told(h, q, o, m, r, e, n, at, tp),
        ld_idle(e, e1),
    ensures
        frames_told(h, q, o, m, r0, e1, n, at, tp),
    decreases n,
{
    reveal_with_fuel(frames_told, 1);
    if n <= 0 {
        lemma_idle_cat(r0, r, e);
        lemma_idle_cat(r0, e, e1);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| frames_told(h, q, o, m, r, a, n - 1, at, tp) && #[trigger] ld_frame(a, b, (o->Opened_p.kind, o->Opened_p.frames[n - 1]), at, tp)
            && reset_told(h, q, o, n - 1, m, a, b) && ld_idle(b, e);
        lemma_idle_refl(a);
        lemma_told_idle(h, q, o, m, r0, r, a, a, n - 1, at, tp);
        lemma_idle_cat(b, e, e1);
    }
}

/// A packet's acts before any frame of it: validated besides is the address of a Handshake packet (RFC 9000 §8.1).
proof fn lemma_begun(h: Seq<Ev>, q: Seq<Act>, o: Act)
    requires
        o is Opened,
        no_drop(q),
    ensures
        forall|to: Addr| #[trigger] validated(h, q.push(cut_to(o, 0)), to) <==> validated(h, q, to) || (o->Opened_p.kind is Handshake && ev_peer(h[o->Opened_at]) == to),
{
    let c = cut_to(o, 0);
    let x = q.push(c);
    assert(x.drop_last() =~= q);
    assert(no_drop(x)) by {
        assert forall|i: int| 0 <= i < x.len() implies !((#[trigger] x[i]) is Dropped) by {
            if i < q.len() {
                assert(x[i] == q[i]);
            }
        }
    }
    assert(frames_out(h, x) =~= frames_out(h, q));
    lemma_opened_none(h, q, o);
    assert forall|to: Addr| #[trigger] validated(h, x, to) <==> validated(h, q, to) || (o->Opened_p.kind is Handshake && ev_peer(h[o->Opened_at]) == to) by {
        crate::amps::lemma_since_all(h, q, to);
        crate::amps::lemma_since_all(h, x, to);
        crate::counted::lemma_answered_push(h, q, cut_to(o, 0), to, false);
        assert forall|d: Seq<u8>| !#[trigger] answered_by(cut_to(o, 0), d) by {}
        let hsq = exists|i: int| 0 <= i < q.len() && ((#[trigger] q[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
        let hsx = exists|i: int| 0 <= i < x.len() && ((#[trigger] x[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
        if hsq {
            let i = choose|i: int| 0 <= i < q.len() && ((#[trigger] q[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
            assert(x[i] == q[i]);
        }
        if o->Opened_p.kind is Handshake && ev_peer(h[o->Opened_at]) == to {
            assert(x[q.len() as int] == c);
        }
        if hsx {
            let i = choose|i: int| 0 <= i < x.len() && ((#[trigger] x[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
            if i < q.len() {
                assert(x[i] == q[i]);
            } else {
                assert(x[i] == c);
            }
        }
    }
}

/// An Initial or Handshake packet has no PATH_RESPONSE (RFC 9000 §12.4): it validates no address by one.
proof fn lemma_long_valid(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int)
    requires
        o is Opened,
        no_drop(q),
        0 <= n <= o->Opened_p.frames.len(),
        forall|j: int| 0 <= j < o->Opened_p.frames.len() ==> !((#[trigger] o->Opened_p.frames[j]) is PathResponse),
    ensures
        forall|to: Addr| #[trigger] validated(h, q.push(cut_to(o, n)), to) == validated(h, q.push(cut_to(o, 0)), to),
        forall|d: Seq<u8>, to: Addr| #[trigger] asked_to(h, q.push(cut_to(o, n)), d, to) == asked_to(h, q, d, to),
        forall|to: Addr| #[trigger] asks_sent_to(h, q.push(cut_to(o, n)), to) == asks_sent_to(h, q.push(cut_to(o, 0)), to),
    decreases n,
{
    crate::road_upto::lemma_asks_flat(h, q, cut_to(o, n));
    crate::road_upto::lemma_asks_flat(h, q, cut_to(o, 0));
    assert forall|d: Seq<u8>, to: Addr| #[trigger] asked_to(h, q.push(cut_to(o, n)), d, to) == asked_to(h, q, d, to) by {
        lemma_cut_asked(h, q, o, n, d, to);
    }
    if n > 0 {
        lemma_long_valid(h, q, o, n - 1);
        assert forall|to: Addr| #[trigger] validated(h, q.push(cut_to(o, n)), to) == validated(h, q.push(cut_to(o, 0)), to) by {
            lemma_cut_valid(h, q, o, n - 1, to);
            assert(!(o->Opened_p.frames[n - 1] is PathResponse));
        }
    }
}

/// An Initial or Handshake packet's frames as the server takes them: no path is started by one, and the table takes no answer.
proof fn lemma_long_told(h: Seq<Ev>, q: Seq<Act>, o: Act, a: Seq<Act>, m: Map<PathId, Addr>, ts: Seq<(LdRun, Paths)>, hs: PathId, path: PathId, k: PacketKind, n: int, now: u64, tp: AckTp)
    requires
        o is Opened,
        k == o->Opened_p.kind,
        0 <= n <= o->Opened_p.frames.len(),
        forall|j: int| 0 <= j < o->Opened_p.frames.len() ==> !((#[trigger] o->Opened_p.frames[j]) is PathResponse),
        moved_chain(ts, hs, path, k, o->Opened_p.frames, now, tp),
        m.contains_key(path),
    ensures
        frames_told(h, q, o, m, ts[0].0, ts[n].0, n, now, tp),
        near_agree(h, a, ts[0].1, hs, m) ==> near_agree(h, a, ts[n].1, hs, m),
        frame_agree(h, a, ts[0].1, hs, m) ==> frame_agree(h, a, ts[n].1, hs, m),
        forall|p: PathId| #[trigger] ts[n].1.has(p) == ts[0].1.has(p),
        ts[0].1.wf() ==> ts[n].1.wf(),
    decreases n,
{
    reveal_with_fuel(frames_told, 1);
    lemma_idle_refl(ts[n].0);
    if n > 0 {
        lemma_long_told(h, q, o, a, m, ts, hs, path, k, n - 1, now, tp);
        let (x, y) = (ts[n - 1], ts[n - 1 + 1]);
        let f = o->Opened_p.frames[n - 1];
        assert(frame_moved(x.0, y.0, x.1, y.1, hs, path, (k, f), now, tp));
        assert(!(f is PathResponse));
        assert(y.1.ids() == x.1.ids());
        assert forall|p: PathId| #[trigger] y.1.has(p) == x.1.has(p) by {}
        assert(paths_took(x.1, y.1, hs, path, seq![f]));
        assert forall|j: int| 0 <= j < seq![f].len() implies !((#[trigger] seq![f][j]) is PathResponse) by {}
        lemma_quiet_agree(h, a, x.1, y.1, hs, path, seq![f], m);
        assert(ld_frame(x.0, y.0, (k, f), now, tp));
    }
}

/// One packet processed, from `(d, pa)` to `(e, pb)`: the walk's hypothesis of its frames (`paths_walk::frames_told`), and the table
/// agrees with the acts after it. A 1-RTT packet needs the full agreement before it; a Handshake packet gives it.
#[verifier::spinoff_prover]
pub proof fn lemma_pkt_told(h: Seq<Ev>, q: Seq<Act>, o: Act, m: Map<PathId, Addr>, d: LdRun, e: LdRun, pa: Paths, pb: Paths, hs: PathId, path: PathId, now: u64, tp: AckTp)
    requires
        o is Opened,
        no_drop(q),
        addrs_apart(m),
        pkt_end(d, e, pa, pb, hs, path, o->Opened_p, true, now, tp),
        // the datagram's address is its path's
        m.contains_key(path),
        m[path] == ev_peer(h[o->Opened_at]),
        near_agree(h, q, pa, hs, m),
        pa.wf(),
        o->Opened_p.kind is OneRtt ==> frame_agree(h, q, pa, hs, m),
    ensures
        pb.wf(),
        frames_told(h, q, o, m, d, e, o->Opened_p.frames.len() as int, now, tp),
        near_agree(h, q.push(o), pb, hs, m),
        frame_agree(h, q, pa, hs, m) || o->Opened_p.kind is Handshake ==> frame_agree(h, q.push(o), pb, hs, m),
{
    let k = o->Opened_p.kind;
    let fs = o->Opened_p.frames;
    let len = fs.len() as int;
    reveal(pkt_end);
    let (m1, q1) = choose|m1: LdRun, q1: Paths| gap(d, m1, pa, q1, hs, path) && #[trigger] pkt_moved(m1, e, q1, pb, hs, path, k, fs, now, tp) && taken_facts(pb, hs, path, o->Opened_p);
    reveal(pkt_moved);
    let (m2, q2) = choose|m2: LdRun, q2: Paths| #[trigger] frames_moved(m1, m2, q1, q2, hs, path, k, fs, now, tp) && ld_idle(m2, e) && paths_took(q2, pb, hs, path, Seq::empty())
        && pb.ids() == q2.ids();
    let ts = lemma_moved_chain(m1, m2, q1, q2, hs, path, k, fs, now, tp);
    assert(q1.wf());
    lemma_gap_agree(h, q, d, m1, pa, q1, hs, path, m);
    assert forall|p: PathId| #[trigger] pb.has(p) == q2.has(p) by {}
    let z = q.push(cut_to(o, len));
    assert(fs.take(len) =~= fs);
    assert(cut_to(o, len) == o);
    if k is OneRtt {
        lemma_agree_opened(h, q, o, q1, hs, m);
        assert(moved_chain(ts, hs, path, PacketKind::OneRtt, fs, now, tp));
        assert(gap(d, ts[0].0, pa, ts[0].1, hs, path));
        lemma_chain_told(h, q, o, m, ts, hs, path, len, now, tp);
        assert(q2.wf());
        lemma_quiet_agree(h, z, q2, pb, hs, path, Seq::empty(), m);
        assert(near_agree(h, z, pb, hs, m));
    } else {
        assert forall|j: int| 0 <= j < fs.len() implies !((#[trigger] fs[j]) is PathResponse) by {
            assert(frames_received(fs, k));
            assert(quic::payload::frame_permitted(quic::frame::spec_frame_type(fs[j]), k));
        }
        assert(path == hs);
        lemma_begun(h, q, o);
        lemma_long_valid(h, q, o, len);
        lemma_long_told(h, q, o, q, m, ts, hs, path, k, len, now, tp);
        // the table through the packet, read against the acts before it
        lemma_quiet_agree(h, q, q2, pb, hs, path, Seq::empty(), m);
        assert(near_agree(h, q, pb, hs, m));
        let full = frame_agree(h, q, pa, hs, m) || k is Handshake;
        assert forall|p: PathId| #[trigger] m.contains_key(p) && validated(h, z, m[p]) implies pb.state_spec(p) is Validated by {
            if !validated(h, q, m[p]) {
                assert(m[p] == m[path]);
                assert(p == path);
                assert(k is Handshake);
            }
        }
        assert forall|p: PathId, a: [u8; 8]| m.contains_key(p) && #[trigger] quic::path::takes(pb.path(p), a) implies asked_to(h, z, a@, m[p]) by {
            assert(asked_to(h, q, a@, m[p]));
        }
        assert forall|p: PathId| #[trigger] m.contains_key(p) && pb.state_spec(p) is Validated && p != hs implies validated(h, z, m[p]) by {
            assert(validated(h, q, m[p]));
        }
        assert(crate::counted::takes_counted(h, z, pb, m)) by {
            assert forall|to: Addr| #[trigger] asks_sent_to(h, z, to) == asks_sent_to(h, q, to) by {
                crate::counted::lemma_asks_unsent_push(h, q, o, to);
            }
            assert forall|to: Addr| validated(h, q, to) implies #[trigger] validated(h, z, to) by {
                crate::counted::lemma_valid_push(h, q, o, to);
            }
            crate::counted::lemma_counted_acts(h, q, z, pb, m);
        }
        assert(near_agree(h, z, pb, hs, m));
        if full {
            assert(pb.has(hs));
            assert(pb.state_spec(hs) is Validated) by {
                if !(k is Handshake) {
                    assert(frame_agree(h, q, pb, hs, m));
                }
            }
            assert(validated(h, z, m[hs])) by {
                if !(k is Handshake) {
                    assert(validated(h, q, m[hs]));
                }
            }
            assert(frame_agree(h, z, pb, hs, m));
        }
    }
    lemma_told_idle(h, q, o, m, d, m1, m2, e, len, now, tp);
}

/// Entry `j` after the first `i` of `b` is a Handshake packet, `j` before `n`.
pub open spec fn shook(b: Seq<TlsCall>, i: int, n: int) -> bool {
    exists|j: int| 0 <= j < n && ((#[trigger] b[i + j]) matches TlsCall::Got { p, .. } && p.kind is Handshake)
}

/// The packets of one datagram, one after another: `ts[k]` is the state before entry `i + k` of the log `b`
/// (`qs_ran::lemma_moved_states`), `qs[k]` the acts before it, and `os[k]` the act that opened it, if it is a packet. A 1-RTT packet
/// comes after a Handshake packet of the datagram where the datagram does not begin with the full agreement.
pub open spec fn dgram_read(h: Seq<Ev>, m: Map<PathId, Addr>, ts: Seq<(LdRun, Paths)>, qs: Seq<Seq<Act>>, os: Seq<Act>, b: Seq<TlsCall>, i: int, hs: PathId, path: PathId, now: u64) -> bool {
    let len = b.len() - i;
    &&& 0 <= i <= b.len()
    &&& ts.len() == len + 1 && qs.len() == len + 1 && os.len() == len
    &&& addrs_apart(m) && m.contains_key(path)
    &&& forall|k: int| 0 <= k <= len ==> no_drop(#[trigger] qs[k])
    &&& forall|k: int| 0 <= k < len ==> entry_moved(ts[k].0, (#[trigger] ts[k + 1]).0, ts[k].1, ts[k + 1].1, b.take(i + k), b[i + k], now, hs, path)
    &&& forall|k: int| #![trigger qs[k + 1]] 0 <= k < len ==> read_at(h, m, ts, qs, os, b, i, hs, path, now, k)
}

/// What `dgram_read` asks of the acts of entry `k`.
pub open spec fn read_at(h: Seq<Ev>, m: Map<PathId, Addr>, ts: Seq<(LdRun, Paths)>, qs: Seq<Seq<Act>>, os: Seq<Act>, b: Seq<TlsCall>, i: int, hs: PathId, path: PathId, now: u64, k: int) -> bool {
    if b[i + k] is Got {
        &&& os[k] is Opened && os[k]->Opened_p == b[i + k]->Got_p && m[path] == ev_peer(h[os[k]->Opened_at])
        &&& same_agree(h, qs[k + 1], qs[k].push(os[k]))
        &&& os[k]->Opened_p.kind is OneRtt ==> frame_agree(h, qs[0], ts[0].1, hs, m) || shook(b, i, k)
    } else {
        same_agree(h, qs[k + 1], qs[k])
    }
}

/// Each packet of a datagram as the walk wants it, from the agreement where the datagram begins; and the agreement after the first
/// `n` entries.
pub proof fn lemma_dgram_told(h: Seq<Ev>, m: Map<PathId, Addr>, ts: Seq<(LdRun, Paths)>, qs: Seq<Seq<Act>>, os: Seq<Act>, b: Seq<TlsCall>, i: int, hs: PathId, path: PathId, now: u64, n: int)
    requires
        dgram_read(h, m, ts, qs, os, b, i, hs, path, now),
        0 <= n <= b.len() - i,
        near_agree(h, qs[0], ts[0].1, hs, m),
        ts[0].1.wf(),
    ensures
        ts[n].1.wf(),
        near_agree(h, qs[n], ts[n].1, hs, m),
        frame_agree(h, qs[0], ts[0].1, hs, m) || shook(b, i, n) ==> frame_agree(h, qs[n], ts[n].1, hs, m),
        forall|k: int| 0 <= k < n && (#[trigger] b[i + k]) is Got ==> frames_told(h, qs[k], os[k], m, ts[k].0, ts[k + 1].0, b[i + k]->Got_p.frames.len() as int, now,
            ack_tp_in(b.take(i + k).take(b[i + k]->Got_seen as int))),
    decreases n,
{
    if n > 0 {
        let k = n - 1;
        lemma_dgram_told(h, m, ts, qs, os, b, i, hs, path, now, k);
        let (x, y) = (ts[k], ts[k + 1]);
        let (q, q2) = (qs[k], qs[k + 1]);
        assert(no_drop(q));
        assert(entry_moved(x.0, y.0, x.1, y.1, b.take(i + k), b[i + k], now, hs, path));
        assert(read_at(h, m, ts, qs, os, b, i, hs, path, now, k)) by {
            assert(q2 == qs[k + 1]);
        }
        let before = frame_agree(h, qs[0], ts[0].1, hs, m);
        assert(shook(b, i, n) <==> shook(b, i, k) || (b[i + k] matches TlsCall::Got { p, .. } && p.kind is Handshake)) by {
            if shook(b, i, n) {
                let j = choose|j: int| 0 <= j < n && ((#[trigger] b[i + j]) matches TlsCall::Got { p, .. } && p.kind is Handshake);
                assert(j < k || j == k);
            }
            if shook(b, i, k) {
                let j = choose|j: int| 0 <= j < k && ((#[trigger] b[i + j]) matches TlsCall::Got { p, .. } && p.kind is Handshake);
                assert(j < n);
            }
        }
        if let TlsCall::Got { p, seen, .. } = b[i + k] {
            let o = os[k];
            let tp = ack_tp_in(b.take(i + k).take(seen as int));
            assert(same_agree(h, q2, q.push(o)));
            assert(o is Opened && o->Opened_p == p);
            lemma_pkt_told(h, q, o, m, x.0, y.0, x.1, y.1, hs, path, now, tp);
            lemma_same_agrees(h, q2, q.push(o), y.1, hs, m);
        } else {
            assert(same_agree(h, q2, q));
            lemma_gap_agree(h, q, x.0, y.0, x.1, y.1, hs, path, m);
            lemma_same_agrees(h, q2, q, y.1, hs, m);
        }
    }
}

} // verus!
