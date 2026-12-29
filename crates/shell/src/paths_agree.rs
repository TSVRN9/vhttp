//! `paths_resp::frame_agree` where a datagram begins (row mm-rec-paths, docs/areas/cl-recpaths.md): at the view before it, the
//! slot's path table has a path for each address of the slot and no other (`slot_paths`), a path is validated iff the life's
//! acts validated its address (`paths_valid`), each challenge a path still answers for is one the acts sent there
//! (`lemma_held_asked`), and the handshake's path is validated once a Handshake packet was processed (RFC 9000 §8.1).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, asked_to, lemma_amps_upto, no_drop, slot_amp};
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
proof fn lemma_view_keys(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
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
        units[k] is Datagram,
        run[k].slots.contains_key(c),
    ensures
        crate::dropped::slot_sound(run[k].slots[c].q),
{
    assert(unit_ok(run[k], units[k], run[k + 1]));
    assert(crate::dropped::slots_sound(run[k]));
    reveal(crate::dropped::slots_sound);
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
        answers_kept(h, run, units, k, c),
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
            forall|p: PathId, d: [u8; 8]| s.addrs.contains_key(p) && #[trigger] quic::path::takes(s.q.h3s.conn.paths.paths.path(p), d) ==> asked_to(h, a, d@, s.addrs[p])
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
}

/// The table agrees with the acts at the view before a datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_view_agree(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].slots.contains_key(c),
        open_slot(run[k], c),
        led_of(run, units, k).0.who.contains_key(c),
        answers_kept(h, run, units, k, c),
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
    assert(frames_in(h, x) =~= frames_in(h, q));
    assert forall|to: Addr| #[trigger] validated(h, x, to) <==> validated(h, q, to) by {
        crate::amps::lemma_since_all(q, to);
        crate::amps::lemma_since_all(x, to);
        assert(answered_in(h, x, to) == answered_in(h, q, to));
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
    assert forall|d: Seq<u8>, to: Addr| #[trigger] asked_to(h, x, d, to) == asked_to(h, q, d, to) by {}
}

} // verus!
