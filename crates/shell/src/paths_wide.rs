//! A path of a slot's table that the server holds to carry 1200 bytes (`Paths::mtu_ok`) has its address `master::carried_full` by the
//! acts of its life, at every view (`lemma_paths_wide`): so a `master::owes_wide` address is one whose path, where the table has it,
//! still owes the second validation or has a challenge out for it (row mm-path-act item 4; docs/areas/cl-asleep6.md).
//! Of the active path of an open connection, validated, `master::owes_wide` is left only where a challenge is drawn and not sent, or
//! where a Handshake packet showed the width (`lemma_wide_left`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, asked_full, asks_in, ev_at, full_to, is_hs_from, lemma_amps_upto, no_drop, rx_at, slot_amp};
use crate::blind::{lemma_came_in, lemma_came_strip};
use crate::credit::bare;
use crate::exact::led_of;
use crate::judged_run::{lemma_unit_at, unit_at};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{answers, hs_on};
use crate::lives::*;
use crate::master::*;
use crate::still::{all_within, within};
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::{asked_wide, lemma_probe_went, lemma_wide_shown, shown_wide, widened_at};
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// The slot's: the event of the path's history that showed the width is one the acts have.
#[verifier::spinoff_prover]
pub proof fn lemma_path_wide(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, p: PathId)
    requires
        amp_told(h, o, j, n, a, q, m),
        q.h3s.conn.paths.paths.wf(),
        q.h3s.conn.paths.paths.has(p),
        q.h3s.conn.paths.paths.path(p).mtu_ok,
        m.contains_key(p),
    ensures
        carried_full(h, a, m[p]),
{
    reveal(amp_told);
    let c = q.h3s.conn;
    let ps = c.paths.paths;
    ps.lemma_wf();
    assert(ps.ever(p));
    let path = ps.path(p);
    let (t, l) = (tr(ps, p), c.rx_log);
    assert(t == path.amp_trace);
    lemma_wide_shown(path);
    let i = choose|i: int| 0 <= i < t.len() && #[trigger] widened_at(t, i);
    assert(ev_at(h, a, l, p, t[i], m));
    if t[i] is Validated {
        let k = choose|k: int| 0 <= k < l.len() && #[trigger] hs_on(l[k], p);
        assert(rx_at(h, a, l[k], m));
        let u = choose|u: int| 0 <= u < a.len() && is_hs_from(h, #[trigger] a[u], m[p]);
        assert(a[u] is Opened);
    } else {
        let d = t[i]->Answered_0;
        let e = choose|e: int| 0 <= e < t.take(i).len() && (#[trigger] t.take(i)[e] matches AmpEv::Asked { data, padded, .. } && data == d && padded);
        assert(t.take(i)[e] == t[e]);
        assert(ev_at(h, a, l, p, t[e], m));
        lemma_full_asked(h, a, d@, m[p]);
        let k = choose|k: int| 0 <= k < l.len() && #[trigger] answers(l[k], d@);
        let pk = rx_pkts(c);
        assert(pk[k] == l[k].p);
        let f = choose|f: int| 0 <= f < pk[k].frames.len() && pk[k].frames[f] == SpecFrame::PathResponse(d@);
        let v = crate::causes::lemma_frame_place(pk, k, f);
        assert(bare(frames_in(h, a))[v] == SpecFrame::PathResponse(d@));
        assert(frames_in(h, a)[v].f == SpecFrame::PathResponse(d@));
        lemma_answered_full(h, a, d@, m[p], v);
    }
}

/// A frame of one of the packets is among those of them all.
proof fn lemma_frame_of(now: u64, peer: Addr, ps: Seq<SpecOutPacket>, j: int, f: SpecFrame) -> (k: int)
    requires
        0 <= j < ps.len(),
        ps[j].frames.contains(f),
    ensures
        0 <= k < frames_of(now, peer, ps).len(),
        frames_of(now, peer, ps)[k].f == f,
    decreases ps.len(),
{
    let n = frames_of(now, peer, ps.drop_last()).len() as int;
    if j == ps.len() - 1 {
        let p = ps.last();
        let i = choose|i: int| 0 <= i < p.frames.len() && p.frames[i] == f;
        assert(frs(p.kind, p.pn, now, peer, p.frames)[i].f == f);
        assert(frames_of(now, peer, ps)[n + i].f == f);
        n + i
    } else {
        assert(ps.drop_last()[j] == ps[j]);
        let k = lemma_frame_of(now, peer, ps.drop_last(), j, f);
        assert(frames_of(now, peer, ps)[k] == frames_of(now, peer, ps.drop_last())[k]);
        k
    }
}

/// `amps::full_to`, which the trace of a path has, is `asked_full`.
proof fn lemma_full_asked(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, x: Addr)
    requires
        full_to(h, a, d, x),
    ensures
        asked_full(h, a, d, x),
{
    reveal(full_to);
    let i = choose|i: int| #[trigger] asks_at(h, a, i, d, x) && ev_data(h[a[i]->Sent_at]).len() >= 1200;
    let ps = a[i]->Sent_ps;
    let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).frames.contains(SpecFrame::PathChallenge(d));
    let k = lemma_frame_of(0, x, ps, j, SpecFrame::PathChallenge(d));
    assert(asks_in(h, a[i], d, x));
}

/// A challenge that went in 1200 bytes, its response among the frames got, in a life that forgot no path.
proof fn lemma_answered_full(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, x: Addr, v: int)
    requires
        asked_full(h, a, d, x),
        0 <= v < frames_in(h, a).len(),
        frames_in(h, a)[v].f == SpecFrame::PathResponse(d),
        no_drop(a),
    ensures
        carried_full(h, a, x),
{
    let u = choose|u: int| 0 <= u < a.len() && asks_in(h, #[trigger] a[u], d, x);
    let (at, sent) = (a[u]->Sent_at, a[u]->Sent_ps);
    let i = choose|i: int| 0 <= i < frames_of(0, x, sent).len() && (#[trigger] frames_of(0, x, sent)[i]).f == SpecFrame::PathChallenge(d);
    lemma_counted(frames_in(h, a), SpecFrame::PathResponse(d), v);
    assert(challenged(h, a, u, x, true));
    assert forall|w: int| u < w < a.len() implies #[trigger] a[w] != (Act::Dropped { to: x }) by {
        assert(!(a[w] is Dropped));
    }
}

/// A frame that is there is counted.
proof fn lemma_counted(fs: Seq<Fr>, f: SpecFrame, v: int)
    requires
        0 <= v < fs.len(),
        fs[v].f == f,
    ensures
        times_in(fs, f) > 0,
    decreases fs.len(),
{
    if v < fs.len() - 1 {
        assert(fs.drop_last()[v] == fs[v]);
        lemma_counted(fs.drop_last(), f, v);
    }
}

/// A frame counted is there.
proof fn lemma_counted_at(fs: Seq<Fr>, f: SpecFrame) -> (v: int)
    requires
        times_in(fs, f) > 0,
    ensures
        0 <= v < fs.len() && fs[v].f == f,
    decreases fs.len(),
{
    if fs.last().f == f {
        fs.len() - 1
    } else {
        let v = lemma_counted_at(fs.drop_last(), f);
        assert(fs.drop_last()[v] == fs[v]);
        v
    }
}

/// `carried_full` reads nothing that loss recovery's acts add.
proof fn lemma_blind_full(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        strip(a) == strip(b),
        no_drop(a),
        carried_full(h, a, x),
    ensures
        carried_full(h, b, x),
{
    if exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x);
        let n = lemma_place(b, a, i);
        assert(b[n] is Opened);
    } else {
        let i = choose|i: int| 0 <= i < a.len() && #[trigger] challenged(h, a, i, x, true) && ev_data(h[a[i]->Sent_at]).len() >= 1200
            && forall|w: int| i < w < a.len() ==> #[trigger] a[w] != (Act::Dropped { to: x });
        let sent = a[i]->Sent_ps;
        let k = choose|k: int| 0 <= k < frames_of(0, x, sent).len() && ((#[trigger] frames_of(0, x, sent)[k]).f matches SpecFrame::PathChallenge(d)
            && times_in(frames_in(h, a), SpecFrame::PathResponse(d)) > 0);
        let d = frames_of(0, x, sent)[k].f->PathChallenge_0;
        let f = SpecFrame::PathResponse(d);
        let n = lemma_place(b, a, i);
        assert(b[n] == a[i]);
        let v = lemma_counted_at(frames_in(h, a), f);
        lemma_came_strip(a);
        lemma_came_strip(b);
        lemma_came_in(h, a);
        lemma_came_in(h, b);
        assert(frames_in(h, b)[v].f == crate::blind::came_in(b)[v]);
        lemma_counted(frames_in(h, b), f, v);
        assert(challenged(h, b, n, x, true));
        assert forall|w: int| n < w < b.len() implies #[trigger] b[w] != (Act::Dropped { to: x }) by {
            if b[w] is Dropped {
                let u = lemma_place(a, b, w);
                assert(a[u] is Dropped);
            }
        }
    }
}

/// The life of slot `c` at view `k`: what its ledger says, and its whole acts.
#[verifier::spinoff_prover]
proof fn lemma_slot_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> (j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let w = led_of(run, units, k).0;
            &&& j == w.who[c]
            &&& amp_told(h, w.owner, j, run[k].hist.len() as int, w.ls[j].acts, run[k].slots[c].q, run[k].slots[c].addrs)
            &&& strip(whole_of(run, units, k)[j]) == strip(w.ls[j].acts)
            &&& no_drop(w.ls[j].acts)
        }),
{
    let w = led_of(run, units, k).0;
    if k == 0 {
        assert(w.who =~= Map::<ConnId, int>::empty());
    }
    let j = w.who[c];
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_amps_upto(h, cfg, run, units, k);
    assert(slot_amp(h, run[k], w, c)) by {
        reveal(crate::amps::amps_told);
    }
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_unit_at(h, cfg, run, units, k - 1);
    assert(world_ok(run[k], w)) by {
        reveal(unit_at);
    }
    let fs = whole_of(run, units, k);
    assert(0 <= j < w.ls.len() && strip(fs[j]) == strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    assert(no_drop(w.ls[j].acts)) by {
        reveal(amp_told);
    }
    j
}

/// At view `k`, of the whole acts of slot `c`'s life: each path of its table that carries 1200 bytes has its address `carried_full`.
#[verifier::spinoff_prover]
pub proof fn lemma_paths_wide(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.paths.paths.wf(),
    ensures
        ({
            let (a, ps, m) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn.paths.paths, run[k].slots[c].addrs);
            forall|p: PathId| #[trigger] m.contains_key(p) && ps.has(p) && ps.path(p).mtu_ok ==> carried_full(h, a, m[p])
        }),
{
    let w = led_of(run, units, k).0;
    let j = lemma_slot_acts(h, cfg, run, units, k, c);
    let fs = whole_of(run, units, k);
    let (ps, m) = (run[k].slots[c].q.h3s.conn.paths.paths, run[k].slots[c].addrs);
    assert forall|p: PathId| #[trigger] m.contains_key(p) && ps.has(p) && ps.path(p).mtu_ok implies carried_full(h, fs[j], m[p]) by {
        lemma_path_wide(h, w.owner, j, run[k].hist.len() as int, w.ls[j].acts, run[k].slots[c].q, m, p);
        lemma_blind_full(h, w.ls[j].acts, fs[j], m[p]);
    }
}

/// The slot's: a path validated, not shown to carry 1200 bytes, whose second validation is over or out, had a challenge to it
/// that went in a datagram of that size.
#[verifier::spinoff_prover]
proof fn lemma_path_asked(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, p: PathId) -> (d: Seq<u8>)
    requires
        amp_told(h, o, j, n, a, q, m),
        q.h3s.conn.paths.paths.wf(),
        q.h3s.conn.paths.paths.has(p),
        q.h3s.conn.paths.paths.path(p).state is Validated,
        !q.h3s.conn.paths.paths.path(p).mtu_ok,
        q.h3s.conn.paths.paths.path(p).mtu_failed || q.h3s.conn.paths.paths.path(p).challenge is Some && !q.h3s.conn.paths.paths.path(p).owed,
        m.contains_key(p),
    ensures
        asked_full(h, a, d, m[p]),
{
    reveal(amp_told);
    let c = q.h3s.conn;
    let ps = c.paths.paths;
    ps.lemma_wf();
    assert(ps.ever(p));
    let path = ps.path(p);
    let (t, l) = (tr(ps, p), c.rx_log);
    assert(t == path.amp_trace);
    lemma_probe_went(path);
    let x = choose|x: [u8; 8]| #[trigger] asked_wide(t, x);
    let e = choose|e: int| 0 <= e < t.len() && (#[trigger] t[e] matches AmpEv::Asked { data, padded, .. } && data == x && padded);
    assert(ev_at(h, a, l, p, t[e], m));
    x@
}

/// `asked_full` reads nothing that loss recovery's acts add.
proof fn lemma_blind_asked(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, x: Addr)
    requires
        strip(a) == strip(b),
        asked_full(h, a, d, x),
    ensures
        asked_full(h, b, d, x),
{
    let i = choose|i: int| 0 <= i < a.len() && asks_in(h, #[trigger] a[i], d, x);
    let n = lemma_place(b, a, i);
    assert(asks_in(h, b[n], d, x));
}

/// A challenge to `x` that went in 1200 bytes is one `master::owes_wide` refuses.
proof fn lemma_asked_not_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, x: Addr)
    requires
        asked_full(h, a, d, x),
    ensures
        !owes_wide(h, cfg, l, a, x),
{
    reveal(owes_wide);
    let u = choose|u: int| 0 <= u < a.len() && asks_in(h, #[trigger] a[u], d, x);
    let sent = a[u]->Sent_ps;
    let i = choose|i: int| 0 <= i < frames_of(0, x, sent).len() && (#[trigger] frames_of(0, x, sent)[i]).f == SpecFrame::PathChallenge(d);
    let answered = times_in(frames_in(h, a), SpecFrame::PathResponse(d)) > 0;
    assert(challenged(h, a, u, x, answered));
    assert(ev_data(h[a[u]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM);
}

/// What is left of `master::owes_wide` at the active path of an open connection that holds it validated: a challenge drawn and not
/// sent yet, or a width shown by a Handshake packet (the handshake's own path).
#[verifier::spinoff_prover]
pub proof fn lemma_wide_left(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.paths.paths.wf(),
        // `conn_inv`'s clause of an open connection.
        quic::api_spec::conn_paths::act_probed(run[k].slots[c].q.h3s.conn),
        run[k].slots[c].addrs.contains_key(run[k].slots[c].q.h3s.conn.paths.paths.active_spec()),
        run[k].slots[c].q.h3s.conn.paths.paths.has(run[k].slots[c].q.h3s.conn.paths.paths.active_spec()),
        run[k].slots[c].q.h3s.conn.paths.paths.path(run[k].slots[c].q.h3s.conn.paths.paths.active_spec()).state is Validated,
        // The history as it stood, which holds all that the acts name.
        g.is_prefix_of(h),
        all_within(whole_of(run, units, k)[led_of(run, units, k).0.who[c]], g.len() as int),
    ensures
        ({
            let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
            let p = run[k].slots[c].q.h3s.conn.paths.paths.active_spec();
            let x = run[k].slots[c].addrs[p];
            owes_wide(g, cfg, l, a, x) ==> run[k].slots[c].q.h3s.conn.paths.paths.path(p).owed
                || run[k].slots[c].q.h3s.conn.paths.paths.path(p).mtu_ok && by_handshake(g, a, x)
        }),
{
    hide(server_ok_run);
    let v = run[k].slots[c].q.h3s.conn;
    let ps = v.paths.paths;
    let p = ps.active_spec();
    let fs = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let x = run[k].slots[c].addrs[p];
    if !ps.path(p).owed {
        if ps.path(p).mtu_ok {
            lemma_left_wide(h, g, cfg, l, run, units, k, c, p);
        } else {
            lemma_probed_short(v, p);
            lemma_left_short(h, g, cfg, l, run, units, k, c, p);
        }
    }
}

/// `lemma_wide_left` of a path not shown to carry 1200 bytes (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_left_short(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, p: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.paths.paths.wf(),
        run[k].slots[c].q.h3s.conn.paths.paths.has(p),
        run[k].slots[c].q.h3s.conn.paths.paths.path(p).state is Validated,
        !run[k].slots[c].q.h3s.conn.paths.paths.path(p).owed,
        !run[k].slots[c].q.h3s.conn.paths.paths.path(p).mtu_ok,
        run[k].slots[c].q.h3s.conn.paths.paths.path(p).mtu_failed || run[k].slots[c].q.h3s.conn.paths.paths.path(p).challenge is Some,
        run[k].slots[c].addrs.contains_key(p),
        g.is_prefix_of(h),
        all_within(whole_of(run, units, k)[led_of(run, units, k).0.who[c]], g.len() as int),
    ensures
        !owes_wide(g, cfg, l, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].addrs[p]),
{
    hide(server_ok_run);
    let d = lemma_slot_asked(h, cfg, run, units, k, c, p);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    lemma_asked_within(h, g, a, d, run[k].slots[c].addrs[p]);
    lemma_asked_not_owed(g, cfg, l, a, d, run[k].slots[c].addrs[p]);
}

/// `lemma_wide_left` of a path that carries 1200 bytes (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_left_wide(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, p: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.paths.paths.wf(),
        run[k].slots[c].q.h3s.conn.paths.paths.has(p),
        run[k].slots[c].q.h3s.conn.paths.paths.path(p).mtu_ok,
        run[k].slots[c].addrs.contains_key(p),
        g.is_prefix_of(h),
        all_within(whole_of(run, units, k)[led_of(run, units, k).0.who[c]], g.len() as int),
    ensures
        ({
            let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
            let x = run[k].slots[c].addrs[p];
            owes_wide(g, cfg, l, a, x) ==> by_handshake(g, a, x)
        }),
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let x = run[k].slots[c].addrs[p];
    let j = lemma_slot_acts(h, cfg, run, units, k, c);
    let w = led_of(run, units, k).0;
    lemma_path_wide(h, w.owner, j, run[k].hist.len() as int, w.ls[j].acts, run[k].slots[c].q, run[k].slots[c].addrs, p);
    lemma_blind_full(h, w.ls[j].acts, a, x);
    if !by_handshake(g, a, x) {
        lemma_carried_not_owed(h, g, cfg, l, a, x);
    }
}

/// An active path that waits for no second validation, validated and not shown to carry 1200 bytes, has one out, or one that
/// failed.
proof fn lemma_probed_short(v: quic::api_spec::conn_view::SpecConn, p: PathId)
    requires
        quic::api_spec::conn_paths::act_probed(v),
        v.paths.paths.wf(),
        p == v.paths.paths.active_spec(),
        v.paths.paths.has(p),
        v.paths.paths.path(p).state is Validated,
        !v.paths.paths.path(p).mtu_ok,
    ensures
        v.paths.paths.path(p).mtu_failed || v.paths.paths.path(p).challenge is Some,
{
    v.paths.paths.lemma_wf();
    assert(v.paths.paths.ever(p));
}

/// A Handshake packet came from `x`.
pub open spec fn by_handshake(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x)
}

/// A width that no Handshake packet showed was shown by an answered challenge of 1200 bytes, which `master::owes_wide` refuses.
proof fn lemma_carried_not_owed(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        carried_full(h, a, x),
        !by_handshake(g, a, x),
        g.is_prefix_of(h),
        all_within(a, g.len() as int),
    ensures
        !owes_wide(g, cfg, l, a, x),
{
    if exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x);
        assert(within(a[i], g.len() as int));
        assert(g[a[i]->Opened_at] == h[a[i]->Opened_at]);
        assert(by_handshake(g, a, x));
    } else {
        let u = choose|u: int| 0 <= u < a.len() && #[trigger] challenged(h, a, u, x, true) && ev_data(h[a[u]->Sent_at]).len() >= 1200
            && forall|w: int| u < w < a.len() ==> #[trigger] a[w] != (Act::Dropped { to: x });
        let sent = a[u]->Sent_ps;
        let i = choose|i: int| 0 <= i < frames_of(0, x, sent).len() && ((#[trigger] frames_of(0, x, sent)[i]).f matches SpecFrame::PathChallenge(d)
            && times_in(frames_in(h, a), SpecFrame::PathResponse(d)) > 0);
        let d = frames_of(0, x, sent)[i].f->PathChallenge_0;
        assert(asks_in(h, a[u], d, x));
        assert(asked_full(h, a, d, x));
        lemma_asked_within(h, g, a, d, x);
        lemma_asked_not_owed(g, cfg, l, a, d, x);
    }
}

/// `asked_full` reads nothing of the history after the acts.
proof fn lemma_asked_within(h: Seq<Ev>, g: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, x: Addr)
    requires
        asked_full(h, a, d, x),
        g.is_prefix_of(h),
        all_within(a, g.len() as int),
    ensures
        asked_full(g, a, d, x),
{
    let u = choose|u: int| 0 <= u < a.len() && asks_in(h, #[trigger] a[u], d, x);
    assert(within(a[u], g.len() as int));
    assert(g[a[u]->Sent_at] == h[a[u]->Sent_at]);
    assert(asks_in(g, a[u], d, x));
}

/// The challenge of 1200 bytes that the second validation of path `p` sent, in the whole acts.
#[verifier::spinoff_prover]
proof fn lemma_slot_asked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, p: PathId) -> (d: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.paths.paths.wf(),
        run[k].slots[c].q.h3s.conn.paths.paths.has(p),
        run[k].slots[c].q.h3s.conn.paths.paths.path(p).state is Validated,
        !run[k].slots[c].q.h3s.conn.paths.paths.path(p).mtu_ok,
        run[k].slots[c].q.h3s.conn.paths.paths.path(p).mtu_failed || run[k].slots[c].q.h3s.conn.paths.paths.path(p).challenge is Some
            && !run[k].slots[c].q.h3s.conn.paths.paths.path(p).owed,
        run[k].slots[c].addrs.contains_key(p),
    ensures
        asked_full(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], d, run[k].slots[c].addrs[p]),
{
    hide(server_ok_run);
    let j = lemma_slot_acts(h, cfg, run, units, k, c);
    let w = led_of(run, units, k).0;
    let d = lemma_path_asked(h, w.owner, j, run[k].hist.len() as int, w.ls[j].acts, run[k].slots[c].q, run[k].slots[c].addrs, p);
    lemma_blind_asked(h, w.ls[j].acts, whole_of(run, units, k)[j], d, run[k].slots[c].addrs[p]);
    d
}

} // verus!
