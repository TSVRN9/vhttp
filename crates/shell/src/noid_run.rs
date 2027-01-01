//! Where a run has a unit leave the path to its datagram's address with no connection ID, `master::no_id_for` of the acts until then
//! (RFC 9000 §9.5: "An endpoint that exhausts available connection IDs cannot probe new paths or initiate migration"; row mm-path-act):
//! for a client that sends no ID of ours from two addresses, gives none of its own twice, and gives no number 0 and no empty ID.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::amps::{addrs_apart, amp_told, amps_told, slot_amp};
#[cfg(verus_keep_ghost)]
use crate::credit::bare;
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::slot_paths::slots_on_paths;
#[cfg(verus_keep_ghost)]
use crate::heard_step::heard_ok;
use crate::heard::*;
use crate::home_unit::{acts_as, hears};
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::no_id::{ids_kept, lemma_no_id, never_rebound, one_number};
use crate::pathed::*;
#[cfg(verus_keep_ghost)]
use crate::strip::strip;
#[cfg(verus_keep_ghost)]
use crate::skel::{heavy, lemma_no_id_skel, lemma_skel_light, lemma_skel_says, lemma_skel_strip, skel};
use crate::theorem::*;
use crate::woven::*;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::{frames_of, rx_of};

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
//# The sequence number assigned to the connection ID by the sender,
//# encoded as a variable-length integer; see Section 5.1.1.
/// The client gave no connection ID as number 0, which the handshake gave (§5.1.1), and none that is empty (§19.15).
pub open spec fn gives_well(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < frames_in(h, a).len() ==> ((#[trigger] frames_in(h, a)[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. } ==> seq != 0
        && cid.len() > 0)
}

/// Unit `k` gave slot `c` a datagram, and `a` are its life's acts up to a packet of it that opened, after which the path to that
/// packet's address has no connection ID and is not the one the connection sends on.
pub open spec fn noid_unit(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, a: Seq<Act>) -> bool {
    let (old, new) = (run[k], run[k + 1]);
    let j = led_of(run, units, k).0.who[c];
    let (fs, gs) = (whole_of(run, units, k)[j], whole_of(run, units, k + 1)[j]);
    let x = ev_peer(h[a.last()->Opened_at]);
    &&& 0 <= k < units.len() && units[k] is Datagram
    &&& old.slots.contains_key(c) && new.slots.contains_key(c)
    &&& old.slots[c].q.h3s.conn.v_phase_spec() is Open && new.slots[c].q.h3s.conn.v_phase_spec() is Open
    &&& led_of(run, units, k).0.who.contains_key(c)
    &&& fs.len() < a.len() <= gs.len() && gs.take(a.len() as int) == a
    &&& a.len() > 0 && a[0] is Opened && a.last() is Opened
    &&& road(new, c) != x
    &&& exists|p: PathId| #[trigger] new.slots[c].addrs.contains_key(p) && new.slots[c].addrs[p] == x && new.slots[c].q.h3s.conn.paths.paths.has(p)
        && new.slots[c].q.h3s.conn.paths.paths.path(p).dcid is None
}

/// Some run of the server has the acts `a` end so.
pub open spec fn noid_shown(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>) -> bool {
    exists|run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId| server_ok_run(h, cfg, run, units) && #[trigger] noid_unit(h, run, units, k, c, a)
}

/// The acts `b` of unit `k`'s slot after it, but recovery's records, and the path `p` that the unit left with no ID.
spec fn left_at(h: Seq<Ev>, cfg: SpecConfig, new: SpecServer, w: World, c: ConnId, b: Seq<Act>, x: Addr, p: PathId) -> bool {
    let (s, l) = (new.slots[c], w.ls[w.who[c]]);
    let (v, ps) = (s.q.h3s.conn, s.q.h3s.conn.paths.paths);
    &&& amp_told(h, w.owner, w.who[c], new.hist.len() as int, l.acts, s.q, s.addrs)
    &&& quic::api::conn::conn_inv(v) && v.v_phase_spec() is Open
    &&& skel(l.acts) == skel(b)
    &&& l.acts.len() > 0 && l.acts[0] is Opened
    &&& s.addrs.contains_key(p) && s.addrs[p] == x && ps.has(p) && ps.path(p).dcid is None && p != ps.active_spec()
    &&& !v.cids.peer_cids.zero_len_spec()
    &&& quic::api_spec::p10a::all_held(ps, v.cids.peer_cids.entries(), v.cids.peer_cids.received_cids())
    &&& v.hs.ids@.client_scid == first_scid(l.acts)
    // every path the slot has, but the first, is one a packet opened from, and so is the first
    &&& forall|q: PathId| #[trigger] ps.has(q) ==> s.addrs.contains_key(q) && addrs(h, l.acts).contains(s.addrs[q])
}

/// What a unit left of the path to the address of the packet that ends `a`, and of its life's acts after that packet.
spec fn stayed(h: Seq<Ev>, s: SpecSlot, a: Seq<Act>, g: Seq<Act>, p: PathId) -> bool {
    let x = ev_peer(h[a.last()->Opened_at]);
    let (v, ps) = (s.q.h3s.conn, s.q.h3s.conn.paths.paths);
    &&& s.addrs.contains_key(p) && s.addrs[p] == x && ps.has(p) && ps.path(p).dcid is None && p != ps.active_spec()
    &&& !v.cids.peer_cids.zero_len_spec()
    &&& quic::api_spec::p10a::all_held(ps, v.cids.peer_cids.entries(), v.cids.peer_cids.received_cids())
    &&& forall|i: int| a.len() <= i < g.len() ==> !((#[trigger] g[i]) is Sent) && !(g[i] is Opened)
}

/// Of one unit, by what it goes by (`roads::lemma_road_unit`).
#[verifier::spinoff_prover]
proof fn lemma_stayed_at(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, a: Seq<Act>)
    -> (p: PathId)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        amps_told(h, old, w) && amps_told(h, new, w2),
        heard_ok(old, w) && heard_ok(new, w2),
        slots_on_paths(old) && slots_on_paths(new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        wholes(w.ls, fs),
        wholes(w2.ls, whole_next(old, u, new, w, w2, fs)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        fs[w.who[c]].len() < a.len() <= whole_next(old, u, new, w, w2, fs)[w.who[c]].len(),
        whole_next(old, u, new, w, w2, fs)[w.who[c]].take(a.len() as int) == a,
        a.len() > 0 && a.last() is Opened,
        follows(a),
        road(new, c) != ev_peer(h[a.last()->Opened_at]),
        exists|p: PathId| #[trigger] new.slots[c].addrs.contains_key(p) && new.slots[c].addrs[p] == ev_peer(h[a.last()->Opened_at])
            && new.slots[c].q.h3s.conn.paths.paths.has(p) && new.slots[c].q.h3s.conn.paths.paths.path(p).dcid is None,
    ensures
        w2.who[c] == w.who[c],
        stayed(h, new.slots[c], a, whole_next(old, u, new, w, w2, fs)[w.who[c]], p),
        strip(whole_next(old, u, new, w, w2, fs)[w.who[c]]) == strip(w2.ls[w.who[c]].acts),
        hears(old, u, new, c),
{
    hide(quictls::followed::came_along);
    let j = w.who[c];
    let gs = whole_next(old, u, new, w, w2, fs);
    let (b, g) = (fs[j], gs[j]);
    let (n, m) = (b.len() as int, a.len() as int);
    let x = ev_peer(h[a.last()->Opened_at]);
    let (q0, s) = (old.slots[c].q.h3s.conn, new.slots[c]);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    crate::roads::lemma_new_opened(old, u, new, w, w2, fs, h, c);
    assert(world_ok(old, w) && world_ok(new, w2) && new.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    assert(a[m - 1] == g[m - 1]);
    assert(hears(old, u, new, c) && g[m - 1]->Opened_at == crate::roads::unit_ix(old, u, w, c));
    crate::roads::lemma_plains_told(h, cfg, old, w, fs, c);
    crate::roads::lemma_plains_told(h, cfg, new, w2, gs, c);
    let v = s.q.h3s.conn;
    assert(q0.rs is Some && addrs_apart(s.addrs)) by {
        reveal(amps_told);
        assert(slot_amp(h, old, w, c) && slot_amp(h, new, w2, c));
        reveal(amp_told);
    }
    let path = crate::roads::lemma_took_on(h, old, u, new, w, w2, c);
    crate::roads::lemma_slot_road(old, c);
    crate::roads::lemma_slot_road(new, c);
    assert(s.q.h3s.conn.rx_log.len() > q0.rx_log.len() ==> new.hist[crate::roads::unit_ix(old, u, w, c)] == h[crate::roads::unit_ix(old, u, w, c)]);
    crate::roads::lemma_there(q0, s, path, g, n, m, x);
    let p = choose|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == x && v.paths.paths.has(p) && v.paths.paths.path(p).dcid is None;
    assert(crate::roads::shut(s, x));
    assert(path == p) by {
        assert(s.addrs.contains_key(path) && s.addrs[path] == x);
    }
    assert(p != v.paths.paths.active_spec());
    assert(0 <= j < w2.ls.len()) by {
        assert(world_ok(new, w2));
    }
    assert(strip(g) == strip(w2.ls[j].acts)) by {
        reveal(wholes);
    }
    p
}

/// ... of unit `k`.
#[verifier::spinoff_prover]
proof fn lemma_stayed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, a: Seq<Act>) -> (p: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        noid_unit(h, run, units, k, c, a),
        follows(a),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let g = whole_of(run, units, k + 1)[j];
            &&& stayed(h, run[k + 1].slots[c], a, g, p)
            &&& led_of(run, units, k + 1).0.who.contains_key(c) && led_of(run, units, k + 1).0.who[c] == j
            &&& strip(g) == strip(led_of(run, units, k + 1).0.ls[j].acts)
            &&& hears(run[k], units[k], run[k + 1], c)
        }),
{
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::roads::lemma_road_facts(h, cfg, run, units, k);
    reveal(crate::roads::road_facts);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    assert(w2.who.contains_key(c)) by {
        reveal(unit_at);
        reveal(world_ok);
    }
    lemma_stayed_at(h, cfg, old, u, new, w, w2, whole_of(run, units, k), c, a)
}

/// The life after the unit, but recovery's records, is the acts until that packet.
#[verifier::spinoff_prover]
proof fn lemma_record(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, a: Seq<Act>, g: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        a.len() > 0 && a[0] is Opened && a.len() <= g.len() && g.take(a.len() as int) == a,
        forall|i: int| a.len() <= i < g.len() ==> !((#[trigger] g[i]) is Sent) && !(g[i] is Opened),
        led_of(run, units, k + 1).0.who.contains_key(c),
        strip(g) == strip(led_of(run, units, k + 1).0.ls[led_of(run, units, k + 1).0.who[c]].acts),
    ensures
        ({
            let w = led_of(run, units, k + 1).0;
            let l = w.ls[w.who[c]];
            skel(l.acts) == skel(a) && l.acts.len() > 0 && l.acts[0] is Opened
        }),
{
    hide(server_ok_run);
    let (s, w) = (run[k + 1], led_of(run, units, k + 1).0);
    let l = w.ls[w.who[c]];
    let m = a.len() as int;
    lemma_skel_strip(g);
    lemma_skel_strip(l.acts);
    crate::excused_run::lemma_run_said(h, cfg, run, units, k + 1);
    assert(crate::amps::no_drop(l.acts)) by {
        reveal(crate::excused_run::run_said);
        reveal(amps_told);
        assert(slot_amp(h, s, w, c));
        reveal(amp_told);
    }
    assert forall|i: int| m <= i < g.len() implies !heavy(#[trigger] g[i]) by {
        assert(!(g[i] is Sent));
        if g[i] is Dropped {
            lemma_in_skel(g, i);
            lemma_from_skel(l.acts, g[i]);
        }
    }
    lemma_skel_light(g, m);
    crate::excused_run::lemma_view_there(h, cfg, run, units, k + 1);
    crate::excused_run::lemma_view_known(h, cfg, run, units, k + 1, c);
    assert(l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused)) by {
        reveal(crate::excused_run::view_known);
    }
    assert(g[0] == a[0]);
    lemma_strip_first(g);
    lemma_strip_first(l.acts);
    assert(crate::strip::blank(l.acts[0]) == crate::strip::blank(g[0]));
}

/// The unit, with what the run says of the slot after it.
#[verifier::spinoff_prover]
proof fn lemma_left(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, a: Seq<Act>) -> (p: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        noid_unit(h, run, units, k, c, a),
        follows(a),
    ensures
        ({
            let w = led_of(run, units, k + 1).0;
            &&& w.who.contains_key(c)
            &&& left_at(h, cfg, run[k + 1], w, c, a, ev_peer(h[a.last()->Opened_at]), p)
        }),
{
    hide(server_ok_run);
    let p = lemma_stayed(h, cfg, run, units, k, c, a);
    reveal(stayed);
    let j = led_of(run, units, k).0.who[c];
    lemma_record(h, cfg, run, units, k, c, a, whole_of(run, units, k + 1)[j]);
    crate::paths_heard::lemma_slot_inv(h, cfg, run, units, k, c);
    lemma_after(h, cfg, run, units, k + 1, c);
    lemma_scid(h, cfg, run, units, k + 1, c);
    p
}

/// What the run says of every slot's paths and ID after a unit.
proof fn lemma_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        ({
            let w = led_of(run, units, i).0;
            let (s, a) = (run[i].slots[c], w.ls[w.who[c]].acts);
            &&& amp_told(h, w.owner, w.who[c], run[i].hist.len() as int, a, s.q, s.addrs)
            &&& a.len() > 0 && a[0] is Opened ==> forall|q: PathId| #[trigger] s.q.h3s.conn.paths.paths.has(q) ==> s.addrs.contains_key(q) && addrs(h, a).contains(
                s.addrs[q],
            )
        }),
{
    hide(server_ok_run);
    let (s, w) = (run[i], led_of(run, units, i).0);
    crate::excused_run::lemma_run_said(h, cfg, run, units, i);
    crate::early_home::lemma_from_said(h, s, w, c);
    let (x, a) = (s.slots[c], w.ls[w.who[c]].acts);
    let v = x.q.h3s.conn;
    assert(amps_told(h, s, w) && crate::birthplace::homes(h, s, w)) by {
        reveal(crate::excused_run::run_said);
    }
    assert(amp_told(h, w.owner, w.who[c], s.hist.len() as int, a, x.q, x.addrs)) by {
        reveal(amps_told);
        assert(slot_amp(h, s, w, c));
    }
    assert(crate::birthplace::home_at(h, s, w, c)) by {
        reveal(crate::birthplace::homes);
    }
    reveal(crate::opened_from::heard_from);
    if a.len() > 0 && a[0] is Opened {
        crate::opened_from::lemma_addrs_came(h, a);
        assert(crate::opened_from::is_from(h, a[0], x.addrs[0]));
        assert(crate::opened_from::came(h, a, x.addrs[0]));
        assert forall|q: PathId| #[trigger] v.paths.paths.has(q) implies x.addrs.contains_key(q) && addrs(h, a).contains(x.addrs[q]) by {
            if q != 0 {
                assert(crate::opened_from::came(h, a, x.addrs[q]));
            }
        }
    }
}

/// The client's first ID, as the connection and the life's first act have it.
proof fn lemma_scid(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        run[i].slots.contains_key(c),
    ensures
        ({
            let w = led_of(run, units, i).0;
            let a = w.ls[w.who[c]].acts;
            a.len() > 0 && a[0] is Opened ==> run[i].slots[c].q.h3s.conn.hs.ids@.client_scid == first_scid(a)
        }),
{
    hide(server_ok_run);
    let (s, w) = (run[i], led_of(run, units, i).0);
    crate::excused_run::lemma_view_there(h, cfg, run, units, i);
    crate::excused_run::lemma_view_known(h, cfg, run, units, i, c);
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    if l.acts.len() > 0 && l.acts[0] is Opened {
        assert(crate::why_run::led_ok(l, q) && crate::heard::told_by(h, q.tls.cfg, l, q.log)) by {
            reveal(crate::excused_run::view_known);
        }
        crate::born_shut::lemma_judged_scid(h, l, q);
    }
}

/// An act of the three kinds stands in `skel`.
proof fn lemma_in_skel(a: Seq<Act>, i: int)
    requires
        0 <= i < a.len(),
        heavy(a[i]),
    ensures
        skel(a).contains(crate::strip::blank(a[i])),
    decreases a.len(),
{
    let b = a.drop_last();
    if i == a.len() - 1 {
        assert(skel(a)[skel(b).len() as int] == crate::strip::blank(a[i]));
    } else {
        lemma_in_skel(b, i);
        let r = choose|r: int| 0 <= r < skel(b).len() && skel(b)[r] == crate::strip::blank(a[i]);
        assert(skel(a)[r] == crate::strip::blank(a[i]));
    }
}

/// And what is in `skel` is an act of the list.
proof fn lemma_from_skel(a: Seq<Act>, x: Act)
    requires
        skel(a).contains(x),
    ensures
        exists|i: int| 0 <= i < a.len() && crate::strip::blank(#[trigger] a[i]) == x,
    decreases a.len(),
{
    let b = a.drop_last();
    if heavy(a.last()) && x == crate::strip::blank(a.last()) {
        assert(crate::strip::blank(a[a.len() - 1]) == x);
    } else {
        let r = choose|r: int| 0 <= r < skel(a).len() && skel(a)[r] == x;
        assert(skel(b)[r] == x);
        lemma_from_skel(b, x);
        let i = choose|i: int| 0 <= i < b.len() && crate::strip::blank(#[trigger] b[i]) == x;
        assert(a[i] == b[i]);
    }
}

/// The first act, if it is none of recovery's, is the first of those left without them.
proof fn lemma_strip_first(a: Seq<Act>)
    requires
        a.len() > 0 && !crate::strip::is_rec(a[0]),
    ensures
        strip(a).len() > 0 && strip(a)[0] == crate::strip::blank(a[0]),
    decreases a.len(),
{
    if a.len() > 1 {
        lemma_strip_first(a.drop_last());
        assert(a.drop_last()[0] == a[0]);
    } else {
        assert(a.drop_last().len() == 0);
        assert(strip(a.drop_last()).len() == 0);
        assert(a.last() == a[0]);
    }
}

/// The paths to `x` have no ID, so none of the client's is left for `x`.
#[verifier::spinoff_prover]
proof fn lemma_at(h: Seq<Ev>, cfg: SpecConfig, new: SpecServer, w: World, c: ConnId, a: Seq<Act>, x: Addr, p: PathId)
    requires
        left_at(h, cfg, new, w, c, a, x, p),
        a.len() > 0 && a[0] is Opened,
        never_rebound(h, a),
        one_number(h, a),
        gives_well(h, a),
    ensures
        no_id_for(h, a, x),
{
    let (s, l) = (new.slots[c], w.ls[w.who[c]]);
    let (v, ps, b) = (s.q.h3s.conn, s.q.h3s.conn.paths.paths, l.acts);
    let (e, rc) = (v.cids.peer_cids.entries(), v.cids.peer_cids.received_cids());
    lemma_skel_says(h, a);
    lemma_skel_says(h, b);
    assert(never_rebound(h, b)) by {
        assert forall|y: Addr, z: Addr| #[trigger] one_id(h, b, y, z) implies y == z by {
            assert(one_id(h, a, y, z));
        }
    }
    assert(one_number(h, b)) by {
        assert forall|d: Seq<u8>| !#[trigger] twice_given(h, b, d) by {
            assert(!twice_given(h, a, d));
        }
    }
    assert(ps.wf() && v.cids.peer_cids.wf() && quic::rfc_conn::conn_tied(v)) by {
        reveal(quic::api::conn::conn_inv);
        reveal(quic::api_spec::conn_fed::trs_lawful);
    }
    assert(bare(frames_in(h, b)) == frames_of(rx_of(v.rx_log))) by {
        reveal(amp_told);
        crate::sent_ids::lemma_rx_frames(v.rx_log);
        assert(quictls::api_spec::qs_link::rx_pkts(v) =~= v.rx_log.map_values(|y: quic::api_spec::conn_view::RxPkt| y.p));
    }
    lemma_ids(h, a, b, v);
    assert(ids_kept(h, b, v, s.addrs)) by {
        assert forall|q: PathId| #[trigger] ps.has(q) && ps.path(q).dcid is Some implies addrs(h, b).contains(s.addrs[q]) by {}
        assert(quic::api_spec::p10a::ids_logged(ps, rc, false, v.out_log)) by {
            reveal(quic::api::conn::conn_inv);
        }
        reveal(quic::api_spec::p10a::ids_logged);
    }
    assert forall|q: PathId| #[trigger] ps.has(q) && s.addrs[q] == x implies ps.path(q).dcid is None by {
        assert(addrs_apart(s.addrs)) by {
            reveal(amp_told);
        }
        assert(s.addrs.contains_key(q));
    }
    assert(v.v_phase_spec() is Open);
    quic::rfc_conn::lemma_open_record(v);
    lemma_no_id(h, w.owner, w.who[c], new.hist.len() as int, b, s.q, s.addrs, x);
    lemma_no_id_skel(h, b, a, x);
}

/// The record of the client's IDs, of a client that gives well.
proof fn lemma_ids(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, v: SpecConn)
    requires
        gives_well(h, a),
        bare(frames_in(h, a)) == bare(frames_in(h, b)),
        bare(frames_in(h, b)) == frames_of(rx_of(v.rx_log)),
        v.hs.ids@.client_scid == first_scid(b),
        quic::rfc_conn::conn_tied(v),
        v.cids.peer_cids.wf(),
        !v.cids.peer_cids.zero_len_spec(),
        v.v_phase_spec() is Open,
    ensures
        ({
            let (e, rc) = (v.cids.peer_cids.entries(), v.cids.peer_cids.received_cids());
            &&& rc.dom().contains(0) ==> rc[0].0 == first_scid(b)
            &&& forall|i: int| 0 <= i < e.len() ==> (#[trigger] e[i]).1@.len() > 0
        }),
{
    let (q, cs) = (v.cids.peer_cids, v.hs.ids@.client_scid);
    let (e, rc) = (q.entries(), q.received_cids());
    let f = frames_in(h, a);
    assert(cs.len() > 0) by {
        reveal(quic::rfc_conn::q_tied);
        reveal(quic::rfc_cids::peer_tied);
    }
    assert forall|s: u64| #[trigger] rc.dom().contains(s) implies rc[s].0.len() > 0 && (s == 0 ==> rc[s].0 == cs) by {
        quic::rfc_dcids::lemma_record_given(v, s);
        let d = rc[s].0;
        let t = choose|t: Option<Seq<u8>>| #[trigger] quic::rfc_cids::gave(cs, frames_of(rx_of(v.rx_log)), s, d, t);
        if !(s == 0 && d == cs && t is None) {
            let i = choose|i: int| 0 <= i < bare(f).len() && t is Some && quic::rfc_cids::gives(#[trigger] bare(f)[i], s, d, t->0);
            assert(f[i].f == bare(f)[i]);
        }
    }
    q.lemma_recorded_held();
    assert forall|i: int| 0 <= i < e.len() implies (#[trigger] e[i]).1@.len() > 0 by {
        assert(rc.dom().contains(e[i].0) && rc[e[i].0].0 == e[i].1@);
    }
}

/// `no_id_for` of acts that a run has end with a path left with no ID.
pub proof fn lemma_noid_shown(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>)
    requires
        noid_shown(h, cfg, a),
        follows(a),
        never_rebound(h, a),
        one_number(h, a),
        gives_well(h, a),
    ensures
        no_id_for(h, a, ev_peer(h[a.last()->Opened_at])),
{
    let (run, units, k, c) = choose|run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId| server_ok_run(h, cfg, run, units) && #[trigger] noid_unit(
        h,
        run,
        units,
        k,
        c,
        a,
    );
    let p = lemma_left(h, cfg, run, units, k, c, a);
    lemma_at(h, cfg, run[k + 1], led_of(run, units, k + 1).0, c, a, ev_peer(h[a.last()->Opened_at]), p);
}

} // verus!
