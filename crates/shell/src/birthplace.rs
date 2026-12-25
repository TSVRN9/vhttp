//! RFC 9000 §9: path 0 of a slot is the address its life's first datagram came from, and the handshake stays there (`why_run::led_ok`). So a
//! packet of the handshake that came on another path came from another address (master clause E4). And no path that a slot has room for is refused
//! by its connection (`quic::api_spec::refusals::dropped_for`, `no_room`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, lemma_amps_upto, slot_amp};
use crate::dropped::*;
use crate::exact::*;
use crate::heard::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::slot_paths::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_fed::trs_lawful;
use quic::api_spec::conn_paths::{conn_paths, lemma_conn_paths};
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::evict::{path_slot, slot_free};
use quic::datagram::PathId;
use quic::path::MAX_PATHS;
use quic::route::ConnId;

verus! {

/// Path 0 of slot `c` is where the life it leads began.
pub open spec fn home_at(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId) -> bool {
    s.slots[c].addrs.contains_key(0) && s.slots[c].addrs[0] == ev_peer(h[born(w.ls[w.who[c]])])
}

#[verifier::opaque]
pub open spec fn homes(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> home_at(h, s, w, c)
}

/// The addresses of a slot that the unit found only grow.
#[verifier::spinoff_prover]
proof fn lemma_addrs_on(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.slots[c].q.h3s.conn.rs is Some,
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        crate::recs::addrs_grew(old.slots[c].addrs, new.slots[c].addrs),
{
    if u is Transmit && u->Transmit_slot == c {
        assert(sent_ok(old, c, u->Transmit_now, new));
    } else {
        crate::recs::lemma_slot_on(old, u, new, c);
    }
}

/// The slot a unit made.
#[verifier::spinoff_prover]
proof fn lemma_addrs_new(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
    ensures
        u is Datagram,
        new.slots[c].addrs == Map::<PathId, Addr>::empty().insert(0, u->Datagram_from),
        old.hist.len() < new.hist.len(),
        new.hist[old.hist.len() as int] is Recv && ev_peer(new.hist[old.hist.len() as int]) == u->Datagram_from,
{
    let _ = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(dispatch_ok(old, d, from, now, rnd, new));
    assert(accepted(old, d, from, now, rnd, new));
}

/// One unit.
#[verifier::spinoff_prover]
proof fn lemma_homes_unit(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        amps_told(h, old, w),
        world_ok(old, w),
        world_ok(new, w2),
        grows(w.ls, w2.ls),
        sends_new(old, new, w, w2),
        new.hist.is_prefix_of(h),
        homes(h, old, w),
    ensures
        homes(h, new, w2),
{
    hide(unit_ok);
    reveal(homes);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies home_at(h, new, w2, c) by {
        assert(new.slots.dom().contains(c));
        if w.who.contains_key(c) {
            assert(old.slots.dom().contains(c));
            assert(home_at(h, old, w, c));
            assert(old.slots[c].q.h3s.conn.rs is Some) by {
                reveal(amps_told);
                assert(slot_amp(h, old, w, c));
                reveal(amp_told);
            }
            lemma_addrs_on(old, u, new, c);
            let (l, m) = (w.ls[w.who[c]], w2.ls[w2.who[c]]);
            assert(life_grows(l, m));
            assert(ticks_ok(old.hist, l));
            assert(m.acts.take(l.acts.len() as int)[0] == l.acts[0]);
        } else {
            assert(!old.slots.dom().contains(c)) by {
                assert(!w.who.dom().contains(c));
            }
            lemma_addrs_new(old, u, new, c);
            assert(begun_as(old, w2.ls[w2.who[c]]));
            assert(h[old.hist.len() as int] == new.hist[old.hist.len() as int]);
        }
    }
}

proof fn lemma_unit_sound(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        unit_turn(run[i], units[i]),
        run[i + 1].hist.is_prefix_of(h),
{
    crate::taken::lemma_prefix(h, cfg, run, units, i + 1);
    assert(unit_turn(run[i], units[i]));
}

/// At every view.
#[verifier::spinoff_prover]
pub proof fn lemma_homes(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        homes(h, run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(homes);
    } else {
        let i = k - 1;
        lemma_homes(h, cfg, run, units, i);
        lemma_unit_sound(h, cfg, run, units, i);
        lemma_led_step(h, cfg, run, units, i);
        lemma_amps_upto(h, cfg, run, units, i);
        lemma_homes_unit(h, run[i], units[i], run[k], led_of(run, units, i).0, led_of(run, units, k).0);
    }
}

/// A packet on another path than the first came from another address than the life's first datagram.
pub proof fn lemma_not_home(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId, from: Addr, path: PathId, new: SpecSlot)
    requires
        homes(h, s, w),
        w.who.contains_key(c),
        path_of(s.slots[c], from, path, new),
        path != 0,
        addrs_apart(s.slots[c].addrs),
    ensures
        from != ev_peer(h[born(w.ls[w.who[c]])]),
{
    reveal(homes);
    assert(home_at(h, s, w, c));
    let m = s.slots[c].addrs;
    if m.contains_key(path) {
        assert(m[path] != m[0]);
    } else {
        assert(m[0] != from);
    }
}

// ---- room for a path ------------------------------------------------------------------------------------------------------

/// Paths below `MAX_PATHS` without `path` are fewer than `MAX_PATHS`.
proof fn lemma_few(s: Seq<PathId>, path: PathId)
    requires
        s.no_duplicates(),
        path < MAX_PATHS,
        forall|p: PathId| #[trigger] s.contains(p) ==> p < MAX_PATHS && p != path,
    ensures
        s.len() < MAX_PATHS,
{
    s.unique_seq_to_set();
    let t = s.map_values(|p: PathId| p as int);
    assert(t.no_duplicates());
    t.unique_seq_to_set();
    let u = vstd::set_lib::set_int_range(0, MAX_PATHS as int);
    vstd::set_lib::lemma_int_range(0, MAX_PATHS as int);
    t.to_set_ensures();
    assert(t.to_set().subset_of(u.remove(path as int))) by {
        assert forall|i: int| t.to_set().contains(i) implies u.remove(path as int).contains(i) by {
            assert(t.contains(i));
            let j = choose|j: int| 0 <= j < t.len() && t[j] == i;
            assert(s.contains(s[j]));
        }
    }
    vstd::set_lib::lemma_len_subset(t.to_set(), u.remove(path as int));
}

/// A slot whose paths are its connection's has room for a path it does not hold.
#[verifier::spinoff_prover]
pub proof fn lemma_room_for(q: quictls::api_spec::qs_view::SpecQuicServer, addrs: Map<PathId, Addr>, path: PathId)
    requires
        addrs.dom() == conn_paths(q.v_conn_spec()),
        addrs_apart(addrs),
        slot_fit(q),
        forall|p: PathId| #[trigger] q.h3s.conn.paths.paths.ever(p) ==> addrs.contains_key(p),
        path < MAX_PATHS,
    ensures
        !quic::conn::no_room(q.h3s.conn, path),
{
    let c = q.h3s.conn;
    let ps = c.paths.paths;
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(c, path);
    lemma_conn_paths(c);
    if !ps.has(path) {
        assert(ps.wf()) by {
            reveal(slot_fit);
            reveal(trs_lawful);
        }
        assert forall|p: PathId| #[trigger] ps.has(p) implies p < MAX_PATHS && p != path by {
            assert(conn_paths(c).contains(p));
            assert(addrs.dom().contains(p));
            assert(addrs.contains_key(p));
        }
        assert forall|p: PathId| #[trigger] ps.ids().contains(p) implies p < MAX_PATHS && p != path by {
            assert(ps.has(p));
        }
        ps.lemma_wf();
        lemma_few(ps.ids(), path);
        assert(path_slot(path) == path) by (nonlinear_arith)
            requires
                path < 4,
                path_slot(path) == path % 4,
        ;
        assert forall|p: PathId| #[trigger] ps.has(p) implies path_slot(p) != path_slot(path) by {
            assert(p % 4 == p) by (nonlinear_arith)
                requires
                    p < 4,
            ;
        }
        assert(slot_free(ps, path_slot(path)));
        assert(path <= quic::api_spec::evict::path_id_max());
        if ps.next_id(path) > 0 {
            ps.lemma_next_used(path);
            let n = (ps.next_id(path) - 1) as u64;
            if ps.ever(u64::MAX) {
                assert(addrs.contains_key(u64::MAX));
            }
            assert(addrs.contains_key(n));
            assert(n == path);
            assert(conn_paths(c).contains(n));
        }
    }
}

pub proof fn lemma_room(s: SpecSlot, path: PathId)
    requires
        slot_on_paths(s),
        addrs_apart(s.addrs),
        slot_sound(s.q),
        forall|p: PathId| #[trigger] s.q.h3s.conn.paths.paths.ever(p) ==> s.addrs.contains_key(p),
        path < MAX_PATHS,
    ensures
        !quic::conn::no_room(s.q.h3s.conn, path),
{
    lemma_sound_fit(s.q);
    lemma_room_for(s.q, s.addrs, path);
}

} // verus!
