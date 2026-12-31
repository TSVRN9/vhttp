//! The table of a connection a datagram makes is told (`met_table::table_told`, row mm-rec-paths); and at any view, a path that
//! a Handshake packet validated is one the acts have carry 1200 bytes (RFC 9000 §14.1).

#[allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, rx_at, slot_amp};
use crate::chal_dgram::acts_of;
#[cfg(verus_keep_ghost)]
use crate::exact::led_of;
#[cfg(verus_keep_ghost)]
use crate::lives::world_ok;
use crate::master::*;
use crate::met_paths::met_told;
use crate::met_table::{sends_home, table_told};
use crate::gone_paths::open_one;
use crate::slot_paths::addrs_apart;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::trs_lawful;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::{run_may, val_run};
use crate::strip::{blank, is_rec, strip};
use crate::theorem::*;
use crate::woven::{whole_of, wholes};
use quic::datagram::PathId;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{backed, hs_on};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;

verus! {

/// Stripped, `a` has each act of its own that is none of recovery's.
proof fn lemma_in_strip(a: Seq<Act>, i: int) -> (j: int)
    requires
        0 <= i < a.len(),
        !is_rec(a[i]),
    ensures
        0 <= j < strip(a).len(),
        strip(a)[j] == blank(a[i]),
    decreases a.len(),
{
    if i == a.len() - 1 {
        strip(a.drop_last()).len() as int
    } else {
        let d = a.drop_last();
        assert(d[i] == a[i]);
        lemma_in_strip(d, i)
    }
}

/// ... and each act stripped is one of them.
proof fn lemma_of_strip(a: Seq<Act>, j: int) -> (i: int)
    requires
        0 <= j < strip(a).len(),
    ensures
        0 <= i < a.len(),
        !is_rec(a[i]),
        strip(a)[j] == blank(a[i]),
    decreases a.len(),
{
    let d = a.drop_last();
    if !is_rec(a.last()) && j == strip(d).len() {
        a.len() - 1
    } else {
        let i = lemma_of_strip(d, j);
        assert(d[i] == a[i]);
        i
    }
}

/// Acts that strip alike opened the same packets, sent alike and forgot alike.
pub proof fn lemma_alike(a: Seq<Act>, b: Seq<Act>, i: int) -> (j: int)
    requires
        strip(a) == strip(b),
        0 <= i < a.len(),
        !is_rec(a[i]),
    ensures
        0 <= j < b.len(),
        blank(b[j]) == blank(a[i]),
{
    let k = lemma_in_strip(a, i);
    lemma_of_strip(b, k)
}

/// A path that a Handshake packet validated, at any view: the acts opened such a packet from its address.
pub proof fn lemma_valid_full(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, p: PathId, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].addrs.contains_key(p),
        0 <= e < tr(run[k].slots[c].q.h3s.conn.paths.paths, p).len(),
        tr(run[k].slots[c].q.h3s.conn.paths.paths, p)[e] is Validated,
    ensures
        carried_full(h, acts_of(run, units, k, c, k), run[k].slots[c].addrs[p]),
{
    let w = led_of(run, units, k).0;
    let (conn, m, j) = (run[k].slots[c].q.h3s.conn, run[k].slots[c].addrs, w.who[c]);
    crate::amps::lemma_amps_upto(h, cfg, run, units, k);
    assert(slot_amp(h, run[k], w, c)) by {
        reveal(amps_told);
    }
    let a = w.ls[j].acts;
    let ev = tr(conn.paths.paths, p)[e];
    assert(backed(conn.rx_log, p, ev) && 0 <= j < w.ls.len() && forall|v: int| 0 <= v < conn.rx_log.len() ==> rx_at(h, a, #[trigger] conn.rx_log[v], m)) by {
        reveal(amp_told);
        assert(crate::amps::ev_at(h, a, conn.rx_log, p, tr(conn.paths.paths, p)[e], m));
        crate::amps::lemma_amps_upto(h, cfg, run, units, k);
        crate::wrote::lemma_led_heard(h, cfg, run, units, k);
        reveal(world_ok);
        assert(w.who.dom().contains(c));
    }
    let v = choose|v: int| 0 <= v < conn.rx_log.len() && #[trigger] hs_on(conn.rx_log[v], p);
    assert(rx_at(h, a, conn.rx_log[v], m));
    let i = choose|i: int| 0 <= i < a.len() && crate::amps::is_hs_from(h, #[trigger] a[i], m[p]);
    let f = whole_of(run, units, k)[j];
    crate::woven::lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(strip(a) == strip(f)) by {
        reveal(wholes);
        assert(strip(whole_of(run, units, k)[j]) == strip(w.ls[j].acts));
    }
    let z = lemma_alike(a, f, i);
    assert(f[z] matches Act::Opened { at, p: q, .. } && q.kind is Handshake && ev_peer(h[at]) == m[p]);
    assert(acts_of(run, units, k, c, k) == f) by {
        reveal(acts_of);
    }
}

/// Of the slot: its table keeps its invariant, has an address for each path, and no path has sent a challenge.
#[verifier::spinoff_prover]
proof fn lemma_born_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !led_of(run, units, k).0.who.contains_key(c),
        open_one(run, units, k + 1, c),
        run[k + 1].slots.contains_key(c),
        !run[k].slots.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
        run.len() == units.len() + 1,
    ensures
        ({
            let (ps, m) = (run[k + 1].slots[c].q.h3s.conn.paths.paths, run[k + 1].slots[c].addrs);
            &&& ps.wf()
            &&& addrs_apart(m)
            &&& forall|q: PathId| #[trigger] ps.has(q) <==> m.contains_key(q)
            &&& forall|q: PathId, i: int| ps.ever(q) && 0 <= i < tr(ps, q).len() ==> !((#[trigger] tr(ps, q)[i]) is Asked)
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k + 1).0;
    let (conn, m, j) = (run[k + 1].slots[c].q.h3s.conn, run[k + 1].slots[c].addrs, w.who[c]);
    let ps = conn.paths.paths;
    crate::chal_run::lemma_chal_born(h, cfg, run, units, k, c);
    assert(addrs_apart(m)) by {
        crate::amps::lemma_amps_upto(h, cfg, run, units, k + 1);
        assert(slot_amp(h, run[k + 1], w, c)) by {
            reveal(amps_told);
        }
        reveal(amp_told);
    }
    assert(trs_lawful(conn)) by {
        crate::credit::lemma_step_of(h, cfg, run, units, k);
        assert(unit_ok(run[k], units[k], run[k + 1])) by {
            reveal(crate::credit::step_of);
        }
        crate::paths_valid::lemma_unit_lawful(run[k], units[k], run[k + 1], c);
    }
    assert(ps.wf()) by {
        reveal(trs_lawful);
    }
    assert forall|q: PathId| #[trigger] ps.has(q) <==> m.contains_key(q) by {
        crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k + 1);
        reveal(crate::slot_paths::slots_on_paths);
        assert(crate::slot_paths::slot_on_paths(run[k + 1].slots[c]));
        quic::api_spec::conn_paths::lemma_conn_paths(conn);
        assert(m.dom().contains(q) == m.contains_key(q));
    }
}

/// Its acts send nothing and forget nothing.
#[verifier::spinoff_prover]
proof fn lemma_born_quiet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !led_of(run, units, k).0.who.contains_key(c),
        open_one(run, units, k + 1, c),
        run[k + 1].slots.contains_key(c),
        !run[k].slots.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
        run.len() == units.len() + 1,
    ensures
        forall|n: int| 0 <= n < acts_of(run, units, k + 1, c, k + 1).len() ==> !((#[trigger] acts_of(run, units, k + 1, c, k + 1)[n]) is Sent)
            && !(acts_of(run, units, k + 1, c, k + 1)[n] is Dropped),
{
    hide(server_ok_run);
    let w = led_of(run, units, k + 1).0;
    let j = w.who[c];
    crate::chal_run::lemma_chal_born(h, cfg, run, units, k, c);
    let a = w.ls[j].acts;
    crate::amps::lemma_amps_upto(h, cfg, run, units, k + 1);
    assert(slot_amp(h, run[k + 1], w, c)) by {
        reveal(amps_told);
    }
    assert(crate::amps::no_drop(a)) by {
        reveal(amp_told);
    }
    assert(0 <= j < w.ls.len()) by {
        crate::wrote::lemma_led_heard(h, cfg, run, units, k + 1);
        reveal(world_ok);
        assert(w.who.dom().contains(c));
    }
    let f = whole_of(run, units, k + 1)[j];
    crate::woven::lemma_wholes_upto(h, cfg, run, units, k + 1, k + 1);
    assert(strip(f) == strip(a)) by {
        reveal(wholes);
        assert(strip(whole_of(run, units, k + 1)[j]) == strip(w.ls[j].acts));
    }
    assert forall|n: int| 0 <= n < f.len() implies !((#[trigger] f[n]) is Sent) && !(f[n] is Dropped) by {
        if f[n] is Sent || f[n] is Dropped {
            let z = lemma_alike(f, a, n);
            assert(!(a[z] is Sent) && !(a[z] is Dropped));
        }
    }
    assert(acts_of(run, units, k + 1, c, k + 1) == f) by {
        reveal(acts_of);
    }
}

/// One of its paths.
#[verifier::spinoff_prover]
proof fn lemma_born_path(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, q: PathId, f: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
        f == acts_of(run, units, k + 1, c, k + 1),
        forall|n: int| 0 <= n < f.len() ==> !((#[trigger] f[n]) is Sent),
        run[k + 1].slots[c].q.h3s.conn.paths.paths.wf(),
        run[k + 1].slots[c].q.h3s.conn.paths.paths.has(q),
        run[k + 1].slots[c].addrs.contains_key(q),
        forall|i: int| 0 <= i < tr(run[k + 1].slots[c].q.h3s.conn.paths.paths, q).len() ==> !((#[trigger] tr(
            run[k + 1].slots[c].q.h3s.conn.paths.paths, q)[i]) is Asked),
    ensures
        met_told(h, f, run[k + 1].slots[c].q.h3s.conn.paths.paths.path(q), run[k + 1].slots[c].addrs[q]),
{
    hide(server_ok_run);
    let (ps, m) = (run[k + 1].slots[c].q.h3s.conn.paths.paths, run[k + 1].slots[c].addrs);
    ps.lemma_wf();
    assert(ps.ever(q));
    let t = ps.path(q).amp_trace;
    assert(tr(ps, q) == t);
    assert(run_may(t)) by {
        assert(quic::path::path_ok(ps.path(q)));
        reveal(quic::api_spec::path_run::path_ran);
    }
    assert forall|i: int| 0 <= i < t.len() implies !((#[trigger] t[i]) is Asked) by {
        assert(!(tr(ps, q)[i] is Asked));
    }
    if val_run(t).mtu_ok {
        let none = Seq::<AmpEv>::empty();
        assert(!val_run(none).mtu_ok) by {
            reveal_with_fuel(val_run, 1);
        }
        crate::met_units::lemma_wide_new(none, t);
        let e = choose|e: int| 0 <= e < t.len() && #[trigger] crate::met_units::widens(t, e);
        crate::met_table::lemma_never_asked(t, e);
        lemma_valid_full(h, cfg, run, units, k + 1, c, q, e);
    }
    // nothing was sent anywhere
    let none = Map::<PathId, Addr>::empty();
    assert(sends_home(h, f, none));
    assert(!none.contains_value(m[q]));
    crate::met_table::lemma_met_fresh(h, f, none, ps.path(q), m[q]);
}

/// The connection the `k`th unit made: it sent nothing, so its table is told.
pub proof fn lemma_table_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !led_of(run, units, k).0.who.contains_key(c),
        open_one(run, units, k + 1, c),
        run[k + 1].slots.contains_key(c),
        !run[k].slots.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
        run.len() == units.len() + 1,
    ensures
        table_told(h, acts_of(run, units, k + 1, c, k + 1), run[k + 1].slots[c].q.h3s.conn.paths.paths, run[k + 1].slots[c].addrs),
{
    hide(server_ok_run);
    let f = acts_of(run, units, k + 1, c, k + 1);
    let (ps, m) = (run[k + 1].slots[c].q.h3s.conn.paths.paths, run[k + 1].slots[c].addrs);
    lemma_born_slot(h, cfg, run, units, k, c);
    lemma_born_quiet(h, cfg, run, units, k, c);
    assert(sends_home(h, f, m));
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies met_told(h, f, ps.path(q), m[q]) by {
        assert(ps.has(q));
        ps.lemma_wf();
        assert(ps.ever(q));
        lemma_born_path(h, cfg, run, units, k, c, q, f);
    }
}

} // verus!
