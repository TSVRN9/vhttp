//! `path_kept` of every life of a run, for a connection that stays where it was: `Act::Path` right after a packet names another address than
//! the packet would have the connection at, and where that is the one it was at before, nothing of use could be sent to the new one: too
//! small, or no connection ID left (`all_stayed`; RFC 9000 §9.3, §9.5, §14.2; carryover mm-path-act). `stayed.rs` and `no_id.rs` have why.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, slot_amp, lemma_log_kinds, lemma_unit_still, unsent_from};
use crate::exact::*;
use crate::h3_told::{is_said, lemma_moved, said_on, says};
use crate::heard::{kept, raw1, told_by};
use crate::credit::bare;
use crate::heard_step::{heard_ok, slot_told};
use crate::home_full::{goes_on, lemma_on_put_all, lemma_on_woven, puts_all, steps_all};
use crate::home_unit::{acts_as, hears};
use crate::judged_run::*;
use crate::kept_paths::paths_kept;
use crate::lapsed_run::*;
use crate::lawful::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::path_told::{lemma_followed_off, lemma_pathed_hist, lemma_same_peer, paths_named, unsaid};
use crate::pathed::*;
use crate::proved::*;
use crate::path_told::{lemma_new_acts, lemma_only_new, lemma_unit_ix, lemma_woven_quiet};
use crate::proved_fed::*;
use crate::proved_run::*;
use crate::proved_sent::*;
use crate::proved_step::lemma_fed_proved;
use crate::roads::*;
use crate::slot_paths::{addrs_apart, slot_on_paths, slots_on_paths};
use crate::sent_on::{lemma_tx_acts, tx_facts};
use crate::strip::*;
use crate::theorem::*;
use crate::waited::*;
use crate::sent_on::lemma_run_is;
use crate::went_back::*;
use crate::went_back_run::*;
use crate::stayed::*;
use crate::no_id::*;
use crate::birthplace::*;
use crate::excused_run::{lemma_view_known, view_known};
use crate::proved_unit::*;
use crate::wrote::leader;
use crate::waited_run::*;
use crate::answered::*;
use crate::woven::*;
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_paths, ids_spent, lemma_conn_paths, reaches};
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{ahead, tr, tr_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::echoes::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_left::unexpired;
use quic::api_spec::path_run::*;
use quic::datagram::{PathId, SpecPlain};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::path::{timed, usable};
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::qs_acts::got_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quictls::followed::*;
use quictls::glue::TlsCall;
use quictls::path_still::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::*;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// The server can send nothing of use to `x` (`master::unusable`, of the acts alone).
#[verifier::opaque]
pub open spec fn unfit(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    no_id_for(h, a, x) || too_small(h, a, x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# If the recipient has no unused
//# connection IDs from the peer, it will not be able to send anything on
//# the new path until the peer provides one; see Section 9.5.
/// If act `n` of `f` follows a packet and says where the connection is, that is not where the packet would have it; and if it is where the
/// connection was before the packet, the other address is `unfit`.
#[verifier::opaque]
pub open spec fn stay_on(h: Seq<Ev>, f: Seq<Act>, n: int) -> bool {
    f[n] matches Act::Path { to } ==> n > 0 && f[n - 1] is Opened ==> {
        let x = on_path(h, f.take(n));
        n > 1 && to != x && (to == on_path(h, f.take(n - 1)) ==> unfit(h, f.take(n), x))
    }
}

#[verifier::opaque]
pub open spec fn all_stayed(h: Seq<Ev>, f: Seq<Act>) -> bool {
    forall|n: int| 0 <= n < f.len() ==> #[trigger] stay_on(h, f, n)
}

/// More acts, which keep the rule.
proof fn lemma_stay_more(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>)
    requires
        b.is_prefix_of(g),
        all_stayed(h, b),
        forall|n: int| b.len() <= n < g.len() ==> #[trigger] stay_on(h, g, n),
    ensures
        all_stayed(h, g),
{
    reveal(all_stayed);
    assert forall|n: int| 0 <= n < g.len() implies #[trigger] stay_on(h, g, n) by {
        if n < b.len() {
            assert(stay_on(h, b, n));
            lemma_cut(b, g, n);
            if n > 0 {
                lemma_cut(b, g, n - 1);
            }
            reveal(stay_on);
        }
    }
}

/// An act that is none.
proof fn lemma_stay_none(h: Seq<Ev>, f: Seq<Act>, n: int)
    requires
        !(f[n] is Path) || !(f[n - 1] is Opened),
    ensures
        stay_on(h, f, n),
{
    reveal(stay_on);
}

// =====================================================================================================================
// What the connection is by
// =====================================================================================================================

/// Of each open connection that quic keeps so, what `no_id.rs` goes by.
#[verifier::opaque]
pub open spec fn ids_known(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open && inv_kept(s.slots[c].q.h3s.conn) ==> slot_ids(h, s, w, c)
}

pub open spec fn slot_ids(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId) -> bool {
    id_facts(h, w.owner, w.who[c], s.hist.len() as int, w.ls[w.who[c]].acts, s.slots[c].q, s.slots[c].addrs)
}

/// The life of a slot at a view.
#[verifier::spinoff_prover]
proof fn lemma_slot_ids(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, c: ConnId)
    requires
        w.who.contains_key(c) && s.slots.contains_key(c),
        view_known(h, cfg, w.ls[w.who[c]], s.slots[c]),
        homes(h, s, w),
        amps_told(h, s, w),
        laws(s),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open && inv_kept(s.slots[c].q.h3s.conn),
    ensures
        slot_ids(h, s, w, c),
{
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    let (v, m) = (q.h3s.conn, s.slots[c].addrs);
    assert(slot_amp(h, s, w, c)) by {
        reveal(amps_told);
    }
    assert(home_at(h, s, w, c)) by {
        reveal(homes);
    }
    assert(trs_lawful(v)) by {
        reveal(laws);
    }
    assert(conn_inv(v)) by {
        reveal(inv_kept);
    }
    reveal(view_known);
    assert(l.acts[0] is Opened) by {
        reveal(told_by);
        reveal(crate::heard::acts_in);
        reveal(quictls::api_spec::tls_broke::clean);
        if l.acts[0] is Refused {
            crate::ends_on::lemma_refused_log(h, l.acts, q.log, 0);
        }
    }
    assert(v.hs.ids@.client_scid == first_scid(l.acts)) by {
        reveal(told_by);
        reveal(crate::why_run::first_rx);
        assert(kept(raw1(h, l.acts[0]))) by {
            reveal(crate::heard::acts_in);
        }
        crate::tls_judged::lemma_scid_first(h, l.acts, q.log);
        reveal(quictls::why_known::why_told);
        reveal(quictls::api_spec::qs_link::ends_told);
    }
    crate::sent_ids::lemma_rx_frames(v.rx_log);
    assert(bare(frames_in(h, l.acts)) == quictls::api_spec::qs_credit::plain_frames(rx_pkts(v))) by {
        reveal(amp_told);
    }
    reveal(id_facts);
}

/// At every view of a run.
#[verifier::spinoff_prover]
proof fn lemma_ids_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        laws(run[k]),
    ensures
        ids_known(h, run[k], led_of(run, units, k).0),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    crate::amps::lemma_amps_upto(h, cfg, run, units, k);
    lemma_homes(h, cfg, run, units, k);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open && inv_kept(s.slots[c].q.h3s.conn) implies slot_ids(
        h, s, w, c) by {
        assert(w.who.dom().contains(c));
        assert(s.slots.contains_key(c));
        lemma_view_known(h, cfg, run, units, k, c);
        lemma_slot_ids(h, cfg, s, w, c);
    }
    reveal(ids_known);
}

/// A unit that heard a packet leaves the connection as quic keeps them.
#[verifier::spinoff_prover]
proof fn lemma_inv_heard(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        hears(old, u, new, c),
    ensures
        inv_kept(new.slots[c].q.h3s.conn),
{
    reveal(hears);
    let (s, n) = (old.slots[c], new.slots[c]);
    if let Unit::Datagram { d, from, now, rnd } = u {
        assert(dispatch_ok(old, d, from, now, rnd, new));
        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
            path_of(s, from, path, n) && #[trigger] receive_step(s.q, d, path, now, rnd, n.q, ev);
        reveal(receive_step);
    } else {
        crate::home_unit::lemma_pumped_is(old, u, new);
        reveal(pump_step);
    }
}

// =====================================================================================================================
// The unit
// =====================================================================================================================

/// Where the act stands: the unit's last packet is right before it, and the connection is not where the acts before it say.
#[verifier::spinoff_prover]
proof fn lemma_said_after(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed, n: int)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        hears_on(u, new, w, w2, c),
        w2.who[c] == w.who[c],
        f.b == fs[w.who[c]] && f.g == whole_next(old, u, new, w, w2, fs)[w.who[c]],
        f.x == old.slots[c].q.h3s.conn && f.m == old.slots[c].addrs,
        fed_more(h, f),
        f.b.len() <= n < f.g.len(),
        f.g[n] is Path && f.g[n - 1] is Opened,
    ensures
        hears(old, u, new, c),
        0 < f.b.len() < n && f.b == f.g.take(f.b.len() as int),
        f.g[n] == (Act::Path { to: road(new, c) }) && on_path(h, f.g.take(n)) != road(new, c),
        forall|i: int| f.b.len() <= i < n ==> !((#[trigger] f.g[i]) is Path),
        so_far(f.g, f.g.take(n)),
{
    hide(lapses);
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    lemma_new_woven(old, u, new, w, w2, fs, h, c);
    lemma_new_opened(old, u, new, w, w2, fs, h, c);
    let (b, g, k) = (f.b, f.g, f.b.len() as int);
    let a = unpathed(old, u, new, w, w2, fs, c);
    assert(b.len() > 0) by {
        reveal(paths_named);
        reveal(fed_told);
    }
    assert(act_by(h, f, n)) by {
        reveal(acts_by);
    }
    assert(hears(old, u, new, c));
    assert(!(u is Timer)) by {
        reveal(hears);
    }
    lemma_lapses_none(old, u, new, c);
    assert(unsaid(a, k));
    assert(on_road(old, new, c)) by {
        if !on_road(old, new, c) {
            assert(g == a);
            assert(!is_silent(a[n]));
        }
    }
    let (from, to) = (road(old, c), road(new, c));
    assert forall|i: int| 0 <= i < a.len() && k <= i && (#[trigger] a[i]) is Opened implies ev_peer(new.hist[a[i]->Opened_at]) == ev_peer(h[a[i]->Opened_at]) by {
        lemma_unit_ix(old, u, new, w, c);
        lemma_same_peer(h, new.hist, unit_ix(old, u, w, c));
    }
    lemma_pathed_hist(new.hist, h, a, k, ISet::empty(), from, to);
    reveal(pathed);
    assert(g == followed(h, a, k, from, to));
    assert(on_path(h, a.take(k)) == from) by {
        reveal(ends_named);
    }
    lemma_followed_off(h, a, k, from, to, n);
    lemma_quiet_whole(h, old, u, new, w, w2, fs, c);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_kept_all(h, old, u, new, w, w2, fs, c);
    let t = g.take(n);
    assert(g.take(t.len() as int) =~= t);
    assert forall|i: int| n <= i < g.len() implies !((#[trigger] g[i]) is Opened) && !(g[i] is Lapsed) && !(g[i] is Dropped) && !(g[i] is Sent) by {
        if i != n {
            assert(!is_silent(g[i]));
        }
    }
    reveal(so_far);
}

/// The path to the address the packet came from.
#[verifier::spinoff_prover]
proof fn lemma_shut_path(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed, n: int) -> (p: PathId)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        hears_on(u, new, w, w2, c),
        w2.who[c] == w.who[c],
        f.b == fs[w.who[c]] && f.g == whole_next(old, u, new, w, w2, fs)[w.who[c]],
        f.y == new.slots[c].q.h3s.conn && f.m2 == new.slots[c].addrs,
        f.b.len() < n < f.g.len(),
        hears(old, u, new, c),
        f.g[n - 1] is Opened,
        n > 1,
        on_path(h, f.g.take(n)) != road(new, c) && on_path(h, f.g.take(n - 1)) == road(new, c),
    ensures
        on_addr(f.m2, p, on_path(h, f.g.take(n))),
        !reaches(f.y.paths.paths, p) && (f.y.paths.paths.path(p).mtu_failed || ids_spent(f.y.cids.peer_cids.entries())),
{
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    let (g, t) = (f.g, f.g.take(n));
    assert(t.last() == g[n - 1] && t.drop_last() =~= g.take(n - 1));
    assert(follows(t));
    let x = on_path(h, t);
    assert(x == ev_peer(h[g[n - 1]->Opened_at]));
    lemma_new_opened(old, u, new, w, w2, fs, h, c);
    lemma_unit_ix(old, u, new, w, c);
    lemma_same_peer(h, new.hist, unit_ix(old, u, w, c));
    assert(x == ev_peer(new.hist[g[n - 1]->Opened_at]));
    lemma_road_unit(h, cfg, old, u, new, w, w2, fs, c, n);
    assert(shut(new.slots[c], x));
    let p = choose|p: PathId| #[trigger] new.slots[c].addrs.contains_key(p) && new.slots[c].addrs[p] == x;
    p
}

/// No connection ID was left for it.
#[verifier::spinoff_prover]
proof fn lemma_none_left(h: Seq<Ev>, o: Map<int, int>, j: int, z: int, a: Seq<Act>, g: Seq<Act>, n: int, q: SpecQuicServer, m: Map<PathId, Addr>, x: Addr, p: PathId)
    requires
        id_facts(h, o, j, z, a, q, m),
        on_addr(m, p, x) && q.h3s.conn.paths.paths.has(p) && p != q.h3s.conn.paths.paths.active_spec(),
        !reaches(q.h3s.conn.paths.paths, p) && !q.h3s.conn.paths.paths.path(p).mtu_failed,
        ids_spent(q.h3s.conn.cids.peer_cids.entries()),
        strip(a) == strip(g) && starts(a) && starts(g) && a.len() > 0,
        so_far(g, g.take(n)),
        0 < n <= g.len(),
    ensures
        no_id_for(h, g.take(n), x),
{
    let k = lemma_no_id(h, o, j, z, a, q, m, x, p);
    lemma_talk_strip(h, a, g);
    lemma_aside_same(h, a, g, x, k);
    assert(mere(g, n)) by {
        reveal(so_far);
    }
    lemma_talk_mere(h, g, n);
    lemma_aside_same(h, g, g.take(n), x, k);
}

/// What `proved_fed.rs` says of the unit.
#[verifier::spinoff_prover]
proof fn lemma_stay_fed(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId) -> (f: Fed)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        hears_on(u, new, w, w2, c),
    ensures
        fed_is(old, u, new, w, w2, fs, c, f),
        fed_more(h, f),
        w2.who[c] == w.who[c],
{
    hide(fed_more);
    hide(lapses);
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    let f = lemma_waited_fed(h, cfg, old, u, new, w, w2, fs, c);
    lemma_fed_whole(h, old, u, new, w, w2, fs, c, f);
    f
}

/// The act that says that the connection stayed.
#[verifier::spinoff_prover]
proof fn lemma_stay_said(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, g: Seq<Act>, n: int)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        all_proved(h, old, w, fs) && all_proved(h, new, w2, whole_next(old, u, new, w, w2, fs)),
        ids_known(h, new, w2),
        hears_on(u, new, w, w2, c),
        g == whole_next(old, u, new, w, w2, fs)[w.who[c]],
        fs[w.who[c]].len() <= n < g.len(),
        g[n] is Path && g[n - 1] is Opened,
    ensures
        stay_on(h, g, n),
{
    let f = lemma_stay_fed(h, cfg, old, u, new, w, w2, fs, c);
    lemma_said_after(h, old, u, new, w, w2, fs, c, f, n);
    let (x, to) = (on_path(h, g.take(n)), road(new, c));
    if to == on_path(h, g.take(n - 1)) {
        let p = lemma_shut_path(h, cfg, old, u, new, w, w2, fs, c, f, n);
        lemma_stay_off(h, old, u, new, w, w2, fs, c, f, n, p);
        lemma_stay_shut(h, old, u, new, w, w2, fs, c, f, n, p);
    }
    reveal(stay_on);
}

/// What `stayed.rs` asks of the act.
#[verifier::spinoff_prover]
proof fn lemma_stay_off(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed, n: int, p: PathId)
    requires
        all_proved(h, old, w, fs) && all_proved(h, new, w2, whole_next(old, u, new, w, w2, fs)),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        fed_is(old, u, new, w, w2, fs, c, f),
        fed_more(h, f),
        0 < f.b.len() < n < f.g.len(),
        f.g[n] == (Act::Path { to: road(new, c) }) && f.g[n - 1] is Opened,
        on_path(h, f.g.take(n)) != road(new, c) && on_path(h, f.g.take(n - 1)) == road(new, c),
        forall|i: int| f.b.len() <= i < n ==> !((#[trigger] f.g[i]) is Path),
        so_far(f.g, f.g.take(n)),
        on_addr(f.m2, p, on_path(h, f.g.take(n))),
    ensures
        kept_off(h, f, n, on_path(h, f.g.take(n)), road(new, c), p),
        p != f.y.paths.paths.active_spec(),
{
    assert(f.x.v_phase_spec() is Open && fed_told(h, f) && ends_named(h, f)) by {
        reveal(fed_more);
        reveal(fed_told);
    }
    assert(conn_proved(h, f.x, f.m, f.b) && conn_proved(h, f.y, f.m2, f.g)) by {
        reveal(all_proved);
    }
    assert(on_path(h, f.g) == road(new, c)) by {
        reveal(ends_named);
    }
    reveal(kept_off);
}

/// The life with loss recovery's acts is the slot's.
#[verifier::spinoff_prover]
proof fn lemma_stay_ids(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, g: Seq<Act>, n: int, x: Addr, p: PathId)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        ids_known(h, new, w2),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        hears(old, u, new, c),
        g == whole_next(old, u, new, w, w2, fs)[w2.who[c]],
        0 < n <= g.len(),
        so_far(g, g.take(n)),
        on_addr(new.slots[c].addrs, p, x) && new.slots[c].q.h3s.conn.paths.paths.has(p) && p != new.slots[c].q.h3s.conn.paths.paths.active_spec(),
        !reaches(new.slots[c].q.h3s.conn.paths.paths, p) && !new.slots[c].q.h3s.conn.paths.paths.path(p).mtu_failed,
        ids_spent(new.slots[c].q.h3s.conn.cids.peer_cids.entries()),
    ensures
        no_id_for(h, g.take(n), x),
{
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    lemma_inv_heard(old, u, new, c);
    assert(slot_ids(h, new, w2, c)) by {
        reveal(ids_known);
    }
    let j = w2.who[c];
    let l = w2.ls[j];
    assert(0 <= j < w2.ls.len());
    assert(strip(g) == strip(l.acts) && starts(g)) by {
        reveal(wholes);
    }
    assert(l.acts.len() > 0 && starts(l.acts)) by {
        reveal(id_facts);
    }
    lemma_none_left(h, w2.owner, j, new.hist.len() as int, l.acts, g, n, new.slots[c].q, new.slots[c].addrs, x, p);
}

#[verifier::spinoff_prover]
proof fn lemma_stay_shut(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed, n: int, p: PathId)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        ids_known(h, new, w2),
        hears_on(u, new, w, w2, c),
        hears(old, u, new, c),
        w2.who[c] == w.who[c],
        fed_is(old, u, new, w, w2, fs, c, f),
        0 < n < f.g.len(),
        so_far(f.g, f.g.take(n)),
        kept_off(h, f, n, on_path(h, f.g.take(n)), road(new, c), p),
        on_addr(f.m2, p, on_path(h, f.g.take(n))),
        p != f.y.paths.paths.active_spec(),
        !reaches(f.y.paths.paths, p) && (f.y.paths.paths.path(p).mtu_failed || ids_spent(f.y.cids.peer_cids.entries())),
    ensures
        unfit(h, f.g.take(n), on_path(h, f.g.take(n))),
{
    let x = on_path(h, f.g.take(n));
    lemma_slot_lawful(h, old, u, new, w, w2, fs, c);
    lemma_as_path(f.y, p, arbitrary());
    if f.y.paths.paths.path(p).mtu_failed {
        lemma_small_here(h, f, n, x, road(new, c), p);
    } else {
        lemma_stay_ids(h, old, u, new, w, w2, fs, c, f.g, n, x, p);
    }
    reveal(unfit);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// Each life, over one unit.
#[verifier::spinoff_prover]
proof fn lemma_stay_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        all_proved(h, old, w, fs) && all_proved(h, new, w2, whole_next(old, u, new, w, w2, fs)),
        ids_known(h, new, w2),
        0 <= j < w2.ls.len(),
        j < w.ls.len() ==> all_stayed(h, fs[j]),
    ensures
        all_stayed(h, whole_next(old, u, new, w, w2, fs)[j]),
{
    let b = if j < w.ls.len() { fs[j] } else { Seq::empty() };
    let g = whole_next(old, u, new, w, w2, fs)[j];
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    let c = leader(w2, j);
    if led(w2, j) && new.slots[c].q.h3s.conn.v_phase_spec() is Open && w.who.contains_key(c) {
        assert(w2.who.contains_key(c) && w2.who[c] == j);
        lemma_was_open(h, old, u, new, w, w2, fs, c);
        if u is Transmit && u->Transmit_slot == c {
            assert(b.len() > 0) by {
                reveal(paths_named);
            }
            lemma_tx_new(h, old, u, new, w, w2, fs, sends_of(old, u, new, w, w2, fs, Seq::empty()));
            assert forall|n: int| b.len() <= n < g.len() implies #[trigger] stay_on(h, g, n) by {
                assert(!(g[n] is Path));
                lemma_stay_none(h, g, n);
            }
        } else {
            assert forall|n: int| b.len() <= n < g.len() implies #[trigger] stay_on(h, g, n) by {
                if g[n] is Path && g[n - 1] is Opened {
                    lemma_stay_said(h, cfg, old, u, new, w, w2, fs, c, g, n);
                } else {
                    lemma_stay_none(h, g, n);
                }
            }
        }
    } else {
        lemma_unlapsed(h, old, u, new, w, w2, fs, j);
        assert forall|n: int| b.len() <= n < g.len() implies #[trigger] stay_on(h, g, n) by {
            assert(!(g[n] is Path));
            lemma_stay_none(h, g, n);
        }
    }
    assert(all_stayed(h, b)) by {
        reveal(all_stayed);
    }
    lemma_stay_more(h, b, g);
}

#[verifier::spinoff_prover]
pub proof fn lemma_stay_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        all_stayed(h, whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    hide(run_ok);
    if k == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0);
    } else {
        let i = k - 1;
        if j < led_of(run, units, i).0.ls.len() {
            lemma_stay_at(h, cfg, run, units, i, j);
        }
        lemma_prove_facts(h, cfg, run, units, i);
        lemma_prove_basics(h, run[i], units[i], run[k], led_of(run, units, i).0, led_of(run, units, k).0, whole_of(run, units, i));
        lemma_all_proved(h, cfg, run, units, i);
        lemma_all_proved(h, cfg, run, units, k);
        lemma_ids_known(h, cfg, run, units, k);
        lemma_stay_unit(h, cfg, run[i], units[i], run[k], led_of(run, units, i).0, led_of(run, units, k).0, whole_of(run, units, i), j);
    }
}

/// Of each whole life.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_stayed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        all_stayed(h, whole(run, units, ls)[j].acts),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    assert(ls == led_of(run, units, units.len() as int).0.ls) by {
        reveal(lives_are);
    }
    lemma_run_is(h, cfg, run, units);
    lemma_stay_at(h, cfg, run, units, units.len() as int, j);
}

// =====================================================================================================================
// What `act_ok` asks of it
// =====================================================================================================================

/// The connection stayed where it was: `path_kept`.
pub proof fn lemma_path_stayed(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, n: int)
    requires
        all_stayed(h, f),
        0 < n < f.len(),
        f[n] is Path && f[n - 1] is Opened,
        f[n]->Path_to == on_path(h, f.take(n - 1)),
    ensures
        path_kept(h, cfg, l, f.take(n), f[n]->Path_to),
{
    assert(stay_on(h, f, n)) by {
        reveal(all_stayed);
    }
    reveal(stay_on);
    reveal(unfit);
    assert(f.take(n).drop_last() =~= f.take(n - 1));
}

} // verus!
