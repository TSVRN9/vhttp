//! Until its handshake is complete a connection stays at the address of its client's first datagram (RFC 9000 §9: "retaining a stable address for the
//! duration of the handshake"). QUIC has one path until then (`quic::api_spec::held::one_path`), so each packet that the life opened came from
//! there, none was a PATH_RESPONSE, and the life is `homebody`; with loss recovery's acts it is too (`lemma_early_upto`), and `current_path` is that
//! address. So an Initial or Handshake packet that `received_ok` asks for came from there: a client whose address is another by then has a handshake that
//! is complete, or a connection that was over (`all_early`; `packets_left.rs` reads it).
#![allow(unused_imports)]
use vstd::prelude::*;
use crate::moved_over::over_moved;

use crate::amps::{amp_told, amps_told, lemma_amps_upto, no_drop, slot_amp};
use crate::birthplace::{home_at, homes, lemma_addrs_on, lemma_homes, lemma_unit_sound};
use crate::dropped::{lemma_sound_fit, slot_fit, slot_sound, slots_sound};
use crate::exact::*;
use crate::excused_run::*;
#[cfg(verus_keep_ghost)]
use crate::gone_told::run_told;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_out::*;
use crate::heard_step::*;
use crate::home::*;
use crate::home_full::goes_on;
use crate::home_rtt::*;
use crate::home_unit::{acts_as, lemma_home_skip};
use crate::judged_run::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::plain::all_plain;
use crate::taken::lemma_added;
#[cfg(verus_keep_ghost)]
use crate::opened_from::{addr_held, heard_from};
#[cfg(verus_keep_ghost)]
use crate::opens_here::lemma_not_gone;
use crate::outs::*;
use crate::pathed::*;
#[cfg(verus_keep_ghost)]
use crate::reaches::{lemma_reaches, reached};
use crate::received::*;
use crate::slot_paths::*;
use crate::strip::*;
use crate::theorem::*;
use crate::why_run::led_ok;
use crate::woven::*;
use crate::wrote::*;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_paths::conn_paths;
#[cfg(verus_keep_ghost)]
use quic::api_spec::held::one_path;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, done_at, was_got};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_late::{lemma_done_stays, undone};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::none_refused;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_opens::{lemma_opens_ready, opens_ready};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{ran_ok, tls_fold};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_undone::{lemma_undone_answers, no_answers, unanswering};
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::tls_broke::{clean, tls_broke, unbroken};
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ensures::v_report_code;

verus! {

// ---- the statement -------------------------------------------------------------------------------------------------------

/// The keys of the handshake are discarded.
pub open spec fn grown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    discarded(h, cfg, l, a, PacketKind::Initial) && discarded(h, cfg, l, a, PacketKind::Handshake)
}

/// When the datagram `h[at]` came that names life `l`, which is `z` with loss recovery's acts, the life was over, or its handshake was complete, or it had
/// stayed where it began.
#[verifier::opaque]
pub open spec fn early(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int) -> bool {
    until_tick(l, tick_of(h, at)) is Some && (dcid_of(ev_data(h[at])) matches Some(x) && names(h, cfg, l, at, x)) ==> exists|m: int, e: int| #[trigger]
        brought(h, l, at, m, e) && (over_moved(h, cfg, l, z, m, at) || grown(h, cfg, l, l.acts.take(m)) || homebody(h, at_read(h, z, at), ev_peer(h[born(l)])))
}

/// Every datagram of the history, by every life there.
#[verifier::opaque]
pub open spec fn all_early(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>) -> bool {
    forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() ==> unlucky_turn(h, ls, at) || early(
        h, cfg, ls[j], ms[j], at)
}

// ---- one view ------------------------------------------------------------------------------------------------------------

/// The connection is open and its handshake is not complete.
pub open spec fn young(q: SpecQuicServer) -> bool {
    q.h3s.conn.v_phase_spec() is Open && !(q.tls.hs.phase is Complete)
}

/// Its slot has the address of the first path and no other.
pub open spec fn one_home(s: SpecSlot) -> bool {
    forall|p: PathId| #[trigger] s.addrs.contains_key(p) <==> p == 0
}

#[verifier::spinoff_prover]
proof fn lemma_one_home(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot)
    requires
        view_known(h, cfg, l, s),
        slot_ready(h, l, s),
        young(s.q),
    ensures
        one_home(s),
{
    reveal(view_known);
    reveal(slot_ready);
    let c = s.q.h3s.conn;
    assert(quictls::api::qs_inv(s.q) && conn_inv(c)) by {
        reveal(slot_sound);
    }
    lemma_opens_ready(s.q);
    crate::second_out::lemma_live(s.q);
    assert(!c.live.complete) by {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(c, PacketKind::OneRtt);
    }
    assert(one_path(c)) by {
        reveal(conn_inv);
    }
    reveal(one_path);
    quic::api_spec::conn_paths::lemma_conn_paths(c);
    assert forall|p: PathId| #[trigger] s.addrs.contains_key(p) implies p == 0 by {
        assert(s.addrs.dom().contains(p));
        assert(conn_paths(c).contains(p) == c.paths.paths.has(p));
    }
}

/// TLS's run over its log is under way.
#[verifier::spinoff_prover]
proof fn lemma_young_log(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot)
    requires
        view_known(h, cfg, l, s),
        young(s.q),
    ensures
        undone(cfg.chains, l.tp, s.q.log),
        no_answers(s.q.log),
        none_refused(s.q.log),
{
    hide(tls_fold);
    reveal(view_known);
    let q = s.q;
    let (cs, tp) = (q.tls.cfg, q.tls.tp);
    quictls::api_spec::qs_link::lemma_ran_done(q);
    assert(tls_fold(cs, tp, q.log).2 is None && none_refused(q.log)) by {
        reveal(clean);
        reveal(tls_broke);
        if let Some(e) = tls_fold(cs, tp, q.log).2 {
            assert(tls_broke(cs, tp, q.log, q.h3s.conn.v_client_scid_spec(), v_report_code(e)));
        }
    }
    assert(acts_ok(cs, tp, q.log)) by {
        reveal(told_by);
    }
    lemma_undone_answers(cs, tp, q.log);
}

/// Each act of a life that is so young is at home.
#[verifier::spinoff_prover]
proof fn lemma_young_acts(h: Seq<Ev>, a: Seq<Act>, y: Seq<TlsCall>, x: Addr)
    requires
        norm(raw(h, a)) == norm(y),
        no_answers(y),
        none_refused(y),
        acts_in(h, a),
        no_drop(a),
        plain_acts(a),
        forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Opened ==> ev_peer(h[a[i]->Opened_at]) == x,
    ensures
        homebody(h, a, x),
{
    reveal(homebody);
    assert forall|i: int| 0 <= i < a.len() implies home_act(h, #[trigger] a[i], x) by {
        match a[i] {
            Act::Opened { at, p, .. } => {
                assert(raw(h, a)[i] == raw1(h, a[i]));
                let m = lemma_twin(raw(h, a), y, i);
                assert(y[m] is Got && y[m]->Got_p == p);
                assert(unanswering(p.frames));
            },
            Act::Refused { .. } => {
                reveal(acts_in);
                crate::ends_on::lemma_refused_log(h, a, y, i);
            },
            Act::Path { .. } => {
                reveal(plain_acts);
                assert(!is_rec(a[i]));
            },
            _ => {},
        }
    }
}

/// So a young connection's life is at the slot's one address.
#[verifier::spinoff_prover]
proof fn lemma_young_home(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot)
    requires
        view_known(h, cfg, l, s),
        slot_ready(h, l, s),
        heard_from(h, l.acts, s.q.h3s.conn, s.addrs) && no_drop(l.acts),
        plain_acts(l.acts),
        young(s.q),
    ensures
        homebody(h, l.acts, s.addrs[0]),
        one_home(s),
{
    lemma_one_home(h, cfg, l, s);
    lemma_young_log(h, cfg, l, s);
    assert forall|i: int| 0 <= i < l.acts.len() && (#[trigger] l.acts[i]) is Opened implies ev_peer(h[l.acts[i]->Opened_at]) == s.addrs[0] by {
        reveal(heard_from);
        assert(addr_held(s.addrs, ev_peer(h[l.acts[i]->Opened_at])));
    }
    assert(norm(raw(h, l.acts)) == norm(s.q.log) && acts_in(h, l.acts)) by {
        reveal(view_known);
        reveal(told_by);
    }
    lemma_young_acts(h, l.acts, s.q.log, s.addrs[0]);
}

// ---- a handshake that is complete ------------------------------------------------------------------------------------------

/// The keys of the handshake are gone from the acts too.
#[verifier::spinoff_prover]
proof fn lemma_grown(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, s: SpecSlot)
    requires
        view_known(h, cfg, l, s),
        s.q.tls.hs.phase is Complete,
        l.tp == z.tp && l.odcid == z.odcid,
    ensures
        grown(h, cfg, z, l.acts),
{
    hide(tls_fold);
    reveal(view_known);
    let (a, y) = (l.acts, s.q.log);
    quictls::api_spec::qs_link::lemma_ran_done(s.q);
    assert(norm(raw(h, a)) == norm(y) && acts_ok(cfg.chains, l.tp, y)) by {
        reveal(told_by);
    }
    assert(y.take(y.len() as int) =~= y);
    quictls::api_spec::qs_fed::lemma_done_got(cfg.chains, l.tp, y, y.len() as int);
    let pn = choose|pn: u64| #[trigger] was_got(y, PacketKind::Handshake, pn);
    lemma_got_same(raw(h, a), y, PacketKind::Handshake);
    lemma_opened_raw(h, a, PacketKind::Handshake, pn);
    assert(was_opened(a, PacketKind::Handshake, pn));
    lemma_tls_raw(h, cfg, l, a);
    lemma_fold_same(cfg.chains, l.tp, raw(h, a), y);
    crate::sealed::lemma_tls_life(h, cfg, z, l, a);
}

// ---- the run -------------------------------------------------------------------------------------------------------------

/// The connection of slot `c` is open and was only at `x`.
#[verifier::opaque]
spec fn settled_at(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId, x: Addr) -> bool {
    &&& w.who.contains_key(c)
    &&& s.slots[c].q.h3s.conn.v_phase_spec() is Open
    &&& one_home(s.slots[c]) && s.slots[c].addrs[0] == x
    &&& homebody(h, w.ls[w.who[c]].acts, x)
}

/// What the run says of slot `c` at a view.
#[verifier::opaque]
spec fn slot_known(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, c: ConnId) -> bool {
    let (l, x) = (w.ls[w.who[c]], s.slots[c]);
    &&& view_known(h, cfg, l, x)
    &&& x.q.h3s.conn.v_phase_spec() is Open ==> slot_ready(h, l, x) && heard_from(h, l.acts, x.q.h3s.conn, x.addrs) && no_drop(l.acts) && plain_acts(l.acts)
}

proof fn lemma_sound_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
    ensures
        slots_sound(run[k]),
{
    lemma_unit_sound(h, cfg, run, units, k);
}

#[verifier::spinoff_prover]
proof fn lemma_slot_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        slot_known(h, cfg, run[k], led_of(run, units, k).0, c),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_sound_there(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    assert(w.who.dom().contains(c) && s.slots.contains_key(c)) by {
        assert(s.slots.dom().contains(c));
    }
    lemma_view_there(h, cfg, run, units, k);
    lemma_view_known(h, cfg, run, units, k, c);
    crate::plain::lemma_plain_upto(h, cfg, run, units, k);
    if s.slots[c].q.h3s.conn.v_phase_spec() is Open {
        lemma_run_said(h, cfg, run, units, k);
        lemma_slot_ready(h, s, w, c);
        lemma_from_said(h, s, w, c);
        assert(plain_acts(w.ls[w.who[c]].acts)) by {
            reveal(all_plain);
        }
    }
    reveal(slot_known);
}

pub(crate) proof fn lemma_from_said(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId)
    requires
        run_said(h, s, w),
        w.who.contains_key(c),
    ensures
        heard_from(h, w.ls[w.who[c]].acts, s.slots[c].q.h3s.conn, s.slots[c].addrs) && no_drop(w.ls[w.who[c]].acts),
{
    reveal(run_said);
    reveal(amps_told);
    assert(slot_amp(h, s, w, c));
    reveal(amp_told);
}

#[verifier::spinoff_prover]
proof fn lemma_settled(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, c: ConnId)
    requires
        slot_known(h, cfg, s, w, c),
        w.who.contains_key(c),
        young(s.slots[c].q),
    ensures
        settled_at(h, s, w, c, s.slots[c].addrs[0]),
{
    reveal(slot_known);
    lemma_young_home(h, cfg, w.ls[w.who[c]], s.slots[c]);
    reveal(settled_at);
}

/// So it was before the unit, if it was there.
#[verifier::spinoff_prover]
proof fn lemma_settled_back(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        unit_ok(old, u, new),
        unit_turn(old, u),
        amps_told(h, old, w),
        homes(h, old, w),
        w.who.contains_key(c),
        settled_at(h, new, w2, c, x),
    ensures
        settled_at(h, old, w, c, x),
{
    hide(unit_ok);
    reveal(settled_at);
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    let (l, m) = (w.ls[w.who[c]], w2.ls[w.who[c]]);
    assert(old.slots[c].q.h3s.conn.rs is Some) by {
        reveal(amps_told);
        assert(slot_amp(h, old, w, c));
        reveal(amp_told);
    }
    lemma_addrs_on(old, u, new, c);
    assert(old.slots[c].addrs.contains_key(0)) by {
        reveal(homes);
        assert(home_at(h, old, w, c));
    }
    assert(life_grows(l, m)) by {
        reveal(unit_at);
        assert(grows(w.ls, w2.ls));
    }
    lemma_home_take(h, l.acts, m.acts, x);
}

/// One slot over one unit.
#[verifier::spinoff_prover]
proof fn lemma_early_slot(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
        acts_as(w2, acts_next(old, u, new, w)),
        settled_at(h, new, w2, c, x),
        w.who.contains_key(c) ==> settled_at(h, old, w, c, x) && homebody(h, fs[w.who[c]], x),
    ensures
        homebody(h, whole_next(old, u, new, w, w2, fs)[w2.who[c]], x),
{
    reveal(settled_at);
    let j = w2.who[c];
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    assert(world_ok(old, w) && world_ok(new, w2) && grows(w.ls, w2.ls) && new.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    lemma_leads(old, u, new, w, w2, h, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    assert(j < w.ls.len() <==> w.who.contains_key(c)) by {
        reveal(unit_at);
        if w.who.contains_key(c) {
            lemma_same_who(h, old, u, new, w, w2, c);
        }
    }
    if w.who.contains_key(c) {
        lemma_same_who(h, old, u, new, w, w2, c);
        assert(life_grows(w.ls[j], w2.ls[j]));
        lemma_unit_before(h, old, u, new, w, w2, c);
        reveal(LdRun::grew);
    } else {
        reveal(homebody);
        assert(!old.slots.contains_key(c)) by {
            assert(!w.who.dom().contains(c));
        }
    }
    lemma_home_skip(h, w2.ls[j].acts, n, x);
    lemma_woven_early(h, old, u, new, w, w2, fs, c, x, b, n);
}

/// What recovery put in is at home, and `pathed` puts nothing in.
#[verifier::spinoff_prover]
proof fn lemma_woven_early(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr, b: Seq<Act>, n: int)
    requires
        unit_at(h, old, u, new, w, w2),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        (b, n) == (if w2.who[c] < w.ls.len() { (fs[w2.who[c]], w.ls[w2.who[c]].acts.len() as int) } else { (Seq::empty(), 0) }),
        homebody(h, b, x),
        homebody(h, w2.ls[w2.who[c]].acts.skip(n), x),
        x == new.slots[c].addrs[0],
        one_home(new.slots[c]),
        on_road(old, new, c) ==> w2.who[c] < w.ls.len() && one_home(old.slots[c]) && old.slots[c].addrs[0] == x,
        old.slots.contains_key(c) ==> old.slots[c].q.h3s.conn.ld.steps.len() <= new.slots[c].q.h3s.conn.ld.steps.len(),
    ensures
        homebody(h, whole_next(old, u, new, w, w2, fs)[w2.who[c]], x),
{
    let j = w2.who[c];
    let xs = w2.ls[j].acts.skip(n);
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
    let a = woven(r, m, u is Transmit, o, b, xs);
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    lemma_woven_home(h, r, m, u is Transmit, o, b, xs, x);
    lemma_goes_home(h, b, a, x);
    if on_road(old, new, c) {
        assert(road(old, c) == x && road(new, c) == x);
        assert(new.hist.is_prefix_of(h) && w.ls.len() <= w2.ls.len()) by {
            reveal(unit_at);
            assert(grows(w.ls, w2.ls));
        }
        lemma_leads(old, u, new, w, w2, h, c);
        lemma_acts_new(h, old, u, new, w, w2, j);
        lemma_woven_in(r, m, u is Transmit, o, b, xs, new.hist);
        assert forall|i: int| 0 <= i < a.len() && b.len() <= i && (#[trigger] a[i]) is Opened implies ev_peer(new.hist[a[i]->Opened_at]) == x by {
            reveal(homebody);
            reveal(goes_on);
            let at = a[i]->Opened_at;
            assert(home_act(h, a[i], x));
            assert(h.take(new.hist.len() as int)[at] == h[at]);
        }
        lemma_pathed_home(new.hist, a, b.len() as int, x);
    }
}

proof fn lemma_goes_home(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, x: Addr)
    requires
        homebody(h, b, x),
        goes_on(b, a, |y: Act| home_act(h, y, x)),
    ensures
        homebody(h, a, x),
{
    reveal(homebody);
    reveal(goes_on);
    assert forall|i: int| 0 <= i < a.len() implies home_act(h, #[trigger] a[i], x) by {
        if i < b.len() {
            assert(a.take(b.len() as int)[i] == b[i]);
        }
    }
}

/// At every view.
#[verifier::spinoff_prover]
proof fn lemma_early_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        settled_at(h, run[k], led_of(run, units, k).0, c, x),
    ensures
        homebody(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], x),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(settled_at);
    } else {
        let i = k - 1;
        lemma_unit_at(h, cfg, run, units, i);
        lemma_judged_upto(h, cfg, run, units, i);
        lemma_wholes_upto(h, cfg, run, units, i, i);
        assert(acts_as(led_of(run, units, k).0, acts_next(run[i], units[i], run[k], led_of(run, units, i).0))) by {
            reveal(led_next);
        }
        if led_of(run, units, i).0.who.contains_key(c) {
            lemma_back(h, cfg, run, units, i, c, x);
            lemma_early_upto(h, cfg, run, units, i, c, x);
        }
        lemma_early_slot(h, run[i], units[i], run[k], led_of(run, units, i).0, led_of(run, units, k).0, whole_of(run, units, i), c, x);
    }
}

proof fn lemma_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        settled_at(h, run[i + 1], led_of(run, units, i + 1).0, c, x),
    ensures
        settled_at(h, run[i], led_of(run, units, i).0, c, x),
{
    hide(server_ok_run);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_unit_sound(h, cfg, run, units, i);
    lemma_homes(h, cfg, run, units, i);
    lemma_amps_upto(h, cfg, run, units, i);
    lemma_settled_back(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, c, x);
}

// ---- one datagram --------------------------------------------------------------------------------------------------------

/// The clock read of the datagram's turn is in the whole acts too.
#[verifier::spinoff_prover]
proof fn lemma_read_whole(h: Seq<Ev>, l: Life, z: Life, a: Seq<Act>, f: Seq<Act>, at: int)
    requires
        life_timed(h, z),
        a.is_prefix_of(l.acts),
        f.is_prefix_of(z.acts),
        strip(f) == strip(a),
        at_read(h, l, at).is_prefix_of(a),
        until_tick(l, tick_of(h, at)) is Some,
    ensures
        at_read(h, z, at).is_prefix_of(f),
{
    let t = tick_of(h, at);
    let u = at_read(h, l, at);
    let i = u.len() - 1;
    assert(u[i] == (Act::Tick { at: t }));
    assert(a.take(u.len() as int)[i] == a[i]);
    let n = lemma_place(f, a, i);
    assert(f[n] == (Act::Tick { at: t }));
    assert(z.acts.take(f.len() as int)[n] == z.acts[n]);
    let e = choose|e: int| 0 <= e < z.acts.len() && z.acts[e] == (Act::Tick { at: t });
    assert(e == n) by {
        assert(z.acts[e] is Tick && z.acts[n] is Tick);
    }
    assert(at_read(h, z, at) =~= f.take(n + 1)) by {
        assert forall|v: int| 0 <= v <= n implies at_read(h, z, at)[v] == #[trigger] f.take(n + 1)[v] by {
            assert(z.acts.take(f.len() as int)[v] == z.acts[v]);
        }
    }
    assert(at_read(h, z, at).len() == n + 1);
}

/// The slot was open.
#[verifier::spinoff_prover]
proof fn lemma_given_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < ls.len() && j < led_of(run, units, k).0.ls.len(),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        life_timed(h, whole(run, units, ls)[j]),
        until_tick(ls[j], tick_of(h, at)) is Some,
        at_read(h, ls[j], at).is_prefix_of(led_of(run, units, k).0.ls[j].acts),
    ensures
        ({
            let m = led_of(run, units, k).0.ls[j].acts.len() as int;
            grown(h, cfg, ls[j], ls[j].acts.take(m)) || homebody(h, at_read(h, whole(run, units, ls)[j], at), ev_peer(h[born(ls[j])]))
        }),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_slot_known(h, cfg, run, units, k, c);
    lemma_lives_then(h, cfg, run, units, ls, k, j);
    let x = s.slots[c].addrs[0];
    if !(s.slots[c].q.tls.hs.phase is Complete) {
        lemma_settled(h, cfg, s, w, c);
        lemma_early_upto(h, cfg, run, units, k, c, x);
    }
    lemma_whole_there(h, cfg, run, units, ls, k, j);
    lemma_open_early(h, cfg, s, w, c, w.ls[j], ls[j], whole(run, units, ls)[j], whole_of(run, units, k)[j], at);
}

/// The acts it came upon, and the clock read before it.
#[verifier::spinoff_prover]
proof fn lemma_given_front(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        run[k + 1].hist.len() == at + 1,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], tick_of(h, at)) is Some,
    ensures
        brought(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int, led_of(run, units, k + 1).0.ls[j].acts.len() as int),
        at_read(h, ls[j], at).is_prefix_of(led_of(run, units, k).0.ls[j].acts),
        j < led_of(run, units, k).0.ls.len(),
{
    hide(server_ok_run);
    let (s, w, w2) = (run[k], led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_led_here(h, cfg, run, units, ls, k, c, j, at);
    lemma_brought(h, cfg, s, c, w.ls[j], w2.ls[j], ls[j], at);
    assert(at_read(h, ls[j], at).is_prefix_of(w.ls[j].acts)) by {
        reveal(led_here);
    }
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
}

/// The datagram that unit `k` gave slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_given_early(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        run[k].hist.is_prefix_of(h),
        run[k + 1].hist.len() == at + 1,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        life_timed(h, whole(run, units, ls)[j]),
        until_tick(ls[j], tick_of(h, at)) is Some,
    ensures
        ({
            let (m, e) = (led_of(run, units, k).0.ls[j].acts.len() as int, led_of(run, units, k + 1).0.ls[j].acts.len() as int);
            brought(h, ls[j], at, m, e) && (over_moved(h, cfg, ls[j], whole(run, units, ls)[j], m, at) || grown(h, cfg, ls[j], ls[j].acts.take(m)) || homebody(
                h, at_read(h, whole(run, units, ls)[j], at), ev_peer(h[born(ls[j])])))
        }),
{
    hide(server_ok_run);
    let s = run[k];
    lemma_given_front(h, cfg, run, units, ls, k, c, j, at);
    if !(s.slots[c].q.h3s.conn.v_phase_spec() is Open) {
        crate::moved_over::lemma_over_moved(h, cfg, run, units, ls, k, c, j);
    } else {
        lemma_given_open(h, cfg, run, units, ls, k, c, j, at);
    }
}

proof fn lemma_whole_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < ls.len(),
        j < led_of(run, units, k).0.ls.len(),
    ensures
        strip(whole_of(run, units, k)[j]) == strip(led_of(run, units, k).0.ls[j].acts),
        whole_of(run, units, k)[j].is_prefix_of(whole(run, units, ls)[j].acts),
{
    hide(server_ok_run);
    lemma_wholes_upto(h, cfg, run, units, k, units.len() as int);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    reveal(wholes);
}

/// Its slot was open: `l` is the life then, `f` its whole acts; `z` and `y` the two in the end.
#[verifier::spinoff_prover]
proof fn lemma_open_early(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, c: ConnId, l: Life, z: Life, y: Life, f: Seq<Act>, at: int)
    requires
        slot_known(h, cfg, s, w, c),
        young(s.slots[c].q) ==> homebody(h, f, s.slots[c].addrs[0]),
        w.who.contains_key(c) && l == w.ls[w.who[c]],
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        life_grows(l, z),
        z.acts.take(l.acts.len() as int) == l.acts,
        at_read(h, z, at).is_prefix_of(l.acts),
        life_timed(h, y),
        strip(f) == strip(l.acts) && f.is_prefix_of(y.acts),
        until_tick(z, tick_of(h, at)) is Some,
    ensures
        grown(h, cfg, z, z.acts.take(l.acts.len() as int)) || homebody(h, at_read(h, y, at), ev_peer(h[born(z)])),
{
    hide(discarded);
    let x = s.slots[c].addrs[0];
    if s.slots[c].q.tls.hs.phase is Complete {
        assert(view_known(h, cfg, l, s.slots[c])) by {
            reveal(slot_known);
        }
        lemma_grown(h, cfg, l, z, s.slots[c]);
        return;
    }
    lemma_read_whole(h, z, y, l.acts, f, at);
    lemma_home_take(h, at_read(h, y, at), f, x);
    assert(x == ev_peer(h[born(z)])) by {
        reveal(slot_known);
        reveal(slot_ready);
        reveal(view_known);
        assert(z.acts.take(l.acts.len() as int)[0] == z.acts[0]);
    }
}

/// Each datagram, by each life.
#[verifier::spinoff_prover]
proof fn lemma_one_early(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        life_timed(h, whole(run, units, ls)[j]),
        1 <= at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
    ensures
        unlucky_turn(h, ls, at) || early(h, cfg, ls[j], whole(run, units, ls)[j], at),
{
    hide(server_ok_run);
    let k = lemma_added(h, cfg, run, units, at);
    let (s, u) = (run[k], units[k]);
    let d = ev_data(h[at]);
    assert(s.hist.is_prefix_of(h));
    if u is Dropped {
        let r = crate::unlucky::lemma_dropped_unlucky(h, cfg, run, units, ls, k, at);
        assert(unlucky(h, ls, r));
        return;
    }
    if until_tick(ls[j], tick_of(h, at)) is Some && dcid_of(d) is Some && names(h, cfg, ls[j], at, dcid_of(d)->0) {
        crate::compose::lemma_run_cfg(h, cfg, run, units, k);
        lemma_unit_took(h, cfg, run, units, k, at);
        let c = lemma_reaches(h, cfg, run, units, ls, k, j, dcid_of(d)->0);
        lemma_given_early(h, cfg, run, units, ls, k, c, j, at);
        let (m, e) = (led_of(run, units, k).0.ls[j].acts.len() as int, led_of(run, units, k + 1).0.ls[j].acts.len() as int);
        assert(brought(h, ls[j], at, m, e));
    }
    reveal(early);
}

/// **Every datagram.** `ms` are the lives with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_all_early(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] whole(run, units, ls)[j]),
    ensures
        all_early(h, cfg, ls, whole(run, units, ls)),
{
    hide(server_ok_run);
    hide(run_ok);
    reveal(all_early);
    let ms = whole(run, units, ls);
    assert forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() implies unlucky_turn(h, ls, at) || early(
        h, cfg, ls[j], ms[j], at) by {
        assert(life_timed(h, ms[j]));
        lemma_one_early(h, cfg, run, units, ls, at, j);
    }
}

} // verus!
