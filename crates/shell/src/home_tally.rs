//! The PTO backoff over a run (`lemma_home_tally`; RFC 9002 §6.2.1, §6.4): at every view, the count that the whole acts of a life give
//! (`master::pto_count`) is the one its connection's loss recovery has, and the spaces the acts discarded are those it gave up. It holds of
//! every open connection, wherever its client is.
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
use crate::pathed::*;
use crate::wrote::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_log::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::decided::{agrees, all_judged, sent_by};
use crate::judged_run::*;
use crate::master::*;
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

verus! {

/// The acts discarded the spaces that loss recovery gave up, and no alert stopped TLS.
#[verifier::opaque]
pub open spec fn spaces_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun) -> bool {
    &&& !(tls(h, cfg, l, a).0.phase is Failed)
    &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == given_up(r.now_state(), k)
}

/// A slot whose connection is open has its acts' backoff.
#[verifier::opaque]
pub open spec fn tally_slot(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer) -> bool {
    &&& gone_told(q)
    &&& !given_up(q.h3s.conn.ld.now_state(), PacketKind::OneRtt)
    &&& timed(q.h3s.conn.ld.now_state())
    &&& pto_count(h, cfg, l, a) == q.h3s.conn.ld.now_state().v.pto_count
    &&& pto_count(h, cfg, l, a) <= 64
}

#[verifier::opaque]
pub open spec fn tally_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open ==> tally_slot(
        h,
        cfg,
        ls[w.who[c]],
        fs[w.who[c]],
        s.slots[c].q,
    )
}

// =====================================================================================================================
// The spaces
// =====================================================================================================================

/// Whether a packet of `k` was opened does not depend on recovery's acts.
proof fn lemma_blind_kind(a: Seq<Act>, k: PacketKind)
    ensures
        (exists|pn: u64| #[trigger] was_opened(a, k, pn)) == (exists|pn: u64| #[trigger] was_opened(strip(a), k, pn)),
    decreases a.len(),
{
    if a.len() > 0 {
        let (b, e) = (a.drop_last(), a.last());
        lemma_blind_kind(b, k);
        lemma_opened_push(b, e);
        assert(b.push(e) =~= a);
        if !is_rec(e) {
            lemma_opened_push(strip(b), blank(e));
        }
        assert forall|pn: u64| #[trigger] was_opened(a, k, pn) implies exists|m: u64| #[trigger] was_opened(strip(a), k, m) by {
            if was_opened(b, k, pn) {
                let m = choose|m: u64| #[trigger] was_opened(strip(b), k, m);
                assert(was_opened(strip(a), k, m));
            } else {
                assert(was_opened(strip(a), k, pn));
            }
        }
        assert forall|pn: u64| #[trigger] was_opened(strip(a), k, pn) implies exists|m: u64| #[trigger] was_opened(a, k, m) by {
            if was_opened(strip(b), k, pn) {
                let m = choose|m: u64| #[trigger] was_opened(b, k, m);
                assert(was_opened(a, k, m));
            } else {
                assert(was_opened(a, k, pn));
            }
        }
    }
}

proof fn lemma_opened_push(b: Seq<Act>, e: Act)
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] was_opened(b.push(e), k, pn) <==> was_opened(b, k, pn) || (e matches Act::Opened { p, .. } && p.kind
            == k && p.pn == pn),
{
    let a = b.push(e);
    assert forall|k: PacketKind, pn: u64| #[trigger] was_opened(a, k, pn) <==> was_opened(b, k, pn) || (e matches Act::Opened { p, .. } && p.kind == k
        && p.pn == pn) by {
        if was_opened(b, k, pn) {
            let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { p, .. } && p.kind == k && p.pn == pn);
            assert(a[i] == b[i]);
        }
        if e matches Act::Opened { p, .. } && p.kind == k && p.pn == pn {
            assert(a[b.len() as int] == e);
        }
        if was_opened(a, k, pn) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind == k && p.pn == pn);
            assert(i < b.len() ==> a[i] == b[i]);
        }
    }
}

/// The acts opened a Handshake packet just when the log took one.
pub proof fn lemma_hs_told(h: Seq<Ev>, chains: Seq<tls::config::SpecCertChain>, m: Life, log: Seq<TlsCall>, a: Seq<Act>)
    requires
        told_by(h, chains, m, log),
        strip(a) == strip(m.acts),
    ensures
        (exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake)) == hs_got(log),
{
    let k = PacketKind::Handshake;
    reveal(told_by);
    lemma_blind_kind(a, k);
    lemma_blind_kind(m.acts, k);
    crate::heard_fold::lemma_got_same(raw(h, m.acts), log, k);
    assert forall|pn: u64| #[trigger] was_opened(m.acts, k, pn) == was_got(log, k, pn) by {
        crate::heard_fold::lemma_opened_raw(h, m.acts, k, pn);
    }
    if exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
        assert(was_opened(a, k, a[i]->Opened_p.pn));
        let pn = choose|pn: u64| #[trigger] was_opened(m.acts, k, pn);
        assert(was_got(log, k, pn));
    }
    if hs_got(log) {
        let pn = choose|pn: u64| #[trigger] was_got(log, k, pn);
        assert(was_opened(m.acts, k, pn));
        let n = choose|n: u64| #[trigger] was_opened(a, k, n);
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind == k && p.pn == n);
        assert(a[i]->Opened_p.kind is Handshake);
    }
}

/// An ACK frame of `k` came in a packet of `k`.
pub proof fn lemma_named_open(h: Seq<Ev>, a: Seq<Act>, k: PacketKind)
    requires
        top_named(frames_in(h, a), k) is Some,
    ensures
        exists|pn: u64| #[trigger] was_opened(a, k, pn),
    decreases a.len(),
{
    if a.len() > 0 {
        let (b, e) = (a.drop_last(), a.last());
        assert(b.push(e) =~= a);
        lemma_opened_push(b, e);
        if top_named(frames_in(h, b), k) is Some {
            lemma_named_open(h, b, k);
            let pn = choose|pn: u64| #[trigger] was_opened(b, k, pn);
            assert(was_opened(a, k, pn));
        } else if e is Opened {
            let xs = frs(e->Opened_p.kind, e->Opened_p.pn, time_of(h, a), ev_peer(h[e->Opened_at]), e->Opened_p.frames);
            if e->Opened_p.kind != k {
                lemma_named_none(frames_in(h, b), xs, k);
            }
            assert(was_opened(a, k, e->Opened_p.pn));
        } else {
            assert(frames_in(h, a) =~= frames_in(h, b));
        }
    }
}

/// Frames of other kinds name nothing in `k`.
proof fn lemma_named_none(fs: Seq<Fr>, xs: Seq<Fr>, k: PacketKind)
    requires
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).k != k,
    ensures
        top_named(fs + xs, k) == top_named(fs, k),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(fs + xs =~= fs);
    } else {
        assert((fs + xs).drop_last() =~= fs + xs.drop_last());
        assert(xs[xs.len() - 1].k != k);
        lemma_named_none(fs, xs.drop_last(), k);
    }
}

/// At a view: an ACK frame of a 1-RTT packet came only once the handshake was complete.
pub proof fn lemma_app_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        l.tp == w.ls[w.who[c]].tp,
        spaces_told(h, cfg, l, fs[w.who[c]], s.slots[c].q.h3s.conn.ld),
    ensures
        top_named(frames_in(h, fs[w.who[c]]), PacketKind::OneRtt) is Some ==> hs_complete(h, cfg, l, fs[w.who[c]]),
        hs_complete(h, cfg, l, fs[w.who[c]]) == (s.slots[c].q.tls.hs.phase is Complete),
{
    hide(tls::server::spec_on_crypto);
    let k = PacketKind::OneRtt;
    let j = w.who[c];
    let (a, m, q) = (fs[j], w.ls[j], s.slots[c].q);
    assert(strip(a) == strip(m.acts) && starts(a)) by {
        reveal(wholes);
    }
    assert(starts(m.acts) && m.acts.len() > 0) by {
        assert(ticks_ok(s.hist, m));
    }
    assert(slot_told(s.hist, s.cfg, m, q)) by {
        reveal(heard_ok);
    }
    assert(m.acts.is_prefix_of(m.acts)) by {
        assert(m.acts.take(m.acts.len() as int) =~= m.acts);
    }
    lemma_told_idle(s.hist, h, cfg.chains, m, m, q.log);
    crate::ran::lemma_tls_told(h, cfg, m, q.log);
    lemma_blind_tls(h, cfg, l, m, a);
    lemma_blind_tls(h, cfg, m, m, m.acts);
    assert(tls(h, cfg, l, a) == tls_fold(cfg.chains, l.tp, q.log));
    assert(tls_fold(cfg.chains, l.tp, q.log).0 == q.tls.hs && (tls_fold(cfg.chains, l.tp, q.log).2 is Some) == (q.tls.hs.phase is Failed)) by {
        reveal(ran_ok);
    }
    assert(!(q.tls.hs.phase is Failed)) by {
        reveal(spaces_told);
    }
    if top_named(frames_in(h, a), k) is Some {
        lemma_named_open(h, a, k);
        reveal(told_by);
        lemma_blind_kind(a, k);
        lemma_blind_kind(m.acts, k);
        crate::heard_fold::lemma_got_same(raw(h, m.acts), q.log, k);
        let pn = choose|pn: u64| #[trigger] was_opened(m.acts, k, pn);
        crate::heard_fold::lemma_opened_raw(h, m.acts, k, pn);
        assert(was_got(q.log, k, pn));
        quictls::api_spec::qs_fed::lemma_app_done(cfg.chains, l.tp, q.log, pn);
    }
}

/// At a view.
#[verifier::spinoff_prover]
pub proof fn lemma_spaces(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        l.tp == w.ls[w.who[c]].tp,
        gone_told(s.slots[c].q),
        !given_up(s.slots[c].q.h3s.conn.ld.now_state(), PacketKind::OneRtt),
    ensures
        spaces_told(h, cfg, l, fs[w.who[c]], s.slots[c].q.h3s.conn.ld),
        fs[w.who[c]].len() > 0,
{
    hide(tls::server::spec_on_crypto);
    let j = w.who[c];
    let (a, m, q) = (fs[j], w.ls[j], s.slots[c].q);
    assert(strip(a) == strip(m.acts) && starts(a)) by {
        reveal(wholes);
    }
    assert(starts(m.acts) && m.acts.len() > 0) by {
        assert(ticks_ok(s.hist, m));
    }
    lemma_strip_len(m.acts);
    lemma_strip_len(a);
    assert(slot_told(s.hist, s.cfg, m, q)) by {
        reveal(heard_ok);
    }
    assert(m.acts.is_prefix_of(m.acts)) by {
        assert(m.acts.take(m.acts.len() as int) =~= m.acts);
    }
    lemma_told_idle(s.hist, h, cfg.chains, m, m, q.log);
    crate::ran::lemma_tls_told(h, cfg, m, q.log);
    lemma_blind_tls(h, cfg, l, m, a);
    lemma_blind_tls(h, cfg, m, m, m.acts);
    lemma_hs_told(h, cfg.chains, m, q.log, a);
    let t = tls(h, cfg, l, a);
    assert(t == tls_fold(cfg.chains, l.tp, q.log));
    assert(t.0 == q.tls.hs) by {
        reveal(ran_ok);
    }
    if t.0.phase is Complete {
        assert(acts_ok(cfg.chains, l.tp, q.log)) by {
            reveal(told_by);
        }
        assert(q.log.take(q.log.len() as int) =~= q.log);
        quictls::api_spec::qs_fed::lemma_done_got(cfg.chains, l.tp, q.log, q.log.len() as int);
        assert(hs_got(q.log));
    }
    reveal(gone_told);
    reveal(spaces_told);
    assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == given_up(q.h3s.conn.ld.now_state(), k) by {
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
}

// =====================================================================================================================
// A unit
// =====================================================================================================================

/// The backoff over a unit's acts, woven, is that over its steps; and so it is over acts `b` with as many PTOs and acknowledgements.
#[verifier::spinoff_prover]
pub proof fn lemma_tally_weave(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Act>, o: LdRun, n: LdRun, m: Map<PathId, Addr>, tx: bool, b: Seq<Act>)
    requires
        ld_ok(n),
        paired(o, n) || calm(o, n),
        a.len() > 0,
        a.is_prefix_of(b),
        forall|pto: bool| #[trigger] tallied(b, pto) == tallied(woven(n, m, tx, o.steps.len() as int, a, xs), pto),
        spaces_told(h, cfg, l, a, o),
        spaces_told(h, cfg, l, b, n),
        pto_count(h, cfg, l, a) == o.now_state().v.pto_count,
        pto_count(h, cfg, l, a) <= 64,
    ensures
        pto_count(h, cfg, l, b) == n.now_state().v.pto_count,
        pto_count(h, cfg, l, b) <= 64,
{
    hide(discarded);
    hide(woven);
    let (i, j) = (o.steps.len() as int, n.steps.len() as int);
    if paired(o, n) {
        lemma_paired_count(o, n);
    } else {
        lemma_calm_count(o, n);
    }
    lemma_tallied_woven(n, m, tx, i, a, xs, true);
    lemma_tallied_woven(n, m, tx, i, a, xs, false);
    lemma_tallied_run(n, m, i, j);
    reveal(spaces_told);
    let (s, t) = (o.now_state(), n.now_state());
    assert(newly_off(h, cfg, l, a, b) == exists|k: PacketKind| #[trigger] given_up(t, k) && !given_up(s, k)) by {
        if newly_off(h, cfg, l, a, b) {
            let k = choose|k: PacketKind| #[trigger] discarded(h, cfg, l, b, k) && !discarded(h, cfg, l, a, k);
            assert(given_up(t, k) && !given_up(s, k));
        }
        if exists|k: PacketKind| #[trigger] given_up(t, k) && !given_up(s, k) {
            let k = choose|k: PacketKind| #[trigger] given_up(t, k) && !given_up(s, k);
            assert(discarded(h, cfg, l, b, k) && !discarded(h, cfg, l, a, k));
        }
    }
    if paired(o, n) {
        assert(newly_off(h, cfg, l, a, b) == some_early(s, t)) by {
            if newly_off(h, cfg, l, a, b) {
                let k = choose|k: PacketKind| #[trigger] given_up(t, k) && !given_up(s, k);
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
        }
    }
    lemma_count_over(h, cfg, l, a, b);
}

/// ... and over the acts a life begins with.
#[verifier::spinoff_prover]
proof fn lemma_tally_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, xs: Seq<Act>, o: LdRun, n: LdRun, m: Map<PathId, Addr>, tx: bool)
    requires
        ld_ok(n),
        paired(o, n),
        o.steps.len() == 0,
        spaces_told(h, cfg, l, woven(n, m, tx, 0, Seq::empty(), xs), n),
    ensures
        pto_count(h, cfg, l, woven(n, m, tx, 0, Seq::empty(), xs)) == 0,
        n.now_state().v.pto_count == 0,
{
    hide(discarded);
    hide(woven);
    let e = Seq::<Act>::empty();
    let b = woven(n, m, tx, 0, e, xs);
    lemma_paired_count(o, n);
    lemma_woven_strip(n, m, tx, 0, e, xs);
    lemma_tallied_woven(n, m, tx, 0, e, xs, true);
    lemma_tallied_run(n, m, 0, n.steps.len() as int);
    assert(tallied(e, true) == 0 && pto_count(h, cfg, l, e) == 0);
    reveal(spaces_told);
    lemma_count_over(h, cfg, l, e, b);
}

/// What a unit does to loss recovery of a slot that was there.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_moves(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        old.slots[c].q.h3s.conn.rs is Some,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(new.slots[c].q.h3s.conn.ld),
        gone_told(old.slots[c].q),
    ensures
        gone_told(new.slots[c].q),
        paired(old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld) || calm(old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld),
        hears(old, u, new, c) ==> exists|t: u64| #[trigger] quictls::qsg::went::went(old.slots[c].q, new.slots[c].q, t),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    if hears(old, u, new, c) {
        reveal(hears);
        match u {
            Unit::Datagram { d, from, now, rnd } => {
                let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                    path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
                lemma_went_receive(p, d, path, now, rnd, q, ev);
                lemma_gone_receive(p, d, path, now, rnd, q, ev);
                assert(quictls::qsg::went::went(p, q, now));
            },
            Unit::Pump { now, rnd } => {
                lemma_pumped_is(old, u, new);
                let (e, ev, prog) = pumped(old, u, new);
                lemma_went_pump(p, now, rnd, q, ev, prog);
                lemma_gone_pump(p, now, rnd, q, ev, prog);
                assert(quictls::qsg::went::went(p, q, now));
            },
            _ => {},
        }
    } else {
        lemma_unit_quiet(old, u, new, c);
        lemma_gone_still(p, q);
    }
}

/// A slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_tally_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        seen_at(h, cfg, new, w2, whole_next(old, u, new, w, w2, fs)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        l.tp == w.ls[w.who[c]].tp && l.tp == w2.ls[w2.who[c]].tp,
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> tally_slot(h, cfg, l, fs[w.who[c]], old.slots[c].q),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        tally_slot(h, cfg, l, whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.slots[c].q),
{
    let j = w.who[c];
    let gs = whole_next(old, u, new, w, w2, fs);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (o, n) = (p.h3s.conn.ld, q.h3s.conn.ld);
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    assert(unit_ok(old, u, new) && world_ok(old, w) && world_ok(new, w2)) by {
        reveal(unit_at);
    }
    assert(p.h3s.conn.rs is Some) by {
        reveal(conn_rec);
    }
    assert(ld_ok(n)) by {
        reveal(starts_at);
    }
    reveal(tally_slot);
    lemma_unit_moves(old, u, new, c);
    if paired(o, n) {
        lemma_paired_count(o, n);
    } else {
        lemma_calm_count(o, n);
        assert(given_up(n.now_state(), PacketKind::OneRtt) == given_up(o.now_state(), PacketKind::OneRtt));
    }
    lemma_spaces(h, cfg, l, old, w, fs, c);
    lemma_spaces(h, cfg, l, new, w2, gs, c);
    let (m, xs, g) = (new.slots[c].addrs, w2.ls[j].acts.skip(w.ls[j].acts.len() as int), gs[j]);
    let a = woven(n, m, u is Transmit, o.steps.len() as int, fs[j], xs);
    assert forall|pto: bool| #[trigger] tallied(g, pto) == tallied(a, pto) by {
        lemma_pathed_tallied(new.hist, a, fs[j].len() as int, road(old, c), road(new, c), pto);
        lemma_strayed_tallied(old, u, new, c, pathed(new.hist, a, fs[j].len() as int, road(old, c), road(new, c)), pto);
    }
    assert(fs[j].is_prefix_of(g)) by {
        lemma_woven_strip(n, m, u is Transmit, o.steps.len() as int, fs[j], xs);
        lemma_pathed_strip(new.hist, a, fs[j].len() as int, road(old, c), road(new, c));
        lemma_strayed_strip(old, u, new, c, pathed(new.hist, a, fs[j].len() as int, road(old, c), road(new, c)));
        assert(a.take(fs[j].len() as int) =~= fs[j]);
    }
    lemma_tally_weave(h, cfg, l, fs[j], xs, o, n, m, u is Transmit, g);
}

/// Loss recovery of a slot that the datagram made, from its first path on.
pub proof fn lemma_born_ran(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId) -> (o: LdRun)
    requires
        unit_at(h, old, u, new, w, w2),
        !w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(new.slots[c].q.h3s.conn.ld),
    ensures
        o.steps.len() == 0,
        paired(o, new.slots[c].q.h3s.conn.ld),
        gone_told(new.slots[c].q),
{
    let q = new.slots[c].q;
    assert(unit_ok(old, u, new) && new.slots.contains_key(c) && !old.slots.contains_key(c)) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
        assert(!old.slots.dom().contains(c));
    }
    let (d, now, rk, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let o = quictls::qsg::rans::lemma_ran_accept(d, 0, now, rk, tp, q, ev);
    lemma_gone_accept(d, 0, now, rk, tp, q, ev);
    lemma_ran_paired(o, q.h3s.conn.ld, q.log, 1, now);
    o
}

/// ... whose life begins with it, woven from its connection's whole history.
#[verifier::spinoff_prover]
pub proof fn lemma_born_woven(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        !w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        world_ok(new, w2),
        new.hist.is_prefix_of(h),
        ld_ok(new.slots[c].q.h3s.conn.ld),
        whole_next(old, u, new, w, w2, fs)[w2.who[c]] == woven(
            new.slots[c].q.h3s.conn.ld,
            new.slots[c].addrs,
            u is Transmit,
            0,
            Seq::empty(),
            w2.ls[w2.who[c]].acts.skip(0),
        ),
{
    let j = w2.who[c];
    assert(world_ok(new, w2) && new.hist.is_prefix_of(h) && !old.slots.contains_key(c) && j >= w.ls.len()) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
        assert(!old.slots.dom().contains(c));
    }
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    assert(ld_ok(new.slots[c].q.h3s.conn.ld)) by {
        reveal(starts_at);
    }
}

/// A slot that the datagram made.
#[verifier::spinoff_prover]
proof fn lemma_tally_born(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        seen_at(h, cfg, new, w2, whole_next(old, u, new, w, w2, fs)),
        !w.who.contains_key(c) && w2.who.contains_key(c),
        l.tp == w2.ls[w2.who[c]].tp,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        tally_slot(h, cfg, l, whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.slots[c].q),
{
    let j = w2.who[c];
    let gs = whole_next(old, u, new, w, w2, fs);
    let q = new.slots[c].q;
    let (n, m) = (q.h3s.conn.ld, new.slots[c].addrs);
    lemma_born_woven(h, cfg, old, u, new, w, w2, fs, c);
    let o = lemma_born_ran(h, old, u, new, w, w2, c);
    lemma_paired_count(o, n);
    lemma_spaces(h, cfg, l, new, w2, gs, c);
    lemma_tally_first(h, cfg, l, w2.ls[j].acts.skip(0), o, n, m, u is Transmit);
    reveal(tally_slot);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

#[verifier::spinoff_prover]
pub proof fn lemma_tally_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
    ensures
        tally_at(h, cfg, ls, run[k], led_of(run, units, k).0, whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(tally_at);
    } else {
        let i = k - 1;
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        lemma_led_step(h, cfg, run, units, i);
        assert forall|j: int| 0 <= j < w.ls.len() implies (#[trigger] w.ls[j]).tp == ls[j].tp by {
            assert(life_grows(w.ls[j], w2.ls[j]));
        }
        lemma_tally_upto(h, cfg, ls, run, units, i);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_cfg_upto(h, cfg, run, units, i);
        lemma_cfg_upto(h, cfg, run, units, k);
        lemma_seen_at(h, cfg, run, units, i);
        lemma_seen_at(h, cfg, run, units, k);
        let (old, u, new) = (run[i], units[i], run[k]);
        let (fs, gs) = (whole_of(run, units, i), whole_of(run, units, k));
        reveal(tally_at);
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies tally_slot(
            h,
            cfg,
            ls[w2.who[c]],
            gs[w2.who[c]],
            new.slots[c].q,
        ) by {
            assert(0 <= w2.who[c] < w2.ls.len());
            assert(w2.ls[w2.who[c]].tp == ls[w2.who[c]].tp);
            if w.who.contains_key(c) {
                lemma_same_who(h, old, u, new, w, w2, c);
                assert(w.ls[w.who[c]].tp == ls[w.who[c]].tp);
                lemma_tally_on(h, cfg, ls[w2.who[c]], old, u, new, w, w2, fs, c);
            } else {
                lemma_tally_born(h, cfg, ls[w2.who[c]], old, u, new, w, w2, fs, c);
            }
        }
    }
}

/// At a view, an open connection's TLS told of the spaces it gave up.
pub proof fn lemma_tally_upto_gone(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        gone_told(run[k].slots[c].q),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    lemma_tally_upto(h, cfg, w.ls, run, units, k);
    reveal(tally_at);
    reveal(tally_slot);
}

/// At view `k`: the open connection of slot `c` counts the PTOs its life's whole acts do, and gave up the spaces they discarded.
pub proof fn lemma_home_tally(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let (a, r) = (whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld);
            &&& 0 <= j < ls.len()
            &&& r.now_state().v.pto_count == pto_count(h, cfg, ls[j], a)
            &&& forall|kd: PacketKind| #[trigger] discarded(h, cfg, ls[j], a, kd) == given_up(r.now_state(), kd)
            &&& !(tls(h, cfg, ls[j], a).0.phase is Failed)
            &&& timed(r.now_state())
        }),
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
    lemma_tally_upto(h, cfg, ls, run, units, k);
    lemma_cfg_upto(h, cfg, run, units, k);
    lemma_seen_at(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    let j = w.who[c];
    assert(w.ls[j].tp == ls[j].tp);
    assert(tally_slot(h, cfg, ls[j], fs[j], run[k].slots[c].q)) by {
        reveal(tally_at);
    }
    assert(run[k].hist.is_prefix_of(h)) by {
        lemma_hist_in(h, cfg, run, units, k);
    }
    reveal(tally_slot);
    lemma_spaces(h, cfg, ls[j], run[k], w, fs, c);
    reveal(spaces_told);
}

pub proof fn lemma_hist_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        run[k].hist.is_prefix_of(h),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::taken::lemma_prefix(h, cfg, run, units, k);
}

} // verus!
