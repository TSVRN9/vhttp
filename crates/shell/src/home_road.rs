//! The open road (`lemma_probe_spent`; master clause E's `Duty::Probe`): at a wait of a connection whose handshake is complete and whose
//! client stayed at one address, that address is validated by a Handshake packet, nobody answered a challenge there, and so quic had room
//! for a 1-RTT probe (quic's api_spec/road.rs). A probe the life's acts owe, quic's recovery owes (`home_probe.rs`), and the poll before
//! the wait left none it could send; so none is owed, but where no packet number is left.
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
use crate::amps::*;
use crate::credit::bare;
use crate::home_fired::*;
use crate::home_pto::{lemma_seen_all, lemma_view_in, seen_all};
use crate::home_probe::*;
use crate::home_tally::*;
use crate::numbers::{lemma_acts_nums, lemma_count_nums, lemma_log_nums};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{answers as answers_to, backed};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
#[cfg(verus_keep_ghost)]
use quic::api_spec::road::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{got_is, got_pkts};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_credit::plain_frames;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::rx_told;

verus! {

// =====================================================================================================================
// The slot alone
// =====================================================================================================================

/// A packet the log took is among those it took.
proof fn lemma_got_there(log: Seq<TlsCall>, i: int) -> (n: int)
    requires
        0 <= i < log.len(),
        log[i] is Got,
    ensures
        0 <= n < got_pkts(log).len(),
        got_pkts(log)[n] == log[i]->Got_p,
    decreases log.len(),
{
    let b = log.drop_last();
    if i < b.len() {
        assert(b[i] == log[i]);
        lemma_got_there(b, i)
    } else {
        got_pkts(b).len() as int
    }
}

/// A frame of the `n`th packet is among them all.
proof fn lemma_plain_there(ps: Seq<SpecPlain>, n: int, f: SpecFrame)
    requires
        0 <= n < ps.len(),
        ps[n].frames.contains(f),
    ensures
        plain_frames(ps).contains(f),
    decreases ps.len(),
{
    let (b, u) = (plain_frames(ps.drop_last()), ps.last().frames);
    if n < ps.len() - 1 {
        assert(ps.drop_last()[n] == ps[n]);
        lemma_plain_there(ps.drop_last(), n, f);
        let i = choose|i: int| 0 <= i < b.len() && b[i] == f;
        assert((b + u)[i] == f);
    } else {
        let i = choose|i: int| 0 <= i < u.len() && u[i] == f;
        assert((b + u)[b.len() + i] == f);
    }
}

/// Nobody answered a challenge on the one path of such a slot, if no PATH_RESPONSE came.
pub proof fn lemma_slot_unanswered(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, s: SpecSlot, x: Addr)
    requires
        crate::dropped::slot_sound(s.q),
        crate::slot_paths::slot_on_paths(s),
        s.q.h3s.conn.v_phase_spec() is Open,
        amp_told(h, o, j, n, a, s.q, s.addrs),
        one_addr(s.addrs, 0, x),
        homebody(h, a, x),
    ensures
        ({
            let ps = s.q.h3s.conn.paths.paths;
            &&& ps.active_spec() == 0 && s.q.h3s.conn.hs.hs_path == 0
            &&& forall|e: int| 0 <= e < tr(ps, 0).len() ==> !(#[trigger] tr(ps, 0)[e] is Answered)
        }),
{
    let c = s.q.h3s.conn;
    let ps = c.paths.paths;
    assert(rx_told(s.q) && bare(frames_in(h, a)) == plain_frames(rx_pkts(c))) by {
        reveal(amp_told);
    }
    lemma_slot_inv(s.q);
    assert(ps.has(ps.active_spec())) by {
        reveal(road_ok);
    }
    assert(ps.has(c.hs.hs_path)) by {
        reveal(crate::dropped::slot_sound);
        assert(quic::api::conn::conn_inv(c));
    }
    quic::api_spec::conn_paths::lemma_conn_paths(c);
    assert(s.addrs.dom() == quic::api_spec::conn_paths::conn_paths(c));
    assert(s.addrs.dom().contains(ps.active_spec()) && s.addrs.dom().contains(c.hs.hs_path));
    let t = tr(ps, ps.active_spec());
    assert forall|e: int| 0 <= e < t.len() implies !(#[trigger] t[e] is Answered) by {
        assert(ev_at(h, a, c.rx_log, ps.active_spec(), t[e], s.addrs)) by {
            reveal(amp_told);
        }
        if t[e] is Answered {
            assert(backed(c.rx_log, ps.active_spec(), t[e]));
            let d = t[e]->Answered_0@;
            let f = SpecFrame::PathResponse(d);
            let v = choose|v: int| 0 <= v < c.rx_log.len() && #[trigger] answers_to(c.rx_log[v], d);
            assert(rx_pkts(c)[v].frames.contains(f));
            lemma_plain_there(rx_pkts(c), v, f);
            let u = choose|u: int| 0 <= u < plain_frames(rx_pkts(c)).len() && plain_frames(rx_pkts(c))[u] == f;
            assert(bare(frames_in(h, a))[u] == f);
            let y = crate::answers::lemma_frame_from(h, a, u);
            assert(home_act(h, a[y.0], x)) by {
                reveal(homebody);
            }
            assert(false);
        }
    }
}

/// The connection of a slot whose log took a Handshake packet is on an open road, if it has one path and no PATH_RESPONSE came.
proof fn lemma_slot_road(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, s: SpecSlot, x: Addr)
    requires
        crate::dropped::slot_sound(s.q),
        crate::slot_paths::slot_on_paths(s),
        s.q.h3s.conn.v_phase_spec() is Open,
        amp_told(h, o, j, n, a, s.q, s.addrs),
        one_addr(s.addrs, 0, x),
        homebody(h, a, x),
        hs_got(s.q.log),
    ensures
        road_ok(s.q.h3s.conn),
        on_open_road(s.q.h3s.conn),
        s.q.h3s.conn.paths.paths.active_spec() == 0,
{
    let c = s.q.h3s.conn;
    let ps = c.paths.paths;
    lemma_slot_inv(s.q);
    assert(rx_told(s.q) && bare(frames_in(h, a)) == plain_frames(rx_pkts(c))) by {
        reveal(amp_told);
    }
    // the Handshake packet
    let pn = choose|pn: u64| #[trigger] was_got(s.q.log, PacketKind::Handshake, pn);
    reveal(was_got);
    let i = choose|i: int| 0 <= i < s.q.log.len() && got_is(#[trigger] s.q.log[i], PacketKind::Handshake, pn);
    let m = lemma_got_there(s.q.log, i);
    assert(rx_pkts(c)[m] == c.rx_log[m].p && c.rx_log[m].p.kind is Handshake);
    quic::api_spec::acks::lemma_got_at(c, m);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(c, PacketKind::Handshake);
    assert(c.spaces.recv_h.received_pns().contains(c.rx_log[m].p.pn));
    reveal(road_ok);
    lemma_slot_unanswered(h, o, j, n, a, s, x);
}

pub proof fn lemma_slot_inv(q: SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        road_ok(q.h3s.conn),
        quic::api_spec::acks::got_tied(q.h3s.conn),
        quic::rfc_conn::q_tied(
            quic::rfc_conn::ends_of(q.h3s.conn),
            quic::rfc_conn::rx_of(q.h3s.conn.rx_log),
            q.h3s.conn.out_log,
            quic::conn::rxq_of(q.h3s.conn),
        ),
        q.h3s.conn.v_live(PacketKind::OneRtt) == (q.tls.hs.phase is Complete),
        quic::api_spec::conn_held::held(q.h3s.conn),
{
    reveal(crate::dropped::slot_sound);
    crate::slept::lemma_sound_told(q);
}

/// While a packet number is left by the count of the packets sent, quic has one.
pub proof fn lemma_number_left(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        crate::outs::sents(a) == sent_log(q),
        count_of(pkts(h, a), PacketKind::OneRtt) < quic::codes::PN_MAX,
    ensures
        q.h3s.conn.spaces.sent_1.next_pn < quic::codes::PN_MAX,
{
    let k = PacketKind::OneRtt;
    let c = q.h3s.conn;
    lemma_slot_inv(q);
    lemma_count_nums(pkts(h, a), k);
    lemma_acts_nums(h, a, k);
    lemma_log_nums(c.out_log, k);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(c);
    assert(quic::conn::pns_built(quic::conn::log_pns(c.out_log, k), 0, quic::conn::rxq_of(c).next_pn(k))) by {
        reveal(quic::rfc_conn::q_tied);
    }
}

/// So in each space of the handshake.
pub proof fn lemma_early_number_left(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, k: PacketKind)
    requires
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        crate::outs::sents(a) == sent_log(q),
        !(k is OneRtt),
        count_of(pkts(h, a), k) < quic::codes::AEAD_CONF_LIMIT,
    ensures
        q.h3s.conn.v_sent(k).next_pn_spec() < quic::codes::AEAD_CONF_LIMIT,
{
    let c = q.h3s.conn;
    lemma_slot_inv(q);
    lemma_count_nums(pkts(h, a), k);
    lemma_acts_nums(h, a, k);
    lemma_log_nums(c.out_log, k);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_sent(c, k);
    assert(quic::conn::pns_built(quic::conn::log_pns(c.out_log, k), 0, quic::conn::rxq_of(c).next_pn(k))) by {
        reveal(quic::rfc_conn::q_tied);
    }
}

/// So in the Handshake space.
pub proof fn lemma_hs_number_left(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        crate::outs::sents(a) == sent_log(q),
        count_of(pkts(h, a), PacketKind::Handshake) < quic::codes::AEAD_CONF_LIMIT,
    ensures
        q.h3s.conn.spaces.sent_h.next_pn < quic::codes::AEAD_CONF_LIMIT,
{
    let k = PacketKind::Handshake;
    let c = q.h3s.conn;
    lemma_slot_inv(q);
    lemma_count_nums(pkts(h, a), k);
    lemma_acts_nums(h, a, k);
    lemma_log_nums(c.out_log, k);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(c);
    assert(quic::conn::pns_built(quic::conn::log_pns(c.out_log, k), 0, quic::conn::rxq_of(c).next_pn(k))) by {
        reveal(quic::rfc_conn::q_tied);
    }
}

// =====================================================================================================================
// At a wait
// =====================================================================================================================

/// A 1-RTT probe timeout expired only once the handshake was complete.
proof fn lemma_probe_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
        all_due(h, cfg, l, a),
        !(tls(h, cfg, l, a).0.phase is Failed),
        owes_probe(a.take(n), PacketKind::OneRtt),
    ensures
        hs_complete(h, cfg, l, a),
    decreases n,
{
    hide(tls::server::spec_on_crypto);
    let (b, k) = (a.take(n), PacketKind::OneRtt);
    if n > 0 {
        let c = a.take(n - 1);
        assert(b.drop_last() =~= c && b.last() == a[n - 1]);
        if a[n - 1] == (Act::Pto { k }) {
            assert(pto_due(h, cfg, l, c, k)) by {
                reveal(all_due);
            }
            assert(hs_complete(h, cfg, l, c)) by {
                reveal(pto_due);
            }
            crate::tally::lemma_discarded_on(h, cfg, l, c, a, PacketKind::Handshake);
        } else {
            lemma_probe_done(h, cfg, l, a, n - 1);
        }
    }
}

/// The log of an open slot whose handshake is complete took a Handshake packet.
pub proof fn lemma_log_got(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        s.slots[c].q.tls.hs.phase is Complete,
    ensures
        hs_got(s.slots[c].q.log),
{
    hide(tls::server::spec_on_crypto);
    let j = w.who[c];
    let (m, q) = (w.ls[j], s.slots[c].q);
    assert(starts(m.acts) && m.acts.len() > 0) by {
        assert(ticks_ok(s.hist, m));
    }
    assert(slot_told(s.hist, s.cfg, m, q)) by {
        reveal(heard_ok);
    }
    assert(tls_fold(cfg.chains, m.tp, q.log).0 == q.tls.hs) by {
        reveal(ran_ok);
    }
    assert(acts_ok(cfg.chains, m.tp, q.log)) by {
        reveal(told_by);
    }
    assert(q.log.take(q.log.len() as int) =~= q.log);
    quictls::api_spec::qs_fed::lemma_done_got(cfg.chains, m.tp, q.log, q.log.len() as int);
}

/// What a wait finds of slot `c`, for `lemma_probe_spent`; each part from the run up to there.
pub open spec fn slot_waits(q: SpecQuicServer) -> bool {
    &&& q.h3s.conn.v_probes_out()
    &&& q.h3s.conn.rs == Some(q.h3s.conn.ld.now_state().v)
    &&& crate::settled::hs_numbers_left(q.h3s.conn)
}

/// `lemma_view_phase`, wherever the client was.
#[verifier::spinoff_prover]
pub proof fn lemma_view_phase_any(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let (a, q) = (whole_of(run, units, k)[j], run[k].slots[c].q);
            &&& 0 <= j < led_of(run, units, k).0.ls.len()
            &&& hs_complete(h, cfg, ls[j], a) == (q.tls.hs.phase is Complete)
            &&& !(tls(h, cfg, ls[j], a).0.phase is Failed)
            &&& !given_up(q.h3s.conn.ld.now_state(), PacketKind::OneRtt)
            &&& view_good(h, cfg, run[k], led_of(run, units, k).0, whole_of(run, units, k))
        }),
{
    hide(server_ok_run);
    let (w, fs, s) = (led_of(run, units, k).0, whole_of(run, units, k), run[k]);
    let j = w.who[c];
    lemma_home_tally(h, cfg, ls, run, units, k, c);
    lemma_viewed_seen(h, cfg, run, units, k);
    reveal(view_good);
    let r = s.slots[c].q.h3s.conn.ld;
    assert(!discarded(h, cfg, ls[j], fs[j], PacketKind::OneRtt));
    assert(spaces_told(h, cfg, ls[j], fs[j], r)) by {
        reveal(spaces_told);
    }
    assert(w.ls[j].tp == ls[j].tp);
    lemma_app_told(h, cfg, ls[j], s, w, fs, c);
}

/// The whole acts of slot `c`'s life: TLS is where the slot's is, and stopped at no error; 1-RTT is not discarded.
#[verifier::spinoff_prover]
pub proof fn lemma_view_phase(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let (a, q) = (whole_of(run, units, k)[j], run[k].slots[c].q);
            &&& 0 <= j < led_of(run, units, k).0.ls.len()
            &&& hs_complete(h, cfg, ls[j], a) == (q.tls.hs.phase is Complete)
            &&& !(tls(h, cfg, ls[j], a).0.phase is Failed)
            &&& !given_up(q.h3s.conn.ld.now_state(), PacketKind::OneRtt)
            &&& view_good(h, cfg, run[k], led_of(run, units, k).0, whole_of(run, units, k))
        }),
{
    hide(server_ok_run);
    lemma_view_phase_any(h, cfg, ls, run, units, k, c);
}

/// A slot whose log took a Handshake packet is on an open road.
#[verifier::spinoff_prover]
pub proof fn lemma_got_road(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        hs_got(run[k].slots[c].q.log),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
    ensures
        road_ok(run[k].slots[c].q.h3s.conn),
        on_open_road(run[k].slots[c].q.h3s.conn),
        run[k].slots[c].q.h3s.conn.paths.paths.active_spec() == 0,
{
    hide(server_ok_run);
    let (w, fs, s) = (led_of(run, units, k).0, whole_of(run, units, k), run[k].slots[c]);
    let j = w.who[c];
    let n = run[k].hist.len() as int;
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_amps_upto(h, cfg, run, units, k);
    assert(amp_told(h, w.owner, j, n, w.ls[j].acts, s.q, s.addrs)) by {
        reveal(amps_told);
    }
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    assert(one_addr(s.addrs, 0, x)) by {
        reveal(seen_all);
        reveal(stands);
    }
    assert(homebody(h, w.ls[j].acts, x)) by {
        reveal(stayed);
    }
    lemma_slot_road(h, w.owner, j, n, w.ls[j].acts, s, x);
}

/// A slot whose handshake is complete is on an open road.
pub proof fn lemma_view_road(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        run[k].slots[c].q.tls.hs.phase is Complete,
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
    ensures
        road_ok(run[k].slots[c].q.h3s.conn),
        on_open_road(run[k].slots[c].q.h3s.conn),
        run[k].slots[c].q.h3s.conn.paths.paths.active_spec() == 0,
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    assert(hs_got(run[k].slots[c].q.log)) by {
        reveal(view_good);
        lemma_log_got(h, cfg, run[k], w, fs, c);
    }
    lemma_got_road(h, cfg, ls, run, units, k, c, x);
}

/// A 1-RTT probe owed by the acts: the slot's handshake is complete.
#[verifier::spinoff_prover]
proof fn lemma_view_done(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        owes_probe(whole_of(run, units, k)[led_of(run, units, k).0.who[c]], PacketKind::OneRtt),
    ensures
        run[k].slots[c].q.tls.hs.phase is Complete,
        run[k].slots[c].q.h3s.conn.ld.now_state().v.probes_owed[2] > 0,
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
    let j = w.who[c];
    let a = fs[j];
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_due_upto(h, cfg, ls, run, units, k, j, x);
    assert(a.take(a.len() as int) =~= a);
    lemma_probe_done(h, cfg, ls[j], a, a.len() as int);
    lemma_home_probe(h, cfg, run, units, k, c, PacketKind::OneRtt);
}

/// At a view whose slot has sent the probes it could: the acts owe no 1-RTT probe, or no packet number is left.
pub proof fn lemma_probe_spent(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        slot_waits(run[k].slots[c].q),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let a = whole_of(run, units, k)[j];
            owes_probe(a, PacketKind::OneRtt) ==> spent(h, cfg, ls[j], a)
        }),
{
    hide(server_ok_run);
    let (w, fs, q) = (led_of(run, units, k).0, whole_of(run, units, k), run[k].slots[c].q);
    let j = w.who[c];
    let (a, b) = (fs[j], w.ls[j].acts);
    if owes_probe(a, PacketKind::OneRtt) && count_of(pkts(h, a), PacketKind::OneRtt) < quic::codes::PN_MAX {
        lemma_view_done(h, cfg, ls, run, units, k, c, x);
        lemma_view_road(h, cfg, ls, run, units, k, c, x);
        lemma_slot_inv(q);
        lemma_sent_count(h, cfg, run, units, k, c);
        lemma_number_left(h, b, q);
        lemma_probe_gone(q.h3s.conn);
    }
}

/// The life's acts sent what the connection has, and the whole ones the same packets.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_count(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let (w, j) = (led_of(run, units, k).0, led_of(run, units, k).0.who[c]);
            &&& crate::outs::sents(w.ls[j].acts) == sent_log(run[k].slots[c].q)
            &&& pkts(h, whole_of(run, units, k)[j]) == pkts(h, w.ls[j].acts)
        }),
{
    hide(server_ok_run);
    let (w, s) = (led_of(run, units, k).0, run[k]);
    let j = w.who[c];
    crate::begun::lemma_sends_at(h, cfg, run, units, k);
    lemma_view_in(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    let (a, b) = (whole_of(run, units, k)[j], w.ls[j].acts);
    assert(strip(a) == strip(b) && starts(a) && starts(b)) by {
        reveal(wholes);
        assert(ticks_ok(s.hist, w.ls[j]));
    }
    lemma_blind(h, a);
    lemma_blind(h, b);
}

} // verus!
