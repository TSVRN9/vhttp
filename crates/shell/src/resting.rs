//! `master::rests` of the server's own lives. The run cut where a wait began (`cut_run`) is a server's run of the history as it was then,
//! so what is proved of the end of a run is said of the wait, by that history.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cut_run::*;
use crate::decided::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_pto::*;
use crate::home_rtt::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::used::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::waiting;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;
#[allow(unused_imports)]
use tls::flight::Level;

#[cfg(verus_keep_ghost)]
use crate::outs::lives_told;

verus! {

// =====================================================================================================================
// The client stayed, by the history a view has
// =====================================================================================================================

proof fn lemma_stayed_then(h: Seq<Ev>, g: Seq<Ev>, s: SpecServer, w: World, j: int, x: Addr)
    requires
        world_ok(s, w),
        s.hist == g,
        g.is_prefix_of(h),
        0 <= j < w.ls.len(),
        stayed(h, w, j, x),
    ensures
        stayed(g, w, j, x),
{
    reveal(homebody);
    reveal(stayed);
    let a = w.ls[j].acts;
    assert(owns(g, w.owner, w.ls[j], j));
    assert forall|at: int| 0 <= at < g.len() implies #[trigger] g[at] == h[at] by {}
    assert forall|i: int| 0 <= i < a.len() implies home_act(g, #[trigger] a[i], x) by {
        assert(home_act(h, a[i], x));
        match a[i] {
            Act::Opened { at, .. } => assert(takes(a[i], at)),
            Act::Refused { at, .. } => assert(takes(a[i], at)),
            _ => {},
        }
    }
}

// =====================================================================================================================
// What was received is used
// =====================================================================================================================

/// What a life left nothing of, it left nothing of with recovery's acts among its own.
proof fn lemma_blind_taken(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        all_taken(h, a),
        strip(a) == strip(b),
        starts(a),
        starts(b),
    ensures
        all_taken(h, b),
{
    reveal(all_taken);
    lemma_blind(h, a);
    lemma_blind(h, b);
    assert(frames_in(h, a) == frames_in(h, b));
    assert forall|lv: Level| #[trigger] tls_fed(b, lv) >= in_order_of(crypto_chunks(frames_in(h, b), kind_at(lv))).len() by {
        crate::blind_rest::lemma_strip_reads(a, 0, lv);
        crate::blind_rest::lemma_strip_reads(b, 0, lv);
        assert(tls_fed(a, lv) == tls_fed(b, lv));
    }
    assert forall|id: u64| id % 2 == 0 && !(#[trigger] h3_read(b, id)).1 implies dropped(frames_in(h, b), id) || h3_read(b, id).0 >= bytes_in(
        frames_in(h, b), id).len() && !ended_at(frames_in(h, b), id, h3_read(b, id).0) by {
        crate::blind_rest::lemma_strip_reads(a, id, Level::Initial);
        crate::blind_rest::lemma_strip_reads(b, id, Level::Initial);
        assert(h3_read(a, id) == h3_read(b, id));
    }
}

/// With nothing in recovery's queue, the controller has taken every packet the acts decide.
proof fn lemma_none_uncounted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, i: int)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        r.now_state().v.backlog.len() == 0,
        0 <= i < pkts(h, a).len(),
    ensures
        !uncounted(h, cfg, l, a, pkts(h, a)[i]),
{
    hide(discarded);
    let (s, n, y) = (r.now_state(), r.steps.len() as int, pkts(h, a)[i]);
    assert(agrees(a, r, n) && discarded(h, cfg, l, a, y.k) == quic::api_spec::ld_gone::given_up(s, y.k)) by {
        reveal(seen_all);
        reveal(stands);
    }
    reveal(agrees);
    assert(waiting(s.v.backlog).len() == 0);
    if uncounted(h, cfg, l, a, y) {
        assert(decided(a, y.k, y.pn));
        assert(in_queue(s, y.k, y.pn));
        assert(false);
    }
}

/// A slot that has counted all has nothing in recovery's queue.
#[verifier::spinoff_prover]
pub proof fn lemma_queue_empty(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        crate::settled::slot_counted(run[k], c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        run[k].slots[c].q.h3s.conn.ld.now_state().v.backlog.len() == 0,
        !quic::api::recovery::rec_has_backlog(run[k].slots[c].q.h3s.conn.ld.now_state().v),
{
    reveal(crate::settled::slot_counted);
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// Of the wait of unit `k`: the acts its life had then are those of the run cut there, whose client stayed.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_home(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        ({
            let (r2, u2) = cut(run, units, k);
            &&& server_ok_run(run[k].hist, cfg, r2, u2)
            &&& r2[k] == run[k] && u2.len() == k
            &&& led_of(r2, u2, k) == led_of(run, units, k) && whole_of(r2, u2, k) == whole_of(run, units, k)
            &&& stayed(run[k].hist, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x)
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    lemma_view_in(h, cfg, run, units, k);
    assert(run.len() == units.len() + 1) by {
        lemma_run_len(h, cfg, run, units);
    }
    lemma_cut(h, cfg, run, units, k);
    lemma_cut_lives(run, units, k, k);
    lemma_stayed_then(h, run[k].hist, run[k], w, w.who[c], x);
}

pub proof fn lemma_run_len(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        run.len() == units.len() + 1,
{
}

/// The controller has taken all, by the history as it was at the wait.
proof fn lemma_settled_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        crate::settled::slot_counted(run[k], c),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        none_unsettled(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    hide(uncounted);
    let (s, w, g) = (run[k], led_of(run, units, k).0, run[k].hist);
    let j = w.who[c];
    let (l, a) = (ls[j], whole_of(run, units, k)[j]);
    let (r2, u2) = cut(run, units, k);
    lemma_cut_home(h, cfg, run, units, k, c, x);
    lemma_seen_all(g, cfg, ls, r2, u2, k, c, x);
    lemma_queue_empty(h, cfg, run, units, k, c);
    assert forall|i: int| 0 <= i < pkts(g, a).len() implies !uncounted(g, cfg, l, a, #[trigger] pkts(g, a)[i]) by {
        lemma_none_uncounted(g, cfg, l, a, s.slots[c].q.h3s.conn.ld, s.slots[c].addrs, x, i);
    }
    reveal(none_unsettled);
}

/// No probe is owed of the Handshake space, once the client's address is validated and until the handshake is complete.
#[verifier::opaque]
spec fn hs_probed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    under_way(h, cfg, l, a, Duty::Probe(PacketKind::Handshake, 0)) ==> !owes_probe(a, PacketKind::Handshake)
}

/// Nor, before the client's first Handshake packet, one that what came from it leaves room for.
#[verifier::opaque]
spec fn first_probed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|k: PacketKind| early(h, cfg, l, a, Duty::Probe(k, 0)) ==> !#[trigger] owes_probe(a, k)
}

/// A probe that is due went out, by the history as it was at the wait.
#[verifier::spinoff_prover]
proof fn lemma_probed_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        crate::settled::slot_sent(run[k], c),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let a = whole_of(run, units, k)[j];
            &&& owes_probe(a, PacketKind::OneRtt) ==> spent(run[k].hist, cfg, ls[j], a)
            &&& hs_probed(run[k].hist, cfg, ls[j], a)
            &&& first_probed(run[k].hist, cfg, ls[j], a)
        }),
{
    hide(server_ok_run);
    let (r2, u2) = cut(run, units, k);
    lemma_cut_home(h, cfg, run, units, k, c, x);
    let q = run[k].slots[c].q;
    assert(run[k].slots.contains_key(c) && crate::dropped::slot_sound(run[k].slots[c].q)) by {
        reveal(crate::settled::slot_sent);
    }
    crate::slept::lemma_view_slot(h, cfg, run, units, k, c);
    assert(crate::home_road::slot_waits(q)) by {
        reveal(crate::settled::slot_sent);
        reveal(crate::settled::owes_none);
        assert(crate::settled::owes_none(q));
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(q.h3s.conn);
    }
    crate::home_road::lemma_probe_spent(run[k].hist, cfg, ls, r2, u2, k, c, x);
    reveal(hs_probed);
    if under_way(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], Duty::Probe(PacketKind::Handshake, 0)) {
        crate::home_early::lemma_hs_probe_spent(run[k].hist, cfg, ls, r2, u2, k, c, x);
    }
    reveal(first_probed);
    let (l, a) = (ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]);
    assert forall|kd: PacketKind| early(run[k].hist, cfg, l, a, Duty::Probe(kd, 0)) implies !#[trigger] owes_probe(a, kd) by {
        crate::home_first::lemma_first_probe_spent(run[k].hist, cfg, ls, r2, u2, k, c, x, kd);
    }
}

/// Every packet acknowledged or lost is counted.
#[verifier::opaque]
pub open spec fn none_unsettled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < pkts(h, a).len() ==> !uncounted(h, cfg, l, a, #[trigger] pkts(h, a)[i])
}

/// All that was received is used, by the history as it was at the wait.
#[verifier::spinoff_prover]
proof fn lemma_taken_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        crate::settled::slot_flushed(run[k], c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        all_taken(run[k].hist, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let j = w.who[c];
    let (a, b) = (whole_of(run, units, k)[j], w.ls[j].acts);
    lemma_view_in(h, cfg, run, units, k);
    assert(0 <= j < w.ls.len() && s.slots.contains_key(c)) by {
        assert(w.who.dom().contains(c));
    }
    crate::owed::lemma_slot_known(h, cfg, run, units, k, c);
    crate::used::lemma_cfg_at(h, cfg, run, units, k);
    crate::used::lemma_all_pumped(h, cfg, run, units, k);
    crate::why_run::lemma_led_known(h, cfg, run, units, k);
    crate::used::lemma_flushed_idle(s, w, c);
    lemma_idle_used(s.hist, cfg, w.ls[j], s.slots[c].q);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(strip(a) == strip(b) && starts(a) && starts(b)) by {
        reveal(wholes);
        assert(ticks_ok(s.hist, w.ls[j]));
    }
    lemma_blind_taken(s.hist, b, a);
}

/// `l` wrote what life `j` had written by the end of the run.
#[verifier::opaque]
pub closed spec fn wrote_last(run: Seq<SpecServer>, units: Seq<Unit>, l: Life, j: int) -> bool {
    l.out == led_of(run, units, units.len() as int).0.ls[j].out
}

/// A life with the same record but for its acts wrote the same.
pub(crate) proof fn lemma_wrote_last(run: Seq<SpecServer>, units: Seq<Unit>, t: Life, l: Life, j: int)
    requires
        t == led_of(run, units, units.len() as int).0.ls[j],
        same_life(t, l),
    ensures
        wrote_last(run, units, l, j),
{
    reveal(wrote_last);
    reveal(same_life);
}

proof fn lemma_run_slots(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        run[k].slots.contains_key(c),
{
    hide(server_ok_run);
    lemma_view_in(h, cfg, run, units, k);
    assert(led_of(run, units, k).0.who.dom().contains(c));
}

/// No GOAWAY the life wrote by the end excludes what the slot had accepted at the view.
proof fn lemma_excluded_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots.contains_key(c),
        wrote_last(run, units, ls[led_of(run, units, k).0.who[c]], led_of(run, units, k).0.who[c]),
    ensures
        crate::never_out::never_excluded(run[k].slots[c].q, ls[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let m = led_of(run, units, units.len() as int).0.ls[j];
    crate::never_out::lemma_never_excluded(h, cfg, run, units, k, c);
    reveal(crate::never_out::never_excluded);
    reveal(wrote_last);
    assert forall|x: u64| #[trigger] kept_out_by(ls[j], x) == kept_out_by(m, x) by {}
}

/// Duty by duty.
#[verifier::spinoff_prover]
proof fn lemma_duties(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        all_taken(h, a),
        none_unsettled(h, cfg, l, a),
        owes_probe(a, PacketKind::OneRtt) ==> spent(h, cfg, l, a),
        hs_probed(h, cfg, l, a),
        first_probed(h, cfg, l, a),
        crate::rest_held::none_owed(h, cfg, l, a),
        crate::rest_echo::echoes_quiet(h, cfg, l, a),
    ensures
        crate::home_wake::woken(h, cfg, l, a, until) ==> rested_ok(h, cfg, l, a, until),
        forall|d: Duty| lifted(h, cfg, l, a, d) && !(d is Wake) ==> !#[trigger] owes(h, cfg, l, a, until, d),
{
    lemma_taken_unused(h, cfg, l, a, until);
    reveal(none_unused);
    reveal(rested_ok);
    assert forall|d: Duty| lifted(h, cfg, l, a, d) && (d is Wake ==> crate::home_wake::woken(h, cfg, l, a, until)) implies !#[trigger] owes(h, cfg, l, a, until, d) by {
        match d {
            Duty::Settle(i) => {
                reveal(none_unsettled);
                lemma_settle_debt(h, cfg, l, a, until, i);
            },
            Duty::Tls(lv, n) => assert(!owes(h, cfg, l, a, until, Duty::Tls(lv, n))),
            Duty::Read(id, n) => assert(!owes(h, cfg, l, a, until, Duty::Read(id, n))),
            Duty::Probe(k, n) => if k is OneRtt {
                lemma_probe_debt(h, cfg, l, a, until, n);
            } else if under_way(h, cfg, l, a, d) {
                lemma_early_debt(h, cfg, l, a, until, k, n);
            } else if early(h, cfg, l, a, d) {
                lemma_first_debt(h, cfg, l, a, until, k, n);
            } else {
                lemma_owed_debt(h, cfg, l, a, until, d);
            },
            Duty::Wake(t) => crate::home_wake::lemma_wake_paid(h, cfg, l, a, until, t),
            Duty::Fin(id) => assert(!owes(h, cfg, l, a, until, Duty::Fin(id))),
            Duty::Echo(n, y) => {
                reveal(crate::rest_echo::echoes_quiet);
                assert(!owes(h, cfg, l, a, until, Duty::Echo(n, y)));
            },
            Duty::Crypto(k, o) if under_way(h, cfg, l, a, d) || early(h, cfg, l, a, d) => {
                reveal(crate::rest_held::none_owed);
                crate::home_crypto::lemma_hs_paid(h, cfg, l, a, until, k, o);
            },
            Duty::Done | Duty::Retire(_) | Duty::Stop(_) | Duty::Data(_) | Duty::StreamData(..) | Duty::Streams(_) | Duty::Stream(..) | Duty::Reset(_) | Duty::Reply(_) | Duty::Control | Duty::Challenge(_) | Duty::Crypto(..) => lemma_owed_debt(h, cfg, l, a, until, d),
            _ => {},
        }
    }
}

proof fn lemma_probe_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: nat)
    requires
        owes_probe(a, PacketKind::OneRtt) ==> spent(h, cfg, l, a),
    ensures
        !owes(h, cfg, l, a, until, Duty::Probe(PacketKind::OneRtt, n)),
{
    hide(spent);
}

proof fn lemma_early_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind, n: nat)
    requires
        hs_probed(h, cfg, l, a),
        under_way(h, cfg, l, a, Duty::Probe(k, n)),
    ensures
        !owes(h, cfg, l, a, until, Duty::Probe(k, n)),
{
    hide(hs_complete);
    reveal(hs_probed);
}

proof fn lemma_first_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind, n: nat)
    requires
        first_probed(h, cfg, l, a),
        early(h, cfg, l, a, Duty::Probe(k, n)),
    ensures
        !owes(h, cfg, l, a, until, Duty::Probe(k, n)),
{
    hide(hs_complete);
    reveal(first_probed);
    assert(early(h, cfg, l, a, Duty::Probe(k, 0)));
}

proof fn lemma_owed_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        crate::rest_held::none_owed(h, cfg, l, a),
        d is Control || (d matches Duty::Challenge(x) && !owes_wide(h, cfg, l, a, x)) || past_handshake(h, cfg, l, a, d) || d is Done && tracked(h, cfg, l, a) < quic::api::recovery::MAX_RECORDS || d is Retire || d is Stop || params_ok(cfg) && (d is Data || d is StreamData || d is Streams) || d is Stream || (d matches Duty::Reset(id) && (reset_by(frames_out(h, a), id) || stopped_by(frames_in(h, a), id) || cut_ground(h, cfg, l, a, id) || (turned_away(h, l, a, id) || turns_away(h, l, a, id)) && h3_read(a, id).0 > 0)) || (d is Reply && hs_complete(h, cfg, l, a) && may_go(h, cfg, l, a) && !spent(h, cfg, l, a) && !all_busy(h, cfg, l, a)),
    ensures
        !owes(h, cfg, l, a, until, d),
{
    reveal(crate::rest_held::none_owed);
    reveal(crate::home_streams::streams_quiet);
    if d is Control || (d matches Duty::Challenge(x) && !owes_wide(h, cfg, l, a, x)) || past_handshake(h, cfg, l, a, d) {
        crate::home_begun::lemma_begun_paid(h, cfg, l, a, until, d);
    }
    if d is Streams {
        reveal(crate::home_over::opens_quiet);
    }
    if let Duty::Reply(id) = d {
        crate::home_replies::lemma_reply_paid(h, cfg, l, a, until, id);
    }
    if let Duty::Reset(id) = d {
        if may_go(h, cfg, l, a) && !spent(h, cfg, l, a) && hs_complete(h, cfg, l, a) {
            crate::home_replies::lemma_stop_paid(h, cfg, l, a, id);
        }
    }
    if let Duty::Stream(id, o) = d {
        if may_go(h, cfg, l, a) && !spent(h, cfg, l, a) && hs_complete(h, cfg, l, a) && !(is_new(h, l, a, id, o) && held_up(h, cfg, l, a, id)) {
            if is_new(h, l, a, id, o) {
                crate::home_new::lemma_new_paid(h, cfg, l, a, id, o);
            } else {
                crate::home_sent::lemma_old_paid(h, cfg, l, a, id, o);
            }
        }
    }
}

proof fn lemma_settle_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, i: int)
    requires
        0 <= i < pkts(h, a).len() ==> !uncounted(h, cfg, l, a, pkts(h, a)[i]),
    ensures
        !owes(h, cfg, l, a, until, Duty::Settle(i)),
{
}

/// At the wait of unit `k`, by the acts the life of slot `c` had then.
proof fn lemma_rested_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Addr, until: Option<u64>)
    requires
        server_ok_run(h, cfg, run, units),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        0 <= k < units.len(),
        crate::settled::slot_flushed(run[k], c),
        units[k] is Observe,
        tps_as(led_of(run, units, k).0, ls),
        crate::home_sent::outs_as(led_of(run, units, k).0, ls),
        crate::home_begun::begun_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        crate::home_streams::fed(cfg, run[k].slots[c].q),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        wrote_last(run, units, ls[led_of(run, units, k).0.who[c]], led_of(run, units, k).0.who[c]),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let (g, l, a) = (run[k].hist, ls[j], whole_of(run, units, k)[j]);
            &&& crate::settled::slot_waited(run[k], c, until) ==> rested_ok(g, cfg, l, a, until)
            &&& forall|d: Duty| lifted(g, cfg, l, a, d) && !(d is Wake) ==> !#[trigger] owes(g, cfg, l, a, until, d)
        }),
        crate::id_quiet::id_still(run[k].slots[c].q, run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    crate::settled::lemma_flushed_counted(run[k], c);
    lemma_settled_at(h, cfg, run, units, ls, k, c, x);
    lemma_taken_at(h, cfg, run, units, k, c);
    assert(run[k].slots.contains_key(c)) by {
        lemma_run_slots(h, cfg, run, units, k, c);
    }
    lemma_excluded_at(h, cfg, run, units, ls, k, c);
    crate::settled::lemma_flushed_sent(run[k], c);
    lemma_probed_at(h, cfg, run, units, ls, k, c, x);
    crate::rest_held::lemma_held_at(h, cfg, run, units, ls, k, c, x);
    if crate::settled::slot_waited(run[k], c, until) {
        assert(quic::api_spec::conn_paths::tp_rest(run[k].slots[c].q.h3s.conn.hs.local_tp@, cfg.params@)) by {
            reveal(crate::home_streams::fed);
        }
        crate::home_wake::lemma_woken_at(h, cfg, run, units, ls, k, c, x, until);
    }
    crate::rest_echo::lemma_echo_quiet_at(h, cfg, run, units, ls, k, c, x);
    lemma_duties(run[k].hist, cfg, ls[j], whole_of(run, units, k)[j], until);
}

/// ... `ts` are lives whose beginnings the history tells.
pub proof fn lemma_rested_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, k: int, c: ConnId, x: Addr, until: Option<u64>)
    requires
        server_ok_run(h, cfg, run, units),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        lives_told(h, cfg, ts),
        0 <= k < units.len(),
        crate::settled::slot_flushed(run[k], c),
        units[k] is Observe,
        tps_as(led_of(run, units, k).0, ts),
        tps_as(led_of(run, units, k).0, ls),
        crate::home_sent::outs_as(led_of(run, units, k).0, ls),
        crate::home_begun::begun_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        wrote_last(run, units, ls[led_of(run, units, k).0.who[c]], led_of(run, units, k).0.who[c]),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let (g, l, a) = (run[k].hist, ls[j], whole_of(run, units, k)[j]);
            &&& crate::settled::slot_waited(run[k], c, until) ==> rested_ok(g, cfg, l, a, until)
            &&& forall|d: Duty| lifted(g, cfg, l, a, d) && !(d is Wake) ==> !#[trigger] owes(g, cfg, l, a, until, d)
        }),
        crate::id_quiet::id_still(run[k].slots[c].q, run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    crate::home_streams::lemma_fed_at(h, cfg, run, units, ts, ls, k, c, x);
    lemma_rested_at(h, cfg, run, units, ls, k, c, x, until);
}

/// What of `lifted` rests on the output alone, not on the work left: the probes (of a handshake under way or not yet, too), the challenges, and
/// what waits for time. So it is said of a
/// connection in the backlog too.
pub open spec fn sent_duty(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Duty) -> bool {
    ||| d matches Duty::Probe(k, _) && k is OneRtt
    ||| d is Probe && (under_way(h, cfg, l, a, d) || early(h, cfg, l, a, d))
    ||| d matches Duty::Challenge(x) && !owes_wide(h, cfg, l, a, x)
    ||| d matches Duty::Wake(t) && timer_at(h, cfg, l, a, t)
}

/// `lemma_rested_told` of any slot, with work left or not, for the duties `sent_duty`.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, k: int, c: ConnId, x: Addr, until: Option<u64>, d: Duty)
    requires
        server_ok_run(h, cfg, run, units),
        lives_told(h, cfg, ts),
        0 <= k < units.len(),
        crate::settled::slot_sent(run[k], c),
        tps_as(led_of(run, units, k).0, ts),
        tps_as(led_of(run, units, k).0, ls),
        crate::home_begun::begun_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        d is Wake ==> crate::settled::slot_waited(run[k], c, until),
        sent_duty(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], d),
    ensures
        !owes(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], until, d),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (g, l, a, q) = (run[k].hist, ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    assert(run[k].slots.contains_key(c) && crate::dropped::slot_sound(q)) by {
        reveal(crate::settled::slot_sent);
    }
    match d {
        Duty::Probe(kd, n) => {
            lemma_probed_at(h, cfg, run, units, ls, k, c, x);
            if kd is OneRtt {
                lemma_probe_debt(g, cfg, l, a, until, n);
            } else if under_way(g, cfg, l, a, d) {
                lemma_early_debt(g, cfg, l, a, until, kd, n);
            } else {
                lemma_first_debt(g, cfg, l, a, until, kd, n);
            }
        },
        Duty::Challenge(_) => {
            crate::used::lemma_all_pumped(h, cfg, run, units, k);
            assert(quictls::rested::pumped(q.h3s)) by {
                reveal(crate::used::all_pumped);
            }
            let (r2, u2) = cut(run, units, k);
            lemma_cut_home(h, cfg, run, units, k, c, x);
            crate::home_begun::lemma_begun(g, cfg, ls, r2, u2, k, c, x);
            crate::home_begun::lemma_begun_paid(g, cfg, l, a, until, d);
        },
        Duty::Wake(t) => {
            crate::home_streams::lemma_ours_at(h, cfg, run, units, ts, ls, k, c, x);
            crate::home_wake::lemma_woken_at(h, cfg, run, units, ls, k, c, x, until);
            crate::home_wake::lemma_wake_paid(g, cfg, l, a, until, t);
        },
        _ => {},
    }
}

/// What of `lifted` rests on recovery's queue being empty, not on the other work left: that each packet decided is counted, and that what was
/// sent once is out.
pub open spec fn again_duty(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Duty) -> bool {
    ||| d is Settle || d is Retire || d is Stop
    ||| d is Echo && tracked(h, cfg, l, a) < quic::api::recovery::MAX_RECORDS
    ||| d is Done && tracked(h, cfg, l, a) < quic::api::recovery::MAX_RECORDS
    ||| d is Crypto && (under_way(h, cfg, l, a, d) || early(h, cfg, l, a, d))
    ||| d matches Duty::Stream(id, o) && o < high(frames_out(h, a), id)
    ||| d matches Duty::Reset(id) && reset_by(frames_out(h, a), id)
}

/// Duty by duty.
#[verifier::spinoff_prover]
proof fn lemma_again_duties(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        none_unsettled(h, cfg, l, a),
        crate::rest_held::none_again(h, cfg, l, a),
        crate::rest_echo::echoes_quiet(h, cfg, l, a),
        again_duty(h, cfg, l, a, d),
    ensures
        !owes(h, cfg, l, a, until, d),
{
    reveal(crate::rest_held::none_again);
    match d {
        Duty::Settle(i) => {
            reveal(none_unsettled);
            lemma_settle_debt(h, cfg, l, a, until, i);
        },
        Duty::Echo(n, y) => {
            reveal(crate::rest_echo::echoes_quiet);
            assert(!owes(h, cfg, l, a, until, Duty::Echo(n, y)));
        },
        Duty::Crypto(k, o) => crate::home_crypto::lemma_hs_paid(h, cfg, l, a, until, k, o),
        Duty::Stream(id, o) => {
            if may_go(h, cfg, l, a) && !spent(h, cfg, l, a) && hs_complete(h, cfg, l, a) {
                crate::home_sent::lemma_byte_paid(h, cfg, l, a, id, o);
            }
        },
        Duty::Reset(id) => {
            if may_go(h, cfg, l, a) && !spent(h, cfg, l, a) && hs_complete(h, cfg, l, a) {
                crate::home_reset::lemma_cut_paid(h, cfg, l, a, id);
            }
        },
        Duty::Done => lemma_again_done(h, cfg, l, a, until),
        _ => {},
    }
}

/// HANDSHAKE_DONE, while the table of packets sent holds any place.
#[verifier::spinoff_prover]
proof fn lemma_again_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        crate::rest_held::none_again(h, cfg, l, a),
        tracked(h, cfg, l, a) < quic::api::recovery::MAX_RECORDS,
    ensures
        !owes(h, cfg, l, a, until, Duty::Done),
{
    reveal(crate::rest_held::none_again);
}

/// `lemma_rested_told` of any slot with nothing in recovery's queue, for the duties `again_duty`.
#[verifier::spinoff_prover]
pub proof fn lemma_again_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, k: int, c: ConnId, x: Addr, until: Option<u64>, d: Duty)
    requires
        server_ok_run(h, cfg, run, units),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        lives_told(h, cfg, ts),
        0 <= k < units.len(),
        crate::settled::slot_counted(run[k], c),
        units[k] is Observe,
        tps_as(led_of(run, units, k).0, ts),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        again_duty(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], d),
    ensures
        !owes(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], until, d),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    assert(crate::dropped::slot_sound(run[k].slots[c].q)) by {
        reveal(crate::settled::slot_counted);
        reveal(crate::settled::slot_sent);
    }
    crate::home_streams::lemma_ours_at(h, cfg, run, units, ts, ls, k, c, x);
    lemma_settled_at(h, cfg, run, units, ls, k, c, x);
    crate::rest_held::lemma_again_at(h, cfg, run, units, ls, k, c, x);
    crate::rest_echo::lemma_echo_quiet_at(h, cfg, run, units, ls, k, c, x);
    lemma_again_duties(run[k].hist, cfg, ls[j], whole_of(run, units, k)[j], until, d);
}

#[verifier::spinoff_prover]
pub proof fn lemma_rests(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        crate::gone_told::run_told(h, cfg, run, units, ts),
        one_clock(h),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < led_of(run, units, units.len() as int).0.ls.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        one_address(h, ls[j], x),
        lives_told(h, cfg, ts),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        crate::home_sent::outs_as(led_of(run, units, units.len() as int).0, ls),
        crate::home_begun::begun_as(led_of(run, units, units.len() as int).0, ls),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
    ensures
        rests(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let l = ls[j];
    assert forall|at: int| 0 <= at < h.len() implies ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> rested_by(h, cfg, l, at, until)) by {
        if let Ev::Clock { slept: Some(until), .. } = h[at] {
            if until_tick(l, at) is Some && open_then(h, cfg, l, until_tick(l, at)->0, at) {
                let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at });
                let a = l.acts.take(i);
                assert(until_tick(l, at) == Some(a));
                let k = lemma_read_unit(h, cfg, run, units, n, j, i, at);
                let w = led_of(run, units, k).0;
                if works_on(l.acts, a.len() as int) {
                    lemma_open_then(h, cfg, run, units, k, j);
                } else if !end_known(h, cfg, l, a, at) {
                    crate::open_until::lemma_open_unended(h, cfg, run, units, ts, ls, k, j);
                } else {
                    crate::open_until::lemma_open_later(h, cfg, run, units, ts, ls, k, j, x);
                }
                let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open;
                lemma_stayed_at(h, cfg, run, units, ts, k, n, j, x);
                lemma_stayed_at(h, cfg, run, units, ls, k, n, j, x);
                crate::home_sent::lemma_outs_at(h, cfg, run, units, ls, k, n);
                crate::home_begun::lemma_begun_at(h, cfg, run, units, ls, k, n);
                lemma_wrote_last(run, units, ts[j], ls[j], j);
                lemma_read_state(h, cfg, run, units, k, c, until);
                lemma_rested_told(h, cfg, run, units, ts, ls, k, c, x, until);
                crate::home_tally::lemma_hist_in(h, cfg, run, units, k);
                assert(h.take(at) =~= run[k].hist);
            }
        }
    }
    reveal(rests);
}


// =====================================================================================================================
// A client that moved
// =====================================================================================================================

/// The lives of an earlier view have the same transport parameters.
#[verifier::spinoff_prover]
pub proof fn lemma_tps_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= m <= units.len(),
        crate::home_rtt::tps_as(led_of(run, units, m).0, ls),
    ensures
        crate::home_rtt::tps_as(led_of(run, units, k).0, ls),
    decreases m - k,
{
    hide(server_ok_run);
    if k < m {
        let (w, g) = (led_of(run, units, m - 1).0, led_of(run, units, m).0);
        crate::owed::lemma_step_known(h, cfg, run, units, m - 1);
        crate::slept::lemma_led_lens(h, cfg, run, units, m - 1, m);
        assert forall|j: int| 0 <= j < w.ls.len() implies (#[trigger] w.ls[j]).tp == ls[j].tp by {
            assert(life_grows(w.ls[j], g.ls[j]));
            assert(g.ls[j].tp == ls[j].tp);
        }
        lemma_tps_back(h, cfg, run, units, ls, k, m - 1);
    }
}

/// Once the handshake is complete: HTTP/3's control stream is written, and the keys of the handshake are gone.
#[verifier::spinoff_prover]
pub proof fn lemma_control_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        crate::home_rtt::tps_as(led_of(run, units, k).0, ls),
        crate::home_begun::begun_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        quictls::rested::pumped(run[k].slots[c].q.h3s),
        crate::dropped::slot_sound(run[k].slots[c].q),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let a = whole_of(run, units, k)[j];
            hs_complete(h, cfg, ls[j], a) ==> crate::home_begun::control_begun(ls[j]) && forall|kd: PacketKind| !(kd is OneRtt)
                ==> #[trigger] discarded(h, cfg, ls[j], a, kd)
        }),
{
    hide(server_ok_run);
    let (w, s) = (led_of(run, units, k).0, run[k]);
    let (j, q) = (w.who[c], s.slots[c].q);
    crate::home_road::lemma_view_phase_any(h, cfg, ls, run, units, k, c);
    if hs_complete(h, cfg, ls[j], whole_of(run, units, k)[j]) {
        crate::owed::lemma_slot_known(h, cfg, run, units, k, c);
        assert(q.h3s.started) by {
            reveal(crate::dropped::slot_sound);
            quictls::rested::lemma_runs(q);
        }
        crate::home_begun::lemma_control_out(s.hist, s.cfg, w.ls[j], q);
        let a = whole_of(run, units, k)[j];
        lemma_wholes_upto(h, cfg, run, units, k, k);
        assert(strip(a) == strip(w.ls[j].acts)) by {
            reveal(wholes);
        }
        assert(quictls::api_spec::qs_gone::hs_got(q.log)) by {
            reveal(crate::home_fired::view_good);
            crate::home_road::lemma_log_got(h, cfg, s, w, whole_of(run, units, k), c);
        }
        assert(crate::heard_step::slot_told(s.hist, s.cfg, w.ls[j], q)) by {
            reveal(crate::owed::known);
        }
        crate::home_tally::lemma_hs_told(s.hist, s.cfg.chains, w.ls[j], q.log, a);
        assert(discarded(h, cfg, ls[j], a, PacketKind::Initial));
    }
}

/// At the wait of unit `k`, by the acts the life of slot `c` had then.
#[verifier::spinoff_prover]
proof fn lemma_anywhere_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, until: Option<u64>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] matches Unit::Observe { e } && (e matches Ev::Clock { slept, .. } && slept == Some(until)),
        crate::home_rtt::tps_as(led_of(run, units, k).0, ls),
        crate::home_begun::begun_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        anywhere_ok(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], until),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (g, a, l) = (run[k].hist, whole_of(run, units, k)[j], ls[j]);
    lemma_read_state(h, cfg, run, units, k, c, until);
    lemma_idle_at(h, cfg, run, units, k, c);
    lemma_view_in(h, cfg, run, units, k);
    lemma_run_len(h, cfg, run, units);
    lemma_cut(h, cfg, run, units, k);
    lemma_cut_lives(run, units, k, k);
    let (r2, u2) = cut(run, units, k);
    assert(quictls::rested::pumped(run[k].slots[c].q.h3s)) by { reveal(crate::used::idle) }
    lemma_control_at(g, cfg, r2, u2, ls, k, c);
    assert(slept_at(units, k) is Some);
    lemma_taken_at(h, cfg, run, units, k, c);
    lemma_taken_unused(g, cfg, l, a, until);
    reveal(none_unused);
    reveal(anywhere_ok);
    assert forall|d: Duty| anywhere(g, cfg, l, a, d) implies !#[trigger] owes(g, cfg, l, a, until, d) by {
        match d {
            Duty::Tls(lv, n) => assert(!owes(g, cfg, l, a, until, Duty::Tls(lv, n))),
            Duty::Read(id, n) => assert(!owes(g, cfg, l, a, until, Duty::Read(id, n))),
            Duty::Fin(id) => assert(!owes(g, cfg, l, a, until, Duty::Fin(id))),
            Duty::Control => {
                assert(hs_complete(g, cfg, l, a) ==> crate::home_begun::control_begun(l));
                assert(!owes(g, cfg, l, a, until, Duty::Control));
            },
            Duty::Probe(..) | Duty::Crypto(..) => {
                crate::home_begun::lemma_crypto_free(g, cfg, l, a, until, d);
            },
            _ => {},
        }
    }
}

/// At each view, a client that had not moved by then had stayed as `lemma_rested_told` asks it.
#[verifier::opaque]
pub open spec fn stays_till_all(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, j: int) -> bool {
    forall|k: int, x: Addr| 0 <= k <= units.len() && j < led_of(run, units, k).0.ls.len() && #[trigger] stayed_till(
        h,
        l,
        whole_of(run, units, k)[j],
        run[k].hist.len() as int,
        x,
    ) ==> stayed(h, led_of(run, units, k).0, j, x)
}

/// Of every life of the server, wherever its client was.
#[verifier::spinoff_prover]
pub proof fn lemma_rests_everywhere(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        crate::gone_told::run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < led_of(run, units, units.len() as int).0.ls.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        crate::home_rtt::tps_as(led_of(run, units, units.len() as int).0, ls),
        crate::home_begun::begun_as(led_of(run, units, units.len() as int).0, ls),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        lives_told(h, cfg, ts),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        crate::home_sent::outs_as(led_of(run, units, units.len() as int).0, ls),
        stays_till_all(h, run, units, ls[j], j),
    ensures
        rests_anywhere(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let l = ls[j];
    assert forall|at: int| 0 <= at < h.len() implies ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> anywhere_by(h, cfg, l, at, until)) by {
        if let Ev::Clock { slept: Some(until), .. } = h[at] {
            if until_tick(l, at) is Some && (works_on(l.acts, until_tick(l, at)->0.len() as int) || !end_known(h, cfg, l, until_tick(l, at)->0, at)) {
                let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at });
                let a = l.acts.take(i);
                assert(until_tick(l, at) == Some(a));
                let k = lemma_read_unit(h, cfg, run, units, n, j, i, at);
                let w = led_of(run, units, k).0;
                if works_on(l.acts, a.len() as int) {
                    lemma_open_then(h, cfg, run, units, k, j);
                } else {
                    crate::open_until::lemma_open_unended(h, cfg, run, units, ts, ls, k, j);
                }
                let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open;
                lemma_tps_back(h, cfg, run, units, ls, k, n);
                crate::home_begun::lemma_begun_at(h, cfg, run, units, ls, k, n);
                lemma_anywhere_at(h, cfg, run, units, ls, k, c, until);
                crate::home_tally::lemma_hist_in(h, cfg, run, units, k);
                assert(h.take(at) =~= run[k].hist);
                assert forall|x: Addr| #[trigger] stayed_till(h, l, a, at, x) implies rested_ok(h.take(at), cfg, l, a, until) by {
                    assert(stayed(h, w, j, x)) by {
                        reveal(stays_till_all);
                    }
                    lemma_tps_back(h, cfg, run, units, ts, k, n);
                    crate::home_sent::lemma_outs_at(h, cfg, run, units, ls, k, n);
                    lemma_wrote_last(run, units, ts[j], ls[j], j);
                    lemma_read_state(h, cfg, run, units, k, c, until);
                    lemma_rested_told(h, cfg, run, units, ts, ls, k, c, x, until);
                }
            }
        }
    }
    reveal(rests_anywhere);
}

} // verus!
