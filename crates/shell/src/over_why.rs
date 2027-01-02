//! Why a connection is over (`master::gone::end_known`), of the server's own lives, at any view: its close has a reason in the acts though nothing was
//! sent of it (`reasons.rs` has it of the closes sent), or it was closed by the client or reset, or its time was up (`gone_told.rs`). So the excuse
//! that a life takes nothing in any more (`over::over_since`) is no excuse for a server that goes deaf.
#![allow(unused_imports)]
use crate::tabled_chain::{done_full, echo_at, echo_table};
use vstd::prelude::*;

use crate::aead_cause::{lemma_spent_may, lemma_worn_for};
use crate::aead_worn::{lemma_pkts_more, worn_by, worn_told};
use crate::closed_h3::*;
use crate::closing_frame::acts_so;
use crate::credit::*;
use crate::exact::*;
use crate::gens::{lemma_slots_upto, slots_led};
use crate::gone::*;
use crate::gone_told::*;
use crate::grounds::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::heeds::{lemma_opens_heed, opens_heed};
use crate::judged::opened_none;
use crate::key_early::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::reasons::*;
use crate::shut::recorded;
use crate::slept::*;
use crate::theorem::*;
use crate::tp_ids::ids_told;
use crate::why_run::*;
use crate::woven::{whole, whole_of};
use crate::wrote::*;
use quic::api_spec::p9c::close_frame_spec;
use quic::ack::ack_contains;
use quic::codes::*;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_link::pkts_told;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::why_known::*;

verus! {

/// What the run says of slot `c`'s connection `q` and its life `l`, `z` in the end, at a view with the history `h1`.
#[verifier::opaque]
pub open spec fn slot_said(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, o: Map<int, int>, j: int, h1: Seq<Ev>, l: Life, q: SpecQuicServer) -> bool {
    let z = ls[j];
    &&& 0 <= j < ls.len() && l.tp == z.tp && l.odcid == z.odcid
    &&& h1.is_prefix_of(h) && one_clock(h)
    &&& led_ok(l, q) && slot_told(h1, cfg, l, q) && life_told(h1, cfg, l)
    &&& ticks_ok(h1, l) && !over(l)
    &&& sents(l.acts) == sent_log(q)
    &&& opened_none(frames_out(h, l.acts))
    &&& ended_so(h, l.acts, q)
    &&& early_told(h1, l.acts, q)
    &&& out_in(q, z)
    &&& worn_told(h1, o, j, l.acts, q)
    &&& h1.len() <= turn_end(h, l.acts) <= h.len()
    &&& crate::attributed::all_for(h, ls, o)
    &&& l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused)
    &&& exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, z.tp, od, at)
}

/// It is behind an empty datagram, as `reasons.rs` has it of one with a close.
proof fn lemma_view_ground(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, o: Map<int, int>, j: int, h1: Seq<Ev>, l: Life, q: SpecQuicServer)
    requires
        slot_said(h, cfg, ls, o, j, h1, l, q),
    ensures
        ground(h, cfg.chains, ls[j].tp, l.acts, Seq::empty(), q),
{
    reveal(slot_said);
    lemma_told_idle(h1, h, cfg.chains, l, l, q.log);
    assert(norm(raw(h, l.acts)) == norm(q.log)) by {
        reveal(told_by);
    }
    assert forall|m: int| 0 <= m < l.acts.len() implies !(#[trigger] l.acts[m] matches Act::Refused { code, .. } && code == KEY_UPDATE_ERROR) by {
        reveal(told_by);
        reveal(acts_in);
    }
    reveal(ground);
}

/// If it refused a packet for a key update that came too early, the acts have why.
proof fn lemma_view_early(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, o: Map<int, int>, j: int, h1: Seq<Ev>, l: Life, q: SpecQuicServer)
    requires
        slot_said(h, cfg, ls, o, j, h1, l, q),
        refused_in(q.log, KEY_UPDATE_ERROR),
    ensures
        update_early(h, cfg, ls[j], l.acts) || keys_crossed(h, cfg, ls[j], l.acts),
{
    reveal(slot_said);
    let a = l.acts;
    lemma_told_idle(h1, h, cfg.chains, l, Life { acts: a, ..l }, q.log);
    assert(a =~= a.take(a.len() as int));
    assert forall|at: int| 0 <= at < h1.len() && (#[trigger] h[at]) is Recv implies ev_now(h[at]) <= time_of(h, a) by {
        crate::gens::lemma_came_by(h1, h, cfg, l, a, at);
    }
    assert(early_in(h1, a, q.log)) by {
        reveal(early_told);
    }
    lemma_early_acts(h1, h, cfg, l, a, q.log);
    lemma_early_life(h, cfg, l, ls[j], a);
}

/// A closing connection has a reason that `worn_by` tells the AEAD's limits by.
proof fn lemma_view_worn(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, o: Map<int, int>, j: int, h1: Seq<Ev>, l: Life, q: SpecQuicServer)
    requires
        slot_said(h, cfg, ls, o, j, h1, l, q),
        q.h3s.conn.v_phase_spec() is Closing,
    ensures
        reasoned_by((worn_by(h, o, j, turn_end(h, l.acts) as int, l.acts, q), true), q),
        worn_by(h, o, j, turn_end(h, l.acts) as int, l.acts, q) ==> may_close(h, cfg, ls[j], l.acts, false, AEAD_LIMIT_REACHED),
{
    lemma_view_ground(h, cfg, ls, o, j, h1, l, q);
    assert(norm(raw(h, l.acts)) == norm(q.log) && q.tls.cfg == cfg.chains && q.tls.tp == ls[j].tp) by {
        reveal(ground);
    }
    reveal(slot_said);
    let n = turn_end(h, l.acts) as int;
    lemma_pkts_more(h1, h, o, o, j, h1.len() as int, n);
    assert(reasoned_by((worn_by(h1, o, j, h1.len() as int, l.acts, q), true), q)) by {
        reveal(worn_told);
        reveal(why_so);
    }
    if worn_by(h, o, j, n, l.acts, q) {
        lemma_worn_for(h, cfg, ls, o, j, l.acts, q);
        lemma_spent_may(h, cfg, ls[j], l.acts);
    }
}

/// A close of INTERNAL_ERROR that the connection's record gives no reason for stands over a full table by the acts: of Echo records in both
/// lists, or, once a close went out, of a HANDSHAKE_DONE dropped under it, of which the plain list, saying of no loss, knows nothing.
pub open spec fn table_why(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: Life, wa: Seq<Act>, q: SpecQuicServer) -> bool {
    q.h3s.conn.v_close_spec() matches Some((app, c, _)) && !app && c == INTERNAL_ERROR && !reason_by((false, false), q, c) ==> {
        ||| echo_table(h, cfg, l, a) && echo_table(h, cfg, m, wa)
        ||| q.h3s.conn.v_closes() != 0 && done_full(h, cfg, m, wa)
    }
}

/// The grounds of a close of INTERNAL_ERROR that read a life's acts but for how full the table is.
pub open spec fn read_ground(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    broken(h, cfg, l, a, false, INTERNAL_ERROR) || may_close_read(h, cfg, l, a, false, INTERNAL_ERROR)
}

/// A close the acts `a` of `l` know, and, where only a full table gives it, one over the acts `wa` of `m` too.
pub open spec fn close_moves(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: Life, wa: Seq<Act>, k: PacketKind, app: bool, c: u64) -> bool {
    &&& close_known(h, cfg, l, a, k, app, c)
    &&& !app && c == INTERNAL_ERROR && !read_ground(h, cfg, l, a) ==> echo_table(h, cfg, m, wa)
}

/// Of a connection of the run, as `tabled` has it.
#[verifier::spinoff_prover]
proof fn lemma_table_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
    ensures
        ({
            let w = led_of(run, units, k).0;
            table_why(h, cfg, ls[w.who[c]], w.ls[w.who[c]].acts, whole(run, units, ls)[w.who[c]], whole_of(run, units, k)[w.who[c]], run[k].slots[c].q)
        }),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_told(h, cfg, ls) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    crate::tabled::lemma_tabled_upto(h, cfg, run, units, ls, k);
    reveal(crate::tabled::slots_tabled);
    reveal(quictls::why_known::why_so);
    reveal(crate::tabled_chain::both_echo);
    reveal(crate::tabled_chain::both_full);
}

/// A closing connection's close has a reason in the acts, sent or not; but for one sent over a table that only the whole list shows full.
proof fn lemma_view_closing(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, o: Map<int, int>, j: int, h1: Seq<Ev>, l: Life, q: SpecQuicServer, m: Life, wa: Seq<Act>)
    requires
        slot_said(h, cfg, ls, o, j, h1, l, q),
        q.h3s.conn.v_phase_spec() is Closing,
        table_why(h, cfg, ls[j], l.acts, m, wa, q),
    ensures
        (exists|k: PacketKind, app: bool, c: u64| #[trigger] close_moves(h, cfg, ls[j], l.acts, m, wa, k, app, c)) || q.h3s.conn.v_closes() != 0
            && done_full(h, cfg, m, wa),
        // ... of the close the slot holds, where none has gone
        q.h3s.conn.v_closes() == 0 ==> close_moves(h, cfg, ls[j], l.acts, m, wa, PacketKind::OneRtt, (q.h3s.conn.v_close_spec()->0).0,
            (q.h3s.conn.v_close_spec()->0).1),
{
    let (a, z, k) = (l.acts, ls[j], PacketKind::OneRtt);
    lemma_view_worn(h, cfg, ls, o, j, h1, l, q);
    let (app, c, why) = q.h3s.conn.v_close_spec()->0;
    if app {
        lemma_view_app(h, cfg, ls, o, j, h1, l, q, c);
    } else if c == KEY_UPDATE_ERROR && refused_in(q.log, c) {
        lemma_view_early(h, cfg, ls, o, j, h1, l, q);
    } else if reason_by((false, false), q, c) {
        lemma_view_ground(h, cfg, ls, o, j, h1, l, q);
        assert(a.len() > 0 && (a[0] is Opened || a[0] is Refused) && exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, z.tp, od, at)) by {
            reveal(slot_said);
        }
        lemma_reason_judged(h, cfg, z, a, Seq::empty(), q, c);
        assert(c == INTERNAL_ERROR ==> read_ground(h, cfg, z, a)) by {
            reveal(crate::closing_frame::acts_so);
        }
    } else if c == INTERNAL_ERROR {
        // no reason in the record: the glue's, over a full table
        if !(echo_table(h, cfg, z, a) && echo_table(h, cfg, m, wa)) {
            return;
        }
        assert(close_moves(h, cfg, z, a, m, wa, k, false, c));
        return;
    }
    lemma_known_so(h, cfg, z, a, k, app, c, why);
    lemma_so_known(h, cfg, z, a, k, app, c, why);
    assert(close_moves(h, cfg, z, a, m, wa, k, app, c));
}

proof fn lemma_so_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64, why: Seq<u8>)
    requires
        known_so(h, cfg, l, a, k, close_frame_spec(app, c, why, k)),
        k is OneRtt,
    ensures
        close_known(h, cfg, l, a, k, app, c),
{
    reveal(known_so);
}

/// HTTP/3's close.
proof fn lemma_view_app(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, o: Map<int, int>, j: int, h1: Seq<Ev>, l: Life, q: SpecQuicServer, c: u64)
    requires
        slot_said(h, cfg, ls, o, j, h1, l, q),
        q.h3s.conn.v_phase_spec() is Closing,
        q.h3s.conn.v_close_spec() matches Some((app, x, _)) && app && x == c,
    ensures
        app_known(h, cfg, ls[j], l.acts, c),
{
    lemma_view_ground(h, cfg, ls, o, j, h1, l, q);
    assert(ticks_rise(l.acts) && ended_so(h, l.acts, q) && out_in(q, ls[j])) by {
        reveal(slot_said);
    }
    assert(norm(raw(h, l.acts)) == norm(q.log) && q.tls.cfg == cfg.chains && q.tls.tp == ls[j].tp) by {
        reveal(ground);
    }
    assert(app_shut(q) && shut_code(q) == c);
    assert(app_why(h, q, l.acts, c)) by {
        reveal(ended_so);
    }
    lemma_app_judged(h, cfg, ls[j], l.acts, q, c);
}

// ---- the server opened no two-way stream, by the acts ----------------------------------------------------------------------

#[verifier::opaque]
pub open spec fn none_opened(h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> opened_none(frames_out(h, (#[trigger] ls[j]).acts))
}

/// Acts that send nothing add no frame sent.
proof fn lemma_out_silent(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        sents(a) == sents(b),
    ensures
        frames_out(h, a) == frames_out(h, b),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(a.is_prefix_of(c)) by {
            assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        }
        crate::credit::lemma_none_sent(a, b, b.len() - 1);
        lemma_out_silent(h, a, c);
        assert(frames_out(h, b) =~= frames_out(h, c));
    }
}

/// A unit that sends nothing.
#[verifier::spinoff_prover]
proof fn lemma_none_quiet(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        !(u is Transmit),
        step_of(h, cfg, old, u, new, r, led_next(old, u, new, p, r)),
        none_opened(h, r.0.ls),
    ensures
        none_opened(h, led_next(old, u, new, p, r).0.ls),
{
    reveal(step_of);
    reveal(none_opened);
    let (ls, ls2) = (r.0.ls, led_next(old, u, new, p, r).0.ls);
    crate::numbers::lemma_unit_silent(old, u, new, r.0);
    let w1 = acts_next(old, u, new, r.0);
    assert(ls2.len() == w1.ls.len() && forall|j: int| 0 <= j < ls2.len() ==> (#[trigger] ls2[j]).acts == w1.ls[j].acts) by {
        reveal(led_next);
    }
    assert forall|j: int| 0 <= j < ls2.len() implies opened_none(frames_out(h, (#[trigger] ls2[j]).acts)) by {
        assert(sents(w1.ls[j].acts) == sents(ls2[j].acts));
        let a = if j < ls.len() { ls[j].acts } else { Seq::empty() };
        if j < ls.len() {
            assert(life_grows(ls[j], ls2[j]));
            assert(opened_none(frames_out(h, ls[j].acts)));
        } else {
            assert(ls2[j].acts.take(0) =~= a);
            assert(frames_out(h, a) =~= Seq::empty());
        }
        lemma_out_silent(h, a, ls2[j].acts);
    }
}

/// At every view.
pub proof fn lemma_none_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        none_opened(h, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_none_upto(h, cfg, run, units, i);
        lemma_step_of(h, cfg, run, units, i);
        if units[i] is Transmit {
            lemma_none_transmit(h, cfg, run, units, i);
        } else {
            lemma_none_quiet(h, cfg, run[i], units[i], run[k], place_of(run, units, i), led_of(run, units, i));
        }
    } else {
        reveal(none_opened);
    }
}

/// What the run says of a view that a datagram is sent at.
proof fn lemma_before_transmit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
    ensures
        all_led(run[i], led_of(run, units, i).0),
        logs_ok(run[i], led_of(run, units, i).0),
        opens_quiet(run[i], led_of(run, units, i).0),
        opens_heed(h, run[i], led_of(run, units, i).0),
{
    hide(server_ok_run);
    lemma_led_known(h, cfg, run, units, i);
    lemma_run_led(h, cfg, run, units, i);
    lemma_opens_quiet(h, cfg, run, units, i);
    lemma_opens_heed(h, cfg, run, units, i);
}

/// And of the one after it.
#[verifier::spinoff_prover]
proof fn lemma_after_transmit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_led(run[k], led_of(run, units, k).0),
        crate::shut::lives_shut(run[k], led_of(run, units, k).0),
        apps_told(run[k], led_of(run, units, k).0),
        lives_out(run[k], led_of(run, units, k).0),
{
    hide(server_ok_run);
    lemma_led_known(h, cfg, run, units, k);
    crate::shut::lemma_shut_upto(h, cfg, run, units, k);
    lemma_apps_upto(h, cfg, run, units, k);
    lemma_lives_out(h, cfg, run, units, k);
}

#[verifier::spinoff_prover]
proof fn lemma_none_transmit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        step_of(h, cfg, run[i], units[i], run[i + 1], led_of(run, units, i), led_of(run, units, i + 1)),
        none_opened(h, led_of(run, units, i).0.ls),
    ensures
        none_opened(h, led_of(run, units, i + 1).0.ls),
{
    hide(server_ok_run);
    lemma_before_transmit(h, cfg, run, units, i);
    lemma_after_transmit(h, cfg, run, units, i + 1);
    lemma_none_sent_by(h, cfg, run[i], units[i], run[i + 1], place_of(run, units, i), led_of(run, units, i));
}

proof fn lemma_none_sent_by(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        u is Transmit,
        step_of(h, cfg, old, u, new, r, led_next(old, u, new, p, r)),
        all_led(old, r.0),
        logs_ok(old, r.0),
        all_led(new, led_next(old, u, new, p, r).0),
        crate::shut::lives_shut(new, led_next(old, u, new, p, r).0),
        apps_told(new, led_next(old, u, new, p, r).0),
        opens_quiet(old, r.0),
        opens_heed(h, old, r.0),
        lives_out(new, led_next(old, u, new, p, r).0),
        none_opened(h, r.0.ls),
    ensures
        none_opened(h, led_next(old, u, new, p, r).0.ls),
{
    lemma_transmit_life(h, cfg, old, u, new, p, r, r.0.who[u->Transmit_slot]);
    reveal(just_sent);
    reveal(none_opened);
}

// ---- the run -------------------------------------------------------------------------------------------------------------

/// The slot `c` at view `k`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_slot_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let w = led_of(run, units, k).0;
            slot_said(h, cfg, ls, w.owner, w.who[c], run[k].hist, w.ls[w.who[c]], run[k].slots[c].q)
        }),
{
    hide(server_ok_run);
    reveal(run_told);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let j = w.who[c];
    let (l, q) = (w.ls[j], s.slots[c].q);
    crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
    assert(sents(l.acts) == sent_log(q) && ticks_ok(s.hist, l) && !over(l)) by {
        reveal(crate::client_reset::life_like);
    }
    lemma_led_heard(h, cfg, run, units, k);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    assert(slot_told(s.hist, cfg, l, q) && life_told(s.hist, cfg, l)) by {
        reveal(heard_ok);
    }
    lemma_led_known(h, cfg, run, units, k);
    assert(led_ok(l, q)) by {
        reveal(all_led);
    }
    lemma_none_upto(h, cfg, run, units, k);
    assert(opened_none(frames_out(h, l.acts))) by {
        reveal(none_opened);
    }
    lemma_apps_upto(h, cfg, run, units, k);
    assert(ended_so(h, l.acts, q)) by {
        reveal(apps_told);
        lemma_ended_later(s.hist, h, l.acts, q);
    }
    lemma_slots_upto(h, cfg, run, units, k);
    assert(early_told(s.hist, l.acts, q) && worn_told(s.hist, w.owner, j, l.acts, q)) by {
        reveal(slots_led);
    }
    lemma_life_later(h, cfg, run, units, k, units.len() as int, j);
    assert(j < ls.len() && ls[j].tp == l.tp && ls[j].odcid == l.odcid && life_grows(l, ls[j])) by {
        reveal(lives_are);
    }
    lemma_lives_out(h, cfg, run, units, k);
    assert(out_in(q, ls[j])) by {
        reveal(lives_out);
        assert(out_in(q, l));
    }
    lemma_began(h, cfg, ls, j);
    crate::attributed::lemma_for_upto(h, cfg, run, units, k, ls);
    crate::home_room::lemma_turn_on(h, s, w, j);
    reveal(slot_said);
}

// ---- the reason ----------------------------------------------------------------------------------------------------------

proof fn lemma_shown_now(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        a.is_prefix_of(b) && !works_on(b, a.len() as int),
        times_up(h, cfg, l, a) || exists|k: PacketKind, app: bool, c: u64| #[trigger] close_known(h, cfg, l, a, k, app, c),
    ensures
        end_known(h, cfg, l, b, at),
{
    reveal(end_known);
    assert(b.take(a.len() as int) == a);
    assert(end_shown(h, cfg, l, b, a.len() as int));
}

/// A closing connection with no close sent.
pub proof fn lemma_closing_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[k].slots[c].q.h3s.conn.v_closes() == 0,
    ensures
        ({
            let w = led_of(run, units, k).0;
            let j = w.who[c];
            &&& exists|s: PacketKind, app: bool, x: u64| #[trigger] close_moves(h, cfg, ls[j], w.ls[j].acts, whole(run, units, ls)[j], whole_of(run, units, k)[j],
                s, app, x)
            // ... of the close the slot holds
            &&& close_moves(h, cfg, ls[j], w.ls[j].acts, whole(run, units, ls)[j], whole_of(run, units, k)[j], PacketKind::OneRtt,
                (run[k].slots[c].q.h3s.conn.v_close_spec()->0).0, (run[k].slots[c].q.h3s.conn.v_close_spec()->0).1)
        }),
{
    let w = led_of(run, units, k).0;
    lemma_slot_said(h, cfg, run, units, ls, k, c);
    lemma_table_why(h, cfg, run, units, ls, k, c);
    lemma_view_closing(h, cfg, ls, w.owner, w.who[c], run[k].hist, w.ls[w.who[c]], run[k].slots[c].q, whole(run, units, ls)[w.who[c]],
        whole_of(run, units, k)[w.who[c]]);
}

/// The acts before the Reset that a life ends with tell what its connection logged.
proof fn lemma_before_reset(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, o: Map<int, int>, j: int, h1: Seq<Ev>, l: Life, q: SpecQuicServer, a: Seq<Act>, at: int, c: u64)
    requires
        slot_said(h, cfg, ls, o, j, h1, l, q),
        l.acts == a.push(Act::Reset { at }),
        !(q.h3s.conn.v_phase_spec() is Open),
        reasoned_by((false, false), q),
        q.h3s.conn.v_close_spec() matches Some((app, x, _)) && !app && x == c,
    ensures
        close_known(h, cfg, ls[j], a, PacketKind::OneRtt, false, c),
        c == INTERNAL_ERROR ==> read_ground(h, cfg, ls[j], a),
{
    let (b, z, k) = (l.acts, ls[j], PacketKind::OneRtt);
    let why = q.h3s.conn.v_close_spec()->Some_0.2;
    lemma_view_ground(h, cfg, ls, o, j, h1, l, q);
    reveal(slot_said);
    assert(b.drop_last() =~= a);
    assert(b[0] == a[0] || a.len() == 0);
    assert(a.len() > 0);
    assert(raw(h, a) =~= raw(h, b).drop_last());
    assert(norm(raw(h, a)) == norm(raw(h, b)));
    assert(frames_in(h, b) =~= frames_in(h, a));
    assert(frames_out(h, b) =~= frames_out(h, a));
    assert(sents(b) =~= sents(a));
    assert(placed(a, q.h3s.conn.rx_log)) by {
        reveal(ground);
        reveal(placed);
        assert(packets_opened(b) == packets_opened(a));
        assert forall|n: int| 0 <= n < a.len() implies #[trigger] placed_at(a, q.h3s.conn.rx_log, n) by {
            assert(placed_at(b, q.h3s.conn.rx_log, n));
            assert(a.take(n) =~= b.take(n));
        }
    }
    assert(ground(h, cfg.chains, z.tp, a, Seq::empty(), q)) by {
        reveal(ground);
        reveal(ended_so);
        assert forall|i: int| 0 <= i < a.len() implies !(#[trigger] a[i] matches Act::Refused { code, .. } && code == KEY_UPDATE_ERROR) by {
            assert(a[i] == b[i]);
        }
    }
    if c == KEY_UPDATE_ERROR && refused_in(q.log, c) {
        lemma_told_idle(h1, h, cfg.chains, l, l, q.log);
        assert(told_by(h, cfg.chains, Life { acts: a, ..l }, q.log)) by {
            reveal(told_by);
            reveal(acts_in);
            assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] && a.take(i) =~= b.take(i) by {}
        }
        assert(time_of(h, a) == time_of(h, b));
        assert forall|i: int| 0 <= i < h1.len() && (#[trigger] h[i]) is Recv implies ev_now(h[i]) <= time_of(h, a) by {
            crate::gens::lemma_came_by(h1, h, cfg, l, b, i);
        }
        assert(early_in(h1, a, q.log)) by {
            reveal(early_told);
            let (i, g, pn) = choose|i: int, g: nat, pn: u64| #[trigger] early_at(h1, b, q.log, i, g, pn);
            assert forall|n: nat, x: int| acked_before(a, n, x) implies acked_before(b, n, x) by {
                let (i2, j2, m2, r2) = choose|i2: int, j2: int, m2: int, r2: int| #![trigger a[i2]->Sent_ps[j2].frames[m2], a[r2]->Opened_p]
                    0 <= i2 < a.len() && a[i2] is Sent && a[i2]->Sent_at < x && 0 <= j2 < a[i2]->Sent_ps.len() && a[i2]->Sent_ps[j2].kind is OneRtt
                        && a[i2]->Sent_gens[j2] == n && 0 <= m2 < a[i2]->Sent_ps[j2].frames.len() && 0 <= r2 < i2 && a[r2] is Opened && a[r2]->Opened_p.kind is OneRtt
                        && a[r2]->Opened_gen == n && (a[i2]->Sent_ps[j2].frames[m2] matches SpecFrame::Ack(f) && ack_contains(f, a[r2]->Opened_p.pn));
                assert(b[i2] == a[i2] && b[r2] == a[r2]);
                assert(b[i2]->Sent_ps[j2].frames[m2] == a[i2]->Sent_ps[j2].frames[m2] && b[r2]->Opened_p == a[r2]->Opened_p);
            }
            assert(early_at(h1, a, q.log, i, g, pn));
        }
        lemma_early_acts(h1, h, cfg, l, a, q.log);
        lemma_early_life(h, cfg, l, z, a);
    } else {
        assert(exists|od: Seq<u8>, x: int| #[trigger] ids_told(h, cfg, z.tp, od, x));
        lemma_reason_judged(h, cfg, z, a, Seq::empty(), q, c);
        assert(c == INTERNAL_ERROR ==> read_ground(h, cfg, z, a)) by {
            reveal(crate::closing_frame::acts_so);
        }
    }
    lemma_known_so(h, cfg, z, a, k, false, c, Seq::empty());
    lemma_so_known(h, cfg, z, a, k, false, c, Seq::empty());
}

/// A connection that the unit reset: the acts before the `Reset` show the reason it had closed for, then or before.
pub proof fn lemma_drained_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, a: Seq<Act>, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts == a.push(Act::Reset { at }),
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
        reasoned_by((false, false), run[k].slots[c].q),
        run[k].slots[c].q.h3s.conn.v_close_spec() matches Some((app, _, _)) && !app,
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let x = run[k].slots[c].q.h3s.conn.v_close_spec()->Some_0.1;
            &&& shut_from(h, cfg, ls[j], a, a.len() as int)
            &&& close_known(h, cfg, ls[j], a, PacketKind::OneRtt, false, x)
            &&& x == INTERNAL_ERROR ==> read_ground(h, cfg, ls[j], a)
        }),
{
    let w = led_of(run, units, k).0;
    let q = run[k].slots[c].q;
    let x = q.h3s.conn.v_close_spec()->Some_0.1;
    lemma_slot_said(h, cfg, run, units, ls, k, c);
    lemma_before_reset(h, cfg, ls, w.owner, w.who[c], run[k].hist, w.ls[w.who[c]], q, a, at, x);
    assert(a.take(a.len() as int) =~= a);
}

/// Acts that open no packet more and send nothing more are of no open connection.
proof fn lemma_no_more(v: Seq<Act>, b: Seq<Act>, i: int)
    requires
        v.is_prefix_of(b),
        v.len() <= i < b.len(),
        packets_opened(v) == packets_opened(b),
        sents(v) == sents(b),
    ensures
        !live_act(b[i]),
{
    let u = b.take(i + 1);
    assert(u.drop_last() =~= b.take(i) && u.last() == b[i]);
    assert(b.take(i).take(v.len() as int) =~= v);
    crate::why_run::lemma_counts(b.take(i), v.len() as int);
    crate::why_run::lemma_counts(b, i + 1);
}

/// A closing connection that the unit reset: the acts before the `Reset` have the close it had sent or held back, and nothing of an open one
/// since. Or the whole acts have it, a full table that the plain ones do not show.
pub proof fn lemma_closing_drained(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, a: Seq<Act>, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts.is_prefix_of(a),
        led_of(run, units, k + 1).0.ls[led_of(run, units, k).0.who[c]].acts == a.push(Act::Reset { at }),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[k + 1].slots[c].q.h3s.conn.rx_log == run[k].slots[c].q.h3s.conn.rx_log,
        sent_log(run[k + 1].slots[c].q) == sent_log(run[k].slots[c].q),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let v = led_of(run, units, k).0.ls[j].acts;
            let (mm, wa) = (whole(run, units, ls)[j], whole_of(run, units, k)[j]);
            done_full(h, cfg, mm, wa) || !works_on(a, v.len() as int) && exists|s: PacketKind, app: bool, x: u64| #[trigger] close_moves(h, cfg, ls[j],
                v, mm, wa, s, app, x)
        }),
{
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let j = w.who[c];
    let (v, b, p, q) = (w.ls[j].acts, w2.ls[j].acts, run[k].slots[c].q, run[k + 1].slots[c].q);
    lemma_slot_said(h, cfg, run, units, ls, k, c);
    lemma_table_why(h, cfg, run, units, ls, k, c);
    let (mm, wa) = (whole(run, units, ls)[j], whole_of(run, units, k)[j]);
    lemma_view_closing(h, cfg, ls, w.owner, j, run[k].hist, w.ls[j], p, mm, wa);
    if done_full(h, cfg, mm, wa) {
        return;
    }
    lemma_slot_said(h, cfg, run, units, ls, k + 1, c);
    lemma_view_ground(h, cfg, ls, w.owner, j, run[k].hist, w.ls[j], p);
    lemma_view_ground(h, cfg, ls, w2.owner, j, run[k + 1].hist, w2.ls[j], q);
    assert(packets_opened(v) == p.h3s.conn.rx_log.len() && packets_opened(b) == q.h3s.conn.rx_log.len()) by {
        reveal(ground);
        reveal(placed);
    }
    assert(sents(v) == sent_log(p) && sents(b) == sent_log(q)) by {
        reveal(slot_said);
    }
    assert(b.drop_last() =~= a);
    assert(a.take(v.len() as int) =~= v);
    assert(!works_on(a, v.len() as int)) by {
        assert forall|i: int| v.len() <= i < a.len() implies !#[trigger] live_act(a[i]) by {
            assert(v.is_prefix_of(b)) by {
                assert(b.take(v.len() as int) =~= v);
            }
            assert(b[i] == a[i]);
            lemma_no_more(v, b, i);
        }
    }
}

/// ... and so a close held back was for a reason that the acts show, then and later (`shut_from`).
pub proof fn lemma_held_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m < k <= units.len(),
        stays(run, c, m, k),
        holds_back(run[m], units[m], c),
    ensures
        ({
            let w = led_of(run, units, k).0;
            &&& crate::gone_told::shut_said(h, cfg, ls[w.who[c]], w.ls[w.who[c]].acts)
            &&& crate::moved_over::said_moved(h, cfg, ls[w.who[c]], whole(run, units, ls)[w.who[c]], w.ls[w.who[c]].acts)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, m, k, c);
    lemma_closing_end(h, cfg, run, units, ls, m, c);
    lemma_held_after(h, cfg, run, units, m, k, c);
    let j = led_of(run, units, m).0.who[c];
    let (a, b) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
    assert(a.is_prefix_of(b) && !works_on(b, a.len() as int)) by {
        reveal(crate::gone_told::quiet_since);
    }
    assert(b.take(a.len() as int) == a);
    assert(shut_from(h, cfg, ls[j], b, a.len() as int));
    assert(lives_are(run, units, ls) && lives_told(h, cfg, ls) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    crate::shut_silent::lemma_moves_from(h, cfg, run, units, ls, m, c, b, a.len() as int);
    assert(crate::moved_over::said_from(h, cfg, ls[j], whole(run, units, ls)[j], b, a.len() as int));
    reveal(crate::moved_over::said_moved);
}

/// One whose close was held back until its time was over.
proof fn lemma_held_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m < k <= units.len(),
        stays(run, c, m, k),
        holds_back(run[m], units[m], c),
    ensures
        ({
            let w = led_of(run, units, k).0;
            end_known(h, cfg, ls[w.who[c]], w.ls[w.who[c]].acts, at)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, m, k, c);
    lemma_closing_end(h, cfg, run, units, ls, m, c);
    lemma_held_after(h, cfg, run, units, m, k, c);
    let j = led_of(run, units, m).0.who[c];
    let (a, b) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
    assert(a.is_prefix_of(b) && !works_on(b, a.len() as int)) by {
        reveal(crate::gone_told::quiet_since);
    }
    lemma_shown_now(h, cfg, ls[j], a, b, at);
}

pub proof fn lemma_drain_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId, b: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m < k <= units.len(),
        led_of(run, units, m).0.who.contains_key(c),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Draining || crate::gone::closed_sent(run[m].slots[c].q.h3s.conn),
        ({
            let a = led_of(run, units, m).0.ls[led_of(run, units, m).0.who[c]].acts;
            a.is_prefix_of(b) && !works_on(b, a.len() as int)
        }),
    ensures
        end_told(h, b, run[k].hist.len() as int),
        crate::gone_told::end_kept(h, b, run[k].hist.len() as int),
        closed_by_us(h, b) is Some || last_close(frames_in(h, b)) is Some || token_came(h, b, run[k].hist.len() as int),
        peer_end(run[m].slots[c].q.h3s.conn) ==> last_close(frames_in(h, b)) is Some,
{
    hide(server_ok_run);
    let (s, w) = (run[m], led_of(run, units, m).0);
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    lemma_state(h, cfg, run, units, ls, m, c);
    reveal(run_told);
    crate::taken::lemma_prefix(h, cfg, run, units, m);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    lemma_hist_on(h, cfg, run, units, m, k);
    crate::client_reset::lemma_view_told(h, cfg, run, units, m, c);
    lemma_logs_as(h, s, l, q);
    crate::gone_told::lemma_tok_came(h, cfg, run, units, m, c);
    lemma_drain_gone(h, l.acts, b, s.hist.len() as int, run[k].hist.len() as int, q.h3s.conn);
}

pub(crate) proof fn lemma_hist_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= m <= k < run.len(),
    ensures
        run[m].hist.len() <= run[k].hist.len(),
    decreases k - m,
{
    hide(server_ok_run);
    if m < k {
        lemma_hist_on(h, cfg, run, units, m, k - 1);
        assert(unit_ok(run[k - 1], units[k - 1], run[k - 1 + 1]));
        crate::taken::lemma_unit_adds(run[k - 1], units[k - 1], run[k]);
    }
}

/// A timer that ended a connection which was closing already, or draining: what closed it is known.
#[verifier::spinoff_prover]
pub proof fn lemma_shut_timed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m < k <= units.len(),
        stays(run, c, m, k),
        times_out(run[m], units[m], run[m + 1], c),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
        at == run[k].hist.len(),
    ensures
        ({
            let w = led_of(run, units, k).0;
            end_known(h, cfg, ls[w.who[c]], w.ls[w.who[c]].acts, at)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, m, k, c);
    crate::gone_told::lemma_timer_after(h, cfg, run, units, m, k, c);
    let w = led_of(run, units, m).0;
    let j = w.who[c];
    let (a, b) = (w.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
    let q = run[m].slots[c].q;
    lemma_state(h, cfg, run, units, ls, m, c);
    if q.h3s.conn.v_phase_spec() is Closing && !closed_sent(q.h3s.conn) {
        lemma_closing_end(h, cfg, run, units, ls, m, c);
        lemma_shown_now(h, cfg, ls[j], a, b, at);
    } else {
        lemma_drain_told(h, cfg, run, units, ls, m, k, c, b);
        reveal(end_known);
    }
}

/// One whose timer ran out.
proof fn lemma_timed_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m < k <= units.len(),
        stays(run, c, m, k),
        times_out(run[m], units[m], run[m + 1], c),
        at == run[k].hist.len(),
    ensures
        ({
            let w = led_of(run, units, k).0;
            end_known(h, cfg, ls[w.who[c]], w.ls[w.who[c]].acts, at)
        }),
{
    let w = led_of(run, units, k).0;
    let (l, a) = (ls[w.who[c]], w.ls[w.who[c]].acts);
    if timed_slot(run, units, m, k, c) {
        lemma_timed_told(h, cfg, run, units, ls, m, k, c);
        let n = choose|n: int| #[trigger] timed_out_at(h, cfg, l, a, n);
        assert(end_shown(h, cfg, l, a, n));
    } else if run[m].slots[c].q.h3s.conn.v_phase_spec() is Open {
        lemma_asked_told(h, cfg, run, units, ls, m, k, c);
        reveal(end_told);
    } else {
        lemma_shut_timed(h, cfg, run, units, ls, m, k, c, at);
    }
    reveal(end_known);
}

/// One closed by the client, reset, closed with a close sent, or left with nothing to send with.
#[verifier::spinoff_prover]
proof fn lemma_logs_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        ({
            let v = run[k].slots[c].q.h3s.conn;
            closed_sent(v) || peer_end(v) || tok_since(run, units, k, c) || retire_end(v) || quic::api_spec::numbered::spent_all(v.out_log)
        }),
    ensures
        ({
            let w = led_of(run, units, k).0;
            end_known(h, cfg, ls[w.who[c]], w.ls[w.who[c]].acts, run[k].hist.len() as int)
        }),
{
    hide(server_ok_run);
    reveal(run_told);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
    lemma_logs_as(h, s, l, q);
    crate::gone_told::lemma_tok_came(h, cfg, run, units, k, c);
    lemma_logs_gone(h, l.acts, s.hist.len() as int, q.h3s.conn);
    reveal(end_known);
}

/// The clock is not at its last value.
pub proof fn lemma_clock_short(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= k <= units.len(),
    ensures
        run[k].last_now < u64::MAX,
{
    reveal(run_told);
    crate::master_proof::lemma_clock_low(h, cfg, run, units, k);
}

/// The state it is in.
pub proof fn lemma_state(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
    ensures
        ({
            let v = run[k].slots[c].q.h3s.conn;
            &&& v.v_phase_spec() is Draining ==> peer_end(v) || tok_since(run, units, k, c)
            &&& v.v_phase_spec() is Closing && !closed_sent(v) ==> v.v_closes() == 0
            &&& v.v_phase_spec() is Closed ==> over_told(run[k].hist, run[k].last_now, since(run, units, k, c), v)
        }),
{
    assert(run_ok(h, cfg, run, units) && k < run.len()) by {
        reveal(run_told);
    }
    crate::gone::lemma_over(h, cfg, run, units, k, c);
    reveal(state_told);
}

/// ... of a closing one (split from `lemma_end_known` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_end_closing(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        !closed_sent(run[k].slots[c].q.h3s.conn),
    ensures
        ({
            let w = led_of(run, units, k).0;
            end_known(h, cfg, ls[w.who[c]], w.ls[w.who[c]].acts, run[k].hist.len() as int)
        }),
{
    let at = run[k].hist.len() as int;
    let w = led_of(run, units, k).0;
    lemma_state(h, cfg, run, units, ls, k, c);
    lemma_closing_end(h, cfg, run, units, ls, k, c);
    let a = w.ls[w.who[c]].acts;
    lemma_shown_now(h, cfg, ls[w.who[c]], a, a, at);
}

/// ... when no log says why: a turn held it back, or it timed out (split from `lemma_end_known` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_end_waited(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing),
        ({
            let v = run[k].slots[c].q.h3s.conn;
            !(closed_sent(v) || peer_end(v) || tok_since(run, units, k, c) || retire_end(v) || quic::api_spec::numbered::spent_all(v.out_log))
        }),
    ensures
        ({
            let w = led_of(run, units, k).0;
            end_known(h, cfg, ls[w.who[c]], w.ls[w.who[c]].acts, run[k].hist.len() as int)
        }),
{
    let at = run[k].hist.len() as int;
    let x = since(run, units, k, c);
    lemma_state(h, cfg, run, units, ls, k, c);
    if x.held {
        let m = choose|m: int| 0 <= m < k && stays(run, c, m, k) && #[trigger] holds_back(run[m], units[m], c);
        lemma_held_end(h, cfg, run, units, ls, m, k, c, at);
    } else if x.timed {
        let m = choose|m: int| 0 <= m < k && stays(run, c, m, k) && #[trigger] times_out(run[m], units[m], run[m + 1], c);
        lemma_timed_end(h, cfg, run, units, ls, m, k, c, at);
    } else {
        // the clock is never at its last value
        lemma_clock_short(h, cfg, run, units, ls, k);
    }
}

/// Why slot `c`'s connection is no longer open at view `k`.
#[verifier::spinoff_prover]
pub proof fn lemma_end_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let w = led_of(run, units, k).0;
            end_known(h, cfg, ls[w.who[c]], w.ls[w.who[c]].acts, run[k].hist.len() as int)
        }),
{
    let at = run[k].hist.len() as int;
    let v = run[k].slots[c].q.h3s.conn;
    let w = led_of(run, units, k).0;
    let x = since(run, units, k, c);
    lemma_state(h, cfg, run, units, ls, k, c);
    if v.v_phase_spec() is Closing && !closed_sent(v) {
        lemma_end_closing(h, cfg, run, units, ls, k, c);
    } else if closed_sent(v) || peer_end(v) || tok_since(run, units, k, c) || retire_end(v) || quic::api_spec::numbered::spent_all(v.out_log) {
        lemma_logs_end(h, cfg, run, units, ls, k, c);
    } else {
        lemma_end_waited(h, cfg, run, units, ls, k, c);
    }
}

/// So its life was over (`master::was_over`).
pub proof fn lemma_was_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == j,
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        0 <= j < ls.len() && j < led_of(run, units, k).0.ls.len(),
        was_over(h, cfg, ls[j], led_of(run, units, k).0.ls[j].acts.len() as int, run[k].hist.len() as int),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    reveal(was_over);
    crate::over::lemma_over(h, cfg, run, units, ls, k, c, j);
    lemma_led_heard(h, cfg, run, units, k);
    assert(run[k].slots.contains_key(c)) by {
        assert(w.who.dom().contains(c));
        assert(run[k].slots.dom().contains(c));
    }
    lemma_end_known(h, cfg, run, units, ls, k, c);
    crate::received::lemma_lives_then(h, cfg, run, units, ls, k, j);
    assert(ls[j].acts.take(w.ls[j].acts.len() as int) =~= w.ls[j].acts);
}

} // verus!
