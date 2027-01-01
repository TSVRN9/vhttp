//! RFC 9000 §13.3 and §5.1.1 of a client that moved: a connection ID that no frame waits to carry is in a packet that is not
//! missing, on whatever path that packet went. quic holds that what it counts as sent is in flight or was acknowledged
//! (`ld_set::set_held`), and recovery's records are tied to the acts on every path (`home_owed::lemma_tied_any`). So a connection
//! that holds the IDs it wants, with none waiting to be sent, owes no new one (`lemma_unwanted`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::acked_run::lemma_step_got;
use crate::dropped::slot_sound;
use crate::cut_run::cut;
use crate::exact::*;
use crate::heard::*;
use crate::home_held::*;
use crate::home_owed::*;
use crate::home_road::{lemma_slot_inv, lemma_view_phase_any};
use crate::home_rtt::tps_as;
use crate::master::*;
use crate::home_new::theirs;
use crate::slept::lemma_read_seen;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::{rec_has_backlog, sp};
use quic::api_spec::conn_marks::*;
use quic::api_spec::ld_gone::given_up;
use quic::api_spec::ld_held::*;
use quic::api_spec::ld_run::{ld_ok, LdRun};
use quic::api_spec::ld_set::*;
use quic::api_spec::conn_paths::v_wants_id;
use quic::frame::SpecFrame;
use quic::h3s_sent::stays;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quic::sent::RecFrame;

verus! {

/// A frame in a packet that recovery holds, or in one acknowledged: a packet not lost says it, of a client wherever it went.
#[verifier::spinoff_prover]
proof fn lemma_stays_kept(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, g: RecFrame)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !rec_has_backlog(run[k].slots[c].q.h3s.conn.ld.now_state().v),
        stays(run[k].slots[c].q.h3s.conn.ld, g),
    ensures
        kept_in(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], g),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (a, s) = (whole_of(run, units, k)[j], run[k].slots[c]);
    let r = s.q.h3s.conn.ld;
    lemma_view_phase_any(h, cfg, ls, run, units, k, c);
    lemma_tied_any(h, cfg, ls, run, units, k, c);
    let n = r.steps.len() as int;
    if carry(r.now_state(), Claim::Is(g)) {
        let f = r.now_state().fl[2];
        assert(aloft(r.now_state(), Claim::Is(g))) by {
            reveal(waits);
        }
        reveal(aloft);
        let y = choose|y: int| 0 <= y < f.len() && bears((#[trigger] f[y]).frames, Claim::Is(g));
        assert(r.at(n) == r.now_state());
        lemma_record_tied(h, a, r, s.addrs, PacketKind::OneRtt, n, y, g);
        let p = lemma_held_out_tied(h, cfg, ls[j], a, r, s.addrs, PacketKind::OneRtt, y);
        assert(!missing(h, a, PacketKind::OneRtt, f[y].pn)) by {
            reveal(stays_out);
        }
        lemma_told_kept(h, a, PacketKind::OneRtt, f[y].pn, g);
    } else {
        reveal(acked_once);
        let (t, y) = choose|t: int, y: int| 0 <= t < n && #[trigger] acks_rec(r, t, y) && bears(r.at(t).fl[2][y].frames, Claim::Is(g));
        quic::api_spec::ld_thm::lemma_at(r, t);
        lemma_step_got(h, cfg, run, units, k, c, t, y);
        lemma_record_tied(h, a, r, s.addrs, PacketKind::OneRtt, t, y, g);
        lemma_told_kept(h, a, PacketKind::OneRtt, r.at(t).fl[2][y].pn, g);
    }
}

/// What counts as sent, or as acknowledged, by the connection's records: a packet not lost says it.
#[verifier::spinoff_prover]
pub proof fn lemma_marked_kept(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, g: RecFrame)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !rec_has_backlog(run[k].slots[c].q.h3s.conn.ld.now_state().v),
        slot_sound(run[k].slots[c].q),
        conn_out(run[k].slots[c].q.h3s.conn)(Claim::Is(g)) || conn_got(run[k].slots[c].q.h3s.conn)(Claim::Is(g)),
    ensures
        kept_in(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], g),
{
    hide(server_ok_run);
    let v = run[k].slots[c].q.h3s.conn;
    lemma_slot_inv(run[k].slots[c].q);
    lemma_view_phase_any(h, cfg, ls, run, units, k, c);
    assert(stays(v.ld, g)) by {
        reveal(set_held);
        assert(set_held(v.ld, conn_out(v), conn_got(v)));
    }
    lemma_stays_kept(h, cfg, ls, run, units, k, c, g);
}

/// The client's transport parameters are those the life's acts were told, wherever it went.
#[verifier::spinoff_prover]
pub proof fn lemma_theirs_any(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        slot_sound(run[k].slots[c].q),
    ensures
        theirs(run[k].slots[c].q.h3s.conn, tls(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]).1),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    lemma_view_phase_any(h, cfg, ls, run, units, k, c);
    lemma_read_seen(h, cfg, run, units, k);
    assert(w.ls[j].tp == ls[j].tp);
    crate::home_new::lemma_slot_theirs(h, cfg, run[k], w, whole_of(run, units, k), ls[j], c);
}

/// The run cut at view `i`: that of the history it had then, with that view and its lives.
#[verifier::spinoff_prover]
proof fn lemma_cut_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        ({
            let (r2, u2) = cut(run, units, i);
            &&& server_ok_run(run[i].hist, cfg, r2, u2)
            &&& r2[i] == run[i] && u2.len() == i
            &&& led_of(r2, u2, i) == led_of(run, units, i) && whole_of(r2, u2, i) == whole_of(run, units, i)
        }),
{
    hide(server_ok_run);
    crate::resting::lemma_run_len(h, cfg, run, units);
    crate::cut_run::lemma_cut(h, cfg, run, units, i);
    crate::cut_run::lemma_cut_lives(run, units, i, i);
}

/// By the history as it was at view `i`: a connection that holds the IDs it wants, with none waiting to be sent, owes no new one
/// (`id_quiet::lemma_unwanted`, on the run cut there).
#[verifier::spinoff_prover]
pub proof fn lemma_unwanted_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ms),
        led_of(run, units, i).0.who.contains_key(c),
        crate::settled::slot_counted(run[i], c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !v_wants_id(run[i].slots[c].q.h3s.conn),
        run[i].slots[c].q.h3s.conn.cids.local_cids.pending_spec().len() == 0,
        hs_complete(run[i].hist, cfg, ms[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        !owes_id(run[i].hist, cfg, ms[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    hide(owes_id);
    hide(hs_complete);
    lemma_cut_at(h, cfg, run, units, i);
    let (g, q) = (run[i].hist, run[i].slots[c].q);
    let (r2, u2) = cut(run, units, i);
    assert(slot_sound(q) && !rec_has_backlog(q.h3s.conn.ld.now_state().v)) by {
        reveal(crate::settled::slot_counted);
        reveal(crate::settled::slot_sent);
    }
    lemma_view_phase_any(g, cfg, ms, r2, u2, i, c);
    crate::id_quiet::lemma_unwanted(g, cfg, ms, r2, u2, i, c);
}

} // verus!
