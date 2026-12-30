//! RFC 9000 §10.2.3: the server sends a CONNECTION_CLOSE in an Initial packet too while that space is in use, so no such close is owed
//! once any went: `quic` keeps that one went in an Initial packet unless the handshake was complete or a Handshake packet had come
//! (`held::close_first`), and either of the two ends what the statement owes of the space (`uses_held::space_out`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::client_reset::{lemma_view_told, life_like};
use crate::exact::led_of;
use crate::master::*;
use crate::shut_owes::closed_in;
use crate::theorem::*;
use crate::turn_lives::{clock_next, leads};
use crate::uses_held::{lemma_held_view, space_out, tls_done};
use quic::api_spec::held::{close_first, has_close, hs_logged, initial_closed};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_acts::{got_is, got_pkts, was_got};
use quictls::api_spec::qs_link::{pkts_told, rx_pkts};
use quictls::api_spec::qs_tls::answers;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use crate::master::handshake::*;
use crate::woven::*;
use crate::moves::*;
use crate::lives::*;
use crate::heard_step::*;

verus! {

/// RFC 9000 §10.2.3: at a clock read, a connection that sent a close sent one in an Initial packet, unless that space was done with.
#[verifier::spinoff_prover]
pub proof fn lemma_initial_close(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        has_close(t.r.views[k].slots[c].q.h3s.conn.out_log),
    ensures
        closed_in(t.r.views[k].slots[c].q.h3s.conn, PacketKind::Initial) || space_out(t.r.views[k].slots[c].q, PacketKind::Initial),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(life_timed);
    hide(closed_in);
    hide(space_out);
    hide(has_close);
    hide(reads_at);
    hide(leads);
    lemma_held_view(t, h, cfg, ls, ms, j, c, k);
    lemma_view_sound(h, cfg, t.run, t.units, t.at[k], c);
    lemma_close_said(t.r.views[k].slots[c].q);
}

/// A slot's invariants and its packets, at a view where the clock is read.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_sound(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        clock_next(run, units, i),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots.contains_key(c),
    ensures
        crate::dropped::slot_sound(run[i].slots[c].q),
        pkts_told(run[i].slots[c].q),
{
    hide(server_ok_run);
    assert(unit_ok(run[i], units[i], run[i + 1]));
    assert(crate::dropped::slot_sound(run[i].slots[c].q)) by {
        reveal(crate::settled::clocked_ok);
        reveal(crate::dropped::slots_sound);
    }
    lemma_view_told(h, cfg, run, units, i, c);
    assert(pkts_told(run[i].slots[c].q)) by {
        reveal(life_like);
    }
}

/// The same of a slot's connection and its log.
#[verifier::spinoff_prover]
proof fn lemma_close_said(q: SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
        pkts_told(q),
        has_close(q.h3s.conn.out_log),
    ensures
        closed_in(q.h3s.conn, PacketKind::Initial) || space_out(q, PacketKind::Initial),
{
    let v = q.h3s.conn;
    assert(quic::api::conn::conn_inv(v) && quictls::api_spec::qs_tls::done_told(v, answers(q.log))) by {
        reveal(crate::dropped::slot_sound);
    }
    assert(close_first(v)) by {
        reveal(quic::api_spec::held::hs_logged);
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    if initial_closed(v.out_log) {
        let (n, x, m) = choose|n: int, x: int, m: int| #![trigger v.out_log[n].packets[x].frames[m]]
            0 <= n < v.out_log.len() && 0 <= x < v.out_log[n].packets.len() && v.out_log[n].packets[x].kind is Initial && 0 <= m
                < v.out_log[n].packets[x].frames.len() && v.out_log[n].packets[x].frames[m] is ConnectionClose;
        assert(v.v_out_log()[n].packets[x].frames[m] is ConnectionClose);
    } else if v.live.complete {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(v, PacketKind::OneRtt);
        reveal(quictls::api_spec::qs_tls::done_told);
    } else {
        let t = choose|t: int| 0 <= t < v.rx_log.len() && (#[trigger] v.rx_log[t]).p.kind is Handshake;
        assert(rx_pkts(v) == got_pkts(q.log)) by {
            reveal(pkts_told);
        }
        assert(rx_pkts(v)[t] == v.rx_log[t].p);
        lemma_among_got(q.log, t);
        let m = choose|m: int| 0 <= m < q.log.len() && #[trigger] q.log[m] is Got && q.log[m]->Got_p == got_pkts(q.log)[t];
        assert(was_got(q.log, PacketKind::Handshake, v.rx_log[t].p.pn)) by {
            reveal(was_got);
            assert(got_is(q.log[m], PacketKind::Handshake, v.rx_log[t].p.pn));
        }
    }
}

/// A packet among those taken is one the log has as taken.
proof fn lemma_among_got(log: Seq<TlsCall>, t: int)
    requires
        0 <= t < got_pkts(log).len(),
    ensures
        exists|m: int| 0 <= m < log.len() && #[trigger] log[m] is Got && log[m]->Got_p == got_pkts(log)[t],
    decreases log.len(),
{
    let (s, p) = (got_pkts(log), got_pkts(log.drop_last()));
    if log.last() is Got && t == p.len() {
        assert(log[log.len() - 1] is Got);
    } else {
        assert(s[t] == p[t]);
        lemma_among_got(log.drop_last(), t);
        let m = choose|m: int| 0 <= m < log.drop_last().len() && #[trigger] log.drop_last()[m] is Got && log.drop_last()[m]->Got_p == p[t];
        assert(log[m] == log.drop_last()[m]);
    }
}

/// A connection that sent a close, and whose handshake TLS has said complete, sent one in a 1-RTT packet (RFC 9000 §10.2.3).
#[verifier::spinoff_prover]
proof fn lemma_onertt_sent(q: SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
        has_close(q.h3s.conn.out_log),
        !space_out(q, PacketKind::OneRtt),
    ensures
        closed_in(q.h3s.conn, PacketKind::OneRtt),
{
    let v = q.h3s.conn;
    assert(tls_done(q)) by {
        reveal(space_out);
    }
    assert(quic::api::conn::conn_inv(v)) by {
        reveal(crate::dropped::slot_sound);
    }
    assert(v.v_live(PacketKind::OneRtt)) by {
        reveal(crate::dropped::slot_sound);
        reveal(quictls::api_spec::qs_tls::done_stays);
    }
    assert(quic::api_spec::held::close_done(v)) by {
        reveal(hs_logged);
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(v, PacketKind::OneRtt);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    let (n, x, m) = choose|n: int, x: int, m: int| #![trigger v.out_log[n].packets[x].frames[m]]
        0 <= n < v.out_log.len() && 0 <= x < v.out_log[n].packets.len() && v.out_log[n].packets[x].kind is OneRtt && 0 <= m
            < v.out_log[n].packets[x].frames.len() && v.out_log[n].packets[x].frames[m] is ConnectionClose;
    assert(v.v_out_log()[n].packets[x].frames[m] is ConnectionClose);
}

/// At a clock read, a connection that sent a close, TLS done with its handshake, owes none in a 1-RTT packet that it has not sent.
#[verifier::spinoff_prover]
pub proof fn lemma_onertt_closed(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        has_close(t.r.views[k].slots[c].q.h3s.conn.out_log),
        !space_out(t.r.views[k].slots[c].q, PacketKind::OneRtt),
    ensures
        closed_in(t.r.views[k].slots[c].q.h3s.conn, PacketKind::OneRtt),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(life_timed);
    hide(closed_in);
    hide(space_out);
    hide(has_close);
    hide(reads_at);
    hide(leads);
    lemma_held_view(t, h, cfg, ls, ms, j, c, k);
    crate::uses_initial::lemma_view_sound(h, cfg, t.run, t.units, t.at[k], c);
    lemma_onertt_sent(t.r.views[k].slots[c].q);
}

} // verus!
