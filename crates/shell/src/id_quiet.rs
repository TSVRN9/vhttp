//! A connection short of an ID only with the redraw armed, by the history: one that holds what it wants owes none (RFC 9000 §5.1.1), by the IDs it
//! said in packets not lost.

use vstd::prelude::*;

use crate::credit::bare;
use crate::exact::*;
use crate::woven::*;
use crate::home_retires::lemma_out_kept;
use crate::home_streams::{lemma_clear_sent, sent_done};
use crate::master::*;
use crate::theorem::*;
use quic::api_spec::conn_marks::*;
use quic::api_spec::ld_held::Claim;
use quic::api_spec::conn_paths::v_wants_id;
use quic::api_spec::conn_view::SpecConn;
use quictls::api_spec::qs_view::SpecQuicServer;
use quic::cid::LocalEntry;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::rfc_cids::given_seqs;
use quic::rfc_conn::{frames_of, log_frames, rx_of, said_number};
use quic::route::ConnId;
use quic::sent::RecFrame;

verus! {

/// No redraw is armed (at the very end of the clock none can be).
pub open spec fn unarmed(v: SpecConn) -> bool {
    v.redraw_at == u64::MAX && v.now < u64::MAX - quic::cid::REDRAW_WAIT
}

/// With none armed, the handshake complete and room to send: no ID owed.
#[verifier::opaque]
pub open spec fn id_still(q: SpecQuicServer, h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    unarmed(q.h3s.conn) && hs_complete(h, cfg, l, a) && may_go(h, cfg, l, a) && !spent(h, cfg, l, a) ==> !owes_id(h, cfg, l, a)
}

proof fn lemma_said_given(g: Seq<SpecFrame>, s: u64)
    requires
        s == 0 || said_number(g, s),
    ensures
        given_seqs(g).contains(s),
    decreases g.len(),
{
    if g.len() > 0 && !(g.last() matches SpecFrame::NewConnectionId { seq, .. } && seq == s) {
        if s != 0 {
            let i = choose|i: int| 0 <= i < g.len() && (#[trigger] g[i] matches SpecFrame::NewConnectionId { seq, .. } && seq == s);
            assert(g.drop_last()[i] == g[i]);
        }
        lemma_said_given(g.drop_last(), s);
    }
}

/// Numbers 1 to 15 each said: the sixteen of a connection's lifetime are all issued.
proof fn lemma_all_issued(g: Seq<Fr>)
    requires
        forall|s: u64| 1 <= s < quic::cid::ISSUE_CAP_LIFETIME ==> #[trigger] said_number(bare(g), s),
    ensures
        seqs_issued(g).len() >= quic::cid::ISSUE_CAP_LIFETIME,
{
    crate::frame_ends::lemma_seqs(g);
    let w = Seq::new(quic::cid::ISSUE_CAP_LIFETIME as nat, |i: int| i as u64);
    assert(w.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < w.len() && 0 <= j < w.len() && i != j implies w[i] != w[j] by {}
    }
    w.unique_seq_to_set();
    assert forall|s: u64| w.to_set().contains(s) implies seqs_issued(g).contains(s) by {
        let i = choose|i: int| 0 <= i < w.len() && w[i] == s;
        lemma_said_given(bare(g), s);
    }
    vstd::set_lib::lemma_len_subset(w.to_set(), seqs_issued(g));
}

/// An ID the connection has in use, sent and not retired, is one of ours by the packets not lost.
#[verifier::spinoff_prover]
proof fn lemma_one_ours(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, s: u64)
    requires
        sent_done(h, cfg, ls, run, units, k, c, x),
        quic::cid::local_has_seq(run[k].slots[c].q.h3s.conn.cids.local_cids.active_spec(), s),
        run[k].slots[c].q.h3s.conn.cids.local_cids.pending_spec().len() == 0,
        !frames_of(rx_of(run[k].slots[c].q.h3s.conn.rx_log)).contains(SpecFrame::RetireConnectionId(s)),
    ensures
        ({
            let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
            our_seqs(kept_out(h, a), frames_in(h, a)).contains(s)
        }),
{
    hide(server_ok_run);
    let v = run[k].slots[c].q.h3s.conn;
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let (out, got) = (frames_out(h, a), frames_in(h, a));
    crate::home_frames::lemma_view_frames(h, cfg, run, units, k, c);
    assert(!exists|i: int| 0 <= i < got.len() && (#[trigger] got[i]).f == SpecFrame::RetireConnectionId(s)) by {
        if exists|i: int| 0 <= i < got.len() && (#[trigger] got[i]).f == SpecFrame::RetireConnectionId(s) {
            let i = choose|i: int| 0 <= i < got.len() && (#[trigger] got[i]).f == SpecFrame::RetireConnectionId(s);
            assert(bare(got)[i] == got[i].f);
        }
    }
    let p = |y: Fr| !missing(h, a, y.k, y.pn);
    let kept = kept_out(h, a);
    assert(kept == out.filter(p));
    if s != 0 {
        let g = RecFrame::NewConnectionId { seq: s };
        assert(id_out(v.cids.local_cids, s));
        assert(conn_out(v)(Claim::Is(g)));
        lemma_out_kept(h, cfg, ls, run, units, k, c, x, g);
        let carries = |y: Fr| quic::rec_frames::desc_spec(y.f) == Some(g);
        assert(carried_by(h, a, carries));
        let i = choose|i: int| 0 <= i < out.len() && carries(#[trigger] out[i]) && !missing(h, a, out[i].k, out[i].pn);
        assert(p(out[i]));
        out.lemma_filter_contains(p, i);
        let m = choose|m: int| 0 <= m < kept.len() && kept[m] == out[i];
        assert(bare(kept)[m] == out[i].f);
        assert(out[i].f matches SpecFrame::NewConnectionId { seq, .. } && seq == s);
        assert(said_number(bare(kept), s));
    }
    lemma_said_given(bare(kept), s);
    crate::frame_ends::lemma_seqs(kept);
}

/// So a connection that holds what it wants owes no ID.
#[verifier::spinoff_prover]
pub proof fn lemma_unwanted(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_done(h, cfg, ls, run, units, k, c, x),
        !v_wants_id(run[k].slots[c].q.h3s.conn),
    ensures
        !owes_id(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (a, q) = (whole_of(run, units, k)[j], run[k].slots[c].q);
    let v = q.h3s.conn;
    let (out, got) = (frames_out(h, a), frames_in(h, a));
    crate::home_road::lemma_slot_inv(q);
    crate::home_road::lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_clear_sent(q);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(v, PacketKind::OneRtt);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_owed_clear(v);
    assert(v.cids.local_cids.pending_spec().len() == 0) by {
        reveal(quic::cid::cids_clear);
    }
    assert(quic::api::conn::conn_inv(v)) by {
        reveal(crate::dropped::slot_sound);
    }
    assert(v.hs.peer_tp is Some);
    crate::home_new::lemma_view_theirs(h, cfg, ls, run, units, k, c, x);
    assert(v.hs.peer_tp->0@ == their_tp(tls(h, cfg, ls[j], a).1)) by {
        reveal(crate::home_new::theirs);
    }
    assert(quic::rfc_conn::conn_tied(v)) by {
        crate::dropped::lemma_sound_fit(q);
        reveal(crate::dropped::slot_fit);
    }
    quic::rfc_conn::lemma_ids_said(v);
    crate::home_frames::lemma_view_frames(h, cfg, run, units, k, c);
    let l = v.cids.local_cids;
    let act = l.active_spec();
    if l.ever_spec().len() >= quic::cid::ISSUE_CAP_LIFETIME {
        assert forall|s: u64| 1 <= s < quic::cid::ISSUE_CAP_LIFETIME implies #[trigger] said_number(bare(out), s) by {
            assert(said_number(log_frames(v.out_log), s));
        }
        lemma_all_issued(out);
    } else {
        let ours = our_seqs(kept_out(h, a), got);
        let w = act.map_values(|e: LocalEntry| e.0);
        assert(w.no_duplicates()) by {
            assert forall|i: int, m: int| 0 <= i < w.len() && 0 <= m < w.len() && i != m implies w[i] != w[m] by {
                if i < m {
                    assert(act[i].0 < act[m].0);
                } else {
                    assert(act[m].0 < act[i].0);
                }
            }
        }
        w.unique_seq_to_set();
        assert forall|s: u64| w.to_set().contains(s) implies ours.contains(s) by {
            let i = choose|i: int| 0 <= i < w.len() && w[i] == s;
            assert(act[i].0 == s);
            assert(quic::cid::local_has_seq(act, s));
            lemma_one_ours(h, cfg, ls, run, units, k, c, x, s);
        }
        vstd::set_lib::lemma_len_subset(w.to_set(), ours);
    }
}

/// With no redraw armed a connection owes no ID, by the history.
pub proof fn lemma_id_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_done(h, cfg, ls, run, units, k, c, x),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.redraw_at == u64::MAX,
        run[k].slots[c].q.h3s.conn.now < u64::MAX - quic::cid::REDRAW_WAIT,
    ensures
        !owes_id(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    assert(run_ok(h, cfg, run, units) && run.len() == units.len() + 1);
    crate::redrawn::lemma_armed(h, cfg, run, units, k, c);
    reveal(quic::api_spec::conn_paths::v_armed);
    lemma_unwanted(h, cfg, ls, run, units, k, c, x);
}

} // verus!
