//! A packet in error is taken only by a connection that nothing had ended (`master::refused_live`, of what `act_ok` asks before a `Refused`
//! act): nothing that came before its datagram had to end the connection, and no frame before it did, nor was one the client's
//! CONNECTION_CLOSE. By induction over the run, from what quictls says of a log with a refusal (`refused_said`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closing_frame::took;
use crate::exact::*;
use crate::credit::lemma_pkts_norm;
use crate::frame_ends::lemma_none_ends;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::timely::*;
use crate::tp_ids::ids_told;
use crate::why_run::*;
use crate::wrote::*;
use quic::datagram::SpecOutDatagram;
use quic::frame::SpecFrame;
use quic::route::ConnId;
use quictls::api_spec::qs_link::{ends_told, judged_clean, pkts_told};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;

verus! {

/// Each life's, before each packet in error it took.
#[verifier::opaque]
pub open spec fn all_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|j: int, i: int| 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() && #[trigger] ls[j].acts[i] is Refused && tp_known(h, cfg, ls[j].tp) ==> quiet_before(
        h, cfg, ls[j].acts.take(i))
}

/// The frames of a start of the acts are the start of theirs.
proof fn lemma_frames_start(h: Seq<Ev>, a: Seq<Act>, i: int)
    requires
        0 <= i <= a.len(),
    ensures
        frames_in(h, a.take(i)).is_prefix_of(frames_in(h, a)),
    decreases a.len(),
{
    if i < a.len() {
        let b = a.drop_last();
        assert(b.take(i) =~= a.take(i));
        lemma_frames_start(h, b, i);
        assert(frames_in(h, b).is_prefix_of(frames_in(h, a)));
    } else {
        assert(a.take(i) =~= a);
    }
}

/// `quiet_before` but for the server's own close: what the frames of the packets taken say.
pub open spec fn unfed(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>) -> bool {
    last_close(frames_in(h, a)) is None && unended(h, cfg, a)
}

/// A frame of packets sent is one of one of them.
proof fn lemma_frame_in(ps: Seq<quic::datagram::SpecOutPacket>, k: int) -> (x: (int, int))
    requires
        0 <= k < frames_of(0, arbitrary(), ps).len(),
    ensures
        0 <= x.0 < ps.len() && 0 <= x.1 < ps[x.0].frames.len() && frames_of(0, arbitrary(), ps)[k].f == ps[x.0].frames[x.1],
    decreases ps.len(),
{
    let front = frames_of(0, arbitrary(), ps.drop_last());
    if k < front.len() {
        let x = lemma_frame_in(ps.drop_last(), k);
        assert(ps.drop_last()[x.0] == ps[x.0]);
        x
    } else {
        (ps.len() - 1, k - front.len())
    }
}

/// No datagram sent has a close, so the server has said none.
proof fn lemma_unsaid(h: Seq<Ev>, a: Seq<Act>, v: quic::api_spec::conn_view::SpecConn)
    requires
        crate::shut::shut_by(sents(a), v),
        v.v_phase_spec() is Open,
    ensures
        closed_by_us(h, a) is None,
    decreases a.len(),
{
    reveal(crate::shut::shut_by);
    if a.len() > 0 {
        let b = a.drop_last();
        assert(sents(b).is_prefix_of(sents(a)));
        assert(crate::shut::shut_by(sents(b), v)) by {
            assert forall|k: int| 0 <= k < sents(b).len() implies crate::shut::recorded(#[trigger] sents(b)[k], v) by {
                assert(sents(b)[k] == sents(a)[k]);
            }
        }
        lemma_unsaid(h, b, v);
        if let Act::Sent { ps, .. } = a.last() {
            assert(sents(a).last() == ps);
            assert(crate::shut::recorded(sents(a)[sents(a).len() - 1], v));
            let fs = frames_of(0, arbitrary(), ps);
            assert forall|k: int| 0 <= k < fs.len() implies !((#[trigger] fs[k]).f is ConnectionClose) by {
                let x = lemma_frame_in(ps, k);
            }
            crate::first_ended::lemma_unclosed(fs);
        }
    }
}

/// Acts that send nothing say no more.
proof fn lemma_unsaid_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        forall|k: int| a.len() <= k < b.len() ==> !(#[trigger] b[k] is Sent),
    ensures
        closed_by_us(h, b) == closed_by_us(h, a),
    decreases b.len(),
{
    if b.len() > a.len() {
        let d = b.drop_last();
        assert(!(b[b.len() - 1] is Sent));
        assert(a.is_prefix_of(d));
        assert forall|k: int| a.len() <= k < d.len() implies !(#[trigger] d[k] is Sent) by {
            assert(d[k] == b[k]);
        }
        lemma_unsaid_more(h, a, d);
    } else {
        assert(a =~= b);
    }
}

/// A record that judged every packet it took clean, of the life that took them: so of every start of its acts.
#[verifier::spinoff_prover]
proof fn lemma_clean_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, i: int)
    requires
        0 <= i <= l.acts.len(),
        tp_known(h, cfg, l.tp),
        pkts_told(q),
        ends_told(q),
        judged_clean(q.h3s.conn),
        placed(l.acts, q.h3s.conn.rx_log),
        q.tls.cfg == cfg.chains && q.tls.tp == l.tp,
        norm(raw(h, l.acts)) == norm(q.log),
        sents(l.acts) == sent_log(q),
        l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused),
        first_scid(l.acts) == quictls::api_spec::qs_acts::scid_of(q.log),
        q.h3s.conn.v_client_scid_spec() == quictls::api_spec::qs_acts::scid_of(q.log),
    ensures
        unfed(h, cfg, l.acts.take(i)),
{
    hide(act_ends);
    hide(last_close);
    hide(frames_in);
    let (a, v) = (l.acts, q.h3s.conn);
    assert(took(h, a, v.rx_log)) by {
        reveal(pkts_told);
        lemma_pkts_norm(raw(h, a));
        lemma_pkts_norm(q.log);
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_client_scid_spec(v);
    reveal(ends_told);
    reveal(ids_told);
    reveal(judged_clean);
    assert(quic::rfc_conn::all_judged(quic::rfc_conn::ends_of(v), v.rx_log, v.out_log) && quic::rfc_conn::none_closes(v.rx_log));
    lemma_unclosed_start(h, a, v.rx_log, i);
    lemma_unended_start(h, cfg, a, quic::rfc_conn::ends_of(v), v.rx_log, v.out_log, i);
    reveal(unended);
}

/// No close among the packets taken: none among the frames of any start of the acts.
proof fn lemma_unclosed_start(h: Seq<Ev>, a: Seq<Act>, rx: Seq<quic::api_spec::conn_view::RxPkt>, i: int)
    requires
        0 <= i <= a.len(),
        took(h, a, rx),
        quic::rfc_conn::none_closes(rx),
    ensures
        last_close(frames_in(h, a.take(i))) is None,
{
    crate::closing_frame::lemma_took_alike(h, a, rx);
    lemma_frames_start(h, a, i);
    let fs = frames_in(h, a.take(i));
    assert forall|k: int| 0 <= k < fs.len() implies !((#[trigger] fs[k]).f is ConnectionClose) by {
        assert(fs[k] == frames_in(h, a)[k]);
        crate::first_ended::lemma_no_close(rx, k);
    }
    crate::first_ended::lemma_unclosed(fs);
}

/// No frame of a packet taken had to end it: none of any start of the acts.
proof fn lemma_unended_start(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, p: quic::rfc_conn::Ends, rx: Seq<quic::api_spec::conn_view::RxPkt>, log: Seq<SpecOutDatagram>, i: int)
    requires
        0 <= i <= a.len(),
        quic::rfc_conn::all_judged(p, rx, log),
        took(h, a, rx),
        placed(a, rx),
        sents(a).is_prefix_of(log.map_values(|l: SpecOutDatagram| l.packets)),
        quic::api_spec::conn_paths::tp_rest(p.us, cfg.params@),
        p.cs == first_scid(a),
    ensures
        forall|n: int| !#[trigger] act_ends(h, cfg, a.take(i), n),
{
    let b = a.take(i);
    assert forall|n: int| !#[trigger] act_ends(h, cfg, b, n) by {
        if act_ends(h, cfg, b, n) {
            assert(b.take(n) =~= a.take(n));
            assert(b.take(n + 1) =~= a.take(n + 1));
            assert(first_scid(b) == first_scid(a));
            assert(act_ends(h, cfg, a, n));
            lemma_none_ends(h, cfg, a, p, rx, log, n);
        }
    }
}

/// Of the life that slot `c` leads, if it took a packet in error.
#[verifier::spinoff_prover]
proof fn lemma_slot_quiet(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, c: ConnId, i: int)
    requires
        world_ok(s, w),
        logs_ok(s, w),
        heard_ok(s, w),
        all_led(s, w),
        s.hist.is_prefix_of(h),
        s.cfg == cfg,
        w.who.contains_key(c),
        0 <= w.who[c] < w.ls.len(),
        0 <= i < w.ls[w.who[c]].acts.len(),
        w.ls[w.who[c]].acts[i] is Refused,
        tp_known(h, cfg, w.ls[w.who[c]].tp),
    ensures
        unfed(h, cfg, w.ls[w.who[c]].acts.take(i)),
{
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    assert(led_ok(l, q)) by { reveal(all_led) }
    assert(slot_told(s.hist, cfg, l, q)) by { reveal(heard_ok) }
    lemma_told_idle(s.hist, h, cfg.chains, l, l, q.log);
    assert(norm(raw(h, l.acts)) == norm(q.log)) by { reveal(told_by) }
    assert(sents(l.acts) == sent_log(q));
    assert(ends_told(q)) by { reveal(quictls::why_known::why_told) }
    assert forall|k: int| 0 <= k < l.acts.len() implies !(#[trigger] l.acts[k] matches Act::Refused { code, .. } && code == quic::codes::KEY_UPDATE_ERROR) by {
        reveal(told_by);
        reveal(acts_in);
    }
    assert(ticks_ok(s.hist, l));
    assert(l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused));
    reveal(first_rx);
    crate::tls_judged::lemma_scid_first(h, l.acts, q.log);
    reveal(ends_told);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_client_scid_spec(q.h3s.conn);
    // the refusal is in the log, so the record judged every frame
    assert(judged_clean(q.h3s.conn)) by {
        let r = raw(h, l.acts);
        assert(r[i] == raw1(h, l.acts[i]));
        let m = lemma_twin(r, q.log, i);
        assert(q.log[m] is Bad);
        reveal(quictls::api_spec::qs_link::refused_said);
    }
    lemma_clean_quiet(h, cfg, l, q, i);
}

/// Before each packet in error, at every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_quiet(h, cfg, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_quiet_upto(h, cfg, run, units, i);
        crate::shut::lemma_shut_upto(h, cfg, run, units, i);
        lemma_adds(h, cfg, run, units, i);
        lemma_led_heard(h, cfg, run, units, k);
        lemma_led_known(h, cfg, run, units, k);
        crate::compose::lemma_run_cfg(h, cfg, run, units, k);
        lemma_view_logs(h, cfg, run, units, k);
        lemma_quiet_unit(h, cfg, run[i], units[i], run[k], led_of(run, units, i).0, led_of(run, units, k).0);
    } else {
        reveal(all_quiet);
    }
}

proof fn lemma_quiet_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_adds(old, u, new, w, w2),
        all_quiet(h, cfg, w.ls),
        crate::shut::lives_shut(old, w),
        world_ok(new, w2),
        logs_ok(new, w2),
        heard_ok(new, w2),
        all_led(new, w2),
        new.hist.is_prefix_of(h),
        new.cfg == cfg,
    ensures
        all_quiet(h, cfg, w2.ls),
{
    assert forall|j: int, i: int| 0 <= j < w2.ls.len() && 0 <= i < w2.ls[j].acts.len() && #[trigger] w2.ls[j].acts[i] is Refused && tp_known(h, cfg, w2.ls[j].tp)
        implies quiet_before(h, cfg, w2.ls[j].acts.take(i)) by {
        reveal(unit_adds);
        let (a, m) = (crate::h3_run::acts_before(w, j), w2.ls[j]);
        if j < w.ls.len() {
            assert(life_grows(w.ls[j], m));
        }
        if i < a.len() {
            let l = w.ls[j];
            assert(l.acts[i] == m.acts[i]);
            assert(l.acts.take(i) =~= m.acts.take(i));
            assert(l.tp == m.tp);
            assert(quiet_before(h, cfg, l.acts.take(i))) by { reveal(all_quiet) }
        } else {
            let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j;
            lemma_slot_quiet(h, cfg, new, w2, c, i);
            // the connection took it, so it was open, and no transmit added it
            assert(takes_in(m.acts[i]));
            assert(!(u is Transmit));
            assert forall|k: int| a.len() <= k < i implies !(#[trigger] m.acts.take(i)[k] is Sent) by {
                assert(m.acts.take(i)[k] == w2.ls[j].acts[k]);
            }
            assert(a =~= m.acts.take(a.len() as int));
            assert(closed_by_us(h, a) is None) by {
                if old.slots.contains_key(c) {
                    assert(!gone_quiet(old, c));
                    assert(w.who.contains_key(c) && w.who[c] == j && j < w.ls.len());
                    assert(a == w.ls[j].acts);
                    let v = old.slots[c].q.v_conn_spec();
                    assert(crate::shut::shut_by(sents(a), v)) by {
                        reveal(crate::shut::lives_shut);
                    }
                    lemma_unsaid(h, a, v);
                } else {
                    assert(a =~= Seq::<Act>::empty());
                }
            }
            lemma_unsaid_more(h, a, m.acts.take(i));
        }
    }
    reveal(all_quiet);
}

/// `refused_live` of every life of a run.
pub proof fn lemma_lift_refused(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        refused_live(h, cfg, ls[j]),
{
    hide(server_ok_run);
    reveal(refused_live);
    let l = ls[j];
    lemma_due_upto(h, cfg, run, units, units.len() as int);
    lemma_quiet_upto(h, cfg, run, units, units.len() as int);
    assert(lives_due(h, cfg, ls) && all_quiet(h, cfg, ls)) by { reveal(lives_are) }
    crate::reasons::lemma_began(h, cfg, ls, j);
    crate::parted::lemma_lift_goaways(h, cfg, run, units, ls, j);
    assert forall|i: int| 0 <= i < l.acts.len() && (#[trigger] l.acts[i]) is Refused implies live_before(h, cfg, l, l.acts.take(i)) by {
        reveal(live_before);
        assert(sent_due(h, cfg, l, i)) by { reveal(lives_due) }
        lemma_due_timely(h, cfg, l, l.acts.take(i));
        assert(quiet_before(h, cfg, l.acts.take(i))) by { reveal(all_quiet) }
    }
}

} // verus!
