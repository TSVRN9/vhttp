//! D1 over the server's own lives (`master::closes_known`): each CONNECTION_CLOSE that a life sent carries a code an RFC gives for what the
//! life had received and sent by then, but for the reasons that `close_known` names as open. From the connection behind the close
//! (`grounds.rs`), whose record gives the reason: a frame (`closing_frame.rs`), a refused packet or TLS (`tls_judged.rs`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::aead_worn::{aead_so, worn_so};
#[cfg(verus_keep_ghost)]
use crate::beside::{closes_beside, dgram_beside, done_beside};
use crate::closed_h3::*;
use crate::closing_frame::*;
use crate::exact::*;
use crate::grounds::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::judged::opened_none;
use crate::lives::*;
use crate::close_said::*;
use crate::master::*;
use crate::outs::*;
use crate::shut::{recorded, shut_by};
use crate::theorem::*;
use crate::tls_judged::*;
use crate::tp_ids::ids_told;
use crate::why_run::*;
use crate::wrote::*;
use quic::api_spec::p9c::close_frame_spec;
use quic::payload::PacketKind;
use crate::came::{all_came, came};
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_client_scid_spec, lemma_unfold_v_out_log};
use quic::codes::*;
use quic::datagram::{SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::rfc_conn::{ends_of, frame_ended};
use quictls::api_spec::qs_acts::{got_pkts, scid_of};
use quictls::api_spec::qs_link::{ends_told, pkts_told, rx_pkts};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::tls_broke::closed_by_tls;
use quictls::why_known::*;
use tls::config::SpecCertChain;

verus! {

/// The reason that the record of `q` gives for its transport close is one in the acts `a`.
pub proof fn lemma_reason_judged(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, q: SpecQuicServer, c: u64)
    requires
        ground(h, cfg.chains, l.tp, a, ps, q),
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
        !(q.h3s.conn.v_phase_spec() is Open),
        q.h3s.conn.v_close_spec() matches Some((app, x, _)) && !app && x == c,
        reason_by((false, false), q, c),
        c == KEY_UPDATE_ERROR ==> !refused_in(q.log, c),
        exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, l.tp, od, at),
    ensures
        acts_so(h, cfg, l, a, c),
{
    reveal(ground);
    let v = q.h3s.conn;
    assert(first_scid(a) == scid_of(q.log)) by {
        reveal(first_rx);
        lemma_scid_first(h, a, q.log);
    }
    if refused_in(q.log, c) {
        lemma_refused_judged(h, cfg, l, a, q.log, c);
        reveal(acts_so);
    } else if closed_by_tls(q) {
        reveal(closed_by_tls);
        assert(v.v_client_scid_spec() == scid_of(q.log)) by {
            reveal(ends_told);
            lemma_unfold_v_client_scid_spec(v);
        }
        lemma_tls_judged(h, cfg, l, a, q.log, c);
        reveal(acts_so);
    } else if frame_ended(v) {
        assert(took(h, a, v.rx_log)) by {
            reveal(pkts_told);
            crate::credit::lemma_pkts_norm(raw(h, a));
            crate::credit::lemma_pkts_norm(q.log);
        }
        lemma_unfold_v_out_log(v);
        reveal(ends_told);
        reveal(ids_told);
        lemma_ended_judged(h, cfg, l, a, v, c);
    }
}

/// `close_known`, for the frame `f` of a packet of kind `k`.
#[verifier::opaque]
pub open spec fn known_so(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, f: SpecFrame) -> bool {
    f matches SpecFrame::ConnectionClose { app, error_code, frame_type, reason } ==> frame_type == 0 && reason.len() == 0 && close_known(
        h, cfg, l, a, k, app, error_code)
}

pub proof fn lemma_known_so(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64, why: Seq<u8>)
    requires
        why.len() == 0,
        if app {
            app_known(h, cfg, l, a, c)
        } else {
            acts_so(h, cfg, l, a, c) || c == AEAD_LIMIT_REACHED && may_close(h, cfg, l, a, false, c) || c == KEY_UPDATE_ERROR && (update_early(h, cfg, l, a) || keys_crossed(h, cfg, l, a))
        },
    ensures
        known_so(h, cfg, l, a, k, close_frame_spec(app, c, why, k)),
{
    reveal(known_so);
    reveal(acts_so);
}

/// `code_said`, for the frame `f`.
#[verifier::opaque]
pub open spec fn said_so(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, f: SpecFrame) -> bool {
    f matches SpecFrame::ConnectionClose { app, error_code, .. } ==> code_said(h, cfg, l, a, app, error_code)
}

proof fn lemma_said_so(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64, why: Seq<u8>)
    requires
        app ==> app_known(h, cfg, l, a, c) && code_kept(h, a, c),
        !app && c == APPLICATION_ERROR ==> acts_so(h, cfg, l, a, c) && none_app(h, a),
    ensures
        said_so(h, cfg, l, a, close_frame_spec(app, c, why, k)),
{
    lemma_none_may(h, cfg, l, a);
    reveal(said_so);
    reveal(acts_so);
    reveal(code_said);
}

/// The connection behind a close: it recorded that close, and why.
pub proof fn lemma_ground_why(h: Seq<Ev>, chains: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<Act>, ps: Seq<SpecOutPacket>, q: SpecQuicServer, m: int, x: int)
    requires
        ground(h, chains, tp, a, ps, q),
        0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && ps[m].frames[x] is ConnectionClose,
    ensures
        !(q.h3s.conn.v_phase_spec() is Open),
        q.h3s.conn.v_close_spec() matches Some((app, c, why)) && ps[m].frames[x] == close_frame_spec(app, c, why, ps[m].kind) && why.len() == 0 && (app
            || reason_known(q, c)),
        (q.h3s.conn.v_close_spec() matches Some((app, _, _)) && app) ==> app_why(h, q, a, shut_code(q)) && norm(raw(h, a)) == norm(q.log) && q.tls.cfg == chains && q.tls.tp == tp,
{
    reveal(ground);
    assert(has_close(ps));
    reveal(ended_so);
}

/// `known_so` of frame `f` of act `i` of the plain life `l`, but for the one ground that the whole life `mm` may give: a HANDSHAKE_DONE
/// dropped under a full table (`beside::dgram_beside`).
pub open spec fn beside_so(h: Seq<Ev>, cfg: SpecConfig, l: Life, mm: Life, i: int, k: PacketKind, f: SpecFrame) -> bool {
    ||| known_so(h, cfg, l, l.acts.take(i), k, f)
    ||| f matches SpecFrame::ConnectionClose { app, error_code, frame_type, reason } && frame_type == 0 && reason.len() == 0 && !app && error_code
        == INTERNAL_ERROR && exists|t: int| #[trigger] done_beside(h, cfg, l, mm, i, t)
}

/// One close of a life.
#[verifier::spinoff_prover]
proof fn lemma_close_reasoned(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, mm: Life, o: Map<int, int>, j: int, l: Life, i: int, m: int, x: int)
    requires
        grounded(h, cfg, o, j, l, i),
        crate::attributed::all_for(h, ls, o) && 0 <= j < ls.len() && l == ls[j],
        0 < i < l.acts.len(),
        l.acts[0] is Opened || l.acts[0] is Refused,
        ticks_rise(l.acts),
        exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, l.tp, od, at),
        l.acts[i] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && ps[m].frames[x] is ConnectionClose,
        crate::tabled::internal_beside(h, cfg, l, mm, l.acts, i),
    ensures
        beside_so(h, cfg, l, mm, i, l.acts[i]->Sent_ps[m].kind, l.acts[i]->Sent_ps[m].frames[x]),
        said_so(h, cfg, l, l.acts.take(i), l.acts[i]->Sent_ps[m].frames[x]),
{
    let (a, ps) = (l.acts.take(i), l.acts[i]->Sent_ps);
    assert(exists|q: SpecQuicServer| #[trigger] ground(h, cfg.chains, l.tp, a, ps, q) && early_so(h, cfg, l, a, q) && aead_so(h, o, j, a, ps, q) && out_in(q, l) && shut_by(sents(a), q.v_conn_spec())) by {
        reveal(grounded);
    }
    let q = choose|q: SpecQuicServer| #[trigger] ground(h, cfg.chains, l.tp, a, ps, q) && early_so(h, cfg, l, a, q) && aead_so(h, o, j, a, ps, q) && out_in(q, l) && shut_by(sents(a), q.v_conn_spec());
    lemma_ground_why(h, cfg.chains, l.tp, a, ps, q, m, x);
    let (app, c, why) = q.h3s.conn.v_close_spec()->0;
    assert(has_close(ps));
    if !app && c == INTERNAL_ERROR {
        assert(ps[m].frames[x] == close_frame_spec(app, c, why, ps[m].kind));
        reveal(crate::tabled::internal_beside);
        assert(close_known(h, cfg, l, a, ps[m].kind, false, INTERNAL_ERROR) || exists|t: int| #[trigger] crate::tabled::done_posn(
            h, cfg, mm, l.acts, i, t));
        assert(beside_so(h, cfg, l, mm, i, ps[m].kind, ps[m].frames[x])) by {
            reveal(known_so);
            if !close_known(h, cfg, l, a, ps[m].kind, false, INTERNAL_ERROR) {
                let t = choose|t: int| #[trigger] crate::tabled::done_posn(h, cfg, mm, l.acts, i, t);
                assert(done_beside(h, cfg, l, mm, i, t));
            }
        }
        lemma_code_kept(h, a, q.v_conn_spec());
        lemma_said_so(h, cfg, l, a, ps[m].kind, app, c, why);
        return;
    }
    let w = worn_so(h, o, j, turn_end(h, a) as int, a, q.log, q.tls.hs.phase is Complete);
    assert(reasoned_by((w, true), q) && quictls::api_spec::qs_tls::ran_ok(q.log, q.tls)) by {
        reveal(aead_so);
    }
    if !app && c == KEY_UPDATE_ERROR && refused_in(q.log, c) {
        reveal(early_so);
    } else if !app && !reason_by((false, false), q, c) {
        assert(norm(raw(h, a)) == norm(q.log) && q.tls.cfg == cfg.chains && q.tls.tp == l.tp) by {
            reveal(ground);
        }
        crate::aead_cause::lemma_worn_for(h, cfg, ls, o, j, a, q);
        crate::aead_cause::lemma_spent_may(h, cfg, l, a);
    } else if !app {
        lemma_reason_judged(h, cfg, l, a, ps, q, c);
    }
    if app {
        assert(ticks_rise(a)) by {
            assert forall|i: int, j: int| 0 <= i < j < a.len() implies ((#[trigger] a[i]) matches Act::Tick { at } ==> ((#[trigger] a[j]) matches Act::Tick { at: b } ==> at < b)) by {
                assert(a[i] == l.acts[i] && a[j] == l.acts[j]);
            }
        }
        lemma_app_judged(h, cfg, l, a, q, c);
    }
    lemma_code_kept(h, a, q.v_conn_spec());
    lemma_known_so(h, cfg, l, a, ps[m].kind, app, c, why);
    lemma_said_so(h, cfg, l, a, ps[m].kind, app, c, why);
}

/// `first_ended` and `refused_first`, for the frame `f`.
#[verifier::opaque]
pub open spec fn first_so(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, f: SpecFrame) -> bool {
    f matches SpecFrame::ConnectionClose { app, error_code, .. } ==> first_ended(h, cfg, l, a, app, error_code) && refused_first(a, app, error_code)
}

proof fn lemma_first_so(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64, why: Seq<u8>)
    requires
        first_ended(h, cfg, l, a, app, c),
        refused_first(a, app, c),
        app && !(k is OneRtt) ==> first_ended(h, cfg, l, a, false, APPLICATION_ERROR),
    ensures
        first_so(h, cfg, l, a, close_frame_spec(app, c, why, k)),
{
    hide(first_ended);
    reveal(first_so);
}

/// A close of `q`'s has the code of every packet refused among `a`.
proof fn lemma_refused_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, q: SpecQuicServer, app: bool, c: u64)
    requires
        ground(h, cfg.chains, l.tp, a, ps, q),
        q.h3s.conn.v_close_spec() matches Some((b, x, _)) && b == app && x == c,
    ensures
        refused_first(a, app, c),
{
    reveal(ground);
    reveal(quictls::api_spec::qs_link::refused_said);
    let r = raw(h, a);
    assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Refused { code, .. } ==> !app && code == c) by {
        if a[i] is Refused {
            assert(r[i] == raw1(h, a[i]));
            let m = lemma_twin(r, q.log, i);
            assert(q.log[m] is Bad);
        }
    }
}

/// One close of a life passes over no frame and no packet refused.
proof fn lemma_close_first(h: Seq<Ev>, cfg: SpecConfig, o: Map<int, int>, j: int, l: Life, i: int, m: int, x: int)
    requires
        grounded(h, cfg, o, j, l, i),
        0 < i < l.acts.len(),
        l.acts[0] is Opened || l.acts[0] is Refused,
        exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, l.tp, od, at),
        l.acts[i] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && ps[m].frames[x] is ConnectionClose,
    ensures
        first_so(h, cfg, l, l.acts.take(i), l.acts[i]->Sent_ps[m].frames[x]),
{
    hide(first_ended);
    let (a, ps) = (l.acts.take(i), l.acts[i]->Sent_ps);
    assert(exists|q: SpecQuicServer| #[trigger] ground(h, cfg.chains, l.tp, a, ps, q)) by {
        reveal(grounded);
    }
    let q = choose|q: SpecQuicServer| #[trigger] ground(h, cfg.chains, l.tp, a, ps, q);
    lemma_ground_why(h, cfg.chains, l.tp, a, ps, q, m, x);
    let (app, c, why) = q.h3s.conn.v_close_spec()->0;
    assert(quic::rfc_conn::conn_lawful(q.h3s.conn)) by {
        reveal(ground);
    }
    crate::first_ended::lemma_ground_first(h, cfg, l, a, ps, q, app, c);
    lemma_refused_first(h, cfg, l, a, ps, q, app, c);
    if app {
        // HTTP/3's own close: no frame had to end the connection, whatever the code that goes out
        assert(first_ended(h, cfg, l, a, false, APPLICATION_ERROR)) by {
            reveal(first_ended);
        }
    }
    lemma_first_so(h, cfg, l, a, ps[m].kind, app, c, why);
}

/// A life whose closes are each `first_so`.
proof fn lemma_first_all(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        forall|i: int, m: int, x: int| #![trigger l.acts[i]->Sent_ps[m].frames[x]]
            0 <= i < l.acts.len() && l.acts[i] is Sent && 0 <= m < l.acts[i]->Sent_ps.len() && 0 <= x < l.acts[i]->Sent_ps[m].frames.len()
                ==> first_so(h, cfg, l, l.acts.take(i), l.acts[i]->Sent_ps[m].frames[x]),
    ensures
        closes_first(h, cfg, l),
{
    hide(first_ended);
    reveal(first_so);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_first(
        h, cfg, l, l.acts.take(n), ps)) by {
        if let Act::Sent { ps, .. } = l.acts[n] {
            assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies first_so(
                h, cfg, l, l.acts.take(n), #[trigger] ps[j].frames[i]) by {
                assert(l.acts[n]->Sent_ps[j].frames[i] == ps[j].frames[i]);
            }
        }
    }
}

/// How a life began.
pub proof fn lemma_began(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int)
    requires
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        ls[j].acts.len() > 0,
        ls[j].acts[0] is Opened || ls[j].acts[0] is Refused,
        exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, ls[j].tp, od, at),
{
    let l = ls[j];
    assert(all_came(h, cfg, l));
    reveal(all_came);
    assert(came(h, cfg, l, l.acts.take(0), l.acts[0]));
    let at = if l.acts[0] is Opened { l.acts[0]->Opened_at } else { l.acts[0]->Refused_at };
    assert(ids_told(h, cfg, l.tp, l.odcid, at));
}

/// A life whose closes are each `known_so`.
proof fn lemma_known_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, mm: Life)
    requires
        forall|i: int, m: int, x: int| #![trigger l.acts[i]->Sent_ps[m].frames[x]]
            0 <= i < l.acts.len() && l.acts[i] is Sent && 0 <= m < l.acts[i]->Sent_ps.len() && 0 <= x < l.acts[i]->Sent_ps[m].frames.len()
                ==> beside_so(h, cfg, l, mm, i, l.acts[i]->Sent_ps[m].kind, l.acts[i]->Sent_ps[m].frames[x]),
    ensures
        closes_beside(h, cfg, l, mm),
{
    reveal(known_so);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_beside(
        h, cfg, l, mm, n, ps)) by {
        if let Act::Sent { ps, .. } = l.acts[n] {
            assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies beside_so(
                h, cfg, l, mm, n, ps[j].kind, #[trigger] ps[j].frames[i]) by {
                assert(l.acts[n]->Sent_ps[j].frames[i] == ps[j].frames[i]);
            }
        }
    }
}

/// A life whose closes are each `said_so`.
#[verifier::spinoff_prover]
proof fn lemma_said_all(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        forall|i: int, m: int, x: int| #![trigger l.acts[i]->Sent_ps[m].frames[x]]
            0 <= i < l.acts.len() && l.acts[i] is Sent && 0 <= m < l.acts[i]->Sent_ps.len() && 0 <= x < l.acts[i]->Sent_ps[m].frames.len()
                ==> said_so(h, cfg, l, l.acts.take(i), l.acts[i]->Sent_ps[m].frames[x]),
    ensures
        codes_said(h, cfg, l),
{
    reveal(codes_said);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_said(h, cfg, l, l.acts.take(n), ps)) by {
        if let Act::Sent { ps, .. } = l.acts[n] {
            assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies said_so(
                h, cfg, l, l.acts.take(n), #[trigger] ps[j].frames[i]) by {
                assert(l.acts[n]->Sent_ps[j].frames[i] == ps[j].frames[i]);
            }
            reveal(said_so);
            reveal(dgram_said);
        }
    }
}

/// Every close of a life with its grounds is for a reason, and says its code.
#[verifier::spinoff_prover]
proof fn lemma_reasons_of(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, mm: Life, o: Map<int, int>, j: int)
    requires
        0 <= j < ls.len(),
        crate::attributed::all_for(h, ls, o),
        ticks_rise(ls[j].acts),
        life_grounded(h, cfg, o, j, ls[j]),
        ls[j].acts.len() > 0 && (ls[j].acts[0] is Opened || ls[j].acts[0] is Refused),
        exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, ls[j].tp, od, at),
        forall|i: int| 0 <= i < ls[j].acts.len() ==> #[trigger] crate::tabled::internal_beside(h, cfg, ls[j], mm, ls[j].acts, i),
    ensures
        closes_beside(h, cfg, ls[j], mm),
        codes_said(h, cfg, ls[j]),
{
    let l = ls[j];
    assert forall|i: int, m: int, x: int| #![trigger l.acts[i]->Sent_ps[m].frames[x]]
        0 <= i < l.acts.len() && l.acts[i] is Sent && 0 <= m < l.acts[i]->Sent_ps.len() && 0 <= x < l.acts[i]->Sent_ps[m].frames.len() implies beside_so(
        h, cfg, l, mm, i, l.acts[i]->Sent_ps[m].kind, l.acts[i]->Sent_ps[m].frames[x]) && said_so(h, cfg, l, l.acts.take(i), l.acts[i]->Sent_ps[m].frames[x]) by {
        if l.acts[i]->Sent_ps[m].frames[x] is ConnectionClose {
            assert(grounded(h, cfg, o, j, l, i));
            assert(crate::tabled::internal_beside(h, cfg, l, mm, l.acts, i));
            lemma_close_reasoned(h, cfg, ls, mm, o, j, l, i, m, x);
        } else {
            reveal(known_so);
            reveal(said_so);
        }
    }
    lemma_known_all(h, cfg, l, mm);
    lemma_said_all(h, cfg, l);
}

/// ... and the first reason there was.
#[verifier::spinoff_prover]
proof fn lemma_firsts_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, o: Map<int, int>, j: int)
    requires
        life_grounded(h, cfg, o, j, l),
        l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused),
        exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, l.tp, od, at),
    ensures
        closes_first(h, cfg, l),
{
    assert forall|i: int, m: int, x: int| #![trigger l.acts[i]->Sent_ps[m].frames[x]]
        0 <= i < l.acts.len() && l.acts[i] is Sent && 0 <= m < l.acts[i]->Sent_ps.len() && 0 <= x < l.acts[i]->Sent_ps[m].frames.len() implies first_so(
        h, cfg, l, l.acts.take(i), l.acts[i]->Sent_ps[m].frames[x]) by {
        if l.acts[i]->Sent_ps[m].frames[x] is ConnectionClose {
            assert(grounded(h, cfg, o, j, l, i));
            lemma_close_first(h, cfg, o, j, l, i, m, x);
        } else {
            reveal(first_so);
        }
    }
    lemma_first_all(h, cfg, l);
}

/// `closes_beside` of every life of a run, beside its whole life.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_reasons(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        closes_beside(h, cfg, ls[j], crate::woven::whole(run, units, ls)[j]),
        closes_first(h, cfg, ls[j]),
        codes_said(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let l = ls[j];
    let o = led_of(run, units, units.len() as int).0.owner;
    lemma_grounds_upto(h, cfg, run, units, units.len() as int);
    crate::tabled::lemma_tabled(h, cfg, run, units, ls, j);
    crate::attributed::lemma_for_upto(h, cfg, run, units, units.len() as int, ls);
    assert(life_grounded(h, cfg, o, j, l)) by {
        reveal(lives_are);
    }
    lemma_began(h, cfg, ls, j);
    assert(ticks_ok(h, l));
    assert(ticks_rise(l.acts));
    assert(l.acts[0] is Opened || l.acts[0] is Refused);
    lemma_reasons_of(h, cfg, ls, crate::woven::whole(run, units, ls)[j], o, j);
    lemma_firsts_of(h, cfg, l, o, j);
}

} // verus!
