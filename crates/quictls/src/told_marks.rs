//! What `quic::taken_mark`'s two marks of a connection, read before and after `receive`, say of its log (RFC 9000
//! §10.3.1; docs/design/told-token.md): a mark that stood took and refused no packet (`lemma_receive_marks`).
#![allow(unused_imports)]
use vstd::prelude::*;
use vstd::set_lib::*;

use crate::api::qs_inv;
use crate::api_spec::qs_acts::{
    acts_ok, bad_ok, got_ok, got_pkts, is_bad, may_follow, may_take, no_rx, removed, was_got, got_is,
};
use crate::api_spec::qs_ensures::{qs_ensures_feed, qs_ensures_settle, qs_ensures_tls_step};
use crate::api_spec::qs_held::log_ext;
use crate::api_spec::qs_kp::{qs_aead_close, qs_kp_glue, qs_nn, receive_mid_kp};
use crate::api_spec::qs_taken::reason_in;
use crate::api_spec::qs_link::{none_refused, refused_said, rx_pkts};
use crate::api_spec::qs_step::{feed_max, receive_step};
use crate::api_spec::qs_taken::{closed_told, recs_told, rx_ext, rx_logged};
use crate::api_spec::qs_view::{SpecQuicServer, SpecRand};
use crate::api_spec::tls_broke::{clean, unbroken};
use crate::api_spec::tls_stop::{first_level, initial_superseded};
use crate::closing_why::{feed_why, tls_why};
use crate::glue::TlsCall;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_step::{conn_step_on_datagram, conn_step_on_reset_candidate, conn_step_pass};
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::api_spec::p4d::SpecKeyPhase;
use quic::api_spec::p4d_pipe::{h3s_step_receive_kp, h3s_step_refeed_kp, rx_of_kp};
use quic::api_spec::passes::{lemma_passes_ended, lemma_passes_keep, pass_at, pass_due, passes, PassCx};
use quic::api_spec::pipe_step::{pass_cx, pipe_mid};
use quic::api_spec::refusals::{got_pns, lemma_got_pns, lemma_tied_of, pns_tied, rec_of, rec_tied, recs_plain};
use quic::codes::{AEAD_LIMIT_REACHED, KEY_UPDATE_ERROR};
use quic::conn::{conn_counted, packet_runs, packet_stops, packet_taken};
use quic::datagram::{PathId, SpecOutDatagram, SpecPlain};
use quic::h3s_event::AppEvent;
use quic::payload::{rfc_frames, rfc_payload, PacketKind};
use quic::rfc_conn::{
    closed_why_of, conn_rx_logged, frame_ended, frame_may, lawful_at, lemma_closed_retires, lemma_drained_closed,
    packet_got, packets_got, rx_logged_by,
};
use quic::conn::conn_close_kept;
use quic::taken_mark::{closed_for_aead, closed_for_update, mark_stood, taken_mark_of, TakenMark};
use tls::config::SpecCertChain;
use tls::flight::Level;

verus! {

/// The two marks count the same packets in each space.
pub open spec fn counts_same(a: TakenMark, b: TakenMark) -> bool {
    a.initial == b.initial && a.handshake == b.handshake && a.one_rtt == b.one_rtt
}

/// What `receive` says of its log and of the connection, from `o` to `c`: `shut`, that the pipeline ended a connection that was
/// open. A packet of the datagram did that, taken or refused, or its reset token, and then the connection is draining. If not,
/// and no packet number was counted, none was taken or refused.
#[verifier::opaque]
pub open spec fn shut_said(a: Seq<TlsCall>, b: Seq<TlsCall>, o: SpecConn, c: SpecConn, shut: bool) -> bool {
    &&& shut ==> o.v_phase_spec() is Open && (!none_taken(a, b) || c.v_phase_spec() is Draining)
    &&& !shut && counts_same(taken_mark_of(o), taken_mark_of(c)) ==> none_taken(a, b)
}

/// No entry of `b` past `a` is a packet, taken or refused.
pub open spec fn none_taken(a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Got) && !(b[i] is Bad)
}

/// No entry of `b` past `a` is a packet taken. Opaque: as goals, bare quantifiers over the log run on.
#[verifier::opaque]
spec fn no_got(a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Got)
}

#[verifier::spinoff_prover]
proof fn lemma_none_later(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>)
    requires
        log_ext(a, b),
        none_taken(a, c),
    ensures
        none_taken(b, c),
{
    reveal(log_ext);
}

#[verifier::spinoff_prover]
proof fn lemma_rx_len(a: SpecConn, b: SpecConn)
    ensures
        rx_pkts(a) == rx_pkts(b) ==> a.rx_log.len() == b.rx_log.len(),
{
    assert(rx_pkts(a).len() == a.rx_log.len());
    assert(rx_pkts(b).len() == b.rx_log.len());
}

#[verifier::spinoff_prover]
proof fn lemma_taken_none(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        none_taken(a, b),
    ensures
        no_got(a, b),
{
    reveal(no_got);
}

/// The two connections have processed the same packet numbers.
#[verifier::opaque]
pub(crate) open spec fn pns_eq(a: SpecConn, b: SpecConn) -> bool {
    forall|k: PacketKind| (#[trigger] b.v_recv(k)).received_pns() == a.v_recv(k).received_pns()
}

/// The CRYPTO streams are the same.
spec fn crx_eq(a: SpecConn, b: SpecConn) -> bool {
    &&& b.crypto.crx_i == a.crypto.crx_i
    &&& b.crypto.crx_h == a.crypto.crx_h
    &&& b.crypto.crx_1 == a.crypto.crx_1
}

// ---- no packet's error is the AEAD limit's ------------------------------------------------------------------------

#[verifier::spinoff_prover]
proof fn lemma_frame_codes(p: quic::rfc_conn::Ends, g: Seq<quic::rfc_conn::RxFr>, log: Seq<SpecOutDatagram>,
    x: quic::rfc_conn::RxFr, c: u64)
    requires
        frame_may(p, g, log, x, c),
    ensures
        c != AEAD_LIMIT_REACHED,
{
}

#[verifier::spinoff_prover]
proof fn lemma_walk_codes(b: Seq<u8>, p: int, k: PacketKind)
    requires
        0 <= p,
    ensures
        rfc_frames(b, p, k) matches Err(e) ==> e != AEAD_LIMIT_REACHED,
    decreases (if p < b.len() { b.len() - p } else { 0 }),
{
    if p < b.len() {
        let c = b.skip(p);
        if let Ok((ty, n)) = quic::frame::rfc_frame_type(c) {
            if let Ok((f, m)) = quic::frame::rfc_frame_body(ty, c.skip(n as int)) {
                lemma_walk_codes(b, p + n + m, k);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_bad_code(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, off: nat, gen: nat, seen: nat,
    code: u64, p: SpecPlain)
    requires
        bad_ok(cfg, tp, a, d, off, gen, seen, code, p),
    ensures
        code != AEAD_LIMIT_REACHED,
{
    hide(quic::api_spec::opened::unprotected_at);
    reveal(bad_ok);
    let key = choose|key: quic::aead::SpecKeyPair| #[trigger] may_take(cfg, tp, a, d, off, gen, seen, p, key) && is_bad(
        removed(a, d, off, seen, p.kind, key), gen, code, p);
    if removed(a, d, off, seen, p.kind, key) == Err::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((code, p)) {
        lemma_unprotect_codes(d, off, p.kind, key, crate::api_spec::qs_acts::largest_got(a.take(seen as int), p.kind), code, p);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unprotect_codes(d: Seq<u8>, off: nat, k: PacketKind, key: quic::aead::SpecKeyPair, lg: Option<u64>, code: u64,
    p: SpecPlain)
    requires
        quic::api_spec::opened::unprotected_at(d, off, k, key, lg) == Err::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((code, p)),
    ensures
        code != AEAD_LIMIT_REACHED,
{
    lemma_payload_codes();
}

#[verifier::spinoff_prover]
proof fn lemma_payload_codes()
    ensures
        forall|pt: Seq<u8>, k: PacketKind| #[trigger] rfc_payload(pt, k) matches Err(e) ==> e != AEAD_LIMIT_REACHED,
{
    assert forall|pt: Seq<u8>, k: PacketKind| #[trigger] rfc_payload(pt, k) matches Err(e) ==> e != AEAD_LIMIT_REACHED by {
        lemma_walk_codes(pt, 0, k);
    }
}

/// Every refused packet of a log whose entries may follow one another has a code of its own.
#[verifier::spinoff_prover]
proof fn lemma_bad_entry(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, i: int)
    requires
        acts_ok(cfg, tp, log),
        0 <= i < log.len(),
        log[i] is Bad,
    ensures
        log[i]->Bad_code != AEAD_LIMIT_REACHED,
{
    reveal(acts_ok);
    assert(may_follow(cfg, tp, log.take(i), log[i]));
    match log[i] {
        TlsCall::Bad { d, off, gen, seen, code, p } => {
            lemma_bad_code(cfg, tp, log.take(i), d, off, gen, seen, code, p);
        },
        _ => {},
    }
}

/// A packet taken had a number that none before it had.
#[verifier::spinoff_prover]
proof fn lemma_got_entry(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, i: int)
    requires
        acts_ok(cfg, tp, log),
        0 <= i < log.len(),
        log[i] is Got,
    ensures
        !was_got(log.take(i), log[i]->Got_p.kind, log[i]->Got_p.pn),
{
    reveal(acts_ok);
    assert(may_follow(cfg, tp, log.take(i), log[i]));
    reveal(got_ok);
    reveal(may_take);
}

/// Nor is a frame's.
#[verifier::spinoff_prover]
proof fn lemma_lawful_code(v: SpecConn, j: int)
    requires
        lawful_at(v, Some(j)),
        v.v_close_spec() is Some,
    ensures
        (v.v_close_spec()->0).1 != AEAD_LIMIT_REACHED,
{
    let (p, l, log) = (quic::rfc_conn::ends_of(v), v.rx_log, v.out_log);
    let (l0, x) = (l.drop_last(), l.last());
    let c = (v.v_close_spec()->0).1;
    let add = quic::rfc_conn::pkt_frames(quic::rfc_conn::pkt_cut(x, j + 1));
    assert(quic::rfc_conn::rx_judged(p, quic::rfc_conn::rx_of(l0), log.take(x.sent as int), add, Some(c)));
    lemma_frame_codes(p, quic::rfc_conn::rx_of(l0) + add.drop_last(), log.take(x.sent as int), add.last(), c);
}

// ---- the packets of a log ------------------------------------------------------------------------------------------

#[verifier::spinoff_prover]
proof fn lemma_got_ext(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
    ensures
        got_pkts(a).len() <= got_pkts(b).len(),
        forall|j: int| 0 <= j < got_pkts(a).len() ==> #[trigger] got_pkts(b)[j] == got_pkts(a)[j],
        (forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Got)) ==> got_pkts(b) == got_pkts(a),
    decreases b.len(),
{
    reveal(log_ext);
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let x = b.drop_last();
        assert(log_ext(a, x)) by {
            assert forall|i: int| 0 <= i < a.len() implies x[i] == #[trigger] a[i] by {
                assert(b[i] == a[i]);
            }
        }
        lemma_got_ext(a, x);
        if forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Got) {
            assert forall|i: int| a.len() <= i < x.len() implies !(#[trigger] x[i] is Got) by {
                assert(x[i] == b[i]);
            }
            assert(!(b[b.len() - 1] is Got));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_got_no(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
        no_got(a, b),
    ensures
        got_pkts(b) == got_pkts(a),
{
    reveal(no_got);
    lemma_got_ext(a, b);
}

#[verifier::spinoff_prover]
proof fn lemma_got_in(log: Seq<TlsCall>, i: int)
    requires
        0 <= i < log.len(),
        log[i] is Got,
    ensures
        exists|j: int| 0 <= j < got_pkts(log).len() && #[trigger] got_pkts(log)[j] == log[i]->Got_p,
    decreases log.len(),
{
    let x = log.drop_last();
    if i == log.len() - 1 {
        let j = got_pkts(x).len() as int;
        assert(got_pkts(log)[j] == log[i]->Got_p);
    } else {
        assert(x[i] == log[i]);
        lemma_got_in(x, i);
        let j = choose|j: int| 0 <= j < got_pkts(x).len() && #[trigger] got_pkts(x)[j] == x[i]->Got_p;
        assert(got_pkts(log)[j] == log[i]->Got_p);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_got_of(log: Seq<TlsCall>, j: int)
    requires
        0 <= j < got_pkts(log).len(),
    ensures
        exists|i: int| 0 <= i < log.len() && got_is(#[trigger] log[i], got_pkts(log)[j].kind, got_pkts(log)[j].pn),
    decreases log.len(),
{
    let x = log.drop_last();
    if j < got_pkts(x).len() {
        assert(got_pkts(log)[j] == got_pkts(x)[j]);
        lemma_got_of(x, j);
        let i = choose|i: int| 0 <= i < x.len() && got_is(#[trigger] x[i], got_pkts(x)[j].kind, got_pkts(x)[j].pn);
        assert(log[i] == x[i]);
    } else {
        assert(got_is(log[log.len() - 1], got_pkts(log)[j].kind, got_pkts(log)[j].pn));
    }
}

/// The records of `a`'s packet numbers are within `b`'s where its packets are among `b`'s.
#[verifier::spinoff_prover]
proof fn lemma_pns_within(a: SpecConn, b: SpecConn, k: PacketKind)
    requires
        pns_tied(a),
        pns_tied(b),
        rx_pkts(a).len() <= rx_pkts(b).len(),
        forall|j: int| 0 <= j < rx_pkts(a).len() ==> #[trigger] rx_pkts(b)[j] == rx_pkts(a)[j],
    ensures
        a.v_recv(k).received_pns().subset_of(b.v_recv(k).received_pns()),
        rx_pkts(a) == rx_pkts(b) ==> a.v_recv(k).received_pns() == b.v_recv(k).received_pns(),
{
    assert(a.v_recv(k).received_pns() == got_pns(a.rx_log, k));
    assert(b.v_recv(k).received_pns() == got_pns(b.rx_log, k));
    assert forall|n: u64| #[trigger] got_pns(a.rx_log, k).contains(n) implies got_pns(b.rx_log, k).contains(n) by {
        lemma_got_pns(a.rx_log, k, n);
        lemma_got_pns(b.rx_log, k, n);
        let j = choose|j: int| 0 <= j < a.rx_log.len() && (#[trigger] a.rx_log[j]).p.kind == k && a.rx_log[j].p.pn == n;
        assert(rx_pkts(a)[j] == a.rx_log[j].p);
        assert(rx_pkts(b)[j] == b.rx_log[j].p);
    }
    if rx_pkts(a) == rx_pkts(b) {
        assert forall|n: u64| #[trigger] got_pns(b.rx_log, k).contains(n) implies got_pns(a.rx_log, k).contains(n) by {
            lemma_got_pns(a.rx_log, k, n);
            lemma_got_pns(b.rx_log, k, n);
            let j = choose|j: int| 0 <= j < b.rx_log.len() && (#[trigger] b.rx_log[j]).p.kind == k && b.rx_log[j].p.pn == n;
            assert(rx_pkts(b)[j] == b.rx_log[j].p);
            assert(rx_pkts(a)[j] == a.rx_log[j].p);
        }
        assert(got_pns(a.rx_log, k) =~= got_pns(b.rx_log, k));
    }
}

/// A mark's count is the size of the record.
#[verifier::spinoff_prover]
proof fn lemma_mark_count(v: SpecConn, k: PacketKind)
    requires
        conn_inv(v),
    ensures
        v.v_recv(k).taken_spec() as nat == v.v_recv(k).received_pns().len(),
{
    lemma_unfold_v_recv(v, k);
    v.v_recv(k).lemma_taken();
}

/// `a`'s packet numbers are the log's where `rx_pkts` is, and `b` has processed them all: with the counts unmoved, the log took
/// no packet.
#[verifier::spinoff_prover]
proof fn lemma_counts(cfg: Seq<SpecCertChain>, tp: Seq<u8>, old: SpecQuicServer, t: SpecQuicServer, new: SpecQuicServer)
    requires
        conn_inv(old.h3s.conn),
        conn_inv(new.h3s.conn),
        rec_tied(old.h3s.conn),
        pns_tied(t.h3s.conn),
        rx_pkts(old.h3s.conn) == got_pkts(old.log),
        rx_pkts(t.h3s.conn) == got_pkts(t.log),
        pns_eq(t.h3s.conn, new.h3s.conn),
        log_ext(old.log, t.log),
        log_ext(t.log, new.log),
        no_got(t.log, new.log),
        acts_ok(cfg, tp, new.log),
    ensures
        mark_stood(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)) ==> no_got(old.log, new.log),
        counts_same(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)) ==> no_got(old.log, new.log),
        no_got(old.log, new.log) ==> pns_eq(old.h3s.conn, new.h3s.conn),
{
    reveal(no_got);
    reveal(pns_eq);
    let (a, c, n) = (old.h3s.conn, t.h3s.conn, new.h3s.conn);
    lemma_tied_of(a);
    lemma_got_ext(old.log, t.log);
    reveal(log_ext);
    let (ma, mn) = (taken_mark_of(a), taken_mark_of(n));
    if ma.initial == mn.initial && ma.handshake == mn.handshake && ma.one_rtt == mn.one_rtt {
        assert forall|i: int| old.log.len() <= i < new.log.len() implies !(#[trigger] new.log[i] is Got) by {
            if new.log[i] is Got {
                assert(i < t.log.len());
                let p = new.log[i]->Got_p;
                let k = p.kind;
                assert(t.log[i] == new.log[i]);
                lemma_got_in(t.log, i);
                let j = choose|j: int| 0 <= j < got_pkts(t.log).len() && #[trigger] got_pkts(t.log)[j] == t.log[i]->Got_p;
                lemma_pns_within(a, c, k);
                assert(c.v_recv(k).received_pns().contains(p.pn)) by {
                    assert(c.v_recv(k).received_pns() == got_pns(c.rx_log, k));
                    lemma_got_pns(c.rx_log, k, p.pn);
                    assert(rx_pkts(c)[j] == c.rx_log[j].p);
                }
                // ... and `old` had not
                assert(!a.v_recv(k).received_pns().contains(p.pn)) by {
                    if a.v_recv(k).received_pns().contains(p.pn) {
                        reveal(rec_tied);
                        assert(rec_of(a.v_recv(k), a.rx_log, a.out_log, k));
                        lemma_got_pns(a.rx_log, k, p.pn);
                        let m = choose|m: int| 0 <= m < a.rx_log.len() && (#[trigger] a.rx_log[m]).p.kind == k && a.rx_log[m].p.pn
                            == p.pn;
                        assert(rx_pkts(a)[m] == a.rx_log[m].p);
                        lemma_got_of(old.log, m);
                        let h = choose|h: int| 0 <= h < old.log.len() && got_is(#[trigger] old.log[h], k, p.pn);
                        lemma_got_entry(cfg, tp, new.log, i);
                        assert(new.log.take(i)[h] == old.log[h]) by {
                            assert(t.log[h] == old.log[h]);
                            assert(new.log[h] == t.log[h]);
                        }
                        reveal(was_got);
                        assert(was_got(new.log.take(i), k, p.pn));
                    }
                }
                lemma_mark_count(a, k);
                lemma_mark_count(n, k);
                assert(n.v_recv(k).received_pns() == c.v_recv(k).received_pns());
                let more = a.v_recv(k).received_pns().insert(p.pn);
                assert(more.subset_of(n.v_recv(k).received_pns()));
                lemma_len_subset(more, n.v_recv(k).received_pns());
                assert(a.v_recv(k).taken_spec() < n.v_recv(k).taken_spec());
                assert(false);
            }
        }
    }
    if forall|i: int| old.log.len() <= i < new.log.len() ==> !(#[trigger] new.log[i] is Got) {
        assert forall|i: int| old.log.len() <= i < t.log.len() implies !(#[trigger] t.log[i] is Got) by {
            assert(new.log[i] == t.log[i]);
        }
        assert(rx_pkts(c) == rx_pkts(a));
        assert forall|k: PacketKind| (#[trigger] n.v_recv(k)).received_pns() == a.v_recv(k).received_pns() by {
            lemma_pns_within(a, c, k);
        }
    }
}

/// The same packet numbers processed are the same counts.
#[verifier::spinoff_prover]
proof fn lemma_pns_counts(a: SpecConn, b: SpecConn)
    requires
        conn_inv(a),
        conn_inv(b),
        pns_eq(a, b),
    ensures
        counts_same(taken_mark_of(a), taken_mark_of(b)),
{
    hide(conn_inv);
    lemma_unmoved(a, b);
    reveal(pns_eq);
    assert forall|k: PacketKind| (#[trigger] a.v_recv(k)).taken_spec() == b.v_recv(k).taken_spec() by {
        assert(b.v_recv(k).received_pns() == a.v_recv(k).received_pns());
        lemma_mark_count(a, k);
        lemma_mark_count(b, k);
    }
}

/// With the packet numbers processed unmoved, only the phase and the close can move the mark.
#[verifier::spinoff_prover]
proof fn lemma_unmoved(a: SpecConn, b: SpecConn)
    requires
        conn_inv(a),
        conn_inv(b),
        pns_eq(a, b),
    ensures
        mark_stood(taken_mark_of(a), taken_mark_of(b)) <==> ((b.v_phase_spec() is Draining ==> a.v_phase_spec() is Draining) && (
        a.v_phase_spec() is Open && !(b.v_phase_spec() is Open) ==> closed_for_aead(b.v_close_spec()))),
{
    hide(conn_inv);
    reveal(pns_eq);
    assert forall|k: PacketKind| (#[trigger] a.v_recv(k)).taken_spec() == b.v_recv(k).taken_spec() by {
        assert(b.v_recv(k).received_pns() == a.v_recv(k).received_pns());
        lemma_mark_count(a, k);
        lemma_mark_count(b, k);
    }
}

/// A refused packet of the log is why the connection is closed, with a code that is not the AEAD limits' (`unbroken`).
#[verifier::spinoff_prover]
proof fn lemma_bad_not_stood(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: SpecConn, new: SpecQuicServer, i: int)
    requires
        acts_ok(cfg, tp, new.log),
        unbroken(new),
        a.v_phase_spec() is Open,
        0 <= i < new.log.len(),
        new.log[i] is Bad,
    ensures
        !mark_stood(taken_mark_of(a), taken_mark_of(new.h3s.conn)),
{
    lemma_bad_entry(cfg, tp, new.log, i);
    assert(!(new.h3s.conn.v_phase_spec() is Open)) by {
        reveal(clean);
        reveal(none_refused);
    }
    reveal(refused_said);
}

/// A mark that stood: with no packet taken there is none refused either.
#[verifier::spinoff_prover]
proof fn lemma_stood_none_taken(old: SpecQuicServer, new: SpecQuicServer)
    requires
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
        unbroken(new),
        old.h3s.conn.v_phase_spec() is Open,
        mark_stood(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)),
        no_got(old.log, new.log),
    ensures
        none_taken(old.log, new.log),
{
    hide(unbroken);
    hide(mark_stood);
    hide(taken_mark_of);
    reveal(no_got);
    assert forall|i: int| old.log.len() <= i < new.log.len() implies !(#[trigger] new.log[i] is Got) && !(new.log[i] is Bad) by {
        if new.log[i] is Bad {
            lemma_bad_not_stood(new.tls.cfg, new.tls.tp, old.h3s.conn, new, i);
        }
    }
}

// ---- one pass of the pipeline --------------------------------------------------------------------------------------

/// Packets of which none is logged leave the state as it was.
#[verifier::spinoff_prover]
proof fn lemma_none_got(v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>,
    v2: SpecConn, add: Seq<RxPkt>)
    requires
        packets_got(v, path, len, now, sent, first, ps, v2, add),
        add.len() == 0,
    ensures
        v2 == v,
    decreases ps.len(),
{
    reveal(packets_got);
    if ps.len() > 0 {
        let (m, a) = choose|m: SpecConn, a: Seq<RxPkt>| packets_got(v, path, len, now, sent, first, ps.drop_last(), m, a)
            && #[trigger] packet_got(m, path, len, now, sent, first, ps.last(), v2, a, add);
        lemma_none_got(v, path, len, now, sent, first, ps.drop_last(), m, a);
        reveal(packet_runs);
    }
}

/// `b` is `a` and more. Opaque: said of `take`, two such facts feed each other's terms without end.
#[verifier::opaque]
spec fn heads<T>(a: Seq<T>, b: Seq<T>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> b[i] == #[trigger] a[i]
}

#[verifier::spinoff_prover]
proof fn lemma_heads_refl<T>(a: Seq<T>)
    ensures
        heads(a, a),
{
    reveal(heads);
}

#[verifier::spinoff_prover]
proof fn lemma_heads_trans<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires
        heads(a, b),
        heads(b, c),
    ensures
        heads(a, c),
{
    reveal(heads);
    assert forall|i: int| 0 <= i < a.len() implies c[i] == #[trigger] a[i] by {
        assert(b[i] == a[i]);
        assert(c[i] == b[i]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_heads_len<T>(a: Seq<T>, b: Seq<T>)
    requires
        heads(a, b),
    ensures
        a.len() <= b.len(),
{
    reveal(heads);
}

/// A log that only grew, and is as long as before, is as it was.
#[verifier::spinoff_prover]
proof fn lemma_heads_same<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires
        heads(a, b),
        heads(b, c),
        c.len() == a.len(),
    ensures
        b == a,
        c == a,
{
    reveal(heads);
    assert(b =~= a);
    assert(c =~= a) by {
        assert forall|i: int| 0 <= i < a.len() implies c[i] == a[i] by {
            assert(b[i] == a[i]);
        }
    }
}

/// What a pass, or a run of them, from `a` to `b` keeps.
spec fn passed(a: SpecConn, b: SpecConn) -> bool {
    &&& heads(a.rx_log, b.rx_log)
    &&& b.v_phase_spec() is Open ==> a.v_phase_spec() is Open && (b.rx_log == a.rx_log ==> crx_eq(a, b))
    &&& a.v_phase_spec() is Open && b.v_phase_spec() is Closed ==> b.v_close_spec() is None && a.rx_log.len() < b.rx_log.len()
    // a packet refused for a key update takes no number (RFC 9001 §6)
    &&& a.v_phase_spec() is Open && b.rx_log == a.rx_log ==> pns_eq(a, b)
    &&& a.v_phase_spec() is Open && b.v_phase_spec() is Closing && closed_for_update(b.v_close_spec()) ==> pns_tied(b)
}

#[verifier::spinoff_prover]
proof fn lemma_passed_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        passed(a, b),
        passed(b, c),
        b.v_phase_spec() is Open,
    ensures
        passed(a, c),
{
    lemma_heads_trans(a.rx_log, b.rx_log, c.rx_log);
    lemma_heads_len(a.rx_log, b.rx_log);
    reveal(pns_eq);
    if c.rx_log == a.rx_log {
        lemma_heads_same(a.rx_log, b.rx_log, c.rx_log);
    }
}

/// A pass that ended with KEY_UPDATE_ERROR did so at a packet's opening, behind the packets processed: the numbers on
/// record are theirs.
#[verifier::spinoff_prover]
proof fn lemma_pass_tied(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>, first: bool)
    requires
        conn_step_pass(a, b, path, len, ps, e, now, rand, first),
        rec_tied(a),
        recs_plain(a),
        a.v_phase_spec() is Open,
        !(b.v_phase_spec() is Open),
        closed_for_update(b.v_close_spec()),
    ensures
        pns_tied(b),
{
    if ps.len() == 0 {
        lemma_tied_of(a);
        assert(b.rx_log == a.rx_log) by {
            reveal(conn_rx_logged);
        }
        assert(b.v_pns_same(a)) by {
            reveal(quic::conn::conn_frames_judged);
        }
        assert forall|k: PacketKind| (#[trigger] b.v_recv(k)).received_pns() == got_pns(b.rx_log, k) by {
            lemma_unfold_v_pns_same(b, a);
            lemma_unfold_v_recv(a, k);
            lemma_unfold_v_recv(b, k);
            assert(a.v_recv(k).received_pns() == got_pns(a.rx_log, k));
        }
    } else {
        reveal(conn_rx_logged);
        let (v0, n, v, add) = choose|v0: SpecConn, n: int, v: SpecConn, add: Seq<RxPkt>| #[trigger] rx_logged_by(a, b, path, len,
            now, ps, e, v0, n, v, add);
        if n < ps.len() {
            quic::conn::lemma_stops_no_update(v, path, len, ps[0].dcid, ps[n], b);
        }
        quic::api_spec::refusals::lemma_tied_dgram(a, v0, v, b, path, len, quic::rfc_conn::rx_time(a, now), a.out_log.len(),
            ps[0].dcid, ps.take(n), add);
    }
}

/// A pass over a datagram of an open connection.
#[verifier::spinoff_prover]
proof fn lemma_pass(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>, first: bool)
    requires
        conn_step_pass(a, b, path, len, ps, e, now, rand, first),
        rec_tied(a),
        recs_plain(a),
        a.v_phase_spec() is Open,
    ensures
        passed(a, b),
{
    if b.v_phase_spec() is Closing && closed_for_update(b.v_close_spec()) {
        lemma_pass_tied(a, b, path, len, ps, e, now, rand, first);
    }
    assert(a.rx_log.len() <= b.rx_log.len() && b.rx_log.take(a.rx_log.len() as int) == a.rx_log) by {
        reveal(quic::rfc_conn::conn_ends_last);
    }
    assert(heads(a.rx_log, b.rx_log)) by {
        reveal(heads);
        assert forall|i: int| 0 <= i < a.rx_log.len() implies b.rx_log[i] == #[trigger] a.rx_log[i] by {
            assert(b.rx_log.take(a.rx_log.len() as int)[i] == a.rx_log[i]);
        }
    }
    if b.rx_log == a.rx_log {
        crate::resets::lemma_untaken_cids(a, b, path, len, ps, e, now, rand, first);
    }
    if b.v_phase_spec() is Open && b.rx_log == a.rx_log {
        if ps.len() == 0 {
            reveal(quic::conn::conn_frames_judged);
            assert(quic::conn::rxq_of(b) == quic::conn::rxq_of(a));
        } else {
            reveal(conn_rx_logged);
            let (v0, n, v, add) = choose|v0: SpecConn, n: int, v: SpecConn, add: Seq<RxPkt>| #[trigger] rx_logged_by(a, b, path,
                len, now, ps, e, v0, n, v, add);
            assert(add.len() == 0);
            lemma_none_got(v0, path, len, quic::rfc_conn::rx_time(a, now), a.out_log.len(), ps[0].dcid, ps.take(n), v, add);
            if n < ps.len() {
                reveal(packet_stops);
            }
            assert(quic::conn::rxq_of(b) == quic::conn::rxq_of(v));
            assert(quic::conn::rxq_of(v0) == quic::conn::rxq_of(a));
        }
        assert(quic::conn::rxq_of(b) == quic::conn::rxq_of(a));
    }
    if b.v_phase_spec() is Closed {
        lemma_closed_retires(a, b, path, len, now, ps, e);
        assert(ps.len() > 0) by {
            reveal(conn_rx_logged);
        }
        reveal(conn_rx_logged);
        let (v0, n, v, add) = choose|v0: SpecConn, n: int, v: SpecConn, add: Seq<RxPkt>| #[trigger] rx_logged_by(a, b, path, len,
            now, ps, e, v0, n, v, add);
        reveal(packet_stops);
    }
}

/// A pass over a datagram of a connection that had ended processes nothing.
#[verifier::spinoff_prover]
proof fn lemma_pass_ended(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>, first: bool)
    requires
        conn_step_pass(a, b, path, len, ps, e, now, rand, first),
        !(a.v_phase_spec() is Open),
    ensures
        passed(a, b),
        pns_eq(a, b),
        b.rx_log == a.rx_log,
{
    reveal(pns_eq);
    crate::qsg::inv::lemma_kept_elim(b, a);
    lemma_unfold_v_pns_keyed(b, a);
    lemma_unfold_v_pns_same(b, a);
    assert forall|k: PacketKind| (#[trigger] b.v_recv(k)).received_pns() == a.v_recv(k).received_pns() by {
        lemma_unfold_v_recv(a, k);
        lemma_unfold_v_recv(b, k);
    }
    lemma_heads_refl(a.rx_log);
}

// ---- the pipeline --------------------------------------------------------------------------------------------------

#[verifier::spinoff_prover]
proof fn lemma_pipe(o: SpecH3Server, keys: Seq<Option<quic::aead::SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat,
    nn: quic::aead::SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecH3Server, kp1: Option<SpecKeyPhase>,
    f1: nat)
    requires
        h3s_step_receive_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1),
        o.conn.v_phase_spec() is Open ==> rec_tied(o.conn) && recs_plain(o.conn),
    ensures
        passed(o.conn, n.conn),
        !(o.conn.v_phase_spec() is Open) ==> pns_eq(o.conn, n.conn),
{
    reveal(pns_eq);
    let a = o.conn;
    let x = rx_of_kp(a, keys, kp, f, nn, d, now);
    let rx = x.0;
    let w = pass_cx(a, keys, nn, d, path, now, rand);
    let (m, c1) = crate::closing::lemma_pipe_states(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1);
    let len = d.len() as usize;
    if a.v_phase_spec() is Open {
        lemma_pass(a, m, path, len, rx.packets, rx.error, now, rand, true);
        assert(m.v_phase_spec() is Open ==> rec_tied(m) && recs_plain(m)) by {
            reveal(conn_inv);
        }
        let inv = |y: SpecConn| passed(a, y) && (y.v_phase_spec() is Open ==> rec_tied(y) && recs_plain(y));
        assert forall|p: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, q: SpecConn| inv(p) && #[trigger] pass_at(w, p, z, k,
            g, q) implies inv(q) by {
            let r = quic::api_spec::passes::open_next_kp(w, z, k, g);
            lemma_pass(p, q, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
            lemma_passed_trans(a, p, q);
            assert(q.v_phase_spec() is Open ==> rec_tied(q) && recs_plain(q)) by {
                reveal(conn_inv);
            }
        }
        lemma_passes_keep(w, m, rx.end, x.1, x.2, c1, kp1, f1, inv);
    } else {
        lemma_pass_ended(a, m, path, len, rx.packets, rx.error, now, rand, true);
        lemma_passes_ended(w, m, rx.end, x.1, x.2, c1, kp1, f1);
    }
    if rx.reset_tail is Some {
        lemma_candidate(a, c1, n.conn, rx.reset_tail->Some_0, now);
    }
}

/// A reset token at the datagram's end drains, and changes nothing else read here.
#[verifier::spinoff_prover]
proof fn lemma_candidate(a: SpecConn, b: SpecConn, c: SpecConn, t: Seq<u8>, now: u64)
    requires
        conn_step_on_reset_candidate(b, c, t, now),
        passed(a, b),
    ensures
        passed(a, c),
        !(a.v_phase_spec() is Open) && pns_eq(a, b) ==> pns_eq(a, c),
{
    reveal(pns_eq);
    crate::qsg::inv::lemma_kept_elim(c, b);
    assert forall|k: PacketKind| (#[trigger] c.v_recv(k)) == b.v_recv(k) by {
        lemma_unfold_v_recv(b, k);
        lemma_unfold_v_recv(c, k);
    }
    assert(c.rx_log == b.rx_log && c.crypto == b.crypto);
    if c.v_phase_spec() is Closing && closed_for_update(c.v_close_spec()) && a.v_phase_spec() is Open {
        assert(pns_tied(b));
        assert forall|k: PacketKind| (#[trigger] c.v_recv(k)).received_pns() == got_pns(c.rx_log, k) by {
            assert(c.v_recv(k) == b.v_recv(k));
            assert(b.v_recv(k).received_pns() == got_pns(b.rx_log, k));
        }
    }
}

/// The refeed's pipeline, of an open connection; of one that had ended it is nothing.
#[verifier::spinoff_prover]
proof fn lemma_refed_pipe(s: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, b: SpecQuicServer)
    requires
        h3s_step_refeed_kp(s.h3s, s.keys, s.kp, s.failed_lh, qs_nn(s), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        s.h3s.conn.v_phase_spec() is Open ==> rec_tied(s.h3s.conn) && recs_plain(s.h3s.conn),
    ensures
        !(s.h3s.conn.v_phase_spec() is Open) ==> b.h3s.conn == s.h3s.conn,
        s.h3s.conn.v_phase_spec() is Open ==> passed(s.h3s.conn, b.h3s.conn),
{
    hide(rx_of_kp);
    reveal(h3s_step_refeed_kp);
    reveal(pns_eq);
    let (a, c) = (s.h3s.conn, b.h3s.conn);
    if a.v_phase_spec() is Open {
        let rx = rx_of_kp(a, seq![None, None, s.keys[2]], s.kp, s.failed_lh, qs_nn(s), d, now).0;
        let len = quic::api_spec::pipe_step::again_len(a, path, d);
        if conn_step_on_datagram(a, c, path, len, rx.packets, rx.error, now, rand) {
            lemma_pass(a, c, path, len, rx.packets, rx.error, now, rand, true);
        } else {
            assert(c == a);
            lemma_heads_refl(a.rx_log);
        }
    }
}

// ---- receive -------------------------------------------------------------------------------------------------------

/// The steps that are TLS's, the AEAD limit's and h3's: no packet entered, none processed.
#[verifier::opaque]
spec fn stood(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    &&& log_ext(a.log, b.log)
    &&& forall|i: int| a.log.len() <= i < b.log.len() ==> !(#[trigger] b.log[i] is Got) && !(b.log[i] is Bad)
    &&& pns_eq(a.h3s.conn, b.h3s.conn)
    &&& b.h3s.conn.rx_log == a.h3s.conn.rx_log
    &&& b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open
}

#[verifier::spinoff_prover]
proof fn lemma_stood_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer)
    requires
        stood(a, b),
        stood(b, c),
    ensures
        stood(a, c),
{
    reveal(stood);
    reveal(pns_eq);
    crate::api_spec::qs_held::lemma_ext_trans(a.log, b.log, c.log);
    reveal(log_ext);
    assert forall|i: int| a.log.len() <= i < c.log.len() implies !(#[trigger] c.log[i] is Got) && !(c.log[i] is Bad) by {
        if i < b.log.len() {
            assert(c.log[i] == b.log[i]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_stood_conn(a: SpecQuicServer, b: SpecQuicServer)
    requires
        b.log == a.log,
        crate::api_spec::qs_view::v_fed_kept(b.h3s.conn, a.h3s.conn),
    ensures
        stood(a, b),
{
    reveal(stood);
    reveal(pns_eq);
    reveal(log_ext);
    lemma_unfold_v_pns_keyed(b.h3s.conn, a.h3s.conn);
    lemma_unfold_v_pns_same(b.h3s.conn, a.h3s.conn);
    assert forall|k: PacketKind| (#[trigger] b.h3s.conn.v_recv(k)).received_pns() == a.h3s.conn.v_recv(k).received_pns() by {
        lemma_unfold_v_recv(a.h3s.conn, k);
        lemma_unfold_v_recv(b.h3s.conn, k);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_stood_glue(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_kp_glue(a, b),
    ensures
        stood(a, b),
{
    reveal(stood);
    reveal(pns_eq);
    reveal(no_rx);
    lemma_unfold_v_pns_keyed(b.h3s.conn, a.h3s.conn);
    lemma_unfold_v_pns_same(b.h3s.conn, a.h3s.conn);
    assert forall|k: PacketKind| (#[trigger] b.h3s.conn.v_recv(k)).received_pns() == a.h3s.conn.v_recv(k).received_pns() by {
        lemma_unfold_v_recv(a.h3s.conn, k);
        lemma_unfold_v_recv(b.h3s.conn, k);
    }
}

/// From `s`, a state the pipeline left, to `new`: what the steps behind it keep.
spec fn behind(s: SpecQuicServer, new: SpecQuicServer) -> bool {
    &&& stood(s, new)
    &&& crate::resets::drained_by(s.h3s.conn, new.h3s.conn, None)
}

/// An open connection's pipeline ran from `p` to `s`, and ended it: a mark does not stand, and no close is for the AEAD's limits.
#[verifier::spinoff_prover]
proof fn lemma_shut_by_packet(cfg: Seq<SpecCertChain>, tp: Seq<u8>, p: SpecQuicServer, s: SpecQuicServer, new: SpecQuicServer,
    d: Seq<u8>)
    requires
        p.h3s.conn.v_phase_spec() is Open,
        !(s.h3s.conn.v_phase_spec() is Open),
        rx_logged(p, s, d),
        passed(p.h3s.conn, s.h3s.conn),
        behind(s, new),
        acts_ok(cfg, tp, new.log),
    ensures
        !(new.h3s.conn.v_phase_spec() is Open),
        new.h3s.conn.v_phase_spec() is Draining || !closed_for_aead(new.h3s.conn.v_close_spec()),
        new.h3s.conn.v_phase_spec() is Closing ==> !none_taken(p.log, new.log),
        new.h3s.conn.v_phase_spec() is Closed ==> p.h3s.conn.rx_log.len() < new.h3s.conn.rx_log.len(),
{
    reveal(stood);
    let (a, b, n) = (p.h3s.conn, s.h3s.conn, new.h3s.conn);
    if b.v_phase_spec() is Closing {
        reveal(rx_logged);
        let c = (b.v_close_spec()->0).1;
        reveal(closed_told);
        reveal(frame_ended);
        reveal(log_ext);
        assert(c != AEAD_LIMIT_REACHED) by {
            if frame_ended(b) {
                let j = choose|j: int| #[trigger] lawful_at(b, Some(j));
                lemma_lawful_code(b, j);
            } else {
                let i = choose|i: int| p.log.len() <= i < s.log.len() && (#[trigger] s.log[i] matches TlsCall::Bad { code: y, .. }
                    && y == c);
                assert(new.log[i] == s.log[i]);
                lemma_bad_entry(cfg, tp, new.log, i);
            }
        }
        let i = choose|i: int| p.log.len() <= i < s.log.len() && crate::api_spec::qs_taken::closes_for(a.v_out_log(),
            #[trigger] s.log[i], c);
        assert(new.log[i] == s.log[i]);
        assert(new.log[i] is Got || new.log[i] is Bad);
    }
    assert(n.v_phase_spec() is Draining || !closed_for_aead(n.v_close_spec()));
    assert(!(n.v_phase_spec() is Open));
}

/// TLS's refusal of a feed is of CRYPTO bytes that waited unread.
#[verifier::spinoff_prover]
proof fn lemma_feed_unread(s: SpecQuicServer, l: Level, r: SpecRand, max: nat, code: u64)
    requires
        feed_why(s, l, r, max, code),
    ensures
        !quic::api_spec::conn_vocab::v_crypto_drained(s.h3s.conn, crate::glue::level_kind(l)),
{
}

#[verifier::spinoff_prover]
proof fn lemma_crx_same(a: SpecConn, b: SpecConn, k: PacketKind)
    requires
        crx_eq(a, b),
    ensures
        a.v_crypto_base_spec(k) == b.v_crypto_base_spec(k),
        a.v_crypto_contiguous_spec(k) == b.v_crypto_contiguous_spec(k),
        a.v_crypto_end_spec(k) == b.v_crypto_end_spec(k),
{
    lemma_unfold_v_crypto_base_spec(a, k);
    lemma_unfold_v_crypto_base_spec(b, k);
    lemma_unfold_v_crypto_contiguous_spec(a, k);
    lemma_unfold_v_crypto_contiguous_spec(b, k);
    lemma_unfold_v_crypto_end_spec(a, k);
    lemma_unfold_v_crypto_end_spec(b, k);
}

/// A feed of the Initial level that went on leaves the other levels' bytes unread as they were.
#[verifier::spinoff_prover]
proof fn lemma_initial_kept(s: SpecQuicServer, m: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        crate::api_spec::qs_ensures::initial_fed(s, m, now, r, max),
        s.h3s.conn.v_phase_spec() is Open,
        !quic::api_spec::conn_vocab::v_crypto_drained(m.h3s.conn, PacketKind::Handshake),
    ensures
        !quic::api_spec::conn_vocab::v_crypto_drained(s.h3s.conn, PacketKind::Handshake),
{
    let (w, wb) = choose|w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s, m, Level::Initial, now, r, false, max,
        true, w, wb);
    assert(m.h3s.conn.v_phase_spec() is Open);
    assert(quic::api_spec::conn_vocab::v_drained_kept(m.h3s.conn, s.h3s.conn));
}

#[verifier::spinoff_prover]
proof fn lemma_crypto_order(v: SpecConn)
    requires
        conn_inv(v),
    ensures
        forall|k: PacketKind| #[trigger] v.v_crypto_base_spec(k) <= v.v_crypto_contiguous_spec(k),
{
}

/// TLS's refusal is of the superseded Initial level, or of CRYPTO bytes that waited unread.
#[verifier::spinoff_prover]
proof fn lemma_why_unread(s: SpecQuicServer, now: u64, r: SpecRand, max: nat, code: u64)
    requires
        tls_why(s, now, r, max, code),
        s.h3s.conn.v_phase_spec() is Open,
    ensures
        initial_superseded(s) || !quic::api_spec::conn_vocab::v_crypto_drained(s.h3s.conn, crate::glue::level_kind(first_level(
            s, s.v_conn_spec().v_live(PacketKind::OneRtt)))) || !quic::api_spec::conn_vocab::v_crypto_drained(s.h3s.conn,
            PacketKind::Handshake),
{
    hide(qs_ensures_feed);
    hide(crate::api_spec::tls_stop::feed_stop);
    let was = s.v_conn_spec().v_live(PacketKind::OneRtt);
    if initial_superseded(s) {
    } else if feed_why(s, first_level(s, was), r, max, code) {
        lemma_feed_unread(s, first_level(s, was), r, max, code);
    } else {
        let m = choose|m: SpecQuicServer| #[trigger] crate::api_spec::qs_ensures::initial_fed(s, m, now, r, max) && feed_why(m,
            Level::Handshake, r, max, code);
        lemma_feed_unread(m, Level::Handshake, r, max, code);
        lemma_initial_kept(s, m, now, r, max);
    }
}



/// The same log and connection.
#[verifier::spinoff_prover]
proof fn lemma_stood_same(a: SpecQuicServer, b: SpecQuicServer)
    requires
        b.log == a.log,
        b.h3s.conn == a.h3s.conn,
    ensures
        stood(a, b),
{
    reveal(stood);
    reveal(pns_eq);
    reveal(log_ext);
}

/// An open connection that ends is closing: nothing drained it.
spec fn closing_only(a: SpecConn, b: SpecConn) -> bool {
    a.v_phase_spec() is Open && !(b.v_phase_spec() is Open) ==> b.v_phase_spec() is Closing
}

/// What the steps of `receive` behind the pipeline's two runs keep.
#[verifier::spinoff_prover]
proof fn lemma_behind(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        ({
            let refed = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt);
            &&& rx_logged(old, s1, d)
            &&& s1.level == old.level && s1.init_end == old.init_end
            &&& s1.h3s.conn.v_phase_spec() is Open ==> rec_tied(s1.h3s.conn)
            &&& refed && s2.h3s.conn.v_phase_spec() is Open && s2b.h3s.conn.v_phase_spec() is Open ==> rec_tied(s2b.h3s.conn)
            &&& qs_ensures_tls_step(s1, s2, now, r, feed_max(d))
            &&& qs_kp_glue(s1, s2)
            &&& refed ==> exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now,
                r, true, feed_max(d), ok, w, wb)
            &&& !refed ==> s2b == s2 && s3 == s2
            &&& qs_aead_close(s3, s3c, now)
            &&& qs_ensures_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev)
            &&& log_ext(old.log, s1.log)
            &&& log_ext(old.log, new.log)
            &&& !(old.h3s.conn.v_phase_spec() is Open) ==> s1.log == old.log && !(s1.h3s.conn.v_phase_spec() is Open)
            &&& passed(old.h3s.conn, s1.h3s.conn)
            &&& stood(s1, s2)
            &&& s2.h3s.conn.v_phase_spec() is Open ==> s1.h3s.conn.v_phase_spec() is Open
            &&& refed && s2.h3s.conn.v_phase_spec() is Open ==> {
                &&& rx_logged(s2, s2b, d)
                &&& log_ext(s2.log, s2b.log)
                &&& passed(s2.h3s.conn, s2b.h3s.conn)
                &&& stood(s2b, new)
                &&& behind(s2b, new)
            }
            &&& !(refed && s2.h3s.conn.v_phase_spec() is Open) ==> stood(s1, new)
            &&& crate::resets::drained_by(s1.h3s.conn, new.h3s.conn, crate::resets::tail_of(d))
            &&& refed && s2.h3s.conn.v_phase_spec() is Open ==> crate::resets::drained_by(s2b.h3s.conn, new.h3s.conn, None)
            &&& behind(s1, new) || s1.h3s.conn.v_phase_spec() is Open
            &&& !(old.h3s.conn.v_phase_spec() is Open) ==> new.h3s.conn.rx_log == old.h3s.conn.rx_log && pns_eq(old.h3s.conn,
                s1.h3s.conn)
            &&& s1.h3s.conn.v_phase_spec() is Open && (refed && s2.h3s.conn.v_phase_spec() is Open ==> s2b.h3s.conn.v_phase_spec()
                is Open) ==> closing_only(s1.h3s.conn, new.h3s.conn)
        }),
{
    reveal(stood);
    let refed = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt);
    let max = feed_max(d);
    assert(old.h3s.conn.v_phase_spec() is Open ==> rec_tied(old.h3s.conn) && recs_plain(old.h3s.conn)) by {
        reveal(rx_logged);
        reveal(recs_told);
    }
    lemma_pipe(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh);
    assert(log_ext(old.log, s1.log) && (!(old.h3s.conn.v_phase_spec() is Open) ==> s1.log == old.log)) by {
        reveal(rx_logged);
        reveal(rx_ext);
    }
    lemma_stood_glue(s1, s2);
    // behind the refeed: the AEAD limit's close and `settle`
    crate::qsg::kp::lemma_aead_close_kept(s3, s3c, now);
    assert(s3c.log == s3.log);
    lemma_stood_conn(s3, s3c);
    lemma_stood_glue(s3c, new);
    lemma_stood_trans(s3, s3c, new);
    crate::resets::lemma_drained_aead(s3, s3c, now);
    crate::resets::lemma_drained_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    crate::resets::lemma_drained_trans(s3.h3s.conn, s3c.h3s.conn, new.h3s.conn, None);
    // TLS's step, and all behind it
    crate::resets::lemma_receive_rest(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    crate::resets::lemma_drained_pass(old, d, path, now, r.conn, s1);
    crate::resets::lemma_drained_more(s1.h3s.conn, new.h3s.conn, crate::resets::tail_of(d));
    crate::resets::lemma_drained_trans(old.h3s.conn, s1.h3s.conn, new.h3s.conn, crate::resets::tail_of(d));
    if refed {
        assert(s2.h3s.conn.v_phase_spec() is Open ==> rec_tied(s2.h3s.conn) && recs_plain(s2.h3s.conn)) by {
            reveal(rx_logged);
            reveal(recs_told);
        }
        lemma_refed_pipe(s2, d, path, now, r.refeed, s2b);
        lemma_stood_glue(s2b, s3);
        lemma_stood_trans(s2b, s3, new);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now,
            r, true, max, ok, w, wb);
        crate::resets::lemma_drained_not(s2b.h3s.conn, s3.h3s.conn);
        crate::resets::lemma_drained_trans(s2b.h3s.conn, s3.h3s.conn, new.h3s.conn, None);
        lemma_rx_grew(s2, s2b, d);
        if !(s2.h3s.conn.v_phase_spec() is Open) {
            assert(s2b.log == s2.log) by {
                reveal(rx_logged);
            }
            lemma_stood_same(s2, s2b);
            lemma_stood_trans(s2, s2b, new);
            lemma_stood_trans(s1, s2, new);
        }
    } else {
        assert(s2b == s2 && s3 == s2);
        lemma_stood_trans(s1, s2, new);
    }
    crate::api_spec::qs_held::lemma_ext_trans(old.log, s1.log, s2.log);
    if refed && s2.h3s.conn.v_phase_spec() is Open {
        crate::api_spec::qs_held::lemma_ext_trans(old.log, s2.log, s2b.log);
        crate::api_spec::qs_held::lemma_ext_trans(old.log, s2b.log, new.log);
    } else {
        crate::api_spec::qs_held::lemma_ext_trans(old.log, s1.log, new.log);
    }
    // TLS's step, the AEAD limit's close and `settle` only close
    assert(closing_only(s1.h3s.conn, s2.h3s.conn));
    assert(closing_only(s3.h3s.conn, s3c.h3s.conn));
    assert(closing_only(s3c.h3s.conn, new.h3s.conn)) by {
        lemma_settle_closing(SpecQuicServer { stash: new.stash, ..s3c }, new, ev);
    }
}

/// `settle` only closes.
#[verifier::spinoff_prover]
proof fn lemma_settle_closing(o: SpecQuicServer, n: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, Seq::empty(), ev),
    ensures
        closing_only(o.h3s.conn, n.h3s.conn),
{
    let m = choose|m: SpecH3Server| #[trigger] quic::api_spec::h3s_compose::h3s_step_pump(o.h3s, m, Seq::empty(), ev)
        && quic::h3_server_api::h3s_start_ok(o.h3s, m) && (n.h3s == m || !(m.conn.v_phase_spec() is Open)
        && quic::api::conn::conn_step_crypto_drop(m.conn, n.h3s.conn) && quic::api_spec::h3s_compose::h3s_conn_only(m, n.h3s));
    crate::resets::lemma_drained_pump(o.h3s, m, Seq::empty(), ev);
}

/// Why a connection that was open closes with no packet: TLS was handed CRYPTO bytes an earlier datagram brought, or found
/// Initial's level superseded, or h3 closed it.
pub open spec fn silent_close(old: SpecQuicServer, new: SpecQuicServer) -> bool {
    &&& old.v_conn_spec().v_phase_spec() is Open
    &&& new.v_conn_spec().v_phase_spec() is Closing
    &&& {
        ||| old.v_crypto_pending_spec()
        ||| !quic::api_spec::conn_vocab::v_crypto_drained(old.v_conn_spec(), PacketKind::Handshake)
        ||| initial_superseded(old)
        ||| new.v_conn_spec().v_close_spec() matches Some((app, _, _)) && app
    }
}

/// Steps that only stand, behind a pipeline that logged and processed nothing.
#[verifier::spinoff_prover]
proof fn lemma_still(old: SpecQuicServer, s1: SpecQuicServer, new: SpecQuicServer)
    requires
        stood(s1, new),
        pns_eq(old.h3s.conn, s1.h3s.conn),
        s1.log == old.log,
        !(s1.h3s.conn.v_phase_spec() is Open),
    ensures
        none_taken(old.log, new.log),
        pns_eq(old.h3s.conn, new.h3s.conn),
        !(new.h3s.conn.v_phase_spec() is Open),
{
    reveal(stood);
    reveal(pns_eq);
}

/// The steps of `receive` on a connection that had ended: nothing is logged and nothing processed.
#[verifier::spinoff_prover]
proof fn lemma_ended_steps(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !(old.h3s.conn.v_phase_spec() is Open),
    ensures
        log_ext(old.log, new.log),
        none_taken(old.log, new.log),
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
        pns_eq(old.h3s.conn, new.h3s.conn),
        !(new.h3s.conn.v_phase_spec() is Open),
{
    hide(receive_mid_kp);
    hide(qs_ensures_tls_step);
    hide(qs_ensures_feed);
    hide(qs_ensures_settle);
    hide(qs_aead_close);
    hide(qs_kp_glue);
    hide(passed);
    lemma_behind(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_still(old, s1, new);
}

/// `lemma_receive_marks` of a connection that had ended: nothing is logged and nothing processed.
#[verifier::spinoff_prover]
proof fn lemma_marks_ended(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        conn_inv(old.h3s.conn),
        conn_inv(new.h3s.conn),
        !(old.h3s.conn.v_phase_spec() is Open),
    ensures
        log_ext(old.log, new.log),
        none_taken(old.log, new.log),
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
        !mark_stood(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)) ==> new.h3s.conn.v_phase_spec() is Draining && !(
        old.h3s.conn.v_phase_spec() is Draining),
{
    hide(conn_inv);
    hide(receive_mid_kp);
    hide(mark_stood);
    hide(taken_mark_of);
    lemma_ended_steps(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_unmoved(old.h3s.conn, new.h3s.conn);
}

/// The log only grew, and `old`'s packets are its packets.
#[verifier::spinoff_prover]
proof fn lemma_behind_log(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        log_ext(old.log, new.log),
        rx_pkts(old.h3s.conn) == got_pkts(old.log),
{
    hide(receive_mid_kp);
    hide(qs_ensures_tls_step);
    hide(qs_ensures_feed);
    hide(qs_ensures_settle);
    hide(qs_aead_close);
    hide(qs_kp_glue);
    hide(passed);
    lemma_behind(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    reveal(rx_logged);
    reveal(recs_told);
}

/// An open connection that ended, but not for the AEAD's limits, moved its mark.
#[verifier::spinoff_prover]
proof fn lemma_shut_mark(a: SpecConn, b: SpecConn)
    requires
        a.v_phase_spec() is Open,
        !(b.v_phase_spec() is Open),
        b.v_phase_spec() is Draining || !closed_for_aead(b.v_close_spec()),
    ensures
        !mark_stood(taken_mark_of(a), taken_mark_of(b)),
{
}

/// A run of the pipeline that ended the connection: the mark does not stand, and a close has a packet's entry.
#[verifier::spinoff_prover]
proof fn lemma_open_shut(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        conn_inv(old.h3s.conn),
        old.h3s.conn.v_phase_spec() is Open,
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
        !(s1.h3s.conn.v_phase_spec() is Open) || !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(
            PacketKind::OneRtt) && s2.h3s.conn.v_phase_spec() is Open && !(s2b.h3s.conn.v_phase_spec() is Open),
    ensures
        !mark_stood(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)),
        !(new.h3s.conn.v_phase_spec() is Open),
        new.h3s.conn.v_phase_spec() is Closing ==> !none_taken(old.log, new.log),
        new.h3s.conn.v_phase_spec() is Closed ==> old.h3s.conn.rx_log.len() < new.h3s.conn.rx_log.len(),
{
    hide(receive_mid_kp);
    hide(conn_inv);
    hide(mark_stood);
    hide(taken_mark_of);
    hide(qs_ensures_tls_step);
    hide(qs_ensures_feed);
    hide(qs_ensures_settle);
    hide(qs_aead_close);
    hide(qs_kp_glue);
    hide(passed);
    lemma_behind(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    if !(s1.h3s.conn.v_phase_spec() is Open) {
        lemma_shut_by_packet(new.tls.cfg, new.tls.tp, old, s1, new, d);
    } else {
        lemma_shut_by_packet(new.tls.cfg, new.tls.tp, s2, s2b, new, d);
        lemma_stood_ext(s1, s2);
        lemma_stood_rx(s1, s2);
        lemma_passed_heads(old.h3s.conn, s1.h3s.conn);
        lemma_heads_len(old.h3s.conn.rx_log, s1.h3s.conn.rx_log);
        crate::api_spec::qs_held::lemma_ext_trans(old.log, s1.log, s2.log);
        if none_taken(old.log, new.log) {
            lemma_none_later(old.log, s2.log, new.log);
        }
    }
    lemma_shut_mark(old.h3s.conn, new.h3s.conn);
}

/// A state the pipeline left last that is closed keeps its close to the end of the call.
#[verifier::spinoff_prover]
proof fn lemma_last_close(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        conn_close_kept(s1.h3s.conn, new.h3s.conn),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
            ==> conn_close_kept(s2b.h3s.conn, new.h3s.conn),
{
    crate::closing::lemma_after_pipe(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    crate::qsg::kp::lemma_aead_close_kept(s3, s3c, now);
    crate::cids::lemma_settle_cids(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
}

/// What a pass from `a` left at `t` has its records of the packets processed: open, or closed for a key update that came
/// too early, a close that stays to `n`.
#[verifier::spinoff_prover]
proof fn lemma_tied_kept(a: SpecConn, t: SpecConn, n: SpecConn)
    requires
        a.v_phase_spec() is Open,
        passed(a, t),
        t.v_phase_spec() is Open ==> rec_tied(t),
        !(t.v_phase_spec() is Open) ==> conn_close_kept(t, n) && n.v_phase_spec() is Closing && closed_for_update(
            n.v_close_spec()),
    ensures
        pns_tied(t),
{
    if t.v_phase_spec() is Open {
        lemma_tied_of(t);
    }
}

/// An open connection that the datagram left Closed processed a packet of it: every other end of this call is a close.
#[verifier::spinoff_prover]
proof fn lemma_open_gone(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        conn_inv(old.h3s.conn),
        old.h3s.conn.v_phase_spec() is Open,
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
    ensures
        new.h3s.conn.v_phase_spec() is Closed ==> old.h3s.conn.rx_log.len() < new.h3s.conn.rx_log.len(),
{
    let refed_open = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
        && s2.h3s.conn.v_phase_spec() is Open;
    if s1.h3s.conn.v_phase_spec() is Open && (refed_open ==> s2b.h3s.conn.v_phase_spec() is Open) {
        lemma_behind(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    } else {
        lemma_open_shut(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    }
}

/// Where neither run ended it: the counts moved if the log took a packet, and are the same records' if it took none.
#[verifier::spinoff_prover]
proof fn lemma_open_counts(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        conn_inv(old.h3s.conn),
        old.h3s.conn.v_phase_spec() is Open,
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
        conn_inv(new.h3s.conn),
        rx_pkts(new.h3s.conn) == got_pkts(new.log),
        // neither run ended it, or it is closed for a key update that came too early
        (s1.h3s.conn.v_phase_spec() is Open && (!old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(
            PacketKind::OneRtt) && s2.h3s.conn.v_phase_spec() is Open ==> s2b.h3s.conn.v_phase_spec() is Open)) || (
        new.h3s.conn.v_phase_spec() is Closing && closed_for_update(new.h3s.conn.v_close_spec())),
    ensures
        mark_stood(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)) ==> no_got(old.log, new.log),
        counts_same(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)) ==> no_got(old.log, new.log),
        no_got(old.log, new.log) ==> pns_eq(old.h3s.conn, new.h3s.conn),
{
    hide(receive_mid_kp);
    hide(conn_inv);
    hide(mark_stood);
    hide(taken_mark_of);
    hide(qs_ensures_tls_step);
    hide(qs_ensures_feed);
    hide(qs_ensures_settle);
    hide(qs_aead_close);
    hide(qs_kp_glue);
    hide(passed);
    let refed_open = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
        && s2.h3s.conn.v_phase_spec() is Open;
    lemma_behind(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    assert(rec_tied(old.h3s.conn) && rx_pkts(old.h3s.conn) == got_pkts(old.log)) by {
        reveal(rx_logged);
        reveal(recs_told);
    }
    // the state the pipeline left last
    let t = if refed_open { s2b } else { s1 };
    lemma_stood_ext(t, new);
    assert(log_ext(old.log, t.log)) by {
        if refed_open {
            lemma_stood_ext(s1, s2);
            crate::api_spec::qs_held::lemma_ext_trans(old.log, s1.log, s2.log);
            crate::api_spec::qs_held::lemma_ext_trans(old.log, s2.log, s2b.log);
        }
    }
    assert(rx_pkts(t.h3s.conn) == got_pkts(t.log)) by {
        reveal(rx_logged);
        reveal(recs_told);
    }
    lemma_stood_nothing(t, new);
    if !(t.h3s.conn.v_phase_spec() is Open) {
        lemma_last_close(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    }
    lemma_tied_kept(if refed_open { s2.h3s.conn } else { old.h3s.conn }, t.h3s.conn, new.h3s.conn);
    lemma_counts(new.tls.cfg, new.tls.tp, old, t, new);
}

/// The pipeline's part of `lemma_marks_open`: what the mark says of the packets taken.
#[verifier::spinoff_prover]
proof fn lemma_open_packets(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        conn_inv(old.h3s.conn),
        old.h3s.conn.v_phase_spec() is Open,
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
        conn_inv(new.h3s.conn),
        rx_pkts(new.h3s.conn) == got_pkts(new.log),
    ensures
        mark_stood(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)) ==> {
            &&& s1.h3s.conn.v_phase_spec() is Open
            &&& !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
                && s2.h3s.conn.v_phase_spec() is Open ==> s2b.h3s.conn.v_phase_spec() is Open
            &&& no_got(old.log, new.log)
        },
        none_taken(old.log, new.log) && !(new.h3s.conn.v_phase_spec() is Draining) ==> {
            &&& s1.h3s.conn.v_phase_spec() is Open
            &&& !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
                && s2.h3s.conn.v_phase_spec() is Open ==> s2b.h3s.conn.v_phase_spec() is Open
            &&& pns_eq(old.h3s.conn, new.h3s.conn)
        },
{
    hide(receive_mid_kp);
    hide(conn_inv);
    hide(mark_stood);
    hide(taken_mark_of);
    let refed_open = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
        && s2.h3s.conn.v_phase_spec() is Open;
    if !(s1.h3s.conn.v_phase_spec() is Open) || refed_open && !(s2b.h3s.conn.v_phase_spec() is Open) {
        lemma_open_shut(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        if none_taken(old.log, new.log) {
            lemma_behind_log(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
            lemma_taken_none(old.log, new.log);
            lemma_got_no(old.log, new.log);
            lemma_rx_len(old.h3s.conn, new.h3s.conn);
        }
    } else {
        lemma_open_counts(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        if none_taken(old.log, new.log) {
            lemma_taken_none(old.log, new.log);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_closing(a: SpecConn, b: SpecConn)
    requires
        closing_only(a, b),
        a.v_phase_spec() is Open,
        !(b.v_phase_spec() is Open),
    ensures
        b.v_phase_spec() is Closing,
{
}

#[verifier::spinoff_prover]
proof fn lemma_mk_silent(old: SpecQuicServer, new: SpecQuicServer)
    requires
        old.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Closing,
        old.v_crypto_pending_spec() || !quic::api_spec::conn_vocab::v_crypto_drained(old.h3s.conn, PacketKind::Handshake)
            || initial_superseded(old) || (new.h3s.conn.v_close_spec() matches Some((app, _, _)) && app),
    ensures
        silent_close(old, new),
{
}

/// What TLS's step, the refeed, the AEAD limit's close and `settle` are called on, and what they keep.
#[verifier::spinoff_prover]
proof fn lemma_steps(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        s1.level == old.level,
        s1.init_end == old.init_end,
        passed(old.h3s.conn, s1.h3s.conn),
        qs_ensures_tls_step(s1, s2, now, r, feed_max(d)),
        s2.h3s.conn.v_phase_spec() is Open ==> s1.h3s.conn.v_phase_spec() is Open,
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
            && s2.h3s.conn.v_phase_spec() is Open ==> {
            &&& passed(s2.h3s.conn, s2b.h3s.conn)
            &&& s2.h3s.conn.rx_log == s1.h3s.conn.rx_log
            &&& s2b.h3s.conn.rx_log == new.h3s.conn.rx_log
        },
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
            ==> exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true,
            feed_max(d), ok, w, wb),
        !(!old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)) ==> s3 == s2,
        qs_aead_close(s3, s3c, now),
        qs_ensures_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev),
        s1.h3s.conn.v_phase_spec() is Open && (!old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(
            PacketKind::OneRtt) && s2.h3s.conn.v_phase_spec() is Open ==> s2b.h3s.conn.v_phase_spec() is Open) ==> closing_only(
            s1.h3s.conn, new.h3s.conn),
{
    hide(receive_mid_kp);
    hide(qs_ensures_tls_step);
    hide(qs_ensures_feed);
    hide(qs_ensures_settle);
    hide(qs_aead_close);
    hide(qs_kp_glue);
    hide(passed);
    lemma_behind(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
        && s2.h3s.conn.v_phase_spec() is Open {
        lemma_stood_rx(s1, s2);
        lemma_stood_rx(s2b, new);
    }
}

/// A mark that moved with nothing logged: TLS's close or h3's (`silent_close`).
#[verifier::spinoff_prover]
proof fn lemma_marks_silent(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        conn_inv(old.h3s.conn),
        conn_inv(new.h3s.conn),
        old.h3s.conn.v_phase_spec() is Open,
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
        rx_pkts(new.h3s.conn) == got_pkts(new.log),
        none_taken(old.log, new.log),
        !mark_stood(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)),
        !(new.h3s.conn.v_phase_spec() is Draining),
    ensures
        silent_close(old, new),
{
    hide(passed);
    hide(mark_stood);
    hide(taken_mark_of);
    hide(receive_mid_kp);
    hide(conn_inv);
    hide(qs_ensures_tls_step);
    hide(qs_ensures_feed);
    hide(qs_ensures_settle);
    hide(qs_aead_close);
    hide(qs_kp_glue);
    let (a, n) = (old.h3s.conn, new.h3s.conn);
    lemma_open_packets(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_behind_log(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_taken_none(old.log, new.log);
    lemma_got_no(old.log, new.log);
    lemma_rx_len(a, n);
    lemma_open_log(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_steps(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_unmoved(a, n);
    lemma_passed_crx(a, s1.h3s.conn);
    lemma_closing(s1.h3s.conn, n);
    let max = feed_max(d);
    if !(s2.h3s.conn.v_phase_spec() is Open) {
        lemma_tls_closing(s1, s2, now, r, max);
        let code = crate::closing_why::lemma_tls_why(s1, s2, now, r, max);
        lemma_why_unread(s1, now, r, max, code);
        lemma_tls_unread(old, s1);
    } else if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
        && !(s3.h3s.conn.v_phase_spec() is Open) {
        lemma_passed_crx(s2.h3s.conn, s2b.h3s.conn);
        lemma_silent_refed(s2b, s3, now, r, max);
        lemma_tls_fed_kept(s1, s2, now, r, max);
        lemma_unread_before(a, s1.h3s.conn, s2.h3s.conn, s2b.h3s.conn, PacketKind::OneRtt);
        lemma_pending_1rtt(old);
    } else {
        lemma_silent_settle(s3, s3c, new, now, ev);
    }
    lemma_mk_silent(old, new);
}

/// `lemma_receive_marks` of an open connection.
#[verifier::spinoff_prover]
proof fn lemma_marks_open(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        conn_inv(old.h3s.conn),
        conn_inv(new.h3s.conn),
        old.h3s.conn.v_phase_spec() is Open,
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
        rx_pkts(new.h3s.conn) == got_pkts(new.log),
        unbroken(new),
    ensures
        log_ext(old.log, new.log),
        mark_stood(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)) ==> none_taken(old.log, new.log),
        none_taken(old.log, new.log) ==> new.h3s.conn.rx_log == old.h3s.conn.rx_log,
        none_taken(old.log, new.log) && !(new.h3s.conn.v_phase_spec() is Draining) ==> counts_same(taken_mark_of(old.h3s.conn),
            taken_mark_of(new.h3s.conn)),
        !mark_stood(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)) && none_taken(old.log, new.log) && !(
        new.h3s.conn.v_phase_spec() is Draining) ==> silent_close(old, new),
        new.h3s.conn.v_phase_spec() is Closing && closed_for_update(new.h3s.conn.v_close_spec()) && counts_same(taken_mark_of(
            old.h3s.conn), taken_mark_of(new.h3s.conn)) ==> forall|i: int| old.log.len() <= i < new.log.len() ==> !(
        #[trigger] new.log[i] is Got),
{
    hide(unbroken);
    hide(passed);
    hide(mark_stood);
    hide(taken_mark_of);
    hide(receive_mid_kp);
    hide(conn_inv);
    hide(qs_ensures_tls_step);
    hide(qs_ensures_feed);
    hide(qs_ensures_settle);
    hide(qs_aead_close);
    hide(qs_kp_glue);
    hide(rx_of_kp);
    if new.h3s.conn.v_phase_spec() is Closing && closed_for_update(new.h3s.conn.v_close_spec()) {
        lemma_open_counts(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        if counts_same(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)) {
            reveal(no_got);
        }
    }
    let (cfg, tp) = (new.tls.cfg, new.tls.tp);
    let (a, n) = (old.h3s.conn, new.h3s.conn);
    let (ma, mn) = (taken_mark_of(a), taken_mark_of(n));
    let refed_open = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
        && s2.h3s.conn.v_phase_spec() is Open;
    lemma_behind(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_open_packets(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    if mark_stood(ma, mn) {
        lemma_stood_none_taken(old, new);
    }
    // the log
    if none_taken(old.log, new.log) {
        lemma_behind_log(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        lemma_taken_none(old.log, new.log);
        lemma_got_no(old.log, new.log);
        lemma_rx_len(a, n);
        lemma_open_log(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    }
    if none_taken(old.log, new.log) && !(n.v_phase_spec() is Draining) {
        lemma_pns_counts(a, n);
    }
    // a mark that did not stand, and nothing entered
    if !mark_stood(ma, mn) && none_taken(old.log, new.log) && !(n.v_phase_spec() is Draining) {
        lemma_marks_silent(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_stood_nothing(a: SpecQuicServer, b: SpecQuicServer)
    requires
        stood(a, b),
    ensures
        pns_eq(a.h3s.conn, b.h3s.conn),
        no_got(a.log, b.log),
{
    reveal(no_got);
    reveal(stood);
}

#[verifier::spinoff_prover]
proof fn lemma_stood_ext(a: SpecQuicServer, b: SpecQuicServer)
    requires
        stood(a, b),
    ensures
        log_ext(a.log, b.log),
{
    reveal(stood);
}

#[verifier::spinoff_prover]
proof fn lemma_stood_rx(a: SpecQuicServer, b: SpecQuicServer)
    requires
        stood(a, b),
    ensures
        b.h3s.conn.rx_log == a.h3s.conn.rx_log,
{
    reveal(stood);
}

/// The connection's packets head one another through the steps: an `old` with as many as `new` has all of `new`'s.
#[verifier::spinoff_prover]
proof fn lemma_open_log(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        old.h3s.conn.rx_log.len() == new.h3s.conn.rx_log.len(),
    ensures
        s1.h3s.conn.rx_log == old.h3s.conn.rx_log,
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
{
    hide(receive_mid_kp);
    hide(qs_ensures_tls_step);
    hide(qs_ensures_feed);
    hide(qs_ensures_settle);
    hide(qs_aead_close);
    hide(qs_kp_glue);
    hide(passed);
    let refed = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
        && s2.h3s.conn.v_phase_spec() is Open;
    lemma_behind(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_passed_heads(old.h3s.conn, s1.h3s.conn);
    let x = s1.h3s.conn.rx_log;
    if refed {
        lemma_stood_rx(s1, s2);
        lemma_stood_rx(s2b, new);
        lemma_passed_heads(s2.h3s.conn, s2b.h3s.conn);
    } else {
        lemma_stood_rx(s1, new);
        lemma_heads_refl(x);
    }
    lemma_heads_same(old.h3s.conn.rx_log, x, new.h3s.conn.rx_log);
}

#[verifier::spinoff_prover]
proof fn lemma_passed_heads(a: SpecConn, b: SpecConn)
    requires
        passed(a, b),
    ensures
        heads(a.rx_log, b.rx_log),
{
}

#[verifier::spinoff_prover]
proof fn lemma_passed_crx(a: SpecConn, b: SpecConn)
    requires
        passed(a, b),
        b.v_phase_spec() is Open,
        b.rx_log == a.rx_log,
    ensures
        crx_eq(a, b),
{
}

/// The same of the state before the datagram, whose CRYPTO streams TLS's step found.
#[verifier::spinoff_prover]
proof fn lemma_tls_unread(old: SpecQuicServer, s: SpecQuicServer)
    requires
        conn_inv(old.h3s.conn),
        crx_eq(old.h3s.conn, s.h3s.conn),
        s.level == old.level,
        s.init_end == old.init_end,
        initial_superseded(s) || !quic::api_spec::conn_vocab::v_crypto_drained(s.h3s.conn, crate::glue::level_kind(first_level(
            s, s.v_conn_spec().v_live(PacketKind::OneRtt)))) || !quic::api_spec::conn_vocab::v_crypto_drained(s.h3s.conn,
            PacketKind::Handshake),
    ensures
        old.v_crypto_pending_spec() || !quic::api_spec::conn_vocab::v_crypto_drained(old.h3s.conn, PacketKind::Handshake)
            || initial_superseded(old),
{
    hide(conn_inv);
    let (a, b) = (old.h3s.conn, s.h3s.conn);
    let was = s.v_conn_spec().v_live(PacketKind::OneRtt);
    lemma_crypto_order(a);
    lemma_crx_same(a, b, PacketKind::Initial);
    lemma_crx_same(a, b, PacketKind::Handshake);
    lemma_crx_same(a, b, crate::glue::level_kind(first_level(s, was)));
}


/// TLS's step only closes.
#[verifier::spinoff_prover]
proof fn lemma_tls_closing(s1: SpecQuicServer, s2: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        qs_ensures_tls_step(s1, s2, now, r, max),
        s1.h3s.conn.v_phase_spec() is Open,
        !(s2.h3s.conn.v_phase_spec() is Open),
    ensures
        s2.h3s.conn.v_phase_spec() is Closing,
{
}

/// TLS's step reads bytes, and brings none.
#[verifier::spinoff_prover]
proof fn lemma_tls_fed_kept(s1: SpecQuicServer, s2: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        qs_ensures_tls_step(s1, s2, now, r, max),
        s2.h3s.conn.v_phase_spec() is Open,
    ensures
        quic::api_spec::conn_vocab::v_drained_kept(s2.h3s.conn, s1.h3s.conn),
{
}


/// A feed only closes.
#[verifier::spinoff_prover]
proof fn lemma_feed_closing(o: SpecQuicServer, n: SpecQuicServer, l: Level, now: u64, r: SpecRand, was: bool, max: nat, ok: bool,
    w: SpecQuicServer, wb: Seq<u8>)
    requires
        qs_ensures_feed(o, n, l, now, r, was, max, ok, w, wb),
        o.h3s.conn.v_phase_spec() is Open,
        !(n.h3s.conn.v_phase_spec() is Open),
    ensures
        n.h3s.conn.v_phase_spec() is Closing,
{
}

/// The refeed's feed closed the connection: 1-RTT CRYPTO bytes waited unread when it began.
#[verifier::spinoff_prover]
proof fn lemma_silent_refed(s2b: SpecQuicServer, s3: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, max, ok, w,
            wb),
        s2b.h3s.conn.v_phase_spec() is Open,
        !(s3.h3s.conn.v_phase_spec() is Open),
    ensures
        !quic::api_spec::conn_vocab::v_crypto_drained(s2b.h3s.conn, PacketKind::OneRtt),
{
    hide(qs_ensures_feed);
    hide(crate::api_spec::tls_stop::feed_stop);
    let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now, r,
        true, max, ok, w, wb);
    lemma_feed_closing(s2b, s3, Level::OneRtt, now, r, true, max, ok, w, wb);
    lemma_feed_closed_unread(s2b, s3, now, r, max, ok, w, wb);
}

#[verifier::spinoff_prover]
proof fn lemma_feed_closed_unread(s2b: SpecQuicServer, s3: SpecQuicServer, now: u64, r: SpecRand, max: nat, ok: bool,
    w: SpecQuicServer, wb: Seq<u8>)
    requires
        qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, max, ok, w, wb),
        s2b.h3s.conn.v_phase_spec() is Open,
        s3.h3s.conn.v_phase_spec() is Closing,
    ensures
        !quic::api_spec::conn_vocab::v_crypto_drained(s2b.h3s.conn, PacketKind::OneRtt),
{
    hide(crate::api_spec::tls_stop::feed_stop);
    // a feed of no byte stops nothing
    crate::api_spec::tls_stop::lemma_tls_stop_rejects(s2b, Level::OneRtt, Seq::empty(), r.tls, max, 0);
    assert(!ok);
    assert(crate::api_spec::tls_stop::feed_stop(s2b, Level::OneRtt, max, r.tls) is Some);
    assert(crate::api_spec::tls_stop::feed_len(s2b, Level::OneRtt, max) > 0);
}

/// Bytes unread after the refeed's run waited before the datagram: neither pipeline run brought any, having logged none.
#[verifier::spinoff_prover]
proof fn lemma_unread_before(a: SpecConn, c1: SpecConn, c2: SpecConn, c2b: SpecConn, k: PacketKind)
    requires
        crx_eq(a, c1),
        quic::api_spec::conn_vocab::v_drained_kept(c2, c1),
        crx_eq(c2, c2b),
        !quic::api_spec::conn_vocab::v_crypto_drained(c2b, k),
    ensures
        !quic::api_spec::conn_vocab::v_crypto_drained(a, k),
{
    lemma_crx_same(c2, c2b, k);
    lemma_unfold_v_drained_kept(c2, c1);
    lemma_crx_same(a, c1, k);
    if quic::api_spec::conn_vocab::v_crypto_drained(a, k) {
        assert(quic::api_spec::conn_vocab::v_crypto_drained(c1, k));
        assert(quic::api_spec::conn_vocab::v_crypto_drained(c2, k));
    }
}

/// Unread 1-RTT CRYPTO bytes are pending at every level of TLS's.
#[verifier::spinoff_prover]
proof fn lemma_pending_1rtt(old: SpecQuicServer)
    requires
        conn_inv(old.h3s.conn),
        !quic::api_spec::conn_vocab::v_crypto_drained(old.h3s.conn, PacketKind::OneRtt),
    ensures
        old.v_crypto_pending_spec(),
{
    lemma_crypto_order(old.h3s.conn);
}


/// Behind TLS only the AEAD limit's close and h3's are left.
#[verifier::spinoff_prover]
proof fn lemma_silent_settle(s3: SpecQuicServer, s3c: SpecQuicServer, new: SpecQuicServer, now: u64, ev: Seq<AppEvent>)
    requires
        qs_aead_close(s3, s3c, now),
        qs_ensures_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev),
        s3.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Closing,
        !closed_for_aead(new.h3s.conn.v_close_spec()),
    ensures
        new.h3s.conn.v_close_spec() matches Some((app, _, _)) && app,
{
    assert(s3c.h3s.conn.v_phase_spec() is Open) by {
        if !(s3c.h3s.conn.v_phase_spec() is Open) {
            let code = crate::closing_why::lemma_aead_why(s3, s3c, now);
            crate::resets::lemma_drained_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
        }
    }
    let code = crate::closing_why::lemma_settle_why(SpecQuicServer { stash: new.stash, ..s3c }, new, ev);
}


/// A connection that had ended takes no packet and refuses none.
pub proof fn lemma_receive_ended(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        !(old.v_conn_spec().v_phase_spec() is Open),
    ensures
        none_taken(old.log, new.log),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_ended_steps(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# However, the comparison MUST be performed
//# when the first packet in an incoming datagram either cannot be
//# associated with a connection or cannot be decrypted.
/// A connection's mark that stood over `receive` took and refused no packet; one that did not took or refused one, or began
/// to drain, or closed for a reason no packet of this datagram has (`silent_close`).
#[verifier::spinoff_prover]
pub proof fn lemma_receive_marks(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        qs_inv(old),
        conn_inv(old.v_conn_spec()),
        qs_inv(new),
        conn_inv(new.v_conn_spec()),
    ensures
        crate::api_spec::qs_held::log_ext(old.log, new.log),
        mark_stood(taken_mark_of(old.v_conn_spec()), taken_mark_of(new.v_conn_spec())) ==> none_taken(old.log, new.log)
            && new.v_conn_spec().rx_log == old.v_conn_spec().rx_log,
        !mark_stood(taken_mark_of(old.v_conn_spec()), taken_mark_of(new.v_conn_spec())) ==> !none_taken(old.log, new.log)
            || (new.v_conn_spec().v_phase_spec() is Draining && !(old.v_conn_spec().v_phase_spec() is Draining))
            || silent_close(old, new),
        none_taken(old.log, new.log) && !(new.v_conn_spec().v_phase_spec() is Draining
            && !(old.v_conn_spec().v_phase_spec() is Draining)) ==> counts_same(taken_mark_of(old.v_conn_spec()),
            taken_mark_of(new.v_conn_spec())),
        new.v_conn_spec().v_phase_spec() is Closing && closed_for_update(new.v_conn_spec().v_close_spec()) && counts_same(
            taken_mark_of(old.v_conn_spec()), taken_mark_of(new.v_conn_spec())) ==> forall|i: int| old.log.len() <= i
            < new.log.len() ==> !(#[trigger] new.log[i] is Got),
        old.v_conn_spec().v_phase_spec() is Open && new.v_conn_spec().v_phase_spec() is Closed
            ==> old.v_conn_spec().rx_log.len() < new.v_conn_spec().rx_log.len(),
        // closed for a key update that came too early, it refused a packet for nothing else
        closed_for_update(new.v_conn_spec().v_close_spec()) ==> forall|i: int| old.log.len() <= i < new.log.len() ==> (
        #[trigger] new.log[i] matches TlsCall::Bad { code, .. } ==> code == KEY_UPDATE_ERROR),
{
    if closed_for_update(new.v_conn_spec().v_close_spec()) {
        assert(refused_said(new.h3s.conn, new.log)) by {
            reveal(receive_step);
        }
        assert forall|i: int| old.log.len() <= i < new.log.len() implies (#[trigger] new.log[i] matches TlsCall::Bad { code, .. }
            ==> code == KEY_UPDATE_ERROR) by {
            reveal(refused_said);
        }
    }
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    if old.h3s.conn.v_phase_spec() is Open {
        assert(rx_pkts(new.h3s.conn) == got_pkts(new.log));
        lemma_marks_open(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        lemma_open_gone(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    } else {
        lemma_marks_ended(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    }
}

/// A pass over the datagram from `o` to `s` that ended an open connection: a packet of it was entered, or it drains.
#[verifier::spinoff_prover]
proof fn lemma_pass_shut(o: SpecQuicServer, s: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(o, s, d),
        passed(o.h3s.conn, s.h3s.conn),
        o.h3s.conn.v_phase_spec() is Open,
        !(s.h3s.conn.v_phase_spec() is Open),
    ensures
        !none_taken(o.log, s.log) || s.h3s.conn.v_phase_spec() is Draining,
{
    reveal(rx_logged);
    reveal(recs_told);
    assert(log_ext(o.log, s.log)) by {
        reveal(rx_ext);
    }
    let (a, n) = (o.h3s.conn, s.h3s.conn);
    if none_taken(o.log, s.log) {
        if n.v_phase_spec() is Closing {
            let code = (n.v_close_spec()->0).1;
            assert(reason_in(a.v_out_log(), o.log, s.log, code));
        } else if n.v_phase_spec() is Closed {
            lemma_taken_none(o.log, s.log);
            lemma_got_no(o.log, s.log);
            lemma_rx_len(a, n);
        }
    }
}

/// Entries of a pass from `a` to `b` are those of a log `c` that goes on from `b`.
#[verifier::spinoff_prover]
proof fn lemma_taken_on(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>, from: Seq<TlsCall>)
    requires
        !none_taken(a, b),
        log_ext(b, c),
        from.len() <= a.len(),
    ensures
        !none_taken(from, c),
{
    reveal(log_ext);
    let i = choose|i: int| a.len() <= i < b.len() && ((#[trigger] b[i]) is Got || b[i] is Bad);
    assert(c[i] == b[i]);
}

/// A drained connection does not go on to another phase.
proof fn lemma_stays_drained(a: SpecConn, b: SpecConn, t: Option<Seq<u8>>)
    requires
        crate::resets::drained_by(a, b, t),
        a.v_phase_spec() is Draining,
    ensures
        b.v_phase_spec() is Draining,
{
}

/// No packet is refused past the `k`th entry of `a`'s log, nor of `b`'s, which goes on from it by steps that enter none.
#[verifier::spinoff_prover]
proof fn lemma_unrefused_on(k: int, a: SpecQuicServer, b: SpecQuicServer)
    requires
        0 <= k <= a.log.len(),
        forall|i: int| k <= i < a.log.len() ==> !(#[trigger] a.log[i] is Bad),
        stood(a, b),
    ensures
        forall|i: int| k <= i < b.log.len() ==> !(#[trigger] b.log[i] is Bad),
{
    reveal(stood);
    reveal(log_ext);
    assert forall|i: int| k <= i < b.log.len() implies !(#[trigger] b.log[i] is Bad) by {
        if i < a.log.len() {
            assert(b.log[i] == a.log[i]);
        }
    }
}

/// What the two lemmas below read of `receive`'s steps (`lemma_behind`, apart for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_pipes_behind(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        rx_logged(old, s1, d),
        passed(old.h3s.conn, s1.h3s.conn),
        !(old.h3s.conn.v_phase_spec() is Open) ==> s1.log == old.log,
        stood(s1, s2),
        crate::resets::drained_by(s1.h3s.conn, new.h3s.conn, crate::resets::tail_of(d)),
        (!old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
            && s2.h3s.conn.v_phase_spec() is Open) ==> rx_logged(s2, s2b, d) && passed(s2.h3s.conn, s2b.h3s.conn) && stood(s2b, new)
            && crate::resets::drained_by(s2b.h3s.conn, new.h3s.conn, None),
        !(!old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
            && s2.h3s.conn.v_phase_spec() is Open) ==> stood(s1, new),
{
    hide(receive_mid_kp);
    hide(qs_ensures_tls_step);
    hide(qs_ensures_feed);
    hide(qs_ensures_settle);
    hide(qs_aead_close);
    hide(qs_kp_glue);
    hide(passed);
    lemma_behind(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

/// The logs of `receive`'s passes go on from one another.
#[verifier::spinoff_prover]
proof fn lemma_pipes_logs(old: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, new: SpecQuicServer,
    d: Seq<u8>, refed: bool)
    requires
        rx_logged(old, s1, d),
        stood(s1, s2),
        refed ==> rx_logged(s2, s2b, d) && stood(s2b, new),
        !refed ==> stood(s1, new),
    ensures
        log_ext(old.log, s1.log),
        log_ext(s1.log, new.log),
        refed ==> log_ext(old.log, s2.log) && log_ext(old.log, s2b.log) && log_ext(s2b.log, new.log),
{
    lemma_rx_grew(old, s1, d);
    lemma_stood_len(s1, s2);
    if refed {
        lemma_rx_grew(s2, s2b, d);
        lemma_stood_len(s2b, new);
        crate::api_spec::qs_held::lemma_ext_trans(old.log, s1.log, s2.log);
        crate::api_spec::qs_held::lemma_ext_trans(old.log, s2.log, s2b.log);
        crate::api_spec::qs_held::lemma_ext_trans(s1.log, s2.log, s2b.log);
        crate::api_spec::qs_held::lemma_ext_trans(s1.log, s2b.log, new.log);
    } else {
        lemma_stood_len(s1, new);
    }
}

/// A connection that had ended is not opened by `receive`'s first pass, nor behind it.
#[verifier::spinoff_prover]
proof fn lemma_no_reopen(old: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        passed(old.h3s.conn, s1.h3s.conn),
        stood(s1, s2),
        !(old.h3s.conn.v_phase_spec() is Open),
    ensures
        !(s2.h3s.conn.v_phase_spec() is Open),
{
    reveal(stood);
}

/// `receive`'s `shut_said`, from what its two passes over the datagram did: `shut`, that one of them ended an open
/// connection; behind an open one nothing was refused.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_shut_said(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer,
    shut: bool)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        s1.h3s.conn.v_phase_spec() is Open ==> none_refused(s1.log),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) && s2b.h3s.conn.v_phase_spec() is Open
            ==> none_refused(s2b.log),
        shut == ((old.h3s.conn.v_phase_spec() is Open && !(s1.h3s.conn.v_phase_spec() is Open)) || (!old.v_conn_spec().v_live(PacketKind::OneRtt)
            && s2.v_conn_spec().v_live(PacketKind::OneRtt) && s2.h3s.conn.v_phase_spec() is Open && !(s2b.h3s.conn.v_phase_spec() is Open))),
        conn_inv(old.h3s.conn),
        conn_inv(new.h3s.conn),
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
        rx_pkts(new.h3s.conn) == got_pkts(new.log),
    ensures
        shut_said(old.log, new.log, old.h3s.conn, new.h3s.conn, shut),
{
    hide(conn_inv);
    hide(taken_mark_of);
    hide(receive_mid_kp);
    hide(passed);
    hide(crate::resets::drained_by);
    let refed = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
        && s2.h3s.conn.v_phase_spec() is Open;
    lemma_pipes_behind(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_pipes_logs(old, s1, s2, s2b, new, d, refed);
    reveal(shut_said);
    if !(old.h3s.conn.v_phase_spec() is Open) {
        lemma_no_reopen(old, s1, s2);
    }
    assert(log_ext(old.log, old.log)) by {
        reveal(log_ext);
    }
    if old.h3s.conn.v_phase_spec() is Open && !(s1.h3s.conn.v_phase_spec() is Open) {
        lemma_shut_pass(old.log, old, s1, d, new, crate::resets::tail_of(d));
    } else if refed && !(s2b.h3s.conn.v_phase_spec() is Open) {
        lemma_shut_pass(old.log, s2, s2b, d, new, None);
    }
    if !shut {
        if old.h3s.conn.v_phase_spec() is Open {
            lemma_unshut(old, s1, s2, s2b, new, refed);
            lemma_unshut_counts(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        } else {
            lemma_ended_counts(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        }
    }
}

/// A datagram of which the log takes no packet, and refuses none but for a key update that came too early (KEY_UPDATE_ERROR,
/// RFC 9001 §6): the log took none, or the connection is closed with that code, no packet number was counted, and it is not
/// gone yet.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_no_entry(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        qs_inv(old),
        conn_inv(old.v_conn_spec()),
        qs_inv(new),
        conn_inv(new.v_conn_spec()),
        forall|i: int| old.log.len() <= i < new.log.len() ==> !(#[trigger] new.log[i] is Got) && (new.log[i] matches TlsCall::Bad {
            code, .. } ==> code == KEY_UPDATE_ERROR),
    ensures
        none_taken(old.log, new.log) || (closed_for_update(new.v_conn_spec().v_close_spec()) && counts_same(taken_mark_of(
            old.v_conn_spec()), taken_mark_of(new.v_conn_spec())) && !(new.v_conn_spec().v_phase_spec() is Closed
            && old.v_conn_spec().v_phase_spec() is Open)),
{
    lemma_receive_marks(old, d, path, now, r, new, ev);
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_behind(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    if !(old.h3s.conn.v_phase_spec() is Open) {
        lemma_ended_counts(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        return;
    }
    assert(rx_pkts(old.h3s.conn) == got_pkts(old.log)) by {
        reveal(rx_logged);
        reveal(recs_told);
    }
    assert(rx_pkts(new.h3s.conn) == got_pkts(new.log));
    assert(refused_said(new.h3s.conn, new.log));
    assert(old.v_conn_spec() == old.h3s.conn && new.v_conn_spec() == new.h3s.conn);
    lemma_got_ext(old.log, new.log);
    lemma_rx_len(old.h3s.conn, new.h3s.conn);
    if !none_taken(old.log, new.log) {
        let i = choose|i: int| old.log.len() <= i < new.log.len() && (#[trigger] new.log[i] is Got || new.log[i] is Bad);
        assert(new.log[i] is Bad);
        assert(closed_for_update(new.h3s.conn.v_close_spec())) by {
            reveal(refused_said);
        }
        lemma_receive_uncounted(old, d, path, now, r, new, ev);
    }
}

/// A packet processed is one the log took (RFC 9000 §12.3): behind a `receive` with more packets processed there is such an
/// entry.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_got(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        old.v_conn_spec().rx_log.len() < new.v_conn_spec().rx_log.len() ==> exists|i: int| old.log.len() <= i < new.log.len()
            && #[trigger] new.log[i] is Got,
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_behind(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    assert(old.v_conn_spec() == old.h3s.conn && new.v_conn_spec() == new.h3s.conn);
    if old.h3s.conn.v_phase_spec() is Open && old.h3s.conn.rx_log.len() < new.h3s.conn.rx_log.len() {
        let t = if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
            && s2.h3s.conn.v_phase_spec() is Open { s2b } else { s1 };
        assert(rx_pkts(old.h3s.conn) == got_pkts(old.log) && rx_pkts(t.h3s.conn) == got_pkts(t.log)) by {
            reveal(rx_logged);
            reveal(recs_told);
        }
        lemma_stood_rx(t, new);
        lemma_stood_nothing(t, new);
        lemma_stood_ext(t, new);
        reveal(no_got);
        assert(log_ext(old.log, new.log));
        lemma_got_ext(old.log, new.log);
        lemma_got_ext(t.log, new.log);
        assert(got_pkts(new.log) == got_pkts(t.log));
        lemma_rx_len(old.h3s.conn, new.h3s.conn);
        assert(rx_pkts(new.h3s.conn) == got_pkts(new.log));
        if forall|i: int| old.log.len() <= i < new.log.len() ==> !(#[trigger] new.log[i] is Got) {
            assert(got_pkts(new.log) == got_pkts(old.log));
            assert(false);
        }
    }
}

/// A datagram of which no packet was processed leaves the counts, whatever it did to the connection: one refused for a key update
/// (KEY_UPDATE_ERROR, RFC 9001 §6) takes no number.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_uncounted(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        conn_inv(old.h3s.conn),
        conn_inv(new.h3s.conn),
        new.h3s.conn.rx_log.len() <= old.h3s.conn.rx_log.len(),
    ensures
        counts_same(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)),
{
    hide(conn_inv);
    hide(taken_mark_of);
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let refed = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
        && s2.h3s.conn.v_phase_spec() is Open;
    assert(passed(old.h3s.conn, s1.h3s.conn) && (!(old.h3s.conn.v_phase_spec() is Open) ==> pns_eq(old.h3s.conn, s1.h3s.conn))
        && (refed ==> pns_eq(s1.h3s.conn, s2.h3s.conn) && s2.h3s.conn.rx_log == s1.h3s.conn.rx_log && passed(s2.h3s.conn, s2b.h3s.conn)
        && pns_eq(s2b.h3s.conn, new.h3s.conn) && new.h3s.conn.rx_log == s2b.h3s.conn.rx_log) && (!refed ==> pns_eq(s1.h3s.conn,
        new.h3s.conn) && new.h3s.conn.rx_log == s1.h3s.conn.rx_log)) by {
        lemma_behind(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        reveal(stood);
    }
    lemma_pns_through(old.h3s.conn, s1.h3s.conn, s2.h3s.conn, s2b.h3s.conn, new.h3s.conn, refed);
    lemma_pns_counts(old.h3s.conn, new.h3s.conn);
}

/// ... the packet numbers, from state to state of `receive`: the pipeline's run to `b`, and with `refed` its second from `c` to `e`.
#[verifier::spinoff_prover]
proof fn lemma_pns_through(a: SpecConn, b: SpecConn, c: SpecConn, e: SpecConn, n: SpecConn, refed: bool)
    requires
        passed(a, b),
        !(a.v_phase_spec() is Open) ==> pns_eq(a, b),
        refed ==> pns_eq(b, c) && c.rx_log == b.rx_log && c.v_phase_spec() is Open && passed(c, e) && pns_eq(e, n) && n.rx_log
            == e.rx_log,
        !refed ==> pns_eq(b, n) && n.rx_log == b.rx_log,
        n.rx_log.len() <= a.rx_log.len(),
    ensures
        pns_eq(a, n),
{
    reveal(passed);
    reveal(pns_eq);
    lemma_heads_len(a.rx_log, b.rx_log);
    if refed {
        lemma_heads_len(c.rx_log, e.rx_log);
        lemma_heads_same(a.rx_log, b.rx_log, e.rx_log);
    } else {
        lemma_heads_refl(b.rx_log);
        lemma_heads_same(a.rx_log, b.rx_log, b.rx_log);
    }
}

/// A connection that had ended takes no packet.
#[verifier::spinoff_prover]
proof fn lemma_ended_counts(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        conn_inv(old.h3s.conn),
        conn_inv(new.h3s.conn),
        !(old.h3s.conn.v_phase_spec() is Open),
    ensures
        none_taken(old.log, new.log),
{
    hide(receive_mid_kp);
    hide(conn_inv);
    lemma_marks_ended(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

/// With no packet taken and none refused, the log took none.
#[verifier::spinoff_prover]
proof fn lemma_no_got_none(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        no_got(a, b),
        forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Bad),
    ensures
        none_taken(a, b),
{
    reveal(no_got);
}

/// Where both runs left an open connection open and counted no packet, the log took none.
#[verifier::spinoff_prover]
proof fn lemma_unshut_counts(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        conn_inv(old.h3s.conn),
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
        conn_inv(new.h3s.conn),
        rx_pkts(new.h3s.conn) == got_pkts(new.log),
        old.h3s.conn.v_phase_spec() is Open,
        s1.h3s.conn.v_phase_spec() is Open,
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
            && s2.h3s.conn.v_phase_spec() is Open ==> s2b.h3s.conn.v_phase_spec() is Open,
        forall|i: int| old.log.len() <= i < new.log.len() ==> !(#[trigger] new.log[i] is Bad),
    ensures
        counts_same(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)) ==> none_taken(old.log, new.log),
{
    hide(receive_mid_kp);
    hide(conn_inv);
    hide(taken_mark_of);
    hide(mark_stood);
    lemma_open_counts(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    if counts_same(taken_mark_of(old.h3s.conn), taken_mark_of(new.h3s.conn)) {
        lemma_no_got_none(old.log, new.log);
    }
}

/// A pass from `o` to `s` that ended an open connection says so of the whole log, from `from` to `new`'s.
#[verifier::spinoff_prover]
proof fn lemma_shut_pass(from: Seq<TlsCall>, o: SpecQuicServer, s: SpecQuicServer, d: Seq<u8>, new: SpecQuicServer, t: Option<Seq<u8>>)
    requires
        rx_logged(o, s, d),
        passed(o.h3s.conn, s.h3s.conn),
        o.h3s.conn.v_phase_spec() is Open,
        !(s.h3s.conn.v_phase_spec() is Open),
        log_ext(from, o.log),
        log_ext(s.log, new.log),
        crate::resets::drained_by(s.h3s.conn, new.h3s.conn, t),
    ensures
        !none_taken(from, new.log) || new.h3s.conn.v_phase_spec() is Draining,
{
    hide(passed);
    hide(crate::resets::drained_by);
    lemma_pass_shut(o, s, d);
    lemma_ext_len(from, o.log);
    if !none_taken(o.log, s.log) {
        lemma_taken_on(o.log, s.log, new.log, from);
    } else {
        lemma_stays_drained(s.h3s.conn, new.h3s.conn, t);
    }
}

/// Passes that left an open connection open refused nothing, and the steps behind them enter nothing.
#[verifier::spinoff_prover]
proof fn lemma_unshut(old: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, new: SpecQuicServer, refed: bool)
    requires
        old.h3s.conn.v_phase_spec() is Open ==> s1.h3s.conn.v_phase_spec() is Open && none_refused(s1.log),
        !(old.h3s.conn.v_phase_spec() is Open) ==> s1.log == old.log,
        log_ext(old.log, s1.log),
        refed ==> stood(s2b, new) && none_refused(s2b.log) && log_ext(old.log, s2b.log),
        !refed ==> stood(s1, new),
    ensures
        forall|i: int| old.log.len() <= i < new.log.len() ==> !(#[trigger] new.log[i] is Bad),
{
    let k = old.log.len() as int;
    lemma_ext_len(old.log, s1.log);
    if refed {
        lemma_ext_len(old.log, s2b.log);
        assert forall|i: int| k <= i < s2b.log.len() implies !(#[trigger] s2b.log[i] is Bad) by {
            reveal(none_refused);
        }
        lemma_unrefused_on(k, s2b, new);
    } else {
        assert forall|i: int| k <= i < s1.log.len() implies !(#[trigger] s1.log[i] is Bad) by {
            reveal(none_refused);
        }
        lemma_unrefused_on(k, s1, new);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_rx_grew(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(o, n, d),
    ensures
        log_ext(o.log, n.log),
{
    reveal(rx_logged);
    reveal(rx_ext);
}

#[verifier::spinoff_prover]
proof fn lemma_ext_len(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
    ensures
        a.len() <= b.len(),
{
    reveal(log_ext);
}

/// Steps that enter no packet: the log goes on, by entries that are none.
#[verifier::spinoff_prover]
proof fn lemma_stood_len(a: SpecQuicServer, b: SpecQuicServer)
    requires
        stood(a, b),
    ensures
        log_ext(a.log, b.log),
{
    reveal(stood);
}

} // verus!
