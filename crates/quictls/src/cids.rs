//! N9 (SCT-R10): the CIDs a `QuicServerApi` call issues come from its random input (quinn's `new_cid`: each CID a
//! fresh random draw). The connection's relations carry `conn_cids_by` (quic::conn::cid_log); the glue's relations
//! carry it through TLS's step, the feed, the backlog pump and `retire`. `lemma_issues` states it in the shell's
//! form (`QsNeeds::lemma_issues`, shell units_g/needs.rs): its spec fns are the shell's, by the same text.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::conn::conn_step_crypto_drop;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_step::{conn_step_on_reset_candidate, conn_step_on_timeout};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::h3_server_api::h3s_start_ok;
use h3::message::SpecResponse;
use quic::aead::SpecKeyPair;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_vocab::unfold::{
    lemma_unfold_v_crypto_kept, lemma_unfold_v_crypto_kept_bg, lemma_unfold_v_crypto_kept_g, lemma_unfold_v_hs_dl_spec,
    lemma_unfold_v_live, lemma_unfold_v_pns_same, lemma_unfold_v_written_same, lemma_unfold_v_phase_spec, lemma_unfold_v_timed_out,
    lemma_unfold_v_out_log, lemma_unfold_v_tls_out, lemma_unfold_v_updates_spec,
};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p10a::hs_deadline;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::pipe_step::{accept_datagram_step, pipe_mid};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quic::api_spec::pipe_step::{accept_counted, accept_cx, accept_mid, pass_cx};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::accept_failed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{lemma_passes_keep, open_next_kp, pass_at, passes, PassCx};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_pass;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use crate::api_spec::qs_kp::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d::SpecKeyPhase;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::{
    adds_of, cids_kept, cids_same, conn_cids_by, conn_cids_ran, conn_close_kept, conn_issued_by, conn_rx_ended, conn_tail_ended, first_same, lemma_adds_at,
    lemma_adds_exists,
    lemma_adds_in, lemma_cids_by_log, lemma_cids_by_mono, lemma_cids_by_reset, lemma_cids_by_trans, lemma_cids_ran_trans,
    lemma_poll_reset, lemma_reset_routed, rand_cids, reset_inv, reset_kept, tokens_kept, v_cids_inv,
};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::{lemma_fold_tokens, lemma_fresh_intro, lemma_routed_ours, log_fresh, log_grown, peer_tp_stands, route_fold, route_valid};
use quic::datagram::PathId;
use quic::h3_server_api::SendError;
use quic::payload::PacketKind;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::header::{rfc_long_header, LongType, SpecHeader};
use quic::route::CidUpdate;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::tp::{rfc_transport_params, SpecTp};
use quic::tp::TransportParams;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::lemma_logged_between;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_on_datagram;
#[cfg(verus_keep_ghost)]
use quic::api_spec::crypto_log::{dgram_crypto, lemma_log_push, log_crypto};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;

#[cfg(verus_keep_ghost)]
use quic::cid::tokens_of_key;
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_reset_token;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{lemma_pass_moved, lemma_passes_moved};

verus! {

/// The connection's CID update log (the shell's `qlog`).
pub open spec fn qlog(v: SpecQuicServer) -> Seq<CidUpdate> {
    v.v_conn_spec().v_updates_spec()
}

pub open spec fn no_adds(l: Seq<CidUpdate>) -> bool {
    forall|i: int| 0 <= i < l.len() ==> !((#[trigger] l[i]) is Add)
}

/// N9's ranges of one 129-byte part.
pub open spec fn part_ranges(part: Seq<u8>) -> Seq<Seq<u8>> {
    Seq::new(4, |m: int| part.subrange(24 * m, 24 * m + 8))
}

/// N9's ranges of a call's random input: the connection's part, the refeed's, the completion's.
pub open spec fn rand_ranges(r: SpecRand) -> Seq<Seq<u8>> {
    part_ranges(r.conn) + part_ranges(r.refeed) + part_ranges(r.complete)
}

/// N9's clause for one call whose random input has CID ranges `ks`: from a log without `Add`s, every `Add` it leaves
/// is one of `ks`, and no two share a key when the ranges are distinct.
pub open spec fn issues_from(l0: Seq<CidUpdate>, l1: Seq<CidUpdate>, ks: Seq<Seq<u8>>) -> bool {
    no_adds(l0) ==> {
        &&& forall|i: int| 0 <= i < l1.len() && (#[trigger] l1[i]) is Add ==> ks.contains(l1[i]->Add_0@)
        &&& ks.no_duplicates() ==> forall|i: int, j: int|
            0 <= i < j < l1.len() && (#[trigger] l1[i]) is Add && (#[trigger] l1[j]) is Add ==> l1[i]->Add_0@
                != l1[j]->Add_0@
    }
}

/// The call issued CIDs drawn as `ks` only (`issued_g`, by sequence number).
pub open spec fn drew(a: SpecQuicServer, b: SpecQuicServer, ks: Seq<Seq<u8>>) -> bool {
    &&& quic::conn::issued_from(a.h3s.conn.cids.issued_g, b.h3s.conn.cids.issued_g, ks)
    // the CIDs stay distinct
    &&& a.h3s.conn.cids.issued_g.no_duplicates() ==> b.h3s.conn.cids.issued_g.no_duplicates()
    // the client's first connection IDs stay
    &&& b.h3s.conn.hs.ids == a.h3s.conn.hs.ids
    &&& a.h3s.conn.cids.issued_g.len() <= quic::cid::ISSUE_CAP_LIFETIME ==> b.h3s.conn.cids.issued_g.len() <= quic::cid::ISSUE_CAP_LIFETIME
}

/// The client's original DCID: the first header's, when it is a long-header Initial.
pub open spec fn initial_od(d: Seq<u8>) -> Option<Seq<u8>> {
    match rfc_long_header(d) {
        Some(SpecHeader::Long { ty: LongType::Initial, dcid, .. }) => Some(dcid),
        _ => None,
    }
}

/// Each draw's ranges are among the call's.
pub proof fn lemma_rand_cids_in(r: SpecRand)
    ensures
        forall|x: Seq<u8>| rand_cids(r.conn).contains(x) ==> qs_rand_cids(r).contains(x),
        forall|x: Seq<u8>| rand_cids(r.refeed).contains(x) ==> qs_rand_cids(r).contains(x),
        forall|x: Seq<u8>| rand_cids(r.complete).contains(x) ==> qs_rand_cids(r).contains(x),
        forall|x: Seq<u8>| Seq::<Seq<u8>>::empty().contains(x) ==> qs_rand_cids(r).contains(x),
        qs_rand_cids(r) == rand_ranges(r),
{
    let (a, b, c) = (rand_cids(r.conn), rand_cids(r.refeed), rand_cids(r.complete));
    let k = qs_rand_cids(r);
    assert forall|x: Seq<u8>| a.contains(x) implies k.contains(x) by {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
        assert(k[i] == x);
    }
    assert forall|x: Seq<u8>| b.contains(x) implies k.contains(x) by {
        let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
        assert(k[4 + i] == x);
    }
    assert forall|x: Seq<u8>| c.contains(x) implies k.contains(x) by {
        let i = choose|i: int| 0 <= i < c.len() && c[i] == x;
        assert(k[8 + i] == x);
    }
    assert(a =~= part_ranges(r.conn));
    assert(b =~= part_ranges(r.refeed));
    assert(c =~= part_ranges(r.complete));
    assert(k =~= rand_ranges(r));
}

/// `conn_cids_by` for one draw's ranges holds for the call's.
pub proof fn lemma_cids_by_rand(a: SpecConn, b: SpecConn, part: Seq<u8>, r: SpecRand)
    requires
        conn_cids_by(a, b, rand_cids(part)),
        part == r.conn || part == r.refeed || part == r.complete,
    ensures
        conn_cids_by(a, b, qs_rand_cids(r)),
{
    lemma_rand_cids_in(r);
    lemma_cids_by_mono(a, b, rand_cids(part), qs_rand_cids(r));
}

/// `conn_cids_ran` for one draw's ranges holds for the call's.
proof fn lemma_cids_ran_rand(a: SpecConn, b: SpecConn, part: Seq<u8>, r: SpecRand)
    requires
        conn_cids_ran(a, b, rand_cids(part)),
        part == r.conn || part == r.refeed || part == r.complete,
    ensures
        conn_cids_ran(a, b, qs_rand_cids(r)),
{
    lemma_rand_cids_in(r);
}

/// A step that keeps the CIDs' record, the datagrams sent and what each CRYPTO stream was written keeps the CIDs.
pub(crate) proof fn lemma_kept_cids(a: SpecConn, b: SpecConn)
    requires
        b.cids == a.cids,
        b.redraw_at == a.redraw_at,
        b.live.complete == a.live.complete,
        a.live.complete ==> b.hs.peer_tp == a.hs.peer_tp,
        b.hs.hs_path == a.hs.hs_path,
        b.hs.hs_dl == a.hs.hs_dl,
        b.hs.local_tp == a.hs.local_tp,
        b.hs.ids == a.hs.ids,
        peer_tp_stands(a, b),
        b.v_out_log() == a.v_out_log(),
        b.v_crypto_kept(a),
        conn_close_kept(a, b),
        quic::conn::conn_rx_ended(a, b),
        b.v_phase_spec() is Open ==> b.lc.idle == a.lc.idle,
    ensures
        cids_kept(a, b),
{
    reveal(quic::api_spec::conn_paths::v_armed);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
    lemma_unfold_v_crypto_kept(b, a);
    lemma_unfold_v_crypto_kept_g(b, a, 0);
    lemma_unfold_v_crypto_kept_bg(b, a, None, 0);
    lemma_unfold_v_written_same(b, a);
    lemma_unfold_v_pns_same(b, a);
    lemma_unfold_v_tls_out(a);
    lemma_unfold_v_tls_out(b);
    lemma_unfold_v_out_log(a);
    lemma_unfold_v_out_log(b);
}

/// A call that leaves every timer later leaves the idle timer (`v_keeps_later`).
proof fn lemma_later_idle(a: SpecConn, b: SpecConn)
    requires
        b.v_keeps_later(a),
    ensures
        b.v_phase_spec() is Open ==> b.lc.idle == a.lc.idle,
{
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_keeps_later(b, a);
    lemma_unfold_v_phase_spec(b);
}

/// h3's pump keeps the CIDs.
pub proof fn lemma_pump_cids(o: SpecH3Server, n: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        h3s_step_pump(o, n, a0, a1),
    ensures
        cids_kept(o.conn, n.conn),
{
    reveal(h3s_step_pump);
    lemma_later_idle(o.conn, n.conn);
    lemma_kept_cids(o.conn, n.conn);
}

/// `settle` keeps the CIDs: h3's pump, then `crypto_drop`.
pub proof fn lemma_settle_cids(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        cids_kept(o.h3s.conn, n.h3s.conn),
{
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(o.h3s, m, a0, a1) && h3s_start_ok(o.h3s, m) && (n.h3s == m
        || !(m.conn.v_phase_spec() is Open) && conn_step_crypto_drop(m.conn, n.h3s.conn) && h3s_conn_only(m, n.h3s));
    lemma_pump_cids(o.h3s, m, a0, a1);
    if n.h3s != m {
        lemma_kept_cids(m.conn, n.h3s.conn);
    }
}

/// The pipeline's refeed issues from its draw only.
pub proof fn lemma_refeed_cids(
    o: SpecH3Server,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    nn: SpecKeyPair,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    n: SpecH3Server,
    kp1: Option<SpecKeyPhase>,
    f1: nat,
)
    requires
        h3s_step_refeed_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1),
    ensures
        conn_cids_by(o.conn, n.conn, rand_cids(rand)),
{
    reveal(quic::api_spec::conn_paths::v_armed);
    lemma_unfold_v_phase_spec(o.conn);
    lemma_unfold_v_phase_spec(n.conn);
    reveal(h3s_step_refeed_kp);
    let r = rx_of_kp(o.conn, seq![None, None, keys[2]], kp, f, nn, d, now).0;
    if conn_step_on_datagram(o.conn, n.conn, path, quic::api_spec::pipe_step::again_len(o.conn, path, d), r.packets, r.error, now, rand) {
        lemma_logged_between(o.conn, n.conn, path, quic::api_spec::pipe_step::again_len(o.conn, path, d), now, r.packets, r.error);
    }
}

/// One pass over a datagram, the first or a further one, issues from its draw only.
pub proof fn lemma_pass_cids(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<quic::datagram::SpecPlain>,
    err: Option<(u64, quic::datagram::SpecPlain)>, now: u64, rand: Seq<u8>, first: bool)
    requires
        conn_step_pass(a, b, path, len, ps, err, now, rand, first),
    ensures
        conn_cids_by(a, b, rand_cids(rand)),
{
    reveal(quic::api_spec::conn_paths::v_armed);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
    reveal(quic::rfc_conn::conn_ends_last);
    lemma_logged_between(a, b, path, len, now, ps, err);
}

/// So the passes over the packets behind the first in error.
pub proof fn lemma_passes_cids(o: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn,
    kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        conn_cids_by(o, m, rand_cids(w.rand)),
    ensures
        conn_cids_by(o, n, rand_cids(w.rand)),
        v_cids_inv(m) ==> v_cids_inv(n),
{
    let ks = rand_cids(w.rand);
    let inv = |x: SpecConn| conn_cids_by(o, x, ks) && (v_cids_inv(m) ==> v_cids_inv(x));
    assert forall|a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, k, g, b) implies inv(b) by {
        let r = open_next_kp(w, z, k, g);
        lemma_pass_cids(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
        lemma_cids_by_trans(o, a, b, ks);
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

/// A Stateless Reset behind the packets leaves no connection short with no redraw armed that was not so.
proof fn lemma_tail_armed(a: SpecConn, b: SpecConn, t: Seq<u8>, now: u64)
    requires
        conn_step_on_reset_candidate(a, b, t, now),
    ensures
        quic::api_spec::conn_paths::v_armed_kept(a, b),
{
    reveal(quic::api_spec::conn_paths::v_armed);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
}

/// The pipeline's steps issue from its draw only.
pub proof fn lemma_mid_cids(w: PassCx, c0: SpecConn, rx: quic::protect::SpecRx, kp: Option<SpecKeyPhase>, f: nat, m: SpecConn, c1: SpecConn,
    c2: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        pipe_mid(w, c0, rx, kp, f, m, c1, c2, kp1, f1),
    ensures
        conn_cids_by(c0, c1, rand_cids(w.rand)),
        conn_cids_ran(c1, c2, rand_cids(w.rand)),
        conn_tail_ended(c1, c2),
        quic::api_spec::conn_paths::v_armed_kept(c0, c2),
{
    reveal(quic::rfc_conn::conn_ends_last);
    lemma_pass_cids(c0, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand, true);
    lemma_passes_cids(c0, w, m, rx.end, kp, f, c1, kp1, f1);
    if rx.reset_tail is Some {
        lemma_tail_armed(c1, c2, rx.reset_tail->0, w.now);
    }
}

/// The pipeline's receive issues from its draw only.
#[verifier::spinoff_prover]
pub proof fn lemma_pipe_cids(
    o: SpecH3Server,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    nn: SpecKeyPair,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    n: SpecH3Server,
    kp1: Option<SpecKeyPhase>,
    f1: nat,
)
    requires
        h3s_step_receive_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1),
    ensures
        conn_cids_ran(o.conn, n.conn, rand_cids(rand)),
        conn_tail_ended(o.conn, n.conn),
        quic::api_spec::conn_paths::v_armed_kept(o.conn, n.conn),
{
    hide(pipe_mid);
    reveal(h3s_step_receive_kp);
    let x = rx_of_kp(o.conn, keys, kp, f, nn, d, now);
    let w = pass_cx(o.conn, keys, nn, d, path, now, rand);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, o.conn, x.0, x.1, x.2, m, c1, n.conn, kp1, f1);
    lemma_mid_cids(w, o.conn, x.0, x.1, x.2, m, c1, n.conn, kp1, f1);
    lemma_cids_ran_trans(o.conn, c1, n.conn, rand_cids(rand));
}

/// `issues_from` of the logs, from `conn_cids_by`.
pub proof fn lemma_issues_of(a: SpecQuicServer, b: SpecQuicServer, ks: Seq<Seq<u8>>, ks2: Seq<Seq<u8>>)
    requires
        conn_cids_ran(a.h3s.conn, b.h3s.conn, ks),
        b.tls.tp == a.tls.tp,
        ks == ks2,
    ensures
        drew(a, b, ks),
        issues_from(qlog(a), qlog(b), ks2),
        routed_kept(a, b),
        quic::conn::peer_tp_stands(a.h3s.conn, b.h3s.conn),
{
    lemma_unfold_v_updates_spec(a.h3s.conn);
    lemma_unfold_v_updates_spec(b.h3s.conn);
    lemma_cids_by_log(a.h3s.conn, b.h3s.conn, ks);
    lemma_cids_by_reset(a.h3s.conn, b.h3s.conn, ks);
    lemma_ids_on(a, b, ks);
}

/// The connection past `receive`'s opens and its end: the IDs issued between them are the draws'.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_ids(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    new: SpecQuicServer, ev: Seq<AppEvent>) -> (s: (SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer))
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        receive_mid_kp(old, d, path, now, r, new, ev, s.0, s.1, s.2, s.3, s.4),
        conn_cids_by(s.0.h3s.conn, new.h3s.conn, qs_rand_cids(r)),
        !old.v_conn_spec().v_live(quic::payload::PacketKind::OneRtt) && s.1.v_conn_spec().v_live(quic::payload::PacketKind::OneRtt)
            ==> conn_cids_by(s.2.h3s.conn, new.h3s.conn, qs_rand_cids(r)),
        new.tls.tp == old.tls.tp,
{
    reveal(receive_step);
    let ks = qs_rand_cids(r);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let s4 = SpecQuicServer { stash: new.stash, ..s3c };
    crate::qsg::kp::lemma_aead_close_kept(s3, s3c, now);
    lemma_settle_cids(s4, new, Seq::empty(), ev);
    lemma_cids_by_trans(s3.h3s.conn, s3c.h3s.conn, new.h3s.conn, ks);
    if !old.v_conn_spec().v_live(quic::payload::PacketKind::OneRtt) && s2.v_conn_spec().v_live(
        quic::payload::PacketKind::OneRtt,
    ) {
        lemma_refeed_cids(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp,
            s2b.failed_lh);
        lemma_cids_by_rand(s2.h3s.conn, s2b.h3s.conn, r.refeed, r);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, tls::flight::Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
        lemma_cids_by_trans(s2b.h3s.conn, s3.h3s.conn, new.h3s.conn, ks);
        lemma_cids_by_trans(s2.h3s.conn, s2b.h3s.conn, new.h3s.conn, ks);
    }
    lemma_cids_by_trans(s1.h3s.conn, s2.h3s.conn, new.h3s.conn, ks);
    (s1, s2, s2b, s3, s3c)
}

/// `receive`'s first step.
pub proof fn lemma_mid_pipe(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh),
{
}

/// `receive`: the pipeline (`r.conn`), TLS's step, the refeed (`r.refeed`) and its feed, then `settle`.
#[verifier::spinoff_prover]
pub proof fn lemma_issues_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        drew(old, new, qs_rand_cids(r)),
        issues_from(qlog(old), qlog(new), rand_ranges(r)),
        routed_kept(old, new),
        conn_tail_ended(old.h3s.conn, new.h3s.conn),
        quic::conn::peer_tp_stands(old.h3s.conn, new.h3s.conn),
{
    lemma_receive_ran(old, d, path, now, r, new, ev);
    lemma_rand_cids_in(r);
    lemma_issues_of(old, new, qs_rand_cids(r), rand_ranges(r));
}

/// Every connection ID that `r` could give `q` is one `q` issued before: a call on `r` issues none.
pub open spec fn rand_own(q: SpecQuicServer, r: SpecRand) -> bool {
    forall|k: Seq<u8>| #[trigger] qs_rand_cids(r).contains(k) ==> q.h3s.conn.cids.issued_g.contains(k)
}

/// `receive` on draws that are the connection's own IDs: the datagram is taken as any other, and no ID is issued.
pub proof fn lemma_receive_own(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        rand_own(old, r),
    ensures
        drew(old, new, Seq::empty()),
        issues_from(qlog(old), qlog(new), Seq::empty()),
{
    lemma_receive_ran(old, d, path, now, r, new, ev);
    quic::conn::lemma_cids_ran_own(old.h3s.conn, new.h3s.conn, qs_rand_cids(r));
    lemma_issues_of(old, new, Seq::empty(), Seq::empty());
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_receive_ran(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        conn_cids_ran(old.h3s.conn, new.h3s.conn, qs_rand_cids(r)),
        new.tls.tp == old.tls.tp,
        conn_tail_ended(old.h3s.conn, new.h3s.conn),
        quic::api_spec::conn_paths::v_armed_kept(old.h3s.conn, new.h3s.conn),
{
    hide(receive_mid_kp);
    let ks = qs_rand_cids(r);
    let (s1, s2, s2b, s3, s3c) = lemma_receive_ids(old, d, path, now, r, new, ev);
    lemma_mid_pipe(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_pipe_cids(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp,
        s1.failed_lh);
    lemma_cids_ran_rand(old.h3s.conn, s1.h3s.conn, r.conn, r);
    lemma_cids_ran_trans(old.h3s.conn, s1.h3s.conn, new.h3s.conn, ks);
}

/// `on_timeout`: the connection's timers (`rand`), then h3's pump.
pub proof fn lemma_issues_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        drew(old, new, rand_cids(rand)),
        issues_from(qlog(old), qlog(new), part_ranges(rand)),
        routed_kept(old, new),
        quic::conn::peer_tp_stands(old.h3s.conn, new.h3s.conn),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_pump_cids(m, new.h3s, Seq::empty(), ev);
    lemma_cids_ran_trans(old.h3s.conn, m.conn, new.h3s.conn, rand_cids(rand));
    assert(rand_cids(rand) =~= part_ranges(rand));
    lemma_issues_of(old, new, rand_cids(rand), part_ranges(rand));
}

/// `on_timeout` with no draw for connection IDs (`issued_g` as it was) issues none.
pub proof fn lemma_issues_held(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
        new.h3s.conn.cids.issued_g == old.h3s.conn.cids.issued_g,
    ensures
        issues_from(qlog(old), qlog(new), Seq::empty()),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_pump_cids(m, new.h3s, Seq::empty(), ev);
    lemma_cids_ran_trans(old.h3s.conn, m.conn, new.h3s.conn, rand_cids(rand));
    let (a, b) = (old.h3s.conn, new.h3s.conn);
    assert(quic::conn::issued_from(a.cids.issued_g, b.cids.issued_g, Seq::empty()));
    assert(conn_cids_ran(a, b, Seq::empty()));
    lemma_issues_of(old, new, Seq::empty(), Seq::empty());
}

/// `on_reset_candidate`: the connection's step on the tail keeps the log; h3's pump keeps it.
pub proof fn lemma_issues_reset(old: SpecQuicServer, d: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, d, now, new, ev),
    ensures
        drew(old, new, Seq::empty()),
        issues_from(qlog(old), qlog(new), Seq::empty()),
        routed_kept(old, new),
        conn_tail_ended(old.h3s.conn, new.h3s.conn),
        quic::conn::peer_tp_stands(old.h3s.conn, new.h3s.conn),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, d, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_pump_cids(m, new.h3s, Seq::empty(), ev);
    lemma_issues_of(old, new, Seq::empty(), Seq::empty());
}

/// The reset's pump ends nothing silently that its own step did not (`qs_ensures_on_reset_candidate`).
pub proof fn lemma_reset_ended(c: SpecConn, m: SpecH3Server, n: SpecH3Server, ev: Seq<AppEvent>)
    requires
        conn_tail_ended(c, m.conn),
        h3s_step_pump(m, n, Seq::empty(), ev),
    ensures
        conn_tail_ended(c, n.conn),
{
    lemma_pump_cids(m, n, Seq::empty(), ev);
}

/// `poll_transmit` issues nothing, and the datagram it sends gives each connection ID its token (`v_transmit_ok`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sent_cids(o: SpecH3Server, n: SpecH3Server, now: u64, dg: Option<quic::datagram::SpecOutDatagram>)
    requires
        h3s_step_transmit(o, n, now, dg),
    ensures
        conn_cids_ran(o.conn, n.conn, Seq::empty()),
        quic::api_spec::conn_paths::v_armed_kept(o.conn, n.conn),
{
    hide(log_crypto);
    hide(dgram_crypto);
    reveal(quic::api_spec::conn_paths::v_armed);
    reveal(quic::api_spec::conn_paths::v_armed);
    reveal(h3s_step_transmit);
    let (a, b) = (o.conn, n.conn);
    lemma_unfold_v_out_log(a);
    lemma_unfold_v_out_log(b);
    lemma_unfold_v_tls_out(b);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
    if dg is Some && log_crypto(a.out_log, a.tls_out) {
        assert(dgram_crypto(dg->Some_0, b.tls_out));
        lemma_log_push(a.out_log, a.tls_out, dg->Some_0);
    }
    assert(tokens_kept(a, b));
    assert(first_same(a, b)) by {
        lemma_unfold_v_crypto_kept(b, a);
        lemma_unfold_v_pns_same(b, a);
    }
    assert(cids_same(a, b));
    assert(quic::conn::idle_went(a, b)) by {
        lemma_unfold_v_crypto_kept(b, a);
        lemma_unfold_v_phase_spec(a);
        lemma_unfold_v_phase_spec(b);
        assert(quic::api_spec::ld_sent::conn_sent_counted(a, b, dg));
    }
}

/// `transmit`: `poll_transmit` keeps the log.
#[verifier::spinoff_prover]
pub proof fn lemma_issues_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        drew(old, new, Seq::empty()),
        issues_from(qlog(old), qlog(new), Seq::empty()),
        routed_kept(old, new),
        quic::conn::peer_tp_stands(old.h3s.conn, new.h3s.conn),
{
    reveal(transmit_step);
    let i = crate::api_spec::qs_kp::qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer|
        #[trigger] crate::api_spec::qs_kp::qs_poll_close(i, m, now) && crate::api_spec::qs_kp::qs_tx_kp(m, now, new, p, o);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    reveal(crate::api_spec::qs_kp::qs_tx_kp);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    lemma_sent_cids(m.h3s, new.h3s, now, dg);
    assert(i.h3s == old.h3s);
    assert(cids_kept(old.h3s.conn, m.h3s.conn));
    lemma_cids_ran_trans(old.h3s.conn, m.h3s.conn, new.h3s.conn, Seq::empty());
    lemma_issues_of(old, new, Seq::empty(), Seq::empty());
}

/// `retire`: `crypto_drop` and `discard_closed` issue nothing.
pub proof fn lemma_issues_retire(old: SpecQuicServer, new: SpecQuicServer)
    requires
        qs_retire_step(old, new),
    ensures
        drew(old, new, Seq::empty()),
        issues_from(qlog(old), qlog(new), Seq::empty()),
        routed_kept(old, new),
        conn_rx_ended(old.h3s.conn, new.h3s.conn),
        quic::conn::peer_tp_stands(old.h3s.conn, new.h3s.conn),
{
    lemma_issues_of(old, new, Seq::empty(), Seq::empty());
}

/// `count_record` issues nothing either.
pub proof fn lemma_issues_count(old: SpecQuicServer, new: SpecQuicServer)
    requires
        crate::api::qs_count_step(old, new),
    ensures
        drew(old, new, Seq::empty()),
        issues_from(qlog(old), qlog(new), Seq::empty()),
        routed_kept(old, new),
        conn_rx_ended(old.h3s.conn, new.h3s.conn),
{
    lemma_issues_of(old, new, Seq::empty(), Seq::empty());
}

/// `retire` keeps the CIDs of the log's `Add`s, polled or not: what they are drawn from and that no two are one still hold.
/// (`lemma_issues_retire` says so only of a log with none.)
pub proof fn lemma_retire_adds(old: SpecQuicServer, new: SpecQuicServer, ks: Seq<Seq<u8>>)
    requires
        qs_retire_step(old, new),
        forall|i: int| 0 <= i < qlog(old).len() && (#[trigger] qlog(old)[i]) is Add ==> ks.contains(qlog(old)[i]->Add_0@),
        forall|i: int, j: int|
            0 <= i < j < qlog(old).len() && (#[trigger] qlog(old)[i]) is Add && (#[trigger] qlog(old)[j]) is Add
                ==> qlog(old)[i]->Add_0@ != qlog(old)[j]->Add_0@,
    ensures
        forall|i: int| 0 <= i < qlog(new).len() && (#[trigger] qlog(new)[i]) is Add ==> ks.contains(qlog(new)[i]->Add_0@),
        forall|i: int, j: int|
            0 <= i < j < qlog(new).len() && (#[trigger] qlog(new)[i]) is Add && (#[trigger] qlog(new)[j]) is Add
                ==> qlog(new)[i]->Add_0@ != qlog(new)[j]->Add_0@,
{
    let (o, n) = (old.h3s.conn, new.h3s.conn);
    lemma_unfold_v_updates_spec(o);
    lemma_unfold_v_updates_spec(n);
    if !cids_kept(o, n) {
        assert(n.cids.issued_g =~= o.cids.issued_g) by {
            if n.cids.issued_g.len() > o.cids.issued_g.len() {
                assert(Seq::<Seq<u8>>::empty().contains(n.cids.issued_g[o.cids.issued_g.len() as int]));
            }
        }
    }
    assert(adds_of(qlog(new)) == adds_of(qlog(old)));
    lemma_adds_distinct(qlog(old));
    assert forall|a: int| 0 <= a < adds_of(qlog(new)).len() implies ks.contains(#[trigger] adds_of(qlog(new))[a]) by {
        lemma_adds_exists(qlog(old), a);
    }
    lemma_adds_in(qlog(new), ks);
}

/// No two `Add`s of one CID in `l`: none twice in `adds_of(l)`.
proof fn lemma_adds_distinct(l: Seq<CidUpdate>)
    requires
        forall|i: int, j: int|
            0 <= i < j < l.len() && (#[trigger] l[i]) is Add && (#[trigger] l[j]) is Add ==> l[i]->Add_0@ != l[j]->Add_0@,
    ensures
        adds_of(l).no_duplicates(),
    decreases l.len(),
{
    if l.len() > 0 {
        let p = l.drop_last();
        lemma_adds_distinct(p);
        if l.last() is Add {
            let v = l.last()->Add_0@;
            assert(adds_of(l) == adds_of(p).push(v));
            assert forall|a: int| 0 <= a < adds_of(p).len() implies #[trigger] adds_of(p)[a] != v by {
                lemma_adds_exists(p, a);
                let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]) is Add && p[i]->Add_0@ == adds_of(p)[a];
                assert(l[i] is Add && l[l.len() - 1] is Add);
            }
        }
    }
}

/// `send_response`: h3 and the connection's stream calls keep the log.
pub proof fn lemma_issues_respond(old: SpecQuicServer, id: u64, resp: SpecResponse, fin: bool, new: SpecQuicServer,
    ev: Seq<AppEvent>, r: Result<(), SendError>)
    requires
        respond_step(old, id, resp, fin, new, ev, r),
    ensures
        drew(old, new, Seq::empty()),
        issues_from(qlog(old), qlog(new), Seq::empty()),
        routed_kept(old, new),
        conn_rx_ended(old.h3s.conn, new.h3s.conn),
{
    reveal(respond_step);
    reveal(h3s_step_send_response);
    lemma_kept_cids(old.h3s.conn, new.h3s.conn);
    lemma_issues_of(old, new, Seq::empty(), Seq::empty());
}

/// `send_body`: h3 and the connection's stream calls keep the log.
pub proof fn lemma_issues_body(old: SpecQuicServer, id: u64, data: Seq<u8>, fin: bool, new: SpecQuicServer,
    ev: Seq<AppEvent>, r: Result<usize, SendError>)
    requires
        send_body_step(old, id, data, fin, new, ev, r),
    ensures
        drew(old, new, Seq::empty()),
        issues_from(qlog(old), qlog(new), Seq::empty()),
        routed_kept(old, new),
        conn_rx_ended(old.h3s.conn, new.h3s.conn),
{
    reveal(send_body_step);
    reveal(h3s_step_send_body);
    lemma_kept_cids(old.h3s.conn, new.h3s.conn);
    lemma_issues_of(old, new, Seq::empty(), Seq::empty());
}

/// `goaway`: h3 and the connection's stream calls keep the log.
pub proof fn lemma_issues_goaway(old: SpecQuicServer, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_goaway_step(old, new, ev),
    ensures
        drew(old, new, Seq::empty()),
        issues_from(qlog(old), qlog(new), Seq::empty()),
        routed_kept(old, new),
        conn_close_kept(old.h3s.conn, new.h3s.conn),
        conn_rx_ended(old.h3s.conn, new.h3s.conn),
{
    reveal(h3s_step_shutdown);
    lemma_later_idle(old.h3s.conn, new.h3s.conn);
    lemma_kept_cids(old.h3s.conn, new.h3s.conn);
    lemma_issues_of(old, new, Seq::empty(), Seq::empty());
}

/// `end`: the connection's close keeps the log.
pub proof fn lemma_issues_end(old: SpecQuicServer, new: SpecQuicServer, now: u64)
    requires
        qs_end_step(old, new, now),
    ensures
        drew(old, new, Seq::empty()),
        issues_from(qlog(old), qlog(new), Seq::empty()),
        routed_kept(old, new),
        conn_close_kept(old.h3s.conn, new.h3s.conn),
        conn_rx_ended(old.h3s.conn, new.h3s.conn),
        quic::conn::peer_tp_stands(old.h3s.conn, new.h3s.conn),
{
    lemma_issues_of(old, new, Seq::empty(), Seq::empty());
}

/// The pipeline's part of `accept`: the connection `c0` it created holds one CID, the draw's first, and the client's
/// original DCID; the datagram that opened it issued from `rand` only.
pub proof fn lemma_accept_pipe(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams,
    k: Seq<Option<SpecKeyPair>>, c: SpecConn) -> (c0: SpecConn)
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
    ensures
        initial_od(d) is Some,
        c0.cids.issued_g == seq![rand.subrange(0, 8)],
        c0.cids.add_mark == 0,
        c0.cids.od_add == seq![initial_od(d)->Some_0],
        c0.cids.routed_g == Set::<Seq<u8>>::empty(),
        c0.cids.tokens_registered.len() == 0,
        c0.cids.dirty_g == 0,
        c0.hs.hs_dl == hs_deadline(now),
        c0.hs.hs_path == path,
        c0.lc.idle == (quic::lifecycle::IdleTimer { last: now, eliciting_since_rx: false }),
        c0.cids.local_cids.reset_key_spec() == rand.subrange(8, 24),
        tp_token(c0.hs.local_tp@, rand.subrange(8, 24)),
        conn_issued_by(c0, c, rand_cids(rand)),
        quic::api_spec::conn_paths::v_armed_kept(c0, c),
        !c0.v_peer_tp_known_spec(),
        c0.v_out_log() == Seq::<quic::datagram::SpecOutDatagram>::empty(),
        c0.out_log.len() == 0,
        quic::conn::conn_why_kept(c0, c),
        c0.rx_log.len() == 0,
        quic::conn::conn_rx_ended(c0, c),
        c0.v_phase_spec() is Open,
        c0.v_closes() == 0,
        c0.now <= now,
        exists|f: nat| #[trigger] accept_mid(d, path, now, rand, tp, k, c0, c, f),
        log_crypto(c0.out_log, c0.tls_out),
        c0.tls_out.key == c0.cids.local_cids.reset_key_spec(),
        initial_od(d) == Some(c0.v_odcid_spec()),
{
    let x = lemma_accept_by(d, path, now, rand, tp, k, c);
    let c0 = x.c0;
    lemma_unfold_v_hs_dl_spec(c0);
    lemma_unfold_v_out_log(c0);
    lemma_accept_passed(d, path, now, rand, tp, k, c, x);
    c0
}

/// The accepting datagram as the client's Initial keys open it.
pub open spec fn accept_rx(d: Seq<u8>, k: Seq<Option<SpecKeyPair>>) -> quic::protect::SpecRx {
    quic::protect::rfc_open_datagram(d, quic::pipeline::rx_keys(k, false), seq![None, None, None])
}

/// The middle states of `accept_datagram`: the connection `c0` it made, `m` after `on_datagram`'s pass, and what the passes behind it
/// read and left.
#[cfg(verus_keep_ghost)]
pub ghost struct AcceptPath {
    pub c0: SpecConn,
    pub m: SpecConn,
    pub nn: SpecKeyPair,
    pub kp: Option<SpecKeyPhase>,
    pub f: nat,
}

/// `c` came from the datagram `d` by the steps of `x`.
pub open spec fn accept_by(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn,
    x: AcceptPath) -> bool {
    let rx = accept_rx(d, k);
    &&& d.len() <= quic::aead::MAX_UDP_PAYLOAD
    &&& accept_mid(d, path, now, rand, tp, k, x.c0, c, x.f)
    &&& conn_step_on_datagram(x.c0, x.m, path, d.len() as usize, rx.packets, rx.error, now, rand)
    &&& conn_inv(x.m)
    &&& passes(accept_cx(d, path, now, rand, k, x.nn), x.m, rx.end, None, accept_failed(d, k), c, x.kp, x.f)
    &&& conn_inv(c)
}

pub proof fn lemma_accept_by(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn)
    -> (x: AcceptPath)
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
    ensures
        accept_by(d, path, now, rand, tp, k, c, x),
{
    reveal(accept_datagram_step);
    let f = choose|f: nat| #[trigger] accept_counted(d, path, now, rand, tp, k, c, f);
    reveal(accept_counted);
    let c0 = choose|c0: SpecConn| #[trigger] accept_mid(d, path, now, rand, tp, k, c0, c, f);
    let rx = accept_rx(d, k);
    let (m, kp, nn) = choose|m: SpecConn, kp: Option<SpecKeyPhase>, nn: SpecKeyPair| conn_step_on_datagram(c0, m, path, d.len() as usize,
        rx.packets, rx.error, now, rand) && conn_inv(m) && #[trigger] passes(accept_cx(d, path, now, rand, k, nn), m, rx.end, None,
        accept_failed(d, k), c, kp, f);
    AcceptPath { c0, m, nn, kp, f }
}

/// Nor do they move the handshake's state, nor send.
pub proof fn lemma_accept_moved(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn,
    x: AcceptPath)
    requires
        accept_by(d, path, now, rand, tp, k, c, x),
    ensures
        c.hs == x.c0.hs,
        c.v_out_log() == x.c0.v_out_log(),
{
    let rx = accept_rx(d, k);
    let w = accept_cx(d, path, now, rand, k, x.nn);
    lemma_pass_moved(x.c0, x.m, path, d.len() as usize, rx.packets, rx.error, now, rand, true);
    lemma_passes_moved(x.c0, w, x.m, rx.end, None, accept_failed(d, k), c, x.kp, x.f);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(x.c0);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(c);
}

/// All passes over the accepting datagram issue from its draw only.
pub proof fn lemma_accept_passed(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn,
    x: AcceptPath)
    requires
        accept_by(d, path, now, rand, tp, k, c, x),
    ensures
        conn_cids_by(x.c0, c, rand_cids(rand)),
        conn_issued_by(x.c0, c, rand_cids(rand)),
        quic::conn::conn_why_kept(x.c0, c),
        quic::conn::conn_rx_ended(x.c0, c),
{
    let rx = accept_rx(d, k);
    let w = accept_cx(d, path, now, rand, k, x.nn);
    lemma_pass_cids(x.c0, x.m, path, d.len() as usize, rx.packets, rx.error, now, rand, true);
    lemma_passes_cids(x.c0, w, x.m, rx.end, None, accept_failed(d, k), c, x.kp, x.f);
    // the CIDs kept whole are an issue of none
    if !conn_issued_by(x.c0, c, rand_cids(rand)) {
        assert(cids_kept(x.c0, c));
    }
}

/// The glue's part of `accept`: past the pipeline's connection `c`, TLS's step and `settle` issue from the draws only.
#[verifier::spinoff_prover]
pub proof fn lemma_accept_glue(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, new: SpecQuicServer,
    ev: Seq<AppEvent>) -> (res: (Seq<Option<SpecKeyPair>>, SpecConn))
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        accept_datagram_step(d, path, now, r.conn, tp, res.0, Some(res.1)),
        conn_cids_by(res.1, new.h3s.conn, qs_rand_cids(r)),
        rfc_transport_params(new.tls.tp, false) == Ok::<SpecTp, u64>(res.1.hs.local_tp@),
{
    hide(crate::api_spec::qs_ensures::qs_ensures_settle);
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] crate::api_spec::qs_kp::accept_mid_kp(d, path, now, r, tp, new, ev, k, c, s1, s2);
    reveal(crate::api_spec::qs_kp::accept_mid_kp);
    lemma_settle_cids(s2, new, Seq::empty(), ev);
    lemma_cids_by_trans(c, s2.h3s.conn, new.h3s.conn, qs_rand_cids(r));
    (k, c)
}

/// The connection past `accept`'s opens and its end, as `lemma_receive_ids`.
#[verifier::spinoff_prover]
pub proof fn lemma_accept_ids(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, new: SpecQuicServer,
    ev: Seq<AppEvent>) -> (s: (SpecQuicServer, SpecQuicServer))
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        s.0.kp is None,
        crate::api_spec::qs_taken::born_logged(s.0, d),
        qs_kp_glue(s.0, s.1),
        qs_kp_glue(s.1, new),
        conn_cids_by(s.0.h3s.conn, new.h3s.conn, qs_rand_cids(r)),
{
    hide(crate::api_spec::qs_ensures::qs_ensures_settle);
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] crate::api_spec::qs_kp::accept_mid_kp(d, path, now, r, tp, new, ev, k, c, s1, s2);
    reveal(crate::api_spec::qs_kp::accept_mid_kp);
    lemma_settle_cids(s2, new, Seq::empty(), ev);
    lemma_cids_by_trans(s1.h3s.conn, s2.h3s.conn, new.h3s.conn, qs_rand_cids(r));
    (s1, s2)
}

/// The connection `c0` that the pipeline made, and all that came between it and the end of `accept`.
#[verifier::spinoff_prover]
proof fn lemma_accept_from(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, new: SpecQuicServer, ev: Seq<AppEvent>) -> (c0: SpecConn)
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        initial_od(d) is Some,
        c0.cids.issued_g == seq![r.conn.subrange(0, 8)],
        c0.cids.add_mark == 0,
        c0.cids.od_add == seq![initial_od(d)->Some_0],
        c0.cids.routed_g == Set::<Seq<u8>>::empty(),
        c0.cids.tokens_registered.len() == 0,
        c0.cids.dirty_g == 0,
        c0.hs.hs_dl == hs_deadline(now),
        c0.hs.hs_path == path,
        c0.lc.idle == (quic::lifecycle::IdleTimer { last: now, eliciting_since_rx: false }),
        c0.cids.local_cids.reset_key_spec() == r.conn.subrange(8, 24),
        tp_token(c0.hs.local_tp@, r.conn.subrange(8, 24)),
        c0.out_log.len() == 0,
        c0.rx_log.len() == 0,
        c0.v_phase_spec() is Open,
        initial_od(d) == Some(c0.v_odcid_spec()),
        quic::conn::crypto_carried(c0),
        conn_cids_by(c0, new.h3s.conn, qs_rand_cids(r)),
        v_cids_inv(new.h3s.conn),
        qs_resets_with(new, r.conn.subrange(8, 24)),
{
    let (k, c) = lemma_accept_glue(d, path, now, r, tp, new, ev);
    let c0 = lemma_accept_pipe(d, path, now, r.conn, tp, k, c);
    lemma_rand_cids_in(r);
    lemma_cids_by_mono(c0, c, rand_cids(r.conn), qs_rand_cids(r));
    lemma_cids_by_trans(c0, c, new.h3s.conn, qs_rand_cids(r));
    c0
}

/// `accept`'s connection: the client's original DCID's `Add` unpolled, the issued CIDs distinct and the draws' only.
#[verifier::spinoff_prover]
pub proof fn lemma_accept_state(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams,
    new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        initial_od(d) is Some,
        v_cids_inv(new.h3s.conn),
        new.h3s.conn.cids.add_mark == 0,
        new.h3s.conn.cids.od_add == seq![initial_od(d)->Some_0],
        new.h3s.conn.cids.issued_g.len() > 0,
        new.h3s.conn.cids.issued_g[0] == r.conn.subrange(0, 8),
        forall|a: int| 0 <= a < new.h3s.conn.cids.issued_g.len() ==> qs_rand_cids(r).contains(
            #[trigger] new.h3s.conn.cids.issued_g[a],
        ),
        qlog(new) == new.h3s.conn.cids.cid_updates,
        qs_rand_cids(r) == rand_ranges(r),
        qs_routed(new) == Set::<Seq<u8>>::empty() && qs_clean(new),
        new.h3s.conn.cids.tokens_registered.len() == 0,
        adds_known(new, initial_od(d)->Some_0),
        new.h3s.conn.hs.hs_dl == hs_deadline(now),
        new.h3s.conn.hs.hs_path == path,
        // RFC 9000 §10.1: idle since the last packet of it processed, or since it came.
        new.h3s.conn.v_phase_spec() is Open && new.h3s.conn.out_log.len() == 0 ==> new.h3s.conn.lc.idle == (quic::lifecycle::IdleTimer {
            last: if new.h3s.conn.rx_log.len() == 0 { now } else { new.h3s.conn.rx_log.last().now },
            eliciting_since_rx: false,
        }),
        // Nothing sent yet.
        quic::conn::crypto_carried(new.h3s.conn),
        qs_reset_key(new) == r.conn.subrange(8, 24),
        qs_resets_with(new, r.conn.subrange(8, 24)),
        new.h3s.conn.v_phase_spec() is Closed ==> quic::conn::conn_stranded(new.h3s.conn),
        initial_od(d) == Some(new.h3s.conn.v_odcid_spec()),
        forall|j: int| 0 <= j < new.h3s.conn.rx_log.len() ==> (#[trigger] new.h3s.conn.rx_log[j]).sent <= new.h3s.conn.out_log.len(),
{
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_odcid_spec(new.h3s.conn);
    let c0 = lemma_accept_from(d, path, now, r, tp, new, ev);
    let ks = qs_rand_cids(r);
    let cn = new.h3s.conn;
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_odcid_spec(c0);
    lemma_unfold_v_updates_spec(cn);
    let g = cn.cids.issued_g;
    assert(v_cids_inv(cn));
    lemma_adds_known(new, initial_od(d)->Some_0);
    assert(g[0] == r.conn.subrange(0, 8));
    assert(ks[0] == rand_cids(r.conn)[0]);
    assert forall|a: int| 0 <= a < g.len() implies ks.contains(#[trigger] g[a]) by {
        if a == 0 {
            assert(ks[0] == g[0]);
        }
    }
}

/// A log whose `Add`s are `od` then distinct CIDs of `ks`: N9's clause for `ks.push(od)`, and `od`'s `Add` in it.
pub proof fn lemma_accept_log(l: Seq<CidUpdate>, g: Seq<Seq<u8>>, od: Seq<u8>, ks: Seq<Seq<u8>>)
    requires
        adds_of(l) == seq![od] + g.subrange(0, g.len() as int),
        g.no_duplicates(),
        forall|a: int| 0 <= a < g.len() ==> ks.contains(#[trigger] g[a]),
    ensures
        issues_from(Seq::empty(), l, ks.push(od)),
        exists|i: int| 0 <= i < l.len() && (#[trigger] l[i]) is Add && l[i]->Add_0@ == od,
{
    let kz = ks.push(od);
    let t = adds_of(l);
    assert(g.subrange(0, g.len() as int) =~= g);
    assert(t =~= seq![od] + g);
    assert(kz[ks.len() as int] == od);
    assert forall|a: int| 0 <= a < t.len() implies kz.contains(#[trigger] t[a]) by {
        if a > 0 {
            assert(t[a] == g[a - 1]);
            assert(ks.contains(g[a - 1]));
            let i = choose|i: int| 0 <= i < ks.len() && ks[i] == g[a - 1];
            assert(kz[i] == ks[i]);
        }
    }
    if kz.no_duplicates() {
        assert forall|x: int, y: int| 0 <= x < t.len() && 0 <= y < t.len() && x != y implies t[x] != t[y] by {
            if x != 0 && y != 0 {
                assert(t[x] == g[x - 1] && t[y] == g[y - 1]);
            } else {
                let z = if x == 0 { y } else { x };
                assert(t[z] == g[z - 1]);
                assert(ks.contains(g[z - 1]));
                let i = choose|i: int| 0 <= i < ks.len() && ks[i] == g[z - 1];
                assert(kz[i] == ks[i]);
                assert(kz[i] != kz[ks.len() as int]);
            }
        }
        lemma_adds_in(l, kz);
    } else {
        assert forall|i: int| 0 <= i < l.len() && (#[trigger] l[i]) is Add implies kz.contains(l[i]->Add_0@) by {
            lemma_adds_at(l, i);
        }
    }
    assert(t[0] == od);
    lemma_adds_exists(l, 0);
}

/// `accept`: the client's original DCID's `Add` and the draw's first (`r.conn`), then the datagram, TLS's step and
/// `settle`, which issue from `r` only.
pub proof fn lemma_issues_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams,
    new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        initial_od(d) is Some && issues_from(Seq::empty(), qlog(new), rand_ranges(r).push(initial_od(d)->Some_0))
            && exists|i: int|
            0 <= i < qlog(new).len() && (#[trigger] qlog(new)[i]) is Add && qlog(new)[i]->Add_0@ == initial_od(
                d,
            )->Some_0,
{
    lemma_accept_state(d, path, now, r, tp, new, ev);
    let cn = new.h3s.conn;
    let od = initial_od(d)->Some_0;
    assert(cn.cids.od_add + cn.cids.issued_g.subrange(0, cn.cids.issued_g.len() as int) == seq![od]
        + cn.cids.issued_g.subrange(0, cn.cids.issued_g.len() as int));
    lemma_accept_log(cn.cids.cid_updates, cn.cids.issued_g, od, qs_rand_cids(r));
}

/// N9 in the shell's form (`QsNeeds::lemma_issues`): the CIDs a call issues come from its random input's CID ranges,
/// `accept`'s also from the client's DCID, which it always registers; distinct ranges give distinct CIDs; a call
/// without random input issues none.
pub proof fn lemma_issues(
    old: SpecQuicServer,
    new: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    rand: Seq<u8>,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
    tp: TransportParams,
    p: Option<PathId>,
    o: Seq<u8>,
)
    ensures
        receive_step(old, d, path, now, r, new, ev) ==> issues_from(qlog(old), qlog(new), rand_ranges(r)),
        timeout_step(old, now, rand, new, ev) ==> issues_from(qlog(old), qlog(new), part_ranges(rand)),
        pump_step(old, now, r, new, ev, prog) ==> issues_from(qlog(old), qlog(new), rand_ranges(r)),
        qs_reset_step(old, d, now, new, ev) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
        transmit_step(old, now, new, p, o) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
        qs_retire_step(old, new) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
        crate::api::qs_count_step(old, new) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
        accepted_ok(d, path, now, r, tp, Some(new), ev) ==> initial_od(d) is Some && issues_from(
            Seq::empty(),
            qlog(new),
            rand_ranges(r).push(initial_od(d)->Some_0),
        ) && exists|i: int|
            0 <= i < qlog(new).len() && (#[trigger] qlog(new)[i]) is Add && qlog(new)[i]->Add_0@ == initial_od(
                d,
            )->Some_0,
{
    if receive_step(old, d, path, now, r, new, ev) {
        lemma_issues_receive(old, d, path, now, r, new, ev);
    }
    if timeout_step(old, now, rand, new, ev) {
        lemma_issues_timeout(old, now, rand, new, ev);
    }
    if pump_step(old, now, r, new, ev, prog) {
        reveal(pump_step);
        lemma_rand_cids_in(r);
        lemma_issues_of(old, new, qs_rand_cids(r), rand_ranges(r));
    }
    if qs_reset_step(old, d, now, new, ev) {
        lemma_issues_reset(old, d, now, new, ev);
    }
    if transmit_step(old, now, new, p, o) {
        lemma_issues_transmit(old, now, new, p, o);
    }
    if crate::api::qs_count_step(old, new) {
        lemma_issues_count(old, new);
    }
    if qs_retire_step(old, new) {
        lemma_issues_retire(old, new);
        crate::latch::lemma_live_retire(old, new);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies issues_from(qlog(old), qlog(new), Seq::empty()) by {
        lemma_issues_respond(old, id, resp, fin, new, e, x);
    }
    assert forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x) implies issues_from(qlog(old), qlog(new), Seq::empty()) by {
        lemma_issues_body(old, id, data, fin, new, e, x);
    }
    assert forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) implies issues_from(qlog(old), qlog(new), Seq::empty()) by {
        lemma_issues_goaway(old, new, e);
    }
    assert forall|t: u64| #[trigger] qs_end_step(old, new, t) implies issues_from(qlog(old), qlog(new), Seq::empty()) by {
        lemma_issues_end(old, new, t);
    }
    if accepted_ok(d, path, now, r, tp, Some(new), ev) {
        lemma_issues_accept(d, path, now, r, tp, new, ev);
    }
}

/// [`lemma_end_tp_stands`] of one kind of call.
#[verifier::spinoff_prover]
proof fn lemma_tp_receive(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    ensures
        (exists|d: Seq<u8>, path: PathId, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, t, r, new, ev)) ==> quic::conn::peer_tp_stands(old.h3s.conn, new.h3s.conn),
{
    if exists|d: Seq<u8>, path: PathId, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, t, r, new, ev) {
        let (d, path, r, ev) = choose|d: Seq<u8>, path: PathId, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, t, r, new, ev);
        lemma_issues_receive(old, d, path, t, r, new, ev);
    }
}

/// [`lemma_end_tp_stands`] of one kind of call.
#[verifier::spinoff_prover]
proof fn lemma_tp_timeout(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    ensures
        (exists|rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, t, rand, new, ev)) ==> quic::conn::peer_tp_stands(old.h3s.conn, new.h3s.conn),
{
    if exists|rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, t, rand, new, ev) {
        let (rand, ev) = choose|rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, t, rand, new, ev);
        lemma_issues_timeout(old, t, rand, new, ev);
    }
}

/// [`lemma_end_tp_stands`] of one kind of call.
#[verifier::spinoff_prover]
proof fn lemma_tp_pump(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    ensures
        (exists|r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, t, r, new, ev, p)) ==> quic::conn::peer_tp_stands(old.h3s.conn, new.h3s.conn),
{
    if exists|r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, t, r, new, ev, p) {
        let (r, ev, p) = choose|r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, t, r, new, ev, p);
        reveal(pump_step);
        lemma_rand_cids_in(r);
        lemma_issues_of(old, new, qs_rand_cids(r), rand_ranges(r));
    }
}

/// [`lemma_end_tp_stands`] of one kind of call.
#[verifier::spinoff_prover]
proof fn lemma_tp_reset(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    ensures
        (exists|d: Seq<u8>, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, t, new, ev)) ==> quic::conn::peer_tp_stands(old.h3s.conn, new.h3s.conn),
{
    if exists|d: Seq<u8>, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, t, new, ev) {
        let (d, ev) = choose|d: Seq<u8>, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, t, new, ev);
        lemma_issues_reset(old, d, t, new, ev);
    }
}

/// [`lemma_end_tp_stands`] of one kind of call.
#[verifier::spinoff_prover]
proof fn lemma_tp_transmit(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    ensures
        (exists|p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, t, new, p, o)) ==> quic::conn::peer_tp_stands(old.h3s.conn, new.h3s.conn),
{
    if exists|p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, t, new, p, o) {
        let (p, o) = choose|p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, t, new, p, o);
        lemma_issues_transmit(old, t, new, p, o);
    }
}

/// A call that ended an open connection keeps the client's transport parameters it had (RFC 9000 §7.4).
#[verifier::spinoff_prover]
pub proof fn lemma_end_tp_stands(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        crate::shut::call_at(old, new, t),
        !(new.h3s.conn.v_phase_spec() is Open),
        old.h3s.conn.v_phase_spec() is Open,
    ensures
        quic::conn::peer_tp_stands(old.h3s.conn, new.h3s.conn),
{
    lemma_tp_receive(old, new, t);
    lemma_tp_timeout(old, new, t);
    lemma_tp_pump(old, new, t);
    lemma_tp_reset(old, new, t);
    lemma_tp_transmit(old, new, t);
    if qs_end_step(old, new, t) {
        lemma_issues_end(old, new, t);
    } else if crate::shut::still_call(old, new) {
        crate::shut::lemma_still_open(old, new);
    }
}

/// N11 (SCT-R10, ruling COORD-R5): the CIDs the shell's table routes to the connection (the last poll's fold).
pub open spec fn qs_routed(v: SpecQuicServer) -> Set<Seq<u8>> {
    v.v_conn_spec().cids.routed_g
}

/// N11: every poll so far took a fresh log (`quic::conn::cid_route`).
pub open spec fn qs_clean(v: SpecQuicServer) -> bool {
    v.v_conn_spec().cids.dirty_g == 0
}

/// N11: a call that polls nothing keeps the routed CIDs and the clean mark. No call moves the handshake deadline, the
/// reset tokens' key, or the close of a connection that has left Open.
pub open spec fn routed_kept(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    &&& qs_routed(b) == qs_routed(a) && qs_clean(b) == qs_clean(a)
    &&& b.h3s.conn.hs.hs_dl == a.h3s.conn.hs.hs_dl
    // Nothing sent leaves the log.
    &&& log_grown(a.v_conn_spec().v_out_log(), b.v_conn_spec().v_out_log())
    &&& quic::conn::crypto_step(a.v_conn_spec(), b.v_conn_spec())
    &&& reset_kept(a.h3s.conn, b.h3s.conn)
    // The client's tokens the shell's table holds for it.
    &&& b.h3s.conn.cids.tokens_registered == a.h3s.conn.cids.tokens_registered
    &&& b.tls.tp == a.tls.tp
    &&& quic::conn::conn_why_kept(a.h3s.conn, b.h3s.conn)
    &&& ids_on(a, b)
}

/// `x` is the client's first connection ID `od`, or one that the connection drew.
pub open spec fn id_known(q: SpecQuicServer, od: Seq<u8>, x: Seq<u8>) -> bool {
    x == od || q.h3s.conn.cids.issued_g.contains(x)
}

/// So is every ID that waits to go to the table.
pub open spec fn adds_known(q: SpecQuicServer, od: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < qlog(q).len() && (#[trigger] qlog(q)[i]) is Add ==> id_known(q, od, qlog(q)[i]->Add_0@)
}

/// `b` knows what `a` did, and gives the table no other ID.
#[verifier::opaque]
pub open spec fn ids_on(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    &&& forall|od: Seq<u8>, x: Seq<u8>| id_known(a, od, x) ==> #[trigger] id_known(b, od, x)
    &&& forall|od: Seq<u8>| adds_known(a, od) ==> #[trigger] adds_known(b, od)
}

/// A call that polls nothing: the log's `Add`s are the first ID's, while it waits, and those of the draws (`v_cids_inv`).
proof fn lemma_ids_on(a: SpecQuicServer, b: SpecQuicServer, ks: Seq<Seq<u8>>)
    requires
        conn_cids_ran(a.h3s.conn, b.h3s.conn, ks),
    ensures
        ids_on(a, b),
{
    reveal(ids_on);
    lemma_unfold_v_updates_spec(a.h3s.conn);
    lemma_unfold_v_updates_spec(b.h3s.conn);
    let (g, g2) = (a.h3s.conn.cids.issued_g, b.h3s.conn.cids.issued_g);
    assert forall|od: Seq<u8>, x: Seq<u8>| id_known(a, od, x) implies #[trigger] id_known(b, od, x) by {
        if g.contains(x) {
            let i = choose|i: int| 0 <= i < g.len() && g[i] == x;
            assert(g2[i] == x);
        }
    }
    if !cids_same(a.h3s.conn, b.h3s.conn) {
        let o = a.h3s.conn.cids.od_add;
        assert forall|od: Seq<u8>| adds_known(a, od) implies #[trigger] adds_known(b, od) by {
            assert forall|j: int| 0 <= j < o.len() implies id_known(a, od, #[trigger] o[j]) by {
                assert(adds_of(qlog(a))[j] == o[j]);
                lemma_adds_exists(qlog(a), j);
            }
            lemma_adds_known(b, od);
        }
    }
}

/// The log's `Add`s are known if the first ID's is.
proof fn lemma_adds_known(q: SpecQuicServer, od: Seq<u8>)
    requires
        v_cids_inv(q.h3s.conn),
        forall|j: int| 0 <= j < q.h3s.conn.cids.od_add.len() ==> id_known(q, od, #[trigger] q.h3s.conn.cids.od_add[j]),
    ensures
        adds_known(q, od),
{
    lemma_unfold_v_updates_spec(q.h3s.conn);
    let (c, l) = (q.h3s.conn.cids, qlog(q));
    assert forall|i: int| 0 <= i < l.len() && (#[trigger] l[i]) is Add implies id_known(q, od, l[i]->Add_0@) by {
        lemma_adds_at(l, i);
        let j = adds_of(l.take(i)).len() as int;
        if j < c.od_add.len() {
            assert(adds_of(l)[j] == c.od_add[j]);
        } else {
            assert(adds_of(l)[j] == c.issued_g[c.add_mark + (j - c.od_add.len())]);
        }
    }
}

/// The static key the connection makes its reset tokens with (`quic::stateless`).
pub open spec fn qs_reset_key(v: SpecQuicServer) -> Seq<u8> {
    v.v_conn_spec().cids.local_cids.reset_key_spec()
}

/// The connection IDs the connection has issued to its client, retired ones too.
pub open spec fn qs_issued(v: SpecQuicServer) -> Seq<Seq<u8>> {
    v.v_conn_spec().cids.local_cids.issued()
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//# Servers can also issue a stateless_reset_token
//# transport parameter during the handshake that applies to the
//# connection ID that it selected during the handshake.
/// The transport parameters' reset token is the one the connection ID they name as ours has under `key`.
pub open spec fn tp_token(p: SpecTp, key: Seq<u8>) -> bool {
    p.initial_source_connection_id matches Some(cid) && p.stateless_reset_token == Some(rfc_reset_token(key, cid))
}

/// The connection makes its reset tokens with `key`: each connection ID it has issued has the token `rfc_reset_token`
/// gives it (`tokens_of_key`), the one a Stateless Reset for that ID carries; and every one is routed or waits in the log
/// (`reset_inv`). On the wire: every NEW_CONNECTION_ID frame of every datagram it ever sent carries its connection ID's
/// token (`log_crypto`), and the transport parameters its TLS sends (`spec_on_crypto`'s `tp`), as a client
/// reads them, carry the first one's.
pub open spec fn qs_resets_with(v: SpecQuicServer, key: Seq<u8>) -> bool {
    &&& qs_reset_key(v) == key
    &&& reset_inv(v.v_conn_spec())
    &&& log_crypto(v.v_conn_spec().out_log, v.v_conn_spec().tls_out)
    &&& rfc_transport_params(v.tls.tp, false) matches Ok(p) && tp_token(p, key)
}

/// The token of a NEW_CONNECTION_ID frame in any datagram the connection ever sent is the one a reset for that frame's
/// connection ID carries.
pub proof fn lemma_sent_token(v: SpecQuicServer, key: Seq<u8>, i: int, a: int, j: int)
    requires
        qs_resets_with(v, key),
        ({
            let log = v.v_conn_spec().out_log;
            0 <= i < log.len() && 0 <= a < log[i].packets.len() && 0 <= j < log[i].packets[a].frames.len()
        }),
    ensures
        v.v_conn_spec().out_log[i].packets[a].frames[j] matches SpecFrame::NewConnectionId { cid, reset_token, .. }
            ==> reset_token == rfc_reset_token(key, cid),
{
    quic::api_spec::crypto_log::lemma_log_token(v.v_conn_spec().out_log, v.v_conn_spec().tls_out, i, a, j);
}

/// The token the connection issued with its `i`th connection ID is the one a reset for that ID carries.
pub proof fn lemma_issued_token(v: SpecQuicServer, key: Seq<u8>, i: int)
    requires
        qs_resets_with(v, key),
        0 <= i < v.v_conn_spec().cids.local_cids.ever_spec().len(),
    ensures
        ({
            let e = v.v_conn_spec().cids.local_cids.ever_spec()[i];
            e.1@ == rfc_reset_token(key, e.0@)
        }),
{
    reveal(tokens_of_key);
}

/// A connection ID `x` the connection has issued is routed to it, and the client's first while that is in use, once its polls took fresh
/// logs and no `Add` waits.
pub proof fn lemma_issued_routed(v: SpecQuicServer, key: Seq<u8>, x: Seq<u8>)
    requires
        qs_resets_with(v, key),
        qs_clean(v),
        no_adds(qlog(v)),
        qs_issued(v).contains(x) || quic::conn::first_used(v.h3s.conn) && x == v.h3s.conn.hs.ids@.odcid,
    ensures
        qs_routed(v).contains(x),
{
    lemma_unfold_v_updates_spec(v.h3s.conn);
    lemma_reset_routed(v.h3s.conn, x);
}

/// N11: a poll's updates are the log, then token updates only.
pub open spec fn polled_out(l: Seq<CidUpdate>, out: Seq<CidUpdate>) -> bool {
    &&& l.len() <= out.len() <= l.len() + 2 * quic::cid::PEER_CID_CAP
    &&& forall|i: int| 0 <= i < l.len() ==> #[trigger] out[i] == l[i]
    &&& forall|i: int| l.len() <= i < out.len() ==> (#[trigger] out[i]) is AddToken || out[i] is RemoveToken
}

/// N11 at a poll: the updates are the log and token updates; the routed CIDs become their fold; the mark stays clean
/// only for a fresh log, and then the updates were valid.
pub proof fn lemma_routed_poll(old: SpecQuicServer, new: SpecQuicServer, out: Seq<CidUpdate>)
    requires
        qs_poll_cids_step(old, new, out),
    ensures
        polled_out(qlog(old), out),
        no_adds(qlog(new)),
        qs_routed(new) == route_fold(qs_routed(old), out),
        qs_clean(new) == (qs_clean(old) && log_fresh(qs_routed(old), qlog(old))),
        qs_clean(old) && log_fresh(qs_routed(old), qlog(old)) ==> route_valid(qs_routed(old), out),
        ids_on(old, new),
{
    reveal(ids_on);
    let c0 = old.h3s.conn;
    let c1 = new.h3s.conn;
    lemma_unfold_v_updates_spec(c0);
    lemma_unfold_v_updates_spec(c1);
    let l = qlog(old);
    assert forall|i: int| 0 <= i < l.len() implies #[trigger] out[i] == l[i] by {
        assert(out[0 + i] == c0.v_updates_spec()[i]);
    }
    lemma_fold_tokens(qs_routed(old), l, out);
}

/// `lemma_routed` at the calls that take no datagram, timer or poll.
proof fn lemma_routed_app(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        qs_retire_step(old, new) ==> routed_kept(old, new),
        crate::api::qs_count_step(old, new) ==> routed_kept(old, new),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> routed_kept(old, new),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> routed_kept(old, new),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> routed_kept(old, new),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> routed_kept(old, new),
{
    hide(routed_kept);
    if qs_retire_step(old, new) {
        lemma_issues_retire(old, new);
    }
    if crate::api::qs_count_step(old, new) {
        lemma_issues_count(old, new);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies routed_kept(old, new) by {
        lemma_issues_respond(old, id, resp, fin, new, e, x);
    }
    assert forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x) implies routed_kept(old, new) by {
        lemma_issues_body(old, id, data, fin, new, e, x);
    }
    assert forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) implies routed_kept(old, new) by {
        lemma_issues_goaway(old, new, e);
    }
    assert forall|t: u64| #[trigger] qs_end_step(old, new, t) implies routed_kept(old, new) by {
        lemma_issues_end(old, new, t);
    }
}

/// N11's clauses (the shell's `QsNeeds::lemma_routed`, in one call).
pub proof fn lemma_routed(
    old: SpecQuicServer,
    new: SpecQuicServer,
    out: Seq<CidUpdate>,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    rand: Seq<u8>,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
    tp: TransportParams,
    p: Option<PathId>,
    o: Seq<u8>,
)
    ensures
        qs_poll_cids_step(old, new, out) ==> polled_out(qlog(old), out) && no_adds(qlog(new)) && qs_routed(new)
            == route_fold(qs_routed(old), out) && qs_clean(new) == (qs_clean(old) && log_fresh(qs_routed(old), qlog(old))) && ids_on(old, new),
        qs_poll_cids_step(old, new, out) && qs_clean(old) && log_fresh(qs_routed(old), qlog(old)) ==> route_valid(
            qs_routed(old),
            out,
        ),
        accepted_ok(d, path, now, r, tp, Some(new), ev) ==> qs_routed(new) == Set::<Seq<u8>>::empty() && qs_clean(new)
            && new.h3s.conn.cids.tokens_registered.len() == 0 && adds_known(new, initial_od(d)->Some_0),
        receive_step(old, d, path, now, r, new, ev) ==> routed_kept(old, new),
        timeout_step(old, now, rand, new, ev) ==> routed_kept(old, new),
        pump_step(old, now, r, new, ev, prog) ==> routed_kept(old, new),
        qs_reset_step(old, d, now, new, ev) ==> routed_kept(old, new),
        transmit_step(old, now, new, p, o) ==> routed_kept(old, new),
        qs_retire_step(old, new) ==> routed_kept(old, new),
        crate::api::qs_count_step(old, new) ==> routed_kept(old, new),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> routed_kept(old, new),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> routed_kept(old, new),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> routed_kept(old, new),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> routed_kept(old, new),
{
    if qs_poll_cids_step(old, new, out) {
        lemma_routed_poll(old, new, out);
    }
    if accepted_ok(d, path, now, r, tp, Some(new), ev) {
        lemma_accept_state(d, path, now, r, tp, new, ev);
    }
    if receive_step(old, d, path, now, r, new, ev) {
        lemma_issues_receive(old, d, path, now, r, new, ev);
    }
    if timeout_step(old, now, rand, new, ev) {
        lemma_issues_timeout(old, now, rand, new, ev);
    }
    if pump_step(old, now, r, new, ev, prog) {
        reveal(pump_step);
        lemma_issues_of(old, new, qs_rand_cids(r), qs_rand_cids(r));
    }
    if qs_reset_step(old, d, now, new, ev) {
        lemma_issues_reset(old, d, now, new, ev);
    }
    if transmit_step(old, now, new, p, o) {
        lemma_issues_transmit(old, now, new, p, o);
    }
    lemma_routed_app(old, new);
}

/// Whether the handshake is still under its deadline (`p10a::hs_deadline`): Open, not complete.
pub open spec fn hs_open(q: SpecQuicServer) -> bool {
    q.v_conn_spec().v_phase_spec() is Open && !q.v_conn_spec().v_live(PacketKind::OneRtt)
}

/// The handshake deadline (docs/rca/2026-12-22-handshake-no-deadline.md) of an accepted connection is its accept
/// time's, its reset tokens' static key is the one `accept` was given (bytes 8 to 24 of its draw), and no call of the
/// server's moves either; nor does any undo a complete handshake (`crate::latch`).
pub proof fn lemma_accept_kept(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, ev: Seq<AppEvent>| #[trigger]
            accepted_ok(d, path, now, r, tp, Some(new), ev) ==> new.v_conn_spec().v_hs_dl_spec() == hs_deadline(now)
                && qs_resets_with(new, r.conn.subrange(8, 24)),
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev) ==> accept_kept(old, new),
        forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
            timeout_step(old, now, rand, new, ev) ==> accept_kept(old, new),
        forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p) ==> accept_kept(old, new),
        forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
            qs_reset_step(old, d, now, new, ev) ==> accept_kept(old, new),
        forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger]
            transmit_step(old, now, new, p, o) ==> accept_kept(old, new),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> accept_kept(old, new),
        qs_retire_step(old, new) ==> accept_kept(old, new),
        crate::api::qs_count_step(old, new) ==> accept_kept(old, new),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> accept_kept(old, new),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> accept_kept(old, new),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> accept_kept(old, new),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> accept_kept(old, new),
{
    lemma_unfold_v_hs_dl_spec(old.h3s.conn);
    lemma_unfold_v_hs_dl_spec(new.h3s.conn);
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, ev: Seq<AppEvent>| #[trigger]
        accepted_ok(d, path, now, r, tp, Some(new), ev) implies new.v_conn_spec().v_hs_dl_spec() == hs_deadline(now)
        && qs_resets_with(new, r.conn.subrange(8, 24)) by {
        lemma_accept_state(d, path, now, r, tp, new, ev);
    }
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
        receive_step(old, d, path, now, r, new, ev) implies accept_kept(old, new) by {
        lemma_issues_receive(old, d, path, now, r, new, ev);
        crate::latch::lemma_live_receive(old, d, path, now, r, new, ev);
    }
    assert forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
        timeout_step(old, now, rand, new, ev) implies accept_kept(old, new) by {
        lemma_issues_timeout(old, now, rand, new, ev);
        crate::latch::lemma_live_timeout(old, now, rand, new, ev);
    }
    assert forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
        pump_step(old, now, r, new, ev, p) implies accept_kept(old, new) by {
        reveal(pump_step);
        lemma_issues_of(old, new, qs_rand_cids(r), qs_rand_cids(r));
        crate::latch::lemma_live_pump(old, now, r, new, ev, p);
    }
    assert forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
        qs_reset_step(old, d, now, new, ev) implies accept_kept(old, new) by {
        lemma_issues_reset(old, d, now, new, ev);
        crate::latch::lemma_live_reset(old, d, now, new, ev);
    }
    assert forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger]
        transmit_step(old, now, new, p, o) implies accept_kept(old, new) by {
        lemma_issues_transmit(old, now, new, p, o);
        crate::latch::lemma_live_transmit(old, now, new, p, o);
    }
    assert forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) implies accept_kept(old, new) by {
        lemma_unfold_v_updates_spec(new.h3s.conn);
        lemma_poll_reset(old.h3s.conn, new.h3s.conn);
        crate::latch::lemma_live_poll(old, new, out);
    }
    if qs_retire_step(old, new) {
        lemma_issues_retire(old, new);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies accept_kept(old, new) by {
        lemma_issues_respond(old, id, resp, fin, new, e, x);
        crate::latch::lemma_live_respond(old, id, resp, fin, new, e, x);
    }
    assert forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x) implies accept_kept(old, new) by {
        lemma_issues_body(old, id, data, fin, new, e, x);
        crate::latch::lemma_live_body(old, id, data, fin, new, e, x);
    }
    assert forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) implies accept_kept(old, new) by {
        lemma_issues_goaway(old, new, e);
        crate::latch::lemma_live_goaway(old, new, e);
    }
    assert forall|t: u64| #[trigger] qs_end_step(old, new, t) implies accept_kept(old, new) by {
        lemma_issues_end(old, new, t);
        crate::latch::lemma_live_end(old, new, t);
    }
}

/// What `accept` fixes is kept: the handshake deadline, and the reset tokens' key with the tokens made of it. And a handshake once complete stays so.
pub open spec fn accept_kept(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    &&& b.v_conn_spec().v_hs_dl_spec() == a.v_conn_spec().v_hs_dl_spec()
    &&& reset_kept(a.v_conn_spec(), b.v_conn_spec())
    &&& b.tls.tp == a.tls.tp
    &&& a.v_conn_spec().v_live(PacketKind::OneRtt) ==> b.v_conn_spec().v_live(PacketKind::OneRtt)
}

/// The timer's step at or past the deadline of an unfinished handshake ends the connection: it is no longer Open
/// (`Connection::on_timeout` closes it silently; h3's pump opens nothing).
pub proof fn lemma_hs_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
        hs_open(old),
        now >= old.v_conn_spec().v_hs_dl_spec(),
    ensures
        !(new.v_conn_spec().v_phase_spec() is Open),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    let c = old.h3s.conn;
    lemma_unfold_v_timed_out(m.conn, c, now);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_phase_spec(m.conn);
    lemma_unfold_v_live(c, PacketKind::OneRtt);
    lemma_unfold_v_hs_dl_spec(c);
}

/// `b` knows what `a` did, and the client's first ID is in use as it was.
pub open spec fn ids_held(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    &&& forall|od: Seq<u8>, x: Seq<u8>| id_known(a, od, x) ==> #[trigger] id_known(b, od, x)
    &&& first_same(a.h3s.conn, b.h3s.conn)
}

/// `ids_held` at a timer and at each of the shell's own calls, none of which takes a packet.
pub proof fn lemma_ids_held(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
            timeout_step(old, now, rand, new, ev) ==> ids_held(old, new),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> ids_held(old, new),
        qs_retire_step(old, new) ==> ids_held(old, new),
        crate::api::qs_count_step(old, new) ==> ids_held(old, new),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> ids_held(old, new),
{
    assert forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
        timeout_step(old, now, rand, new, ev) implies ids_held(old, new) by {
        lemma_issues_timeout(old, now, rand, new, ev);
        reveal(ids_on);
        reveal(timeout_step);
        reveal(h3s_step_on_timeout);
        let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
            && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
        lemma_pump_cids(m, new.h3s, Seq::empty(), ev);
    }
    assert forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) implies ids_held(old, new) by {
        lemma_routed_poll(old, new, out);
        reveal(ids_on);
    }
    if qs_retire_step(old, new) {
        lemma_issues_retire(old, new);
        reveal(ids_on);
    }
    if crate::api::qs_count_step(old, new) {
        lemma_issues_count(old, new);
        reveal(ids_on);
        lemma_unfold_v_crypto_kept(new.h3s.conn, old.h3s.conn);
        lemma_unfold_v_pns_same(new.h3s.conn, old.h3s.conn);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies ids_held(old, new) by {
        lemma_issues_respond(old, id, resp, fin, new, e, x);
        reveal(ids_on);
        reveal(respond_step);
        reveal(h3s_step_send_response);
        lemma_kept_cids(old.h3s.conn, new.h3s.conn);
    }
}

/// So a connection whose polls took fresh logs, with no update waiting before and no `Add` after, routes every ID it did.
pub proof fn lemma_routes_grew(a: SpecQuicServer, z: SpecQuicServer, key: Seq<u8>)
    requires
        qs_resets_with(a, key),
        qs_resets_with(z, key),
        qs_clean(a),
        qs_clean(z),
        qlog(a).len() == 0,
        no_adds(qlog(z)),
        ids_held(a, z),
    ensures
        forall|x: Seq<u8>| #[trigger] qs_routed(a).contains(x) ==> qs_routed(z).contains(x),
{
    lemma_unfold_v_updates_spec(a.h3s.conn);
    lemma_unfold_v_updates_spec(z.h3s.conn);
    let (c, d) = (a.h3s.conn, z.h3s.conn);
    assert forall|x: Seq<u8>| #[trigger] qs_routed(a).contains(x) implies qs_routed(z).contains(x) by {
        lemma_routed_ours(c, x);
        if c.cids.issued_g.contains(x) {
            assert(id_known(a, x.push(0), x));
            assert(id_known(z, x.push(0), x));
            assert(x.push(0).len() != x.len());
            lemma_fresh_intro(d.cids.routed_g, d.cids.cid_updates);
            assert(d.cids.local_cids.issued().contains(x));
        }
        lemma_reset_routed(d, x);
    }
}

} // verus!
