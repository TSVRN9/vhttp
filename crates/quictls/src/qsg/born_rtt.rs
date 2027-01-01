//! A first datagram that ends the connection it opens (TLS refuses the handshake, say): what loss recovery holds then, if no packet
//! taken had a PATH_RESPONSE. It has sent nothing, so an ACK frame decides no step (`ld_unsent`), and its RTT estimate is the one it began with, so the closing period's probe timeout (RFC 9000
//! §10.2) is the initial one (RFC 9002 §6.2.2).
use vstd::prelude::*;

use super::cuts::*;
use super::born_side::lemma_born_state_side;
use super::rans::*;
use quic::aead::SpecKeyPair;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_held::log_ext;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_ran::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::born_logged;
use crate::api_spec::qs_view::*;
use crate::glue::TlsCall;
use quic::api::recovery::{rec_init, rtt_base, rtt_init, AckTp};
use crate::api_spec::qs_ran::ack_tp_in;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::evict::path_slot;
use quic::api_spec::passes::PassCx;
use quic::api_spec::p4d::SpecKeyPhase;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::ld_after::{lemma_before, lemma_frames_grew, lemma_idle_grew};
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_unsent::*;
use quic::api_spec::ld_path::calm;
use quic::api_spec::ld_run::*;
use quic::api_spec::ld_rtt::{lemma_rtt_like, rtt_like};
use quic::conn::conn_ld_ok;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::tp::TransportParams;

verus! {

/// No frame of `fs` is one that loss recovery takes an RTT sample from, or starts an estimate again for.
pub open spec fn rtt_quiet(fs: Seq<SpecFrame>) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> !((#[trigger] fs[j]) is Ack) && !(fs[j] is PathResponse)
}

/// ... of any packet `b` says was taken.
pub open spec fn quiet_log(b: Seq<TlsCall>) -> bool {
    forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i] matches TlsCall::Got { p, .. } ==> rtt_quiet(p.frames))
}

/// No frame of `fs` is a PATH_RESPONSE: what is left of `rtt_quiet` for a connection that sent nothing (`ld_unsent`).
pub open spec fn unprobed(fs: Seq<SpecFrame>) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> !((#[trigger] fs[j]) is PathResponse)
}

/// ... of any packet `b` says was taken.
pub open spec fn unprobed_log(b: Seq<TlsCall>) -> bool {
    forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i] matches TlsCall::Got { p, .. } ==> unprobed(p.frames))
}

pub proof fn lemma_quiet_unprobed(b: Seq<TlsCall>)
    requires
        quiet_log(b),
    ensures
        unprobed_log(b),
{
    assert forall|i: int| 0 <= i < b.len() implies (#[trigger] b[i] matches TlsCall::Got { p, .. } ==> unprobed(p.frames)) by {
        if let TlsCall::Got { p, .. } = b[i] {
            assert(rtt_quiet(p.frames));
        }
    }
}

proof fn lemma_quiet_ran(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, b, i, now),
        unprobed_log(b),
        unnumbered(o.now_state()),
        ld_ok(n),
    ensures
        ld_idle(o, n),
        unnumbered(n.now_state()),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() > i {
        let m = choose|m: LdRun| log_ran(o, m, b.drop_last(), i, now) && #[trigger] entry_ran(m, n, b.drop_last(), b.last(), now);
        assert(unprobed_log(b.drop_last())) by {
            assert forall|k: int| 0 <= k < b.drop_last().len() implies (#[trigger] b.drop_last()[k] matches TlsCall::Got { p, .. } ==> unprobed(p.frames)) by {
                assert(b.drop_last()[k] == b[k]);
            }
        }
        lemma_entry_grew(m, n, b.drop_last(), b.last(), now);
        lemma_grew_refl(m);
        lemma_before(m, m, n);
        lemma_quiet_ran(o, m, b.drop_last(), i, now);
        assert(b.last() == b[b.len() - 1]);
        if let TlsCall::Got { p, seen, .. } = b.last() {
            let xs = of_kind(p.kind, p.frames);
            assert forall|j: int| 0 <= j < xs.len() implies !((#[trigger] xs[j]).1 is PathResponse) by {
                assert(xs[j].1 == p.frames[j]);
            }
            lemma_unsent_frames(m, n, xs, now, ack_tp_in(b.drop_last().take(seen as int)));
        }
        lemma_idle_cat(o, m, n);
    }
    lemma_idle_next(o, n);
}

proof fn lemma_entry_grew(o: LdRun, n: LdRun, b: Seq<TlsCall>, e: TlsCall, now: u64)
    requires
        entry_ran(o, n, b, e, now),
    ensures
        n.grew(o),
{
    if let TlsCall::Got { p, seen, .. } = e {
        lemma_frames_grew(o, n, of_kind(p.kind, p.frames), now, ack_tp_in(b.take(seen as int)));
    } else {
        lemma_idle_grew(o, n);
    }
}

proof fn lemma_quiet_cut(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_cut(o, n, b, i, now),
        unprobed_log(b),
        unnumbered(o.now_state()),
        ld_ok(n),
    ensures
        ld_idle(o, n),
        unnumbered(n.now_state()),
{
    reveal(log_cut);
    let (j, m) = choose|j: int, m: LdRun| #[trigger] cut_at(o, n, b, i, now, j, m);
    let t = b.take(j);
    assert(unprobed_log(t)) by {
        assert forall|k: int| 0 <= k < t.len() implies (#[trigger] t[k] matches TlsCall::Got { p, .. } ==> unprobed(p.frames)) by {
            assert(t[k] == b[k]);
        }
    }
    lemma_tail_grew(m, n, b, j, now);
    lemma_grew_refl(m);
    lemma_before(m, m, n);
    lemma_quiet_ran(o, m, t, i, now);
    if j < b.len() {
        if let TlsCall::Got { p, seen, .. } = b[j] {
            let tp = ack_tp_in(t.take(seen as int));
            let xs = of_kind(p.kind, p.frames);
            reveal(ld_upto);
            assert forall|k: int| 0 <= k < xs.len() implies !((#[trigger] xs[k]).1 is PathResponse) by {
                assert(xs[k].1 == p.frames[k]);
            }
            assert(ld_upto(m, n, xs, now, tp)) by {
                reveal(ld_upto);
            }
            lemma_unsent_upto(m, n, xs, now, tp);
        }
    }
    lemma_idle_cat(o, m, n);
    lemma_idle_next(o, n);
}

/// What came after the entries before the `j`th went on from what they left.
proof fn lemma_tail_grew(m: LdRun, n: LdRun, b: Seq<TlsCall>, j: int, now: u64)
    requires
        0 <= j <= b.len(),
        if j == b.len() { ld_idle(m, n) } else { entry_cut(m, n, b.take(j), b[j], now) },
    ensures
        n.grew(m),
{
    if j == b.len() {
        lemma_idle_grew(m, n);
    } else if let TlsCall::Got { p, seen, .. } = b[j] {
        let xs = of_kind(p.kind, p.frames);
        let tp = ack_tp_in(b.take(j).take(seen as int));
        reveal(ld_upto);
        let f = choose|f: int| 0 <= f <= xs.len() && ld_frames(m, n, #[trigger] xs.take(f), now, tp);
        lemma_frames_grew(m, n, xs.take(f), now, tp);
    }
}

/// From `s1`, the server with the datagram's packets taken, TLS's step and the pump took loss recovery no step a frame decides.
proof fn lemma_born_rest(s1: SpecQuicServer, s2: SpecQuicServer, q: SpecQuicServer, now: u64, ev: Seq<AppEvent>)
    requires
        ran(s1, s2, now),
        within(s1, s2, now),
        cut(s1, s2, now),
        spent(s1, s2),
        qs_kp_glue(s2, q),
        qs_ensures_settle(s2, q, Seq::empty(), ev),
        !(q.h3s.conn.v_phase_spec() is Open),
        unprobed_log(q.log),
        unnumbered(s1.h3s.conn.ld.now_state()),
        conn_ld_ok(q.h3s.conn),
    ensures
        s1.h3s.conn.v_phase_spec() is Open ==> log_ext(s1.log, q.log) ==> ld_idle(s1.h3s.conn.ld, q.h3s.conn.ld),
        !(s1.h3s.conn.v_phase_spec() is Open) ==> ld_idle(s1.h3s.conn.ld, q.h3s.conn.ld),
{
    assert(cut(s2, q, now) && spent(s2, q)) by {
        reveal(h3s_step_pump);
        lemma_idle_refl(s2.h3s.conn.ld);
        assert(q.h3s.conn.ld == s2.h3s.conn.ld);
        lemma_cut_quiet(s2, q, now);
    }
    lemma_cut_trans(s1, s2, q, now);
    lemma_spent_trans(s1, s2, q);
    reveal(cut);
    reveal(spent);
    assert(ld_ok(q.h3s.conn.ld)) by {
        reveal(conn_ld_ok);
    }
    if s1.h3s.conn.v_phase_spec() is Open {
        lemma_quiet_cut(s1.h3s.conn.ld, q.h3s.conn.ld, q.log, s1.log.len(), clamped(now, s1.h3s.conn.now));
    }
}

/// `s1`, the server with the datagram's packets taken, and `s2`, it after TLS's step.
pub(super) proof fn lemma_born_mid(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    -> (m: (Seq<Option<SpecKeyPair>>, SpecConn, SpecQuicServer, SpecQuicServer))
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        accept_mid_kp(d, path, now, r, tp, q, ev, m.0, m.1, m.2, m.3),
{
    assert(exists|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2)) by {
        reveal(accepted_ok);
    }
    choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2)
}

/// ... and what that says of them.
pub(super) proof fn lemma_born_parts(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2),
    ensures
        born_logged(s1, d),
        s1.h3s.conn.ld.first == path_slot(path),
        ran(s1, s2, now),
        within(s1, s2, now),
        cut(s1, s2, now),
        spent(s1, s2),
        qs_kp_glue(s2, q),
        qs_ensures_settle(s2, q, Seq::empty(), ev),
        log_ext(s1.log, q.log),
{
    super::rans::lemma_accept_parts(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    super::went::lemma_one_born(d, path, now, r.conn, tp, k, c);
    assert(s1.h3s.conn.ld.first == path_slot(path)) by {
        reveal(quic::api_spec::ld_path::homed);
        assert(s1.h3s.conn == c);
    }
    lemma_cut_fed(s1, s2, now);
    crate::api_spec::qs_held::lemma_ext_trans(s1.log, s2.log, q.log);
}

proof fn lemma_quiet_prefix(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
        unprobed_log(b),
    ensures
        unprobed_log(a),
{
    reveal(log_ext);
    assert forall|i: int| 0 <= i < a.len() implies (#[trigger] a[i] matches TlsCall::Got { p, .. } ==> unprobed(p.frames)) by {
        assert(a[i] == b.take(a.len() as int)[i]);
    }
}

/// With its packets taken, the connection's history is from the start on its path, and no frame decided a step.
proof fn lemma_born_state(s: SpecQuicServer, d: Seq<u8>, z: PathId)
    requires
        born_logged(s, d),
        s.h3s.conn.ld.first == z,
        unprobed_log(s.log),
        conn_ld_ok(s.h3s.conn),
    ensures
        ld_idle(LdRun { first: z, steps: Seq::empty() }, s.h3s.conn.ld),
        unnumbered(s.h3s.conn.ld.now_state()),
{
    let c = s.h3s.conn;
    let a = seq![TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 }];
    reveal(born_logged);
    assert(ld_ok(c.ld)) by {
        reveal(conn_ld_ok);
    }
    let e = if c.v_phase_spec() is Open {
        let f = choose|f: u64| #[trigger] conn_ran(LdRun { first: f, steps: Seq::empty() }, c, a, s.log);
        let o = LdRun { first: f, steps: Seq::empty() };
        assert(unnumbered(o.now_state()));
        lemma_quiet_ran(o, c.ld, s.log, 1, c.v_now_spec());
        o
    } else {
        let o = choose|o: LdRun| o.steps.len() == 0 && #[trigger] log_cut(o, c.ld, s.log, 1, c.v_now_spec());
        assert(unnumbered(o.now_state()));
        lemma_quiet_cut(o, c.ld, s.log, 1, c.v_now_spec());
        o
    };
    assert(e.first == z) by {
        reveal(ld_idle);
    }
    assert(e == LdRun { first: z, steps: Seq::empty() }) by {
        assert(e.steps =~= Seq::empty());
    }
}

/// The history of a first datagram's connection that ended: from the start on its path, no step that a frame decides.
proof fn lemma_born_idle(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
        !(q.h3s.conn.v_phase_spec() is Open),
        unprobed_log(q.log),
    ensures
        ld_idle(LdRun { first: path_slot(path), steps: Seq::empty() }, q.h3s.conn.ld),
{
    assert(conn_ld_ok(q.h3s.conn)) by {
        reveal(accepted_ok);
    }
    let (k, c, s1, s2) = lemma_born_mid(d, path, now, r, tp, q, ev);
    lemma_born_parts(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_quiet_prefix(s1.log, q.log);
    lemma_born_unpack(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_born_state_side(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_born_ld(s1);
    lemma_born_state(s1, d, path_slot(path));
    lemma_born_rest(s1, s2, q, now, ev);
    lemma_idle_cat(LdRun { first: path_slot(path), steps: Seq::empty() }, s1.h3s.conn.ld, q.h3s.conn.ld);
}

/// The connection a first datagram opened and ended has the initial RTT estimate, if no packet taken had an ACK or a PATH_RESPONSE.
pub proof fn lemma_born_rtt(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
        !(q.h3s.conn.v_phase_spec() is Open),
        quiet_log(q.log),
    ensures
        conn_ld_ok(q.h3s.conn),
        q.h3s.conn.ld.now_state().v.rtt.contains_key(path_slot(path)),
        q.h3s.conn.ld.now_state().v.rtt[path_slot(path)].smoothed == rtt_init().smoothed,
        q.h3s.conn.ld.now_state().v.rtt[path_slot(path)].var == rtt_init().var,
{
    lemma_quiet_unprobed(q.log);
    lemma_born_rtt_unsent(d, path, now, r, tp, q, ev);
}

/// ... also if some had an ACK: it has sent nothing, so none of them gives a sample (RFC 9002 §5.1).
pub proof fn lemma_born_rtt_unsent(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
        !(q.h3s.conn.v_phase_spec() is Open),
        unprobed_log(q.log),
    ensures
        conn_ld_ok(q.h3s.conn),
        q.h3s.conn.ld.now_state().v.rtt.contains_key(path_slot(path)),
        q.h3s.conn.ld.now_state().v.rtt[path_slot(path)].smoothed == rtt_init().smoothed,
        q.h3s.conn.ld.now_state().v.rtt[path_slot(path)].var == rtt_init().var,
{
    assert(conn_ld_ok(q.h3s.conn)) by {
        reveal(accepted_ok);
    }
    lemma_born_idle(d, path, now, r, tp, q, ev);
    let (h, z) = (q.h3s.conn.ld, path_slot(path));
    assert(ld_ok(h)) by {
        reveal(conn_ld_ok);
    }
    assert(h.first == z && forall|i: int| 0 <= i < h.steps.len() ==> no_frames((#[trigger] h.steps[i]).act)) by {
        reveal(ld_idle);
    }
    assert(h.at(0) == ld_init(z));
    assert(ld_init(z).v == rec_init(z));
    lemma_rtt_like(h, 0, h.steps.len() as int, z);
}

/// What TLS's step keeps of the connection and the log.
#[verifier::spinoff_prover]
proof fn lemma_tls_step_kept(s1: SpecQuicServer, s2: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        qs_ensures_tls_step(s1, s2, now, r, max),
    ensures
        s2.h3s.conn.v_out_log() == s1.h3s.conn.v_out_log(),
        s2.h3s.conn.rx_log == s1.h3s.conn.rx_log,
        crate::api_spec::qs_heard::log_by(s1.log, s2.log, None, r.tls),
        quic::conn::conn_cids_by(s1.h3s.conn, s2.h3s.conn, qs_rand_cids(r)),
{
    hide(qs_ensures_feed);
    assert(v_fed_kept(s2.h3s.conn, s1.h3s.conn));
}

/// What the settling keeps of them.
#[verifier::spinoff_prover]
proof fn lemma_settle_kept(s2: SpecQuicServer, q: SpecQuicServer, ev: Seq<AppEvent>, r: SpecRand)
    requires
        qs_kp_glue(s2, q),
        qs_ensures_settle(s2, q, Seq::empty(), ev),
    ensures
        q.log == s2.log,
        q.h3s.conn.v_out_log() == s2.h3s.conn.v_out_log(),
        q.h3s.conn.rx_log == s2.h3s.conn.rx_log,
        quic::conn::conn_cids_by(s2.h3s.conn, q.h3s.conn, qs_rand_cids(r)),
{
    reveal(h3s_step_pump);
    crate::cids::lemma_settle_cids(s2, q, Seq::empty(), ev);
}

/// `b` came of the accepted connection `c` by calls that take no packet.
#[verifier::spinoff_prover]
proof fn lemma_born_kept(s1: SpecQuicServer, s2: SpecQuicServer, q: SpecQuicServer, now: u64, r: SpecRand, max: nat, ev: Seq<AppEvent>)
    requires
        qs_ensures_tls_step(s1, s2, now, r, max),
        qs_kp_glue(s2, q),
        qs_ensures_settle(s2, q, Seq::empty(), ev),
    ensures
        quic::conn::conn_cids_by(s1.h3s.conn, q.h3s.conn, qs_rand_cids(r)),
        q.h3s.conn.v_out_log() == s1.h3s.conn.v_out_log(),
        q.h3s.conn.rx_log == s1.h3s.conn.rx_log,
        crate::api_spec::qs_heard::log_by(s1.log, q.log, None, r.tls),
{
    hide(qs_ensures_tls_step);
    hide(qs_ensures_settle);
    hide(qs_kp_glue);
    hide(quic::conn::conn_cids_by);
    lemma_tls_step_kept(s1, s2, now, r, max);
    lemma_settle_kept(s2, q, ev, r);
    quic::conn::lemma_cids_by_trans(s1.h3s.conn, s2.h3s.conn, q.h3s.conn, qs_rand_cids(r));
}

proof fn lemma_cids_ends(a: SpecConn, b: SpecConn, ks: Seq<Seq<u8>>)
    requires
        quic::conn::conn_cids_by(a, b, ks),
    ensures
        quic::conn::conn_why_kept(a, b),
        quic::conn::conn_tail_ended(a, b),
{
}

/// An open `s1` with no packet refused and every frame judged: so is what came of it by calls that take no packet.
#[verifier::spinoff_prover]
proof fn lemma_born_clean_on(s1: SpecQuicServer, q: SpecQuicServer, r: SpecRand)
    requires
        crate::api_spec::tls_broke::born_clean(s1),
        s1.h3s.conn.v_phase_spec() is Open,
        crate::api_spec::qs_heard::log_by(s1.log, q.log, None, r.tls),
        quic::conn::conn_why_kept(s1.h3s.conn, q.h3s.conn),
        q.h3s.conn.v_out_log() == s1.h3s.conn.v_out_log(),
        q.h3s.conn.rx_log == s1.h3s.conn.rx_log,
    ensures
        crate::api_spec::qs_link::none_refused(q.log),
        quic::rfc_conn::all_judged(quic::rfc_conn::ends_of(q.h3s.conn), q.h3s.conn.rx_log, q.h3s.conn.out_log),
{
    let (a, b) = (s1.h3s.conn, q.h3s.conn);
    assert(crate::api_spec::qs_link::none_refused(q.log)) by {
        reveal(crate::api_spec::qs_link::none_refused);
        reveal(crate::api_spec::qs_heard::log_by);
        reveal(log_ext);
        assert forall|i: int| 0 <= i < q.log.len() implies !(#[trigger] q.log[i] is Bad) by {
            if i < s1.log.len() {
                assert(q.log.take(s1.log.len() as int)[i] == q.log[i]);
                assert(s1.log[i] == q.log[i]);
                assert(!(s1.log[i] is Bad));
            }
        }
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_client_scid_spec(a);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_client_scid_spec(b);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(a);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(b);
}

/// The period that the datagram's close began, when TLS had read nothing.
#[verifier::spinoff_prover]
proof fn lemma_born_period(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c0: SpecConn,
    c: SpecConn, s1: SpecQuicServer, q: SpecQuicServer, f: nat)
    requires
        quic::api_spec::pipe_step::accept_mid(d, path, now, r.conn, tp, k, c0, c, f),
        c0.now <= now,
        born_logged(s1, d),
        s1.h3s.conn == c,
        c.ld.first == path_slot(path),
        unprobed_log(s1.log),
        quic::conn::conn_ld_ok(c),
        !(c.v_phase_spec() is Open),
        !c.v_peer_tp_known_spec(),
        c.v_has_path(path),
        quic::conn::conn_tail_ended(c, q.h3s.conn),
        q.h3s.conn.v_phase_spec() is Closing || q.h3s.conn.v_phase_spec() is Draining,
    ensures
        q.h3s.conn.lc.lc.deadline_spec() matches Some(x) && x >= quic::lifecycle::spec_sat_add(now,
            quic::lifecycle::spec_sat3(rtt_base(rtt_init(), 25_000, PacketKind::OneRtt))),
{
    assert(ld_idle(LdRun { first: path_slot(path), steps: Seq::empty() }, c.ld)) by {
        lemma_born_state(s1, d, path_slot(path));
    }
    assert(c.v_pto_spec() >= rtt_base(rtt_init(), 25_000, PacketKind::OneRtt)) by {
        lemma_born_pto(c, path);
    }
    assert(quic::conn::conn_shut_now(c0, c) && c.now >= now && c0.v_phase_spec() is Open) by {
        lemma_born_shut_now(d, path, now, r, tp, k, c0, c, f);
    }
    lemma_born_deadline(c0, c, q.h3s.conn, now, rtt_base(rtt_init(), 25_000, PacketKind::OneRtt));
}

/// What the datagram's step says of the period.
#[verifier::spinoff_prover]
proof fn lemma_born_shut_now(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c0: SpecConn,
    c: SpecConn, f: nat)
    requires
        quic::api_spec::pipe_step::accept_mid(d, path, now, r.conn, tp, k, c0, c, f),
        c0.now <= now,
    ensures
        quic::conn::conn_shut_now(c0, c),
        c.now >= now,
        c0.v_phase_spec() is Open,
{
    hide(quic::api_spec::conn_step::conn_step_on_datagram);
    hide(quic::api_spec::conn_step::conn_step_accept);
    hide(quic::protect::rfc_open_datagram);
    hide(quic::conn::conn_shut_now);
    let rx = quic::protect::rfc_open_datagram(d, quic::pipeline::rx_keys(k, false), seq![None, None, None]);
    let failed = quic::api_spec::p4d_pipe::accept_failed(d, k);
    let (m, kp, nn) = choose|m: SpecConn, kp: Option<SpecKeyPhase>, nn: SpecKeyPair| quic::api_spec::conn_step::conn_step_on_datagram(c0, m, path,
        d.len() as usize, rx.packets, rx.error, now, r.conn) && quic::api::conn::conn_inv(m)
        && #[trigger] quic::api_spec::passes::passes(quic::api_spec::pipe_step::accept_cx(d, path, now, r.conn, k, nn), m, rx.end, None, failed, c, kp, f);
    crate::shut::lemma_shut_first(c0, m, path, d.len() as usize, rx.packets, rx.error, now, r.conn);
    crate::shut::lemma_shut_passes(c0, quic::api_spec::pipe_step::accept_cx(d, path, now, r.conn, k, nn), m, rx.end, None, failed, c, kp, f);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(c0);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(c);
}

/// A connection that stopped being open and then went on unheard keeps the end it was given.
#[verifier::spinoff_prover]
proof fn lemma_born_deadline(c0: SpecConn, c: SpecConn, q: SpecConn, now: u64, floor: u64)
    requires
        quic::conn::conn_shut_now(c0, c),
        c0.v_phase_spec() is Open,
        !(c.v_phase_spec() is Open),
        c.now >= now,
        c.v_pto_spec() >= floor,
        quic::conn::conn_tail_ended(c, q),
        q.v_phase_spec() is Closing || q.v_phase_spec() is Draining,
    ensures
        q.lc.lc.deadline_spec() matches Some(x) && x >= quic::lifecycle::spec_sat_add(now, quic::lifecycle::spec_sat3(floor)),
{
}

/// The probe timeout of a connection that sampled no round trip and has no parameters of the client's.
proof fn lemma_born_pto(c: SpecConn, path: PathId)
    requires
        quic::conn::conn_ld_ok(c),
        ld_idle(LdRun { first: path_slot(path), steps: Seq::empty() }, c.ld),
        c.v_has_path(path),
        !c.v_peer_tp_known_spec(),
    ensures
        c.v_pto_spec() >= rtt_base(rtt_init(), 25_000, PacketKind::OneRtt),
{
    let z = path_slot(path);
    let h = c.ld;
    assert(ld_ok(h)) by {
        reveal(conn_ld_ok);
    }
    assert(h.first == z && forall|i: int| 0 <= i < h.steps.len() ==> no_frames((#[trigger] h.steps[i]).act)) by {
        reveal(ld_idle);
    }
    assert(h.at(0) == ld_init(z));
    assert(ld_init(z).v == rec_init(z));
    lemma_rtt_like(h, 0, h.steps.len() as int, z);
    reveal(conn_ld_ok);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_pto_spec(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_mad_spec(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_tp_known_spec(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(c, path);
    let ids = c.paths.paths.ids();
    let i = choose|i: int| 0 <= i < ids.len() && ids[i] == path;
    let slots = quic::api_spec::evict::slots(ids);
    assert(slots[i] == z);
    quic::conn::lemma_pto_max_ge(h.now_state().v, slots, c.v_peer_mad_spec(), i);
}

/// What `accept_mid_kp` says of them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_born_unpack(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2),
    ensures
        born_told(d, path, now, r, tp, q, ev, k, c, s1, s2),
{
    reveal(accept_mid_kp);
}

/// ... and of the steps after it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_born_step_side(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        born_told(d, path, now, r, tp, q, ev, k, c, s1, s2),
    ensures
        qs_ensures_tls_step(s1, s2, now, r, d.len()),
        qs_kp_glue(s2, q),
        qs_ensures_settle(s2, q, Seq::empty(), ev),
{
    hide(qs_ensures_tls_step);
    hide(qs_ensures_settle);
    hide(qs_kp_glue);
    reveal(born_told);
}

/// The connection before the datagram's step, and the path its loss recovery started on.
#[verifier::spinoff_prover]
proof fn lemma_born_c0(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer) -> (z: (SpecConn, nat))
    requires
        born_told(d, path, now, r, tp, q, ev, k, c, s1, s2),
    ensures
        quic::api_spec::pipe_step::accept_mid(d, path, now, r.conn, tp, k, z.0, c, z.1),
        z.0.now <= now,
        !c.v_peer_tp_known_spec(),
        c.v_has_path(path),
        c.ld.first == path_slot(path),
{
    hide(quic::api_spec::pipe_step::accept_mid);
    lemma_born_state_side(d, path, now, r, tp, q, ev, k, c, s1, s2);
    super::went::lemma_one_born(d, path, now, r.conn, tp, k, c);
    assert(c.ld.first == path_slot(path)) by {
        reveal(quic::api_spec::ld_path::homed);
    }
    let c0 = crate::cids::lemma_accept_pipe(d, path, now, r.conn, tp, k, c);
    let f = choose|f: nat| #[trigger] quic::api_spec::pipe_step::accept_mid(d, path, now, r.conn, tp, k, c0, c, f);
    lemma_born_conn(d, path, now, r, tp, k, c0, c, f);
    (c0, f)
}

/// The accepted connection has its path, and no parameters of the client's yet.
#[verifier::spinoff_prover]
proof fn lemma_born_conn(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c0: SpecConn,
    c: SpecConn, f: nat)
    requires
        quic::api_spec::pipe_step::accept_mid(d, path, now, r.conn, tp, k, c0, c, f),
    ensures
        !c.v_peer_tp_known_spec(),
        c.v_has_path(path),
{
    hide(quic::protect::rfc_open_datagram);
    let rx = quic::protect::rfc_open_datagram(d, quic::pipeline::rx_keys(k, false), seq![None, None, None]);
    let first = if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 };
    let failed = quic::api_spec::p4d_pipe::accept_failed(d, k);
    let (m, kp, nn) = choose|m: SpecConn, kp: Option<SpecKeyPhase>, nn: SpecKeyPair| quic::api_spec::conn_step::conn_step_on_datagram(c0, m, path,
        d.len() as usize, rx.packets, rx.error, now, r.conn) && quic::api::conn::conn_inv(m)
        && #[trigger] quic::api_spec::passes::passes(quic::api_spec::pipe_step::accept_cx(d, path, now, r.conn, k, nn), m, rx.end, None, failed, c, kp, f);
    assert(quic::api_spec::conn_step::conn_step_accept(first, d.len() as usize, path, now, r.conn, tp, Some(c0)));
    assert(!c0.v_peer_tp_known_spec() && c0.paths.paths.has(path));
    assert(quic::api_spec::conn_step::frame_on_datagram(c0, m) && quic::api_spec::conn_paths::conn_paths_within(c0, m, path));
    assert(m.paths.paths.has(path));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_tp_known_spec(c0);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_tp_known_spec(m);
    lemma_born_passed(quic::api_spec::pipe_step::accept_cx(d, path, now, r.conn, k, nn), m, rx.end, None, failed, c, kp, f);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(c, path);
}

/// The passes after the first keep both.
#[verifier::spinoff_prover]
proof fn lemma_born_passed(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, g: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, g1: nat)
    requires
        quic::api_spec::passes::passes(w, m, off, kp, g, n, kp1, g1),
        !m.v_peer_tp_known_spec(),
        m.paths.paths.has(w.path),
    ensures
        !n.v_peer_tp_known_spec(),
        n.paths.paths.has(w.path),
{
    let inv = |x: SpecConn| !x.v_peer_tp_known_spec() && x.paths.paths.has(w.path);
    assert forall|a: SpecConn, z: nat, kk: Option<SpecKeyPhase>, h: nat, b: SpecConn| inv(a)
        && #[trigger] quic::api_spec::passes::pass_at(w, a, z, kk, h, b) implies inv(b) by {
        assert(quic::api_spec::conn_step::frame_on_datagram(a, b) && quic::api_spec::conn_paths::conn_paths_within(a, b, w.path));
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_tp_known_spec(a);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_tp_known_spec(b);
    }
    quic::api_spec::passes::lemma_passes_keep(w, m, off, kp, g, n, kp1, g1, inv);
}

/// What the steps after the datagram's kept of the state it left.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_born_same(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        born_told(d, path, now, r, tp, q, ev, k, c, s1, s2),
    ensures
        quic::conn::conn_cids_by(s1.h3s.conn, q.h3s.conn, qs_rand_cids(r)),
        q.h3s.conn.v_out_log() == s1.h3s.conn.v_out_log(),
        q.h3s.conn.rx_log == s1.h3s.conn.rx_log,
        crate::api_spec::qs_heard::log_by(s1.log, q.log, None, r.tls),
{
    hide(qs_ensures_tls_step);
    hide(qs_ensures_settle);
    hide(qs_kp_glue);
    hide(quic::conn::conn_cids_by);
    lemma_born_step_side(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_born_kept(s1, s2, q, now, r, d.len(), ev);
}

proof fn lemma_born_ld(v: SpecQuicServer)
    requires
        crate::api_spec::tls_broke::born_clean(v),
    ensures
        quic::conn::conn_ld_ok(v.h3s.conn),
{
    hide(quic::rfc_conn::all_judged);
}

/// The case of one the datagram left open.
#[verifier::spinoff_prover]
proof fn lemma_born_open(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        born_told(d, path, now, r, tp, q, ev, k, c, s1, s2),
        c.v_phase_spec() is Open,
    ensures
        crate::api_spec::qs_link::none_refused(q.log),
        quic::rfc_conn::all_judged(quic::rfc_conn::ends_of(q.h3s.conn), q.h3s.conn.rx_log, q.h3s.conn.out_log),
{
    hide(quic::rfc_conn::all_judged);
    hide(quic::conn::conn_cids_by);
    lemma_born_state_side(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_born_same(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_cids_ends(c, q.h3s.conn, qs_rand_cids(r));
    lemma_born_clean_on(s1, q, r);
}

/// ... and of one it closed.
#[verifier::spinoff_prover]
proof fn lemma_born_closed(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        born_told(d, path, now, r, tp, q, ev, k, c, s1, s2),
        unprobed_log(q.log),
        !(c.v_phase_spec() is Open),
        q.h3s.conn.v_phase_spec() is Closing || q.h3s.conn.v_phase_spec() is Draining,
    ensures
        q.h3s.conn.lc.lc.deadline_spec() matches Some(x) && x >= quic::lifecycle::spec_sat_add(now,
            quic::lifecycle::spec_sat3(rtt_base(rtt_init(), 25_000, PacketKind::OneRtt))),
{
    hide(quic::conn::conn_cids_by);
    hide(quic::api_spec::pipe_step::accept_mid);
    hide(crate::api_spec::tls_broke::born_clean);
    hide(unprobed_log);
    hide(quic::conn::conn_why_kept);
    hide(quic::conn::conn_tail_ended);
    lemma_born_state_side(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_born_ld(s1);
    lemma_born_same(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_cids_ends(c, q.h3s.conn, qs_rand_cids(r));
    let (c0, f) = lemma_born_c0(d, path, now, r, tp, q, ev, k, c, s1, s2);
    assert(unprobed_log(s1.log)) by {
        lemma_born_prefix(s1.log, q.log, r);
    }
    lemma_born_period(d, path, now, r, tp, k, c0, c, s1, q, f);
}

proof fn lemma_born_prefix(a: Seq<TlsCall>, b: Seq<TlsCall>, r: SpecRand)
    requires
        crate::api_spec::qs_heard::log_by(a, b, None, r.tls),
        unprobed_log(b),
    ensures
        unprobed_log(a),
{
    reveal(crate::api_spec::qs_heard::log_by);
    lemma_quiet_prefix(a, b);
}

/// The connection `c` that the client's first datagram left, before TLS read any of it (RFC 9000 §10.2): if it was open, no packet of the
/// datagram was refused and no frame taken had to end it; and else the closing or draining period that began is three times a probe timeout
/// with the initial round trip and the default max_ack_delay, whatever TLS reads after.
#[verifier::spinoff_prover]
pub proof fn lemma_born_first(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    -> (open: bool)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
        unprobed_log(q.log),
    ensures
        open ==> crate::api_spec::qs_link::none_refused(q.log) && quic::rfc_conn::all_judged(quic::rfc_conn::ends_of(q.h3s.conn), q.h3s.conn.rx_log,
            q.h3s.conn.out_log),
        !open && (q.h3s.conn.v_phase_spec() is Closing || q.h3s.conn.v_phase_spec() is Draining) ==> (q.h3s.conn.lc.lc.deadline_spec() matches Some(x)
            && x >= quic::lifecycle::spec_sat_add(now, quic::lifecycle::spec_sat3(rtt_base(rtt_init(), 25_000, PacketKind::OneRtt)))),
{
    hide(quic::rfc_conn::all_judged);
    hide(unprobed_log);
    let (k, c, s1, s2) = lemma_born_mid(d, path, now, r, tp, q, ev);
    lemma_born_unpack(d, path, now, r, tp, q, ev, k, c, s1, s2);
    let open = c.v_phase_spec() is Open;
    if open {
        lemma_born_open(d, path, now, r, tp, q, ev, k, c, s1, s2);
    } else if q.h3s.conn.v_phase_spec() is Closing || q.h3s.conn.v_phase_spec() is Draining {
        lemma_born_closed(d, path, now, r, tp, q, ev, k, c, s1, s2);
    }
    open
}

} // verus!
