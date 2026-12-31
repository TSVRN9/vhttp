//! What the packets of one call made loss recovery do (master clauses B7 and B8): `receive` and the stash's refeed in a pump
//! take the ACK frames of exactly the packets they enter in the log, in order, at the call's time (`log_ran`); `accept` does
//! from a fresh history. TLS's steps and h3's take none.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::api_spec::qs_ensures::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use crate::api_spec::qs_step::*;
#[allow(unused_imports)]
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use h3::message::SpecResponse;
#[allow(unused_imports)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api::conn::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_on::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_now_spec, lemma_unfold_v_phase_spec};
#[allow(unused_imports)]
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::sents;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::sent_more;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{open_next_kp, pass_at, pass_due, passes, PassCx};
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::accept_datagram_step;
#[cfg(verus_keep_ghost)]
use quic::conn::conn_accept_ld;
#[allow(unused_imports)]
use quic::datagram::{PathId, SpecOutDatagram};
#[allow(unused_imports)]
use quic::h3_server_api::SendError;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use quic::route::CidUpdate;
#[allow(unused_imports)]
use quic::tp::TransportParams;
#[allow(unused_imports)]
use tls::flight::Level;

#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::{is_tls, no_rx};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::{lemma_ext_trans, log_ext};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_marks::{lemma_renewed_on, renewed};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quic::path::Paths;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_taken::{born_logged, rx_logged};
#[allow(unused_imports)]
use crate::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::ld_on;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, LdRun};
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::{lemma_logged_between, rx_timed};
#[cfg(verus_keep_ghost)]
use crate::cids::{accept_rx, lemma_accept_by};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::accept_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::accept_failed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::pass_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::SpecKeyPhase;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::lemma_passes_keep;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_pass;

verus! {

/// From `a` to `b`, still open, by one call at `t`: loss recovery took the ACK frames of the packets entered in the log
/// between, and no other.
pub open spec fn ran(a: SpecQuicServer, b: SpecQuicServer, t: u64) -> bool {
    b.h3s.conn.v_phase_spec() is Open ==> {
        &&& a.h3s.conn.v_phase_spec() is Open
        &&& log_ext(a.log, b.log)
        &&& log_ran(a.h3s.conn.ld, b.h3s.conn.ld, b.log, a.log.len(), clamped(t, a.h3s.conn.now))
        // RFC 9002 §7.7: a packet processed gives a new burst, and nothing else does.
        &&& (b.h3s.conn.rs is Some) == (a.h3s.conn.rs is Some)
        &&& b.h3s.conn.rs is Some && got_new(a.log, b.log) ==> renewed(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int)
        &&& b.h3s.conn.rs is Some && !got_new(a.log, b.log) ==> !renewed(b.h3s.conn.ld, a.h3s.conn.ld.steps.len() as int)
        // RFC 9000 §10.1: the packets it processed came at its time.
        &&& rx_timed(a.h3s.conn, b.h3s.conn, clamped(t, a.h3s.conn.now))
    }
}

/// The clock went on from `a`'s, to the call's time `t` at the latest.
pub open spec fn within(a: SpecQuicServer, b: SpecQuicServer, t: u64) -> bool {
    b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.now <= b.h3s.conn.now <= clamped(t, a.h3s.conn.now)
}

pub proof fn lemma_ran_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer, t: u64)
    requires
        ran(a, b, t),
        within(a, b, t),
        ran(b, c, t),
    ensures
        ran(a, c, t),
        within(b, c, t) ==> within(a, c, t),
{
    if c.h3s.conn.v_phase_spec() is Open {
        lemma_ext_trans(a.log, b.log, c.log);
        assert(a.log.len() <= b.log.len() <= c.log.len() && c.log.take(b.log.len() as int) =~= b.log) by {
            reveal(log_ext);
        }
        lemma_ran_cat(a.h3s.conn.ld, b.h3s.conn.ld, c.h3s.conn.ld, b.log, c.log, a.log.len(), clamped(t, a.h3s.conn.now));
        let (x, y, z) = (a.h3s.conn.ld, b.h3s.conn.ld, c.h3s.conn.ld);
        lemma_ran_grew(x, y, b.log, a.log.len(), clamped(t, a.h3s.conn.now));
        lemma_ran_grew(y, z, c.log, b.log.len(), clamped(t, b.h3s.conn.now));
        assert(x.steps.len() <= y.steps.len()) by {
            reveal(LdRun::grew);
        }
        if c.h3s.conn.rs is Some && got_new(a.log, c.log) {
            if got_new(a.log, b.log) {
                lemma_renewed_on(y, z, x.steps.len() as int, x.steps.len() as int);
            } else {
                assert(got_new(b.log, c.log)) by {
                    reveal(got_new);
                    let i = choose|i: int| a.log.len() <= i < c.log.len() && (#[trigger] c.log[i]) is Got;
                    if i < b.log.len() {
                        assert(c.log.take(b.log.len() as int)[i] == b.log[i]);
                    }
                }
                quic::api_spec::ld_run::lemma_grew_refl(z);
                lemma_renewed_on(z, z, y.steps.len() as int, x.steps.len() as int);
            }
        } else if c.h3s.conn.rs is Some {
            assert(!got_new(a.log, b.log) && !got_new(b.log, c.log)) by {
                reveal(got_new);
                if got_new(a.log, b.log) {
                    let i = choose|i: int| a.log.len() <= i < b.log.len() && (#[trigger] b.log[i]) is Got;
                    assert(c.log.take(b.log.len() as int)[i] == c.log[i]);
                }
            }
            quic::api_spec::ld_marks::lemma_unrenewed_cat(y, z, x.steps.len() as int);
        }
    }
}

/// Entries of TLS's alone, and steps no frame decides.
proof fn lemma_ran_tls(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        ld_idle(o, n),
        forall|j: int| i <= j < b.len() ==> is_tls(#[trigger] b[j]),
    ensures
        log_ran(o, n, b, i, now),
    decreases b.len(),
{
    if b.len() > i {
        let c = b.drop_last();
        assert forall|j: int| i <= j < c.len() implies is_tls(#[trigger] c[j]) by {
            assert(c[j] == b[j]);
        }
        lemma_ran_tls(o, n, c, i, now);
        lemma_idle_refl(n);
        assert(is_tls(b[b.len() - 1]));
        assert(entry_ran(n, n, c, b.last(), now));
    }
    reveal_with_fuel(log_ran, 1);
}

/// A step that enters no packet and in which nothing is acknowledged or lost.
proof fn lemma_ran_quiet(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        no_rx(a.log, b.log),
        b.h3s.conn.v_phase_spec() is Open ==> b.h3s.conn.rx_log == a.h3s.conn.rx_log,
        b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open && ld_shed(a.h3s.conn.ld, b.h3s.conn.ld) && (b.h3s.conn.rs is Some) == (
        a.h3s.conn.rs is Some),
    ensures
        ran(a, b, t),
{
    if b.h3s.conn.v_phase_spec() is Open {
        reveal(no_rx);
        lemma_shed_idle(a.h3s.conn.ld, b.h3s.conn.ld);
        quic::api_spec::ld_marks::lemma_unrenewed_shed(a.h3s.conn.ld, b.h3s.conn.ld);
        reveal(got_new);
        lemma_ran_tls(a.h3s.conn.ld, b.h3s.conn.ld, b.log, a.log.len(), clamped(t, a.h3s.conn.now));
    }
}

/// `v_fed_kept`'s steps: TLS's and the glue's.
pub(super) proof fn lemma_ran_fed(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        no_rx(a.log, b.log),
        v_fed_kept(b.h3s.conn, a.h3s.conn),
    ensures
        ran(a, b, t),
        within(a, b, t),
{
    if b.h3s.conn.v_phase_spec() is Open {
        reveal(quic::api_spec::conn_on::conn_on);
    }
    lemma_ran_quiet(a, b, t);
}

/// The pipeline's pass of a datagram.
proof fn lemma_ran_pass(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, t: u64)
    requires
        rx_logged(a, b, d),
        b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open && (b.h3s.conn.now == clamped(t, a.h3s.conn.now)
            || b.h3s.conn == a.h3s.conn && b.log == a.log) && (b.h3s.conn.rs is Some) == (a.h3s.conn.rs is Some) && rx_timed(
            a.h3s.conn, b.h3s.conn, clamped(t, a.h3s.conn.now)),
    ensures
        ran(a, b, t),
        within(a, b, t),
{
    super::logrx::lemma_rx_ext(a, b, d);
    if b.h3s.conn.v_phase_spec() is Open {
        if b.h3s.conn.now == clamped(t, a.h3s.conn.now) {
            lemma_unfold_v_now_spec(b.h3s.conn);
            reveal(rx_logged);
        } else {
            lemma_shed_refl(a.h3s.conn.ld);
            crate::api_spec::qs_acts::lemma_no_rx_refl(a.log);
            lemma_ran_quiet(a, b, t);
        }
    }
}

/// `settle`, after AEAD_LIMIT_REACHED's check: no step at all on a connection still open.
proof fn lemma_ran_settle(s: SpecQuicServer, c: SpecQuicServer, m: SpecQuicServer, n: SpecQuicServer, now: u64, t: u64, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_aead_close(s, c, now),
        m == (SpecQuicServer { stash: m.stash, ..c }),
        qs_ensures_settle(m, n, a0, a1),
    ensures
        ran(s, n, t),
{
    reveal(h3s_step_pump);
    crate::api_spec::qs_acts::lemma_no_rx_refl(s.log);
    lemma_shed_refl(s.h3s.conn.ld);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_kept(n.h3s.conn, c.h3s.conn);
    lemma_ran_quiet(s, n, t);
}

/// A refeed.
pub(super) proof fn lemma_ran_refeed(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
        // a refeed that did nothing, or one in a call that has moved the clock already
        b.h3s.conn == a.h3s.conn ==> b.log == a.log || a.h3s.conn.now >= now,
    ensures
        ran(a, b, now),
        within(a, b, now),
{
    let (c0, c1) = (a.h3s.conn, b.h3s.conn);
    assert(c1.v_phase_spec() is Open ==> c0.v_phase_spec() is Open && (c1.now == clamped(now, c0.now) || c1 == c0) && (c1.rs is Some) == (c0.rs is Some)
        && rx_timed(c0, c1, clamped(now, c0.now))) by {
        reveal(h3s_step_refeed_kp);
        let rx = rx_of_kp(c0, seq![None, None, a.keys[2]], a.kp, a.failed_lh, qs_nn(a), d, now).0;
        if c1 != c0 {
            lemma_logged_between(c0, c1, path, quic::api_spec::pipe_step::again_len(c0, path, d), now, rx.packets, rx.error);
            lemma_timed_datagram(c0, c1, path, quic::api_spec::pipe_step::again_len(c0, path, d), rx.packets, rx.error, now, rand);
            quic::api_spec::ld_marks::lemma_rs_datagram(c0, c1, path, quic::api_spec::pipe_step::again_len(c0, path, d), rx.packets, rx.error, now, rand);
            lemma_unfold_v_now_spec(c0);
            lemma_unfold_v_now_spec(c1);
        }
    }
    lemma_ran_pass(a, b, d, now);
}

/// `receive`'s refeed and the feed after it.
pub(super) proof fn lemma_ran_again(s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, max: nat)
    requires
        h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh),
        rx_logged(s2, s2b, d),
        s2b.h3s.conn == s2.h3s.conn ==> s2b.log == s2.log || s2.h3s.conn.now >= now,
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, max, ok, w, wb),
        qs_kp_glue(s2b, s3),
    ensures
        ran(s2, s3, now),
        within(s2, s3, now),
{
    lemma_ran_refeed(s2, s2b, d, path, now, r.refeed);
    lemma_ran_fed(s2b, s3, now);
    lemma_ran_trans(s2, s2b, s3, now);
}

/// `receive`.
#[verifier::spinoff_prover]
pub proof fn lemma_ran_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        ran(old, new, now),
{
    assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
        reveal(receive_step);
    }
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_ran_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

#[verifier::spinoff_prover]
proof fn lemma_ran_mid(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        ran(old, new, now),
{
    lemma_ran_first(old, s1, d, path, now, r.conn);
    lemma_ran_fed(s1, s2, now);
    lemma_ran_trans(old, s1, s2, now);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        if s2.h3s.conn.v_phase_spec() is Open {
            lemma_ran_again(s2, s2b, s3, d, path, now, r, feed_max(d));
        } else {
            lemma_ran_ended(s2, s2b, s3, d, path, now, r, feed_max(d));
        }
        lemma_ran_trans(old, s2, s3, now);
    }
    lemma_ran_settle(s3, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, now, now, Seq::empty(), ev);
    lemma_ran_trans(old, s3, new, now);
}

/// The connection's clock is at `t`; while it is open so was `o`, with the same recovery or none, and what it has processed since is
/// stamped `t`.
spec fn ran_timed(o: SpecConn, x: SpecConn, t: u64) -> bool {
    &&& x.v_now_spec() == t
    &&& x.v_phase_spec() is Open ==> o.v_phase_spec() is Open && (x.rs is Some) == (o.rs is Some) && rx_timed(o, x, t)
}

/// `on_datagram`'s pass.
proof fn lemma_first_timed(o: SpecConn, m: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<quic::datagram::SpecPlain>,
    err: Option<(u64, quic::datagram::SpecPlain)>, rand: Seq<u8>)
    requires
        quic::api_spec::conn_step::conn_step_on_datagram(o, m, path, len, ps, err, now, rand),
    ensures
        ran_timed(o, m, clamped(now, o.v_now_spec())),
{
    lemma_logged_between(o, m, path, len, now, ps, err);
    lemma_timed_datagram(o, m, path, len, ps, err, now, rand);
    quic::api_spec::ld_marks::lemma_rs_datagram(o, m, path, len, ps, err, now, rand);
}

/// One further pass, at the same time.
#[verifier::spinoff_prover]
proof fn lemma_pass_timed(o: SpecConn, a: SpecConn, b: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<quic::datagram::SpecPlain>,
    err: Option<(u64, quic::datagram::SpecPlain)>, rand: Seq<u8>, t: u64)
    requires
        conn_step_pass(a, b, path, len, ps, err, now, rand, false),
        ran_timed(o, a, t),
        clamped(now, t) == t,
    ensures
        ran_timed(o, b, t),
{
    reveal(quic::conn::conn_rec_kept);
    lemma_logged_between(a, b, path, len, now, ps, err);
    lemma_timed_pass(a, b, path, len, ps, err, now, rand, false);
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
    if b.v_phase_spec() is Open {
        assert(rx_timed(a, b, t));
        assert forall|i: int| 0 <= i < o.rx_log.len() implies #[trigger] b.rx_log[i] == o.rx_log[i] by {
            assert(a.rx_log[i] == o.rx_log[i]);
        }
        assert forall|i: int| o.rx_log.len() <= i < b.rx_log.len() implies (#[trigger] b.rx_log[i]).now == t by {
            if i < a.rx_log.len() {
                assert(b.rx_log[i] == a.rx_log[i]);
            }
        }
    }
}

/// One further pass of the datagram's, at the same time.
#[verifier::spinoff_prover]
proof fn lemma_at_timed(o: SpecConn, w: PassCx, a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn, t: u64)
    requires
        pass_at(w, a, z, k, g, b),
        ran_timed(o, a, t),
        clamped(w.now, t) == t,
    ensures
        ran_timed(o, b, t),
{
    hide(conn_step_pass);
    hide(open_next_kp);
    hide(conn_inv);
    let r = open_next_kp(w, z, k, g);
    lemma_pass_timed(o, a, b, w.path, w.d.len() as usize, w.now, r.0, r.1, w.rand, t);
}

/// The passes over the packets behind the first in error, at the same time.
#[verifier::spinoff_prover]
proof fn lemma_passes_timed(o: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>,
    f1: nat, t: u64)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        ran_timed(o, m, t),
        clamped(w.now, t) == t,
    ensures
        ran_timed(o, n, t),
{
    hide(pass_at);
    hide(ran_timed);
    hide(passes);
    let inv = |x: SpecConn| ran_timed(o, x, t);
    assert forall|a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, k, g, b) implies inv(b) by {
        lemma_at_timed(o, w, a, z, k, g, b, t);
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

/// The datagram's first pass.
pub(super) proof fn lemma_ran_first(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
    ensures
        ran(a, b, now),
        within(a, b, now),
        b.h3s.conn.v_phase_spec() is Open ==> b.h3s.conn.now >= now,
{
    let (c0, c2) = (a.h3s.conn, b.h3s.conn);
    assert(c2.v_phase_spec() is Open ==> c0.v_phase_spec() is Open && c2.now == clamped(now, c0.now) && (c2.rs is Some) == (c0.rs is Some)
        && rx_timed(c0, c2, clamped(now, c0.now))) by {
        reveal(h3s_step_receive_kp);
        let x = rx_of_kp(c0, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now);
        let w = pass_cx(c0, a.keys, qs_nn(a), d, path, now, rand);
        let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] quic::api_spec::pipe_step::pipe_mid(w, c0, x.0, x.1, x.2, m, c1, c2, b.kp,
            b.failed_lh);
        lemma_first_timed(c0, m, path, d.len() as usize, now, x.0.packets, x.0.error, rand);
        lemma_passes_timed(c0, w, m, x.0.end, x.1, x.2, c1, b.kp, b.failed_lh, clamped(now, c0.v_now_spec()));
        lemma_unfold_v_now_spec(c0);
        lemma_unfold_v_now_spec(c1);
        lemma_unfold_v_now_spec(c2);
    }
    lemma_ran_pass(a, b, d, now);
}

/// A call that finds the connection no longer open leaves it so.
pub(super) proof fn lemma_ran_ended(s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, max: nat)
    requires
        !(s2.h3s.conn.v_phase_spec() is Open),
        h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh),
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, max, ok, w, wb),
    ensures
        ran(s2, s3, now),
        within(s2, s3, now),
{
    reveal(h3s_step_refeed_kp);
}

/// The stash's refeed in a pump.
#[verifier::spinoff_prover]
proof fn lemma_ran_stash(v2: SpecQuicServer, v3: SpecQuicServer, v4: SpecQuicServer, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        ran(v2, v4, now),
{
    reveal(pump_refeed);
    if v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) {
        lemma_ran_none_settle(v2, v3, v4, now, ev);
    } else {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_ran_again(v2, s2b, s3, d, p, now, r, d.len());
        lemma_ran_settle(s3, v3, v3, v4, now, now, Seq::empty(), ev);
        lemma_ran_trans(v2, s3, v4, now);
    }
}

proof fn lemma_ran_none_settle(v2: SpecQuicServer, v3: SpecQuicServer, v4: SpecQuicServer, now: u64, ev: Seq<AppEvent>)
    requires
        v3 == (SpecQuicServer { stash: v3.stash, ..v2 }),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        ran(v2, v4, now),
{
    reveal(h3s_step_pump);
    crate::api_spec::qs_acts::lemma_no_rx_refl(v2.log);
    lemma_shed_refl(v2.h3s.conn.ld);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_kept(v4.h3s.conn, v2.h3s.conn);
    lemma_ran_quiet(v2, v4, now);
}

/// `pump_backlog` on an open connection: one packet found lost is counted, if one waits, or no step taken (`conn_ld_pumped`),
/// to `v1`; then the stash's packets, if it is refed.
#[verifier::spinoff_prover]
pub proof fn lemma_ran_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat)) -> (v1: SpecQuicServer)
    requires
        pump_step(old, now, r, new, ev, prog),
        old.h3s.conn.v_phase_spec() is Open,
    ensures
        v1.log == old.log,
        quic::conn::conn_ld_pumped(old.h3s.conn, v1.h3s.conn),
        v1.h3s.conn.now == clamped(now, old.h3s.conn.now),
        v1.h3s.conn.rx_log == old.h3s.conn.rx_log,
        ran(v1, new, now),
{
    reveal(pump_step);
    let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
        pump_mid(old, now, r, new, ev, v1, v2, v3);
    assert(v_fed_kept(v2.h3s.conn, v1.h3s.conn)) by {
        reveal(pump_feed);
        super::inv::lemma_kept_refl(v1.h3s.conn);
    }
    lemma_ran_fed(v1, v2, now);
    lemma_ran_stash(v2, v3, new, now, r, ev);
    lemma_ran_trans(v1, v2, new, now);
    lemma_unfold_v_now_spec(old.h3s.conn);
    lemma_unfold_v_now_spec(v1.h3s.conn);
    v1
}

/// `accept`: from no step, on some path, at the datagram's time.
pub proof fn lemma_ran_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    -> (o: LdRun)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        o.steps.len() == 0,
        q.h3s.conn.v_phase_spec() is Open ==> log_ran(o, q.h3s.conn.ld, q.log, 1, now) && q.log.len() >= 1 && q.log[0] is Born,
        q.h3s.conn.v_phase_spec() is Open ==> forall|i: int| 0 <= i < q.h3s.conn.rx_log.len() ==> (#[trigger] q.h3s.conn.rx_log[i]).now == now,
{
    assert(exists|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2)) by {
        reveal(accepted_ok);
    }
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_accept_parts(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_ran_trans(s1, s2, q, now);
    lemma_ran_born(s1, q, d, now)
}

/// What `accept`'s steps give, each alone.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_accept_parts(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2),
    ensures
        born_logged(s1, d),
        s1.h3s.conn.v_phase_spec() is Open ==> s1.h3s.conn.now == now && (forall|i: int| 0 <= i < s1.h3s.conn.rx_log.len() ==> (#[trigger] s1.h3s.conn.rx_log[i]).now == now),
        ran(s1, s2, now),
        within(s1, s2, now),
        ran(s2, q, now),
{
    reveal(accept_mid_kp);
    lemma_accept_clock(d, path, now, r.conn, tp, k, c);
    lemma_ran_fed(s1, s2, now);
    lemma_ran_none_settle(s2, s2, q, now, ev);
}

/// The clock starts at the datagram's time.
pub(super) proof fn lemma_accept_clock(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn)
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
    ensures
        c.now == now,
        c.v_phase_spec() is Open ==> forall|i: int| 0 <= i < c.rx_log.len() ==> (#[trigger] c.rx_log[i]).now == now,
{
    let x = lemma_accept_by(d, path, now, rand, tp, k, c);
    reveal(accept_datagram_step);
    let c0 = x.c0;
    let rx = accept_rx(d, k);
    lemma_unfold_v_now_spec(c0);
    lemma_first_timed(c0, x.m, path, d.len() as usize, now, rx.packets, rx.error, rand);
    lemma_passes_timed(c0, accept_cx(d, path, now, rand, k, x.nn), x.m, rx.end, None, accept_failed(d, k), c, x.kp, x.f, now);
    lemma_unfold_v_now_spec(c);
}

/// From the first datagram's packets on.
proof fn lemma_ran_born(s: SpecQuicServer, q: SpecQuicServer, d: Seq<u8>, now: u64) -> (o: LdRun)
    requires
        born_logged(s, d),
        s.h3s.conn.v_phase_spec() is Open ==> s.h3s.conn.now == now,
        ran(s, q, now),
    ensures
        o.steps.len() == 0,
        q.h3s.conn.v_phase_spec() is Open ==> log_ran(o, q.h3s.conn.ld, q.log, 1, now) && q.log.len() >= 1 && q.log[0] is Born,
{
    let a = seq![TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 }];
    let c = s.h3s.conn;
    let none = Seq::<quic::api_spec::ld_run::LdStep>::empty();
    if q.h3s.conn.v_phase_spec() is Open {
        reveal(born_logged);
        let f = choose|f: u64| #[trigger] conn_ran(LdRun { first: f, steps: Seq::empty() }, c, a, s.log);
        let o = LdRun { first: f, steps: Seq::empty() };
        lemma_unfold_v_now_spec(c);
        assert(q.log.take(s.log.len() as int) =~= s.log && 1 <= s.log.len() <= q.log.len()) by {
            reveal(log_ext);
            reveal(crate::api_spec::qs_taken::rx_ext);
        }
        lemma_ran_cat(o, c.ld, q.h3s.conn.ld, s.log, q.log, 1, now);
        assert(q.log[0] is Born) by {
            reveal(log_ext);
            reveal(crate::api_spec::qs_taken::rx_ext);
            assert(s.log[0] == a[0]);
            assert(q.log[0] == s.log[0]);
        }
        o
    } else {
        LdRun { first: 0, steps: none }
    }
}

// ---- the path whose time threshold the loss passes read -------------------------------------------------------------------

/// From `a` to `b`, still open: every loss pass and loss time is by the threshold of the path `q`.
pub open spec fn read_on(a: SpecQuicServer, b: SpecQuicServer, q: PathId) -> bool {
    b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open && a.h3s.conn.rs is Some && b.h3s.conn.rs is Some
        && b.h3s.conn.ld.grew(a.h3s.conn.ld) && ld_on(a.h3s.conn.ld, b.h3s.conn.ld, q)
}

proof fn lemma_read_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer, q: PathId)
    requires
        read_on(a, b, q),
        read_on(b, c, q),
        c.h3s.conn.v_phase_spec() is Open ==> b.h3s.conn.v_phase_spec() is Open,
    ensures
        read_on(a, c, q),
{
    if c.h3s.conn.v_phase_spec() is Open {
        quic::api_spec::ld_path::lemma_on_cat(a.h3s.conn.ld, b.h3s.conn.ld, c.h3s.conn.ld, q);
    }
}

/// TLS's steps and the glue's.
proof fn lemma_read_fed(a: SpecQuicServer, b: SpecQuicServer, q: PathId)
    requires
        v_fed_kept(b.h3s.conn, a.h3s.conn),
        a.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.rs is Some,
    ensures
        read_on(a, b, q),
        b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open,
{
    if b.h3s.conn.v_phase_spec() is Open {
        reveal(quic::api_spec::conn_on::conn_on);
        quic::api_spec::ld_path::lemma_on_shed(a.h3s.conn.ld, b.h3s.conn.ld, q);
    }
}

/// From `o` to `a`, between two passes over a datagram: by the threshold of `p`, on which the connection stays while bytes are left.
spec fn read_mid(o: SpecConn, a: SpecConn, p: PathId, more: bool) -> bool {
    &&& a.rs is Some
    &&& a.ld.grew(o.ld)
    &&& ld_on(o.ld, a.ld, path_slot(p))
    &&& more ==> a.paths.paths.active_spec() == p
}

/// One pass more.
#[verifier::spinoff_prover]
proof fn lemma_read_pass(o: SpecConn, p: PathId, w: PassCx, a: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, b: SpecConn)
    requires
        pass_at(w, a, off, kp, f, b),
        read_mid(o, a, p, true),
    ensures
        read_mid(o, b, p, open_next_kp(w, off, kp, f).4 < w.d.len()),
{
    hide(rfc_unprotect_kp);
    let r = open_next_kp(w, off, kp, f);
    quic::api_spec::passes::lemma_next_short(w, off, kp, f);
    quic::api_spec::ld_path::lemma_on_pass_path(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
    quic::api_spec::ld_path::lemma_on_cat(o.ld, a.ld, b.ld, path_slot(p));
}

/// The passes behind the first in error.
#[verifier::spinoff_prover]
proof fn lemma_read_passes(o: SpecConn, p: PathId, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn,
    kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        read_mid(o, m, p, off < w.d.len()),
    ensures
        read_mid(o, n, p, false),
    decreases w.d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(pass_at);
    hide(read_mid);
    if pass_due(w, m, off, kp, f) {
        let r = open_next_kp(w, off, kp, f);
        if r.0.len() == 0 && r.1 is None {
            assert(read_mid(o, m, p, r.4 < w.d.len())) by {
                reveal(read_mid);
            }
            lemma_read_passes(o, p, w, m, r.4, r.2, r.3, n, kp1, f1);
        } else {
            let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1);
            lemma_read_pass(o, p, w, m, off, kp, f, b);
            lemma_read_passes(o, p, w, b, r.4, r.2, r.3, n, kp1, f1);
        }
    } else {
        reveal(read_mid);
    }
}

/// The states between are open where the last is.
#[verifier::spinoff_prover]
proof fn lemma_mids_open(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecConn, c1: SpecConn)
    requires
        ({
            let x = rx_of_kp(a.h3s.conn, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now);
            quic::api_spec::pipe_step::pipe_mid(quic::api_spec::pipe_step::pass_cx(a.h3s.conn, a.keys, qs_nn(a), d, path, now, rand), a.h3s.conn,
                x.0, x.1, x.2, m, c1, b.h3s.conn, b.kp, b.failed_lh)
        }),
        b.h3s.conn.v_phase_spec() is Open,
    ensures
        c1.v_phase_spec() is Open,
        m.v_phase_spec() is Open,
        a.h3s.conn.v_phase_spec() is Open,
{
    let x = rx_of_kp(a.h3s.conn, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now);
    let w = quic::api_spec::pipe_step::pass_cx(a.h3s.conn, a.keys, qs_nn(a), d, path, now, rand);
    if !(m.v_phase_spec() is Open) {
        quic::api_spec::passes::lemma_passes_ended(w, m, x.0.end, x.1, x.2, c1, b.kp, b.failed_lh);
    }
}

/// `lemma_read_first`, from the states between.
#[verifier::spinoff_prover]
proof fn lemma_read_mids(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecConn, c1: SpecConn)
    requires
        ({
            let x = rx_of_kp(a.h3s.conn, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now);
            quic::api_spec::pipe_step::pipe_mid(quic::api_spec::pipe_step::pass_cx(a.h3s.conn, a.keys, qs_nn(a), d, path, now, rand), a.h3s.conn,
                x.0, x.1, x.2, m, c1, b.h3s.conn, b.kp, b.failed_lh)
        }),
        a.h3s.conn.rs is Some,
        b.h3s.conn.v_phase_spec() is Open,
    ensures
        read_on(a, b, path_slot(a.h3s.conn.paths.paths.active_spec())),
        a.h3s.conn.v_phase_spec() is Open,
{
    let (c0, c2) = (a.h3s.conn, b.h3s.conn);
    let p = c0.paths.paths.active_spec();
    let x = rx_of_kp(c0, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now);
    let w = quic::api_spec::pipe_step::pass_cx(c0, a.keys, qs_nn(a), d, path, now, rand);
    lemma_mids_open(a, b, d, path, now, rand, m, c1);
    quic::api_spec::passes::lemma_first_short(w, a.kp, a.failed_lh);
    quic::api_spec::ld_path::lemma_on_pass_path(c0, m, path, d.len() as usize, x.0.packets, x.0.error, now, rand, true);
    assert(read_mid(c0, m, p, x.0.end < w.d.len()));
    lemma_read_passes(c0, p, w, m, x.0.end, x.1, x.2, c1, b.kp, b.failed_lh);
    if x.0.reset_tail is Some {
        quic::api_spec::conn_on::lemma_on_kept(c1, c2);
    }
}

/// The datagram's first pass.
#[verifier::spinoff_prover]
proof fn lemma_read_first(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        a.h3s.conn.rs is Some,
    ensures
        read_on(a, b, path_slot(a.h3s.conn.paths.paths.active_spec())),
        b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open,
{
    let (c0, c2) = (a.h3s.conn, b.h3s.conn);
    if c2.v_phase_spec() is Open {
        reveal(h3s_step_receive_kp);
        let x = rx_of_kp(c0, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now);
        let w = quic::api_spec::pipe_step::pass_cx(c0, a.keys, qs_nn(a), d, path, now, rand);
        let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] quic::api_spec::pipe_step::pipe_mid(w, c0, x.0, x.1, x.2, m, c1, c2, b.kp, b.failed_lh);
        lemma_read_mids(a, b, d, path, now, rand, m, c1);
    }
}

/// `settle`, after AEAD_LIMIT_REACHED's check.
proof fn lemma_read_settle(s: SpecQuicServer, c: SpecQuicServer, m: SpecQuicServer, n: SpecQuicServer, now: u64, a0: Seq<AppEvent>, a1: Seq<AppEvent>, q: PathId)
    requires
        qs_aead_close(s, c, now),
        m == (SpecQuicServer { stash: m.stash, ..c }),
        qs_ensures_settle(m, n, a0, a1),
        s.h3s.conn.v_phase_spec() is Open ==> s.h3s.conn.rs is Some,
    ensures
        read_on(s, n, q),
        n.h3s.conn.v_phase_spec() is Open ==> s.h3s.conn.v_phase_spec() is Open,
{
    reveal(h3s_step_pump);
    lemma_shed_refl(s.h3s.conn.ld);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_kept(n.h3s.conn, c.h3s.conn);
    if n.h3s.conn.v_phase_spec() is Open {
        quic::api_spec::ld_path::lemma_on_shed(s.h3s.conn.ld, n.h3s.conn.ld, q);
    }
}

/// `receive` on a connection that has its 1-RTT keys: RFC 9002 §6.1.2's time threshold is that of the path the connection was
/// on before the datagram, whatever its frames moved.
#[verifier::spinoff_prover]
pub proof fn lemma_read_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        old.h3s.conn.rs is Some,
        old.v_conn_spec().v_live(PacketKind::OneRtt),
    ensures
        read_on(old, new, path_slot(old.h3s.conn.paths.paths.active_spec())),
{
    let q = path_slot(old.h3s.conn.paths.paths.active_spec());
    assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
        reveal(receive_step);
    }
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    assert(s3 == s2 && h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh)
        && v_fed_kept(s2.h3s.conn, s1.h3s.conn) && qs_aead_close(s3, s3c, now)
        && qs_ensures_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev)) by {
        reveal(receive_mid_kp);
    }
    lemma_read_first(old, s1, d, path, now, r.conn);
    lemma_read_fed(s1, s2, q);
    lemma_read_trans(old, s1, s2, q);
    lemma_read_settle(s3, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, now, Seq::empty(), ev, q);
    lemma_read_trans(old, s3, new, q);
}

/// The refeed of a datagram, as its first pass (`lemma_read_first`).
#[verifier::spinoff_prover]
proof fn lemma_read_refeed(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
        b.h3s.conn == a.h3s.conn ==> b.log == a.log || a.h3s.conn.now >= now,
        a.h3s.conn.rs is Some,
    ensures
        read_on(a, b, path_slot(a.h3s.conn.paths.paths.active_spec())),
        b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open,
{
    let (c0, c1) = (a.h3s.conn, b.h3s.conn);
    let q = path_slot(c0.paths.paths.active_spec());
    lemma_ran_refeed(a, b, d, path, now, rand);
    assert(c1.v_phase_spec() is Open ==> c0.v_phase_spec() is Open) by {
        reveal(ran);
    }
    if c1.v_phase_spec() is Open {
        if c1 == c0 {
            lemma_shed_refl(c0.ld);
            quic::api_spec::ld_path::lemma_on_shed(c0.ld, c1.ld, q);
        } else {
            reveal(h3s_step_refeed_kp);
            let rx = rx_of_kp(c0, seq![None, None, a.keys[2]], a.kp, a.failed_lh, qs_nn(a), d, now).0;
            quic::api_spec::ld_path::lemma_on_datagram_path(c0, c1, path, quic::api_spec::pipe_step::again_len(c0, path, d), rx.packets, rx.error, now, rand);
        }
    }
}

/// The refeed is made only with the key count within its limit: past it the connection does not stay open (RFC 9001 §6.6).
#[verifier::spinoff_prover]
proof fn lemma_refed_within(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt),
        s3c.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Open,
        crate::qsg::worn::kept_of(old),
        crate::api_spec::qs_keyed::keyed(new),
    ensures
        !quic::api_spec::p4d_pipe::rx_over(s2.kp, s2.failed_lh),
{
    reveal(receive_mid_kp);
    crate::qsg::worn::lemma_worn_received(old, s1, d, path, now, r.conn);
    crate::qsg::limit::lemma_fails_glue(s1, s2);
    assert(crate::qsg::worn::kept_of(s2)) by {
        reveal(crate::qsg::worn::worn_on);
        reveal(crate::qsg::limit::fails_on);
    }
    crate::qsg::limit::lemma_fails_refed(s2, s2b, d, path, now, r.refeed);
    crate::qsg::limit::lemma_fails_glue(s2b, s3);
    crate::qsg::limit::lemma_fails_trans(s2, s2b, s3);
    let m = SpecQuicServer { stash: new.stash, ..s3c };
    crate::qsg::limit::lemma_fails_glue(s3c, new);
    assert(crate::qsg::limit::fails_on(s3, new)) by {
        reveal(crate::qsg::limit::fails_on);
        assert(s3c.kp == s3.kp && s3c.log == s3.log && s3c.failed_lh == s3.failed_lh);
    }
    if quic::api_spec::p4d_pipe::rx_over(s2.kp, s2.failed_lh) {
        crate::qsg::limit::lemma_limit_ends(s2, s3, s3c, new, now);
    }
}

/// The refeed's clock is the call's.
#[verifier::spinoff_prover]
proof fn lemma_refeed_clock(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt),
        s2.h3s.conn.v_phase_spec() is Open,
    ensures
        s2b.h3s.conn == s2.h3s.conn ==> s2b.log == s2.log || s2.h3s.conn.now >= now,
{
    assert(h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh)
        && v_fed_kept(s2.h3s.conn, s1.h3s.conn)) by {
        reveal(receive_mid_kp);
    }
    lemma_ran_first(old, s1, d, path, now, r.conn);
    lemma_ran_fed(s1, s2, now);
    assert(s2.h3s.conn.now == clamped(now, old.h3s.conn.now)) by {
        reveal(ran);
    }
}

/// The refeed of a `receive`, by the threshold of the path the connection was on before it.
#[verifier::spinoff_prover]
proof fn lemma_read_again(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_step(old, d, path, now, r, new, ev),
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt),
        old.h3s.conn.paths.paths.wf(),
        crate::qsg::worn::kept_of(old),
        crate::api_spec::qs_keyed::keyed(new),
        s3c.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Open,
        s2.h3s.conn.v_phase_spec() is Open ==> s2.h3s.conn.rs is Some,
    ensures
        read_on(s2, s3, path_slot(old.h3s.conn.paths.paths.active_spec())),
        s3.h3s.conn.v_phase_spec() is Open ==> s2.h3s.conn.v_phase_spec() is Open,
{
    let q = path_slot(old.h3s.conn.paths.paths.active_spec());
    lemma_read_at_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    assert(h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh)
        && rx_logged(s2, s2b, d)
        && (exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true,
            feed_max(d), ok, w, wb)) && qs_kp_glue(s2b, s3)) by {
        reveal(receive_mid_kp);
    }
    assert(s2b.h3s.conn == s2.h3s.conn ==> s2b.log == s2.log || s2.h3s.conn.now >= now) by {
        lemma_refeed_clock(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    }
    lemma_read_refeed(s2, s2b, d, path, now, r.refeed);
    lemma_read_fed(s2b, s3, q);
    lemma_read_trans(s2, s2b, s3, q);
}

/// The state between the two passes has its path in the table.
#[verifier::spinoff_prover]
proof fn lemma_mid_has(v: SpecQuicServer)
    requires
        crate::api_spec::qs_second::mid_sound(v),
        v.h3s.conn.v_phase_spec() is Open,
        !quic::api_spec::p4d_pipe::rx_over(v.kp, v.failed_lh),
    ensures
        v.h3s.conn.paths.paths.has(v.h3s.conn.paths.paths.active_spec()),
{
    assert(quic::api::conn::conn_inv(v.v_conn_spec())) by {
        reveal(crate::api_spec::qs_second::mid_sound);
        reveal(crate::api_spec::qs_second::sound_here);
    }
    assert(v.v_conn_spec() == v.h3s.conn);
    lemma_conn_has(v.v_conn_spec());
}

proof fn lemma_conn_has(c: SpecConn)
    requires
        quic::api::conn::conn_inv(c),
    ensures
        c.paths.paths.has(c.paths.paths.active_spec()),
{
    reveal(quic::api::conn::conn_inv);
    c.paths.paths.lemma_wf();
}

/// Between the two passes of such a call the connection is on the path it was on before it (RFC 9000 §9).
#[verifier::spinoff_prover]
proof fn lemma_read_at_mid(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_step(old, d, path, now, r, new, ev),
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt),
        old.h3s.conn.paths.paths.wf(),
        crate::qsg::worn::kept_of(old),
        crate::api_spec::qs_keyed::keyed(new),
        s2.h3s.conn.v_phase_spec() is Open,
        s3c.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        s2.h3s.conn.paths.paths.active_spec() == old.h3s.conn.paths.paths.active_spec(),
{
    lemma_refed_within(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    assert(crate::api_spec::qs_second::mid_sound(s2)) by {
        reveal(receive_mid_kp);
    }
    lemma_mid_has(s2);
    let p2 = s2.h3s.conn.paths.paths;
    let p0 = old.h3s.conn.paths.paths;
    p0.lemma_wf();
    // The first pass left the handshake's path alone, TLS's step the table as it was.
    assert(young_first(old, s1) && v_fed_kept(s2.h3s.conn, s1.h3s.conn) && h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh,
        qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh)) by {
        reveal(receive_mid_kp);
    }
    crate::qsg::paths::lemma_paths_receive_pass(old, d, path, now, r.conn, s1);
    assert(s1.h3s.conn.paths.paths.has(p0.active_spec()));
    assert(s2.h3s.conn.paths.paths.has(p2.active_spec()));
    assert(s1.h3s.conn.paths.paths.has(p2.active_spec()));
}

/// `receive` on a connection without the 1-RTT keys, whether it gets them in the call or not: RFC 9002 §6.1.2's time
/// threshold is that of the path the connection was on before the datagram, the refeed's passes too.
#[verifier::spinoff_prover]
pub proof fn lemma_read_young(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        old.h3s.conn.rs is Some,
        old.h3s.conn.paths.paths.wf(),
        crate::qsg::worn::kept_of(old),
        !old.v_conn_spec().v_live(PacketKind::OneRtt),
    ensures
        read_on(old, new, path_slot(old.h3s.conn.paths.paths.active_spec())),
{
    let q = path_slot(old.h3s.conn.paths.paths.active_spec());
    if new.h3s.conn.v_phase_spec() is Open {
        assert(crate::api_spec::qs_keyed::keyed(new)) by {
            reveal(receive_step);
        }
        assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
            s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
            reveal(receive_step);
        }
        let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
            s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        assert(h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh)
            && v_fed_kept(s2.h3s.conn, s1.h3s.conn) && qs_aead_close(s3, s3c, now)
            && qs_ensures_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev)) by {
            reveal(receive_mid_kp);
        }
        lemma_read_first(old, s1, d, path, now, r.conn);
        lemma_read_fed(s1, s2, q);
        lemma_read_trans(old, s1, s2, q);
                if s2.v_conn_spec().v_live(PacketKind::OneRtt) {
            assert(s3.h3s.conn.v_phase_spec() is Open && s3c.h3s.conn.v_phase_spec() is Open);
            lemma_read_again(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
            lemma_read_trans(old, s2, s3, q);
        } else {
            assert(s3 == s2) by {
                reveal(receive_mid_kp);
            }
        }
        lemma_read_settle(s3, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, now, Seq::empty(), ev, q);
        lemma_read_trans(old, s3, new, q);
    }
}

// ---- recovery and the path table together (row mm-rec-paths) ---------------------------------------------------------------

/// The passes keep the handshake's path, and complete no handshake.
#[verifier::spinoff_prover]
proof fn lemma_passes_hs(c0: SpecConn, w: PassCx, ps: Seq<quic::datagram::SpecPlain>, e: Option<(u64, quic::datagram::SpecPlain)>, m: SpecConn, off: nat,
    kp: Option<quic::api_spec::p4d::SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<quic::api_spec::p4d::SpecKeyPhase>, f1: nat)
    requires
        conn_step_on_datagram(c0, m, w.path, w.d.len() as usize, ps, e, w.now, w.rand),
        passes(w, m, off, kp, f, n, kp1, f1),
    ensures
        n.hs.hs_path == c0.hs.hs_path,
        n.live.complete == c0.live.complete,
{
    hide(passes);
    hide(pass_at);
    hide(rfc_unprotect_kp);
    let _ = super::logrx::lemma_pass_facts(c0, m, w.path, w.d.len() as usize, ps, e, w.now, w.rand, true);
    let inv = |y: SpecConn| y.hs == c0.hs && y.live.complete == c0.live.complete;
    assert forall|y: SpecConn, z: nat, k: Option<quic::api_spec::p4d::SpecKeyPhase>, g: nat, b: SpecConn| inv(y) && #[trigger] pass_at(w, y, z, k, g, b) implies inv(b) by {
        reveal(pass_at);
        let r = open_next_kp(w, z, k, g);
        let _ = super::logrx::lemma_pass_facts(y, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
    }
    quic::api_spec::passes::lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

/// The datagram, every pass of it, keeps the handshake's path, and completes no handshake.
#[verifier::spinoff_prover]
proof fn lemma_first_hs(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
    ensures
        b.h3s.conn.hs.hs_path == a.h3s.conn.hs.hs_path,
        b.h3s.conn.live.complete == a.h3s.conn.live.complete,
{
    hide(quic::api_spec::pipe_step::pass_cx);
    hide(quic::api_spec::pipe_step::pipe_mid);
    let (c0, c2) = (a.h3s.conn, b.h3s.conn);
    let w = quic::api_spec::pipe_step::pass_cx(c0, a.keys, qs_nn(a), d, path, now, rand);
    let (rx, kp0, f0, m, c1) = crate::closing::lemma_pipe_walk(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp,
        b.failed_lh);
    super::logrx::lemma_pass_cx_at(c0, a.keys, qs_nn(a), d, path, now, rand);
    lemma_mid_hs(w, c0, rx, kp0, f0, m, c1, c2, b.kp, b.failed_lh);
}

/// RFC 9000 §9: the first pass, with no handshake complete before it, left the handshake's path alone in the table.
#[verifier::spinoff_prover]
pub proof fn lemma_young_first(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        conn_inv(b.h3s.conn),
    ensures
        young_first(a, b),
{
    lemma_first_hs(a, b, d, path, now, rand);
    if !a.v_conn_spec().v_live(PacketKind::OneRtt) {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(a.h3s.conn, PacketKind::OneRtt);
        assert(quic::api_spec::held::one_path(b.h3s.conn)) by {
            reveal(conn_inv);
        }
        reveal(quic::api_spec::held::one_path);
    }
}

/// The passes and a reset tail keep the handshake's path, and complete no handshake.
#[verifier::spinoff_prover]
proof fn lemma_mid_hs(w: PassCx, c0: SpecConn, rx: quic::protect::SpecRx, kp: Option<quic::api_spec::p4d::SpecKeyPhase>, f: nat,
    m: SpecConn, c1: SpecConn, c2: SpecConn, kp1: Option<quic::api_spec::p4d::SpecKeyPhase>, f1: nat)
    requires
        quic::api_spec::pipe_step::pipe_mid(w, c0, rx, kp, f, m, c1, c2, kp1, f1),
    ensures
        c2.hs.hs_path == c0.hs.hs_path,
        c2.live.complete == c0.live.complete,
{
    hide(conn_step_on_datagram);
    hide(passes);
    hide(conn_step_on_reset_candidate);
    lemma_passes_hs(c0, w, rx.packets, rx.error, m, rx.end, kp, f, c1, kp1, f1);
    if rx.reset_tail is Some {
        reveal(conn_step_on_reset_candidate);
    }
}

/// TLS's steps and the glue's after the entries so far.
proof fn lemma_moved_fed(o: LdRun, p0: Paths, a: SpecQuicServer, b: SpecQuicServer, i: nat, now: u64, hs: PathId, path: PathId)
    requires
        no_rx(a.log, b.log),
        v_fed_kept(b.h3s.conn, a.h3s.conn),
        b.h3s.conn.v_phase_spec() is Open,
        i <= a.log.len(),
        log_moved(o, a.h3s.conn.ld, p0, a.h3s.conn.paths.paths, a.log, i, now, hs, path),
    ensures
        log_moved(o, b.h3s.conn.ld, p0, b.h3s.conn.paths.paths, b.log, i, now, hs, path),
        i <= b.log.len(),
{
    assert(a.log.len() <= b.log.len() && b.log.take(a.log.len() as int) =~= a.log) by {
        reveal(no_rx);
        reveal(log_ext);
    }
    assert forall|j: int| a.log.len() <= j < b.log.len() implies !((#[trigger] b.log[j]) is Got) by {
        reveal(no_rx);
        assert(is_tls(b.log[j]));
    }
    assert(ld_idle(a.h3s.conn.ld, b.h3s.conn.ld)) by {
        lemma_shed_idle(a.h3s.conn.ld, b.h3s.conn.ld);
    }
    quic::api_spec::ld_resp::lemma_shed_no_path(a.h3s.conn.ld, b.h3s.conn.ld, a.h3s.conn.paths.paths, path);
    assert(b.h3s.conn.paths.paths == a.h3s.conn.paths.paths);
    lemma_moved_tls(o, a.h3s.conn.ld, b.h3s.conn.ld, p0, a.h3s.conn.paths.paths, a.log, b.log, i, now, hs, path);
}

/// The datagram's first pass, then TLS's step.
#[verifier::spinoff_prover]
proof fn lemma_moved_half(old: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
        conn_moved(old.h3s.conn, s1.h3s.conn, old.log, s1.log, path),
        rx_logged(old, s1, d),
        no_rx(s1.log, s2.log),
        v_fed_kept(s2.h3s.conn, s1.h3s.conn),
        old.h3s.conn.v_phase_spec() is Open,
        s1.h3s.conn.v_phase_spec() is Open,
        s2.h3s.conn.v_phase_spec() is Open,
        s1.h3s.conn.now == clamped(now, old.h3s.conn.now),
    ensures
        log_moved(old.h3s.conn.ld, s2.h3s.conn.ld, old.h3s.conn.paths.paths, s2.h3s.conn.paths.paths, s2.log, old.log.len(),
            clamped(now, old.h3s.conn.now), old.h3s.conn.hs.hs_path, path),
        old.log.len() <= s2.log.len(),
        s2.h3s.conn.hs.hs_path == old.h3s.conn.hs.hs_path,
{
    let (c0, t) = (old.h3s.conn, clamped(now, old.h3s.conn.now));
    lemma_first_hs(old, s1, d, path, now, rand);
    assert(s2.h3s.conn.hs.hs_path == s1.h3s.conn.hs.hs_path) by {
        reveal(quic::api_spec::conn_fed::conn_fed);
        reveal(quic::api_spec::conn_fed::takes_fed);
    }
    lemma_unfold_v_now_spec(s1.h3s.conn);
    assert(old.log.len() <= s1.log.len()) by {
        super::logrx::lemma_rx_ext(old, s1, d);
        reveal(log_ext);
    }
    lemma_moved_fed(c0.ld, c0.paths.paths, s1, s2, old.log.len(), t, c0.hs.hs_path, path);
}

/// The refeed, then the feed after it.
#[verifier::spinoff_prover]
proof fn lemma_moved_again(o: LdRun, p0: Paths, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, d: Seq<u8>, i: nat, t: u64, hs: PathId, path: PathId)
    requires
        conn_moved(s2.h3s.conn, s2b.h3s.conn, s2.log, s2b.log, path),
        rx_logged(s2, s2b, d),
        no_rx(s2b.log, s3.log),
        v_fed_kept(s3.h3s.conn, s2b.h3s.conn),
        s2b.h3s.conn.v_phase_spec() is Open,
        s3.h3s.conn.v_phase_spec() is Open,
        s2b.h3s.conn.now == t,
        s2.h3s.conn.hs.hs_path == hs,
        i <= s2.log.len(),
        log_moved(o, s2.h3s.conn.ld, p0, s2.h3s.conn.paths.paths, s2.log, i, t, hs, path),
    ensures
        log_moved(o, s3.h3s.conn.ld, p0, s3.h3s.conn.paths.paths, s3.log, i, t, hs, path),
{
    let (x, y) = (s2.h3s.conn, s2b.h3s.conn);
    lemma_unfold_v_now_spec(y);
    assert(s2.log.len() <= s2b.log.len() && s2b.log.take(s2.log.len() as int) =~= s2.log) by {
        super::logrx::lemma_rx_ext(s2, s2b, d);
        reveal(log_ext);
    }
    lemma_moved_cat(o, x.ld, y.ld, p0, x.paths.paths, y.paths.paths, s2.log, s2b.log, i, t, hs, path);
    lemma_moved_fed(o, p0, s2b, s3, i, t, hs, path);
}

/// `settle`, after AEAD_LIMIT_REACHED's check: no step on a connection still open.
#[verifier::spinoff_prover]
proof fn lemma_moved_settled(o: LdRun, p0: Paths, s: SpecQuicServer, c: SpecQuicServer, m: SpecQuicServer, n: SpecQuicServer, now: u64, i: nat, t: u64,
    hs: PathId, path: PathId, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_aead_close(s, c, now),
        m == (SpecQuicServer { stash: m.stash, ..c }),
        qs_ensures_settle(m, n, a0, a1),
        n.h3s.conn.v_phase_spec() is Open,
        log_moved(o, s.h3s.conn.ld, p0, s.h3s.conn.paths.paths, s.log, i, t, hs, path),
    ensures
        log_moved(o, n.h3s.conn.ld, p0, n.h3s.conn.paths.paths, n.log, i, t, hs, path),
        s.h3s.conn.v_phase_spec() is Open,
{
    reveal(h3s_step_pump);
    lemma_shed_refl(s.h3s.conn.ld);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_kept(n.h3s.conn, c.h3s.conn);
    assert(c == s);
    assert(n.log == s.log && n.h3s.conn.paths.paths == s.h3s.conn.paths.paths);
    assert(ld_idle(s.h3s.conn.ld, n.h3s.conn.ld)) by {
        lemma_shed_idle(s.h3s.conn.ld, n.h3s.conn.ld);
    }
    quic::api_spec::ld_resp::lemma_shed_no_path(s.h3s.conn.ld, n.h3s.conn.ld, s.h3s.conn.paths.paths, path);
    lemma_moved_gap(o, s.h3s.conn.ld, n.h3s.conn.ld, p0, s.h3s.conn.paths.paths, n.h3s.conn.paths.paths, n.log, i, t, hs, path);
}

/// A pump's end with nothing refed: no step on a connection still open.
#[verifier::spinoff_prover]
proof fn lemma_still_settled(o: LdRun, p0: Paths, s: SpecQuicServer, m: SpecQuicServer, n: SpecQuicServer, i: nat, t: u64, hs: PathId, path: PathId,
    a1: Seq<AppEvent>, q: PathId)
    requires
        m == (SpecQuicServer { stash: m.stash, ..s }),
        qs_ensures_settle(m, n, Seq::empty(), a1),
        n.h3s.conn.v_phase_spec() is Open,
        log_moved(o, s.h3s.conn.ld, p0, s.h3s.conn.paths.paths, s.log, i, t, hs, path),
    ensures
        log_moved(o, n.h3s.conn.ld, p0, n.h3s.conn.paths.paths, n.log, i, t, hs, path),
        s.h3s.conn.v_phase_spec() is Open,
        n.h3s.conn.ld.grew(s.h3s.conn.ld),
        ld_on(s.h3s.conn.ld, n.h3s.conn.ld, q),
{
    reveal(h3s_step_pump);
    lemma_shed_refl(s.h3s.conn.ld);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_kept(n.h3s.conn, s.h3s.conn);
    assert(n.log == s.log && n.h3s.conn.paths.paths == s.h3s.conn.paths.paths);
    assert(ld_idle(s.h3s.conn.ld, n.h3s.conn.ld)) by {
        lemma_shed_idle(s.h3s.conn.ld, n.h3s.conn.ld);
    }
    quic::api_spec::ld_resp::lemma_shed_no_path(s.h3s.conn.ld, n.h3s.conn.ld, s.h3s.conn.paths.paths, path);
    lemma_moved_gap(o, s.h3s.conn.ld, n.h3s.conn.ld, p0, s.h3s.conn.paths.paths, n.h3s.conn.paths.paths, n.log, i, t, hs, path);
    quic::api_spec::ld_path::lemma_on_shed(s.h3s.conn.ld, n.h3s.conn.ld, q);
}

/// `pump_backlog` on a connection still open after it: from `v1`, its state after recovery's own step, recovery and the path table
/// went to the view's after it by the entries of the kept datagram's refeed, one packet at a time (`log_moved`), or by none; `path`
/// is the kept datagram's. And every loss pass of them is by the time threshold of the path the connection is on at `v1`
/// (RFC 9002 §6.1.2).
#[verifier::spinoff_prover]
pub proof fn lemma_moved_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat), path: PathId)
    -> (v1: SpecQuicServer)
    requires
        pump_step(old, now, r, new, ev, prog),
        old.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Open,
        old.stash matches Some(x) ==> x.1 == path,
    ensures
        v1.log == old.log,
        quic::conn::conn_ld_pumped(old.h3s.conn, v1.h3s.conn),
        // recovery's own step moved no path, and not the handshake's
        v1.h3s.conn.paths == old.h3s.conn.paths && v1.h3s.conn.hs.hs_path == old.h3s.conn.hs.hs_path,
        (v1.h3s.conn.rs is Some) == (old.h3s.conn.rs is Some),
        log_moved(v1.h3s.conn.ld, new.h3s.conn.ld, v1.h3s.conn.paths.paths, new.h3s.conn.paths.paths, new.log, old.log.len(),
            clamped(now, old.h3s.conn.now), v1.h3s.conn.hs.hs_path, path),
        v1.h3s.conn.rs is Some ==> new.h3s.conn.ld.grew(v1.h3s.conn.ld)
            && ld_on(v1.h3s.conn.ld, new.h3s.conn.ld, path_slot(v1.h3s.conn.paths.paths.active_spec())),
{
    let w1 = lemma_ran_pump(old, now, r, new, ev, prog);
    reveal(pump_step);
    let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
        pump_mid(old, now, r, new, ev, v1, v2, v3);
    let t = clamped(now, old.h3s.conn.now);
    assert(v1.log == old.log && quic::conn::conn_ld_pumped(old.h3s.conn, v1.h3s.conn) && v1.h3s.conn.now == t && v1.h3s.conn.paths == old.h3s.conn.paths
        && v1.h3s.conn.hs.hs_path == old.h3s.conn.hs.hs_path && (v1.h3s.conn.rs is Some) == (old.h3s.conn.rs is Some)) by {
        lemma_pump_first(old, now, r, new, ev, v1, v2, v3);
    }
    lemma_pump_rest(now, r, new, ev, old, v1, v2, v3, path);
    v1
}

/// `lemma_ran_pump`'s facts of the state after recovery's step, for any that `pump_mid` names.
proof fn lemma_pump_first(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer, v2: SpecQuicServer,
    v3: SpecQuicServer)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
        old.h3s.conn.v_phase_spec() is Open,
    ensures
        v1.log == old.log,
        quic::conn::conn_ld_pumped(old.h3s.conn, v1.h3s.conn),
        v1.h3s.conn.now == clamped(now, old.h3s.conn.now),
        v1.h3s.conn.paths == old.h3s.conn.paths && v1.h3s.conn.hs.hs_path == old.h3s.conn.hs.hs_path,
        (v1.h3s.conn.rs is Some) == (old.h3s.conn.rs is Some),
{
    reveal(quic::api_spec::conn_on::conn_on);
}

/// The CRYPTO feed, the refeed and the settling of a pump.
#[verifier::spinoff_prover]
proof fn lemma_pump_rest(now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, old: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer,
    v3: SpecQuicServer, path: PathId)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
        v1.log == old.log,
        v1.h3s.conn.now == clamped(now, old.h3s.conn.now),
        new.h3s.conn.v_phase_spec() is Open,
        old.stash matches Some(x) ==> x.1 == path,
    ensures
        log_moved(v1.h3s.conn.ld, new.h3s.conn.ld, v1.h3s.conn.paths.paths, new.h3s.conn.paths.paths, new.log, old.log.len(),
            clamped(now, old.h3s.conn.now), v1.h3s.conn.hs.hs_path, path),
        v1.h3s.conn.rs is Some ==> new.h3s.conn.ld.grew(v1.h3s.conn.ld)
            && ld_on(v1.h3s.conn.ld, new.h3s.conn.ld, path_slot(v1.h3s.conn.paths.paths.active_spec())),
{
    let (o, p0, t, hs, i) = (v1.h3s.conn.ld, v1.h3s.conn.paths.paths, clamped(now, old.h3s.conn.now), v1.h3s.conn.hs.hs_path, old.log.len());
    let q = path_slot(p0.active_spec());
    assert(v_fed_kept(v2.h3s.conn, v1.h3s.conn)) by {
        reveal(pump_feed);
        super::inv::lemma_kept_refl(v1.h3s.conn);
    }
    assert(no_rx(v1.log, v2.log) && v2.stash == old.stash && qs_ensures_settle(v3, new, Seq::empty(), ev) && pump_refeed(v2, v3, now, r)) by {
        reveal(pump_feed);
        crate::api_spec::qs_acts::lemma_no_rx_refl(v1.log);
    }
    assert(i <= v2.log.len()) by {
        reveal(no_rx);
        reveal(log_ext);
    }
    lemma_moved_none(o, p0, v1.log, t, hs, path);
    lemma_pump_fed(v1, v2, new, ev, v3, now, r, path, i);
    if v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) {
        assert(v2.h3s.conn.v_phase_spec() is Open && log_moved(o, new.h3s.conn.ld, p0, new.h3s.conn.paths.paths, new.log, i, t, hs, path)
            && new.h3s.conn.ld.grew(v2.h3s.conn.ld) && ld_on(v2.h3s.conn.ld, new.h3s.conn.ld, q)) by {
            assert(v3.h3s.conn.v_phase_spec() is Open) by {
                reveal(h3s_step_pump);
                quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_kept(new.h3s.conn, v3.h3s.conn);
            }
            lemma_still_settled(o, p0, v2, v3, new, i, t, hs, path, ev, q);
        }
        if v1.h3s.conn.rs is Some {
            lemma_read_fed(v1, v2, q);
            assert(new.h3s.conn.rs is Some || true);
            quic::api_spec::ld_path::lemma_on_cat(v1.h3s.conn.ld, v2.h3s.conn.ld, new.h3s.conn.ld, q);
        }
    } else {
        lemma_pump_refed_read(v1, v2, v3, new, ev, now, r, path, i);
    }
}

/// The CRYPTO feed of a pump: no packet, the table as it was.
proof fn lemma_pump_fed(v1: SpecQuicServer, v2: SpecQuicServer, new: SpecQuicServer, ev: Seq<AppEvent>, v3: SpecQuicServer, now: u64, r: SpecRand,
    path: PathId, i: nat)
    requires
        v_fed_kept(v2.h3s.conn, v1.h3s.conn),
        no_rx(v1.log, v2.log),
        i <= v1.log.len(),
        log_moved(v1.h3s.conn.ld, v1.h3s.conn.ld, v1.h3s.conn.paths.paths, v1.h3s.conn.paths.paths, v1.log, v1.log.len(),
            v1.h3s.conn.now, v1.h3s.conn.hs.hs_path, path),
        i == v1.log.len(),
    ensures
        v2.h3s.conn.v_phase_spec() is Open ==> log_moved(v1.h3s.conn.ld, v2.h3s.conn.ld, v1.h3s.conn.paths.paths, v2.h3s.conn.paths.paths, v2.log, i,
            v1.h3s.conn.now, v1.h3s.conn.hs.hs_path, path) && v2.h3s.conn.hs.hs_path == v1.h3s.conn.hs.hs_path && v2.h3s.conn.now == v1.h3s.conn.now,
{
    if v2.h3s.conn.v_phase_spec() is Open {
        assert(v2.h3s.conn.hs.hs_path == v1.h3s.conn.hs.hs_path && v2.h3s.conn.now == v1.h3s.conn.now) by {
            reveal(quic::api_spec::conn_fed::conn_fed);
            reveal(quic::api_spec::conn_fed::takes_fed);
            lemma_ran_fed(v1, v2, v1.h3s.conn.now);
            reveal(ran);
        }
        lemma_moved_fed(v1.h3s.conn.ld, v1.h3s.conn.paths.paths, v1, v2, i, v1.h3s.conn.now, v1.h3s.conn.hs.hs_path, path);
    }
}

/// A pump that refeeds the kept datagram.
#[verifier::spinoff_prover]
proof fn lemma_pump_refed_read(v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer, new: SpecQuicServer, ev: Seq<AppEvent>, now: u64, r: SpecRand,
    path: PathId, i: nat)
    requires
        v3 != (SpecQuicServer { stash: v3.stash, ..v2 }),
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, new, Seq::empty(), ev),
        new.h3s.conn.v_phase_spec() is Open,
        v_fed_kept(v2.h3s.conn, v1.h3s.conn),
        v2.stash matches Some(x) ==> x.1 == path,
        v2.h3s.conn.v_phase_spec() is Open ==> log_moved(v1.h3s.conn.ld, v2.h3s.conn.ld, v1.h3s.conn.paths.paths, v2.h3s.conn.paths.paths, v2.log, i,
            v1.h3s.conn.now, v1.h3s.conn.hs.hs_path, path) && v2.h3s.conn.hs.hs_path == v1.h3s.conn.hs.hs_path && v2.h3s.conn.now == v1.h3s.conn.now,
        v1.h3s.conn.now >= now,
        clamped(now, v1.h3s.conn.now) == v1.h3s.conn.now,
        i <= v2.log.len(),
    ensures
        log_moved(v1.h3s.conn.ld, new.h3s.conn.ld, v1.h3s.conn.paths.paths, new.h3s.conn.paths.paths, new.log, i, v1.h3s.conn.now,
            v1.h3s.conn.hs.hs_path, path),
        v1.h3s.conn.rs is Some ==> new.h3s.conn.ld.grew(v1.h3s.conn.ld)
            && ld_on(v1.h3s.conn.ld, new.h3s.conn.ld, path_slot(v1.h3s.conn.paths.paths.active_spec())),
{
    let (o, p0, t, hs) = (v1.h3s.conn.ld, v1.h3s.conn.paths.paths, v1.h3s.conn.now, v1.h3s.conn.hs.hs_path);
    let q = path_slot(p0.active_spec());
    reveal(pump_refeed);
    let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
        pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
    assert(p == path && h3s_step_refeed_kp(v2.h3s, v2.keys, v2.kp, v2.failed_lh, qs_nn(v2), d, p, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh)
        && rx_logged(v2, s2b, d) && conn_moved(v2.h3s.conn, s2b.h3s.conn, v2.log, s2b.log, p)
        && (s2b.h3s.conn == v2.h3s.conn ==> s2b.log == v2.log)
        && (exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb))
        && qs_kp_glue(s2b, s3)) by {
        reveal(pump_refed);
    }
    assert(s3.h3s.conn.v_phase_spec() is Open) by {
        reveal(h3s_step_pump);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_kept(new.h3s.conn, v3.h3s.conn);
    }
    lemma_ran_again(v2, s2b, s3, d, p, now, r, d.len());
    lemma_ran_refeed(v2, s2b, d, p, now, r.refeed);
    lemma_ran_fed(s2b, s3, now);
    assert(s2b.h3s.conn.v_phase_spec() is Open && v2.h3s.conn.v_phase_spec() is Open && s2b.h3s.conn.now == t) by {
        reveal(ran);
    }
    lemma_moved_again(o, p0, v2, s2b, s3, d, i, t, hs, p);
    lemma_moved_settled(o, p0, s3, v3, v3, new, now, i, t, hs, path, Seq::empty(), ev);
    if v1.h3s.conn.rs is Some {
        lemma_read_fed(v1, v2, q);
        assert(v2.h3s.conn.rs is Some) by {
            reveal(quic::api_spec::conn_on::conn_on);
        }
        assert(v2.h3s.conn.paths.paths == p0);
        lemma_read_refeed(v2, s2b, d, p, now, r.refeed);
        lemma_read_fed(s2b, s3, q);
        lemma_read_trans(v2, s2b, s3, q);
        lemma_read_trans(v1, v2, s3, q);
        lemma_read_settle(s3, v3, v3, new, now, Seq::empty(), ev, q);
        lemma_read_trans(v1, s3, new, q);
    }
}

/// `receive` on a connection still open after it: recovery and the path table went from the view's before it to the view's
/// after it by the entries it added, one packet at a time (`log_moved`), `hs` the handshake's path before it.
#[verifier::spinoff_prover]
pub proof fn lemma_moved_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        old.h3s.conn.v_phase_spec() is Open,
        log_moved(old.h3s.conn.ld, new.h3s.conn.ld, old.h3s.conn.paths.paths, new.h3s.conn.paths.paths, new.log, old.log.len(),
            clamped(now, old.h3s.conn.now), old.h3s.conn.hs.hs_path, path),
{
    assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
        reveal(receive_step);
    }
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_moved_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

#[verifier::spinoff_prover]
proof fn lemma_moved_mid(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        old.h3s.conn.v_phase_spec() is Open,
        log_moved(old.h3s.conn.ld, new.h3s.conn.ld, old.h3s.conn.paths.paths, new.h3s.conn.paths.paths, new.log, old.log.len(),
            clamped(now, old.h3s.conn.now), old.h3s.conn.hs.hs_path, path),
{
    let (c0, t) = (old.h3s.conn, clamped(now, old.h3s.conn.now));
    let (hs, p0, i) = (c0.hs.hs_path, c0.paths.paths, old.log.len());
    lemma_ran_settle(s3, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, now, now, Seq::empty(), ev);
    lemma_ran_first(old, s1, d, path, now, r.conn);
    lemma_ran_fed(s1, s2, now);
    let refeeds = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt);
    if refeeds {
        if s2.h3s.conn.v_phase_spec() is Open {
            lemma_ran_refeed(s2, s2b, d, path, now, r.refeed);
            lemma_ran_fed(s2b, s3, now);
        } else {
            lemma_ran_ended(s2, s2b, s3, d, path, now, r, feed_max(d));
        }
    }
    assert(s3.h3s.conn.v_phase_spec() is Open);
    assert(s2.h3s.conn.v_phase_spec() is Open && s1.h3s.conn.v_phase_spec() is Open && c0.v_phase_spec() is Open);
    assert(s1.h3s.conn.now == t && s2.h3s.conn.now == t);
    lemma_moved_half(old, s1, s2, d, path, now, r.conn);
    if refeeds {
        assert(s2b.h3s.conn.v_phase_spec() is Open && s2b.h3s.conn.now == t);
        lemma_moved_again(c0.ld, p0, s2, s2b, s3, d, i, t, hs, path);
    }
    lemma_moved_settled(c0.ld, p0, s3, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, now, i, t, hs, path, Seq::empty(), ev);
}

} // verus!
