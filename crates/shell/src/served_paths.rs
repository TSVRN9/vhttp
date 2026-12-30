//! What a send needs of the paths' timers (rows mm-late-answer, mm-rec-paths): no validation on a path of the connection
//! is over at the server's clock (`paths_served`). The connection's due timers served give it (`lemma_later_served`), and a
//! send keeps it (`lemma_transmit_served`): it appends only its responses, its challenges, whose wait begins then, and its
//! bytes to one path's history.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::chal_poll::lemma_send_open;
#[cfg(verus_keep_ghost)]
use crate::chal_wait::asks_one;
#[cfg(verus_keep_ghost)]
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_chal_pto, conn_paths_sent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{asked_pto, frame_out, path_frames, paths_sent, tr};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::{val_run, val_step, PathVal};
#[cfg(verus_keep_ghost)]
use quic::datagram::{PathId, SpecOutDatagram};
#[cfg(verus_keep_ghost)]
use quic::path::{expired, path_ok, timed, Paths};
#[cfg(verus_keep_ghost)]
use quic::api_spec::chals_by::asked_data;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{conn_fed, trs_lawful};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_on::of_send;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::lemma_out_sent;
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::tp::TransportParams;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::accepted_ok;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::lemma_feds_accept;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecRand;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;

verus! {

/// No validation on a path `q` holds is over at `now`.
pub open spec fn paths_served(q: SpecQuicServer, now: u64) -> bool {
    let ps = q.h3s.conn.paths.paths;
    forall|p: PathId| #[trigger] ps.has(p) ==> !expired(ps.path(p), now)
}

/// No challenge sent and waited for has been waited for long enough.
spec fn waits(v: PathVal, now: u64) -> bool {
    v.challenge is Some && !v.owed ==> now < (v.challenge->0).1
}

/// The events one datagram writes: a response, a challenge asked at `at` with a wait, or its bytes.
spec fn in_send(e: AmpEv, at: u64, now: u64) -> bool {
    match e {
        AmpEv::Echoed(_) | AmpEv::Sent(_) => true,
        AmpEv::Asked { now: t, pto_us, .. } => t == at && at >= now && pto_us > 0,
        _ => false,
    }
}

proof fn lemma_send_waits(t: Seq<AmpEv>, u: Seq<AmpEv>, at: u64, now: u64)
    requires
        t.len() <= u.len(),
        u.take(t.len() as int) == t,
        forall|i: int| t.len() <= i < u.len() ==> in_send(#[trigger] u[i], at, now),
        waits(val_run(t), now),
        now < u64::MAX,
    ensures
        waits(val_run(u), now),
    decreases u.len(),
{
    if u.len() == t.len() {
        assert(u =~= t);
    } else {
        let d = u.drop_last();
        assert(d.take(t.len() as int) =~= t);
        assert forall|i: int| t.len() <= i < d.len() implies in_send(#[trigger] d[i], at, now) by {
            assert(d[i] == u[i]);
        }
        lemma_send_waits(t, d, at, now);
        assert(in_send(u[u.len() - 1], at, now));
        assert(val_run(u) == val_step(val_run(d), u.last()));
    }
}

/// The paths' step of a datagram sent keeps every path's validation running.
#[verifier::spinoff_prover]
proof fn lemma_sent_served(a: Paths, b: Paths, d: SpecOutDatagram, at: u64, now: u64, pto: u64)
    requires
        paths_sent(a, b, Some(d), at),
        asked_pto(a, b, d.path, pto),
        pto > 0,
        asks_one(d) ==> at >= now,
        a.wf(),
        b.wf(),
        forall|p: PathId| #[trigger] b.has(p) == a.has(p),
        forall|p: PathId| #[trigger] a.has(p) ==> !expired(a.path(p), now),
        now < u64::MAX,
    ensures
        forall|p: PathId| #[trigger] b.has(p) ==> !expired(b.path(p), now),
{
    reveal(paths_sent);
    reveal(asked_pto);
    a.lemma_wf();
    b.lemma_wf();
    assert forall|p: PathId| #[trigger] b.has(p) implies !expired(b.path(p), now) by {
        assert(a.has(p));
        assert(a.ever(p) && b.ever(p));
        a.lemma_val(p);
        b.lemma_val(p);
        assert(!expired(a.path(p), now));
        let t = tr(a, p);
        let u = tr(b, p);
        assert(waits(val_run(t), now));
        if p != d.path {
            assert(u == t);
        } else {
            let fs = path_frames(d);
            let n = quic::datagram::out_datagram_len(d);
            assert(u.take(t.len() as int) =~= t);
            assert forall|i: int| t.len() <= i < u.len() implies in_send(#[trigger] u[i], at, now) by {
                if i < u.len() - 1 {
                    let j = i - t.len();
                    assert(frame_out(u[t.len() + j], fs[j], at, n));
                    if fs[j] is PathChallenge {
                        assert(asks_one(d)) by {
                            assert(fs == d.packets[0].frames);
                            assert(d.packets[0].frames[j] is PathChallenge);
                        }
                    }
                } else {
                    assert(u[i] == u.last());
                }
            }
            lemma_send_waits(t, u, at, now);
        }
        assert(waits(val_run(u), now));
    }
}

proof fn lemma_none_asked(t: Seq<AmpEv>)
    requires
        forall|i: int| 0 <= i < t.len() ==> !((#[trigger] t[i]) is Asked),
    ensures
        asked_data(t).len() == 0,
    decreases t.len(),
{
    if t.len() > 0 {
        assert forall|i: int| 0 <= i < t.len() - 1 implies !((#[trigger] t.drop_last()[i]) is Asked) by {
            assert(t.drop_last()[i] == t[i]);
        }
        lemma_none_asked(t.drop_last());
        assert(t.last() == t[t.len() - 1]);
    }
}

/// A connection the datagram `d` made has sent no challenge: none of its validations is over at any time.
#[verifier::spinoff_prover]
pub proof fn lemma_born_served(d: Seq<u8>, path: PathId, at: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>, now: u64)
    requires
        accepted_ok(d, path, at, r, tp, Some(q), ev),
    ensures
        paths_served(q, now),
{
    let c0 = lemma_feds_accept(d, path, at, r, tp, q, ev);
    let ps = q.h3s.conn.paths.paths;
    assert(ps.wf()) by {
        reveal(accepted_ok);
        reveal(trs_lawful);
    }
    ps.lemma_wf();
    assert forall|p: PathId| #[trigger] ps.has(p) implies !expired(ps.path(p), now) by {
        assert(ps.ever(p));
        let t = tr(ps, p);
        assert forall|i: int| 0 <= i < t.len() implies !((#[trigger] t[i]) is Asked) by {
            reveal(conn_fed);
            assert(tr(c0.paths.paths, p).len() == 0);
            assert(!of_send(t[i]));
        }
        lemma_none_asked(t);
        if timed(ps.path(p)) {
            assert(path_ok(ps.path(p)));
            lemma_out_sent(ps.path(p));
        }
    }
}

/// The connection's timers later than `now`, its paths' are.
pub proof fn lemma_later_served(q: SpecQuicServer, now: u64)
    requires
        q.v_conn_spec().v_phase_spec() is Open,
        q.v_conn_spec().v_timers_later(now),
    ensures
        paths_served(q, now),
{
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_timers_later(q.v_conn_spec(), now);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(q.v_conn_spec());
}

/// A send keeps them so.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_served(a: SpecQuicServer, now: u64, b: SpecQuicServer, p: PathId, out: Seq<u8>)
    requires
        transmit_step(a, now, b, Some(p), out),
        a.h3s.conn.paths.paths.wf(),
        b.h3s.conn.paths.paths.wf(),
        paths_served(a, now),
        now < u64::MAX,
    ensures
        paths_served(b, now),
{
    let (s, d) = lemma_send_open(a, now, b, p, out);
    let pto = conn_chal_pto(s, d.path);
    assert(pto > 0);
    lemma_sent_served(s.paths.paths, b.h3s.conn.paths.paths, d, b.h3s.conn.now, now, pto);
}

} // verus!
