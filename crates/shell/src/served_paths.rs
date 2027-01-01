//! What a send needs of the paths' timers (rows mm-late-answer, mm-rec-paths): no validation on a path of the connection
//! is over at the server's clock (`paths_served`). The connection's due timers served give it (`lemma_later_served`), a new
//! connection has it (`lemma_born_served`), and every call keeps it: a send begins each wait it adds (`lemma_transmit_served`),
//! and a call that sends nothing begins none (`lemma_served_on`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::chal_poll::lemma_send_open;
#[cfg(verus_keep_ghost)]
use crate::chal_wait::asks_one;
#[cfg(verus_keep_ghost)]
use crate::theorem::{conn_open, sends_chain, sent_at, sent_ok, SpecServer};
#[allow(unused_imports)]
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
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
use quic::path::{expired, Paths};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{conn_fed, trs_lawful};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_on::{conn_on, lemma_on_counted, of_send, trs_on};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::conn_paths;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr_grew;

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
    ps.wf() && forall|p: PathId| #[trigger] ps.has(p) ==> !expired(ps.path(p), now)
}

/// What a connection may be sent from: it is not open, or no validation on its paths is over.
pub open spec fn may_send(q: SpecQuicServer, now: u64) -> bool {
    !conn_open(q) || paths_served(q, now)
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

proof fn lemma_quiet_waits(t: Seq<AmpEv>, u: Seq<AmpEv>, now: u64)
    requires
        t.len() <= u.len(),
        u.take(t.len() as int) == t,
        forall|i: int| t.len() <= i < u.len() ==> !((#[trigger] u[i]) is Asked),
        waits(val_run(t), now),
    ensures
        waits(val_run(u), now),
    decreases u.len(),
{
    if u.len() == t.len() {
        assert(u =~= t);
    } else {
        let d = u.drop_last();
        assert(d.take(t.len() as int) =~= t);
        assert forall|i: int| t.len() <= i < d.len() implies !((#[trigger] d[i]) is Asked) by {
            assert(d[i] == u[i]);
        }
        lemma_quiet_waits(t, d, now);
        assert(!(u[u.len() - 1] is Asked));
        assert(val_run(u) == val_step(val_run(d), u.last()));
    }
}

/// A call that sends nothing and adds no path keeps them so.
#[verifier::spinoff_prover]
pub proof fn lemma_served_on(a: SpecQuicServer, b: SpecQuicServer, now: u64)
    requires
        conn_on(a.h3s.conn, b.h3s.conn),
        forall|p: PathId| #[trigger] b.h3s.conn.paths.paths.has(p) ==> a.h3s.conn.paths.paths.has(p),
        b.h3s.conn.paths.paths.wf(),
        paths_served(a, now),
    ensures
        paths_served(b, now),
{
    let (x, y) = (a.h3s.conn.paths.paths, b.h3s.conn.paths.paths);
    reveal(conn_on);
    reveal(trs_on);
    x.lemma_wf();
    y.lemma_wf();
    assert forall|p: PathId| #[trigger] y.has(p) implies !expired(y.path(p), now) by {
        assert(x.has(p));
        assert(x.ever(p) && y.ever(p));
        x.lemma_val(p);
        y.lemma_val(p);
        assert(!expired(x.path(p), now));
        let (t, u) = (tr(x, p), tr(y, p));
        assert(tr_grew(t, u));
        assert(u.take(t.len() as int) =~= t);
        assert forall|i: int| t.len() <= i < u.len() implies !((#[trigger] u[i]) is Asked) by {
            assert(!of_send(u[i]));
        }
        assert(waits(val_run(t), now));
        lemma_quiet_waits(t, u, now);
    }
}

/// A step quic feeds the connection sends nothing, and a path it adds has no history (`conn_fed`): so it keeps them so.
#[verifier::spinoff_prover]
pub proof fn lemma_served_fed(a: SpecQuicServer, b: SpecQuicServer, path: Option<PathId>, n: nat, now: u64)
    requires
        conn_fed(a.h3s.conn, b.h3s.conn, path, n),
        b.h3s.conn.paths.paths.wf(),
        paths_served(a, now),
    ensures
        paths_served(b, now),
{
    reveal(conn_fed);
    let (x, y) = (a.h3s.conn.paths.paths, b.h3s.conn.paths.paths);
    x.lemma_wf();
    y.lemma_wf();
    assert forall|p: PathId| #[trigger] y.has(p) implies !expired(y.path(p), now) by {
        let (t, u) = (tr(x, p), tr(y, p));
        assert(tr_grew(t, u));
        assert(u.take(t.len() as int) =~= t);
        assert forall|i: int| t.len() <= i < u.len() implies !((#[trigger] u[i]) is Asked) by {
            assert(!of_send(u[i]));
        }
        assert(waits(val_run(t), now)) by {
            if x.has(p) {
                assert(x.ever(p));
                x.lemma_val(p);
                assert(!expired(x.path(p), now));
            } else {
                assert(!x.ever(p));
                assert(t =~= Seq::empty());
            }
        }
        lemma_quiet_waits(t, u, now);
        assert(y.ever(p));
        y.lemma_val(p);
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
        ps.lemma_val(p);
        let t = tr(ps, p);
        let e = Seq::<AmpEv>::empty();
        assert(t.take(0) =~= e);
        assert forall|i: int| 0 <= i < t.len() implies !((#[trigger] t[i]) is Asked) by {
            reveal(conn_fed);
            assert(tr(c0.paths.paths, p).len() == 0);
            assert(!of_send(t[i]));
        }
        assert(val_run(e).challenge is None);
        lemma_quiet_waits(e, t, now);
    }
}

/// A record counted sends nothing.
pub proof fn lemma_served_counted(a: SpecQuicServer, b: SpecQuicServer, now: u64)
    requires
        quictls::api::qs_count_step(a, b),
        conn_paths(b.v_conn_spec()) == conn_paths(a.v_conn_spec()),
        conn_inv(b.v_conn_spec()),
        paths_served(a, now),
    ensures
        paths_served(b, now),
{
    let (x, y) = (a.h3s.conn, b.h3s.conn);
    lemma_on_counted(x, y);
    assert(y.paths.paths.wf()) by {
        reveal(trs_lawful);
    }
    assert forall|p: PathId| #[trigger] y.paths.paths.has(p) implies x.paths.paths.has(p) by {
        assert(conn_paths(y).contains(p));
    }
    lemma_served_on(a, b, now);
}

/// The connection's timers later than `now`, its paths' are.
pub proof fn lemma_later_served(q: SpecQuicServer, now: u64)
    requires
        conn_inv(q.v_conn_spec()),
        q.v_conn_spec().v_phase_spec() is Open,
        q.v_conn_spec().v_timers_later(now),
    ensures
        paths_served(q, now),
{
    assert(q.h3s.conn.paths.paths.wf()) by {
        reveal(trs_lawful);
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_timers_later(q.v_conn_spec(), now);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(q.v_conn_spec());
}

/// A view whose connections are as kept and whose timers on `c` are all later than `now`: `c` may be sent from.
pub proof fn lemma_run_may_send(v: SpecServer, c: ConnId, now: u64)
    requires
        crate::dropped::slots_sound(v),
        crate::wake::timers_run(v, c, now),
        v.slots.contains_key(c),
        now < u64::MAX,
    ensures
        may_send(v.slots[c].q, now),
{
    let q = v.slots[c].q;
    if conn_open(q) {
        assert(conn_inv(q.v_conn_spec())) by {
            reveal(crate::dropped::slots_sound);
            reveal(crate::dropped::slot_sound);
        }
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(q.v_conn_spec());
        lemma_later_served(q, now);
    }
}

/// A send keeps them so.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_served(a: SpecQuicServer, now: u64, b: SpecQuicServer, p: PathId, out: Seq<u8>)
    requires
        transmit_step(a, now, b, Some(p), out),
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

/// So does each state of a transmit unit's sends.
pub proof fn lemma_chain_served(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sent_ok(old, slot, now, new),
        sends_chain(old, slot, now, new, chain, paths),
        conn_open(old.slots[slot].q) ==> paths_served(old.slots[slot].q, now),
        0 <= i <= new.hist.len() - old.hist.len(),
        now < u64::MAX,
    ensures
        conn_open(chain[i]) ==> paths_served(chain[i], now),
    decreases i,
{
    if i > 0 {
        lemma_chain_served(old, slot, now, new, chain, paths, i - 1);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, i - 1));
        let (a, b) = (chain[i - 1], chain[i]);
        let e = new.hist[old.hist.len() + i - 1];
        if conn_open(b) {
            let out = e->Sent_bytes;
            assert(transmit_step(a, now, b, Some(paths[i - 1]), out));
            let (s, d) = lemma_send_open(a, now, b, paths[i - 1], out);
            assert(b.h3s.conn.paths.paths.wf()) by {
                reveal(transmit_step);
                reveal(trs_lawful);
            }
            lemma_transmit_served(a, now, b, paths[i - 1], out);
        }
    }
}

} // verus!
