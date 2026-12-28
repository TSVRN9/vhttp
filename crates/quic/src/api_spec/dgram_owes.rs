//! Things `conn_step_on_datagram` owes, said of the relation itself: every server that meets it does them.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conn_step::conn_step_on_datagram;
#[cfg(verus_keep_ghost)]
use super::conn_paths::{conn_probes_kept, path_unprobed};
#[cfg(verus_keep_ghost)]
use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::echoes::{asked_out, asked_too};
#[cfg(verus_keep_ghost)]
use super::path_heard::{path_ev_ok, paths_heard, tr, tr_grew};
#[cfg(verus_keep_ghost)]
use super::path_run::{path_ran, val_run, PathVal};
#[cfg(verus_keep_ghost)]
use crate::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use crate::codes::MIN_INITIAL_DATAGRAM;
#[cfg(verus_keep_ghost)]
use crate::conn::packet_refused;
#[cfg(verus_keep_ghost)]
use crate::datagram::{PathId, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::path::PathState;
#[cfg(verus_keep_ghost)]
use crate::payload::PacketKind;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# To ensure that the path MTU is large enough, the endpoint
//# MUST perform a second path validation by sending a PATH_CHALLENGE
//# frame in a datagram of at least 1200 bytes.
/// A datagram that leaves a path, active or not, newly without its second validation while a probe draw is left, is
/// refused.
pub proof fn lemma_unprobed_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>, q: PathId)
    requires
        path_unprobed(new.paths.paths, q),
        !path_unprobed(old.paths.paths, q),
        new.paths.chal_used < 2,
    ensures
        !conn_step_on_datagram(old, new, path, len, ps, error, now, rand),
{
    if conn_step_on_datagram(old, new, path, len, ps, error, now, rand) {
        assert(conn_probes_kept(old, new));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14
//# Therefore, an endpoint MUST NOT close a connection
//# when it receives a datagram that does not meet size constraints; the
//# endpoint MAY discard such datagrams.
/// An open connection that a datagram of less than 1200 bytes closes, closes for a packet that is not an Initial: one of
/// its frames, or the packet in error. The Initial packets, which the size rule is about, are no ground.
pub proof fn lemma_short_close_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(old, new, path, len, ps, error, now, rand),
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Closing,
        len < MIN_INITIAL_DATAGRAM,
    ensures
        new.v_close_spec() matches Some((_, c, _)) && ((exists|i: int| 0 <= i < ps.len() && !((#[trigger] ps[i]).kind is Initial)
            && packet_refused(old.v_out_log(), ps[i], c)) || (error matches Some((_, h)) && !(h.kind is Initial))),
{
    assert(new.v_close_spec() is Some) by {
        reveal(crate::conn::conn_close_refused);
    }
    if ps.len() == 0 {
        assert(error matches Some((_, h)) && old.v_gate_spec(path, len, h));
        crate::conn::lemma_gate_first(old, path, len, (error->0).1);
    } else {
        let took = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] new.v_dgram_in(old, ps, took, error)
            && (new.v_phase_spec() is Open ==> new.v_dgram_took(old, path, ps, took)) && crate::rfc_conn::conn_took_logged(old, new, path, len, now, ps, error, took);
        assert(crate::conn::conn_firsts(old, new, len, ps, error, took)) by {
            reveal(crate::rfc_conn::conn_took_logged);
            reveal(crate::conn::conn_marked);
        }
        if crate::conn::closed_by_taken(old, new, ps, took) {
            let c = (new.v_close_spec()->0).1;
            let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && packet_refused(old.v_out_log(), ps[i], c);
            assert(crate::conn::first_fits(old, len, ps[i]));
        }
    }
}

/// The path still waits for the answer to the challenge with the data `d`, or is validated.
spec fn waits_or_won(v: PathVal, d: [u8; 8]) -> bool {
    (!v.owed && (v.challenge matches Some(c) && c.0 == d)) || v.state is Validated
}

/// Events among which no challenge is started, sent or given up keep it.
proof fn lemma_run_waits(t: Seq<AmpEv>, u: Seq<AmpEv>, d: [u8; 8])
    requires
        tr_grew(t, u),
        waits_or_won(val_run(t), d),
        forall|i: int| t.len() <= i < u.len() ==> !((#[trigger] u[i]) is Started) && !(u[i] is Asked) && !(u[i] is Expired),
    ensures
        waits_or_won(val_run(u), d),
    decreases u.len(),
{
    if t.len() == u.len() {
        assert(t =~= u);
    } else {
        let v = u.drop_last();
        assert forall|i: int| t.len() <= i < v.len() implies !((#[trigger] v[i]) is Started) && !(v[i] is Asked) && !(v[i] is Expired) by {
            assert(v[i] == u[i]);
        }
        assert(tr_grew(t, v)) by {
            assert forall|i: int| 0 <= i < t.len() implies #[trigger] v[i] == t[i] by {
                assert(u[i] == t[i]);
            }
        }
        lemma_run_waits(t, v, d);
        assert(!(u[u.len() - 1] is Started) && !(u[u.len() - 1] is Asked) && !(u[u.len() - 1] is Expired));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.3
//# Path validation succeeds when a PATH_RESPONSE frame is received that
//# contains the data that was sent in a previous PATH_CHALLENGE frame.
/// A PATH_RESPONSE processed that carries the data of a challenge out on path `q` validates it, unless the datagram had
/// a new challenge started there, or another path waited on the same data (chance alone).
pub proof fn lemma_response_validates_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>, q: PathId, d: [u8; 8], k: int)
    requires
        conn_inv(old),
        conn_inv(new),
        conn_step_on_datagram(old, new, path, len, ps, error, now, rand),
        new.v_phase_spec() is Open,
        asked_out(old, q, d),
        new.paths.paths.has(q),
        old.rx_log.len() <= k < new.rx_log.len(),
        new.rx_log[k].p.frames.contains(SpecFrame::PathResponse(d@)),
        !asked_too(old, q, d),
    ensures
        new.paths.paths.state_spec(q) is Validated || exists|n: int| tr(old.paths.paths, q).len() <= n < tr(new.paths.paths, q).len()
            && (#[trigger] tr(new.paths.paths, q)[n]) is Started,
{
    assert(old.rs is Some && new.rs is Some) by {
        reveal(crate::conn::conn_ld_ok);
    }
    super::conn_fed::lemma_fed_datagram(old, new, path, len, ps, error, now, rand);
    assert(!asked_out(new, q, d)) by {
        reveal(super::conn_fed::conn_fed);
        reveal(super::echoes::echoes_fed);
        reveal(super::echoes::asks_fed);
        assert(super::conn_fed::answers(new.rx_log[k], d@));
    }
    let w = new.v_rx_paths(old, len as nat, rand);
    crate::conn::lemma_rx_rec_steps_unfold(old.rs, new.rs, old.ld, new.ld, path, ps, new.v_now_spec(), old.v_peer_ack_tp_spec(), new.v_rx_rec_req(old, path), w);
    let evs = choose|evs: Seq<crate::conn::RxRecEv>| #[trigger] crate::conn::rx_paths_ok(w, evs, path, ps, new.v_now_spec(), old.v_peer_ack_tp_spec());
    super::conn_vocab::unfold::lemma_unfold_v_rx_paths(new, old, len as nat, rand);
    let cx = crate::conn::RxCx { path, packets: ps, now: new.v_now_spec(), tp: old.v_peer_ack_tp_spec(), at: old.paths.paths.active_spec(), len: len as nat, rand };
    assert(paths_heard(old.paths.paths, new.paths.paths, evs, w.hs, cx, true));
    let (a, b) = (old.paths.paths, new.paths.paths);
    let (t, u) = (tr(a, q), tr(b, q));
    assert(tr_grew(t, u) && forall|n: int| t.len() <= n < u.len() ==> path_ev_ok(#[trigger] u[n], q, evs, w.hs, cx)) by {
        reveal(paths_heard);
    }
    if !(exists|n: int| t.len() <= n < u.len() && (#[trigger] u[n]) is Started) {
        reveal(crate::api_spec::conn_fed::trs_lawful);
        a.lemma_wf();
        b.lemma_wf();
        let (x, y) = (a.path(q), b.path(q));
        assert(crate::path::path_ok(x) && crate::path::path_ok(y));
        assert(path_ran(x) && path_ran(y));
        reveal(path_ran);
        assert forall|n: int| t.len() <= n < u.len() implies !((#[trigger] u[n]) is Started) && !(u[n] is Asked) && !(u[n] is Expired) by {
            assert(path_ev_ok(u[n], q, evs, w.hs, cx));
        }
        assert(waits_or_won(val_run(t), d));
        lemma_run_waits(t, u, d);
        assert(!crate::path::answers(y, d));
    }
}

} // verus!
