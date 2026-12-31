//! The shell's own calls on a slot after a unit's main step (`Unit::Slot` steps): the connection retired if Closed (9b4
//! D9), the CID updates polled and applied to the table in order (T1's (a), RFC 9000 §5.1), and the next held request
//! answered by the handler (`RESP_PER_UNIT`, C34).
use vstd::prelude::*;

use super::costs::*;
use super::events::*;
use super::needs::*;
#[cfg(verus_keep_ghost)]  // spec fns and lemmas: erased in a plain build
use super::qsg_needs::lemma_qsg_paths;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_view::qs_paths_same;
use super::state::SlotG;
#[cfg(verus_keep_ghost)]
use super::state::idx_of;
#[allow(unused_imports)]
use super::routes::*;
use crate::backlog::IdRing;
use crate::timers::TimerIndex;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::units::work_due;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_req_due;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::route::MAX_CONNS;
#[cfg(verus_keep_ghost)]
use super::tail_view::*;
#[cfg(verus_keep_ghost)]
use crate::wake::{lemma_shell_woken, ready, woken};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::qs_next_timeout_kp;
#[cfg(verus_keep_ghost)]
use crate::handler::{c_authority, c_resp, resp_size, RESP_MAX};
use crate::handler::{answer, StaticHandler};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::handler::spec_answer;
use loader::load::names::Names;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quictls::api::conn_ended;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::units::torn;
#[cfg(verus_keep_ghost)]  // a lemma: erased in a plain build
use quictls::ended::lemma_left_swept;
use byteq::budget::Budget;
use byteq::capvec::CapVec;
use h3::message::Response;
use quic::api::route::RouteApi;
#[cfg(verus_keep_ghost)]
use quic::api::route::route_size;
#[cfg(verus_keep_ghost)]
use quic::conn::B_PUMP;
use quic::route::{CidUpdate, ConnId};
#[allow(unused_imports)]
use quic::route::SpecTable;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecQuicServer;
#[allow(unused_imports)]
use quictls::api::QuicServerApi;
#[cfg(verus_keep_ghost)]
use quictls::api::{mem_qs, x_qs_bytes, x_qs_respond};

#[cfg(verus_keep_ghost)]
use quic::api::route::route_step_apply;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::respond_step;
#[cfg(verus_keep_ghost)]
use quic::rfc_resets::{lemma_polled_held, tokens_held};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_poll_cids_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{
    lemma_unfold_v_hs_dl_spec, lemma_unfold_v_hs_term, lemma_unfold_v_live, lemma_unfold_v_phase_spec,
    lemma_unfold_v_closed_retired, lemma_unfold_v_crx_spec, lemma_unfold_v_crypto_held, lemma_unfold_v_timers_cover, lemma_unfold_v_timers_later,
    lemma_unfold_v_td_pending, lemma_unfold_v_crypto_td_total,
};
#[cfg(verus_keep_ghost)]
use crate::mem_ask::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::mem_ask::*;

verus! {

/// Applies connection `c`'s updates `out` to the table in order (`route_applied`), each CID update succeeding
/// (`apply_pre`, SCT-R10): `c`'s keys become N11's `s1`, every other key kept.
pub fn apply_all<R: RouteApi>(
    route: &mut R,
    c: ConnId,
    out: &CapVec<CidUpdate>,
    Ghost(s0): Ghost<Set<Seq<u8>>>,
    Ghost(s1): Ghost<Set<Seq<u8>>>,
    Ghost(ks): Ghost<Seq<Seq<u8>>>,
    Tracked(b): Tracked<&mut Budget>,
)
    requires
        old(route).wf(),
        out.wf(),
        out@.len() <= POLL_OUT_CAP,
        old(b).n() >= POLL_OUT_CAP as nat * x_rt(),
        apply_pre(old(route).view(), c, s0, s1, ks, out@),
    ensures
        final(route).wf(),
        route_applied(old(route).view(), c, out@, final(route).view()),
        applied_ok(old(route).view(), c, s0, ks, out@, final(route).view()),
        old(b).n() - final(b).n() <= POLL_OUT_CAP as nat * x_rt(),
        R::capped() ==> final(b).asked() <= old(b).asked() + 34 * m_route_op(),
{
    let ghost t0 = route.view();
    let ghost b0 = b.n();
    let ghost mut ts = seq![t0];
    let ghost mut oks = Seq::<bool>::empty();
    let n = out.len();
    let mut j: usize = 0;
    proof {
        assert(out@.take(0) =~= Seq::<CidUpdate>::empty());
        lemma_applied_start(t0, c, s0, s1, ks, out@);
    }
    while j < n
        invariant
            R::capped() ==> b.asked() <= old(b).asked() + m_route_op() * j,
            route.wf(),
            out.wf(),
            n == out@.len(),
            n <= POLL_OUT_CAP,
            j <= n,
            route_chain(t0, c, out@.take(j as int), route.view(), ts, oks),
            applied_ok(t0, c, s0, ks, out@.take(j as int), route.view()),
            apply_pre(t0, c, s0, s1, ks, out@),
            b0 >= POLL_OUT_CAP as nat * x_rt(),
            b0 - b.n() <= j * x_rt(),
        decreases n - j,
    {
        proof {
            route.lemma_wf();
            lemma_route_size(route.view());
            lemma_rt_steps(j as nat);
        }
        let ghost t = route.view();
        let ok = route.apply(c, out.index(j), Tracked(b));
        proof {
            route.lemma_wf();
            lemma_apply_step(t0, c, s0, s1, ks, out@, j as int, t, route.view(), ok);
            let ts2 = ts.push(route.view());
            let oks2 = oks.push(ok);
            let o2 = out@.take(j + 1);
            assert(o2 =~= out@.take(j as int).push(out@[j as int]));
            assert forall|i: int| 0 <= i < o2.len() implies #[trigger] route_step_apply(
                ts2[i],
                ts2[i + 1],
                c,
                o2[i],
                oks2[i],
            ) by {
                if i < j {
                    assert(route_step_apply(ts[i], ts[i + 1], c, out@.take(j as int)[i], oks[i]));
                }
            }
            assert forall|i: int| 0 <= i < o2.len() && (o2[i] is Add || o2[i] is Remove) implies #[trigger] oks2[i] by {
                if i < j {
                    assert(o2[i] == out@.take(j as int)[i]);
                }
            }
            assert(route_chain(t0, c, o2, route.view(), ts2, oks2));
            ts = ts2;
            oks = oks2;
        }
        j += 1;
    }
    proof {
        assert(out@.take(n as int) =~= out@);
        assert(route_chain(t0, c, out@, route.view(), ts, oks));
        let x = x_rt();
        assert(n * x <= POLL_OUT_CAP as nat * x) by (nonlinear_arith)
            requires
                n <= POLL_OUT_CAP,
        ;
    }
}

/// `send_response` with a request due (no earlier output waiting) is not refused `Busy`.
proof fn lemma_due_not_busy(
    a: SpecQuicServer,
    id: u64,
    resp: h3::message::SpecResponse,
    fin: bool,
    b: SpecQuicServer,
    ev: Seq<quic::h3s_event::AppEvent>,
    r: Result<(), quic::h3_server_api::SendError>,
)
    requires
        respond_step(a, id, resp, fin, b, ev, r),
        quic::h3_server_api::h3s_req_due(a.h3s),
    ensures
        r != Err::<(), quic::h3_server_api::SendError>(quic::h3_server_api::SendError::Busy),
{
    reveal(respond_step);
    reveal(quic::api_spec::h3s_compose::h3s_step_send_response);
}

/// A field section's size is never negative.
proof fn lemma_fields_nonneg(f: Seq<(Seq<u8>, Seq<u8>)>)
    ensures
        h3::conn::spec_responses::fields_size(f) >= 0,
    decreases f.len(),
{
    if f.len() > 0 {
        lemma_fields_nonneg(f.drop_last());
    }
}

/// `tail`'s CID poll and its updates applied to the table.
pub(crate) fn tail_poll<'a, S: QsNeeds<'a>, R: RouteApi>(
    q: &mut S,
    route: &mut R,
    c: ConnId,
    Ghost(names): Ghost<Seq<Seq<u8>>>,
    Ghost(ks): Ghost<Seq<Seq<u8>>>,
    Tracked(b): Tracked<&mut Budget>,
)
    requires
        old(q).wf(),
        old(route).wf(),
        old(b).n() >= x_q(poll_bytes()) + POLL_OUT_CAP as nat * x_rt(),
        tail_pre::<S>(old(route).view(), c, old(q).view(), ks),
    ensures
        final(q).wf(),
        final(route).wf(),
        exists|out: Seq<quic::route::CidUpdate>| #[trigger] qs_poll_cids_step(old(q).view(), final(q).view(), out),
        route_by_poll(old(q).view(), final(q).view(), c, old(route).view(), final(route).view()),
        authority_judged(names, old(q).view(), final(q).view()),
        qs_paths_same(old(q).view(), final(q).view()),
        tail_post::<S>(old(route).view(), c, final(q).view(), final(route).view()),
        forall|t: u64| t < u64::MAX && #[trigger] woken(old(q).view(), t) ==> woken(final(q).view(), t),
        cids_in(old(route).view(), final(route).view(), ks),
        old(b).n() - final(b).n() <= x_q(poll_bytes()) + POLL_OUT_CAP as nat * x_rt(),
        calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_cids() + 34 * m_route_op(),
{
    let ghost t0 = route.view();
    proof {
        q.lemma_wf();
        lemma_q_le(
            q.view().v_conn_spec().v_updates_spec().len() * (quic::codes::MAX_CID_LEN as nat + 16),
            poll_bytes(),
            q.mem_len(),
        );
        route.lemma_wf();
    }
    let ghost a = q.view();
    let out = q.poll_cid_updates(Tracked(b));
    proof {
        lemma_tail_fresh::<S>(t0, c, a, ks);
        S::lemma_routed(a, q.view(), out@, arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(),
            arbitrary(), arbitrary(), arbitrary(), arbitrary());
        lemma_tail_apply_pre::<S>(t0, c, a, q.view(), ks, out@);
    }
    apply_all(route, c, &out, Ghost(S::cid_routed(a)), Ghost(S::cid_routed(q.view())), Ghost(ks), Tracked(b));
    proof {
        lemma_applied_in(t0, c, S::cid_routed(a), S::cid_routed(q.view()), ks, out@, route.view());
        q.lemma_wf();
        S::lemma_polled_rests(a, q.view(), out@);
        assert(rested::<S>(q.view())) by {
            reveal(named);
        }
        lemma_tail_post_poll::<S>(t0, c, a, q.view(), ks, out@, route.view());
        assert(qs_poll_cids_step(a, q.view(), out@) && route_applied(t0, c, out@, route.view()));
        assert(route_by_poll(a, q.view(), c, t0, route.view()));
        assert(authority_judged(names, a, q.view()));
        lemma_route_shell(a, q.view(), c, t0, route.view());
        lemma_qsg_paths(a, q.view(), 0);
        lemma_shell_woken(a, q.view());
    }
}

/// A call of the shell's own other than the poll (`a` to `z`), added to the tail's chain: the table stays as it is.
proof fn lemma_sent_push<'a, S: QsNeeds<'a>>(
    names: Seq<Seq<u8>>,
    t0: SpecTable,
    qs: Seq<SpecQuicServer>,
    ts: Seq<SpecTable>,
    c: ConnId,
    a: SpecQuicServer,
    z: SpecQuicServer,
    t: SpecTable,
)
    requires
        tail_chain(names, qs, ts, c),
        qs.last() == a,
        ts.last() == t,
        shell_sent(a, z),
        authority_judged(names, a, z),
        tail_post::<S>(t0, c, a, t),
    ensures
        tail_chain(names, qs.push(z), ts.push(t), c),
        qs.push(z)[0] == qs[0],
        ts.push(t)[0] == ts[0],
        tail_post::<S>(t0, c, z, t),
        qs_paths_same(a, z),
{
    lemma_sent_routes::<S>(a, z);
    lemma_tail_post_sent::<S>(t0, c, a, z, t);
    assert(route_by_poll(a, z, c, t, t));
    lemma_chain_push(names, qs, ts, c, z, t);
    lemma_route_shell(a, z, c, t, t);
    lemma_qsg_paths(a, z, 0);
}

/// `tail`'s answer `resp` to the request on `stream_id`, the next due.
fn tail_send<'a, S: QsNeeds<'a>>(
    q: &mut S,
    Ghost(names): Ghost<Seq<Seq<u8>>>,
    stream_id: u64,
    resp: &Response,
    Tracked(b): Tracked<&mut Budget>,
)
    requires
        old(q).wf(),
        h3s_req_due(old(q).view().h3s),
        quic::h3_server_api::h3s_next_req(old(q).view().h3s, stream_id),
        resp@ == spec_answer(names, old(q).view().h3s.held[stream_id]),
        resp_size(*resp) <= RESP_MAX,
        old(b).n() >= x_q(RESP_MAX as nat + B_PUMP as nat) + 1,
        tokens_held(old(q).view().v_conn_spec()),
    ensures
        final(q).wf(),
        tokens_held(final(q).view().v_conn_spec()),
        shell_answered(old(q).view(), final(q).view()),
        shell_sent(old(q).view(), final(q).view()),
        authority_judged(names, old(q).view(), final(q).view()),
        forall|t: u64| t < u64::MAX && #[trigger] woken(old(q).view(), t) ==> woken(final(q).view(), t),
        old(b).n() - final(b).n() <= x_q(RESP_MAX as nat + B_PUMP as nat) + 1,
        S::capped() ==> final(b).asked() <= old(b).asked() + m_respond(0x400),
{
    proof {
        q.lemma_wf();
        lemma_fields_nonneg(h3::conn::spec_responses::resp_fields(resp@));
        lemma_q_le(resp_size(*resp) as nat + B_PUMP as nat, RESP_MAX as nat + B_PUMP as nat, q.mem_len());
        lemma_m_respond(resp_size(*resp) as nat);
        lemma_ev_drop_values();
    }
    let ghost a = q.view();
    let (res, ev2) = q.send_response(stream_id, resp, true, Tracked(b));
    proof {
        assert(respond_step(a, stream_id, resp@, true, q.view(), ev2@, res));
        lemma_qs_conn(*q);
        quictls::held::lemma_held_respond(a, stream_id, resp@, true, q.view(), ev2@, res);
        lemma_shell_woken(a, q.view());
        lemma_due_not_busy(a, stream_id, resp@, true, q.view(), ev2@, res);
        assert(shell_answered(a, q.view()));
        assert(respond_step(a, stream_id, spec_answer(names, a.h3s.held[stream_id]), true, q.view(), ev2@, res));
        assert(request_answered(names, a, q.view()));
    }
    drop_events(ev2, 0, Tracked(b));
}

/// `tail`'s first call: a connection that has ended is retired, one still open left as it is.
fn tail_retire<'a, S: QsNeeds<'a>>(
    q: &mut S,
    Ghost(t0): Ghost<SpecTable>,
    Ghost(names): Ghost<Seq<Seq<u8>>>,
    Ghost(c): Ghost<ConnId>,
    Ghost(ks): Ghost<Seq<Seq<u8>>>,
    Tracked(b): Tracked<&mut Budget>,
)
    requires
        old(q).wf(),
        old(b).n() >= x_q(0),
        tail_pre::<S>(t0, c, old(q).view(), ks),
    ensures
        final(q).wf(),
        qs_retire_step(old(q).view(), final(q).view()),
        !(old(q).view().v_conn_spec().v_phase_spec() is Closed) ==> final(q).view() == old(q).view(),
        tail_pre::<S>(t0, c, final(q).view(), ks),
        tail_chain(names, seq![old(q).view()].push(final(q).view()), seq![t0].push(t0), c),
        qs_paths_same(old(q).view(), final(q).view()),
        old(b).n() - final(b).n() <= x_q(0),
        S::capped() ==> final(b).asked() <= old(b).asked() + m_small(),
{
    let ghost q0 = q.view();
    proof {
        q.lemma_wf();
        lemma_q_le(0, 0, q.mem_len());
    }
    q.retire(Tracked(b));
    proof {
        assert(shell_sent(q0, q.view()));
        lemma_sent_pre::<S>(t0, c, q0, q.view(), ks);
        assert(route_by_poll(q0, q.view(), c, t0, t0));
        lemma_chain_push(names, seq![q0], seq![t0], c, q.view(), t0);
        lemma_route_shell(q0, q.view(), c, t0, t0);
        lemma_qsg_paths(q0, q.view(), 0);
    }
}

/// Of `QuicServerApi::lemma_wf` only the memory bound: the rest is every invariant of the connection, which a fn that adds up costs has no use for.
proof fn lemma_qs_mem<'a, S: QsNeeds<'a>>(q: S)
    requires
        q.wf(),
    ensures
        q.mem_len() <= quictls::api::mem_qs(),
{
    q.lemma_wf();
}

/// And of it the connection's invariant.
proof fn lemma_qs_conn<'a, S: QsNeeds<'a>>(q: S)
    requires
        q.wf(),
    ensures
        quic::api::conn::conn_inv(q.view().v_conn_spec()),
{
    q.lemma_wf();
}

/// `tail`'s answer to the request on `stream_id`, then `retire`, for the answer may have ended the connection: two steps on `qs`, `ts`.
fn tail_reply<'a, S: QsNeeds<'a>>(
    q: &mut S,
    Ghost(names): Ghost<Seq<Seq<u8>>>,
    stream_id: u64,
    resp: &Response,
    Ghost(t0): Ghost<SpecTable>,
    Ghost(c): Ghost<ConnId>,
    Ghost(qs): Ghost<Seq<SpecQuicServer>>,
    Ghost(ts): Ghost<Seq<SpecTable>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: Ghost<SpecQuicServer>)
    requires
        old(q).wf(),
        h3s_req_due(old(q).view().h3s),
        quic::h3_server_api::h3s_next_req(old(q).view().h3s, stream_id),
        resp@ == spec_answer(names, old(q).view().h3s.held[stream_id]),
        resp_size(*resp) <= RESP_MAX,
        old(b).n() >= x_q(RESP_MAX as nat + B_PUMP as nat) + 1 + x_q(0) - SHELL_OPS,
        tail_chain(names, qs, ts, c),
        qs.last() == old(q).view(),
        tail_post::<S>(t0, c, old(q).view(), ts.last()),
        tokens_held(old(q).view().v_conn_spec()),
    ensures
        final(q).wf(),
        tokens_held(final(q).view().v_conn_spec()),
        shell_answered(old(q).view(), r@),
        qs_retire_step(r@, final(q).view()),
        tail_chain(names, qs.push(r@).push(final(q).view()), ts.push(ts.last()).push(ts.last()), c),
        qs.push(r@).push(final(q).view())[0] == qs[0],
        ts.push(ts.last()).push(ts.last())[0] == ts[0],
        tail_post::<S>(t0, c, final(q).view(), ts.last()),
        qs_paths_same(old(q).view(), final(q).view()),
        forall|t: u64| t < u64::MAX && #[trigger] woken(old(q).view(), t) ==> ready(final(q).view(), t),
        old(b).n() - final(b).n() <= x_q(RESP_MAX as nat + B_PUMP as nat) + 1 + x_q(0) - SHELL_OPS,
        S::capped() ==> final(b).asked() <= old(b).asked() + m_respond(0x400) + m_small(),
{
    let ghost q1 = q.view();
    let ghost t = ts.last();
    proof {
        lemma_qs_mem(*q);
        lemma_q_le(0, 0, q.mem_len());
    }
    tail_send(q, Ghost(names), stream_id, resp, Tracked(b));
    let ghost z0 = q.view();
    proof {
        lemma_sent_push::<S>(names, t0, qs, ts, c, q1, z0, t);
        lemma_qs_mem(*q);
        lemma_q_le(0, 0, q.mem_len());
    }
    q.retire(Tracked(b));
    proof {
        lemma_retire_ready(z0, q.view());
        lemma_retire_held(z0, q.view());
        lemma_sent_push::<S>(names, t0, qs.push(z0), ts.push(t), c, z0, q.view(), t);
    }
    Ghost(z0)
}

/// `tail`'s first two calls, `retire` and the CID poll: the connection between them, and the chain of the three states.
fn tail_first<'a, S: QsNeeds<'a>, R: RouteApi>(
    q: &mut S,
    route: &mut R,
    c: ConnId,
    Ghost(names): Ghost<Seq<Seq<u8>>>,
    Ghost(ks): Ghost<Seq<Seq<u8>>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: Ghost<(SpecQuicServer, Seq<SpecQuicServer>, Seq<SpecTable>)>)
    requires
        old(q).wf(),
        old(route).wf(),
        old(b).n() >= x_q(0) + x_q(poll_bytes()) + POLL_OUT_CAP as nat * x_rt(),
        tail_pre::<S>(old(route).view(), c, old(q).view(), ks),
    ensures
        final(q).wf(),
        final(route).wf(),
        qs_retire_step(old(q).view(), r@.0),
        r@.0.v_conn_spec().v_phase_spec() == final(q).view().v_conn_spec().v_phase_spec(),
        r@.0.v_conn_spec().v_closed_retired() ==> final(q).view().v_conn_spec().v_closed_retired(),
        !r@.0.v_conn_spec().v_td_pending() ==> !final(q).view().v_conn_spec().v_td_pending(),
        final(q).view().v_conn_spec().v_updates_spec().len() == 0,
        final(q).view().v_conn_spec().v_tokens_in_sync(),
        tail_chain(names, r@.1, r@.2, c),
        r@.1.len() == 3 && r@.1[0] == old(q).view() && r@.1.last() == final(q).view(),
        r@.2.len() == 3 && r@.2[0] == old(route).view() && r@.2.last() == final(route).view(),
        qs_paths_same(old(q).view(), final(q).view()),
        tail_post::<S>(old(route).view(), c, final(q).view(), final(route).view()),
        !(old(q).view().v_conn_spec().v_phase_spec() is Closed) ==> forall|t: u64|
            t < u64::MAX && #[trigger] woken(old(q).view(), t) ==> woken(final(q).view(), t),
        final(q).view().v_conn_spec().v_phase_spec() is Closed ==> forall|t: u64| #[trigger] ready(final(q).view(), t),
        cids_in(old(route).view(), final(route).view(), ks),
        old(b).n() - final(b).n() <= x_q(0) + x_q(poll_bytes()) + POLL_OUT_CAP as nat * x_rt(),
        calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_small() + m_cids() + 34 * m_route_op(),
{
    let ghost q0 = q.view();
    let ghost t0 = route.view();
    tail_retire(q, Ghost(t0), Ghost(names), Ghost(c), Ghost(ks), Tracked(b));
    let ghost qs = seq![q0].push(q.view());
    let ghost ts = seq![t0].push(t0);
    let ghost qa = q.view();
    tail_poll(q, route, c, Ghost(names), Ghost(ks), Tracked(b));
    proof {
        lemma_chain_push(names, qs, ts, c, q.view(), route.view());
        lemma_poll_kept(qa, q.view());
        if qa.v_conn_spec().v_phase_spec() is Closed {
            lemma_closed_ready(q.view());
        }
    }
    Ghost((qa, qs.push(q.view()), ts.push(route.view())))
}

/// The shell's own calls on connection `q` (slot `c`) after its main call: one `Unit::Slot` step each
/// (`tail_chain`), the connection and the table before each in `r.0`, `r.1`. `retire` comes first; it does nothing to a
/// connection still open. The CID poll then takes the original DCID that a Closed connection's Initial keys' discard gives
/// up, so that one tail leaves a connection Closed at its start `drained` but for its backlog (`tail_done`). The poll comes
/// before any answer, so the log it applies holds only the main call's fresh `ks` (`tail_pre`, SCT-R10) and the table ends
/// mirroring the connection (`tail_post`). After an answer `retire` runs again, for a connection the answer ended; the CID
/// updates that gives are the next tail's to poll.
pub fn tail<'a, S: QsNeeds<'a>, R: RouteApi>(
    q: &mut S,
    route: &mut R,
    handler: &mut StaticHandler,
    names: &Names,
    c: ConnId,
    Ghost(ks): Ghost<Seq<Seq<u8>>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Ghost<Seq<SpecQuicServer>>, Ghost<Seq<SpecTable>>))
    requires
        old(q).wf(),
        old(route).wf(),
        names.wf(),
        old(b).n() >= x_tail(),
        tail_pre::<S>(old(route).view(), c, old(q).view(), ks),
    ensures
        final(q).wf(),
        final(route).wf(),
        tail_chain(names@, r.0@, r.1@, c),
        tail_done(r.0@),
        // a connection that has ended by now, by its answer too, is retired (`dropped`)
        conn_ended(final(q).view()) ==> final(q).view().v_conn_spec().v_closed_retired(),
        // no update of its IDs or reset tokens waits
        quictls::api_spec::qs_ensures::qs_swept(final(q).view()),
        r.0@[0] == old(q).view(),
        r.1@[0] == old(route).view(),
        r.0@.last() == final(q).view(),
        r.1@.last() == final(route).view(),
        tokens_held(final(q).view().v_conn_spec()),
        qs_paths_same(old(q).view(), final(q).view()),
        tail_post::<S>(old(route).view(), c, final(q).view(), final(route).view()),
        // the timers `on_timeout` left later stay so.
        forall|t: u64| t < u64::MAX && #[trigger] woken(old(q).view(), t) ==> ready(final(q).view(), t),
        // the table's new keys are the main call's
        cids_in(old(route).view(), final(route).view(), ks),
        old(b).n() - final(b).n() <= x_tail(),
        calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_tail_calls(),
{
    let ghost b0 = b.n();
    let ghost q0 = q.view();
    let ghost t0 = route.view();
    let ghost resp_part = c_authority() + c_resp() + x_q(RESP_MAX as nat + B_PUMP as nat);
    let f = tail_first(q, route, c, Ghost(names@), Ghost(ks), Tracked(b));
    let ghost qa = f@.0;
    let ghost mut qs = f@.1;
    let ghost mut ts = f@.2;
    let ghost q1 = q.view();
    let ghost b1 = b.n();
    proof {
        lemma_qs_mem(*q);
        lemma_qs_conn(*q);
        lemma_polled_held(q1.v_conn_spec());
        lemma_q_le(0, 0, q.mem_len());
    }
    // C34 (ruling COORD-R6): the glue holds every request head until it is answered; one per unit (`RESP_PER_UNIT`),
    // and while more are due the slot stays on the backlog ring (`has_backlog`), so the next backlog unit answers the
    // next one (quiche's `poll`, h3's `accept`: the application takes requests one at a time). `next_request` gives the
    // least held stream ID, and none while earlier output waits for send room (`shell_answered`).
    let req = q.next_request(Tracked(b));
    let ghost b2 = b.n();
    match req {
        Some((stream_id, head)) => {
            let resp = answer(handler, names, head, Tracked(b));
            let ghost t1 = route.view();
            let z0 = tail_reply(q, Ghost(names@), stream_id, &resp, Ghost(t0), Ghost(c), Ghost(qs), Ghost(ts), Tracked(b));
            proof {
                qs = qs.push(z0@).push(q.view());
                ts = ts.push(t1).push(t1);
            }
        },
        None => {},
    }
    proof {
        assert(b1 - b2 + SHELL_OPS <= x_q(0));
        assert(b2 - b.n() <= resp_part + 1 + x_q(0) - SHELL_OPS);
        lemma_qs_mem(*q);
        lemma_q_le(0, 0, q.mem_len());
    }
    proof {
        lemma_tail_done(qs, q0, qa, q1, q.view());
        if q0.v_conn_spec().v_phase_spec() is Closed {
            lemma_closed_ready(q.view());
        }
    }
    (Ghost(qs), Ghost(ts))
}

/// The CID poll leaves the phase and what the retire dropped as they are, and no update.
pub(super) proof fn lemma_poll_kept(a: SpecQuicServer, b: SpecQuicServer)
    requires
        exists|out: Seq<quic::route::CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out),
    ensures
        a.v_conn_spec().v_phase_spec() == b.v_conn_spec().v_phase_spec(),
        a.v_conn_spec().v_closed_retired() ==> b.v_conn_spec().v_closed_retired(),
        !a.v_conn_spec().v_td_pending() ==> !b.v_conn_spec().v_td_pending(),
        b.v_conn_spec().v_updates_spec().len() == 0,
        b.v_conn_spec().v_tokens_in_sync(),
{
    reveal(qs_poll_cids_step);
    let (x, y) = (a.v_conn_spec(), b.v_conn_spec());
    lemma_unfold_v_phase_spec(x);
    lemma_unfold_v_phase_spec(y);
    lemma_unfold_v_closed_retired(x);
    lemma_unfold_v_closed_retired(y);
    lemma_unfold_v_td_pending(x);
    lemma_unfold_v_td_pending(y);
    lemma_unfold_v_crypto_td_total(x);
    lemma_unfold_v_crypto_td_total(y);
    assert forall|k: PacketKind| x.v_crypto_held(k) == 0 implies #[trigger] y.v_crypto_held(k) == 0 by {
        lemma_unfold_v_crypto_held(x, k);
        lemma_unfold_v_crypto_held(y, k);
        lemma_unfold_v_crx_spec(x, k);
        lemma_unfold_v_crx_spec(y, k);
    }
}

/// `retire` makes no timer due: it leaves an open connection as it is, and a Closed one has none.
proof fn lemma_retire_ready(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_retire_step(a, b),
    ensures
        forall|t: u64| #[trigger] woken(a, t) ==> ready(b, t),
{
    if b.v_conn_spec().v_phase_spec() is Closed {
        lemma_closed_ready(b);
    }
}

/// `retire` changes only a Closed connection.
proof fn lemma_retire_held(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_retire_step(a, b),
        tokens_held(a.v_conn_spec()),
    ensures
        tokens_held(b.v_conn_spec()),
{
    reveal(tokens_held);
}

/// A Closed connection has no timer.
proof fn lemma_closed_ready(q: SpecQuicServer)
    requires
        q.v_conn_spec().v_phase_spec() is Closed,
    ensures
        forall|t: u64| #[trigger] ready(q, t),
{
    lemma_unfold_v_phase_spec(q.v_conn_spec());
    assert forall|t: u64| #[trigger] ready(q, t) by {
        lemma_unfold_v_timers_later(q.v_conn_spec(), t);
    }
}

/// `tail_done` from the calls: `retire` (to `qa`), the poll (to `q1`), and if a request is due its answer and `retire` (to `z`).
proof fn lemma_tail_done(qs: Seq<SpecQuicServer>, q0: SpecQuicServer, qa: SpecQuicServer, q1: SpecQuicServer, z: SpecQuicServer)
    requires
        qs.len() > 0 && qs[0] == q0 && qs.last() == z,
        if h3s_req_due(q1.h3s) {
            qs.len() >= 3 && qs[qs.len() - 3] == q1 && shell_answered(q1, qs[qs.len() - 2]) && qs_retire_step(qs[qs.len() - 2], z)
        } else {
            q1 == z
        },
        qa.v_conn_spec().v_phase_spec() == q1.v_conn_spec().v_phase_spec(),
        qa.v_conn_spec().v_closed_retired() ==> q1.v_conn_spec().v_closed_retired(),
        !qa.v_conn_spec().v_td_pending() ==> !q1.v_conn_spec().v_td_pending(),
        q1.v_conn_spec().v_updates_spec().len() == 0,
        q1.v_conn_spec().v_tokens_in_sync(),
        qs_retire_step(q0, qa),
    ensures
        tail_done(qs),
        conn_ended(z) ==> z.v_conn_spec().v_closed_retired(),
        conn_ended(q0) ==> conn_ended(z),
        quictls::api_spec::qs_ensures::qs_swept(z),
{
    reveal(tail_done);
    lemma_left_swept(q0, qa);
    if h3s_req_due(q1.h3s) {
        let z0 = qs[qs.len() - 2];
        assert(met_at(qs, qs.len() - 3));
        assert(q0.v_conn_spec().v_phase_spec() is Closed ==> torn(z0));
        assert(q0.v_conn_spec().v_phase_spec() is Closed ==> !z.v_conn_spec().v_td_pending()) by {
            lemma_unfold_v_phase_spec(z0.v_conn_spec());
        }
        lemma_left_swept(z0, z);
        quictls::ended::lemma_swept_shell(q1, z0);
        quictls::ended::lemma_swept_shell(z0, z);
    } else {
        assert(met_at(qs, qs.len() - 1));
    }
}

/// `tail_pre` kept by a call of the shell's own other than the poll.
proof fn lemma_sent_pre<'a, S: QsNeeds<'a>>(t: SpecTable, c: ConnId, a: SpecQuicServer, z: SpecQuicServer, ks: Seq<Seq<u8>>)
    requires
        tail_pre::<S>(t, c, a, ks),
        qs_retire_step(a, z),
    ensures
        tail_pre::<S>(t, c, z, ks),
{
    lemma_sent_routes::<S>(a, z);
    reveal(tail_pre);
    quictls::cids::lemma_retire_adds(a, z, ks);
}

/// A call of the shell's own other than the poll keeps the connection's routed CIDs and adds no `Add` (N9, N11).
pub proof fn lemma_sent_routes<'a, S: QsNeeds<'a>>(a: SpecQuicServer, z: SpecQuicServer)
    requires
        shell_sent(a, z),
    ensures
        S::cid_routed(z) == S::cid_routed(a),
        S::cid_clean(z) == S::cid_clean(a),
        no_adds(qlog(a)) ==> no_adds(qlog(z)),
        rested::<S>(a) ==> rested::<S>(z),
{
    S::lemma_routed(a, z, arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(),
        arbitrary(), arbitrary(), arbitrary(), arbitrary());
    S::lemma_issues(a, z, arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(),
        arbitrary(), arbitrary(), arbitrary());
    if no_adds(qlog(a)) {
        assert forall|i: int| 0 <= i < qlog(z).len() implies !((#[trigger] qlog(z)[i]) is Add) by {
            if qlog(z)[i] is Add {
                assert(Seq::<Seq<u8>>::empty().contains(qlog(z)[i]->Add_0@));
            }
        }
    }
    if rested::<S>(a) {
        lemma_rested_kept::<S>(a, z);
    }
}

} // verus!

verus! {

/// `next_timeout` is no later than the deadline of an unfinished handshake (`v_timers_cover`).
proof fn lemma_hs_term(c: quic::api_spec::conn_view::SpecConn, r: Option<u64>)
    requires
        c.v_timers_cover(r),
        c.v_phase_spec() is Open,
        !c.v_live(PacketKind::OneRtt),
    ensures
        r matches Some(t) && t <= c.v_hs_dl_spec(),
{
    lemma_unfold_v_timers_cover(c, r);
    lemma_unfold_v_hs_term(c);
    lemma_unfold_v_hs_dl_spec(c);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_live(c, PacketKind::OneRtt);
}

/// After the shell's calls on slot `c`: the handshake flag and count (T6, N2), the timer from the connection's next
/// timeout, and the slot queued on the backlog ring while it has backlog or is Closed (teardown's hook, `units_inv`).
pub fn settle<'a, S: QsNeeds<'a>>(
    g: &mut SlotG<S>,
    timers: &mut TimerIndex,
    backlog: &mut IdRing,
    hs: &mut usize,
    c: u32,
    Tracked(b): Tracked<&mut Budget>,
)
    requires
        old(g).q.wf(),
        old(timers).wf(),
        old(backlog).wf(),
        old(timers).cap() == MAX_CONNS,
        (c as nat) < old(backlog).cap(),
        c < MAX_CONNS,
        *old(hs) <= MAX_CONNS,
        old(g).hshake ==> *old(hs) >= 1,
        old(b).n() >= 4 * x_q(0) + x_tm(),
    ensures
        final(g).q == old(g).q,
        final(g).addrs == old(g).addrs,
        final(g).hshake == !final(g).q.view().v_conn_spec().v_live(PacketKind::OneRtt),
        *final(hs) as int == *old(hs) as int - (if old(g).hshake { 1int } else { 0int }) + (if final(g).hshake { 1int } else { 0int }),
        final(timers).wf(),
        final(timers).cap() == old(timers).cap(),
        forall|s: u32| s != c ==> (#[trigger] final(timers).view().contains_key(s) <==> old(timers).view().contains_key(s)),
        forall|s: u32|
            s != c && #[trigger] old(timers).view().contains_key(s) ==> final(timers).view()[s] == old(timers).view()[s],
        // the slot's timer is its connection's next timeout.
        qs_next_timeout_kp(final(g).q.view(), idx_of(final(timers).view(), c)),
        final(backlog).wf(),
        final(backlog).cap() == old(backlog).cap(),
        final(backlog).items() == old(backlog).items() || final(backlog).items() == old(backlog).items().push(c),
        work_due(final(g).q.view()) ==> final(backlog).items().contains(c),
        // the timer set by the handshake's deadline
        quictls::api::hs_open(final(g).q.view()) ==> final(timers).view().contains_key(c)
            && final(timers).view()[c] <= final(g).q.view().v_conn_spec().v_hs_dl_spec(),
        old(b).n() - final(b).n() <= 4 * x_q(0) + x_tm(),
        S::capped() ==> final(b).asked() <= old(b).asked(),
{
    proof {
        g.q.lemma_wf();
        lemma_q_le(0, 0, g.q.mem_len());
        timers.lemma_count_cap();
        crate::timers::lemma_tcost_le_cap(timers.count(), timers.cap());
    }
    if g.hshake {
        *hs = *hs - 1;
    }
    let est = g.q.is_established(Tracked(b));
    g.hshake = !est;
    if g.hshake {
        *hs = *hs + 1;
    }
    let nt = g.q.next_timeout(Tracked(b));
    proof {
        if quictls::api::hs_open(g.q.view()) {
            lemma_hs_term(g.q.view().v_conn_spec(), nt);
        }
    }
    match nt {
        Some(t) => timers.set(c, t, Tracked(b)),
        None => timers.remove(c, Tracked(b)),
    }
    let closed = g.q.is_closed(Tracked(b));
    let held = g.q.has_backlog(Tracked(b));
    proof {
        reveal(work_due);
    }
    if closed || held {
        backlog.push(c, Tracked(b));
        proof {
            if !backlog.items().contains(c) {
                assert(backlog.items().last() == c);
            }
        }
    }
}

} // verus!
