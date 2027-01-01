//! `H3ServerG`'s driving calls (fill H34F6): `pump`, and `on_datagram` and `on_timeout`, which are the connection's
//! call then `pump`, each with the trait's signature and ensures plus the queue's round-robin trace (`pq_call`, ruling
//! H34F6-R1).
//! - `pump` starts h3 once the connection can hold its streams (`h3s_can_start`) and the peer allows the
//!   unidirectional streams HTTP/3 needs (ruling H34F6-R2: else the connection closes, RFC 9114 §6.2), takes the held
//!   events (`poll_stream_events`), feeds them to h3 (`feed_all`), and flushes last, so h3's answers go out in the
//!   same call and the queue's change is order-keeping operations then one flush.
//! - Its cost does not depend on the state's size (`x_pump_core`): `on_datagram` and `on_timeout` run it after a
//!   connection call that may grow the connection, within the share stated at the old size.
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use vstd::prelude::*;

use crate::api::conn::ConnApi;
use crate::api::cost::*;
use crate::api_spec::conn_step::*;
use crate::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use crate::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::trans::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold::{lemma_unfold_v_close_spec, lemma_unfold_v_events_spec, lemma_unfold_v_phase_spec};
use crate::api_spec::h3s_compose::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::{h3s_closes::*, h3s_ensures::*};
use crate::api_spec::h3s_view::{SpecH3Server, SpecPending};
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::h3s_pending_bytes;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_ended::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_events::lemma_events_on_datagram;
use crate::conn::{B_PUMP, RAND_LEN};
#[cfg(verus_keep_ghost)]
use crate::conn::conn_peer_inv;
#[cfg(verus_keep_ghost)]
use crate::conn::reason_cap;
#[cfg(verus_keep_ghost)]
use crate::crypto_count::plains_load;
use crate::datagram::{PathId, PlainPacket};
#[cfg(verus_keep_ghost)]
use crate::datagram::plain_wf;
use crate::h3_server_api::*;
use crate::h3s_event::*;
use wire::varint::VARINT_MAX;
use crate::h3s_ans::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::h3s_fed::*;
use crate::h3s_g1::*;
use crate::h3s_glue::*;
use crate::h3s_pend::*;
use crate::h3s_pump::*;
use crate::h3s_queue::*;
use crate::h3s_rr::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_relall::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::h3s_rxall::h3s_rx_ok;
#[cfg(verus_keep_ghost)]
use crate::api_spec::credit::few_uni;
use crate::lifecycle::Phase;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::protect::{error_view, plains_view};
use crate::recv_stream::{SpecStreamEvent, StreamEvent};
#[cfg(verus_keep_ghost)]
use crate::recv_stream::event_views;
use crate::streams::Streams;
#[cfg(verus_keep_ghost)]
use crate::streams::EV_CAP;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use h3::api::H3Api;
#[cfg(verus_keep_ghost)]
use h3::api::{h3_fresh, h3_quiet, h3_writes_le, x_h3_call};
use h3::codes::H3_GENERAL_PROTOCOL_ERROR;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_glue::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_step::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_vocab::*;
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]
use h3::conn::{added, ctrl_preamble, outs_view, writes_on};
use h3::conn::{Output, SpecOutput};
use h3::limits::MIN_PEER_UNI_STREAMS;
#[cfg(verus_keep_ghost)]
use crate::h3s_tx::*;

verus! {

// =============================================================================
// The start gate (ruling H34F6-R2)
// =============================================================================

/// The peer's limit on our unidirectional streams against RFC 9114 §6.2's three: `Err` with the close code when short.
pub fn h3s_start_gate(limit: u64) -> (r: Result<(), u64>)
    ensures
        r matches Err(c) ==> allowed_h3s_start_err(limit, c),
        r is Ok ==> limit >= MIN_PEER_UNI_STREAMS,
{
    if limit < MIN_PEER_UNI_STREAMS {
        Err(H3_GENERAL_PROTOCOL_ERROR)
    } else {
        Ok(())
    }
}

/// `start`: every stream's state kept, so G1, the queue's link and the FIN and head links hold; h3 was fresh, so no
/// entry is our control stream's yet, and its one output is the preamble write on stream 3.
proof fn lemma_start_wf(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, o1: Seq<Output>)
    requires
        h3s_es_inv(c, h0, es),
        h3s_pend_ok(c, h0, es, p),
        h3s_fin_ok(c, h0, es),
        h3_head_ok(h0),
        h3_fresh(h0),
        h3_step_start(h0, h1, Seq::empty(), o1),
    ensures
        h3s_es_inv(c, h1, es),
        h3s_pend_ok(c, h1, es, p),
        h3s_fin_ok(c, h1, es),
        h3_head_ok(h1),
        h3_quiet(h1, 3),
        !h1.v_closed(),
        h1.v_ctrl_bytes() == ctrl_preamble(),
        forall|y: u64| #[trigger] h3s_tracks(h1, y) == h3s_tracks(h0, y),
        !pq_has(p, 3),
        o1.len() == 1,
        outs_view(o1) == seq![SpecOutput::StreamWrite { stream_id: 3, data: ctrl_preamble(), fin: false }],
{
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    lemma_hh_frame(h0, h1);
    assert(outs_view(o1).len() == o1.len());
    assert forall|y: u64| #[trigger] h3s_tracks(h1, y) == h3s_tracks(h0, y) by {
        assert(h1.v_req_state(y) == h0.v_req_state(y));
        assert(h1.v_uni_known(y) == h0.v_uni_known(y));
    }
    match es {
        Some(s) => {
            assert forall|x: u64| #[trigger] h3s_tracks(h1, x) implies !s.is_released(x) && x / 4 < s.peer_limit(
                x % 4 == 0,
            ) by {
                assert(h3s_tracks(h0, x));
            }
        },
        None => {
            assert forall|x: u64| !#[trigger] h3s_tracks(h1, x) by {
                assert(h3s_tracks(h1, x) == h3s_tracks(h0, x));
            }
        },
    }
    assert forall|i: int| 0 <= i < p.len() implies h3s_entry_ok(c, h1, es, #[trigger] p[i].id, p[i].data.len()) by {
        let s = p[i].id;
        assert(h3s_entry_ok(c, h0, es, s, p[i].data.len()));
        assert(h1.v_req_state(s) == h0.v_req_state(s));
        assert(h1.v_req_hist(s) == h0.v_req_hist(s));
    }
    assert forall|x: u64| #[trigger] h1.v_req_known(x) && h1.v_req_state(x)->0.fin_seen implies x % 4 == 0
        && h3s_drained(c, es, x) by {
        assert(h1.v_req_state(x) == h0.v_req_state(x));
        assert(h0.v_req_known(x));
    }
    if pq_has(p, 3) {
        let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == 3;
        assert(h3s_entry_ok(c, h0, es, p[i].id, p[i].data.len()));
    }
}

/// `start_h3`'s bound: three getters, at most a close (`now`, `close`), h3's call, its output list's drop and the queue
/// push.
pub open spec fn x_start() -> nat {
    0x20_0000
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
//# Therefore, the transport parameters sent by both clients
//# and servers MUST allow the peer to create at least three
//# unidirectional streams.
/// Starts h3 once the connection can hold its streams (`h3s_can_start`): its SETTINGS preamble joins the queue
/// as our control stream's entry. A peer that allows fewer than three of our unidirectional streams is refused
/// once the handshake completes, with H3_GENERAL_PROTOCOL_ERROR (ruling H34F6-R2, `allowed_h3s_start_err`), and h3 stays unstarted.
fn start_h3<C: ConnApi, H: H3Api>(g: &mut H3ServerG<C, H>, Tracked(b): Tracked<&mut Budget>) -> (closed: bool)
    requires
        old(g).wf(),
        !old(g).started,
        old(b).n() >= x_start(),
    ensures
        sized() && C::capped() ==> final(b).asked() <= old(b).asked() + h3::api_spec::mem_ask::m_h3_start() + m_c_close(0),
        final(g).wf(),
        h3s_talked(old(g).emitted@.to, old(g).heard@, final(g).emitted@.to, final(g).heard@),
        final(g).emitted@.parts == old(g).emitted@.parts,
        final(g).heard@ == old(g).heard@,
        final(g).turned@ == old(g).turned@,
        pump_kept(final(g).conn.view(), old(g).conn.view()),
        final(g).conn.view().v_events_spec() == old(g).conn.view().v_events_spec(),
        final(g).started ==> h3s_can_start(old(g).conn.view()) && final(g).h3.view().v_ctrl_bytes() == ctrl_preamble(),
        !final(g).started ==> final(g).h3.view() == old(g).h3.view() && final(g).emitted@ == old(g).emitted@,
        final(g).started ==> exists|o: Seq<Output>| #[trigger] h3_step_start(old(g).h3.view(), final(g).h3.view(), Seq::empty(), o)
            && h3s_em_step(old(g).emitted@.to, outs_view(o), final(g).emitted@.to),
        // Ruling H34F6-R2, both ways: the close only when the peer's limit is short, the start whenever it is not.
        closed ==> !final(g).started && old(g).conn.view().v_phase_spec() is Open && (h3s_peer_uni(old(g).conn.view())
            matches Some(l) && allowed_h3s_start_err(l, H3_GENERAL_PROTOCOL_ERROR)) && few_uni(old(g).conn.view())
            && old(g).conn.view().v_live(PacketKind::OneRtt)
            && final(g).conn.view().v_phase_spec() is Closing
            && final(g).conn.view().v_close_spec() == Some((true, H3_GENERAL_PROTOCOL_ERROR, Seq::<u8>::empty())),
        !closed ==> final(g).conn.view() == old(g).conn.view(),
        (old(g).conn.view().v_phase_spec() is Open && (h3s_peer_uni(old(g).conn.view()) matches Some(l) && l
            >= MIN_PEER_UNI_STREAMS)) ==> final(g).started,
        old(g).conn.view().v_phase_spec() is Open && old(g).conn.view().v_live(PacketKind::OneRtt) ==> final(g).started || closed,
        exists|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(old(g).pend.view(), final(g).pend.view(), path),
        old(b).n() - final(b).n() <= x_start(),
{
    let ghost c0 = g.conn.view();
    let ghost h0 = g.h3.view();
    let ghost p0 = g.pend.view();
    let ghost m0 = g.emitted@;
    let ghost e0 = g.emitted@.to;
    let ghost g0 = g.goaways as nat;
    proof {
        lemma_asks();
        lemma_conn_cost_values();
        lemma_pump_kept_refl(c0);
        lemma_talked_refl(e0, g.heard@);
        lemma_path_refl(p0);
        g.conn.lemma_wf();
    }
    let ph = g.conn.phase(Tracked(b));
    if !matches!(ph, Phase::Open) {
        return false;
    }
    let limit = match g.conn.peer_uni_limit(Tracked(b)) {
        Some(l) => l,
        None => return false,
    };
    match h3s_start_gate(limit) {
        Err(code) => {
            if !g.conn.is_live(PacketKind::OneRtt, Tracked(b)) {
                return false;
            }
            let now = g.conn.now(Tracked(b));
            let none: Vec<u8> = Vec::new();
            g.conn.close(code, true, none.as_slice(), now, Tracked(b));
            proof {
                g.conn.lemma_wf();
                let c1 = g.conn.view();
                lemma_rx_step_of(c0, c1);
                lemma_g_step(c0, c1, g.h3.view(), g.es@, g.pend.view());
                lemma_pump_kept_close(c0, c1, code, true, none@, now);
                assert(none@ =~= Seq::<u8>::empty());
                assert(reason_cap(Seq::<u8>::empty()) =~= Seq::<u8>::empty());
                assert(h3s_peer_uni(c0) == Some(limit));
                crate::api_spec::credit::lemma_few_uni(c0);
            }
            g.es = Ghost(h3s_es_next(c0, g.conn.view(), g.es@));
            return true;
        },
        Ok(()) => {},
    }
    proof {
        g.h3.lemma_wf();
        h3::api::lemma_h3_cost_values();
        lemma_feed_h3_bound(g.h3.mem_len(), 0);
    }
    let outs = g.h3.start(Tracked(b));
    let ghost h1 = g.h3.view();
    proof {
        g.h3.lemma_wf();
        lemma_start_wf(c0, h0, h1, g.es@, p0, outs@);
        crate::h3s_pump::lemma_held_frame(h0, h1, crate::h3s_held::held_view(g.held));
        lemma_ra_h3(c0, h0, h1, g.es@, p0, Seq::empty(), None);
        crate::h3s_rxall::lemma_rx_frame(c0, h0, h1, g.es@, Seq::empty());
        lemma_tx_ctrl(c0, h0, h1, g.es@, p0, m0);
        assert(outs_view(outs@)[0] == outs@[0]@);
    }
    g.started = true;
    g.emitted = Ghost(Emitted { to: emitted_after(e0, outs_view(outs@)), parts: g.emitted@.parts });
    proof {
        lemma_ans_other_ids(c0, h0, h1, g.es@, Seq::empty(), e0, g.heard@, outs_view(outs@), 3);
        crate::h3s_quits::lemma_quits_frame(c0, h0, h1, g.es@, Seq::empty(), e0, g.heard@, outs_view(outs@), 3);
        crate::h3s_unsaid::lemma_unsaid_frame(h0, h1, e0, g.heard@, outs_view(outs@), 3, g.turned@.rejected);
        assert(outs_view(outs@) =~= seq![outs@[0]@]);
        assert forall|x: u64| #[trigger] (g.emitted@.to)(x) == em_add(e0, 3, outs@[0]@->StreamWrite_data)(x) by {
            lemma_em_out(e0, outs@[0]@, x);
        }
        assert(h3s_peer_uni(c0) == Some(limit));
        assert(ctrl_ready(g.es@));
    }
    let ghost os = outs@;
    proof {
        assert(h3_step_start(h0, h1, Seq::empty(), os) && h3s_em_step(e0, outs_view(os), g.emitted@.to));
    }
    let mut outs = outs;
    let o = outs.replace(0, Output::CloseConnection { code: 0 });
    // `outs` drops at the end of this fn: its one slot visited and its buffer freed (`cap() + 1`, ruling 13).
    assert(outs.cap() + 1 == 2);
    tick(Tracked(b), 2);
    match o {
        Output::StreamWrite { stream_id, data, fin } => {
            let e = PEntry { id: stream_id, data, off: 0, fin };
            proof {
                let pe = pq_pv(e);
                let w = p0.push(pe);
                assert(pe.id == 3 && pe.data == ctrl_preamble());
                assert(outs_view(outs@)[0] matches SpecOutput::StreamWrite { data, .. } ==> data.len() <= 64);
                assert forall|k: int| 0 <= k < w.len() implies h3s_entry_ok(
                    c0,
                    h1,
                    g.es@,
                    #[trigger] w[k].id,
                    w[k].data.len(),
                ) by {
                    if k < p0.len() {
                        assert(w[k] == p0[k]);
                    }
                }
                lemma_qsize_push(p0, pe, g0);
                lemma_pend_fits(c0, h1, g.es@, p0, pe, g0);
                lemma_order_push(p0, pe);
                lemma_ra_push(c0, h1, g.es@, p0, pe, Seq::empty(), None);
                lemma_tx_push3(c0, h1, g.es@, p0, m0, g.emitted@, pe);
            }
            g.pend.push_new(e);
            proof {
                crate::h3s_live::lemma_lag_push(p0, g.pend.view().last());
                assert(p0.push(g.pend.view().last()) =~= g.pend.view());
                lemma_path_one(p0, g.pend.view());
            }
        },
        _ => {
            proof {
                assert(false);
            }
        },
    }
    false
}

// =============================================================================
// pump, on_datagram, on_timeout
// =============================================================================

/// `pump`'s bound at any state size: per unit of the held events' load its share of the poll, the feed and the
/// application buffer, and a constant for the start and the flush (`x_flush`).
pub open spec fn x_pump_core(l: nat) -> nat {
    0x50_0000 * l + 0xA000_0000
}

/// The core bound is within the trait's `pump` share at every size `n` (`x_h3s_call(n)` is at least the unit).
pub proof fn lemma_pump_core_le(l: nat, n: nat)
    ensures
        x_pump_core(l) <= x_h3s_pump(l, n),
{
    lemma_h3s_cost_values();
    assert(B_PUMP == 8192);
    let k = x_h3s_call(n);
    assert(k >= 0x80_0000);
    assert((l + 1) * k >= (l + 1) * 0x80_0000) by (nonlinear_arith)
        requires k >= 0x80_0000;
    assert(x_h3s_pump(l, n) == 0x10_0000 * (l + 8193) + (l + 1) * k);
}

/// The pieces of one pump fit its bound: start, poll, buffer, feed, flush.
proof fn lemma_pump_parts(l: nat, m: nat, fl: nat)
    requires
        m <= l,
        fl <= 0x1_0000 * l + 0x45_0000 * m,
    ensures
        x_start() + x_conn(m) + (7 * m + 1) + fl + x_sweep() + x_flush() + 1 <= x_pump_core(l),
{
    lemma_conn_cost_values();
    assert(B_PUMP == 8192);
    assert(x_fstep() == 0x5_0070);
    assert(x_flush() == 0x4_0000 * 8208 + 16 * 0x5_0070);
    assert(x_conn(m) == 0x4_0000 * m + 0x4_0000);
    assert(0x4_0000 * m + 7 * m + 0x45_0000 * m + 0x1_0000 * l <= 0x50_0000 * l) by (nonlinear_arith)
        requires m <= l;
    assert(0x4_0000 * 8208 + 16 * 0x5_0070 == 0x8090_0700nat) by (compute_only);
    assert(x_sweep() == 104 * 0x9_0070);
    assert(x_start() + x_sweep() + x_flush() + 0x4_0000 + 2 <= 0xA000_0000);
}

/// `feed_held`'s bound on the events `ev`: the poll, the list's slots and the feed.
pub open spec fn x_held(ev: Seq<SpecStreamEvent>) -> nat {
    x_conn(ev.len()) + 7 * ev.len() + 1 + x_feedall(ev)
}

/// `pump_core`'s clauses from what its steps left (split from it for the rlimit): `start_h3` left h3 at `h1`, its bytes
/// at `m1` and the connection at `c1`, closed if `cl`; the feed ran from `cp` to `c3`; the flush after it moved neither
/// h3 nor the lifecycle.
#[verifier::spinoff_prover]
proof fn lemma_pump_stepped(
    v0: SpecH3Server,
    v4: SpecH3Server,
    h1: SpecH3,
    m1: spec_fn(u64) -> Seq<u8>,
    cp: SpecConn,
    c1: SpecConn,
    c3: SpecConn,
    app: Seq<AppEvent>,
    cl: bool,
)
    requires
        h3_head_ok(v0.h3),
        h3s_rx_ok(v0),
        h3s_shut_ok(v0),
        h3s_shut_ok(v4),
        pump_kept(v4.conn, v0.conn),
        h3s_talked(v0.emitted, v0.heard, v4.emitted, v4.heard),
        v4.refused == v0.refused,
        v4.parts == v0.parts,
        h3s_held_on(v0),
        app_grew(Seq::empty(), app),
        v0.started ==> v4.started && h1 == v0.h3 && m1 == v0.emitted,
        !v0.started && v4.started ==> h3s_can_start(v0.conn) && h1.v_ctrl_bytes() == ctrl_preamble()
            && exists|o: Seq<Output>| #[trigger] h3_step_start(v0.h3, h1, Seq::empty(), o) && h3s_em_step(v0.emitted, outs_view(o), m1),
        !v0.started && v0.conn.v_phase_spec() is Open && (h3s_peer_uni(v0.conn) matches Some(l) && l >= MIN_PEER_UNI_STREAMS)
            ==> v4.started,
        !v0.started && !v4.started && v0.conn.v_phase_spec() is Open && v0.conn.v_live(PacketKind::OneRtt) ==> cl,
        !v4.started ==> {
            &&& v4.h3 == v0.h3
            &&& v4.emitted == v0.emitted
            &&& v4.conn.v_events_spec() == v0.conn.v_events_spec()
            &&& v4.conn.lc == c1.lc
            &&& cl ==> v0.conn.v_phase_spec() is Open && (h3s_peer_uni(v0.conn) matches Some(l) && allowed_h3s_start_err(l,
                H3_GENERAL_PROTOCOL_ERROR)) && few_uni(v0.conn) && v0.conn.v_live(PacketKind::OneRtt) && c1.v_phase_spec() is Closing && c1.v_close_spec() == Some((true,
                H3_GENERAL_PROTOCOL_ERROR, Seq::<u8>::empty()))
            &&& !cl ==> c1 == v0.conn
        },
        v4.started ==> {
            &&& v4.conn.v_events_spec().len() == 0
            &&& v_fed(h1, event_views(v0.conn.v_events_spec()), v4.h3)
            &&& h3s_fed_em(h1, m1, event_views(v0.conn.v_events_spec()), v4.h3, v4.emitted)
            &&& h3s_run(h1, event_views(v0.conn.v_events_spec()), v4.h3, cp, c3)
            &&& h3s_cut(h1, v0.heard, event_views(v0.conn.v_events_spec()), v4.h3, cp, c3)
            &&& cp.lc == v0.conn.lc
            &&& c3.lc == v4.conn.lc
        },
    ensures
        h3s_step_pump(v0, v4, Seq::empty(), app),
        h3s_start_ok(v0, v4),
{
    let (c0, c4) = (v0.conn, v4.conn);
    lemma_pump_kept_ensures(c4, c0);
    lemma_pump_on(c4, c0);
    assert(h3s_pump_emits(v0, v4)) by {
        reveal(h3s_pump_emits);
        if !v0.started && v4.started {
            let o = choose|o: Seq<Output>| #[trigger] h3_step_start(v0.h3, h1, Seq::empty(), o) && h3s_em_step(v0.emitted, outs_view(o), m1);
            assert(h3_step_start(v0.h3, h1, Seq::empty(), o) && h3s_em_step(v0.emitted, outs_view(o), m1));
        }
    }
    assert(h3s_start_ok(v0, v4)) by {
        if !v4.started {
            // Not started: no poll, and flush keeps the lifecycle, so the phase and close are start_h3's.
            lemma_unfold_v_phase_spec(c4);
            lemma_unfold_v_phase_spec(c1);
            lemma_unfold_v_close_spec(c4);
            lemma_unfold_v_close_spec(c1);
            // The client's limit is that of the connection before the close.
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_keeps_later(c4, c0);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(c4, PacketKind::OneRtt);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(c0, PacketKind::OneRtt);
        }
    }
    lemma_pump_closes(v0, v4, h1, event_views(c0.v_events_spec()), cp, c3);
    crate::h3s_once::lemma_once_pump(v0, v4);
    reveal(h3s_step_pump);
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    /// `pump`'s middle, h3 started: takes the held events and feeds them to h3 in order. The ghost is the connection after
    /// the poll.
    #[verifier::spinoff_prover]
    fn poll_feed(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: (CapVec<AppEvent>, Ghost<SpecConn>))
        requires
            old(self).wf(),
            old(self).started,
            old(b).n() >= x_held(event_views(old(self).conn.view().streams.events)),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_feed(),
            final(self).wf(),
            final(self).started,
            final(self).turned@.by == old(self).turned@.by,
            final(self).conn.view().streams.events.len() == 0,
            r.0.wf(),
            r.0.cap() == 7 * old(self).conn.view().streams.events.len(),
            r.0@.len() <= r.0.cap(),
            r.0.cap() <= 7 * EV_CAP,
            app_grew(Seq::empty(), r.0@),
            r.1@.lc == old(self).conn.view().lc,
            h3s_run(old(self).h3.view(), event_views(old(self).conn.view().streams.events), final(self).h3.view(), r.1@,
                final(self).conn.view()),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            v_fed(old(self).h3.view(), event_views(old(self).conn.view().streams.events), final(self).h3.view()),
            h3s_fed_em(
                old(self).h3.view(),
                old(self).emitted@.to,
                event_views(old(self).conn.view().streams.events),
                final(self).h3.view(),
                final(self).emitted@.to,
            ),
            h3s_talked(old(self).emitted@.to, old(self).heard@, final(self).emitted@.to, final(self).heard@),
            final(self).emitted@.parts == old(self).emitted@.parts,
            h3s_cut(old(self).h3.view(), old(self).heard@, event_views(old(self).conn.view().streams.events), final(self).h3.view(), r.1@,
                final(self).conn.view()),
            exists|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(old(self).pend.view(), final(self).pend.view(), path),
            old(b).n() - final(b).n() <= x_held(event_views(old(self).conn.view().streams.events)),
    {
        let ghost c1 = self.conn.view();
        let ghost h1 = self.h3.view();
        let ghost p1 = self.pend.view();
        let ghost ev0 = event_views(c1.streams.events);
        proof {
            self.conn.lemma_wf();
            lemma_unfold_v_events_spec(c1);
        }
        let evs = self.conn.poll_stream_events(Tracked(b));
        let ghost c2 = self.conn.view();
        let ghost rest = event_views(evs@);
        proof {
            self.conn.lemma_wf();
            assert(evs@ =~= c1.streams.events);
            if conn_ended(c1) {
                lemma_ended_poll_stream_events(c1, c2, Seq::empty(), evs@);
            }
            lemma_unfold_v_events_spec(c2);
            lemma_g_poll(c1, c2, h1, self.es@, p1);
            crate::h3s_resets::lemma_resets_poll(c1, c2, evs@);
            crate::h3s_quits::lemma_quits_poll(c1, c2, h1, self.es@, self.emitted@.to, self.heard@);
            lemma_ans_poll(c1, c2, h1, self.es@, self.emitted@.to, self.heard@);
            lemma_pump_kept_poll(c1, c2, Seq::empty(), evs@);
            lemma_pump_kept_ensures(c2, c1);
            assert(evs@.len() <= EV_CAP);
        }
        self.es = Ghost(h3s_es_next(c1, c2, self.es@));
        let m = evs.len();
        // `CapVec::new`'s slot writes (ruling R8).
        tick(Tracked(b), (7 * m + 1) as u64);
        let mut app: CapVec<AppEvent> = CapVec::new(7 * m);
        proof {
            Budget::ask(b, (7 * m) as nat * byteq::capvec::slot_bytes::<AppEvent>());
            lemma_app_list((7 * m) as nat);
            crate::streams::lemma_events_load_eq(rest);
            lemma_asks_step(rest.len(), m_h3s_event(), 336);
            assert(rest == ev0);
            assert(app@.len() + 7 * rest.len() <= app.cap());
        }
        self.feed_all(evs, &mut app, Ghost(rest), Tracked(b));
        proof {
            assert(rest.len() == evs@.len());
            lemma_pump_kept_trans(self.conn.view(), c2, c1);
            assert(app_grew(Seq::empty(), app@));
        }
        (app, Ghost(c2))
    }

    /// What `lemma_once_pump` asks of the glue on either side of the pump.
    proof fn lemma_once_facts(&self)
        requires
            self.wf(),
        ensures
            h3_head_ok(self.view().h3),
            h3s_rx_ok(self.view()),
            h3s_shut_ok(self.view()),
    {
        self.lemma_wf();
    }

    /// `pump` with a bound independent of the state's size (`x_pump_core`): start h3 if it can be (`start_h3`), take
    /// and feed the held events once started (`feed_all`), then flush.
    #[verifier::spinoff_prover]
    pub fn pump_core(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<AppEvent>)
        requires
            old(self).wf(),
            old(b).n() >= x_pump_core(h3s_pending_events(old(self).view())),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_pump(),
            final(self).wf(),
            final(self).live(),
            r.wf(),
            r@.len() <= crate::h3_server_api::h3s_pump_ev_cap(),
            r.cap() <= crate::h3_server_api::h3s_pump_ev_cap(),
            h3s_step_pump(old(self).view(), final(self).view(), Seq::empty(), r@),
            pq_call(old(self).pend.view(), final(self).pend.view()),
            h3s_start_ok(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_pump_core(h3s_pending_events(old(self).view())),
    {
        let ghost v0 = self.view();
        let ghost c0 = v0.conn;
        let ghost l = h3s_pending_events(v0);
        let ghost n0 = b.n();
        let ghost ev0 = event_views(c0.streams.events);
        proof {
            self.conn.lemma_wf();
            lemma_unfold_v_events_spec(c0);
            lemma_load_ge_len(ev0);
            assert(ev0.len() == c0.streams.events.len());
            lemma_pump_parts(l, ev0.len(), 0x1_0000 * l + 0x45_0000 * ev0.len());
            lemma_pump_kept_refl(c0);
            lemma_talked_refl(v0.emitted, v0.heard);
            lemma_path_refl(v0.pending);
            crate::h3s_why::lemma_why_shown(v0.conn, v0.h3, self.turned@);
            crate::h3s_fed::lemma_held_on(v0, self.es@);
            self.lemma_once_facts();
        }
        let mut cl = false;
        if !self.started {
            cl = start_h3(self, Tracked(b));
        }
        let ghost c1 = self.conn.view();
        let ghost h1 = self.h3.view();
        let ghost p1 = self.pend.view();
        let ghost em1 = self.emitted@.to;
        let ghost hd1 = self.heard@;
        let ghost m1 = self.emitted@.to;
        let ghost path1 = choose|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(v0.pending, p1, path);
        let ghost n1 = b.n();
        proof {
            lemma_unfold_v_events_spec(c1);
            assert(c1.streams.events == c0.streams.events);
        }
        let app: CapVec<AppEvent>;
        let ghost mut cp = c1;
        if self.started {
            let (a, Ghost(c2)) = self.poll_feed(Tracked(b));
            app = a;
            proof {
                cp = c2;
            }
        } else {
            tick(Tracked(b), 1);
            app = CapVec::new(0);
            proof {
                lemma_pump_kept_refl(c1);
                lemma_talked_refl(em1, hd1);
                lemma_path_refl(p1);
                assert(app_grew(Seq::empty(), app@));
            }
        }
        let ghost c3 = self.conn.view();
        let ghost h3v = self.h3.view();
        let ghost p3 = self.pend.view();
        proof {
            let path2 = choose|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(p1, p3, path);
            lemma_path_cat(v0.pending, p1, p3, path1, path2);
            lemma_pump_kept_trans(c3, c1, c0);
            lemma_talked_trans(v0.emitted, v0.heard, em1, hd1, self.emitted@.to, self.heard@);
        }
        let ghost pathx = choose|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(v0.pending, p3, path);
        self.sweep_flush(Tracked(b));
        proof {
            lemma_call_after(v0.pending, p3, self.pend.view(), pathx);
            let c4 = self.conn.view();
            lemma_pump_kept_trans(c4, c3, c0);
            lemma_pump_kept_ensures(c4, c0);
            lemma_pump_on(c4, c0);
            lemma_unfold_v_events_spec(c4);
            lemma_unfold_v_events_spec(c3);
            self.lemma_once_facts();
            lemma_pump_stepped(v0, self.view(), h1, m1, cp, c1, c3, app@, cl);
        }
        app
    }

    /// Starts h3 once the connection can carry it, feeds it every held stream event, applies its outputs, flushes.
    pub fn pump(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<AppEvent>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_pump(h3s_pending_events(old(self).view()), old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_pump(),
            final(self).wf(),
            final(self).live(),
            r.wf(),
            r@.len() <= crate::h3_server_api::h3s_pump_ev_cap(),
            r.cap() <= crate::h3_server_api::h3s_pump_ev_cap(),
            h3s_step_pump(old(self).view(), final(self).view(), Seq::empty(), r@),
            pq_call(old(self).view().pending, final(self).view().pending),
            h3s_start_ok(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_pump(h3s_pending_events(old(self).view()), old(self).mem_len()),
    {
        proof {
            lemma_pump_core_le(h3s_pending_events(self.view()), self.mem_len());
        }
        self.pump_core(Tracked(b))
    }
}

/// `on_datagram`'s and `on_timeout`'s pump runs within their share: a load no larger than the share's.
proof fn lemma_core_mono(l0: nat, l1: nat, n: nat)
    requires
        l1 <= l0,
    ensures
        x_pump_core(l1) <= x_h3s_pump(l0, n),
{
    lemma_pump_core_le(l0, n);
    assert(0x50_0000 * l1 <= 0x50_0000 * l0) by (nonlinear_arith)
        requires l1 <= l0;
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    /// `Connection::on_datagram` on the opened packets, then `pump`.
    #[verifier::spinoff_prover]
    pub fn on_datagram(
        &mut self,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: CapVec<AppEvent>)
        requires
            old(self).wf(),
            v_crypto_room(old(self).view().conn, crate::crypto_count::plains_crypto(plains_view(packets@))),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(b).n() >= x_h3s_bytes(plains_load(plains_view(packets@)), old(self).mem_len()) + x_h3s_pump(
                h3s_pending_events(old(self).view()) + plains_load(plains_view(packets@)),
                old(self).mem_len(),
            ),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_datagram(plains_load(plains_view(packets@))),
            final(self).wf(),
            final(self).live(),
            r.wf(),
            r@.len() <= crate::h3_server_api::h3s_pump_ev_cap(),
            r.cap() <= crate::h3_server_api::h3s_pump_ev_cap(),
            h3s_step_on_datagram(
                old(self).view(),
                final(self).view(),
                path,
                datagram_len,
                plains_view(packets@),
                h3s_err_view(error),
                now,
                rand@,
                Seq::empty(),
                r@,
            ),
            pq_call(old(self).view().pending, final(self).view().pending),
            exists|m: SpecH3Server|
                #[trigger] conn_step_on_datagram(
                    old(self).view().conn,
                    m.conn,
                    path,
                    datagram_len,
                    plains_view(packets@),
                    h3s_err_view(error),
                    now,
                    rand@,
                ) && h3s_conn_only(old(self).view(), m) && h3s_start_ok(m, final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(plains_load(plains_view(packets@)), old(self).mem_len())
                + x_h3s_pump(
                h3s_pending_events(old(self).view()) + plains_load(plains_view(packets@)),
                old(self).mem_len(),
            ),
    {
        let ghost v0 = self.view();
        let ghost c0 = v0.conn;
        let ghost pv = plains_view(packets@);
        let ghost ev = h3s_err_view(error);
        let ghost n0 = self.mem_len();
        proof {
            lemma_conn_le_glue(plains_load(pv), self.mem_len());
            assert(error_view(error) == ev);
        }
        self.conn.on_datagram(path, datagram_len, packets, error, now, rand, Tracked(b));
        let ghost c1 = self.conn.view();
        proof {
            self.conn.lemma_wf();
            lemma_rx_step_of(c0, c1);
            lemma_g_step(c0, c1, self.h3.view(), self.es@, self.pend.view());
            lemma_events_on_datagram(c0, c1, path, datagram_len, pv, ev, now, rand@);
        }
        self.es = Ghost(h3s_es_next(c0, c1, self.es@));
        let ghost vm = self.view();
        proof {
            lemma_core_mono(h3s_pending_events(v0) + plains_load(pv), h3s_pending_events(vm), n0);
        }
        let r = self.pump_core(Tracked(b));
        proof {
            let v1 = self.view();
            assert(h3s_conn_only(v0, vm));
            // `h3s_step_on_datagram` over `vm`, the state between the connection's step and `pump`
            reveal(h3s_step_pump);
            assert(h3s_on_datagram_mid(v0, vm, v1, path, datagram_len, pv, ev, now, rand@, Seq::empty(), r@));
            reveal(h3s_step_on_datagram);
            assert(conn_step_on_datagram(v0.conn, vm.conn, path, datagram_len, pv, ev, now, rand@)
                && h3s_conn_only(v0, vm) && h3s_start_ok(vm, v1));
        }
        r
    }

    /// `Connection::on_timeout`, then `pump`.
    #[verifier::spinoff_prover]
    pub fn on_timeout(&mut self, now: u64, rand: &[u8; RAND_LEN], ids: bool, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<
        AppEvent,
    >)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_call(old(self).mem_len()) + x_h3s_pump(
                h3s_pending_events(old(self).view()),
                old(self).mem_len(),
            ),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_timeout(),
            final(self).wf(),
            final(self).live(),
            r.wf(),
            r@.len() <= crate::h3_server_api::h3s_pump_ev_cap(),
            r.cap() <= crate::h3_server_api::h3s_pump_ev_cap(),
            h3s_step_on_timeout(old(self).view(), final(self).view(), now, rand@, Seq::empty(), r@),
            pq_call(old(self).view().pending, final(self).view().pending),
            exists|m: SpecH3Server|
                #[trigger] conn_step_on_timeout(old(self).view().conn, m.conn, now, rand@) && h3s_conn_only(
                    old(self).view(),
                    m,
                ) && h3s_start_ok(m, final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_call(old(self).mem_len()) + x_h3s_pump(
                h3s_pending_events(old(self).view()),
                old(self).mem_len(),
            ),
            // no draw for connection IDs: none is issued (RFC 9000 §5.1.1)
            !ids ==> final(self).view().conn.cids.issued_g == old(self).view().conn.cids.issued_g,
            // RFC 9000 §5.1.1: with a draw, an ID still short was refused a real repeat, or was short before a redraw not due.
            ids && final(self).view().conn.v_phase_spec() is Open ==> crate::api_spec::conn_paths::v_short_refused(old(self).view().conn, final(self).view().conn, rand@),
    {
        let ghost v0 = self.view();
        let ghost c0 = v0.conn;
        let ghost n0 = self.mem_len();
        proof {
            lemma_conn_le_glue(0, self.mem_len());
        }
        self.conn.on_timeout(now, rand, ids, Tracked(b));
        let ghost c1 = self.conn.view();
        proof {
            self.conn.lemma_wf();
            lemma_rx_step_of(c0, c1);
            lemma_g_step(c0, c1, self.h3.view(), self.es@, self.pend.view());
            lemma_unfold_v_events_spec(c0);
            lemma_unfold_v_events_spec(c1);
        }
        self.es = Ghost(h3s_es_next(c0, c1, self.es@));
        let ghost vm = self.view();
        proof {
            lemma_core_mono(h3s_pending_events(v0), h3s_pending_events(vm), n0);
        }
        let r = self.pump_core(Tracked(b));
        proof {
            let v1 = self.view();
            assert(h3s_conn_only(v0, vm));
            crate::h3_server_compose::lemma_h3s_composes_on_timeout(v0, vm, v1, now, rand@, Seq::empty(), r@);
            assert(v1.conn.cids == vm.conn.cids) by {
                reveal(crate::api_spec::h3s_compose::h3s_step_pump);
            }
            if ids && v1.conn.v_phase_spec() is Open {
                reveal(crate::api_spec::h3s_compose::h3s_step_pump);
                assert(vm.conn.v_phase_spec() is Open);
                assert(v1.conn.now == vm.conn.now);
                assert(crate::api_spec::conn_paths::v_short_refused(v0.conn, vm.conn, rand@));
            }
            assert(conn_step_on_timeout(v0.conn, vm.conn, now, rand@) && h3s_conn_only(v0, vm) && h3s_start_ok(vm, v1));
        }
        r
    }
}

} // verus!
