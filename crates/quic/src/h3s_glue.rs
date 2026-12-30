//! `H3ServerG<C, H>` (fill H3-4, `impl H3ServerApi`): the h3-over-QUIC glue over any `ConnApi` and `H3Api`. The fields
//! hold the connection, h3, the per-stream pending response queue (ruling H34-R3) and the ghost write history; the
//! view is `SpecH3Server`. `wf` carries the connection's and h3's, the queue's capacity, and G1's invariant
//! (`h3s_es_inv`, h3s_g1.rs, over the glue's ghost `es`: rulings H34F-R5, H34F-R10).
//!
//! The methods are inherent, each with the trait's signature and ensures (pump, on_datagram and on_timeout in
//! h3s_drive.rs); h3s_impl.rs forwards the trait's methods to them.
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use vstd::prelude::*;

use crate::api::conn::ConnApi;
use crate::api::cost::*;
use crate::api_spec::conn_step::*;
use crate::api_spec::conn_record::*;
#[allow(unused_imports)]
use crate::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::trans::lemma_v_room_fresh;
use crate::api_spec::h3s_compose::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_ensures::h3s_h3_told;
use crate::api_spec::h3s_view::{SpecH3Server, SpecPending};
use crate::codes::MAX_CID_LEN;
use crate::aead::KeyPair;
use crate::cid::eq_bytes;
use crate::datagram::PathId;
use crate::h3s_kp::open_accept;
#[cfg(verus_keep_ghost)]
use crate::api_spec::p4d_pipe::accept_failed;
#[cfg(verus_keep_ghost)]
use crate::api_spec::p4d::SpecKeyPhase;
#[cfg(verus_keep_ghost)]
use crate::api_spec::passes::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::pipe_step::{accept_counted, accept_cx};
#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use crate::api::p4d::opt_kp_view;
use crate::protect_kp::RxArgs;
use crate::passes::*;
use crate::key_phase::KeyPhase;
#[cfg(verus_keep_ghost)]
use crate::pipeline::rx_keys;
use crate::pipeline::gate_keys;
use crate::protect::lend_keys;
use crate::aead::PacketKeys;
use crate::datagram::PlainPacket;
use crate::protect::SpecRx;
#[cfg(verus_keep_ghost)]
use crate::datagram::plain_wf;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::trans::v_crypto_room;
use crate::protect::*;
use crate::header::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::pipe_step::*;
#[cfg(verus_keep_ghost)]
use crate::crypto_count::*;
#[cfg(verus_keep_ghost)]
use h3::api::lemma_h3_cost_values;
use crate::route::CidUpdate;
use byteq::budget::tick;
use crate::conn::{B_PUMP, RAND_LEN};
use crate::h3_server_api::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_ans::ans_ok;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::h3s_quits::quits_ok;
#[cfg(verus_keep_ghost)]
use crate::h3s_unsaid::unsaid_ok;
#[cfg(verus_keep_ghost)]
use crate::h3s_resets::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_why::*;
use crate::h3s_g1::*;
use crate::h3s_pend::*;
use crate::h3s_held::*;
use h3::head::SecRequest;
use crate::recv_stream::SpecStreamEvent;
#[cfg(verus_keep_ghost)]
use crate::h3s_relall::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_ended::*;
use crate::streams::Streams;
use crate::lifecycle::Phase;
use crate::payload::PacketKind;
use crate::tp::TransportParams;
use crate::api_spec::conn_view::SpecConn;
use byteq::budget::Budget;
use byteq::capvec::{CapVec, SlotType};
use h3::api::H3Api;
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]
use h3::api::{h3_fresh, h3_quiet};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_glue::h3_head_ok;
#[cfg(verus_keep_ghost)]
use crate::h3s_queue::pq_ids_distinct;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::h3s_pending_bytes;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::next_timeout_ok;
#[cfg(verus_keep_ghost)]
use crate::h3_server_compose::lemma_h3s_mem_parts;
#[cfg(verus_keep_ghost)]
use crate::tp::peer_tp_wf;
#[cfg(verus_keep_ghost)]
use h3::api::cost_log2;
use wire::varint::VARINT_MAX;
use crate::h3s_tx::*;

verus! {

/// One stream's queued response bytes: the data, how far written, and whether FIN follows.
pub struct PEntry {
    pub id: u64,
    pub data: Vec<u8>,
    pub off: usize,
    pub fin: bool,
}

impl SlotType for PEntry {

}

/// The pending queue: at most one entry per stream (H34-R3), a FIFO ring over a fixed-capacity buffer (ruling
/// H34F-R18: `flush` writes the front and moves it to the back when it does not finish, so every entry is written in
/// turn: `crate::h3s_rr`).
pub struct PendQ {
    /// Every slot holds an entry; the queue is the `len` slots from `head`, wrapping (`pq_ix`).
    pub entries: CapVec<PEntry>,
    pub head: usize,
    pub len: usize,
}

/// Slot of the queue's `k`th entry, for a ring starting at `h`.
pub open spec fn pq_ix(h: int, k: int) -> int {
    if h + k < H3S_PENDING_CAP {
        h + k
    } else {
        h + k - H3S_PENDING_CAP
    }
}

pub open spec fn pq_pv(e: PEntry) -> SpecPending {
    SpecPending { id: e.id, data: e.data@, off: e.off as nat, fin: e.fin }
}

impl PendQ {
    pub open spec fn view(&self) -> Seq<SpecPending> {
        Seq::new(self.len as nat, |k: int| pq_pv(self.entries@[pq_ix(self.head as int, k)]))
    }

    /// Within capacity and bytes (`h3s_inv`), every entry's offset inside its data.
    pub open spec fn wf(&self) -> bool {
        &&& self.entries.wf()
        &&& self.entries.cap() == H3S_PENDING_CAP
        &&& self.entries@.len() == H3S_PENDING_CAP
        &&& self.head < H3S_PENDING_CAP
        &&& self.len <= H3S_PENDING_CAP
        &&& h3s_pending_bytes(self.view()) <= H3S_PENDING_BYTES
        &&& forall|k: int| 0 <= k < self.len ==> (#[trigger] self.view()[k]).off <= self.view()[k].data.len()
    }
}

/// T7: a pending entry's slot in the queue's buffer (rustc checks it, at the end of this file).
pub const PENTRY_BYTES: usize = 48;

/// T7: the glue's own fields, its connection and h3 not included (each counts itself; rustc checks it, at the end of
/// this file).
pub const H3S_OWN_BYTES: usize = 256;

/// T7: what the glue holds whatever its state: its own fields and the queue's slots, made once at accept.
pub open spec fn h3s_fixed() -> nat {
    H3S_OWN_BYTES as nat + (H3S_PENDING_CAP as nat) * (PENTRY_BYTES as nat)
}

pub struct H3ServerG<C: ConnApi, H: H3Api> {
    pub conn: C,
    pub h3: H,
    pub started: bool,
    /// h3 has emitted its CloseConnection: every later call on it is a no-op, so the glue skips them (`wf`: it is `h3`'s
    /// `closed`).
    pub h3_closed: bool,
    /// How many `shutdown` calls reached h3 (at most two, H34-R4: RFC 9114 §5.2's two-phase GOAWAY).
    pub goaways: u8,
    pub pend: PendQ,
    /// The connection's streams, or the state they ended in (`h3s_es_inv`, h3s_g1.rs; None: never any).
    pub es: Ghost<Option<Streams>>,
    pub heard: Ghost<spec_fn(u64) -> Seq<u8>>,
    pub emitted: Ghost<Emitted>,
    pub written: Ghost<spec_fn(u64) -> Seq<u8>>,
    /// The requests cancelled because the application's response was refused, and those h3 rejected.
    pub turned: Ghost<crate::h3s_why::Turned>,
    /// C34 (ruling COORD-R6): the request heads h3 handed out, until the application answers them.
    pub held: Held,
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    pub open spec fn view(&self) -> SpecH3Server {
        SpecH3Server {
            conn: self.conn.view(),
            h3: self.h3.view(),
            started: self.started,
            pending: self.pend.view(),
            refused: self.turned@.by,
            heard: self.heard@,
            emitted: self.emitted@.to,
            written: self.written@,
            parts: self.emitted@.parts,
            held: held_view(self.held),
        }
    }

    pub open spec fn wf(&self) -> bool {
        &&& self.wf_at(Seq::empty(), None)
        &&& h3s_shut_ok(self.view())
        &&& self.ans_at(Seq::empty())
    }

    /// What each request stream heard and was written on, against h3 and the transport (`crate::h3s_ans`), with the
    /// events `bt` still to feed.
    pub open spec fn ans_at(&self, bt: Seq<SpecStreamEvent>) -> bool {
        &&& ans_ok(self.conn.view(), self.h3.view(), self.es@, bt, self.emitted@.to, self.heard@)
        // None is left silent (`crate::h3s_quits`): h3 still owes it an answer, or our sending part was reset.
        &&& quits_ok(self.conn.view(), self.h3.view(), self.es@, bt, self.emitted@.to, self.heard@, None)
        // None h3 rejected was written on (`crate::h3s_unsaid`).
        &&& unsaid_ok(self.h3.view(), self.emitted@.to, self.heard@, self.turned@.rejected)
    }

    /// `wf` with the release invariant (ruling H3W-R18a) taken at batch `bt` (the events being fed) and exemption `ex`
    /// (the stream whose release the current step still owes): what the glue's inner steps keep.
    pub open spec fn wf_at(&self, bt: Seq<SpecStreamEvent>, ex: Option<u64>) -> bool {
        &&& h3s_rel_all(self.conn.view(), self.h3.view(), self.es@, self.pend.view(), bt, ex)
        // Master clause A: on each request stream, the bytes written are what h3 emitted, in order, less what is queued.
        &&& h3s_tx_all(self.conn.view(), self.h3.view(), self.es@, self.pend.view(), self.emitted@, bt, ex)
        &&& self.conn.wf()
        // RFC 9000 §3.3, §13.3: a stream's RESET_STREAM is the last it sends, and always the same.
        &&& resets_ok(self.conn.view())
        // RFC 9114 §4.1, §4.1.1: each stream we reset, we had a reason to.
        &&& h3s_why(self.conn.view(), crate::h3s_why::grounds_of(self.h3.view(), self.turned@))
        &&& self.h3.wf()
        &&& self.pend.wf()
        &&& h3s_es_inv(self.conn.view(), self.h3.view(), self.es@)
        &&& pq_ids_distinct(self.pend.view())
        // Rulings H34F-R16, H34F-R17: every entry is h3's write on a stream it will not write again, which the glue
        // has not released (so `apply_one`'s write always fits).
        &&& h3s_pend_ok(self.conn.view(), self.h3.view(), self.es@, self.pend.view())
        // Ruling H34F-R18: a stream h3 has seen the FIN of is drained, so a STOP_SENDING that drops it can release it.
        &&& h3s_fin_ok(self.conn.view(), self.h3.view(), self.es@)
        &&& !self.started ==> h3_fresh(self.h3.view())
        &&& self.h3_closed == self.h3.view().v_closed()
        // Ruling H34F5-R2: a request handed to the application has its head in h3's history, so h3 will not write it.
        &&& h3_head_ok(self.h3.view())
        // Once started, our control stream has its preamble (so `shutdown` writes only a GOAWAY on it).
        &&& self.started ==> h3_quiet(self.h3.view(), 3)
        // And the peer lets us open it.
        &&& self.started ==> ctrl_ready(self.es@)
        // Ruling H34F5-R3: the queue's sizes.
        &&& self.goaways <= 2
        &&& h3s_qsize(self.pend.view(), self.goaways as nat)
        // An entry with nothing left to hand over is among the first two (`crate::h3s_live`).
        &&& crate::h3s_live::pq_lag(self.pend.view())
        // A counted GOAWAY was sent, unless h3 closed or no request ID was left.
        &&& self.goaways >= 1 ==> h3s_h3_told(self.h3.view())
        // The count covers every GOAWAY sent, so our control stream stays short.
        &&& self.h3.view().v_goaways().len() <= self.goaways
        // C34 (ruling COORD-R6): the held heads, and no request lost between h3 and the application.
        &&& held_wf(self.held)
        &&& h3s_held_at(self.h3.view(), held_view(self.held), ex)
    }

    /// The connection's, h3's, the glue's own (its fields and the queue's slots, `h3s_fixed`), the queue's and the held
    /// heads' bytes. A slot outside the queue holds an empty `Vec` (`PendQ`'s ops replace the entry they take).
    pub open spec fn mem_len(&self) -> nat {
        self.conn.mem_len() + self.h3.mem_len() + h3s_fixed() + h3s_pending_bytes(self.pend.view()) + held_bytes(self.held)
    }

    /// No request's output waits in vain between calls (`crate::h3s_live`).
    pub open spec fn live(&self) -> bool {
        crate::api_spec::h3s_view::pend_live(self.conn.view(), self.pend.view())
    }

    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            h3s_core(self.view()),
            self.live() ==> h3s_inv(self.view()),
            crate::api::conn::conn_inv(self.view().conn),
            h3::api::h3_load_ok(self.view().h3),
            self.mem_len() <= mem_h3s(),
    {
        self.conn.lemma_wf();
        self.h3.lemma_wf();
        crate::h3s_why::lemma_why_shown(self.conn.view(), self.h3.view(), self.turned@);
        crate::h3s_rejects::lemma_rejects_held(self.conn.view(), self.h3.view(), self.emitted@.to, self.heard@, self.turned@);
        crate::h3s_ans::lemma_ans_tops(self.view(), self.es@);
        lemma_h3s_mem_parts();
        lemma_held_max(self.held);
        crate::h3s_tx::lemma_tx_bytes(self.view(), self.es@);
        crate::h3s_rxall::lemma_rx_view(self.view(), self.es@);
        crate::h3s_ans::lemma_ans_heard(self.view(), self.es@);
        crate::h3s_relall::lemma_stop_waits(self.conn.view(), self.h3.view(), self.es@, self.pend.view(), Seq::empty(), None);
        crate::h3s_quits::lemma_quits_view(self.view(), self.es@);
        crate::h3s_over::lemma_left_view(self.view(), self.es@);
        crate::h3s_ans::lemma_ans_asked(self.view(), self.es@);
        self.lemma_roomed();
    }

    proof fn lemma_roomed(&self)
        requires
            self.wf(),
        ensures
            crate::h3s_once::h3s_roomed(self.view()),
    {
        reveal(crate::h3s_once::h3s_roomed);
        reveal(h3s_held_at);
        self.conn.lemma_wf();
        self.h3.lemma_wf();
        let v = self.view();
        crate::h3s_ans::lemma_ans_asked(v, self.es@);
        reveal(h3s_asked);
        if !v.h3.v_closed() && v.conn.v_phase_spec() is Open {
            assert forall|x: u64| #[trigger] v.held.contains_key(x) implies x % 4 == 0 && crate::h3s_once::h3s_asks(v, x)
                && (v.conn.streams.streams matches Some(s) && s.peer_room(true).contains(x)) by {
                assert(v.h3.v_req_answerable(x));
                assert(v.h3.v_req_known(x));
                assert(h3s_tracks(v.h3, x));
                if let Some(s) = v.conn.streams.streams {
                    lemma_g1_room(s, v.h3);
                }
            }
        }
    }

    pub proof fn lemma_mem_early(&self)
        requires
            self.wf(),
            !self.view().conn.v_peer_tp_known_spec(),
        ensures
            self.mem_len() + crate::streams::STREAMS_MEM_CAP <= mem_h3s(),
    {
        self.lemma_wf();
        self.conn.lemma_mem_early();
        self.h3.lemma_wf();
        lemma_h3s_mem_parts();
        lemma_held_max(self.held);
        crate::h3s_tx::lemma_tx_bytes(self.view(), self.es@);
        crate::h3s_rxall::lemma_rx_view(self.view(), self.es@);
        crate::h3s_ans::lemma_ans_heard(self.view(), self.es@);
    }
}

/// C34: a held-head operation, three connection getters and a look at each held write's stream fit one glue call.
pub proof fn lemma_held_le_glue(n: nat)
    ensures
        c_held_op() + 3 * x_conn(0) + H3S_PENDING_CAP * (c_conn_room() + 1) <= x_h3s_call(n),
        c_held_op() <= 0x2000,
{
    lemma_conn_cost_values();
    lemma_h3s_cost_values();
    lemma_held_values();
    assert(H3S_PENDING_CAP as nat * (c_conn_room() + 1) == 426_088) by (compute);
}

/// A connection call's bound fits the glue's: `x_conn(d)` at most `x_h3s_bytes(d, n)` (and `x_conn(0)` at most
/// `x_h3s_call(n)`).
pub proof fn lemma_conn_le_glue(d: nat, n: nat)
    ensures
        x_conn(d) <= x_h3s_bytes(d, n),
        x_conn(0) <= x_h3s_call(n),
        x_h3s_call(n) <= x_h3s_bytes(d, n),
        d >= 1 ==> x_bstep() <= x_h3s_bytes(d, n),
{
    lemma_conn_cost_values();
    lemma_h3s_cost_values();
    assert(0x4_0000 * d + 0x4_0000 <= 0x10_0000 * (d + 1)) by (nonlinear_arith);
    if d >= 1 {
        assert(0x15_0000 <= 0x10_0000 * (d + 1)) by (nonlinear_arith)
            requires d >= 1;
    }
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    pub fn crypto_write(&mut self, level: PacketKind, data: &[u8], Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !(level is OneRtt),
            // TLS's bytes fit their queue; the caller holds the bound (`TlsApi::on_crypto`).
            data@.len() <= old(self).view().conn.v_tls_left_spec(),
            old(b).n() >= x_h3s_bytes(data@.len() as nat, old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_crypto_write(data@.len() as nat),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            conn_step_crypto_write(old(self).view().conn, final(self).view().conn, level, data@),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(data@.len() as nat, old(self).mem_len()),
    {
        proof {
            lemma_conn_le_glue(data@.len() as nat, old(self).mem_len());
        }
        let ghost c0 = self.conn.view();
        self.conn.crypto_write(level, data, Tracked(b));
        proof {
            if conn_ended(c0) { lemma_ended_crypto_write(c0, self.conn.view(), level, data@); }
            lemma_g_same(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
        }
    }
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    pub fn on_peer_params(&mut self, tp: &TransportParams, first: Option<u64>, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            first matches Some(c) ==> c <= VARINT_MAX,
            old(self).wf(),
            peer_tp_wf(tp@),
            old(b).n() >= x_h3s_call(old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_params(),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            conn_step_on_peer_params(old(self).view().conn, final(self).view().conn, *tp, first, now),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_call(old(self).mem_len()),
    {
        proof {
            lemma_conn_le_glue(0, old(self).mem_len());
        }
        let ghost c0 = self.conn.view();
        self.conn.on_peer_params(tp, first, now, Tracked(b));
        proof {
            self.conn.lemma_wf();
            lemma_rx_step_of(c0, self.conn.view());
            lemma_g_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
        }
        self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
    }

    pub fn on_handshake_complete(
        &mut self,
        alpn: &[u8],
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_bytes(alpn@.len() as nat, old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_complete(),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            conn_step_on_handshake_complete(old(self).view().conn, final(self).view().conn, alpn@, now, rand@),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(alpn@.len() as nat, old(self).mem_len()),
    {
        proof {
            lemma_conn_le_glue(alpn@.len() as nat, old(self).mem_len());
        }
        let ghost c0 = self.conn.view();
        self.conn.on_handshake_complete(alpn, now, rand, Tracked(b));
        proof {
            self.conn.lemma_wf();
            lemma_rx_step_of(c0, self.conn.view());
            lemma_g_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
        }
        self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
    }

    pub fn on_tls_alert(&mut self, alert: u8, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_call(old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            conn_step_on_tls_alert(old(self).view().conn, final(self).view().conn, alert, now),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_call(old(self).mem_len()),
    {
        proof {
            lemma_conn_le_glue(0, old(self).mem_len());
        }
        let ghost c0 = self.conn.view();
        self.conn.on_tls_alert(alert, now, Tracked(b));
        proof {
            self.conn.lemma_wf();
            lemma_rx_step_of(c0, self.conn.view());
            lemma_g_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
        }
        self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
    }

    pub fn on_reset_candidate(&mut self, tail: &[u8; 16], path: PathId, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_call(old(self).mem_len()),
        ensures
            crate::conn::v_has_records(final(self).view().conn) == crate::conn::v_has_records(old(self).view().conn),
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_small(),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            conn_step_on_reset_candidate(old(self).view().conn, final(self).view().conn, tail@, now),
            conn_reset_at(old(self).view().conn, final(self).view().conn, tail@, path),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_call(old(self).mem_len()),
    {
        proof {
            lemma_conn_le_glue(0, old(self).mem_len());
        }
        let ghost c0 = self.conn.view();
        self.conn.on_reset_candidate(tail, path, now, Tracked(b));
        proof {
            self.conn.lemma_wf();
            lemma_rx_step_of(c0, self.conn.view());
            lemma_g_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
        }
        self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
    }

    pub fn close(&mut self, code: u64, app: bool, reason: &[u8], now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            code <= VARINT_MAX,
            old(b).n() >= x_h3s_bytes(reason@.len() as nat, old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(reason@.len() as nat),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            conn_step_close(old(self).view().conn, final(self).view().conn, code, app, reason@, now),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(reason@.len() as nat, old(self).mem_len()),
    {
        proof {
            lemma_conn_le_glue(reason@.len() as nat, old(self).mem_len());
        }
        let ghost c0 = self.conn.view();
        self.conn.close(code, app, reason, now, Tracked(b));
        proof {
            self.conn.lemma_wf();
            lemma_rx_step_of(c0, self.conn.view());
            lemma_g_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
        }
        self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
    }

    pub fn backlog_step(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_bytes(B_PUMP as nat, old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_backlog(),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            conn_step_backlog_step(old(self).view().conn, final(self).view().conn),
            final(self).view().conn.now == crate::api_spec::ld_run::clamped(now, old(self).view().conn.now),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(B_PUMP as nat, old(self).mem_len()),
    {
        proof {
            lemma_conn_le_glue(B_PUMP as nat, old(self).mem_len());
        }
        let ghost c0 = self.conn.view();
        self.conn.backlog_step(now, Tracked(b));
        proof {
            self.conn.lemma_wf();
            lemma_rx_step_of(c0, self.conn.view());
            lemma_g_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
        }
        self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
    }

    /// Whether loss recovery has a record still to process (`ConnApi::has_records`).
    pub fn has_records(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_conn(0),
            r == crate::conn::v_has_records(self.view().conn),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
        }
        self.conn.has_records(Tracked(b))
    }

    /// One record of loss recovery's queue processed (`ConnApi::count_record`): the connection's step, and nothing of h3's.
    pub fn count_record(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_bstep(),
        ensures
            sized() && C::capped() ==> final(b).asked() + m_c_weight() * crate::conn::v_rec_measure(final(self).view().conn) <= old(b).asked()
                + m_c_weight() * crate::conn::v_rec_measure(old(self).view().conn),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            conn_step_counted(old(self).view().conn, final(self).view().conn),
            crate::conn::v_rec_measure(old(self).view().conn) <= 2 * crate::api::recovery::MAX_RECORDS,
            crate::conn::v_has_records(old(self).view().conn) ==> crate::conn::v_rec_measure(final(self).view().conn)
                < crate::conn::v_rec_measure(old(self).view().conn),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_bstep(),
    {
        let ghost c0 = self.conn.view();
        self.conn.count_record(Tracked(b));
        proof {
            self.conn.lemma_wf();
            lemma_rx_step_of(c0, self.conn.view());
            lemma_g_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
        }
        self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
    }

    pub fn discard_closed(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_bytes(B_PUMP as nat, old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_small(),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            conn_step_discard_closed(old(self).view().conn, final(self).view().conn),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(B_PUMP as nat, old(self).mem_len()),
    {
        proof {
            lemma_conn_le_glue(B_PUMP as nat, old(self).mem_len());
        }
        let ghost c0 = self.conn.view();
        self.conn.retire(Tracked(b));
        proof {
            if conn_ended(c0) { lemma_ended_discard_closed(c0, self.conn.view()); }
            let c1 = self.conn.view();
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(c0);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(c1);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_streams_view(c1);
            if c0.v_phase_spec() is Closed {
                // N8: the held events dropped at Closed (`retire_one_rtt`), the streams long gone.
                crate::h3s_pend::lemma_g_clear(c0, c1, self.h3.view(), self.es@, self.pend.view());
            } else {
                lemma_g_same(c0, c1, self.h3.view(), self.es@, self.pend.view());
            }
        }
    }

    /// A retired Closed connection's teardown freed whole (`ConnApi::free_closed`).
    pub fn free_closed(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).view().conn.v_phase_spec() is Closed,
            old(self).view().conn.v_closed_retired(),
            old(b).n() >= x_free_closed(),
        ensures
            final(b).asked() <= old(b).asked(),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            conn_step_free_teardown(old(self).view().conn, final(self).view().conn),
            !final(self).view().conn.v_td_pending(),
            final(self).view().conn.v_closed_retired(),
            crate::conn::conn_cids_by(old(self).view().conn, final(self).view().conn, Seq::empty()),
            crate::conn::conn_owed_kept(old(self).view().conn, final(self).view().conn),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_free_closed(),
    {
        let ghost c0 = self.conn.view();
        self.conn.free_closed(Tracked(b));
        proof {
            let c1 = self.conn.view();
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(c0);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_closed_retired(c0);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_closed_retired(c1);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(c0);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(c1);
            crate::h3s_pend::lemma_g_clear(c0, c1, self.h3.view(), self.es@, self.pend.view());
        }
    }

    pub fn crypto_drop(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !(old(self).view().conn.v_phase_spec() is Open),
            old(b).n() >= x_h3s_bytes(B_PUMP as nat, old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_small(),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            h3s_crypto_drop_ok(old(self).view().conn, final(self).view().conn),
            crate::api::conn::conn_step_crypto_drop(old(self).view().conn, final(self).view().conn),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(B_PUMP as nat, old(self).mem_len()),
    {
        proof {
            lemma_conn_le_glue(B_PUMP as nat, old(self).mem_len());
        }
        let ghost c0 = self.conn.view();
        self.conn.crypto_drop(Tracked(b));
        proof {
            lemma_g_same(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
        }
    }

    /// Whether h3 has started (our control stream and SETTINGS are out): before it, `shutdown` has nothing to tell.
    pub fn h3_started(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().started,
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
            lemma_conn_cost_values();
        }
        tick(Tracked(b), 1);
        self.started
    }

    pub fn events_waiting(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == (self.view().conn.v_events_spec().len() > 0),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
        }
        self.conn.events_waiting(Tracked(b))
    }

    pub fn reset_matches_on(&self, tail: &[u8; 16], path: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_reset_matches_on(tail@, path),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
        }
        self.conn.reset_matches_on(tail, path, Tracked(b))
    }

    pub fn taken_mark(&self, Tracked(b): Tracked<&mut Budget>) -> (r: crate::taken_mark::TakenMark)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == crate::taken_mark::taken_mark_of(self.view().conn),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
        }
        self.conn.taken_mark(Tracked(b))
    }

    pub fn phase(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Phase)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_phase_spec(),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
        }
        self.conn.phase(Tracked(b))
    }

    /// Path `q` is one of the connection's: a packet that opened came on it.
    pub fn has_path(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_has_path(q),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
        }
        self.conn.path_state(q, Tracked(b)).is_some()
    }

    /// The connection's tokens with the paths they count on (`ConnApi::token_marks`).
    pub fn token_marks(&self, Tracked(b): Tracked<&mut Budget>) -> (r: crate::cid::TokenMarks)
        requires
            self.wf(),
            old(b).n() >= crate::api::conn::X_TAKES,
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= crate::api::conn::X_TAKES,
            forall|t: Seq<u8>, q: PathId| #[trigger] self.view().conn.v_reset_matches_on(t, q) <==> exists|i: int|
                0 <= i < 8 && #[trigger] crate::cid::marked_at(r@, i, t, q),
    {
        self.conn.token_marks(Tracked(b))
    }

    /// Whether `tail` is a Stateless Reset for the connection on path `q` (`ConnApi::takes_reset`).
    pub fn takes_reset(&self, tail: &[u8; 16], q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= crate::api::conn::X_TAKES,
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= crate::api::conn::X_TAKES,
            r == self.view().conn.v_reset_matches_on(tail@, q),
    {
        self.conn.takes_reset(tail, q, Tracked(b))
    }

    pub fn is_live(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_live(k),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
        }
        self.conn.is_live(k, Tracked(b))
    }

    pub fn crypto_unread(&self, level: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_crypto_contiguous_spec(level) - self.view().conn.v_crypto_base_spec(level),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
        }
        self.conn.crypto_unread(level, Tracked(b))
    }

    pub fn crypto_end(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_crypto_end_spec(k),
            self.view().conn.v_crypto_base_spec(k) <= r,
            r > 0 ==> self.view().conn.v_crypto_received(k, (r - 1) as nat),
            self.view().conn.v_crypto_base_spec(k) <= self.view().conn.v_crypto_contiguous_spec(k) <= r,
            forall|p: nat| #[trigger] self.view().conn.v_crypto_received(k, p) ==> p < r,
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
            self.conn.lemma_wf();
        }
        self.conn.crypto_end(k, Tracked(b))
    }

    pub fn client_scid_len(&self, Tracked(b): Tracked<&mut Budget>) -> (r: usize)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_client_scid_spec().len(),
            r <= MAX_CID_LEN,
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
            self.conn.lemma_wf();
        }
        self.conn.client_scid_len(Tracked(b))
    }

    /// The first connection ID the connection drew (RFC 9000 §5.1), the one its long headers carry: always one of its own.
    pub fn first_cid(&self, Tracked(b): Tracked<&mut Budget>) -> (r: [u8; 8])
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            self.view().conn.cids.issued_g.len() > 0 && r@ == self.view().conn.cids.issued_g[0],
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
            self.conn.lemma_wf();
        }
        self.conn.first_cid(Tracked(b))
    }

    pub fn local_params(&self, Tracked(b): Tracked<&mut Budget>) -> (r: &TransportParams)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            *r == self.view().conn.hs.local_tp,
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
            self.conn.lemma_wf();
        }
        self.conn.local_params(Tracked(b))
    }

    pub fn has_stream_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_stream_backlog(),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
        }
        self.conn.has_stream_backlog(Tracked(b))
    }

    pub fn teardown_pending(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_td_pending(),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
        }
        self.conn.teardown_pending(Tracked(b))
    }

    pub fn conn_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == crate::api::conn::conn_droppable(self.view().conn),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
        }
        self.conn.is_droppable(Tracked(b))
    }

    pub fn has_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == (crate::api::conn::conn_has_backlog(self.view().conn) || h3s_req_due(self.view()) || h3s_flush_due(self.view())),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
            lemma_held_le_glue(self.mem_len());
        }
        if self.conn.has_backlog(Tracked(b)) {
            return true;
        }
        self.next_request(Tracked(b)).is_some() || self.flush_due(Tracked(b))
    }

    /// Whether `flush` would move bytes on to the connection, or a FIN (`h3s_flush_due`).
    pub fn flush_due(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0) + H3S_PENDING_CAP * (c_conn_room() + 1),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_conn(0) + H3S_PENDING_CAP * (c_conn_room() + 1),
            r == h3s_flush_due(self.view()),
    {
        proof {
            reveal(h3s_flush_due);
            self.conn.lemma_wf();
        }
        if self.pend.len == 0 {
            return false;
        }
        let ph = self.conn.phase(Tracked(b));
        if !matches!(ph, Phase::Open) {
            return false;
        }
        let n = self.pend.len;
        let mut i: usize = 0;
        while i < n
            invariant
                self.wf(),
                n == self.pend.view().len(),
                n <= H3S_PENDING_CAP,
                i <= n,
                self.view().conn.v_phase_spec() is Open,
                forall|j: int| 0 <= j < i ==> !entry_goes(self.view().conn, #[trigger] self.view().pending[j]),
                b.asked() <= old(b).asked(),
                b.n() >= (H3S_PENDING_CAP - i) * (c_conn_room() + 1),
                old(b).n() - b.n() <= x_conn(0) + i * (c_conn_room() + 1),
            decreases n - i,
        {
            proof {
                assert((H3S_PENDING_CAP - i) * (c_conn_room() + 1) == (H3S_PENDING_CAP - (i + 1)) * (c_conn_room() + 1) + c_conn_room() + 1)
                    by (nonlinear_arith);
                assert((i + 1) * (c_conn_room() + 1) == i * (c_conn_room() + 1) + c_conn_room() + 1) by (nonlinear_arith);
                assert((H3S_PENDING_CAP - (i + 1)) * (c_conn_room() + 1) >= 0) by (nonlinear_arith)
                    requires
                        i < H3S_PENDING_CAP,
                ;
            }
            tick(Tracked(b), 1);
            let e = self.pend.at(i);
            let ghost pe = self.view().pending[i as int];
            assert(pe.id == e.id && pe.off == e.off && pe.data.len() == e.data@.len());
            if e.off == e.data.len() || self.conn.stream_room(e.id, Tracked(b)) > 0 {
                proof {
                    reveal(h3s_flush_due);
                    assert(entry_goes(self.view().conn, pe));
                    assert(i * (c_conn_room() + 1) + c_conn_room() + 1 <= H3S_PENDING_CAP * (c_conn_room() + 1)) by (nonlinear_arith)
                        requires
                            i < H3S_PENDING_CAP,
                    ;
                }
                return true;
            }
            i += 1;
        }
        proof {
            assert(n * (c_conn_room() + 1) <= H3S_PENDING_CAP * (c_conn_room() + 1)) by (nonlinear_arith)
                requires
                    n <= H3S_PENDING_CAP,
            ;
        }
        false
    }

    /// C34 (ruling COORD-R6): the held request of least stream ID, when one is due (`h3s_req_due`).
    pub fn next_request(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<(u64, &SecRequest)>)
        requires
            self.wf(),
            old(b).n() >= c_held_op() + x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= c_held_op() + x_conn(0),
            (r is Some) == h3s_req_due(self.view()),
            r matches Some(p) ==> self.view().held.contains_key(p.0) && self.view().held[p.0] == p.1@ && p.1.wf(),
            r matches Some(p) ==> h3s_next_req(self.view(), p.0),
    {
        proof {
            lemma_held_max(self.held);
            lemma_conn_cost_values();
        }
        if self.h3_closed || !self.can_send() {
            return None;
        }
        let ph = self.conn.phase(Tracked(b));
        if !matches!(ph, Phase::Open) {
            return None;
        }
        held_first(&self.held, Tracked(b))
    }

    /// The connection's `drop_empty`, h3's, then the queue: its slots and the bytes they hold, at most `H3S_PENDING_CAP`
    /// and `H3S_PENDING_BYTES` (charged whole).
    pub fn drop_empty(self, Tracked(b): Tracked<&mut Budget>)
        requires
            self.wf(),
            crate::api::conn::conn_droppable(self.view().conn),
            h3::api::h3_droppable(self.view().h3),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
            lemma_conn_cost_values();
            lemma_h3s_cost_values();
            lemma_held_values();
            self.h3.lemma_wf();
            lemma_h3_cost_values();
            crate::h3s_pump::lemma_log2_mem(self.h3.mem_len());
            assert(h3::api::x_h3_call(self.h3.mem_len()) <= 0x5A00);
        }
        let H3ServerG { conn, h3, pend: _pend, held: _held, .. } = self;
        conn.drop_empty(Tracked(b));
        h3.drop_empty(Tracked(b));
        // The queue and the held heads (C34: at most `H3_MAX_PEER_STREAMS`) drop at the end of this fn.
        tick(Tracked(b), H3S_PENDING_CAP + H3S_PENDING_BYTES);
        tick(Tracked(b), HELD_DROP);
    }

    pub fn can_send(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.view().v_idle_spec(),
    {
        let r = self.pend.len == 0 || self.pend.len == 1 && self.pend.at(0).id == 3;
        proof {
            let p = self.pend.view();
            assert(p.len() >= 2 ==> !crate::h3s_queue::pq_same(p, 0, 1));
        }
        r
    }

    pub fn next_timeout(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            C::capped() ==> final(b).asked() <= old(b).asked(),
            next_timeout_ok(self.view().conn, r),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
    {
        proof {
            lemma_conn_le_glue(0, self.mem_len());
        }
        self.conn.next_timeout(Tracked(b))
    }
}

/// `poll_cid_updates`'s connection bound fits the glue's (the report's H3-4 cost check: even at no updates).
pub proof fn lemma_cid_poll_le_glue(u: nat, n: nat)
    ensures
        x_conn(u + 2 * crate::cid::PEER_CID_CAP as nat) <= x_h3s_bytes(u * (MAX_CID_LEN as nat + 16), n),
{
    lemma_conn_cost_values();
    lemma_h3s_cost_values();
    assert(crate::cid::PEER_CID_CAP == 8);
    assert(MAX_CID_LEN == 20);
    assert(0x1000 * (cost_log2(n) + 1) >= 0) by (nonlinear_arith);
    assert(x_h3s_call(n) >= 0x80_0000);
    assert(0x4_0000 * (u + 16) + 0x4_0000 <= 0x10_0000 * (u * 36 + 1) + 0x80_0000) by (nonlinear_arith);
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    pub fn poll_cid_updates(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<CidUpdate>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_bytes(
                old(self).view().conn.v_updates_spec().len() * (MAX_CID_LEN as nat + 16),
                old(self).mem_len(),
            ),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_cids(),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            r.wf(),
            conn_step_poll_cid_updates(old(self).view().conn, final(self).view().conn, Seq::empty(), r@),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(
                old(self).view().conn.v_updates_spec().len() * (MAX_CID_LEN as nat + 16),
                old(self).mem_len(),
            ),
    {
        proof {
            lemma_cid_poll_le_glue(old(self).view().conn.v_updates_spec().len(), old(self).mem_len());
            lemma_conn_le_glue(0, old(self).mem_len());
        }
        let ghost c0 = self.conn.view();
        let r = self.conn.poll_cid_updates(Tracked(b));
        proof {
            if conn_ended(c0) { lemma_ended_poll_cid_updates(c0, self.conn.view(), Seq::empty(), r@); }
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(c0);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(self.conn.view());
            lemma_g_same(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
        }
        r
    }

    pub fn crypto_read(&mut self, level: PacketKind, max: u64, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<u8>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_bytes(v_crypto_read_len(old(self).view().conn, level, max), old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_crypto_read(v_crypto_read_len(old(self).view().conn, level, max)),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            r.wf(),
            conn_step_crypto_read(old(self).view().conn, final(self).view().conn, level, max, Seq::empty(), r@),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(
                v_crypto_read_len(old(self).view().conn, level, max),
                old(self).mem_len(),
            ),
    {
        let ghost d = v_crypto_read_len(old(self).view().conn, level, max);
        proof {
            byteq::capvec::lemma_slot_bytes();
            lemma_conn_le_glue(d, old(self).mem_len());
            lemma_conn_cost_values();
            lemma_h3s_cost_values();
            assert(0x4_0000 * d + 0x4_0000 + 0x4_0000 + 0x4_0000 * 0 + (d + 1) <= 0x10_0000 * (d + 1) + 0x80_0000) by (nonlinear_arith);
        }
        let unread = self.conn.crypto_unread(level, Tracked(b));
        let cap: u64 = if max <= unread { max } else { unread };
        let mut out: CapVec<u8> = CapVec::with_slots_b(cap as usize, Tracked(b));
        let ghost c0 = self.conn.view();
        self.conn.crypto_read(level, max, &mut out, Tracked(b));
        proof {
            if conn_ended(c0) { lemma_ended_crypto_read(c0, self.conn.view(), level, max, Seq::empty(), out@); }
            lemma_g_same(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
        }
        out
    }
}

/// `pipeline::accept_datagram_b` over `ConnApi`: the connection a client Initial makes, after its datagram (the pure
/// half of `accept`).
#[verifier::spinoff_prover]
pub fn accept_conn<C: ConnApi>(
    d: &[u8],
    path: PathId,
    now: u64,
    rand: &[u8; RAND_LEN],
    tp: &TransportParams,
    keys: &[Option<KeyPair>; 3],
    Tracked(b): Tracked<&mut Budget>,
) -> (r: Option<(C, u64)>)
    requires
        // the connection's construction, and its first datagram: opening (AEAD-COST) and passes together
        old(b).n() >= x_conn(d@.len() as nat) + x_received(d@.len()),
    ensures
        sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_open(d@.len()) + d@.len() + m_c_accept(d@.len()) + m_c_datagram(d@.len()),
        // `n`: the datagram's packets that failed authentication, in all its passes (RFC 9001 §6.6).
        r matches Some((c, n)) ==> c.wf() && accept_datagram_step(d@, path, now, rand@, *tp, keys.deep_view(), Some(c.view()))
            && accept_counted(d@, path, now, rand@, *tp, keys.deep_view(), c.view(), n as nat),
        r is None ==> accept_datagram_step(d@, path, now, rand@, *tp, keys.deep_view(), None),
        old(b).n() - final(b).n() <= x_conn(d@.len() as nat) + x_received(d@.len()),
{
    hide(rfc_open_datagram);
    proof {
        reveal(accept_datagram_step);
        reveal(allowed_accept_err);
        lemma_conn_cost_values();
        lemma_open_header(d@.len());
    }
    let (dcid, Ghost(w)) = initial_dcid(d);
    proof {
        b.ask(d@.len());
    }
    // the header's parse, `c_header(d)`: `x_open_datagram(d)` holds it with the opening
    if d.len() > 0 {
        tick(Tracked(b), 24);
        tick(Tracked(b), d.len() as u64);
    }
    assert(w <= d.len() + 24);
    let dcid = match dcid {
        Some(x) => x,
        None => return None,
    };
    // a longer datagram opens to nothing
    if d.len() > crate::aead::MAX_UDP_PAYLOAD {
        return None;
    }
    let (rx, failed) = open_accept(d, keys, Tracked(b));
    let p = if rx.packets.len() > 0 {
        &rx.packets[0]
    } else {
        match &rx.error {
            Some((_, h)) => h,
            None => return None,
        }
    };
    if !eq_bytes(p.dcid.as_slice(), dcid.as_slice()) {
        return None;
    }
    proof {
        lemma_open_datagram_load(d@, rx_keys(keys.deep_view(), false), seq![None, None, None]);
        lemma_open_datagram_crypto(d@, rx_keys(keys.deep_view(), false), seq![None, None, None]);
        assert(plains_load(plains_view(rx.packets@)) <= d@.len());
    }
    let conn0 = match C::accept(p, d.len(), path, now, rand, tp, Tracked(b)) {
        Some(c) => c,
        None => return None,
    };
    let ghost c0v = conn0.view();
    let mut conn = conn0;
    let ghost rxv = rx@;
    let Rx { packets, error, reset_tail, end } = rx;
    proof {
        lemma_conn_cost_values();
        assert(plains_view(packets@) == rxv.packets);
        lemma_load_le(plains_load(plains_view(packets@)), d@.len());
        assert(x_conn(plains_load(plains_view(packets@))) <= x_conn(d@.len() as nat)) by (nonlinear_arith)
            requires
                plains_load(plains_view(packets@)) <= d@.len(),
                x_conn(plains_load(plains_view(packets@))) == 0x4_0000 * plains_load(plains_view(packets@)) + 0x4_0000,
                x_conn(d@.len() as nat) == 0x4_0000 * d@.len() + 0x4_0000;
        // FLOOR-R3: a fresh connection holds nothing.
        lemma_v_room_fresh(c0v, crate::aead::MAX_UDP_PAYLOAD as nat);
    }
    proof {
        lemma_first_fits(c0v, d@, rxv);
        lemma_received_cost(d@.len(), end as nat, plains_load(plains_view(packets@)));
    }
    let f = accept_passes(&mut conn, d, path, now, rand, keys, packets, error, end, failed, Ghost(rxv), Tracked(b));
    proof {
        assert(accept_mid(d@, path, now, rand@, *tp, keys.deep_view(), c0v, conn.view(), f as nat));
        assert(accept_counted(d@, path, now, rand@, *tp, keys.deep_view(), conn.view(), f as nat)) by {
            reveal(accept_counted);
        }
        reveal(accept_datagram_step);
    }
    Some((conn, f))
}

/// The accepting datagram to the connection made for it: the packets up to the first in error, then those behind it, a pass each (RFC 9000 §12.2),
/// the failures counted on from the first walk's.
#[verifier::spinoff_prover]
fn accept_passes<C: ConnApi>(
    conn: &mut C,
    d: &[u8],
    path: PathId,
    now: u64,
    rand: &[u8; RAND_LEN],
    keys: &[Option<KeyPair>; 3],
    packets: Vec<PlainPacket>,
    error: Option<(u64, PlainPacket)>,
    end: usize,
    failed: u64,
    Ghost(rx): Ghost<SpecRx>,
    Tracked(b): Tracked<&mut Budget>,
) -> (f: u64)
    requires
        old(conn).wf(),
        d@.len() <= crate::aead::MAX_UDP_PAYLOAD,
        forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
        error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
        rx.packets == plains_view(packets@) && rx.error == error_view(error) && rx.end == end,
        first_ok(d@, rx),
        v_crypto_room(old(conn).view(), crate::aead::MAX_UDP_PAYLOAD as nat),
        failed as nat == accept_failed(d@, keys.deep_view()),
        old(b).n() >= x_conn(plains_load(rx.packets)) + x_passes((d@.len() - end) as nat),
    ensures
        sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_c_datagram(plains_load(rx.packets)) + m_passes((d@.len() - end) as nat),
        final(conn).wf(),
        exists|m: SpecConn, k: Option<SpecKeyPhase>, nn: crate::aead::SpecKeyPair|
            conn_step_on_datagram(old(conn).view(), m, path, d@.len() as usize, rx.packets, rx.error, now, rand@) && conn_inv(m) && #[trigger] passes(
                accept_cx(d@, path, now, rand@, keys.deep_view(), nn), m, rx.end, None, accept_failed(d@, keys.deep_view()), final(conn).view(), k, f as nat),
        conn_inv(final(conn).view()),
        old(b).n() - final(b).n() <= x_conn(plains_load(rx.packets)) + x_passes((d@.len() - end) as nat),
{
    hide(passes);
    hide(first_ok);
    let ghost c0 = conn.view();
    proof {
        lemma_first_fits(c0, d@, rx);
    }
    conn.on_datagram(path, d.len(), packets, error, now, rand, Tracked(b));
    let ghost m = conn.view();
    proof {
        conn.lemma_wf();
        lemma_pass_room(c0, m, path, d@.len() as usize, rx.packets, rx.error, now, rand@, true, (d@.len() - end) as nat);
    }
    // No key phase, so its pair is not read.
    let z = PacketKeys { key: [0; 16], iv: [0; 12], hp: [0; 16] };
    let nn = KeyPair { rx: z, tx: z };
    let w = RxArgs { d, path, keys: gate_keys(&lend_keys(keys), false), largest: [None, None, None], nn: &nn, now, pto: 0, rand };
    let mut kp: Option<KeyPhase> = None;
    let mut f: u64 = failed;
    proof {
        assert(w.largest@ =~= seq![None::<u64>, None, None]);
        assert(w.cx() == accept_cx(d@, path, now, rand@, keys.deep_view(), nn@));
    }
    if end < d.len() {
        proof {
            reveal(first_ok);
        }
        run_passes(conn, &w, end, &mut kp, &mut f, Tracked(b));
    } else {
        proof {
            lemma_passes_over(w.cx(), m, end as nat, None, failed as nat);
        }
    }
    proof {
        conn.lemma_wf();
        assert(passes(accept_cx(d@, path, now, rand@, keys.deep_view(), nn@), m, rx.end, None, accept_failed(d@, keys.deep_view()), conn.view(), opt_kp_view(kp), f as nat));
    }
    f
}

/// `accept_datagram_step`'s witness for a connection.
proof fn lemma_accept_witness(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    tp: TransportParams,
    keys: Seq<Option<crate::aead::SpecKeyPair>>,
    c: SpecConn,
) -> (r: (SpecConn, nat))
    requires
        accept_datagram_step(d, path, now, rand, tp, keys, Some(c)),
    ensures
        accept_mid(d, path, now, rand, tp, keys, r.0, c, r.1),
{
    hide(accept_mid);
    reveal(accept_datagram_step);
    let f = choose|f: nat| #[trigger] accept_counted(d, path, now, rand, tp, keys, c, f);
    reveal(accept_counted);
    let c0 = choose|c0: SpecConn| #[trigger] accept_mid(d, path, now, rand, tp, keys, c0, c, f);
    (c0, f)
}

/// The accepted connection of `accept_mid` has no streams and no events (H34F-R8).
proof fn lemma_accept_mid_fresh(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    tp: TransportParams,
    keys: Seq<Option<crate::aead::SpecKeyPair>>,
    c0: SpecConn,
    c: SpecConn,
    f: nat,
)
    requires
        accept_mid(d, path, now, rand, tp, keys, c0, c, f),
    ensures
        c0.streams.streams is None && c0.streams.dead is None && c0.streams.events.len() == 0,
{
    let rx = rfc_open_datagram(d, rx_keys(keys, false), seq![None, None, None]);
    let p = if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 };
    lemma_accept_fresh(p, d.len() as usize, path, now, rand, tp, c0);
}

/// A fresh h3 and an empty queue meet the head link and the sizes.
proof fn lemma_fresh_sizes(h: SpecH3, p: Seq<SpecPending>)
    requires
        h3_fresh(h),
        p.len() == 0,
    ensures
        h3_head_ok(h),
        h3s_qsize(p, 0),
{
    assert forall|x: u64| !#[trigger] h.v_req_receiving(x) by {
        assert(!h.v_req_known(x));
    }
}

/// A fresh h3 answers nothing yet: no head is owed (C34's `h3s_held_at`, nothing held or answered).
proof fn lemma_held_fresh(h: SpecH3)
    requires
        h3_fresh(h),
    ensures
        h3s_held_at(h, Map::empty(), None),
{
    reveal(h3s_held_at);
    assert forall|x: u64| !#[trigger] h.v_req_answerable(x) by {
        assert(!h.v_req_known(x));
    }
}

/// What `accept_mid` says of the connection's streams and log, for the glue: a step from `c0`, which had none.
#[verifier::spinoff_prover]
proof fn lemma_around_conn(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    tp: TransportParams,
    keys: Seq<Option<crate::aead::SpecKeyPair>>,
    c0: SpecConn,
    c: SpecConn,
    f: nat,
)
    requires
        accept_mid(d, path, now, rand, tp, keys, c0, c, f),
        crate::conn::conn_peer_inv(c),
    ensures
        c0.streams.streams is None && c0.streams.events.len() == 0,
        h3s_rx_step(c0, c),
        conn_tx_kept(c0, c),
        resets_ok(c),
        forall|gs: crate::h3s_why::Grounds| #[trigger] h3s_why(c, gs),
{
    hide(accept_mid);
    hide(passes_moved);
    lemma_accept_resets(d, path, now, rand, tp, keys, c0, c, f);
    lemma_accept_moved(d, path, now, rand, tp, keys, c0, c, f);
    lemma_around_moved(c0, c);
}

/// The accepted connection before its first datagram has no streams and resets nothing.
#[verifier::spinoff_prover]
proof fn lemma_accept_resets(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    tp: TransportParams,
    keys: Seq<Option<crate::aead::SpecKeyPair>>,
    c0: SpecConn,
    c: SpecConn,
    f: nat,
)
    requires
        accept_mid(d, path, now, rand, tp, keys, c0, c, f),
    ensures
        c0.streams.streams is None && c0.streams.events.len() == 0,
        resets_ok(c0),
        forall|gs: crate::h3s_why::Grounds| #[trigger] h3s_why(c0, gs),
{
    hide(passes);
    hide(conn_inv);
    hide(conn_step_on_datagram);
    hide(rfc_open_datagram);
    lemma_accept_mid_fresh(d, path, now, rand, tp, keys, c0, c, f);
    lemma_resets_init(c0);
}

/// The h3 glue's reading of what the passes moved.
#[verifier::spinoff_prover]
proof fn lemma_around_moved(c0: SpecConn, c: SpecConn)
    requires
        passes_moved(c0, c),
        crate::conn::conn_peer_inv(c),
        c0.streams.streams is None,
        resets_ok(c0),
        forall|gs: crate::h3s_why::Grounds| #[trigger] h3s_why(c0, gs),
    ensures
        h3s_rx_step(c0, c),
        conn_tx_kept(c0, c),
        resets_ok(c),
        forall|gs: crate::h3s_why::Grounds| #[trigger] h3s_why(c, gs),
{
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(c0);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(c);
    lemma_rx_step_of(c0, c);
}

/// What the passes of the accepting datagram move and keep.
#[verifier::spinoff_prover]
proof fn lemma_accept_moved(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    tp: TransportParams,
    keys: Seq<Option<crate::aead::SpecKeyPair>>,
    c0: SpecConn,
    c: SpecConn,
    f: nat,
)
    requires
        accept_mid(d, path, now, rand, tp, keys, c0, c, f),
    ensures
        passes_moved(c0, c),
{
    hide(passes);
    hide(conn_inv);
    hide(conn_step_on_datagram);
    hide(rfc_open_datagram);
    let rx = rfc_open_datagram(d, rx_keys(keys, false), seq![None, None, None]);
    let (m, k, nn) = choose|m: SpecConn, k: Option<SpecKeyPhase>, nn: crate::aead::SpecKeyPair| conn_step_on_datagram(c0, m, path, d.len() as usize, rx.packets, rx.error, now, rand)
        && conn_inv(m) && #[trigger] passes(accept_cx(d, path, now, rand, keys, nn), m, rx.end, None, accept_failed(d, keys), c, k, f);
    assert(c0.v_phase_spec() is Open);
    reveal(conn_step_on_datagram);
    lemma_pass_moved(c0, m, path, d.len() as usize, rx.packets, rx.error, now, rand, true);
    lemma_passes_moved(c0, accept_cx(d, path, now, rand, keys, nn), m, rx.end, None, accept_failed(d, keys), c, k, f);
}

/// A connection one step from `c0`, which had no streams, and a new h3 are tied as the glue's `wf` has it.
proof fn lemma_around_tied(c0: SpecConn, c: SpecConn, h: SpecH3, p: Seq<SpecPending>, em: Emitted, hd: spec_fn(u64) -> Seq<u8>)
    requires
        c0.streams.streams is None && c0.streams.events.len() == 0,
        h3s_rx_step(c0, c),
        conn_tx_kept(c0, c),
        crate::conn::conn_peer_inv(c),
        h3s_tracks_none(h),
        h.v_highest_accepted() is None,
        p.len() == 0,
        forall|x: u64| #[trigger] em.at(x) == Seq::<u8>::empty(),
        forall|x: u64| #[trigger] hd(x) == Seq::<u8>::empty(),
    ensures
        ans_ok(c, h, h3s_es_next(c0, c, None), Seq::empty(), em.to, hd),
        quits_ok(c, h, h3s_es_next(c0, c, None), Seq::empty(), em.to, hd, None),
        h3s_es_inv(c, h, h3s_es_next(c0, c, None)),
        h3s_rel_all(c, h, h3s_es_next(c0, c, None), p, Seq::empty(), None),
        h3s_tx_all(c, h, h3s_es_next(c0, c, None), p, em, Seq::empty(), None),
{
    lemma_es_init(c0, h);
    assert forall|x: u64| #[trigger] (em.to)(x) == Seq::<u8>::empty() by {
        assert(em.at(x) == Seq::<u8>::empty());
    }
    crate::h3s_ans::lemma_ans_accept(c0, c, h, em.to, hd);
    crate::h3s_heard::lemma_handed_step(c0, c, h, None);
    crate::h3s_quits::lemma_quits_accept(c0, c, h, em.to, hd);
    lemma_ra_accept(c0, c, h, p);
    lemma_tx_accept(c0, c, h, p, em);
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    /// The glue around a connection just accepted (from `c0`, `accept_mid`), a new h3 and an empty queue.
    #[verifier::spinoff_prover]
    fn around(
        conn: C,
        h3: H,
        pend: PendQ,
        Ghost(d): Ghost<Seq<u8>>,
        Ghost(path): Ghost<PathId>,
        Ghost(now): Ghost<u64>,
        Ghost(rand): Ghost<Seq<u8>>,
        Ghost(tp): Ghost<TransportParams>,
        Ghost(keys): Ghost<Seq<Option<crate::aead::SpecKeyPair>>>,
        Ghost(c0): Ghost<SpecConn>,
        Ghost(failed): Ghost<nat>,
    ) -> (s: Self)
        requires
            conn.wf(),
            h3.wf(),
            h3_fresh(h3.view()),
            pend.wf(),
            pend.view().len() == 0,
            accept_mid(d, path, now, rand, tp, keys, c0, conn.view(), failed),
        ensures
            s.wf(),
            s.live(),
            s.conn == conn,
            h3s_fresh(s.view()),
    {
        let ghost cv = conn.view();
        let s = H3ServerG {
            conn,
            h3,
            started: false,
            h3_closed: false,
            goaways: 0,
            pend,
            es: Ghost(h3s_es_next(c0, cv, None)),
            heard: Ghost(|j: u64| Seq::<u8>::empty()),
            emitted: Ghost(Emitted { to: |j: u64| Seq::<u8>::empty(), parts: Set::empty() }),
            written: Ghost(|j: u64| Seq::<u8>::empty()),
            turned: Ghost(crate::h3s_why::Turned { by: Map::empty(), rejected: ISet::empty() }),
            held: None,
        };
        proof {
            lemma_held_empty();
            crate::h3s_unsaid::lemma_unsaid_init(s.h3.view(), s.emitted@.to, s.heard@);
            assert(s.pend.view() =~= Seq::<SpecPending>::empty());
            crate::h3s_live::lemma_lag_short(s.pend.view());
            crate::h3s_live::lemma_live_is(cv, s.pend.view());
            s.conn.lemma_wf();
            lemma_around_conn(d, path, now, rand, tp, keys, c0, cv, failed);
            assert(h3s_tracks_none(s.h3.view()));
            assert forall|x: u64| !(#[trigger] s.h3.view().v_req_known(x)) by {
                assert(!h3s_tracks(s.h3.view(), x));
            }
            lemma_around_tied(c0, cv, s.h3.view(), s.pend.view(), s.emitted@, s.heard@);
            lemma_fresh_sizes(s.h3.view(), s.pend.view());
            lemma_held_fresh(s.h3.view());
        }
        s
    }

    pub fn accept(
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        tp: &TransportParams,
        keys: &[Option<KeyPair>; 3],
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Option<(Self, u64)>)
        requires
            old(b).n() >= x_h3s_accept(d@.len() as nat),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_accept(d@.len()),
            r matches Some((s, n)) ==> accept_counted(d@, path, now, rand@, *tp, keys.deep_view(), s.view().conn, n as nat) && s.wf() && s.live() && h3s_fresh(s.view())
                && accept_datagram_step(d@, path, now, rand@, *tp, keys.deep_view(), Some(s.view().conn)),
            r is None ==> accept_datagram_step(d@, path, now, rand@, *tp, keys.deep_view(), None),
            old(b).n() - final(b).n() <= x_h3s_accept(d@.len() as nat),
    {
        proof {
            lemma_conn_cost_values();
            lemma_h3s_cost_values();
            lemma_h3_cost_values();
            assert(x_open_datagram(d@.len()) + 2 * x_conn(d@.len() as nat) <= x_h3s_bytes(d@.len() as nat, 0)) by (nonlinear_arith)
                requires
                    x_open_datagram(d@.len()) == 0x4_0000 * d@.len() + 1,
                    x_conn(d@.len() as nat) == 0x4_0000 * d@.len() + 0x4_0000,
                    x_h3s_bytes(d@.len() as nat, 0) == 0x10_0000 * (d@.len() + 1) + x_h3s_call(0),
                    x_h3s_call(0) >= 0;
        }
        let (conn, failed) = match accept_conn::<C>(d, path, now, rand, tp, keys, Tracked(b)) {
            Some(c) => c,
            None => return None,
        };
        proof {
            lemma_asks();
        }
        let h3 = H::new(Tracked(b));
        tick(Tracked(b), 1);
        let pend = PendQ::new(Tracked(b));
        let ghost cv = conn.view();
        let ghost (c0, gf) = lemma_accept_witness(d@, path, now, rand@, *tp, keys.deep_view(), cv);
        let s = Self::around(conn, h3, pend, Ghost(d@), Ghost(path), Ghost(now), Ghost(rand@), Ghost(*tp), Ghost(keys.deep_view()), Ghost(c0), Ghost(gf));
        Some((s, failed))
    }
}

} // verus!

const _: () = assert!(core::mem::size_of::<PEntry>() <= PENTRY_BYTES);
const _: () = assert!(
    core::mem::size_of::<H3ServerG<crate::conn::Connection, h3::conn::H3Conn>>()
        <= core::mem::size_of::<crate::conn::Connection>() + core::mem::size_of::<h3::conn::H3Conn>() + H3S_OWN_BYTES
);
