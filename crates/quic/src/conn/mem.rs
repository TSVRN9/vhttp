//! T7 (CMEM-R1): the connection's memory, one term per field. `mem_len` destructures `Connection` with every field
//! named and no `..`, so a field added later fails to compile here until it gets a term (`_` for a field that owns no
//! heap memory). Each term is its component's own byte measure (counted at capacity where the buffer is reserved up
//! front), and `lemma_mem` bounds the sum by `conn_mem_cap` from the component lemmas. The pattern is meant to be
//! copied: a struct's `mem_len` is its own size plus one term per heap-owning field, and its lemma one call per term.
use super::*;
#[cfg(verus_keep_ghost)]
use crate::mem::{sum_of, lemma_sum_of_le};

verus! {

/// The `Connection` itself (rustc checks it, at the end of this file; headroom for fields to come).
pub const CONN_BYTES: usize = 8192;

/// A slot of `RecvPns`'s list of ranges.
pub const RANGE_BYTES: usize = 16;

/// A registered reset token's slot.
pub const TOKEN_BYTES: usize = 16;

/// A new `RecvPns`: its `RANGE_SLOTS` = 33 ranges.
pub open spec fn m_pns() -> nat {
    crate::ack_track::RANGE_SLOTS as nat * RANGE_BYTES as nat
}

/// A new `LocalCids`: the active IDs, those ever issued, the queue of the pending. Here and below rustc checks each size where
/// `mem_len` charges it.
pub open spec fn m_local_cids() -> nat {
    4 * crate::cid::LOCAL_ENTRY_BYTES as nat + 16 * crate::cid::EVER_ENTRY_BYTES as nat + 17 * crate::mem::U64_SLOT_BYTES as nat
}

/// A new `PeerCids`: the active IDs and the copy of the first, the owed and the unacknowledged retirements, and the evicted.
pub open spec fn m_peer_cids() -> nat {
    8 * crate::cid::PEER_ENTRY_BYTES as nat + crate::ask::m_cid() + (17 + 16) * crate::mem::U64_SLOT_BYTES as nat
        + 16 * RANGE_BYTES as nat + (9 + 8) * crate::mem::U64_SLOT_BYTES as nat
}

/// A new `Paths`: its slots and the first path.
pub open spec fn m_paths() -> nat {
    crate::path::MAX_PATHS as nat * crate::path::PATH_BYTES as nat + crate::ask::m_new_path()
}

/// The lists of the updates and of the events that a connection's calls return.
pub open spec fn m_updates() -> nat {
    super::log::CID_UPDATES_CAP as nat * crate::api::cost::CID_UPDATE_BYTES as nat
}

pub open spec fn m_events() -> nat {
    crate::streams::EV_CAP as nat * crate::api::cost::STREAM_EVENT_BYTES as nat
}

/// A new connection but for its recovery (`rec_new_ask`). The IDs copied besides those above: `from_first` 2, `fill_local_tp` 3,
/// the path's, two updates.
pub open spec fn m_conn_new() -> nat {
    8 * crate::ask::m_cid() + m_local_cids() + m_peer_cids() + m_paths() + 3 * m_pns() + 8 * TOKEN_BYTES as nat + m_updates() + m_events()
}

/// A CID update's payload buffer.
pub open spec fn cid_upd_heap(u: CidUpdate) -> nat {
    match u {
        CidUpdate::Add(v) => v@.len(),
        CidUpdate::Remove(v) => v@.len(),
        _ => 0,
    }
}

impl Connection {
    /// The bytes the connection holds: itself and every field's heap memory.
    pub closed spec fn mem_len(&self) -> nat {
        let Connection {
            now: _,
            hs_path: _,
            ids,
            local_tp,
            peer_tp,
            paths,
            lc,
            idle: _,
            hs_dl: _,
            recv_i,
            recv_h,
            recv_1,
            live_i: _,
            live_h: _,
            complete: _,
            crx_i,
            crx_h,
            crx_1,
            ctx_i,
            ctx_h,
            tls_left: _,
            streams,
            dead,
            events,
            local_cids,
            peer_cids,
            cid_updates,
            tokens_registered,
            issued_g: _,
            redraw_at: _,
            add_mark: _,
            od_add: _,
            routed_g: _,
            dirty_g: _,
            hs_done: _,
            spin: _,
            chal_used: _,
            pto_floor: _,
            pto_floor_at: _,
            out_log: _,
            rx_log: _,
            polled: _,
            tls_out: _,
            rs,
            pend: _,
        } = *self;
        CONN_BYTES as nat
            + ids@.odcid.len() + ids@.client_scid.len()
            + local_tp.mem_len() + match peer_tp {
                Some(t) => t.mem_len(),
                None => 0,
            }
            + paths.heap_bytes()
            + lc.heap_bytes()
            + (RANGE_BYTES as nat) * (recv_i.range_slots() + recv_h.range_slots() + recv_1.range_slots())
            + crx_i.heap_bytes() + crx_h.heap_bytes() + crx_1.heap_bytes()
            + ctx_i.heap_bytes() + ctx_h.heap_bytes()
            + match streams {
                Some(s) => s.heap_bytes(),
                None => 0,
            }
            + match dead {
                Some(d) => d.heap_bytes(),
                None => 0,
            }
            + (EV_CAP as nat) * (crate::api::cost::STREAM_EVENT_BYTES as nat) + ev_bytes(events@)
            + local_cids.heap_bytes()
            + peer_cids.heap_bytes()
            + (CID_UPDATES_CAP as nat) * (crate::api::cost::CID_UPDATE_BYTES as nat)
                + sum_of(cid_updates@, |u: CidUpdate| cid_upd_heap(u))
            + (TOKEN_BYTES as nat) * tokens_registered.cap()
            + rs.heap_bytes()
    }
}

/// The small tables' most: handshake CIDs, transport parameters, paths, close reason, ACK ranges, CIDs both ways,
/// the CID update payloads and the registered tokens.
pub open spec fn small_mem() -> nat {
    2 * (MAX_CID_LEN as nat) + (3 + 2) * (MAX_CID_LEN as nat) + crate::path::paths_mem() + 64 + 3 * (RANGE_BYTES as nat)
        * (RANGE_SLOTS as nat) + local_cids_mem() + peer_cids_mem() + (CID_UPDATES_CAP as nat) * (MAX_CID_LEN as nat)
        + (TOKEN_BYTES as nat) * (PEER_CID_CAP as nat)
}

/// A CRYPTO send context's most: its mirrored buffer at `CRYPTO_SEND_CAP` and a node per `FLOOR` bytes (plus
/// `MAX_FLUSH`) in its sets and in its teardown slot.
pub open spec fn ctx_mem() -> nat {
    2 * (crate::send_stream::CRYPTO_SEND_CAP as nat) + (crate::mem::U64_NODE_BYTES as nat) * 2 * ((
    crate::send_stream::CRYPTO_SEND_CAP as nat) / (crate::ranges::FLOOR as nat) + crate::ranges::MAX_FLUSH as nat)
}

/// The connection's bytes at most: itself, the small tables, three CRYPTO stores, two CRYPTO send contexts, the
/// streams (live or dead, never both: `wf_streams`) with the event queue's payloads (`dead_ev_ok`), its reservation, the CID update
/// queue's reservation and the recovery.
pub open spec fn conn_mem_sum() -> nat {
    CONN_BYTES as nat + small_mem() + 3 * (crate::crypto_stream::CRX_STORE_BYTES as nat) + 2 * ctx_mem() + (
    EV_CAP as nat) * (crate::api::cost::STREAM_EVENT_BYTES as nat) + (CID_UPDATES_CAP as nat) * (
    crate::api::cost::CID_UPDATE_BYTES as nat) + crate::recovery::spaces::rec_spaces_mem() + (STREAMS_MEM_CAP as nat)
}

impl Connection {
    /// The small tables' terms within `small_mem`.
    proof fn lemma_mem_small(&self)
        requires
            self.wf(),
        ensures
            self.ids@.odcid.len() + self.ids@.client_scid.len() <= 2 * (MAX_CID_LEN as nat),
            self.local_tp.mem_len() <= 3 * (MAX_CID_LEN as nat),
            (match self.peer_tp {
                Some(t) => t.mem_len(),
                None => 0,
            }) <= 2 * (MAX_CID_LEN as nat),
            self.paths.heap_bytes() <= crate::path::paths_mem(),
            self.lc.heap_bytes() <= 64,
            self.recv_i.range_slots() == RANGE_SLOTS,
            self.recv_h.range_slots() == RANGE_SLOTS,
            self.recv_1.range_slots() == RANGE_SLOTS,
            self.recv_i.range_count() <= MAX_ACK_RANGES,
            self.recv_h.range_count() <= MAX_ACK_RANGES,
            self.recv_1.range_count() <= MAX_ACK_RANGES,
            self.local_cids.heap_bytes() <= local_cids_mem(),
            self.peer_cids.heap_bytes() <= peer_cids_mem(),
            sum_of(self.cid_updates@, |u: CidUpdate| cid_upd_heap(u)) <= (CID_UPDATES_CAP as nat) * (
            MAX_CID_LEN as nat),
            self.tokens_registered.cap() == PEER_CID_CAP,
            self.tokens_registered@.len() <= PEER_CID_CAP,
    {
        reveal(parts::wf_parts);
        reveal(parts::wf_cidq);
        reveal(parts::wf_pn);
        self.paths.lemma_heap();
        self.lc.lemma_heap();
        self.recv_i.lemma_wf();
        self.recv_h.lemma_wf();
        self.recv_1.lemma_wf();
        self.local_cids.lemma_heap();
        self.peer_cids.lemma_heap();
        self.lemma_cid_upd_len();
        let q = self.cid_updates@;
        assert forall|i: int| 0 <= i < q.len() implies (|u: CidUpdate| cid_upd_heap(u))(#[trigger] q[i])
            <= MAX_CID_LEN as nat by {}
        lemma_sum_of_le(q, |u: CidUpdate| cid_upd_heap(u), MAX_CID_LEN as nat);
        assert(q.len() * (MAX_CID_LEN as nat) <= (CID_UPDATES_CAP as nat) * (MAX_CID_LEN as nat)) by (nonlinear_arith)
            requires
                q.len() <= CID_UPDATES_CAP,
        ;
    }

    /// The CRYPTO streams and send contexts within a store each and `ctx_mem` each.
    proof fn lemma_mem_crypto(&self)
        requires
            self.wf(),
        ensures
            self.crx_i.heap_bytes() <= crate::crypto_stream::CRX_STORE_BYTES,
            self.crx_h.heap_bytes() <= crate::crypto_stream::CRX_STORE_BYTES,
            self.crx_1.heap_bytes() <= crate::crypto_stream::CRX_STORE_BYTES,
            self.ctx_i.heap_bytes() <= ctx_mem(),
            self.ctx_h.heap_bytes() <= ctx_mem(),
    {
        reveal(parts::wf_parts);
        reveal(crate::crx::crx_ok);
        reveal(ctxs_done);
        self.crx_i.lemma_heap_bytes();
        self.crx_h.lemma_heap_bytes();
        self.crx_1.lemma_heap_bytes();
        lemma_ctx_mem(self.ctx_i);
        lemma_ctx_mem(self.ctx_h);
    }

    /// The live streams or the dead ones, never both, and the queued events' payloads, within `STREAMS_MEM_CAP`.
    proof fn lemma_mem_streams(&self)
        requires
            self.wf(),
        ensures
            (match self.streams {
                Some(s) => s.heap_bytes(),
                None => 0,
            }) + (match self.dead {
                Some(d) => d.heap_bytes(),
                None => 0,
            }) + ev_bytes(self.events@) <= STREAMS_MEM_CAP as nat,
    {
        reveal(parts::wf_streams);
        reveal(parts::wf_ev);
        if let Some(s) = self.streams {
            s.lemma_heap_ev_bytes(event_views(self.events@));
        }
    }

    /// T7: the memory bound (`ConnApi::lemma_wf`): every term within its component's cap.
    pub proof fn lemma_mem(&self)
        requires
            self.wf(),
        ensures
            self.mem_len() <= crate::api::cost::conn_mem_cap(),
    {
        self.lemma_mem_small();
        self.lemma_mem_crypto();
        self.lemma_mem_streams();
        self.lemma_ev_bytes();
        reveal(parts::wf_pn);
        self.rs.lemma_heap();
        lemma_conn_mem_sum();
    }

    /// T7: before the peer's transport parameters there is no stream, live or dead, and no event (`wf_ev`): the
    /// streams' share of the cap is free (the glue's parser of those parameters fits in it).
    pub proof fn lemma_mem_early(&self)
        requires
            self.wf(),
            !self.peer_tp_known_spec(),
        ensures
            self.mem_len() + STREAMS_MEM_CAP <= crate::api::cost::conn_mem_cap(),
    {
        self.lemma_mem_small();
        self.lemma_mem_crypto();
        self.lemma_ev_bytes();
        reveal(parts::wf_ev);
        reveal(parts::wf_pn);
        self.rs.lemma_heap();
        assert(crate::streams::ev_bytes(self.events@) == 0);
        lemma_conn_mem_sum();
    }
}

/// The most a droppable connection's drop visits and frees (`Connection::lemma_drop_work`): the recovery's FIFO and
/// records, the event and CID update queues' slots, and the small tables. No term depends on what a peer sent.
pub const CONN_DROP: u64 = 0x1000;

impl Connection {
    /// What dropping the connection visits and frees, one term per field as in `mem_len` (no `..`, here and in the
    /// `drop_work` of each struct it owns, so a new field fails to compile until it has a term): 1 per buffer or node freed and, where the elements own memory, 1 per slot
    /// visited (`cap() + 1`). A store or stream table counts by its bytes, at least one per block freed; a droppable
    /// connection has none.
    pub closed spec fn drop_work(&self) -> nat {
        let Connection {
            now: _,
            hs_path: _,
            ids,
            local_tp,
            peer_tp,
            paths,
            lc,
            idle: _,
            hs_dl: _,
            recv_i,
            recv_h,
            recv_1,
            live_i: _,
            live_h: _,
            complete: _,
            crx_i,
            crx_h,
            crx_1,
            ctx_i,
            ctx_h,
            tls_left: _,
            tls_out: _,
            streams,
            dead,
            events,
            local_cids,
            peer_cids,
            cid_updates,
            tokens_registered: _,
            issued_g: _,
            redraw_at: _,
            add_mark: _,
            od_add: _,
            routed_g: _,
            dirty_g: _,
            hs_done: _,
            spin: _,
            chal_used: _,
            pto_floor: _,
            pto_floor_at: _,
            out_log: _,
            rx_log: _,
            polled: _,
            rs,
            pend: _,
        } = *self;
        ids.drop_work()
            + local_tp.drop_work()
            + match peer_tp {
                Some(t) => t.drop_work(),
                None => 0,
            }
            + paths.drop_work()
            + lc.drop_work()
            + recv_i.drop_work() + recv_h.drop_work() + recv_1.drop_work()
            + crx_i.heap_bytes() + crx_h.heap_bytes() + crx_1.heap_bytes()
            // `ctx_*`: the queue's buffer and a node per range or piece.
            + (1 + ctx_i.ranges_held() + ctx_i.td_nodes()) + (1 + ctx_h.ranges_held() + ctx_h.td_nodes())
            + match streams {
                Some(s) => s.heap_bytes(),
                None => 0,
            }
            + match dead {
                Some(d) => d.heap_bytes(),
                None => 0,
            }
            + (EV_CAP as nat + 1 + ev_bytes(events@))
            + local_cids.drop_work()
            + peer_cids.drop_work()
            // `cid_updates`: its slots and its buffer, and a payload buffer per update queued.
            + (CID_UPDATES_CAP as nat + 1 + cid_updates@.len())
            // `tokens_registered`.
            + 1
            + rs.drop_work()
    }

    /// A droppable connection's drop is within `CONN_DROP`, whatever the connection did: its stores, streams and send
    /// contexts are empty (`closed_retired`, `td_pending`), so what is left is the tables at their caps.
    pub(super) proof fn lemma_drop_work(&self)
        requires
            self.wf(),
            self.closed_retired(),
            !self.td_pending(),
            self.updates_spec().len() == 0,
        ensures
            self.drop_work() <= CONN_DROP,
    {
        reveal(parts::wf_parts);
        reveal(parts::wf_pn);
        reveal(parts::wf_cidq);
        reveal(crate::crx::crx_ok);
        reveal(Connection::closed_retired);
        reveal(Connection::td_pending);
        reveal(Connection::crypto_td_total);
        reveal(Connection::crypto_held);
        reveal(Connection::crx_spec);
        reveal(Connection::updates_spec);
        assert(self.crypto_held(PacketKind::Initial) == self.crx_i.held_spec());
        assert(self.crypto_held(PacketKind::Handshake) == self.crx_h.held_spec());
        assert(self.crypto_held(PacketKind::OneRtt) == self.crx_1.held_spec());
        self.crx_i.lemma_heap_empty();
        self.crx_h.lemma_heap_empty();
        self.crx_1.lemma_heap_empty();
        assert(self.events@ =~= Seq::<StreamEvent>::empty());
        assert(ev_bytes(Seq::<StreamEvent>::empty()) == 0) by {
            assert(event_views(Seq::<StreamEvent>::empty()) =~= Seq::<SpecStreamEvent>::empty());
        }
        self.ids.lemma_drop_work();
        self.paths.lemma_drop_work();
        self.lc.lemma_drop_work();
        self.recv_i.lemma_drop_work();
        self.recv_h.lemma_drop_work();
        self.recv_1.lemma_drop_work();
        self.local_cids.lemma_drop_work();
        self.peer_cids.lemma_drop_work();
        self.rs.lemma_heap();
        assert(CID_UPDATES_CAP == 18) by (compute_only);
    }
}

/// The teardown steps a connection has left at most (`Connection::td_units`): three CRYPTO slots of `crx_td_max`, two
/// send contexts of 268 ranges, and the dead streams' `dead_units_max`.
pub open spec fn td_units_max() -> nat {
    0x4_1000
}

impl Connection {
    pub(super) proof fn lemma_td_units(&self)
        requires
            self.wf(),
        ensures
            self.td_units() <= td_units_max(),
            self.td_pending() ==> self.td_units() >= 1,
    {
        reveal(parts::wf_parts);
        reveal(parts::wf_streams);
        reveal(crate::crx::crx_ok);
        reveal(ctxs_done);
        self.crx_i.lemma_td_nodes();
        self.crx_h.lemma_td_nodes();
        self.crx_1.lemma_td_nodes();
        lemma_ctx_nodes(self.ctx_i);
        lemma_ctx_nodes(self.ctx_h);
        if let Some(d) = self.dead {
            d.lemma_units();
        }
        assert(crate::streams::dead_units_max() == 228550) by (compute_only);
    }
}

/// A CRYPTO send context's teardown slot holds at most 268 nodes.
proof fn lemma_ctx_nodes(p: SendStream)
    requires
        p.wf(),
        p.cap_spec() == crate::send_stream::CRYPTO_SEND_CAP,
    ensures
        p.td_nodes() <= 268,
{
    p.lemma_heap();
    let f = crate::ranges::FLOOR as int;
    vstd::arithmetic::div_mod::lemma_div_is_ordered(p.td_window() as int, p.cap_spec() as int, f);
    assert(67584int / 256 == 264) by (compute_only);
}

/// A CRYPTO send context at `CRYPTO_SEND_CAP` holds at most `ctx_mem`.
proof fn lemma_ctx_mem(p: SendStream)
    requires
        p.wf(),
        p.cap_spec() == crate::send_stream::CRYPTO_SEND_CAP,
    ensures
        p.heap_bytes() <= ctx_mem(),
{
    p.lemma_heap();
    let f = crate::ranges::FLOOR as int;
    vstd::arithmetic::div_mod::lemma_div_is_ordered(p.peak_spec() as int, p.cap_spec() as int, f);
    vstd::arithmetic::div_mod::lemma_div_is_ordered(p.td_window() as int, p.cap_spec() as int, f);
    assert((crate::send_stream::CRYPTO_SEND_CAP as nat) / (crate::ranges::FLOOR as nat) == 264) by (compute_only);
    assert(p.capacity_spec() <= 2 * (crate::send_stream::CRYPTO_SEND_CAP as nat));
    assert(p.ranges_held() <= 268);
    assert(p.td_nodes() <= 268);
    assert(p.heap_bytes() == p.capacity_spec() + 40 * (p.ranges_held() + p.td_nodes()));
    assert(2 * (crate::send_stream::CRYPTO_SEND_CAP as nat) == 135168);
    assert(p.heap_bytes() <= 156608);
    lemma_ctx_mem_value();
}

proof fn lemma_ctx_mem_value()
    ensures
        ctx_mem() == 156608,
{
    assert(ctx_mem() == 156608) by (compute_only);
}

/// The sum's value, within the cap.
pub proof fn lemma_conn_mem_sum()
    ensures
        conn_mem_sum() <= crate::api::cost::conn_mem_cap(),
{
    assert(small_mem() == 11316) by (compute_only);
    assert(ctx_mem() == 156608) by (compute_only);
    assert(crate::recovery::spaces::rec_spaces_mem() == 786432) by (compute_only);
    assert(CID_UPDATES_CAP == 18) by (compute_only);
    assert(conn_mem_sum() == 2155441 + 2280648) by (compute_only);
    crate::api::cost::lemma_conn_cost_values();
}

} // verus!

const _: () = assert!(core::mem::size_of::<Connection>() <= CONN_BYTES);
const _: () = assert!(core::mem::size_of::<<(u64, u64) as byteq::capvec::Elem>::S>() <= RANGE_BYTES);
const _: () = assert!(core::mem::size_of::<<[u8; 16] as byteq::capvec::Elem>::S>() <= TOKEN_BYTES);
