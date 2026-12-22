//! T7 (CONN-MEM): the bytes the stream map holds: its cells, reserved whole when the map is made (`MAP_BYTES`), and per
//! entry its receiving part's ring (the slot vector
//! at its capacity and each allocated page's box and buffer, `RecvStream::heap_bytes`) and its sending part's queue
//! buffer and range nodes (`SendStream::heap_bytes`). `Streams::wf` bounds the sum through the sums it already keeps:
//! the pages within the connection window plus two per entry, the send reservations within `MAX_SEND_BUFFER`.
//! `DeadStreams` carries the bound from `into_dead` on, and `reap` never raises an entry's bytes.
use super::*;

verus! {

/// An entry's cell in the map's slab: its links, its value's slot and its place in the free stack (checked by rustc
/// below).
pub const ENTRY_NODE_BYTES: usize = 568;

/// A pending set's cell (checked by rustc below; ruling POLLC-R1).
pub const IX_NODE_BYTES: usize = 32;

/// What the map reserves per possible entry: its cell and one in each pending set.
pub const ENTRY_BYTES: usize = ENTRY_NODE_BYTES + 3 * IX_NODE_BYTES;

/// The map's cells, `max_entries()` of `ENTRY_BYTES`, held from `Streams::new` to the map's drop.
pub const MAP_BYTES: usize = 73_704;

/// The most bytes the entry map holds (`lemma_streams_mem_cap`): per possible entry its node and pending-set nodes, a full slot vector and
/// `2 · MAX_FLUSH` send nodes; the pages of the connection window plus two per entry; three eighths of
/// `MAX_SEND_BUFFER`.
pub const STREAMS_MEM_CAP: usize = 2_147_848;

/// `STREAMS_MEM_CAP`'s derivation.
pub proof fn lemma_streams_mem_cap()
    ensures
        MAP_BYTES as nat == max_entries() * (ENTRY_BYTES as nat),
        STREAMS_MEM_CAP as nat == MAP_BYTES as nat + max_entries() * ((NP_MAX * SLOT_BYTES + 320) as nat) + ((
        crate::ring::LOCAL_MAX_DATA as nat) + 2 * (PAGE as nat) * max_entries()) / (PAGE as nat) * page_bytes() + 3
            * (MAX_SEND_BUFFER as nat) / 8,
{
    assert(MAX_SEND_BUFFER == 0x10_0000) by (compute_only);
    assert(MAP_BYTES as nat == max_entries() * (ENTRY_BYTES as nat)) by (compute_only);
    assert(STREAMS_MEM_CAP as nat == MAP_BYTES as nat + 111nat * (258 * 8 + 320) + (0x10_0000nat + 2 * 256 * 111) / 256 * (72 + 256)
        + 3 * 0x10_0000nat / 8) by (compute_only);
}

/// The bytes an entry's parts hold: its receiving part's and its sending part's (its cells are `MAP_BYTES`').
pub(super) open spec fn ent_bytes(e: Entry) -> nat {
    let Entry { id: _, recv, send, queued: _, released: _ } = e;
    let rh: nat = match recv {
        Some(r) => r.heap_bytes(),
        None => 0,
    };
    let sh: nat = match send {
        Some(p) => p.heap_bytes(),
        None => 0,
    };
    rh + sh
}

/// The entries' bytes.
pub(super) open spec fn ents_bytes(s: Seq<Entry>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        ents_bytes(s.drop_last()) + ent_bytes(s.last())
    }
}

/// An entry's parts are well formed (what `entry_ok` and `dead_ok` both give).
pub(super) open spec fn parts_wf(e: Entry) -> bool {
    &&& e.recv matches Some(r) ==> r.wf()
    &&& e.send matches Some(p) ==> p.wf()
}

/// One entry's parts: a full slot vector and `2 · MAX_FLUSH` send nodes, `page_bytes()` per `PAGE` of its pages and
/// three eighths of its reservation.
proof fn lemma_ent_bytes(e: Entry)
    requires
        parts_wf(e),
    ensures
        256 * ent_bytes(e) <= 256 * ((NP_MAX * SLOT_BYTES + 320) as nat) + page_bytes() * val(e, 3)
            + 96 * val(e, 9),
        0 <= val(e, 3),
        0 <= val(e, 9),
{
    let rh: nat = match e.recv {
        Some(r) => r.heap_bytes(),
        None => 0,
    };
    let sh: nat = match e.send {
        Some(p) => p.heap_bytes(),
        None => 0,
    };
    if let Some(r) = e.recv {
        RecvStream::lemma_heap_bytes(&r);
    }
    if let Some(p) = e.send {
        SendStream::lemma_heap_bytes(&p);
    }
    assert(256 * rh <= 256 * 2064 + page_bytes() * val(e, 3));
    assert(8 * sh <= 3 * val(e, 9) + 2560);
}

/// The sum: `n` entries' constants, `page_bytes()` per `PAGE` of `sum(s, 3)`, three eighths of `sum(s, 9)`.
pub(super) proof fn lemma_ents_bytes(s: Seq<Entry>)
    requires
        forall|k: int| 0 <= k < s.len() ==> parts_wf(#[trigger] s[k]),
    ensures
        256 * ents_bytes(s) <= 256 * s.len() * ((NP_MAX * SLOT_BYTES + 320) as nat) + page_bytes()
            * sum(s, 3) + 96 * sum(s, 9),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies parts_wf(#[trigger] p[k]) by {
            assert(p[k] == s[k]);
        }
        lemma_ents_bytes(p);
        assert(s.last() == s[s.len() - 1]);
        lemma_ent_bytes(s.last());
        let c = (NP_MAX * SLOT_BYTES + 320) as nat;
        assert(256 * p.len() * c + 256 * c == 256 * s.len() * c) by (nonlinear_arith)
            requires
                p.len() + 1 == s.len(),
        ;
        assert(page_bytes() * sum(p, 3) + page_bytes() * val(s.last(), 3) == page_bytes() * sum(s, 3)) by (
        nonlinear_arith)
            requires
                sum(s, 3) == sum(p, 3) + val(s.last(), 3),
        ;
    }
}

pub(super) proof fn lemma_ents_bytes_update(s: Seq<Entry>, i: int, e: Entry)
    requires
        0 <= i < s.len(),
    ensures
        ents_bytes(s.update(i, e)) == ents_bytes(s) - ent_bytes(s[i]) + ent_bytes(e),
    decreases s.len(),
{
    let t = s.update(i, e);
    if i == s.len() - 1 {
        assert(t.drop_last() =~= s.drop_last());
    } else {
        assert(t.drop_last() =~= s.drop_last().update(i, e));
        lemma_ents_bytes_update(s.drop_last(), i, e);
    }
}

pub(super) proof fn lemma_ents_bytes_remove(s: Seq<Entry>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        ents_bytes(s.remove(i)) == ents_bytes(s) - ent_bytes(s[i]),
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.remove(i) =~= s.drop_last());
    } else {
        assert(s.remove(i).drop_last() =~= s.drop_last().remove(i));
        assert(s.remove(i).last() == s.last());
        lemma_ents_bytes_remove(s.drop_last(), i);
    }
}

impl Streams {
    /// T7: the bytes the entry map holds.
    pub closed spec fn heap_bytes(&self) -> nat {
        // CMEM-R1: every field named; the entry map's bytes are its cells' and its entries' (`ent_bytes` names an entry's fields).
        let Streams {
            ids: _,
            entries,
            conn_recv: _,
            conn_counted: _,
            conn_send: _,
            rx_conn: _,
            rx_bidi: _,
            rx_uni: _,
            tx_bidi: _,
            tx_uni: _,
            failed: _,
            rtr: _,
            removed: _,
            resets: _,
            fins: _,
            released: _,
            gone: _,
            tx_gone: _,
            q: _,
            cursor: _,
        } = *self;
        MAP_BYTES as nat + ents_bytes(entries@)
    }

    /// The rings and the events queued from them share the connection window: a byte handed to an event has left its
    /// ring and keeps its credit until the application takes it (H34F-R15).
    pub proof fn lemma_heap_ev_bytes(&self, q: Seq<SpecStreamEvent>)
        requires
            self.wf(),
            ev_match(*self, q),
        ensures
            self.heap_bytes() + sev_bytes(q) <= STREAMS_MEM_CAP as nat,
    {
        lemma_ev_bytes_match(*self, q);
        self.lemma_ents_unpolled_cap();
    }

    /// The entry map's bytes are within `STREAMS_MEM_CAP`, in terms of the entries (for `into_dead`).
    pub(super) proof fn lemma_ents_bytes_cap(&self)
        requires
            self.wf(),
        ensures
            self.heap_bytes() == MAP_BYTES as nat + ents_bytes(self.entries@),
            MAP_BYTES as nat + ents_bytes(self.entries@) <= STREAMS_MEM_CAP as nat,
    {
        self.lemma_ents_unpolled_cap();
    }

    /// The entries' bytes and the queued events' payloads.
    proof fn lemma_ents_unpolled_cap(&self)
        requires
            self.wf(),
        ensures
            0 <= self.rx_unpolled(),
            MAP_BYTES as nat + ents_bytes(self.entries@) + self.rx_unpolled() <= STREAMS_MEM_CAP as nat,
    {
        self.lemma_wf();
        lemma_entries_bound(*self);
        reveal(wf_limits);
        reveal(wf_flow);
        reveal(wf_send_buf);
        reveal(wf_entries);
        let s = self.entries@;
        assert forall|k: int| 0 <= k < s.len() implies parts_wf(#[trigger] s[k]) by {
            assert(entry_ok(s[k], self.rx_bidi, self.rx_uni));
        }
        lemma_ents_bytes(s);
        lemma_streams_mem_cap();
        let c = (NP_MAX * SLOT_BYTES + 320) as nat;
        let w = self.conn_recv_spec().window_spec() as nat;
        assert(w <= 0x10_0000);
        assert(MAX_SEND_BUFFER == 0x10_0000) by (compute_only);
        let u = self.rx_unpolled();
        self.conn_recv_spec().lemma_wf();
        assert(self.rx_buffered() + u <= w) by {
            assert(self.conn_counted_spec() <= self.conn_recv_spec().limit_spec());
        }
        assert(sum(s, 3) <= w - u + 2 * 256 * s.len());
        assert(256 * (ents_bytes(s) + u) <= 256 * (STREAMS_MEM_CAP as nat - MAP_BYTES as nat)) by (nonlinear_arith)
            requires
                256 * ents_bytes(s) <= 256 * s.len() * c + page_bytes() * sum(s, 3) + 96 * sum(s, 9),
                c == 2384,
                page_bytes() == 328,
                s.len() <= 111,
                0 <= u,
                0 <= sum(s, 3) <= w - u + 2 * 256 * s.len(),
                w <= 0x10_0000,
                0 <= sum(s, 9) <= 0x10_0000,
                STREAMS_MEM_CAP == 2_147_848,
                MAP_BYTES == 73_704,
        ;
    }
}

} // verus!

// T7: the cells' sizes, as `MAP_BYTES` counts them.
const _: () = assert!(byteq::avl::slab::LINK_BYTES + core::mem::size_of::<byteq::capvec::Slot<Entry>>() <= ENTRY_NODE_BYTES);
const _: () = assert!(byteq::avl::slab::LINK_BYTES + core::mem::size_of::<byteq::capvec::Slot<()>>() <= IX_NODE_BYTES);
