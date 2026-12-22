//! Test support: plain accessors behind the `test-support` feature (TRUSTED.md: Verus models `Vec` length, not capacity).

use super::*;

impl Connection {
    /// Test support: the allocated capacity of space `k`'s CRYPTO buffers. Verus models `Vec`
    /// length, not capacity (TRUSTED.md).
    #[doc(hidden)]
    pub fn crypto_capacity(&self, k: PacketKind) -> usize {
        let (c, tx) = match k {
            PacketKind::Initial => (self.crx_i.capacities(), self.ctx_i.buf_capacity()),
            PacketKind::Handshake => (self.crx_h.capacities(), self.ctx_h.buf_capacity()),
            PacketKind::OneRtt => (self.crx_1.capacities(), 0),
        };
        c.0.saturating_add(c.1).saturating_add(tx)
    }

    /// Test support: the stream event queue's allocated capacity (H34F-R15: reserved once at `EV_CAP`, kept across
    /// polls). Verus models `Vec` length, not capacity (TRUSTED.md).
    #[doc(hidden)]
    pub fn events_capacity(&self) -> usize {
        self.events.capacity()
    }

    /// Test support: the CID update queue's allocated capacity (reserved once at
    /// `CID_UPDATES_CAP`, kept across polls).
    #[doc(hidden)]
    pub fn cid_updates_capacity(&self) -> usize {
        self.cid_updates.capacity()
    }

    /// Test support: stream `id`'s acked, lost and in-flight send-range counts (3d Task 1, 9b2 Task 8a).
    #[doc(hidden)]
    pub fn send_range_counts(&self, id: u64) -> Option<(usize, usize, usize)> {
        self.streams.as_ref().and_then(|s| s.send_range_counts(id))
    }

    /// Test support: stream `id`'s send bytes buffered (9b2 Task 8a).
    #[doc(hidden)]
    pub fn send_buffered(&self, id: u64) -> Option<usize> {
        self.streams.as_ref().and_then(|s| s.send_buffered(id))
    }

    /// Test support: the amplification budget of `q`, None when absent (the only reading of a
    /// path's receive count before `poll_transmit` exists).
    #[doc(hidden)]
    pub fn path_budget(&self, q: PathId) -> Option<u64> {
        self.paths.index(q).map(|_| self.paths.budget(q))
    }

    /// Test support: the bytes path `q`'s congestion window and the burst limit leave (RFC 9002 §7, §7.7).
    #[doc(hidden)]
    pub fn send_room(&self, q: PathId, bud: Tracked<&mut Budget>) -> u64 {
        self.rs.rec().window_room(slot_of(q), bud)
    }
}
