//! Struct frames (G2, ConnApi's per-op frames) of steps called from many places: each names the fields a step may
//! write, opaque so a caller that never reads it keeps a small context (rlimit); a caller composing frames reveals it.

use super::*;

verus! {

impl Connection {
    /// `discard_b`: a non-1-RTT space's own state, the CID update queue and the recoveries.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_discard(o: Connection, c: Connection) -> bool {
        c == (Connection {
            live_i: c.live_i,
            live_h: c.live_h,
            sent_i: c.sent_i,
            sent_h: c.sent_h,
            crx_i: c.crx_i,
            crx_h: c.crx_h,
            ctx_i: c.ctx_i,
            ctx_h: c.ctx_h,
            recv_i: c.recv_i,
            recv_h: c.recv_h,
            cid_updates: c.cid_updates,
            recovery: c.recovery,
            rs: c.rs,
            ..o
        })
    }

    /// `issue_cids`: the local CID table and its update queue.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_cids(o: Connection, c: Connection) -> bool {
        c == (Connection { local_cids: c.local_cids, cid_updates: c.cid_updates, ..o })
    }

    /// `hold_dcid`, `fresh_dcid`: the paths and the peer's CIDs.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_dcid(o: Connection, c: Connection) -> bool {
        c == (Connection { paths: c.paths, peer_cids: c.peer_cids, ..o })
    }

    /// `fail_paths`, `fall_back`, `fall_back_to`: `moved_dcid`'s fields and a silent close.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_paths(o: Connection, c: Connection) -> bool {
        c == (Connection { paths: c.paths, peer_cids: c.peer_cids, lc: c.lc, streams: c.streams, dead: c.dead, ..o })
    }

    /// `timeout_phase`: the lifecycle and a burial.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_phase(o: Connection, c: Connection) -> bool {
        c == (Connection { lc: c.lc, streams: c.streams, dead: c.dead, ..o })
    }

    /// The stamp: only `now`.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_stamp(o: Connection, c: Connection) -> bool {
        c == (Connection { now: c.now, ..o })
    }

    /// `timeout_open_b`: the timers on `rs` and `issue_cids`.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_open(o: Connection, c: Connection) -> bool {
        c == (Connection { rs: c.rs, local_cids: c.local_cids, cid_updates: c.cid_updates, ..o })
    }

    /// `on_timeout_body_b`: every step's fields, and the stamp.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_timeout(o: Connection, c: Connection) -> bool {
        c == (Connection {
            now: c.now,
            lc: c.lc,
            streams: c.streams,
            dead: c.dead,
            paths: c.paths,
            peer_cids: c.peer_cids,
            rs: c.rs,
            local_cids: c.local_cids,
            cid_updates: c.cid_updates,
            ..o
        })
    }
}

} // verus!
