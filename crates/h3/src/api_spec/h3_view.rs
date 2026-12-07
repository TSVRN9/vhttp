//! `SpecH3`: an HTTP/3 connection's view, the values of `H3Conn`'s spec accessors (`closed`, `ctrl_bytes`,
//! `goaways`, `highest_accepted`, `peer_max_field_section`, `req_state`, `req_hist`, `buffered_of`, `uni_known`,
//! `uni_hist`, `uni_seen`), so `H3Conn`'s call specs read the same over it. The accessors below have `H3Conn`'s names
//! and bodies over these fields.
use vstd::prelude::*;

use crate::conn::ReqState;
use crate::request::SpecReqEvent;
use crate::uni::{SeenUni, SpecUniEvent};

verus! {

pub struct SpecH3 {
    pub closed: bool,
    /// Every byte we have written on our control stream (stream 3).
    pub ctrl: Seq<u8>,
    /// The GOAWAY IDs we have sent, in order.
    pub goaways: Seq<u64>,
    pub highest: Option<u64>,
    pub peer_fs: Option<u64>,
    /// The tracked request streams' states.
    pub rstate: Map<u64, ReqState>,
    /// Per request stream: its bytes, its events, its trailers' fields.
    pub rhist: Map<u64, (Seq<u8>, Seq<SpecReqEvent>, Seq<(Seq<u8>, Seq<u8>)>)>,
    /// The bytes a stream's machine holds from earlier calls (the cost's `F` term).
    pub buffered: Map<u64, nat>,
    /// The tracked peer uni streams.
    pub uset: Set<u64>,
    pub uhist: Map<u64, (Seq<u8>, SeenUni, Seq<SpecUniEvent>)>,
    pub seen: SeenUni,
}

impl SpecH3 {
    pub open spec fn v_closed(&self) -> bool {
        self.closed
    }

    pub open spec fn v_ctrl_bytes(&self) -> Seq<u8> {
        self.ctrl
    }

    pub open spec fn v_goaways(&self) -> Seq<u64> {
        self.goaways
    }

    pub open spec fn v_highest_accepted(&self) -> Option<u64> {
        self.highest
    }

    pub open spec fn v_peer_max_field_section(&self) -> Option<u64> {
        self.peer_fs
    }

    pub open spec fn v_req_state(&self, id: u64) -> Option<ReqState> {
        if self.rstate.contains_key(id) {
            Some(self.rstate[id])
        } else {
            None
        }
    }

    /// The connection tracks request stream `id` (it may be finished or abandoned).
    pub open spec fn v_req_known(&self, id: u64) -> bool {
        self.v_req_state(id) is Some
    }

    /// Request stream `id` is still being received and processed.
    pub open spec fn v_req_receiving(&self, id: u64) -> bool {
        match self.v_req_state(id) {
            Some(s) => s.receiving,
            None => false,
        }
    }

    /// Request stream `id` had its head delivered and has no response yet.
    pub open spec fn v_req_respondable(&self, id: u64) -> bool {
        match self.v_req_state(id) {
            Some(s) => s.head && s.send_open,
            None => false,
        }
    }

    /// Request stream `id` may still be given its one final response (`H3Conn::req_answerable`).
    pub open spec fn v_req_answerable(&self, id: u64) -> bool {
        match self.v_req_state(id) {
            Some(s) => s.head && s.send_open && !s.resp_open,
            None => false,
        }
    }

    /// Request stream `id`'s response head was sent and its body is still open (`H3Conn::req_body_open`).
    pub open spec fn v_req_body_open(&self, id: u64) -> bool {
        match self.v_req_state(id) {
            Some(s) => s.send_open && s.resp_open,
            None => false,
        }
    }

    pub open spec fn v_req_hist(&self, id: u64) -> (Seq<u8>, Seq<SpecReqEvent>, Seq<(Seq<u8>, Seq<u8>)>) {
        self.rhist[id]
    }

    pub open spec fn v_buffered_of(&self, id: u64) -> nat {
        if self.buffered.contains_key(id) {
            self.buffered[id]
        } else {
            0
        }
    }

    /// The connection tracks peer uni stream `id`.
    pub open spec fn v_uni_known(&self, id: u64) -> bool {
        self.uset.contains(id)
    }

    pub open spec fn v_uni_hist(&self, id: u64) -> (Seq<u8>, SeenUni, Seq<SpecUniEvent>) {
        self.uhist[id]
    }

    pub open spec fn v_uni_seen(&self) -> SeenUni {
        self.seen
    }

    /// The tracked request streams' count (ruling G1: bounded by the transport's stream credit).
    pub open spec fn v_req_count(&self) -> nat {
        self.rstate.dom().len()
    }

    /// The tracked peer uni streams' count (ruling G1).
    pub open spec fn v_uni_count(&self) -> nat {
        self.uset.len()
    }
}

} // verus!
