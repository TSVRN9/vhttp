//! `impl H3ServerApi for H3ServerG<C, H>` (fill H3-4): every method is the inherent one of the same
//! name (h3s_glue.rs, h3s_rx.rs, h3s_send.rs, h3s_drive.rs), which carries the trait's exact signature and ensures.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::aead::KeyPair;
use crate::api::conn::ConnApi;
use crate::api_spec::h3s_view::SpecH3Server;
use crate::conn::RAND_LEN;
use crate::datagram::{OutDatagram, PathId, PlainPacket};
use crate::h3_server_api::SendError;
use crate::h3_server_api::*;
use crate::h3s_event::AppEvent;
use crate::h3s_glue::H3ServerG;
use crate::lifecycle::Phase;
use crate::payload::PacketKind;
use crate::route::CidUpdate;
use crate::tp::TransportParams;
use byteq::budget::Budget;
use byteq::capvec::CapVec;
use h3::api::H3Api;
use h3::message::Response;

verus! {

impl<C: ConnApi, H: H3Api> H3ServerApi for H3ServerG<C, H> {
    open spec fn view(&self) -> SpecH3Server {
        H3ServerG::<C, H>::view(self)
    }

    open spec fn wf(&self) -> bool {
        H3ServerG::<C, H>::wf(self) && H3ServerG::<C, H>::live(self)
    }

    open spec fn mem_len(&self) -> nat {
        H3ServerG::<C, H>::mem_len(self)
    }

    open spec fn capped() -> bool {
        C::capped()
    }

    proof fn lemma_capped() {
        C::lemma_capped();
    }

    proof fn lemma_wf(&self) {
        H3ServerG::<C, H>::lemma_wf(self)
    }

    proof fn lemma_mem_early(&self) {
        H3ServerG::<C, H>::lemma_mem_early(self)
    }

    fn accept(
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        tp: &TransportParams,
        keys: &[Option<KeyPair>; 3],
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Option<Self>) {
        match H3ServerG::<C, H>::accept(d, path, now, rand, tp, keys, Tracked(b)) {
            Some((s, _)) => Some(s),
            None => None,
        }
    }

    fn receive(
        &mut self,
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        keys: &[Option<KeyPair>; 3],
        Tracked(b): Tracked<&mut Budget>,
    ) {
        H3ServerG::<C, H>::receive(self, d, path, now, rand, keys, Tracked(b))
    }

    fn refeed(
        &mut self,
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        keys: &[Option<KeyPair>; 3],
        Tracked(b): Tracked<&mut Budget>,
    ) {
        H3ServerG::<C, H>::refeed(self, d, path, now, rand, keys, Tracked(b))
    }

    fn on_datagram(
        &mut self,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: CapVec<AppEvent>) {
        H3ServerG::<C, H>::on_datagram(self, path, datagram_len, packets, error, now, rand, Tracked(b))
    }

    fn pump(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<AppEvent>) {
        H3ServerG::<C, H>::pump(self, Tracked(b))
    }

    fn transmit(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: Option<OutDatagram>) {
        H3ServerG::<C, H>::transmit(self, now, Tracked(b))
    }

    fn on_timeout(&mut self, now: u64, rand: &[u8; RAND_LEN], ids: bool, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<
        AppEvent,
    >) {
        H3ServerG::<C, H>::on_timeout(self, now, rand, ids, Tracked(b))
    }

    fn send_response(&mut self, id: u64, resp: &Response, fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<(), SendError>,
        CapVec<AppEvent>,
    ))
        ensures
            r.0 matches Err(e) ==> allowed_h3s_send_err(old(self).view(), id, resp@, fin, e),
    {
        H3ServerG::<C, H>::send_response(self, id, resp, fin, Tracked(b))
    }

    fn send_body(&mut self, id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<usize, SendError>,
        CapVec<AppEvent>,
    ))
        ensures
            r.0 matches Err(e) ==> allowed_h3s_body_err(old(self).view(), id, data@, e),
    {
        H3ServerG::<C, H>::send_body(self, id, data, fin, Tracked(b))
    }

    fn shutdown(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<AppEvent>) {
        H3ServerG::<C, H>::shutdown(self, Tracked(b))
    }

    fn crypto_read(&mut self, level: PacketKind, max: u64, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<u8>) {
        H3ServerG::<C, H>::crypto_read(self, level, max, Tracked(b))
    }

    fn crypto_write(&mut self, level: PacketKind, data: &[u8], Tracked(b): Tracked<&mut Budget>) {
        H3ServerG::<C, H>::crypto_write(self, level, data, Tracked(b))
    }

    fn on_peer_params(&mut self, tp: &TransportParams, first: Option<u64>, now: u64, Tracked(b): Tracked<&mut Budget>) {
        H3ServerG::<C, H>::on_peer_params(self, tp, first, now, Tracked(b))
    }

    fn on_handshake_complete(
        &mut self,
        alpn: &[u8],
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    ) {
        H3ServerG::<C, H>::on_handshake_complete(self, alpn, now, rand, Tracked(b))
    }

    fn on_tls_alert(&mut self, alert: u8, now: u64, Tracked(b): Tracked<&mut Budget>) {
        H3ServerG::<C, H>::on_tls_alert(self, alert, now, Tracked(b))
    }

    fn poll_cid_updates(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<CidUpdate>) {
        H3ServerG::<C, H>::poll_cid_updates(self, Tracked(b))
    }

    fn close(&mut self, code: u64, app: bool, reason: &[u8], now: u64, Tracked(b): Tracked<&mut Budget>) {
        H3ServerG::<C, H>::close(self, code, app, reason, now, Tracked(b))
    }

    fn on_reset_candidate(&mut self, tail: &[u8; 16], path: PathId, now: u64, Tracked(b): Tracked<&mut Budget>) {
        H3ServerG::<C, H>::on_reset_candidate(self, tail, path, now, Tracked(b))
    }

    fn has_records(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        H3ServerG::<C, H>::has_records(self, Tracked(b))
    }

    fn count_record(&mut self, Tracked(b): Tracked<&mut Budget>) {
        H3ServerG::<C, H>::count_record(self, Tracked(b))
    }

    fn backlog_step(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) {
        H3ServerG::<C, H>::backlog_step(self, now, Tracked(b))
    }

    fn discard_closed(&mut self, Tracked(b): Tracked<&mut Budget>) {
        H3ServerG::<C, H>::discard_closed(self, Tracked(b))
    }

    fn crypto_drop(&mut self, Tracked(b): Tracked<&mut Budget>) {
        H3ServerG::<C, H>::crypto_drop(self, Tracked(b))
    }

    fn has_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        H3ServerG::<C, H>::has_backlog(self, Tracked(b))
    }

    fn next_request(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<(u64, &h3::head::SecRequest)>) {
        proof {
            crate::h3s_glue::lemma_held_le_glue(self.mem_len());
        }
        H3ServerG::<C, H>::next_request(self, Tracked(b))
    }

    fn free_closed(&mut self, Tracked(b): Tracked<&mut Budget>) {
        H3ServerG::<C, H>::free_closed(self, Tracked(b))
    }

    fn drain_h3(&mut self, Tracked(b): Tracked<&mut Budget>) {
        H3ServerG::<C, H>::drain_h3(self, Tracked(b))
    }

    fn h3_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        H3ServerG::<C, H>::h3_droppable(self, Tracked(b))
    }

    fn drop_empty(self, Tracked(b): Tracked<&mut Budget>) {
        H3ServerG::<C, H>::drop_empty(self, Tracked(b))
    }

    fn h3_started(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        H3ServerG::<C, H>::h3_started(self, Tracked(b))
    }

    fn events_waiting(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        H3ServerG::<C, H>::events_waiting(self, Tracked(b))
    }

    fn reset_matches_on(&self, tail: &[u8; 16], path: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        H3ServerG::<C, H>::reset_matches_on(self, tail, path, Tracked(b))
    }

    fn taken_mark(&self, Tracked(b): Tracked<&mut Budget>) -> (r: crate::taken_mark::TakenMark) {
        H3ServerG::<C, H>::taken_mark(self, Tracked(b))
    }

    fn phase(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Phase) {
        H3ServerG::<C, H>::phase(self, Tracked(b))
    }

    fn has_path(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        H3ServerG::<C, H>::has_path(self, q, Tracked(b))
    }

    fn token_marks(&self, Tracked(b): Tracked<&mut Budget>) -> (r: crate::cid::TokenMarks) {
        H3ServerG::<C, H>::token_marks(self, Tracked(b))
    }

    fn takes_reset(&self, tail: &[u8; 16], q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        H3ServerG::<C, H>::takes_reset(self, tail, q, Tracked(b))
    }

    fn is_live(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        H3ServerG::<C, H>::is_live(self, k, Tracked(b))
    }

    fn crypto_unread(&self, level: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64) {
        H3ServerG::<C, H>::crypto_unread(self, level, Tracked(b))
    }

    fn crypto_end(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64) {
        H3ServerG::<C, H>::crypto_end(self, k, Tracked(b))
    }

    fn client_scid_len(&self, Tracked(b): Tracked<&mut Budget>) -> (r: usize) {
        H3ServerG::<C, H>::client_scid_len(self, Tracked(b))
    }

    fn first_cid(&self, Tracked(b): Tracked<&mut Budget>) -> (r: [u8; 8]) {
        H3ServerG::<C, H>::first_cid(self, Tracked(b))
    }

    fn local_params(&self, Tracked(b): Tracked<&mut Budget>) -> (r: &TransportParams) {
        H3ServerG::<C, H>::local_params(self, Tracked(b))
    }

    fn has_stream_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        H3ServerG::<C, H>::has_stream_backlog(self, Tracked(b))
    }

    fn conn_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        H3ServerG::<C, H>::conn_droppable(self, Tracked(b))
    }

    fn teardown_pending(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        H3ServerG::<C, H>::teardown_pending(self, Tracked(b))
    }

    fn can_send(&self) -> (r: bool) {
        H3ServerG::<C, H>::can_send(self)
    }

    fn next_timeout(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>) {
        H3ServerG::<C, H>::next_timeout(self, Tracked(b))
    }
}

} // verus!
