//! `impl QuicServerApi for QuicServerG` (fill QT-7): every method is the inherent one of the same name (accept.rs,
//! receive.rs, ops.rs, pump.rs), which carries the trait's exact signature and ensures.
#![allow(unused_imports)]
use vstd::prelude::*;
#[allow(unused_imports)]
use quic::api::p4d::{H3sKpApi};
#[allow(unused_imports)]
use super::kp::*;

use super::*;
use crate::api::*;
use crate::api_spec::qs_view::SpecQuicServer;
use crate::glue::Rand;
use byteq::budget::Budget;
use byteq::capvec::CapVec;
use h3::message::Response;
use quic::conn::RAND_LEN;
use quic::datagram::PathId;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::route::CidUpdate;
use quic::tp::TransportParams;
use tls::config::ServerConfig;

verus! {

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerApi<'a> for QuicServerG<'a, C, T, H, S> {
    open spec fn view(&self) -> SpecQuicServer {
        QuicServerG::<'a, C, T, H, S>::view(self)
    }

    open spec fn wf(&self) -> bool {
        QuicServerG::<'a, C, T, H, S>::wf(self)
    }

    open spec fn mem_len(&self) -> nat {
        QuicServerG::<'a, C, T, H, S>::mem_len(self)
    }

    /// Every call keeps its cap if the calls of quic it makes keep theirs.
    open spec fn capped() -> bool {
        crate::api_spec::mem_ask::sized() && S::capped()
    }

    proof fn lemma_capped() {
        S::lemma_capped();
    }

    proof fn lemma_wf(&self) {
        QuicServerG::<'a, C, T, H, S>::lemma_wf(self)
    }

    fn accept(
        cfg: &'a ServerConfig,
        d: &[u8],
        path: PathId,
        now: u64,
        r: &Rand,
        tp: &TransportParams,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (res: (Option<Self>, CapVec<AppEvent>)) {
        QuicServerG::<'a, C, T, H, S>::accept(cfg, d, path, now, r, tp, Tracked(b))
    }

    fn receive(&mut self, d: &[u8], path: PathId, now: u64, r: &Rand, spare: bool, Tracked(b): Tracked<&mut Budget>) -> (out:
        (CapVec<AppEvent>, bool)) {
        QuicServerG::<'a, C, T, H, S>::receive(self, d, path, now, r, spare, Tracked(b))
    }

    fn transmit(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: (Option<PathId>, CapVec<u8>)) {
        QuicServerG::<'a, C, T, H, S>::transmit(self, now, Tracked(b))
    }

    fn on_timeout(&mut self, now: u64, rand: &[u8; RAND_LEN], ids: bool, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<
        AppEvent,
    >) {
        QuicServerG::<'a, C, T, H, S>::on_timeout(self, now, rand, ids, Tracked(b))
    }

    fn pump_backlog(&mut self, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>) -> (res: (
        CapVec<AppEvent>,
        Ghost<(nat, nat, nat)>,
    )) {
        QuicServerG::<'a, C, T, H, S>::pump_backlog(self, now, r, Tracked(b))
    }

    fn send_response(&mut self, id: u64, resp: &Response, fin: bool, Tracked(b): Tracked<&mut Budget>) -> (res: (
        Result<(), SendError>,
        CapVec<AppEvent>,
    )) {
        QuicServerG::<'a, C, T, H, S>::send_response(self, id, resp, fin, Tracked(b))
    }

    fn send_body(&mut self, id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (res: (
        Result<usize, SendError>,
        CapVec<AppEvent>,
    )) {
        QuicServerG::<'a, C, T, H, S>::send_body(self, id, data, fin, Tracked(b))
    }

    fn poll_cid_updates(&mut self, Tracked(b): Tracked<&mut Budget>) -> (out: CapVec<CidUpdate>) {
        QuicServerG::<'a, C, T, H, S>::poll_cid_updates(self, Tracked(b))
    }

    fn on_reset_quiet(&mut self, tail: &[u8; 16], path: PathId, now: u64, Tracked(b): Tracked<&mut Budget>) {
        QuicServerG::<'a, C, T, H, S>::on_reset_quiet(self, tail, path, now, Tracked(b))
    }

    fn on_reset_candidate(&mut self, tail: &[u8; 16], path: PathId, now: u64, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<
        AppEvent,
    >) {
        QuicServerG::<'a, C, T, H, S>::on_reset_candidate(self, tail, path, now, Tracked(b))
    }

    fn has_records(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        QuicServerG::<'a, C, T, H, S>::has_records(self, Tracked(b))
    }

    fn count_record(&mut self, Tracked(b): Tracked<&mut Budget>) {
        QuicServerG::<'a, C, T, H, S>::count_record(self, Tracked(b))
    }

    fn retire(&mut self, Tracked(b): Tracked<&mut Budget>) {
        QuicServerG::<'a, C, T, H, S>::retire(self, Tracked(b))
    }

    fn drop_empty(self, Tracked(b): Tracked<&mut Budget>) {
        QuicServerG::<'a, C, T, H, S>::drop_empty(self, Tracked(b))
    }

    fn next_timeout(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>) {
        QuicServerG::<'a, C, T, H, S>::next_timeout(self, Tracked(b))
    }

    fn goaway(&mut self, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<AppEvent>) {
        QuicServerG::<'a, C, T, H, S>::goaway(self, Tracked(b))
    }

    fn end(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) {
        QuicServerG::<'a, C, T, H, S>::end(self, now, Tracked(b))
    }

    fn h3_started(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        QuicServerG::<'a, C, T, H, S>::h3_started(self, Tracked(b))
    }

    fn is_open(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        QuicServerG::<'a, C, T, H, S>::is_open(self, Tracked(b))
    }

    fn taken_mark(&self, Tracked(b): Tracked<&mut Budget>) -> (r: quic::taken_mark::TakenMark) {
        QuicServerG::<'a, C, T, H, S>::taken_mark(self, Tracked(b))
    }

    fn events_waiting(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        QuicServerG::<'a, C, T, H, S>::events_waiting(self, Tracked(b))
    }

    fn reset_matches_on(&self, tail: &[u8; 16], path: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        QuicServerG::<'a, C, T, H, S>::reset_matches_on(self, tail, path, Tracked(b))
    }

    fn keeps_datagram(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        QuicServerG::<'a, C, T, H, S>::keeps_datagram(self, Tracked(b))
    }

    fn is_closed(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        QuicServerG::<'a, C, T, H, S>::is_closed(self, Tracked(b))
    }

    fn is_established(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        QuicServerG::<'a, C, T, H, S>::is_established(self, Tracked(b))
    }

    fn has_path(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        QuicServerG::<'a, C, T, H, S>::has_path(self, q, Tracked(b))
    }

    fn token_marks(&self, Tracked(b): Tracked<&mut Budget>) -> (r: quic::cid::TokenMarks) {
        QuicServerG::<'a, C, T, H, S>::token_marks(self, Tracked(b))
    }

    fn takes_reset(&self, tail: &[u8; 16], q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        QuicServerG::<'a, C, T, H, S>::takes_reset(self, tail, q, Tracked(b))
    }

    fn first_cid(&self, Tracked(b): Tracked<&mut Budget>) -> (r: [u8; 8]) {
        QuicServerG::<'a, C, T, H, S>::first_cid(self, Tracked(b))
    }

    fn is_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        QuicServerG::<'a, C, T, H, S>::is_droppable(self, Tracked(b))
    }

    fn has_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        QuicServerG::<'a, C, T, H, S>::has_backlog(self, Tracked(b))
    }

    fn next_request(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<(u64, &h3::head::SecRequest)>) {
        QuicServerG::<'a, C, T, H, S>::next_request(self, Tracked(b))
    }
}

} // verus!
