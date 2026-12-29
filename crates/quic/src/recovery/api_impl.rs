//! `impl RecoveryApi for Recovery` (fill QREC): the trait's view, `wf` and `mem_len` are `Recovery`'s, and each method
//! is the inherent operation of the same name in `state.rs`, whose contract is the trait's.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::state::Recovery;
use crate::api::cost::*;
use crate::api::recovery::*;
use crate::api_spec::conn_api::*;
use crate::datagram::{PathId, MAX_DATAGRAM};
use crate::path::MAX_PATHS;
use crate::payload::PacketKind;
use crate::sent::SentRecord;
use byteq::avl::Tree;
#[cfg(verus_keep_ghost)]
use byteq::avl::{seq, wf as avl_wf};
use byteq::budget::Budget;

verus! {

impl RecoveryApi for Recovery {
    closed spec fn view(&self) -> SpecRecovery {
        self.v()
    }

    closed spec fn wf(&self) -> bool {
        self.wf_r()
    }

    closed spec fn mem_len(&self) -> nat {
        self.mem_r()
    }

    proof fn lemma_wf(&self) {
        self.lemma_wf_r();
        assert(self.mem_len() == self.mem_r());
    }

    fn new(first: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: Self) {
        Recovery::new(first, Tracked(b))
    }

    fn add_path(&mut self, q: PathId, Tracked(b): Tracked<&mut Budget>) {
        Recovery::add_path(self, q, Tracked(b))
    }

    fn on_path_validated(&mut self, q: PathId, Tracked(b): Tracked<&mut Budget>) {
        Recovery::on_path_validated(self, q, Tracked(b))
    }

    fn send_room(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: u64) {
        Recovery::window_room(self, q, Tracked(b))
    }

    fn probe_ok(&self, budget: u64, min_len: u64, validated: bool, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        Recovery::probe_ok(self, budget, min_len, validated, Tracked(b))
    }

    fn on_sent(
        &mut self,
        k: PacketKind,
        pn: u64,
        time: u64,
        q: PathId,
        size: u64,
        in_flight: bool,
        probe: bool,
        Tracked(b): Tracked<&mut Budget>,
    ) {
        Recovery::on_sent(self, k, pn, time, q, size, in_flight, probe, Tracked(b))
    }

    fn on_ack_sample(
        &mut self,
        k: PacketKind,
        q: PathId,
        latest: u64,
        ack_delay: u64,
        mad: u64,
        now: u64,
        Tracked(b): Tracked<&mut Budget>,
    ) {
        Recovery::on_ack_sample(self, k, q, latest, ack_delay, mad, now, Tracked(b))
    }

    fn on_ack_newly(&mut self, k: PacketKind, now: u64, Tracked(b): Tracked<&mut Budget>) {
        Recovery::on_ack_newly(self, k, now, Tracked(b))
    }

    fn ack_only_clear(&mut self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) {
        Recovery::ack_only_clear(self, k, Tracked(b))
    }

    fn set_loss_time(&mut self, k: PacketKind, t: Option<u64>, Tracked(b): Tracked<&mut Budget>) {
        Recovery::set_loss_time(self, k, t, Tracked(b))
    }

    fn loss_delay(&self, active: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: u64) {
        Recovery::loss_delay(self, active, Tracked(b))
    }

    fn pto_period(&self, k: PacketKind, active: PathId, mad: u64, Tracked(b): Tracked<&mut Budget>) -> (r: u64) {
        Recovery::pto_period(self, k, active, mad, Tracked(b))
    }

    fn on_pto_fired(&mut self, k: PacketKind, others: [bool; 3], Tracked(b): Tracked<&mut Budget>) {
        Recovery::on_pto_fired(self, k, others, Tracked(b))
    }

    fn drop_probe(&mut self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) {
        Recovery::drop_probe(self, k, Tracked(b))
    }

    fn burst_reset(&mut self, Tracked(b): Tracked<&mut Budget>) {
        Recovery::burst_reset(self, Tracked(b))
    }

    fn set_app_limited(&mut self, q: PathId, limited: bool, Tracked(b): Tracked<&mut Budget>) {
        Recovery::set_app_limited(self, q, limited, Tracked(b))
    }

    fn push_batch(
        &mut self,
        k: PacketKind,
        lost: bool,
        tree: Tree<SentRecord>,
        mad: u64,
        recs: Ghost<Seq<SpecRecord>>,
        Tracked(b): Tracked<&mut Budget>,
    ) {
        Recovery::push_batch(self, k, lost, tree, mad, recs, Tracked(b))
    }

    fn on_discard(&mut self, k: PacketKind, store: Tree<SentRecord>, Tracked(b): Tracked<&mut Budget>) {
        Recovery::on_discard(self, k, store, Tracked(b))
    }

    fn pump_step(&mut self, mad: u64, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: Option<(bool, SentRecord)>) {
        Recovery::pump_step(self, mad, now, Tracked(b))
    }

    fn has_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        Recovery::has_backlog(self, Tracked(b))
    }
}

impl Recovery {
    /// Every state `RecSpaces` holds (`wf_r`) is one the interface's `wf` admits, so `RecoveryApi::lemma_wf` is no
    /// vacuous promise: `RecSpaces::lemma_wf` takes the invariant from here (C30).
    pub proof fn lemma_api_wf(&self)
        requires
            self.wf_r(),
        ensures
            <Recovery as RecoveryApi>::wf(self),
            <Recovery as RecoveryApi>::view(self) == self.v(),
            rec_inv(self.v()),
    {
        <Recovery as RecoveryApi>::lemma_wf(self);
    }
}

} // verus!
