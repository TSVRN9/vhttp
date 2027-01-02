//! QC6-CUT2 (ruling QC6CUT2-R1): the recovery pump's step on a connection. One record's descriptors are reported
//! per `backlog_step`; a record holds at most `MAX_REC_FRAMES` (D19: `SentRecord::rec_ok`), so the call's cost is a
//! constant (rule 7).
use super::*;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::pump_report;
#[cfg(verus_keep_ghost)]
use crate::rec_frames::{frame_of_desc, lemma_frame_of_desc};
#[cfg(verus_keep_ghost)]
use crate::recovery::spaces::{desc_ms, desc_pieces, lemma_desc_piece};
use crate::sent::{RecFrame, SentRecord};

verus! {

broadcast use {crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// The pump's part of a `backlog_step`: the pump (`x_rec(2)`), at most `MAX_REC_FRAMES` descriptors at `c_ack_part()`
/// each, and their removals (`(n_live + 1) · c_gc()` at most `(max_entries() + 1) · c_gc()`).
pub open spec fn c_pump_rec() -> nat {
    crate::api::cost::x_rec(2) + (max_entries() + 1) * c_gc() + (crate::sent::MAX_REC_FRAMES as nat) * c_ack_part()
}

/// The bytes the handlers of one record ask for at most: `frame_ask` for each of its frames.
pub open spec fn rec_ask() -> nat {
    crate::sent::MAX_REC_FRAMES as nat * crate::streams::frame_ask()
}

proof fn lemma_frames_step(j: nat)
    ensures
        (j + 1) * crate::streams::frame_ask() == j * crate::streams::frame_ask() + crate::streams::frame_ask(),
{
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(crate::streams::frame_ask() as int, j as int, 1);
}

proof fn lemma_frames_ask(n: nat)
    requires
        n <= crate::sent::MAX_REC_FRAMES,
    ensures
        n * crate::streams::frame_ask() <= rec_ask(),
{
    vstd::arithmetic::mul::lemma_mul_inequality(n as int, crate::sent::MAX_REC_FRAMES as int, crate::streams::frame_ask() as int);
}

/// One `backlog_step`: the streams' delivery and the teardown (`B_PUMP + c_dsome()`), the recovery pump's, and a Closed
/// connection's 1-RTT store's move to the teardown (`x_rec(0)`, N8).
pub open spec fn c_bstep() -> nat {
    B_PUMP as nat + c_dsome() + c_pump_rec() + crate::api::cost::x_rec(0)
}

/// `c_bstep()` is within `ConnApi::backlog_step`'s bound.
pub proof fn lemma_bstep_fits()
    ensures
        c_bstep() <= crate::api::cost::x_bstep(),
{
    crate::api::cost::lemma_conn_cost_values();
    crate::api::cost::lemma_rec_cost_values();
    assert(c_bstep() <= 0x15_0000) by (compute);
}


/// `desc_pieces` of a concatenation.
proof fn lemma_desc_cat(a: Seq<RecFrame>, b: Seq<RecFrame>)
    ensures
        desc_pieces(a + b) == desc_pieces(a).add(desc_pieces(b)),
    decreases b.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(desc_pieces);
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(desc_pieces(b) == Multiset::<PieceKey>::empty());
    } else {
        lemma_desc_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(desc_pieces(a + b) =~= desc_pieces(a).add(desc_pieces(b)));
    }
}

/// The pieces of `ds[j..]`: the descriptor `j`'s, then those of `ds[j + 1..]`.
proof fn lemma_desc_from(ds: Seq<RecFrame>, j: int)
    requires
        0 <= j < ds.len(),
    ensures
        desc_pieces(ds.subrange(j, ds.len() as int)) == desc_ms(ds[j]).add(desc_pieces(ds.subrange(j + 1, ds.len() as int))),
        desc_ms(ds[j]) == ms_of(piece_of(frame_of_desc(ds[j]))),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let one = seq![ds[j]];
    let rest = ds.subrange(j + 1, ds.len() as int);
    lemma_desc_cat(one, rest);
    assert(one + rest =~= ds.subrange(j, ds.len() as int));
    reveal(desc_pieces);
    assert(one.drop_last() =~= Seq::<RecFrame>::empty());
    assert(desc_pieces(Seq::<RecFrame>::empty()) == Multiset::<PieceKey>::empty());
    assert(desc_pieces(one) =~= desc_ms(ds[j]));
    lemma_frame_of_desc(ds[j]);
    lemma_desc_piece(frame_of_desc(ds[j]));
}

/// A call's room in a loop of `len` calls of `cp` each, `j` done.
proof fn lemma_room(b0: nat, u: nat, cp: nat, len: nat, j: nat)
    requires
        b0 >= cp * len,
        b0 - u <= cp * j,
        j < len,
    ensures
        u >= cp,
{
    assert(cp * len >= cp * (j + 1)) by (nonlinear_arith)
        requires
            j < len,
    ;
    assert(cp * (j + 1) == cp * j + cp) by (nonlinear_arith);
}

/// The pump's reported record, acknowledged: its frames' pieces leave `pend` one descriptor at a time.
impl Connection {
    #[verifier::spinoff_prover]
    pub(super) fn report_acked_b(&mut self, k: PacketKind, p: &SentRecord, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            p.rec_ok(),
            pend_of(old(self).pend@, k) == desc_pieces(p.frames@),
            rec_heard(old(self).rs.ld(), sp(k) as int, p.frames@),
            old(bud).n() >= (old(self).n_live() + 1) * c_gc() + c_ack_part() * p.frames@.len(),
        ensures
            super::ids_acked_to(old(self).peer_cids, p.frames@, p.frames@.len() as int, final(self).peer_cids),
            final(bud).asked() <= old(bud).asked() + p.frames@.len() * crate::streams::frame_ask(),
            final(self).local_cids == old(self).local_cids,
            final(self).hs_done == (if done_rec(p.frames@) { HsDone::Acked } else { old(self).hs_done }),
            final(self).wf(),
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            super::told_to(old(self).streams, false, p.frames@, p.frames@.len() as int, final(self).streams),
            final(self).events == old(self).events,
            final(self).pend@ == pend_with(old(self).pend@, k, Multiset::empty()),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).n_live() <= old(self).n_live(),
            old(bud).n() - final(bud).n() <= (old(self).n_live() - final(self).n_live()) * c_gc()
                + c_ack_part() * p.frames@.len(),
    {
        let ghost b0 = bud.n();
        let ghost fs = p.frames@;
        let ghost pre = *self;
        let mut j: usize = 0;
        proof {
            assert(fs.subrange(0, fs.len() as int) =~= fs);
            reveal(Connection::rec_kept);
            assert(Connection::rec_kept(pre, *self));
            reveal(done_rec_to);
            super::lemma_reported_none(pre.peer_cids, pre.local_cids, fs);
            super::lemma_told_to_none(pre.streams, false, fs);
        }
        let n = p.frames.len();
        while j < n
            invariant
                n == fs.len(),
                fs == p.frames@,
                rec_heard(pre.rs.ld(), sp(k) as int, fs),
                p.rec_ok(),
                j <= n,
                self.wf(),
                pre == *old(self),
                Connection::rec_kept(pre, *self),
                super::ids_acked_to(pre.peer_cids, fs, j as int, self.peer_cids),
                self.local_cids == pre.local_cids,
                Connection::streams_quiet(pre, *self),
                super::told_to(pre.streams, false, fs, j as int, self.streams),
                self.events == pre.events,
                pend_of(self.pend@, k) == desc_pieces(fs.subrange(j as int, fs.len() as int)),
                pend_kept_but(pre.pend@, self.pend@, k),
                self.rx_measure() <= pre.rx_measure(),
                self.n_live() <= pre.n_live(),
                self.hs_done == (if done_rec_to(fs, j as int) { HsDone::Acked } else { pre.hs_done }),
                b0 == old(bud).n(),
                b0 >= (pre.n_live() + 1) * c_gc() + c_ack_part() * fs.len(),
                b0 - bud.n() <= (pre.n_live() - self.n_live()) * c_gc() + c_ack_part() * j,
                bud.asked() <= old(bud).asked() + j * crate::streams::frame_ask(),
            decreases n - j,
        {
            proof {
                lemma_desc_from(fs, j as int);
                lemma_done_rec_step(fs, j as int);
                crate::rec_frames::lemma_fd_tags(fs[j as int]);
                broadcast use vstd::multiset::group_multiset_axioms;
            }
            let ghost m = *self;
            let ghost n0 = self.n_live();
            let ghost u0 = bud.n();
            proof {
                lemma_ack_room(b0, u0, pre.n_live(), n0, c_gc(), c_ack_part(), fs.len() as nat, j as nat, 1);
            }
            let d = p.frames.index(j);
            proof {
                assert(self.rs == pre.rs) by {
                    reveal(Connection::rec_kept);
                }
                lemma_rec_piece(self.rs.ld(), sp(k) as int, fs, j as int);
            }
            self.on_acked_frame_rec_b(k, d, Tracked(bud));
            proof {
                lemma_ack_step(b0, u0, bud.n(), pre.n_live(), n0, self.n_live(), c_gc(), c_ack_part(), j as nat, 1);
                super::lemma_ids_acked_step(pre.peer_cids, fs, j as int, m.peer_cids, self.peer_cids);
                super::lemma_told_to_step(pre.streams, false, fs, j as int, m.streams, self.streams);
                lemma_frames_step(j as nat);
                Connection::lemma_rec_kept_trans(pre, m, *self);
                Connection::lemma_quiet_trans(pre, m, *self);
                let rest = desc_pieces(fs.subrange(j as int + 1, fs.len() as int));
                assert(pend_of(m.pend@, k) == desc_ms(fs[j as int]).add(rest));
                assert(pend_of(self.pend@, k) =~= rest);
            }
            j += 1;
        }
        proof {
            assert(fs.subrange(fs.len() as int, fs.len() as int) =~= Seq::<RecFrame>::empty());
            reveal(desc_pieces);
            lemma_pend_kept(pre.pend@, self.pend@, k);
            assert(self.pend@ == pend_with(pre.pend@, k, Multiset::empty()));
        }
    }

    /// `report_acked_b` for a lost record: `on_lost_frame_rec_b` per descriptor.
    pub(super) fn report_lost_b(&mut self, k: PacketKind, p: &SentRecord, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            p.rec_ok(),
            pend_of(old(self).pend@, k) == desc_pieces(p.frames@),
            old(bud).n() >= c_ack_part() * p.frames@.len(),
        ensures
            super::ids_lost_to(old(self).peer_cids, old(self).local_cids, p.frames@, p.frames@.len() as int, final(self).peer_cids, final(self).local_cids),
            final(bud).asked() <= old(bud).asked() + p.frames@.len() * crate::streams::frame_ask(),
            final(self).hs_done == (if done_rec(p.frames@) && !(old(self).hs_done is Acked) {
                HsDone::Pending
            } else {
                old(self).hs_done
            }),
            final(self).wf(),
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            super::told_to(old(self).streams, true, p.frames@, p.frames@.len() as int, final(self).streams),
            final(self).events == old(self).events,
            final(self).pend@ == pend_with(old(self).pend@, k, Multiset::empty()),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(bud).n() - final(bud).n() <= c_ack_part() * p.frames@.len(),
    {
        let ghost b0 = bud.n();
        let ghost fs = p.frames@;
        let ghost pre = *self;
        let mut j: usize = 0;
        proof {
            assert(fs.subrange(0, fs.len() as int) =~= fs);
            reveal(Connection::rec_kept);
            assert(Connection::rec_kept(pre, *self));
            reveal(done_rec_to);
            super::lemma_reported_none(pre.peer_cids, pre.local_cids, fs);
            super::lemma_told_to_none(pre.streams, true, fs);
        }
        let n = p.frames.len();
        while j < n
            invariant
                n == fs.len(),
                fs == p.frames@,
                p.rec_ok(),
                j <= n,
                self.wf(),
                pre == *old(self),
                Connection::rec_kept(pre, *self),
                super::ids_lost_to(pre.peer_cids, pre.local_cids, fs, j as int, self.peer_cids, self.local_cids),
                Connection::streams_quiet(pre, *self),
                super::told_to(pre.streams, true, fs, j as int, self.streams),
                self.events == pre.events,
                pend_of(self.pend@, k) == desc_pieces(fs.subrange(j as int, fs.len() as int)),
                pend_kept_but(pre.pend@, self.pend@, k),
                self.rx_measure() <= pre.rx_measure(),
                self.hs_done == (if done_rec_to(fs, j as int) && !(pre.hs_done is Acked) { HsDone::Pending } else { pre.hs_done }),
                b0 == old(bud).n(),
                b0 >= c_ack_part() * fs.len(),
                b0 - bud.n() <= c_ack_part() * j,
                bud.asked() <= old(bud).asked() + j * crate::streams::frame_ask(),
            decreases n - j,
        {
            proof {
                lemma_desc_from(fs, j as int);
                lemma_done_rec_step(fs, j as int);
                crate::rec_frames::lemma_fd_tags(fs[j as int]);
                broadcast use vstd::multiset::group_multiset_axioms;
                lemma_room(b0, bud.n(), c_ack_part(), fs.len() as nat, j as nat);
            }
            let ghost m = *self;
            let d = p.frames.index(j);
            self.on_lost_frame_rec_b(k, d, Tracked(bud));
            proof {
                super::lemma_ids_lost_step(pre.peer_cids, pre.local_cids, fs, j as int, m.peer_cids, m.local_cids, self.peer_cids, self.local_cids);
                super::lemma_told_to_step(pre.streams, true, fs, j as int, m.streams, self.streams);
                lemma_frames_step(j as nat);
                Connection::lemma_rec_kept_trans(pre, m, *self);
                Connection::lemma_quiet_trans(pre, m, *self);
                let rest = desc_pieces(fs.subrange(j as int + 1, fs.len() as int));
                assert(pend_of(m.pend@, k) == desc_ms(fs[j as int]).add(rest));
                assert(pend_of(self.pend@, k) =~= rest);
                assert(c_ack_part() * (j as int + 1) == c_ack_part() * j + c_ack_part()) by (nonlinear_arith);
            }
            j += 1;
        }
        proof {
            assert(fs.subrange(fs.len() as int, fs.len() as int) =~= Seq::<RecFrame>::empty());
            reveal(desc_pieces);
            lemma_pend_kept(pre.pend@, self.pend@, k);
            assert(self.pend@ == pend_with(pre.pend@, k, Multiset::empty()));
        }
    }
}


/// The pump's report moved a record's pieces out of space `k0`'s part of `rs` into `pend` (`RecSpaces::pump_b`).
proof fn lemma_pop_pieces(r0: RecSpaces, r1: RecSpaces, k0: PacketKind, ds: Seq<RecFrame>)
    requires
        r1.pieces(k0).add(desc_pieces(ds)) == r0.pieces(k0),
        forall|k: PacketKind| crate::api::recovery::sp(k) != crate::api::recovery::sp(k0) ==> #[trigger] r1.pieces(k) == r0.pieces(k),
    ensures
        padd(pend_with(pend_empty(), k0, desc_pieces(ds)), rs_pend_of(r1)) == padd(pend_empty(), rs_pend_of(r0)),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(rs_pend_of);
    reveal(padd);
    let (x0, x1) = (rs_pend_of(r0), rs_pend_of(r1));
    let e = pend_empty();
    let np = pend_with(e, k0, desc_pieces(ds));
    assert(x0.i == r0.pieces(PacketKind::Initial) && x0.h == r0.pieces(PacketKind::Handshake) && x0.o == r0.pieces(PacketKind::OneRtt));
    assert(x1.i == r1.pieces(PacketKind::Initial) && x1.h == r1.pieces(PacketKind::Handshake) && x1.o == r1.pieces(PacketKind::OneRtt));
    let ds_ms = desc_pieces(ds);
    match k0 {
        PacketKind::Initial => {
            assert(np == PendPieces { i: ds_ms, h: Multiset::empty(), o: Multiset::empty(), stranding: false });
        },
        PacketKind::Handshake => {
            assert(np == PendPieces { i: Multiset::empty(), h: ds_ms, o: Multiset::empty(), stranding: false });
        },
        PacketKind::OneRtt => {
            assert(np == PendPieces { i: Multiset::empty(), h: Multiset::empty(), o: ds_ms, stranding: false });
        },
    }
    assert(padd(np, x1).i =~= padd(e, x0).i);
    assert(padd(np, x1).h =~= padd(e, x0).h);
    assert(padd(np, x1).o =~= padd(e, x0).o);
    assert(padd(np, x1) == padd(e, x0));
}

/// The pump's pieces when it reports none.
proof fn lemma_pop_none(r0: RecSpaces, r1: RecSpaces)
    requires
        forall|k: PacketKind| #[trigger] r1.pieces(k) == r0.pieces(k),
    ensures
        rs_pend_of(r1) == rs_pend_of(r0),
{
    reveal(rs_pend_of);
}

impl Connection {
    /// D18: one pump step of the budgeted chain's recovery (`RecSpaces::pump_b`) at its clock; the record it reports
    /// has its pieces moved from `rs` into `pend`, for the handlers to remove (`report_acked_b`, `report_lost_b`).
    #[verifier::spinoff_prover]
    pub(super) fn pump_rec_pop(&mut self, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<(bool, PacketKind, SentRecord)>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= crate::api::cost::x_rec(2),
        ensures
            final(bud).asked() <= old(bud).asked(),
            final(self).wf(),
            *final(self) == (Connection { rs: final(self).rs, pend: final(self).pend, ..*old(self) }),
            final(self).rec_w() <= old(self).rec_w(),
            old(self).rec_pump_spec() ==> final(self).rec_w() < old(self).rec_w(),
            pump_report(old(self).rs.view()) is Some ==> final(self).rec_w() + 2 <= old(self).rec_w(),
            // Closed teardown: the pump files no record.
            crate::api::recovery::files_no_one_rtt(old(self).rs.view(), final(self).rs.view()),
            match r {
                None => final(self).pend@ == old(self).pend@,
                Some((l, k, p)) => p.rec_ok() && final(self).pend@ == pend_with(pend_empty(), k, desc_pieces(p.frames@)),
            },
            super::rec_room::pump_round(old(self).rs, final(self).rs),
            crate::api_spec::ld_heard::did_one(old(self).rs.ld(), final(self).rs.ld(), crate::api_spec::ld_run::LdAct::Pump { mad: old(self).peer_mad_spec(), now: old(self).rs.ld().now_state().clock }),
            match (r, pump_report(old(self).rs.view())) {
                (None, None) => true,
                (Some((l, _, p)), Some((l2, rec))) => l == l2 && p.frames@ == rec.frames,
                _ => false,
            },
            r matches Some((l, k, p)) ==> !l ==> rec_heard(final(self).rs.ld(), sp(k) as int, p.frames@),
            final(self).rs.ld().grew(old(self).rs.ld()),
            r matches Some((l, _, p)) ==> !l && done_rec(p.frames@) ==> acked_done(old(self).rs_view()),
            pump_report(old(self).rs.view()) is Some ==> old(self).rs.view().backlog[0].next < old(self).rs.view().backlog[0].records.len(),
            old(bud).n() - final(bud).n() <= crate::api::cost::x_rec(2),
    {
        hide(pend_with);
        proof { reveal(parts::wf_pn); }
        let mad = self.peer_mad();
        let ghost o = *self;
        let now = self.rs.clock_val();
        let res = self.rs.pump_b(mad, now, Tracked(bud));
        proof {
            o.rs.lemma_wf();
            if pump_report(o.rs.view()) is Some {
                crate::api::recovery_inv::lemma_live_counted(o.rs.view());
            }
            crate::api::recovery::lemma_pump_files_none(o.rs.view(), self.rs.view(), mad, now);
            self.rs.lemma_did_facts(o.rs, crate::api_spec::ld_run::LdAct::Pump { mad, now });
            self.rs.lemma_did_one(o.rs, crate::api_spec::ld_run::LdAct::Pump { mad, now });
            o.rs.lemma_wf();
            if pump_report(o.rs.view()) is Some {
                crate::api::recovery_inv::lemma_weight_report(o.rs.view(), self.rs.view(), mad, now);
            }
            o.rs.lemma_ld_state();
            lemma_report_took(o.rs.ld(), self.rs.ld(), crate::api_spec::ld_run::LdAct::Pump { mad, now });
            o.rs.lemma_fl(PacketKind::OneRtt);
            o.rs.lemma_wf();
            super::rec_room::lemma_pump_acked(o.rs.view(), self.rs.view(), mad, now);
            super::rec_room::lemma_pump_timer(o.rs.view(), self.rs.view(), mad, now);
            crate::recovery::spaces::RecSpaces::lemma_burst_stores(o.rs, self.rs);
            o.lemma_rec_backlog_rs();
            Connection::lemma_epoch_kept(o, *self);
            let (r0, r1) = (o.rs, self.rs);
            match &res {
                None => lemma_pop_none(r0, r1),
                Some((l, k0, p)) => lemma_pop_pieces(r0, r1, *k0, p.frames@),
            }
        }
        if let Some((_, k, p)) = &res {
            let ghost np = pend_with(pend_empty(), *k, desc_pieces(p.frames@));
            proof {
                Connection::lemma_pop_conn(o, *self, np);
                reveal(pend_with);
            }
            self.set_pend(Ghost(np));
        }
        res
    }
}


/// The pump step's cost: the pop, then the reported record's handlers (`n_live` at most `max_entries()`, at most
/// `MAX_REC_FRAMES` descriptors).
proof fn lemma_pump_room(b: nat, n_live: nat, len: nat, ne: nat, mf: nat, cg: nat, cp: nat)
    requires
        b >= (ne + 1) * cg + mf * cp,
        n_live <= ne,
        len <= mf,
    ensures
        b >= (n_live + 1) * cg + cp * len,
        (ne + 1) * cg + mf * cp >= (n_live + 1) * cg + cp * len,
        b >= cp * len,
{
    assert((ne + 1) * cg >= (n_live + 1) * cg) by (nonlinear_arith)
        requires
            n_live <= ne,
    ;
    assert(mf * cp >= cp * len) by (nonlinear_arith)
        requires
            len <= mf,
    ;
}

impl Connection {
    /// `pump_rec_b`'s second half (split from it for the rlimit): the handlers of the record the pop reported, each
    /// descriptor's piece leaving `pend`.
    pub(super) fn pump_rec_report(&mut self, lost: bool, k: PacketKind, p: &SentRecord, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            p.rec_ok(),
            old(self).pend@ == pend_with(pend_empty(), k, desc_pieces(p.frames@)),
            !lost ==> rec_heard(old(self).rs.ld(), sp(k) as int, p.frames@),
            old(bud).n() >= (max_entries() + 1) * c_gc() + crate::sent::MAX_REC_FRAMES as nat * c_ack_part(),
        ensures
            lost ==> super::ids_lost_to(old(self).peer_cids, old(self).local_cids, p.frames@, p.frames@.len() as int, final(self).peer_cids, final(self).local_cids),
            !lost ==> super::ids_acked_to(old(self).peer_cids, p.frames@, p.frames@.len() as int, final(self).peer_cids),
            !lost ==> final(self).local_cids == old(self).local_cids,
            final(bud).asked() <= old(bud).asked() + rec_ask(),
            final(self).hs_done == (if !done_rec(p.frames@) {
                old(self).hs_done
            } else if lost && !(old(self).hs_done is Acked) {
                HsDone::Pending
            } else {
                HsDone::Acked
            }),
            final(self).wf(),
            Connection::rec_kept(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            super::told_to(old(self).streams, lost, p.frames@, p.frames@.len() as int, final(self).streams),
            final(self).pend@ == pend_empty(),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(bud).n() - final(bud).n() <= (max_entries() + 1) * c_gc() + crate::sent::MAX_REC_FRAMES as nat * c_ack_part(),
    {
        proof {
            lemma_frames_ask(p.frames@.len());
            self.lemma_n_live();
            lemma_pump_room(bud.n(), self.n_live(), p.frames@.len() as nat, max_entries(), crate::sent::MAX_REC_FRAMES as nat,
                c_gc(), c_ack_part());
            assert(pend_of(self.pend@, k) == desc_pieces(p.frames@));
        }
        let ghost n0 = self.n_live();
        let ghost b1 = bud.n();
        if lost {
            self.report_lost_b(k, p, Tracked(bud));
        } else {
            self.report_acked_b(k, p, Tracked(bud));
        }
        proof {
            let (cg, cp, ne, mf, len) = (c_gc(), c_ack_part(), max_entries(), crate::sent::MAX_REC_FRAMES as nat, p.frames@.len() as nat);
            let n1 = self.n_live();
            assert(len <= mf);
            assert(cp * len <= mf * cp) by (nonlinear_arith)
                requires
                    len <= mf,
            ;
            if !lost {
                assert((n0 - n1) * cg <= (ne + 1) * cg) by (nonlinear_arith)
                    requires
                        n1 <= n0 <= ne,
                ;
            }
            assert(self.pend@ == pend_empty());
        }
    }

    /// QC6CUT2 L5a: the recovery's part of a `backlog_step`: one pump step (`pump_rec_pop`) and the handlers of the
    /// record it reported. Only the recovery's weight falls (strictly, while the recovery has a backlog), the streams
    /// and the CRYPTO send contexts, the HANDSHAKE_DONE state and the connection-ID tables take the frames' updates
    /// (`rec_kept`); `pend` is as it was (settled).
    #[verifier::spinoff_prover]
    pub(super) fn pump_rec_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_pump_rec(),
        ensures
            final(bud).asked() <= old(bud).asked() + rec_ask(),
            // A step that reports no record asks for nothing.
            pump_report(old(self).rs.view()) is None ==> final(bud).asked() <= old(bud).asked(),
            final(self).written_same(*old(self)),
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection {
                streams: final(self).streams,
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                hs_done: final(self).hs_done,
                peer_cids: final(self).peer_cids,
                local_cids: final(self).local_cids,
                rs: final(self).rs,
                ..*old(self)
            }),
            old(self).tx_open() ==> final(self).tx_open(),
            Connection::ids_left(*old(self), *final(self)),
            super::ids_report(old(self).peer_cids, old(self).local_cids, pump_report(old(self).rs.view()), final(self).peer_cids, final(self).local_cids),
            rets_acked(old(self).rs_view(), old(self).peer_cids, final(self).peer_cids),
            done_kept(old(self).hs_done, final(self).hs_done),
            final(self).peer_cids.entries() == old(self).peer_cids.entries(),
            final(self).hs_done == done_report(old(self).hs_done, pump_report(old(self).rs.view())),
            final(self).local_cids.reset_key_spec() == old(self).local_cids.reset_key_spec(),
            final(self).local_cids.ever_spec() == old(self).local_cids.ever_spec(),
            done_moved(old(self).rs_view(), old(self).hs_done, final(self).hs_done),
            Connection::streams_quiet(*old(self), *final(self)),
            super::told_report(old(self).streams, pump_report(old(self).rs.view()), final(self).streams),
            final(self).rec_w() <= old(self).rec_w(),
            old(self).rec_pump_spec() ==> final(self).rec_w() < old(self).rec_w(),
            pump_report(old(self).rs.view()) is Some ==> final(self).rec_w() + 2 <= old(self).rec_w(),
            // Closed teardown: the pump files no record.
            crate::api::recovery::files_no_one_rtt(old(self).rs.view(), final(self).rs.view()),
            final(self).rx_measure() <= old(self).rx_measure(),
            super::rec_room::pump_round(old(self).rs, final(self).rs),
            crate::api_spec::ld_heard::did_one(old(self).rs.ld(), final(self).rs.ld(), crate::api_spec::ld_run::LdAct::Pump { mad: old(self).peer_mad_spec(), now: old(self).rs.ld().now_state().clock }),
            Connection::pns_kept(*final(self), *old(self)),
            old(bud).n() - final(bud).n() <= c_pump_rec(),
    {
        let ghost o = *self;
        let r = self.pump_rec_pop(Tracked(bud));
        let ghost m = *self;
        proof {
            self.lemma_n_live();
            reveal(Connection::rec_kept);
            assert(Connection::streams_quiet(o, m)) by {
                if let Some(s0) = o.streams {
                    assert(m.streams == o.streams);
                }
            }
            Connection::lemma_rx_measure_le(o, m);
            if crypt(o.ctx_i, o.ctx_h, o.rs.ld()) {
                lemma_crypt_on(o.ctx_i, o.ctx_h, o.rs.ld(), o.ctx_i, o.ctx_h, m.rs.ld());
            }
        }
        if let Some((lost, k, p)) = r {
            self.pump_rec_report(lost, k, &p, Tracked(bud));
            proof {
                Connection::lemma_rec_kept_rs(m, *self);
                Connection::lemma_quiet_trans(o, m, *self);
            }
        }
        proof {
            super::lemma_told_to_none(o.streams, false, Seq::empty());
            super::lemma_ids_report(o.peer_cids, o.local_cids, pump_report(o.rs.view()), self.peer_cids, self.local_cids);
            super::rec_room::lemma_report_acked(o.rs.view(), o.peer_cids, o.local_cids, self.peer_cids, self.local_cids);
        }
    }
}

} // verus!
