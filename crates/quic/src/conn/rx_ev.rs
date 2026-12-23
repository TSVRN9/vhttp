//! QC6-LIFT (CONN-ACK): `on_datagram`'s recovery events (conn/rx_rec.rs) threaded through rx.rs, one segment per level
//! of the call tree (frame, packet's frames, packet's record, packet, datagram), each opaque so the exec fns' contexts
//! hold only the atoms; the lemmas below compose them.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::recovery::{rec_step_burst_reset, rec_step_discard, rec_step_validated};
use crate::ack::SpecAck;
use crate::frame::SpecFrame;
use crate::api_spec::conn_api::SpecRecovery;

verus! {

impl Connection {
    /// `on_datagram`'s recovery work from `a` to `b` on the datagram `cx`: the events `evs` are sound, in datagram order,
    /// and complete for what `b` owes against `a`.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_work(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx) -> bool {
        &&& Connection::rx_grew(a, b)
        &&& rx_sound(a.rs_view()->0, b.rs_view()->0, evs, cx)
        &&& rx_evs_in_order(cx.packets, evs)
        &&& rx_rec_complete(evs, cx.path, cx.packets, b.rx_rec_req(a, cx.path))
    }

    /// The received histories only grow (`RecvPns::received_pns`).
    pub(super) open(super) spec fn rx_grew(a: Connection, b: Connection) -> bool {
        forall|k: PacketKind, pn: u64| a.recv(k).received_pns().contains(pn) ==> #[trigger] b.recv(k).received_pns().contains(pn)
    }

    /// No packet recorded, no path added, the Initial space not discarded, from `a` to `b`.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_owes_base(a: Connection, b: Connection, path: PathId) -> bool {
        &&& forall|k: PacketKind| #[trigger] b.recv(k).received_pns() == a.recv(k).received_pns()
        &&& b.paths.has(path) ==> a.paths.has(path)
        &&& a.live(PacketKind::Initial) ==> b.live(PacketKind::Initial)
    }

    /// No known path newly validated from `a` to `b`.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_no_validated(a: Connection, b: Connection) -> bool {
        forall|q: PathId| #[trigger] b.paths.state_spec(q) is Validated && a.paths.has(q) ==> a.paths.state_spec(q) is Validated
    }

    /// Nothing owed from `a` to `b`, and `rs` as it was.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_still(a: Connection, b: Connection, path: PathId) -> bool {
        &&& b.rs == a.rs
        &&& Connection::rx_owes_base(a, b, path)
        &&& Connection::rx_no_validated(a, b)
    }

    /// An rx op that is no recovery event (`rx_quiet`) and keeps the receive state and the paths (`frames_kept_g`).
    pub(super) proof fn lemma_still_quiet(a: Connection, b: Connection, path: PathId, g: nat)
        requires
            Connection::rx_quiet(a, b),
            b.frames_kept_g(a, g),
        ensures
            Connection::rx_still(a, b, path),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        assert forall|k: PacketKind| #[trigger] b.recv(k).received_pns() == a.recv(k).received_pns() by {
            assert(b.recv(k) == a.recv(k));
        }
    }

    /// A frame helper's frame (`frames_kept_g`) owes nothing.
    pub(super) proof fn lemma_base_frames(a: Connection, b: Connection, path: PathId, g: nat)
        requires
            b.frames_kept_g(a, g),
        ensures
            Connection::rx_owes_base(a, b, path),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        assert forall|k: PacketKind| #[trigger] b.recv(k).received_pns() == a.recv(k).received_pns() by {
            assert(b.recv(k) == a.recv(k));
        }
    }

    /// A step that keeps the receive state, the Initial space and every path's state owes nothing (`rs` aside).
    pub(super) proof fn lemma_base_struct(a: Connection, b: Connection, path: PathId)
        requires
            b.recv_i == a.recv_i,
            b.recv_h == a.recv_h,
            b.recv_1 == a.recv_1,
            b.live_i == a.live_i,
            b.paths.has(path) ==> a.paths.has(path),
            forall|q: PathId| #[trigger] b.paths.state_spec(q) == a.paths.state_spec(q),
        ensures
            Connection::rx_owes_base(a, b, path),
            Connection::rx_no_validated(a, b),
    {
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        assert forall|k: PacketKind| #[trigger] b.recv(k).received_pns() == a.recv(k).received_pns() by {
            assert(b.recv(k) == a.recv(k));
        }
        assert(b.live(PacketKind::Initial) == a.live(PacketKind::Initial));
    }

    /// A step that keeps `rs`, the receive state, the Initial space and every path's state owes nothing.
    pub(super) proof fn lemma_still_struct(a: Connection, b: Connection, path: PathId)
        requires
            b.rs == a.rs,
            b.recv_i == a.recv_i,
            b.recv_h == a.recv_h,
            b.recv_1 == a.recv_1,
            b.live_i == a.live_i,
            b.paths.has(path) ==> a.paths.has(path),
            forall|q: PathId| #[trigger] b.paths.state_spec(q) == a.paths.state_spec(q),
        ensures
            Connection::rx_still(a, b, path),
    {
        Connection::lemma_base_struct(a, b, path);
        reveal(Connection::rx_still);
    }

    pub(super) proof fn lemma_still_parts(a: Connection, b: Connection, path: PathId)
        requires
            b.rs == a.rs,
            Connection::rx_owes_base(a, b, path),
            Connection::rx_no_validated(a, b),
        ensures
            Connection::rx_still(a, b, path),
    {
        reveal(Connection::rx_still);
    }

    /// No path newly validated (`newly_validated`, cids.rs) is `rx_no_validated`.
    pub(super) proof fn lemma_no_validated(a: Connection, b: Connection)
        requires
            forall|q: PathId| !#[trigger] Connection::newly_validated(a, b, q),
        ensures
            Connection::rx_no_validated(a, b),
    {
        reveal(Connection::rx_no_validated);
        assert forall|q: PathId| #[trigger] b.paths.state_spec(q) is Validated && a.paths.has(q)
            implies a.paths.state_spec(q) is Validated by {
            assert(!Connection::newly_validated(a, b, q));
        }
    }

    pub(super) proof fn lemma_work_still(a: Connection, b: Connection, cx: RxCx)
        requires
            Connection::rx_still(a, b, cx.path),
        ensures
            Connection::rx_work(a, b, Seq::<RxRecEv>::empty(), cx),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_work);
        lemma_sound_nil(a.rs_view()->0, cx);
        let req = b.rx_rec_req(a, cx.path);
        assert forall|k: PacketKind, pn: u64| !#[trigger] (req.recorded)((k, pn)) by {
            assert(b.recv(k).received_pns() == a.recv(k).received_pns());
        }
        assert(rx_evs_in_order(cx.packets, Seq::<RxRecEv>::empty()));
    }

    /// One sound event that owes nothing else.
    pub(super) proof fn lemma_work_one(a: Connection, b: Connection, e: RxRecEv, cx: RxCx)
        requires
            rx_rec_ev_ok(a.rs_view()->0, b.rs_view()->0, e, cx.path, cx.packets, cx.now, cx.tp),
            !(e is Burst) && !(e is DiscardInitial),
            Connection::rx_owes_base(a, b, cx.path),
            Connection::rx_no_validated(a, b),
        ensures
            Connection::rx_work(a, b, seq![e], cx),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_work);
        lemma_sound_one(a.rs_view()->0, b.rs_view()->0, e, cx);
        let req = b.rx_rec_req(a, cx.path);
        assert forall|k: PacketKind, pn: u64| !#[trigger] (req.recorded)((k, pn)) by {
            assert(b.recv(k).received_pns() == a.recv(k).received_pns());
        }
        assert(rx_evs_in_order(cx.packets, seq![e]));
    }

    /// The work composes across `b` (paths are never removed, and the handshake path stays).
    pub(super) proof fn lemma_work_cat(a: Connection, b: Connection, c: Connection, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, cx: RxCx)
        requires
            Connection::rx_work(a, b, e1, cx),
            Connection::rx_work(b, c, e2, cx),
            rx_evs_before(cx.packets, e1, e2),
            b.amp_grew(a),
            b.hs_path == a.hs_path,
        ensures
            Connection::rx_work(a, c, e1 + e2, cx),
    {
        reveal(Connection::rx_work);
        lemma_sound_cat(a.rs_view()->0, b.rs_view()->0, c.rs_view()->0, e1, e2, cx);
        lemma_order_cat(cx.packets, e1, e2);
        let (r1, r2, r) = (b.rx_rec_req(a, cx.path), c.rx_rec_req(b, cx.path), c.rx_rec_req(a, cx.path));
        assert forall|x: (PacketKind, u64)| #[trigger] (r.recorded)(x) <==> (r1.recorded)(x) || (r2.recorded)(x) by {
            assert(a.recv(x.0).received_pns().contains(x.1) ==> b.recv(x.0).received_pns().contains(x.1));
            assert(b.recv(x.0).received_pns().contains(x.1) ==> c.recv(x.0).received_pns().contains(x.1));
        }
        assert forall|q: PathId| #[trigger] (r.validated)(q) implies (r1.validated)(q) || (r2.validated)(q) by {
            assert(b.paths.has(q));
        }
        lemma_complete_cat(e1, e2, cx.path, cx.packets, r1, r2, r);
    }

    /// The datagram's work is `rx_rec_steps` (the relation `on_datagram_ensures` states).
    pub(super) proof fn lemma_work_steps(a: Connection, b: Connection, e: Seq<RxRecEv>, cx: RxCx)
        requires
            Connection::rx_work(a, b, e, cx),
        ensures
            rx_rec_steps(a.rs_view(), b.rs_view(), cx.path, cx.packets, cx.now, cx.tp, b.rx_rec_req(a, cx.path)),
    {
        reveal(Connection::rx_work);
        let (o, n) = (a.rs_view()->0, b.rs_view()->0);
        let t = choose|t: Seq<SpecRecovery>| #[trigger] rx_sound_t(o, n, e, t, cx);
        assert(rx_rec_chain(o, n, e, t, cx.path, cx.packets, cx.now, cx.tp, b.rx_rec_req(a, cx.path)));
        lemma_rx_rec_steps_unfold(a.rs_view(), b.rs_view(), cx.path, cx.packets, cx.now, cx.tp, b.rx_rec_req(a, cx.path));
    }

    /// `on_datagram`'s relation from `arrive`'s count (`a` to `b`, no event) and the work after it (`b` to `c`).
    pub(super) proof fn lemma_work_arrive(a: Connection, b: Connection, c: Connection, cx: RxCx)
        requires
            b.rs == a.rs,
            b.recv_i == a.recv_i,
            b.recv_h == a.recv_h,
            b.recv_1 == a.recv_1,
            b.live_i == a.live_i,
            b.paths.has(cx.path) ==> a.paths.has(cx.path),
            forall|q: PathId| #[trigger] b.paths.state_spec(q) == a.paths.state_spec(q),
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(b, c, e, cx),
            b.amp_grew(a),
            b.hs_path == a.hs_path,
        ensures
            rx_rec_steps(a.rs_view(), c.rs_view(), cx.path, cx.packets, cx.now, cx.tp, c.rx_rec_req(a, cx.path)),
    {
        let e = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(b, c, e, cx);
        Connection::lemma_still_struct(a, b, cx.path);
        Connection::lemma_work_pre(a, b, c, e, cx);
        Connection::lemma_work_steps(a, c, e, cx);
    }

    /// `a` to `c` through a step that owes nothing (`arrive`'s count) and the work after it.
    pub(super) proof fn lemma_work_pre(a: Connection, b: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx)
        requires
            Connection::rx_still(a, b, cx.path),
            Connection::rx_work(b, c, e, cx),
            b.amp_grew(a),
            b.hs_path == a.hs_path,
        ensures
            Connection::rx_work(a, c, e, cx),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        Connection::lemma_work_still(a, b, cx);
        Connection::lemma_work_cat(a, b, c, Seq::<RxRecEv>::empty(), e, cx);
        assert(Seq::<RxRecEv>::empty() + e =~= e);
    }

    // ---- One frame (`on_frame_b`).

    /// Frame `j` of packet `i`'s work: at most one event, at the frame; an ACK handled without error has its event.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_frame_work(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx, i: int, j: int, ok: bool) -> bool {
        &&& Connection::rx_work(a, b, evs, cx)
        &&& evs.len() <= 1
        &&& forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(cx.packets, #[trigger] evs[x]) == (i, j)
        &&& ok && cx.packets[i].frames[j] is Ack ==> evs.contains(RxRecEv::Ack(i as nat, j as nat))
    }

    /// A frame helper that is no recovery event (`rx_quiet`) and keeps the receive state (`frames_kept_g`): the
    /// datagram's frame, and no event.
    pub(super) proof fn lemma_frame_quiet(a: Connection, b: Connection, cx: RxCx, i: int, j: int, ok: bool, g: nat)
        requires
            Connection::rx_quiet(a, b),
            b.frames_kept_g(a, g),
            !(cx.packets[i].frames[j] is Ack),
        ensures
            Connection::dgram_frame(a, b),
            Connection::rx_frame_work(a, b, Seq::<RxRecEv>::empty(), cx, i, j, ok),
    {
        Connection::lemma_fixed_frame(a, b);
        Connection::lemma_still_quiet(a, b, cx.path, g);
        Connection::lemma_frame_still(a, b, cx, i, j, ok);
    }

    pub(super) proof fn lemma_frame_still(a: Connection, b: Connection, cx: RxCx, i: int, j: int, ok: bool)
        requires
            Connection::rx_still(a, b, cx.path),
            !(ok && cx.packets[i].frames[j] is Ack),
        ensures
            Connection::rx_frame_work(a, b, Seq::<RxRecEv>::empty(), cx, i, j, ok),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_frame_work);
        Connection::lemma_work_still(a, b, cx);
    }

    /// RFC 9002 A.7 on frame `j` of packet `i`.
    pub(super) proof fn lemma_frame_ack(a: Connection, b: Connection, cx: RxCx, i: int, j: int, ok: bool, aa: SpecAck)
        requires
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] == SpecFrame::Ack(aa),
            crate::conn::rx_rec::rec_ack_step(a.rs_view()->0, b.rs_view()->0, cx.packets[i].kind, aa, cx.now, cx.tp),
            Connection::rx_owes_base(a, b, cx.path),
            Connection::rx_no_validated(a, b),
        ensures
            Connection::rx_frame_work(a, b, seq![RxRecEv::Ack(i as nat, j as nat)], cx, i, j, ok),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_frame_work);
        let e = RxRecEv::Ack(i as nat, j as nat);
        assert(rx_frame(cx.packets, i as nat, j as nat) == Some(SpecFrame::Ack(aa)));
        Connection::lemma_work_one(a, b, e, cx);
        assert(seq![e][0] == e);
    }

    /// RFC 9000 §9.4 on frame `j` of packet `i`, a PATH_RESPONSE that validated `q` (and only `q`).
    pub(super) proof fn lemma_frame_validated(a: Connection, b: Connection, q: PathId, cx: RxCx, i: int, j: int, ok: bool)
        requires
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] is PathResponse,
            rec_step_validated(a.rs_view()->0, b.rs_view()->0, path_slot(q)),
            Connection::rx_owes_base(a, b, cx.path),
            forall|q2: PathId| #[trigger] Connection::newly_validated(a, b, q2) ==> q2 == q,
        ensures
            Connection::rx_frame_work(a, b, seq![RxRecEv::Validated(q, i as nat, j as nat)], cx, i, j, ok),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_frame_work);
        reveal(Connection::rx_work);
        let e = RxRecEv::Validated(q, i as nat, j as nat);
        assert(seq![e][0] == e);
        lemma_sound_one(a.rs_view()->0, b.rs_view()->0, e, cx);
        let req = b.rx_rec_req(a, cx.path);
        assert forall|k: PacketKind, pn: u64| !#[trigger] (req.recorded)((k, pn)) by {
            assert(b.recv(k).received_pns() == a.recv(k).received_pns());
        }
        assert forall|q2: PathId| #[trigger] (req.validated)(q2) implies exists|i2: nat, j2: nat|
            #[trigger] seq![e].contains(RxRecEv::Validated(q2, i2, j2)) by {
            assert(Connection::newly_validated(a, b, q2));
            assert(seq![e].contains(RxRecEv::Validated(q2, i as nat, j as nat)));
        }
        assert(rx_evs_in_order(cx.packets, seq![e]));
    }

    // ---- A packet's frames (`on_frames_b`).

    /// Packet `i`'s frames before `n`: every event at one of them, each ACK among them with its event.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_frames_upto(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx, i: int, n: int) -> bool {
        &&& Connection::rx_work(a, b, evs, cx)
        &&& forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(cx.packets, #[trigger] evs[x]).0 == i
            && rx_ev_pos(cx.packets, evs[x]).1 < n
        &&& forall|j: int| 0 <= j < n && #[trigger] cx.packets[i].frames[j] is Ack
            ==> evs.contains(RxRecEv::Ack(i as nat, j as nat))
    }

    /// Packet `i`'s frames' work: every event at one of its frames; when they all ran (`ok` and still open), each ACK
    /// has its event.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_frames_work(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx, i: int, ok: bool) -> bool {
        &&& Connection::rx_work(a, b, evs, cx)
        &&& forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(cx.packets, #[trigger] evs[x]).0 == i
            && rx_ev_pos(cx.packets, evs[x]).1 < cx.packets[i].frames.len()
        &&& ok && b.phase_spec() is Open ==> rx_acks_in(evs, cx.packets, i)
    }

    pub(super) proof fn lemma_upto_nil(a: Connection, cx: RxCx, i: int)
        ensures
            Connection::rx_frames_upto(a, a, Seq::<RxRecEv>::empty(), cx, i, 0),
    {
        reveal(Connection::rx_frames_upto);
        Connection::lemma_still_struct(a, a, cx.path);
        Connection::lemma_work_still(a, a, cx);
    }

    pub(super) proof fn lemma_upto_step(a: Connection, b: Connection, c: Connection, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, cx: RxCx, i: int, j: int, ok: bool)
        requires
            Connection::rx_frames_upto(a, b, e1, cx, i, j),
            Connection::rx_frame_work(b, c, e2, cx, i, j, ok),
            b.amp_grew(a),
            b.hs_path == a.hs_path,
            0 <= j < cx.packets[i].frames.len(),
        ensures
            ok ==> Connection::rx_frames_upto(a, c, e1 + e2, cx, i, j + 1),
            Connection::rx_frames_work(a, c, e1 + e2, cx, i, false),
    {
        reveal(Connection::rx_frames_upto);
        reveal(Connection::rx_frame_work);
        reveal(Connection::rx_frames_work);
        let e = e1 + e2;
        assert(rx_evs_before(cx.packets, e1, e2));
        Connection::lemma_work_cat(a, b, c, e1, e2, cx);
        lemma_contains_cat(e1, e2);
        assert forall|x: int| 0 <= x < e.len() implies rx_ev_pos(cx.packets, #[trigger] e[x]).0 == i
            && rx_ev_pos(cx.packets, e[x]).1 < j + 1 by {
            if x < e1.len() {
                assert(e[x] == e1[x]);
            } else {
                assert(e[x] == e2[x - e1.len()]);
            }
        }
        if ok {
            assert forall|j2: int| 0 <= j2 < j + 1 && #[trigger] cx.packets[i].frames[j2] is Ack
                implies e.contains(RxRecEv::Ack(i as nat, j2 as nat)) by {
                if j2 < j {
                    assert(e1.contains(RxRecEv::Ack(i as nat, j2 as nat)));
                }
            }
        }
    }

    pub(super) proof fn lemma_upto_fin(a: Connection, b: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int, ok: bool)
        requires
            Connection::rx_frames_upto(a, b, e, cx, i, cx.packets[i].frames.len() as int),
        ensures
            Connection::rx_frames_work(a, b, e, cx, i, ok),
    {
        reveal(Connection::rx_frames_upto);
        reveal(Connection::rx_frames_work);
    }

    pub(super) proof fn lemma_frames_false(a: Connection, b: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int, ok: bool)
        requires
            Connection::rx_frames_work(a, b, e, cx, i, false),
            !(ok && b.phase_spec() is Open),
        ensures
            Connection::rx_frames_work(a, b, e, cx, i, ok),
    {
        reveal(Connection::rx_frames_work);
    }

    // ---- A packet's record (`after_frames_b`).

    /// What follows packet `i`'s frames: its record (the only one, and new), the burst allowance it opens (RFC 9002 §7.7),
    /// then at most the Initial discard, both at the packet's end.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_after_work(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx, i: int) -> bool {
        let req = b.rx_rec_req(a, cx.path);
        &&& rx_sound(a.rs_view()->0, b.rs_view()->0, evs, cx)
        &&& Connection::rx_grew(a, b)
        &&& rx_evs_in_order(cx.packets, evs)
        &&& forall|x: int| 0 <= x < evs.len() ==> #[trigger] evs[x] == RxRecEv::Burst(i as nat) || evs[x] == RxRecEv::DiscardInitial(i as nat)
        &&& evs.contains(RxRecEv::Burst(i as nat))
        &&& !req.new_path
        &&& req.discarded ==> evs.contains(RxRecEv::DiscardInitial(i as nat))
        &&& forall|q: PathId| !#[trigger] (req.validated)(q)
        &&& forall|x: (PacketKind, u64)| #[trigger] (req.recorded)(x) <==> x == (cx.packets[i].kind, cx.packets[i].pn)
    }

    /// Packet `i`'s record, not one of the space's before, and its new allowance.
    pub(super) proof fn lemma_after_record(a: Connection, b: Connection, cx: RxCx, i: int)
        requires
            0 <= i < cx.packets.len(),
            rec_step_burst_reset(a.rs_view()->0, b.rs_view()->0),
            !a.recv(cx.packets[i].kind).received_pns().contains(cx.packets[i].pn),
            forall|j: PacketKind| #[trigger] b.recv(j).received_pns() == if j == cx.packets[i].kind {
                a.recv(j).received_pns().insert(cx.packets[i].pn)
            } else {
                a.recv(j).received_pns()
            },
            b.paths == a.paths,
            b.live(PacketKind::Initial) == a.live(PacketKind::Initial),
        ensures
            Connection::rx_after_work(a, b, seq![RxRecEv::Burst(i as nat)], cx, i),
    {
        reveal(Connection::rx_after_work);
        let e = RxRecEv::Burst(i as nat);
        lemma_sound_one(a.rs_view()->0, b.rs_view()->0, e, cx);
        lemma_rx_ev_pos_one(cx.packets, seq![e]);
        assert(seq![e][0] == e);
        let req = b.rx_rec_req(a, cx.path);
        assert forall|x: (PacketKind, u64)| #[trigger] (req.recorded)(x) <==> x == (cx.packets[i].kind, cx.packets[i].pn) by {
            assert(b.recv(x.0).received_pns() == if x.0 == cx.packets[i].kind {
                a.recv(x.0).received_pns().insert(cx.packets[i].pn)
            } else {
                a.recv(x.0).received_pns()
            });
        }
    }

    pub(super) proof fn lemma_after_still(a: Connection, b: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            Connection::rx_after_work(a, b, e, cx, i),
            Connection::rx_still(b, c, cx.path),
            b.amp_grew(a),
        ensures
            Connection::rx_after_work(a, c, e, cx, i),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_after_work);
        let (r1, r) = (b.rx_rec_req(a, cx.path), c.rx_rec_req(a, cx.path));
        assert forall|x: (PacketKind, u64)| #[trigger] (r.recorded)(x) <==> (r1.recorded)(x) by {
            assert(c.recv(x.0).received_pns() == b.recv(x.0).received_pns());
        }
        assert forall|q: PathId| !#[trigger] (r.validated)(q) by {
            if (r.validated)(q) {
                assert(b.paths.has(q));
                assert((r1.validated)(q));
            }
        }
        assert(r.new_path ==> r1.new_path);
        assert(r.discarded ==> r1.discarded);
    }

    /// RFC 9001 §4.9.1: the first Handshake packet's record discards the Initial space (`validate_hs_path_b`).
    pub(super) proof fn lemma_after_discard(a: Connection, b: Connection, c: Connection, cx: RxCx, i: int)
        requires
            Connection::rx_after_work(a, b, seq![RxRecEv::Burst(i as nat)], cx, i),
            0 <= i < cx.packets.len(),
            cx.packets[i].kind is Handshake,
            forall|j: PacketKind| #[trigger] c.recv(j).received_pns() == b.recv(j).received_pns(),
            forall|q: PathId| q != b.hs_path ==> #[trigger] c.paths.state_spec(q) == b.paths.state_spec(q),
            c.paths.ids() == b.paths.ids(),
            !c.live(PacketKind::Initial),
            b.live(PacketKind::Initial) ==> rec_step_discard(b.rs_view()->0, c.rs_view()->0, PacketKind::Initial,
                b.rs.store(PacketKind::Initial).ents().len()),
            !b.live(PacketKind::Initial) ==> c.rs == b.rs,
            b.hs_path == a.hs_path,
            b.amp_grew(a),
        ensures
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_after_work(a, c, e, cx, i),
    {
        reveal(Connection::rx_after_work);
        let e1 = seq![RxRecEv::Burst(i as nat)];
        let d = RxRecEv::DiscardInitial(i as nat);
        let (r1, r) = (b.rx_rec_req(a, cx.path), c.rx_rec_req(a, cx.path));
        assert forall|x: (PacketKind, u64)| #[trigger] (r.recorded)(x) <==> (r1.recorded)(x) by {
            assert(c.recv(x.0).received_pns() == b.recv(x.0).received_pns());
        }
        assert(!r.new_path) by {
            if r.new_path {
                assert(c.paths.has(cx.path) == b.paths.has(cx.path));
                assert(r1.new_path);
            }
        }
        assert forall|q: PathId| !#[trigger] (r.validated)(q) by {
            if (r.validated)(q) {
                assert(b.paths.has(q));
                assert(q != b.hs_path);
                assert(c.paths.state_spec(q) == b.paths.state_spec(q));
                assert((r1.validated)(q));
            }
        }
        if b.live(PacketKind::Initial) {
            let e = e1 + seq![d];
            assert(rx_rec_ev_ok(b.rs_view()->0, c.rs_view()->0, d, cx.path, cx.packets, cx.now, cx.tp));
            lemma_sound_one(b.rs_view()->0, c.rs_view()->0, d, cx);
            lemma_sound_cat(a.rs_view()->0, b.rs_view()->0, c.rs_view()->0, e1, seq![d], cx);
            assert(e[0] == RxRecEv::Burst(i as nat));
            assert(e[1] == d);
            assert(Connection::rx_after_work(a, c, e, cx, i));
        } else {
            if a.live(PacketKind::Initial) {
                // The record owed no discard, so `a`'s Initial space was not live either.
                assert(r1.discarded);
                let x = choose|x: int| 0 <= x < e1.len() && e1[x] == d;
                assert(false);
            }
            assert(Connection::rx_after_work(a, c, e1, cx, i));
        }
    }

    // ---- A packet (`on_packet_b`).

    /// Packet `i`'s work: every event at packet `i`.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_packet_work(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx, i: int) -> bool {
        &&& Connection::rx_work(a, b, evs, cx)
        &&& forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(cx.packets, #[trigger] evs[x]).0 == i
    }

    pub(super) proof fn lemma_packet_frames(a: Connection, b: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int, done: bool)
        requires
            Connection::rx_frames_work(a, b, e, cx, i, done),
        ensures
            Connection::rx_packet_work(a, b, e, cx, i),
    {
        reveal(Connection::rx_frames_work);
        reveal(Connection::rx_packet_work);
    }

    /// The frames, all handled, then the record: the record is owed by the frames' ACK events (RFC 9000 §13.1).
    pub(super) proof fn lemma_packet_cat(a: Connection, b: Connection, c: Connection, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            Connection::rx_frames_work(a, b, e1, cx, i, true),
            b.phase_spec() is Open,
            Connection::rx_after_work(b, c, e2, cx, i),
            b.amp_grew(a),
            b.hs_path == a.hs_path,
            0 <= i < cx.packets.len(),
        ensures
            Connection::rx_packet_work(a, c, e1 + e2, cx, i),
    {
        reveal(Connection::rx_frames_work);
        reveal(Connection::rx_after_work);
        reveal(Connection::rx_packet_work);
        reveal(Connection::rx_work);
        let e = e1 + e2;
        let (r1, r2, r) = (b.rx_rec_req(a, cx.path), c.rx_rec_req(b, cx.path), c.rx_rec_req(a, cx.path));
        let (ki, pni) = (cx.packets[i].kind, cx.packets[i].pn);
        assert forall|k: PacketKind, pn: u64| a.recv(k).received_pns().contains(pn) implies #[trigger] c.recv(k).received_pns().contains(pn) by {
            assert(b.recv(k).received_pns().contains(pn));
        }
        assert forall|x: (PacketKind, u64)| #[trigger] (r.recorded)(x) <==> (r1.recorded)(x) || (r2.recorded)(x) by {
            assert(a.recv(x.0).received_pns().contains(x.1) ==> b.recv(x.0).received_pns().contains(x.1));
            assert(b.recv(x.0).received_pns().contains(x.1) ==> c.recv(x.0).received_pns().contains(x.1));
        }
        lemma_contains_cat(e1, e2);
        assert(rx_evs_before(cx.packets, e1, e2));
        lemma_sound_cat(a.rs_view()->0, b.rs_view()->0, c.rs_view()->0, e1, e2, cx);
        lemma_order_cat(cx.packets, e1, e2);
        // The record of packet `i` is owed its ACK frames' events, which the frames had, and its allowance, the record's.
        assert forall|k: PacketKind, pn: u64| #[trigger] (r.recorded)((k, pn)) implies exists|i2: int|
            {
                &&& 0 <= i2 < cx.packets.len()
                &&& #[trigger] cx.packets[i2].kind == k
                &&& cx.packets[i2].pn == pn
                &&& forall|j: int| 0 <= j < cx.packets[i2].frames.len() && #[trigger] cx.packets[i2].frames[j] is Ack
                    ==> e.contains(RxRecEv::Ack(i2 as nat, j as nat))
                &&& e.contains(RxRecEv::Burst(i2 as nat))
            } by {
            if (r1.recorded)((k, pn)) {
                let i2 = choose|i2: int|
                    {
                        &&& 0 <= i2 < cx.packets.len()
                        &&& #[trigger] cx.packets[i2].kind == k
                        &&& cx.packets[i2].pn == pn
                        &&& forall|j: int| 0 <= j < cx.packets[i2].frames.len() && #[trigger] cx.packets[i2].frames[j] is Ack
                            ==> e1.contains(RxRecEv::Ack(i2 as nat, j as nat))
                        &&& e1.contains(RxRecEv::Burst(i2 as nat))
                    };
                assert(cx.packets[i2].kind == k);
            } else {
                assert((r2.recorded)((k, pn)));
                assert(cx.packets[i].kind == k);
            }
        }
        assert forall|v: RxRecEv| #[trigger] e.contains(v) implies rx_ev_recorded(v, cx.packets, r) by {
            if e1.contains(v) {
                assert(rx_ev_recorded(v, cx.packets, r1));
            } else {
                let x = choose|x: int| 0 <= x < e2.len() && e2[x] == v;
                assert((r2.recorded)((ki, pni)));
            }
        }
        assert forall|q: PathId| #[trigger] (r.validated)(q) implies exists|i2: nat, j2: nat|
            #[trigger] e.contains(RxRecEv::Validated(q, i2, j2)) by {
            assert(b.paths.has(q));
            assert(!(r2.validated)(q));
            assert((r1.validated)(q));
            let (i2, j2) = choose|i2: nat, j2: nat| #[trigger] e1.contains(RxRecEv::Validated(q, i2, j2));
            assert(e.contains(RxRecEv::Validated(q, i2, j2)));
        }
        if r.discarded {
            if r1.discarded {
                let i2 = choose|i2: nat| #[trigger] e1.contains(RxRecEv::DiscardInitial(i2));
                assert(e.contains(RxRecEv::DiscardInitial(i2)));
            } else {
                assert(r2.discarded);
                assert(e.contains(RxRecEv::DiscardInitial(i as nat)));
            }
        }
        assert(rx_rec_complete(e, cx.path, cx.packets, r));
        assert forall|x: int| 0 <= x < e.len() implies rx_ev_pos(cx.packets, #[trigger] e[x]).0 == i by {
            if x < e1.len() {
                assert(e[x] == e1[x]);
            } else {
                assert(e[x] == e2[x - e1.len()]);
            }
        }
    }

    // ---- The path's admission (`ensure_path`, `count_recv`) and a packet (`on_counted_one_b`).

    /// The datagram's path admitted: at most its `AddPath`, only if it was new.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_add_work(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx) -> bool {
        &&& Connection::rx_work(a, b, evs, cx)
        &&& evs.len() <= 1
        &&& forall|x: int| 0 <= x < evs.len() ==> #[trigger] evs[x] == RxRecEv::AddPath(cx.path) && !a.paths.has(cx.path)
        &&& !b.paths.has(cx.path) ==> evs.len() == 0
    }

    pub(super) proof fn lemma_add_still(a: Connection, b: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx)
        requires
            Connection::rx_add_work(a, b, e, cx),
            Connection::rx_still(b, c, cx.path),
            b.amp_grew(a),
            c.amp_grew(b),
            b.hs_path == a.hs_path,
        ensures
            Connection::rx_add_work(a, c, e, cx),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_add_work);
        Connection::lemma_work_still(b, c, cx);
        Connection::lemma_work_cat(a, b, c, e, Seq::<RxRecEv>::empty(), cx);
        assert(e + Seq::<RxRecEv>::empty() =~= e);
    }

    pub(super) proof fn lemma_add_nil(a: Connection, cx: RxCx)
        ensures
            Connection::rx_add_work(a, a, Seq::<RxRecEv>::empty(), cx),
    {
        reveal(Connection::rx_add_work);
        Connection::lemma_still_struct(a, a, cx.path);
        Connection::lemma_work_still(a, a, cx);
    }

    /// `ensure_path` added the path (`b`), and `count_recv` counted the datagram on it (`c`).
    pub(super) proof fn lemma_add_path(a: Connection, b: Connection, c: Connection, cx: RxCx)
        requires
            !a.paths.has(cx.path),
            b.paths.has(cx.path),
            rec_path_in(a.rs_view()->0, b.rs_view()->0, cx.path),
            b == (Connection { paths: b.paths, rs: b.rs, ..a }),
            forall|q: PathId| q != cx.path ==> #[trigger] b.paths.path(q) == a.paths.path(q),
            c == (Connection { paths: c.paths, ..b }),
            c.paths.ids() == b.paths.ids(),
            forall|q: PathId| #[trigger] c.paths.state_spec(q) == b.paths.state_spec(q),
        ensures
            Connection::rx_add_work(a, c, seq![RxRecEv::AddPath(cx.path)], cx),
    {
        reveal(Connection::rx_add_work);
        let e = RxRecEv::AddPath(cx.path);
        assert(seq![e][0] == e);
        assert(c.paths.has(cx.path));
        assert forall|k: PacketKind| #[trigger] c.recv(k).received_pns() == a.recv(k).received_pns() by {
            assert(c.recv(k) == a.recv(k));
        }
        assert(c.live(PacketKind::Initial) == a.live(PacketKind::Initial));
        reveal(Connection::rx_work);
        lemma_sound_one(a.rs_view()->0, c.rs_view()->0, e, cx);
        let req = c.rx_rec_req(a, cx.path);
        assert forall|k: PacketKind, pn: u64| !#[trigger] (req.recorded)((k, pn)) by {
            assert(c.recv(k).received_pns() == a.recv(k).received_pns());
        }
        assert forall|q: PathId| !#[trigger] (req.validated)(q) by {
            if a.paths.has(q) {
                assert(b.paths.path(q) == a.paths.path(q));
            }
        }
        assert(rx_evs_in_order(cx.packets, seq![e]));
    }

    /// Packet `i`'s work in `on_counted_one_b`: at packet `i`, or the path's admission before it.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_one_work(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx, i: int) -> bool {
        &&& Connection::rx_work(a, b, evs, cx)
        &&& forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(cx.packets, #[trigger] evs[x]).0 == i
            || (evs[x] == RxRecEv::AddPath(cx.path) && !a.paths.has(cx.path))
        &&& !b.paths.has(cx.path) ==> evs.len() == 0
    }

    pub(super) proof fn lemma_one_still(a: Connection, b: Connection, cx: RxCx, i: int)
        requires
            Connection::rx_still(a, b, cx.path),
        ensures
            Connection::rx_one_work(a, b, Seq::<RxRecEv>::empty(), cx, i),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_one_work);
        Connection::lemma_work_still(a, b, cx);
    }

    pub(super) proof fn lemma_one_cat(a: Connection, b: Connection, c: Connection, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            Connection::rx_add_work(a, b, e1, cx),
            Connection::rx_packet_work(b, c, e2, cx, i),
            b.amp_grew(a),
            b.hs_path == a.hs_path,
            c.paths.has(cx.path),
            i >= 0,
        ensures
            Connection::rx_one_work(a, c, e1 + e2, cx, i),
    {
        reveal(Connection::rx_add_work);
        reveal(Connection::rx_packet_work);
        reveal(Connection::rx_one_work);
        let e = e1 + e2;
        assert(rx_evs_before(cx.packets, e1, e2));
        Connection::lemma_work_cat(a, b, c, e1, e2, cx);
        assert forall|x: int| 0 <= x < e.len() implies rx_ev_pos(cx.packets, #[trigger] e[x]).0 == i
            || (e[x] == RxRecEv::AddPath(cx.path) && !a.paths.has(cx.path)) by {
            if x < e1.len() {
                assert(e[x] == e1[x]);
            } else {
                assert(e[x] == e2[x - e1.len()]);
            }
        }
    }

    pub(super) proof fn lemma_one_after(a: Connection, b: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            Connection::rx_one_work(a, b, e, cx, i),
            Connection::rx_still(b, c, cx.path),
            b.amp_grew(a),
            c.amp_grew(b),
            b.hs_path == a.hs_path,
        ensures
            Connection::rx_one_work(a, c, e, cx, i),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_one_work);
        Connection::lemma_work_still(b, c, cx);
        Connection::lemma_work_cat(a, b, c, e, Seq::<RxRecEv>::empty(), cx);
        assert(e + Seq::<RxRecEv>::empty() =~= e);
    }

    /// A packet's work records at most the packet.
    pub(super) proof fn lemma_got_one(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            Connection::dgram_frame(a, b),
            Connection::rx_one_work(a, b, evs, cx, i),
        ensures
            Connection::got_one(a, b, cx.packets[i]),
    {
        reveal(Connection::got_one);
        reveal(Connection::dgram_frame);
        reveal(Connection::rx_one_work);
        reveal(Connection::rx_work);
        let req = b.rx_rec_req(a, cx.path);
        assert forall|k: PacketKind, n: u64| #[trigger] b.recv(k).received_pns().contains(n) implies a.recv(k).received_pns().contains(n)
            || k == cx.packets[i].kind && n == cx.packets[i].pn by {
            if !a.recv(k).received_pns().contains(n) {
                assert((req.recorded)((k, n)));
                let j = choose|j: int| 0 <= j < cx.packets.len() && #[trigger] cx.packets[j].kind == k && cx.packets[j].pn == n
                    && evs.contains(RxRecEv::Burst(j as nat));
                let x = choose|x: int| 0 <= x < evs.len() && evs[x] == RxRecEv::Burst(j as nat);
                assert(rx_ev_pos(cx.packets, evs[x]).0 == j);
            }
        }
    }

    /// `lemma_one_taken` of a packet whose recovery events are known (split from `on_counted_one_b` for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_one_got(o: Connection, b: Connection, m: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, p: PlainPacket, r: Result<(), u64>, res: Option<bool>, evs: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            p@.dcid == first && o.gate_spec(path, len, &p),
            b.rxq() == o.rxq(),
            Connection::packet_judged(b, m, p@, r),
            r is Err && (m.phase_spec() is Open || m.phase_spec() is Closing) ==> c.phase_spec() is Closing,
            r matches Err(e) ==> c.phase_spec() is Closing ==> c.close_spec() == Some((false, e, Seq::<u8>::empty())),
            r is Ok ==> c == m,
            res is Some <==> r is Ok && m.phase_spec() is Open,
            res is None ==> !(c.phase_spec() is Open),
            Connection::rx_one_work(o, c, evs, cx, i),
            cx.packets[i] == p@,
            Connection::dgram_frame(o, c),
            c.now == o.now,
        ensures
            Connection::one_judged(o, c, path, len, first, p@, res),
    {
        Connection::lemma_got_one(o, c, evs, cx, i);
        Connection::lemma_one_taken(o, b, m, c, path, len, first, p, r, res);
    }

    /// The path's admission records none.
    pub(super) proof fn lemma_got_no(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx)
        requires
            Connection::rx_add_work(a, b, evs, cx),
            Connection::dgram_frame(a, b),
        ensures
            Connection::got_no(a, b),
    {
        reveal(Connection::got_no);
        reveal(Connection::dgram_frame);
        reveal(Connection::rx_add_work);
        reveal(Connection::rx_work);
        let req = b.rx_rec_req(a, cx.path);
        assert forall|k: PacketKind, n: u64| #[trigger] b.recv(k).received_pns().contains(n) implies a.recv(k).received_pns().contains(n) by {
            if !a.recv(k).received_pns().contains(n) {
                assert((req.recorded)((k, n)));
                let j = choose|j: int| 0 <= j < cx.packets.len() && #[trigger] cx.packets[j].kind == k && cx.packets[j].pn == n
                    && evs.contains(RxRecEv::Burst(j as nat));
                let x = choose|x: int| 0 <= x < evs.len() && evs[x] == RxRecEv::Burst(j as nat);
                assert(evs[x] == RxRecEv::AddPath(cx.path));
            }
        }
    }

    // ---- The datagram's packets (`on_counted_b`).

    /// The packets before `n`: every event at one of them; none while the path is unknown.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_dgram_upto(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx, n: int) -> bool {
        &&& Connection::rx_work(a, b, evs, cx)
        &&& forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(cx.packets, #[trigger] evs[x]).0 < n
        &&& !b.paths.has(cx.path) ==> evs.len() == 0
    }

    pub(super) proof fn lemma_dupto_still(a: Connection, b: Connection, cx: RxCx)
        requires
            Connection::rx_still(a, b, cx.path),
        ensures
            Connection::rx_dgram_upto(a, b, Seq::<RxRecEv>::empty(), cx, 0),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_dgram_upto);
        Connection::lemma_work_still(a, b, cx);
    }

    pub(super) proof fn lemma_dupto_step(a: Connection, b: Connection, c: Connection, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            Connection::rx_dgram_upto(a, b, e1, cx, i),
            Connection::rx_one_work(b, c, e2, cx, i),
            b.amp_grew(a),
            c.amp_grew(b),
            b.hs_path == a.hs_path,
            i >= 0,
        ensures
            Connection::rx_dgram_upto(a, c, e1 + e2, cx, i + 1),
    {
        reveal(Connection::rx_dgram_upto);
        reveal(Connection::rx_one_work);
        let e = e1 + e2;
        assert(rx_evs_before(cx.packets, e1, e2)) by {
            assert forall|x: int, y: int| 0 <= x < e1.len() && 0 <= y < e2.len() implies pos_lt(
                rx_ev_pos(cx.packets, #[trigger] e1[x]), rx_ev_pos(cx.packets, #[trigger] e2[y])) by {
                if !(rx_ev_pos(cx.packets, e2[y]).0 == i) {
                    assert(!b.paths.has(cx.path));
                }
            }
        }
        Connection::lemma_work_cat(a, b, c, e1, e2, cx);
        assert forall|x: int| 0 <= x < e.len() implies rx_ev_pos(cx.packets, #[trigger] e[x]).0 < i + 1 by {
            if x < e1.len() {
                assert(e[x] == e1[x]);
            } else {
                assert(e[x] == e2[x - e1.len()]);
            }
        }
    }

    /// The error's close after the packets (`close_on_error`): at most the path's admission, only while no packet
    /// had an event.
    pub(super) proof fn lemma_dupto_add(a: Connection, b: Connection, c: Connection, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, cx: RxCx, n: int)
        requires
            Connection::rx_dgram_upto(a, b, e1, cx, n),
            Connection::rx_add_work(b, c, e2, cx),
            b.amp_grew(a),
            c.amp_grew(b),
            b.hs_path == a.hs_path,
            n >= 0,
        ensures
            Connection::rx_dgram_upto(a, c, e1 + e2, cx, n),
    {
        reveal(Connection::rx_dgram_upto);
        reveal(Connection::rx_add_work);
        let e = e1 + e2;
        assert(rx_evs_before(cx.packets, e1, e2)) by {
            if e2.len() > 0 {
                assert(e2[0] == RxRecEv::AddPath(cx.path) && !b.paths.has(cx.path));
            }
        }
        Connection::lemma_work_cat(a, b, c, e1, e2, cx);
        assert forall|x: int| 0 <= x < e.len() implies rx_ev_pos(cx.packets, #[trigger] e[x]).0 < n by {
            if x < e1.len() {
                assert(e[x] == e1[x]);
            } else {
                assert(e[x] == e2[x - e1.len()]);
            }
        }
    }

    pub(super) proof fn lemma_dupto_work(a: Connection, b: Connection, e: Seq<RxRecEv>, cx: RxCx, n: int)
        requires
            Connection::rx_dgram_upto(a, b, e, cx, n),
        ensures
            Connection::rx_work(a, b, e, cx),
    {
        reveal(Connection::rx_dgram_upto);
    }
}

/// A sequence of at most one event is in order.
pub proof fn lemma_rx_ev_pos_one(packets: Seq<crate::datagram::SpecPlain>, e: Seq<RxRecEv>)
    requires
        e.len() <= 1,
    ensures
        rx_evs_in_order(packets, e),
{
}

} // verus!
