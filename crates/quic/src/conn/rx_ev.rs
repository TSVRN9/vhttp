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

broadcast use crate::api_spec::path_heard::lemma_tr_refl;

impl Connection {
    /// `on_datagram`'s recovery work from `a` to `b` on the datagram `cx`: the events `evs` are sound, in datagram order,
    /// and complete for what `b` owes against `a`.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_work(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx) -> bool {
        &&& Connection::rx_grew(a, b)
        &&& b.crypto_came(a, cx.packets)
        &&& a.paths.has(cx.path) ==> b.paths.has(cx.path)
        &&& rx_sound(a.rec_st(), b.rec_st(), evs, cx)
        &&& rx_evs_in_order(cx.packets, evs)
        &&& rx_rec_complete(evs, cx.path, cx.packets, b.rx_rec_req(a, cx.path))
        &&& crate::api_spec::path_heard::paths_heard(a.paths, b.paths, evs, a.hs_path, cx, false)
        &&& crate::api_spec::path_reset::resets_traced(a.paths, b.paths, evs, cx.packets)
        &&& Connection::stays(a, b, cx)
    }

    /// Only a datagram with a 1-RTT packet moves the connection to another path (RFC 9000 §9.3): the frames that do so, or that retire the
    /// connection ID in use, come in no other (§12.4). A pass that ended at a packet in error has none (it would be the last of its datagram),
    /// so a further pass has `ask_moved`'s challenge slices still.
    pub(super) open(super) spec fn stays(a: Connection, b: Connection, cx: RxCx) -> bool {
        has_short(cx.packets) || b.paths.active_spec() == a.paths.active_spec()
    }

    /// The received histories only grow (`RecvPns::received_pns`), the Initial space does not come back, nor does an ended connection.
    pub(super) open(super) spec fn rx_grew(a: Connection, b: Connection) -> bool {
        &&& b.live(PacketKind::Initial) ==> a.live(PacketKind::Initial)
        &&& b.phase_spec() is Open ==> a.phase_spec() is Open
        &&& forall|k: PacketKind, pn: u64| a.recv(k).received_pns().contains(pn) ==> #[trigger] b.recv(k).received_pns().contains(pn)
    }

    /// No packet recorded, no path added or removed, the Initial space not discarded, from `a` to `b`.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_owes_base(a: Connection, b: Connection, path: PathId) -> bool {
        &&& forall|k: PacketKind| #[trigger] b.recv(k).received_pns() == a.recv(k).received_pns()
        &&& b.paths.has(path) == a.paths.has(path)
        &&& b.live(PacketKind::Initial) == a.live(PacketKind::Initial)
        &&& b.phase_spec() is Open ==> a.phase_spec() is Open
        &&& b.frames_same(a)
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
        &&& b.paths.active_spec() == a.paths.active_spec()
        &&& crate::api_spec::path_heard::tr_same(a.paths, b.paths)
        &&& Connection::rx_owes_base(a, b, path)
        &&& Connection::rx_no_validated(a, b)
    }

    /// An rx op that is no recovery event (`rx_hush`), adds nothing to a path's history and keeps the
    /// receive state and the paths (`frames_kept_g`).
    pub(super) proof fn lemma_still_quiet(a: Connection, b: Connection, path: PathId, g: nat)
        requires
            Connection::rx_hush(a, b),
            crate::api_spec::path_heard::tr_same(a.paths, b.paths),
            b.paths.active_spec() == a.paths.active_spec(),
            b.frames_marked_g(a, g),
            g == 0,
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

    /// `lemma_still_quiet` where validations may start: what it owes, the paths' step aside.
    pub(super) proof fn lemma_calm_parts(a: Connection, b: Connection, path: PathId, g: nat)
        requires
            Connection::rx_hush(a, b),
            b.frames_marked_g(a, g),
            g == 0,
        ensures
            b.rs == a.rs,
            Connection::rx_owes_base(a, b, path),
            Connection::rx_no_validated(a, b),
    {
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        assert forall|k: PacketKind| #[trigger] b.recv(k).received_pns() == a.recv(k).received_pns() by {
            assert(b.recv(k) == a.recv(k));
        }
    }

    /// A frame helper's frame (`frames_kept_g`) owes nothing.
    pub(super) proof fn lemma_base_frames(a: Connection, b: Connection, path: PathId, g: nat)
        requires
            b.frames_marked_g(a, g),
            g == 0,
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
            b.phase_spec() is Open ==> a.phase_spec() is Open,
            b.frames_same(a),
            b.paths.has(path) == a.paths.has(path),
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
            b.paths.active_spec() == a.paths.active_spec(),
            b.recv_i == a.recv_i,
            b.recv_h == a.recv_h,
            b.recv_1 == a.recv_1,
            b.live_i == a.live_i,
            b.phase_spec() is Open ==> a.phase_spec() is Open,
            b.frames_same(a),
            b.paths.has(path) == a.paths.has(path),
            forall|q: PathId| #[trigger] b.paths.state_spec(q) == a.paths.state_spec(q),
            crate::api_spec::path_heard::tr_same(a.paths, b.paths),
        ensures
            Connection::rx_still(a, b, path),
    {
        Connection::lemma_base_struct(a, b, path);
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
            Connection::stays(a, b, cx),
            Connection::rx_still(a, b, cx.path),
        ensures
            Connection::rx_work(a, b, Seq::<RxRecEv>::empty(), cx),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_work);
        Connection::lemma_came_same(a, b, cx.packets);
        lemma_sound_nil(a.rec_st(), cx);
        crate::api_spec::path_heard::lemma_heard_same(a.paths, b.paths, Seq::empty(), a.hs_path, cx, false);
        let req = b.rx_rec_req(a, cx.path);
        assert forall|k: PacketKind, pn: u64| !#[trigger] (req.recorded)((k, pn)) by {
            assert(b.recv(k).received_pns() == a.recv(k).received_pns());
        }
        assert(rx_evs_in_order(cx.packets, Seq::<RxRecEv>::empty()));
    }

    /// One sound event that owes nothing else.
    pub(super) proof fn lemma_work_one(a: Connection, b: Connection, e: RxRecEv, cx: RxCx)
        requires
            Connection::stays(a, b, cx),
            rx_rec_ev_ok(a.rec_st(), b.rec_st(), e, cx.path, cx.packets, cx.now, cx.tp, cx.at),
            !(e is Burst) && !(e is DiscardInitial) && !(e is AddPath) && !(e is Validated),
            crate::api_spec::path_heard::paths_heard(a.paths, b.paths, seq![e], a.hs_path, cx, false),
            Connection::rx_owes_base(a, b, cx.path),
            Connection::rx_no_validated(a, b),
            b.paths.active_spec() == a.paths.active_spec(),
        ensures
            Connection::rx_work(a, b, seq![e], cx),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_work);
        Connection::lemma_came_same(a, b, cx.packets);
        lemma_sound_one(a.rec_st(), b.rec_st(), e, cx);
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
        Connection::lemma_came_trans(a, b, c, cx.packets);
        lemma_sound_cat(a.rec_st(), b.rec_st(), c.rec_st(), e1, e2, cx);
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
        crate::api_spec::path_heard::lemma_heard_cat(a.paths, b.paths, c.paths, e1, e2, a.hs_path, cx, false);
        crate::api_spec::path_reset::lemma_heard_grew(a.paths, b.paths, e1, a.hs_path, cx, false);
        crate::api_spec::path_reset::lemma_heard_grew(b.paths, c.paths, e2, a.hs_path, cx, false);
        crate::api_spec::path_reset::lemma_resets_cat(a.paths, b.paths, c.paths, e1, e2, cx.packets);
    }

    /// The datagram's work, and what its paths did (`paths_heard` with the count), is `rx_rec_steps` (the relation
    /// `on_datagram_ensures` states).
    pub(super) proof fn lemma_work_steps(a: Connection, b: Connection, e: Seq<RxRecEv>, cx: RxCx, first: bool)
        requires
            Connection::rx_work(a, b, e, cx),
            crate::api_spec::path_heard::paths_heard(a.paths, b.paths, e, a.hs_path, cx, first),
            cx.at == a.paths.active_spec(),
        ensures
            b.crypto_came(a, cx.packets),
            Connection::rx_steps(a, b, cx, first),
    {
        reveal(Connection::rx_work);
        let (o, n) = (a.rec_st(), b.rec_st());
        let t = choose|t: Seq<RecSt>| #[trigger] rx_sound_t(o, n, e, t, cx);
        let w = paths_in(b.rx_paths(a, cx.len, cx.rand), first);
        assert(rx_rec_chain(o, n, e, t, cx.path, cx.packets, cx.now, cx.tp, cx.at, b.rx_rec_req(a, cx.path)));
        assert(rx_paths_ok(w, e, cx.path, cx.packets, cx.now, cx.tp));
        lemma_rx_rec_steps_unfold(a.rs_view(), b.rs_view(), a.ld_run(), b.ld_run(), cx.path, cx.packets, cx.now, cx.tp, b.rx_rec_req(a, cx.path), w);
    }

    /// `rx_rec_steps` of the datagram `cx`, from `a` to `b`.
    pub(super) open(super) spec fn rx_steps(a: Connection, b: Connection, cx: RxCx, first: bool) -> bool {
        rx_rec_steps(a.rs_view(), b.rs_view(), a.ld_run(), b.ld_run(), cx.path, cx.packets, cx.now, cx.tp, b.rx_rec_req(a, cx.path),
            paths_in(b.rx_paths(a, cx.len, cx.rand), first))
    }

    /// `on_datagram`'s relation from `arrive`'s count (`a` to `b`, no event) and the work after it (`b` to `c`).
    pub(super) proof fn lemma_work_arrive(a: Connection, b: Connection, c: Connection, cx: RxCx)
        requires
            b.rs == a.rs,
            b.recv_i == a.recv_i,
            b.recv_h == a.recv_h,
            b.recv_1 == a.recv_1,
            b.live_i == a.live_i,
            b.frames_same(a),
            b.paths.has(cx.path) == a.paths.has(cx.path),
            forall|q: PathId| #[trigger] b.paths.state_spec(q) == a.paths.state_spec(q),
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(b, c, e, cx),
            b.amp_grew(a),
            b.hs_path == a.hs_path,
            Connection::counted(a.paths, b.paths, cx.path, cx.len),
            b.paths.active_spec() == a.paths.active_spec(),
            cx.at == a.paths.active_spec(),
        ensures
            c.crypto_came(a, cx.packets),
            Connection::rx_steps(a, c, cx, true),
    {
        let e = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(b, c, e, cx);
        // The recovery's events from `a`: those from `b`, the count being none.
        Connection::lemma_count_heard(a.paths, b.paths, a.hs_path, cx);
        assert(crate::api_spec::path_heard::paths_heard(b.paths, c.paths, e, a.hs_path, cx, false) && c.crypto_came(b, cx.packets)) by {
            reveal(Connection::rx_work);
        }
        Connection::lemma_came_same(a, b, cx.packets);
        Connection::lemma_came_trans(a, b, c, cx.packets);
        crate::api_spec::path_heard::lemma_heard_cat(a.paths, b.paths, c.paths, Seq::empty(), e, a.hs_path, cx, true);
        assert(Seq::<RxRecEv>::empty() + e =~= e);
        assert(crate::api_spec::path_reset::resets_traced(b.paths, c.paths, e, cx.packets)) by {
            reveal(Connection::rx_work);
        }
        crate::api_spec::path_reset::lemma_heard_grew(a.paths, b.paths, Seq::empty(), a.hs_path, cx, true);
        crate::api_spec::path_reset::lemma_heard_grew(b.paths, c.paths, e, a.hs_path, cx, false);
        crate::api_spec::path_reset::lemma_resets_cat(a.paths, b.paths, c.paths, Seq::empty(), e, cx.packets);
        Connection::lemma_steps_pre(a, b, c, e, cx);
    }

    /// The datagram counted on its path if the connection has it (`arrive`), and nothing else on any path.
    pub(super) open(super) spec fn counted(a: Paths, b: Paths, path: PathId, len: nat) -> bool {
        b == a || {
            &&& a.has(path) && b.has(path)
            &&& b.amp_trace(path) == a.amp_trace(path).push(AmpEv::Recv(len))
            &&& forall|q: PathId| #[trigger] b.ever(q) == a.ever(q)
            &&& forall|q: PathId| q != path ==> #[trigger] b.path(q) == a.path(q)
            &&& crate::api_spec::path_heard::claims_kept(a, b)
        }
    }

    proof fn lemma_count_heard(a: Paths, b: Paths, hs: PathId, cx: RxCx)
        requires
            Connection::counted(a, b, cx.path, cx.len),
        ensures
            crate::api_spec::path_heard::paths_heard(a, b, Seq::empty(), hs, cx, true),
    {
        if b == a {
            crate::api_spec::path_heard::lemma_heard_same(a, b, Seq::empty(), hs, cx, true);
        } else {
            crate::api_spec::path_heard::lemma_heard_one(a, b, cx.path, AmpEv::Recv(cx.len), Seq::empty(), hs, cx, true);
        }
    }

    /// The count validates nothing.
    pub(super) proof fn lemma_count_by(a: Paths, b: Paths, path: PathId, len: nat)
        requires
            Connection::counted(a, b, path, len),
        ensures
            crate::api_spec::path_by::paths_by(a, b, path, ISet::empty()),
    {
        if b == a {
            crate::api_spec::path_heard::lemma_tr_refl(a);
            crate::api_spec::path_by::lemma_by_same(a, b, path, ISet::empty());
        } else {
            crate::api_spec::path_by::lemma_by_one(a, b, path, AmpEv::Recv(len), path, ISet::empty());
        }
    }

    /// The work of a further pass is all of its step.
    pub(super) proof fn lemma_work_pass(a: Connection, b: Connection, cx: RxCx)
        requires
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(a, b, e, cx),
            cx.at == a.paths.active_spec(),
        ensures
            b.crypto_came(a, cx.packets),
            Connection::rx_steps(a, b, cx, false),
    {
        let e = choose|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(a, b, e, cx);
        assert(crate::api_spec::path_heard::paths_heard(a.paths, b.paths, e, a.hs_path, cx, false)) by { reveal(Connection::rx_work); }
        Connection::lemma_work_steps(a, b, e, cx, false);
    }

    /// With no 1-RTT packet the work leaves the active path.
    pub(super) proof fn lemma_work_stays(a: Connection, b: Connection, cx: RxCx)
        requires
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_work(a, b, e, cx),
        ensures
            Connection::stays(a, b, cx),
    {
        reveal(Connection::rx_work);
    }

    /// `rx_steps` from `a` through a step that owes nothing (`arrive`'s count), the paths' step given over both.
    proof fn lemma_steps_pre(a: Connection, b: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx)
        requires
            b.rs == a.rs,
            b.paths.active_spec() == a.paths.active_spec(),
            b.recv_i == a.recv_i,
            b.recv_h == a.recv_h,
            b.recv_1 == a.recv_1,
            b.live_i == a.live_i,
            b.paths.has(cx.path) == a.paths.has(cx.path),
            forall|q: PathId| #[trigger] b.paths.state_spec(q) == a.paths.state_spec(q),
            Connection::rx_work(b, c, e, cx),
            b.amp_grew(a),
            b.hs_path == a.hs_path,
            crate::api_spec::path_heard::paths_heard(a.paths, c.paths, e, a.hs_path, cx, true),
            crate::api_spec::path_reset::resets_traced(a.paths, c.paths, e, cx.packets),
            cx.at == a.paths.active_spec(),
        ensures
            Connection::rx_steps(a, c, cx, true),
    {
        reveal(Connection::rx_work);
        let (r1, r) = (c.rx_rec_req(b, cx.path), c.rx_rec_req(a, cx.path));
        assert forall|x: (PacketKind, u64)| #[trigger] (r.recorded)(x) <==> (r1.recorded)(x) by {
            assert(b.recv(x.0) == a.recv(x.0));
        }
        assert forall|q: PathId| #[trigger] (r.validated)(q) implies (r1.validated)(q) by {
            assert(b.paths.has(q));
        }
        assert(b.live(PacketKind::Initial) == a.live(PacketKind::Initial));
        lemma_complete_as(e, cx.path, cx.packets, r1, r);
        let (o, n) = (a.rec_st(), c.rec_st());
        assert(o == b.rec_st());
        let t = choose|t: Seq<RecSt>| #[trigger] rx_sound_t(o, n, e, t, cx);
        let w = c.rx_paths(a, cx.len, cx.rand);
        assert(rx_rec_chain(o, n, e, t, cx.path, cx.packets, cx.now, cx.tp, cx.at, r));
        assert(rx_paths_ok(w, e, cx.path, cx.packets, cx.now, cx.tp));
        lemma_rx_rec_steps_unfold(a.rs_view(), c.rs_view(), a.ld_run(), c.ld_run(), cx.path, cx.packets, cx.now, cx.tp, r, w);
    }

    // ---- One frame (`on_frame_b`).

    /// Frame `j` of packet `i`'s work: at most one event, at the frame; an ACK handled without error has its event.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_frame_work(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx, i: int, j: int, ok: bool) -> bool {
        &&& crate::api_spec::path_by::paths_by(a.paths, b.paths, a.hs_path, iset![cx.packets[i]])
        &&& Connection::rx_work(a, b, evs, cx)
        &&& evs.len() <= 1
        &&& forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(cx.packets, #[trigger] evs[x]) == (i, j)
        &&& ok ==> rx_frame_has(evs, cx.packets[i].frames[j], i as nat, j as nat)
        &&& ok ==> b.got(a, cx.packets[i].kind, seq![cx.packets[i].frames[j]])
    }

    /// A frame helper that is no recovery event (`rx_quiet`) and keeps the receive state (`frames_kept_g`): the
    /// datagram's frame, and no event.
    pub(super) proof fn lemma_frame_quiet(a: Connection, b: Connection, cx: RxCx, i: int, j: int, ok: bool, g: nat)
        requires
            Connection::stays(a, b, cx),
            Connection::rx_quiet(a, b),
            a.chal_used <= 2 ==> b.chal_used <= 2,
            a.chal_used <= b.chal_used,
            a.paths.wf() && b.paths.wf(),
            b.frames_marked_g(a, g),
            g == 0,
            !(cx.packets[i].frames[j] is Ack) && !(cx.packets[i].frames[j] is PathChallenge),
            !(cx.packets[i].frames[j] is Crypto),
        ensures
            Connection::dgram_frame(a, b),
            Connection::rx_frame_work(a, b, Seq::<RxRecEv>::empty(), cx, i, j, ok),
    {
        Connection::lemma_probes_same(a, b);
        Connection::lemma_fixed_frame(a, b);
        Connection::lemma_still_quiet(a, b, cx.path, g);
        Connection::lemma_frame_still(a, b, cx, i, j, ok);
    }

    /// A connection ID frame `j` of packet `i`: no recovery event, and a move only where a NEW_CONNECTION_ID retired the
    /// active path's connection ID.
    pub(super) proof fn lemma_frame_cid(a: Connection, b: Connection, cx: RxCx, i: int, j: int, ok: bool, g: nat)
        requires
            Connection::rx_quiet_any(a, b),
            a.chal_used <= 2 ==> b.chal_used <= 2,
            a.chal_used <= b.chal_used,
            a.paths.wf() && b.paths.wf(),
            b.frames_marked_g(a, g),
            g == 0,
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] is NewConnectionId || cx.packets[i].frames[j] is RetireConnectionId,
            cx.packets[i].frames[j] is RetireConnectionId ==> b.paths.active_spec() == a.paths.active_spec(),
            // Such a frame comes in a 1-RTT packet alone (RFC 9000 §12.4).
            Connection::stays(a, b, cx),
        ensures
            Connection::dgram_frame(a, b),
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_frame_work(a, b, e, cx, i, j, ok),
    {
        if b.paths.active_spec() == a.paths.active_spec() {
            Connection::lemma_frame_quiet(a, b, cx, i, j, ok, g);
        } else {
            Connection::lemma_probes_same(a, b);
            Connection::lemma_fixed_frame(a, b);
            let m = Connection { paths: a.paths, ..b };
            let e = RxRecEv::Moved(i as nat, j as nat);
            reveal(Connection::rx_frame_work);
            reveal(Connection::rx_work);
            crate::api_spec::path_by::lemma_by_same(a.paths, b.paths, a.hs_path, iset![cx.packets[i]]);
            Connection::lemma_calm_parts(a, b, cx.path, g);
            reveal(Connection::rx_owes_base);
            reveal(Connection::rx_no_validated);
            Connection::lemma_came_same(a, b, cx.packets);
            assert(rx_frame(cx.packets, i as nat, j as nat) == Some(cx.packets[i].frames[j]));
            assert(rx_rec_ev_ok(a.rec_st(), b.rec_st(), e, cx.path, cx.packets, cx.now, cx.tp, cx.at));
            lemma_sound_one(a.rec_st(), b.rec_st(), e, cx);
            assert(seq![e][0] == e);
            crate::api_spec::path_heard::lemma_heard_same(a.paths, b.paths, seq![e], a.hs_path, cx, false);
            let req = b.rx_rec_req(a, cx.path);
            assert forall|k: PacketKind, pn: u64| !#[trigger] (req.recorded)((k, pn)) by {
                assert(b.recv(k).received_pns() == a.recv(k).received_pns());
            }
            assert forall|q: PathId| !#[trigger] (req.validated)(q) by {
                if (req.validated)(q) {
                    assert(a.paths.has(q));
                    assert(b.paths.has(q));
                }
            }
            assert(rx_evs_in_order(cx.packets, seq![e]));
            lemma_crypto_of_one(cx.packets[i].frames[j]);
            Connection::lemma_got_same(a, b, cx.packets[i].kind, seq![cx.packets[i].frames[j]]);
            assert(Connection::rx_frame_work(a, b, seq![e], cx, i, j, ok));
        }
    }

    /// The CRYPTO frame `j` of packet `i` (RFC 9000 §19.6): no recovery event, and at most that frame arrived.
    pub(super) proof fn lemma_frame_crypto(a: Connection, b: Connection, cx: RxCx, i: int, j: int, ok: bool, offset: u64, data: Seq<u8>)
        requires
            Connection::stays(a, b, cx),
            Connection::rx_quiet(a, b),
            a.chal_used <= 2 ==> b.chal_used <= 2,
            a.chal_used <= b.chal_used,
            a.paths.wf() && b.paths.wf(),
            b.frames_kept_g(a, data.len()),
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] == (SpecFrame::Crypto { offset, data }),
            b.crypto_took(a, cx.packets[i].kind, offset, data, ok),
        ensures
            Connection::dgram_frame(a, b),
            Connection::rx_frame_work(a, b, Seq::<RxRecEv>::empty(), cx, i, j, ok),
    {
        Connection::lemma_probes_same(a, b);
        Connection::lemma_fixed_frame(a, b);
        reveal(Connection::rx_frame_work);
        crate::api_spec::path_by::lemma_by_same(a.paths, b.paths, a.hs_path, iset![cx.packets[i]]);
        reveal(Connection::rx_work);
        lemma_sound_nil(a.rec_st(), cx);
        crate::api_spec::path_heard::lemma_heard_same(a.paths, b.paths, Seq::empty(), a.hs_path, cx, false);
        Connection::lemma_came_took(a, b, cx.packets, i, j, offset, data, ok);
        let req = b.rx_rec_req(a, cx.path);
        assert forall|k: PacketKind, pn: u64| !#[trigger] (req.recorded)((k, pn)) by {
            assert(b.recv(k) == a.recv(k));
        }
        assert(rx_evs_in_order(cx.packets, Seq::<RxRecEv>::empty()));
    }

    pub(super) proof fn lemma_frame_still(a: Connection, b: Connection, cx: RxCx, i: int, j: int, ok: bool)
        requires
            Connection::stays(a, b, cx),
            Connection::rx_still(a, b, cx.path),
            !(ok && (cx.packets[i].frames[j] is Ack || cx.packets[i].frames[j] is PathChallenge)),
            !(cx.packets[i].frames[j] is Crypto),
        ensures
            Connection::rx_frame_work(a, b, Seq::<RxRecEv>::empty(), cx, i, j, ok),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_frame_work);
        crate::api_spec::path_by::lemma_by_same(a.paths, b.paths, a.hs_path, iset![cx.packets[i]]);
        Connection::lemma_work_still(a, b, cx);
        lemma_crypto_of_one(cx.packets[i].frames[j]);
        Connection::lemma_got_same(a, b, cx.packets[i].kind, seq![cx.packets[i].frames[j]]);
    }

    /// A live space's keys were never discarded.
    pub(super) proof fn lemma_space_kept(&self, k: PacketKind)
        requires
            self.wf(),
            self.live(k),
        ensures
            crate::api_spec::ld_heard::space_kept(self.ld_run(), k),
    {
        reveal(parts::wf_pn);
        assert(self.wf_pn());
        self.rs.lemma_wf();
        self.rs.lemma_ld_state();
    }

    /// RFC 9002 A.7 on frame `j` of packet `i`.
    pub(super) proof fn lemma_frame_ack(a: Connection, b: Connection, cx: RxCx, i: int, j: int, ok: bool, aa: SpecAck)
        requires
            Connection::stays(a, b, cx),
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] == SpecFrame::Ack(aa),
            crate::conn::rx_rec::rec_ack_step(a.rs_view()->0, b.rs_view()->0, cx.packets[i].kind, aa, cx.now, cx.tp),
            crate::api_spec::ld_heard::ld_acked(a.ld_run(), b.ld_run(), cx.packets[i].kind, aa, cx.now, cx.tp),
            crate::api_spec::ld_heard::ld_on(a.ld_run(), b.ld_run(), crate::api_spec::evict::path_slot(cx.at)),
            b.paths.active_spec() == a.paths.active_spec(),
            crate::api_spec::ld_heard::space_kept(a.ld_run(), cx.packets[i].kind),
            Connection::rx_owes_base(a, b, cx.path),
            Connection::rx_no_validated(a, b),
            crate::api_spec::path_heard::tr_same(a.paths, b.paths),
        ensures
            Connection::rx_frame_work(a, b, seq![RxRecEv::Ack(i as nat, j as nat)], cx, i, j, ok),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_frame_work);
        crate::api_spec::path_by::lemma_by_same(a.paths, b.paths, a.hs_path, iset![cx.packets[i]]);
        let e = RxRecEv::Ack(i as nat, j as nat);
        assert(rx_frame(cx.packets, i as nat, j as nat) == Some(SpecFrame::Ack(aa)));
        crate::api_spec::path_heard::lemma_heard_same(a.paths, b.paths, seq![e], a.hs_path, cx, false);
        Connection::lemma_work_one(a, b, e, cx);
        assert(seq![e][0] == e);
        lemma_crypto_of_one(cx.packets[i].frames[j]);
        Connection::lemma_got_same(a, b, cx.packets[i].kind, seq![cx.packets[i].frames[j]]);
    }

    /// RFC 9000 §8.2.2 on frame `j` of packet `i`, a PATH_CHALLENGE: its data is on the datagram's path, a response owed.
    pub(super) proof fn lemma_frame_challenge(a: Connection, b: Connection, cx: RxCx, i: int, j: int, ok: bool, d: [u8; 8])
        requires
            Connection::stays(a, b, cx),
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] == SpecFrame::PathChallenge(d@),
            b.rs == a.rs,
            b.paths.active_spec() == a.paths.active_spec(),
            Connection::rx_owes_base(a, b, cx.path),
            Connection::rx_no_validated(a, b),
            Connection::challenged(a.paths, b.paths, cx.path, d),
        ensures
            Connection::rx_frame_work(a, b, seq![RxRecEv::Challenge(i as nat, j as nat)], cx, i, j, ok),
    {
        reveal(Connection::rx_frame_work);
        reveal(Connection::rx_owes_base);
        let e = RxRecEv::Challenge(i as nat, j as nat);
        assert(rx_frame(cx.packets, i as nat, j as nat) == Some(SpecFrame::PathChallenge(d@)));
        assert(seq![e].last() == e);
        assert(seq![e].drop_last() =~= Seq::<RxRecEv>::empty());
        reveal_with_fuel(crate::api_spec::path_heard::ev_chals, 2);
        assert(Seq::<Seq<u8>>::empty().push(d@) =~= seq![d@]);
        crate::api_spec::path_heard::lemma_heard_one(a.paths, b.paths, cx.path, AmpEv::Challenged(d), seq![e], a.hs_path, cx, false);
        assert(iset![cx.packets[i]].contains(cx.packets[i]) && cx.packets[i].frames.contains(SpecFrame::PathChallenge(d@)));
        crate::api_spec::path_by::lemma_by_one(a.paths, b.paths, cx.path, AmpEv::Challenged(d), a.hs_path, iset![cx.packets[i]]);
        Connection::lemma_work_one(a, b, e, cx);
        assert(seq![e][0] == e);
        lemma_crypto_of_one(cx.packets[i].frames[j]);
        Connection::lemma_got_same(a, b, cx.packets[i].kind, seq![cx.packets[i].frames[j]]);
    }

    /// The data `d` of a PATH_CHALLENGE arrived on `path`, and nothing else happened to any path.
    pub(super) open(super) spec fn challenged(a: Paths, b: Paths, path: PathId, d: [u8; 8]) -> bool {
        &&& a.has(path) && b.has(path)
        &&& b.amp_trace(path) == a.amp_trace(path).push(AmpEv::Challenged(d))
        &&& forall|q: PathId| #[trigger] b.ever(q) == a.ever(q)
        &&& forall|q: PathId| q != path ==> #[trigger] b.path(q) == a.path(q)
        &&& crate::api_spec::path_heard::claims_kept(a, b)
    }

    /// A PATH_RESPONSE that validated no path: what it moved on the paths, and no recovery event.
    pub(super) proof fn lemma_frame_answer(a: Connection, b: Connection, cx: RxCx, i: int, j: int, ok: bool, d: [u8; 8])
        requires
            Connection::stays(a, b, cx),
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] == SpecFrame::PathResponse(d@),
            b.rs == a.rs,
            b.paths.active_spec() == a.paths.active_spec(),
            Connection::rx_owes_base(a, b, cx.path),
            Connection::rx_no_validated(a, b),
            crate::api_spec::path_heard::paths_step(a.paths, b.paths, crate::api_spec::path_heard::PathWhy::Response(d), cx.now, cx.rand),
        ensures
            Connection::rx_frame_work(a, b, Seq::<RxRecEv>::empty(), cx, i, j, ok),
    {
        reveal(Connection::rx_frame_work);
        reveal(Connection::rx_owes_base);
        lemma_crypto_of_one(cx.packets[i].frames[j]);
        Connection::lemma_got_same(a, b, cx.packets[i].kind, seq![cx.packets[i].frames[j]]);
        assert(rx_frame(cx.packets, i as nat, j as nat) == Some(SpecFrame::PathResponse(d@)));
        crate::api_spec::path_heard::lemma_heard_step(a.paths, b.paths, Seq::empty(), a.hs_path, cx, crate::api_spec::path_heard::PathWhy::Response(d), i as nat, j as nat);
        crate::api_spec::path_by::lemma_by_step(a.paths, b.paths, a.hs_path, crate::api_spec::path_heard::PathWhy::Response(d), cx.now, cx.rand, cx.packets[i], iset![cx.packets[i]]);
        Connection::lemma_work_moved(a, b, cx);
    }

    /// `lemma_work_still` where validations moved: the paths' step is given.
    pub(super) proof fn lemma_work_moved(a: Connection, b: Connection, cx: RxCx)
        requires
            Connection::stays(a, b, cx),
            b.rs == a.rs,
            b.paths.active_spec() == a.paths.active_spec(),
            Connection::rx_owes_base(a, b, cx.path),
            Connection::rx_no_validated(a, b),
            crate::api_spec::path_heard::paths_heard(a.paths, b.paths, Seq::empty(), a.hs_path, cx, false),
        ensures
            Connection::rx_work(a, b, Seq::<RxRecEv>::empty(), cx),
    {
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_work);
        Connection::lemma_came_same(a, b, cx.packets);
        lemma_sound_nil(a.rec_st(), cx);
        let req = b.rx_rec_req(a, cx.path);
        assert forall|k: PacketKind, pn: u64| !#[trigger] (req.recorded)((k, pn)) by {
            assert(b.recv(k).received_pns() == a.recv(k).received_pns());
        }
        assert(rx_evs_in_order(cx.packets, Seq::<RxRecEv>::empty()));
    }

    /// How many of the events of `e`, in datagram order, come before position `pos`.
    pub(super) proof fn lemma_events_before(packets: Seq<SpecPlain>, e: Seq<RxRecEv>, pos: (int, int)) -> (m: int)
        requires
            rx_evs_in_order(packets, e),
        ensures
            0 <= m <= e.len(),
            forall|x: int| 0 <= x < m ==> pos_lt(rx_ev_pos(packets, #[trigger] e[x]), pos),
            forall|x: int| m <= x < e.len() ==> !pos_lt(rx_ev_pos(packets, #[trigger] e[x]), pos),
        decreases e.len(),
    {
        if e.len() == 0 {
            0
        } else if pos_lt(rx_ev_pos(packets, e.last()), pos) {
            assert forall|x: int| 0 <= x < e.len() implies pos_lt(rx_ev_pos(packets, #[trigger] e[x]), pos) by {
                if x < e.len() - 1 {
                    assert(pos_lt(rx_ev_pos(packets, e[x]), rx_ev_pos(packets, e[e.len() - 1])));
                }
            }
            e.len() as int
        } else {
            let d = e.drop_last();
            assert(rx_evs_in_order(packets, d)) by {
                assert forall|x: int, y: int| 0 <= x < y < d.len() implies pos_lt(rx_ev_pos(packets, #[trigger] d[x]), rx_ev_pos(packets, #[trigger] d[y])) by {
                    assert(d[x] == e[x] && d[y] == e[y]);
                }
            }
            let m = Connection::lemma_events_before(packets, d, pos);
            assert forall|x: int| 0 <= x < m implies pos_lt(rx_ev_pos(packets, #[trigger] e[x]), pos) by {
                assert(e[x] == d[x]);
            }
            assert forall|x: int| m <= x < e.len() implies !pos_lt(rx_ev_pos(packets, #[trigger] e[x]), pos) by {
                if x < e.len() - 1 {
                    assert(e[x] == d[x]);
                }
            }
            m
        }
    }

    /// `rx_frames_work` of the packet whose end went back to another path, or closed (`settle_stranding`).
    pub(super) proof fn lemma_work_settled(a: Connection, s: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int, j: int, ok: bool, ok2: bool) -> (e2: Seq<RxRecEv>)
        requires
            Connection::rx_frames_work(a, s, e, cx, i, ok),
            Connection::rx_quiet_any(s, c),
            c.frames_marked_g(s, 0),
            c.rs == s.rs,
            Connection::crx_kept(s, c),
            s.paths.wf(),
            c.paths.wf(),
            s.hs_path == a.hs_path,
            s.amp_grew(a),
            c.phase_spec() is Open ==> s.phase_spec() is Open && ok == ok2,
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] is NewConnectionId,
            forall|x: int| j < x < cx.packets[i].frames.len() ==> !(#[trigger] cx.packets[i].frames[x] is NewConnectionId),
            has_short(cx.packets),
        ensures
            Connection::rx_frames_work(a, c, e2, cx, i, ok2),
    {
        reveal(Connection::rx_frames_work);
        let e2 = Connection::lemma_work_rehome(a, s, c, e, cx, i, j);
        crate::api_spec::path_by::lemma_by_same(s.paths, c.paths, a.hs_path, iset![cx.packets[i]]);
        crate::api_spec::path_by::lemma_by_cat(a.paths, s.paths, c.paths, a.hs_path, iset![cx.packets[i]], iset![cx.packets[i]], iset![cx.packets[i]]);
        assert(c.ld_run() == s.ld_run());
        if ok2 && c.phase_spec() is Open {
            let k = cx.packets[i].kind;
            let (fs, none) = (cx.packets[i].frames, Seq::<SpecFrame>::empty());
            assert(c.frames_same(s));
            Connection::lemma_got_same(s, c, k, none);
            Connection::lemma_got_cat(a, s, c, k, fs, none);
            assert(fs + none =~= fs);
            assert(rx_acks_in(e2, cx.packets, i)) by {
                assert(rx_acks_in(e, cx.packets, i));
            }
        }
        e2
    }

    /// The packet's end moved the connection (`settle_stranding`): for the NEW_CONNECTION_ID at frame `j`, which no later move
    /// follows. The events `e2` are `e` with that move in its place.
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_work_rehome(a: Connection, s: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int, j: int) -> (e2: Seq<RxRecEv>)
        requires
            Connection::rx_work(a, s, e, cx),
            Connection::rx_quiet_any(s, c),
            c.frames_marked_g(s, 0),
            s.paths.wf(),
            c.paths.wf(),
            s.hs_path == a.hs_path,
            s.amp_grew(a),
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] is NewConnectionId,
            has_short(cx.packets),
            forall|x: int| 0 <= x < e.len() ==> rx_ev_pos(cx.packets, #[trigger] e[x]).0 == i && rx_ev_pos(cx.packets, e[x]).1 < cx.packets[i].frames.len(),
            // `j` is the packet's last NEW_CONNECTION_ID, so no move stands after it.
            forall|x: int| j < x < cx.packets[i].frames.len() ==> !(#[trigger] cx.packets[i].frames[x] is NewConnectionId),
        ensures
            Connection::rx_work(a, c, e2, cx),
            forall|x: int| 0 <= x < e2.len() ==> rx_ev_pos(cx.packets, #[trigger] e2[x]).0 == i && rx_ev_pos(cx.packets, e2[x]).1 < cx.packets[i].frames.len(),
            forall|v: RxRecEv| #[trigger] e.contains(v) ==> e2.contains(v),
    {
        let m = Connection { paths: s.paths, ..c };
        Connection::lemma_still_quiet(s, m, cx.path, 0);
        Connection::lemma_work_still(s, m, cx);
        let none = Seq::<RxRecEv>::empty();
        assert(rx_evs_before(cx.packets, e, none));
        Connection::lemma_work_cat(a, s, m, e, none, cx);
        assert(e + none =~= e);
        reveal(Connection::rx_work);
        assert(c.rec_st() == (RecSt { active: c.rec_st().active, ..m.rec_st() }));
        let e2 = Connection::lemma_rec_moved(a.rec_st(), m.rec_st(), c.rec_st(), e, cx, i, j);
        Connection::lemma_rehome_rest(a, s, m, c, e, e2, cx, i, j);
        Connection::lemma_paths_blind(c, m);
        assert(c.crypto_came(a, cx.packets));
        e2
    }

    /// A move put between the events before it and those after: in order still, with the same events and the move.
    #[verifier::spinoff_prover]
    proof fn lemma_moved_in(packets: Seq<SpecPlain>, e: Seq<RxRecEv>, n: int, i: nat, j: nat)
        requires
            rx_evs_in_order(packets, e),
            0 <= n <= e.len(),
            forall|x: int| 0 <= x < n ==> pos_lt(rx_ev_pos(packets, #[trigger] e[x]), (i as int, j as int)),
            forall|x: int| n <= x < e.len() ==> pos_lt((i as int, j as int), rx_ev_pos(packets, #[trigger] e[x])),
        ensures
            rx_evs_in_order(packets, Connection::moved_in(e, n, i, j)),
            Connection::moved_in(e, n, i, j).len() == e.len() + 1,
            Connection::moved_in(e, n, i, j)[n] == RxRecEv::Moved(i, j),
            forall|x: int| 0 <= x < n ==> #[trigger] Connection::moved_in(e, n, i, j)[x] == e[x],
            forall|x: int| n < x <= e.len() ==> #[trigger] Connection::moved_in(e, n, i, j)[x] == e[x - 1],
            forall|w: RxRecEv| #[trigger] e.contains(w) ==> Connection::moved_in(e, n, i, j).contains(w),
            forall|w: RxRecEv| #[trigger] Connection::moved_in(e, n, i, j).contains(w) ==> e.contains(w) || w == RxRecEv::Moved(i, j),
    {
        let e2 = Connection::moved_in(e, n, i, j);
        let mv = RxRecEv::Moved(i, j);
        assert(rx_ev_pos(packets, mv) == (i as int, j as int));
        assert forall|x: int, y: int| 0 <= x < y < e2.len() implies pos_lt(rx_ev_pos(packets, #[trigger] e2[x]), rx_ev_pos(packets, #[trigger] e2[y])) by {
            let x0 = if x < n { x } else { x - 1 };
            let y0 = if y < n { y } else { y - 1 };
            if x != n {
                assert(e2[x] == e[x0]);
            }
            if y != n {
                assert(e2[y] == e[y0]);
            }
        }
        assert forall|w: RxRecEv| #[trigger] e.contains(w) implies e2.contains(w) by {
            let y = choose|y: int| 0 <= y < e.len() && e[y] == w;
            if y < n {
                assert(e2[y] == w);
            } else {
                assert(e2[y + 1] == w);
            }
        }
        assert forall|w: RxRecEv| #[trigger] e2.contains(w) implies e.contains(w) || w == mv by {
            let x = choose|x: int| 0 <= x < e2.len() && e2[x] == w;
            if x != n {
                let y = if x < n { x } else { x - 1 };
                assert(e[y] == w);
            }
        }
    }

    /// The events of a packet with its move for frame `j` in place, and the states they run through.
    #[verifier::spinoff_prover]
    proof fn lemma_rec_moved(first: RecSt, last: RecSt, done: RecSt, e: Seq<RxRecEv>, cx: RxCx, i: int, j: int) -> (e2: Seq<RxRecEv>)
        requires
            exists|t: Seq<RecSt>| #[trigger] rx_sound_t(first, last, e, t, cx),
            done == (RecSt { active: done.active, ..last }),
            rx_evs_in_order(cx.packets, e),
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] is NewConnectionId,
            has_short(cx.packets),
            forall|x: int| 0 <= x < e.len() ==> rx_ev_pos(cx.packets, #[trigger] e[x]).0 == i && rx_ev_pos(cx.packets, e[x]).1 < cx.packets[i].frames.len(),
            forall|x: int| j < x < cx.packets[i].frames.len() ==> !(#[trigger] cx.packets[i].frames[x] is NewConnectionId),
        ensures
            exists|t: Seq<RecSt>| #[trigger] rx_sound_t(first, done, e2, t, cx),
            rx_evs_in_order(cx.packets, e2),
            forall|x: int| 0 <= x < e2.len() ==> rx_ev_pos(cx.packets, #[trigger] e2[x]).0 == i && rx_ev_pos(cx.packets, e2[x]).1 < cx.packets[i].frames.len(),
            forall|w: RxRecEv| #[trigger] e.contains(w) ==> e2.contains(w),
            forall|w: RxRecEv| #[trigger] e2.contains(w) ==> e.contains(w) || w == RxRecEv::Moved(i as nat, j as nat),
            e2 == e || exists|n: int| 0 <= n <= e.len() && e2 == #[trigger] Connection::moved_in(e, n, i as nat, j as nat)
                && (forall|x: int| 0 <= x < n ==> pos_lt(rx_ev_pos(cx.packets, #[trigger] e[x]), (i, j)))
                && (forall|x: int| n <= x < e.len() ==> pos_lt((i, j), rx_ev_pos(cx.packets, #[trigger] e[x]))),
    {
        let n = Connection::lemma_events_before(cx.packets, e, (i, j));
        let mv = RxRecEv::Moved(i as nat, j as nat);
        let there = n < e.len() && rx_ev_pos(cx.packets, e[n]) == (i, j);
        assert(rx_frame(cx.packets, i as nat, j as nat) == Some(cx.packets[i].frames[j]));
        let t = choose|t: Seq<RecSt>| #[trigger] rx_sound_t(first, last, e, t, cx);
        assert forall|x: int| 0 <= x < e.len() && #[trigger] e[x] is Moved implies rx_ev_pos(cx.packets, e[x]).1 <= j by {
            assert(rx_rec_ev_ok(t[x], t[x + 1], e[x], cx.path, cx.packets, cx.now, cx.tp, cx.at));
        }
        if !there {
            assert forall|x: int| n <= x < e.len() implies pos_lt((i, j), rx_ev_pos(cx.packets, #[trigger] e[x])) by {
                assert(!pos_lt(rx_ev_pos(cx.packets, e[x]), (i, j)));
                if x > n {
                    assert(pos_lt(rx_ev_pos(cx.packets, e[n]), rx_ev_pos(cx.packets, e[x])));
                }
            }
            Connection::lemma_moved_in(cx.packets, e, n, i as nat, j as nat);
        }
        let e2 = if there { e } else { Connection::moved_in(e, n, i as nat, j as nat) };
        let len: int = e2.len() as int;
        let t2 = Seq::new((len + 1) as nat, |k: int| if k <= n { t[k] } else {
            let b = if there { t[k] } else { t[k - 1] };
            RecSt { active: done.active, ..b }
        });
        assert forall|x: int| n <= x < e.len() && !(there && x == n) implies !(#[trigger] e[x] is Moved) by {
            if e[x] is Moved {
                assert(rx_ev_pos(cx.packets, e[x]).1 <= j);
                if x > n {
                    assert(pos_lt(rx_ev_pos(cx.packets, e[n]), rx_ev_pos(cx.packets, e[x])));
                }
            }
        }
        if there {
            // Only a move stands at a NEW_CONNECTION_ID.
            assert(rx_rec_ev_ok(t[n], t[n + 1], e[n], cx.path, cx.packets, cx.now, cx.tp, cx.at));
            assert(e[n] == mv);
        }
        assert(t2.len() == e2.len() + 1);
        assert(t2[0] == first);
        assert(t2.last() == done) by {
            if len <= n {
                assert(there ==> n < e.len());
            }
        }
        assert forall|x: int| 0 <= x < e2.len() implies rx_rec_ev_ok(t2[x], t2[x + 1], #[trigger] e2[x], cx.path, cx.packets, cx.now, cx.tp, cx.at) by {
            if x < n {
                assert(e2[x] == e[x]);
                assert(rx_rec_ev_ok(t[x], t[x + 1], e[x], cx.path, cx.packets, cx.now, cx.tp, cx.at));
            } else if x == n {
                assert(e2[x] == mv);
                if there {
                    assert(rx_rec_ev_ok(t[x], t[x + 1], e[x], cx.path, cx.packets, cx.now, cx.tp, cx.at));
                }
            } else {
                let y = if there { x } else { x - 1 };
                assert(e2[x] == e[y]);
                assert(rx_rec_ev_ok(t[y], t[y + 1], e[y], cx.path, cx.packets, cx.now, cx.tp, cx.at));
                assert(!(e[y] is Moved));
            }
        }
        assert(rx_sound_t(first, done, e2, t2, cx));
        assert forall|x: int| 0 <= x < e2.len() implies rx_ev_pos(cx.packets, #[trigger] e2[x]).0 == i && rx_ev_pos(cx.packets, e2[x]).1 < cx.packets[i].frames.len() by {
            if !there && x != n {
                let y = if x < n { x } else { x - 1 };
                assert(e2[x] == e[y]);
            }
        }
        e2
    }

    pub(super) open(super) spec fn moved_in(e: Seq<RxRecEv>, n: int, i: nat, j: nat) -> Seq<RxRecEv> {
        e.take(n).push(RxRecEv::Moved(i, j)) + e.skip(n)
    }

    /// What the rest of `rx_work` says of the paths and the recorded request, with the move in place (`m`: before it).
    #[verifier::spinoff_prover]
    proof fn lemma_rehome_rest(a: Connection, s: Connection, m: Connection, c: Connection, e: Seq<RxRecEv>, e2: Seq<RxRecEv>, cx: RxCx, i: int, j: int)
        requires
            Connection::rx_work(a, m, e, cx),
            m == (Connection { paths: s.paths, ..c }),
            Connection::rx_quiet_any(s, c),
            c.frames_marked_g(s, 0),
            s.paths.wf(),
            c.paths.wf(),
            s.hs_path == a.hs_path,
            s.amp_grew(a),
            has_short(cx.packets),
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            forall|w: RxRecEv| #[trigger] e.contains(w) ==> e2.contains(w),
            forall|w: RxRecEv| #[trigger] e2.contains(w) ==> e.contains(w) || w == RxRecEv::Moved(i as nat, j as nat),
            e2 == e || exists|n: int| 0 <= n <= e.len() && e2 == #[trigger] Connection::moved_in(e, n, i as nat, j as nat)
                && (forall|x: int| 0 <= x < n ==> pos_lt(rx_ev_pos(cx.packets, #[trigger] e[x]), (i, j)))
                && (forall|x: int| n <= x < e.len() ==> pos_lt((i, j), rx_ev_pos(cx.packets, #[trigger] e[x]))),
        ensures
            crate::api_spec::path_heard::paths_heard(a.paths, c.paths, e2, a.hs_path, cx, false),
            crate::api_spec::path_reset::resets_traced(a.paths, c.paths, e2, cx.packets),
            rx_rec_complete(e2, cx.path, cx.packets, c.rx_rec_req(a, cx.path)),
    {
        reveal(Connection::rx_work);
        let none = Seq::<RxRecEv>::empty();
        let mv = RxRecEv::Moved(i as nat, j as nat);
        assert(e + none =~= e);
        // The paths: as `m`'s, but for the move and the IDs.
        crate::api_spec::path_heard::lemma_heard_same(s.paths, c.paths, none, a.hs_path, cx, false);
        crate::api_spec::path_reset::lemma_heard_grew(a.paths, s.paths, e, a.hs_path, cx, false);
        crate::api_spec::path_reset::lemma_heard_grew(s.paths, c.paths, none, a.hs_path, cx, false);
        crate::api_spec::path_heard::lemma_heard_cat(a.paths, s.paths, c.paths, e, none, a.hs_path, cx, false);
        crate::api_spec::path_reset::lemma_resets_cat(a.paths, s.paths, c.paths, e, none, cx.packets);
        assert(crate::api_spec::path_heard::paths_heard(a.paths, c.paths, e2, a.hs_path, cx, false)) by {
            if e2 != e {
                let n = choose|n: int| 0 <= n <= e.len() && e2 == #[trigger] Connection::moved_in(e, n, i as nat, j as nat)
                    && (forall|x: int| 0 <= x < n ==> pos_lt(rx_ev_pos(cx.packets, #[trigger] e[x]), (i, j)))
                    && (forall|x: int| n <= x < e.len() ==> pos_lt((i, j), rx_ev_pos(cx.packets, #[trigger] e[x])));
                crate::api_spec::path_heard::lemma_heard_inserted(a.paths, c.paths, e, n, i as nat, j as nat, a.hs_path, cx);
            }
        }
        assert(crate::api_spec::path_reset::resets_traced(a.paths, c.paths, e2, cx.packets)) by {
            assert forall|x: int| 0 <= x < e2.len() implies crate::api_spec::path_reset::reset_traced(a.paths, c.paths, #[trigger] e2[x], cx.packets) by {
                if e2[x] != mv {
                    assert(e2.contains(e2[x]));
                    assert(e.contains(e2[x]));
                    let y = choose|y: int| 0 <= y < e.len() && e[y] == e2[x];
                    assert(crate::api_spec::path_reset::reset_traced(a.paths, c.paths, e[y], cx.packets));
                }
            }
        }
        let (r1, r2) = (m.rx_rec_req(a, cx.path), c.rx_rec_req(a, cx.path));
        assert(rx_rec_complete(e2, cx.path, cx.packets, r2)) by {
            assert forall|q: PathId| #[trigger] (r2.validated)(q) implies (r1.validated)(q) by {
                assert(a.paths.has(q));
                assert(s.paths.has(q));
                assert(c.paths.has(q));
            }
            assert forall|k: PacketKind, pn: u64| #[trigger] (r2.recorded)((k, pn)) implies (r1.recorded)((k, pn)) by {
                assert(c.recv(k) == m.recv(k));
            }
            assert forall|w: RxRecEv| #[trigger] e2.contains(w) implies rx_ev_recorded(w, cx.packets, r2) by {
                if w != mv {
                    assert(e.contains(w));
                }
            }
            assert(r2.new_path ==> r1.new_path);
            assert(r2.discarded ==> r1.discarded);
            assert(r2.shut == r1.shut);
        }
    }

    /// A path the PATH_RESPONSE step validated has, in its trace, the answer that did it.
    proof fn lemma_answer_traced(a: Paths, b: Paths, q: PathId, cx: RxCx, i: nat, j: nat, d: [u8; 8])
        requires
            a.wf(),
            b.wf(),
            a.has(q),
            !(a.state_spec(q) is Validated),
            b.state_spec(q) is Validated,
            crate::api_spec::path_heard::paths_step(a, b, crate::api_spec::path_heard::PathWhy::Response(d), cx.now, cx.rand),
            rx_frame(cx.packets, i, j) == Some(SpecFrame::PathResponse(d@)),
        ensures
            crate::api_spec::path_reset::answered_by(a, b, q, cx.packets, i, j),
    {
        reveal(crate::api_spec::path_heard::paths_step);
        let (t, u) = (crate::api_spec::path_heard::tr(a, q), crate::api_spec::path_heard::tr(b, q));
        assert(b.ever(q) == a.ever(q));
        a.lemma_val(q);
        b.lemma_val(q);
        assert(crate::api_spec::path_heard::tr_grew(t, u));
        assert forall|m: int| t.len() <= m < u.len() implies !(#[trigger] u[m] is Validated) by {
            assert(crate::api_spec::path_heard::why_ok(crate::api_spec::path_heard::PathWhy::Response(d), u[m], cx.now, cx.rand));
        }
        let n = crate::api_spec::path_reset::lemma_validating(t, u);
        assert(crate::api_spec::path_heard::why_ok(crate::api_spec::path_heard::PathWhy::Response(d), u[n], cx.now, cx.rand));
        assert(crate::api_spec::path_reset::validates_at(t, u, n, d));
    }

    /// RFC 9000 §9.4 on frame `j` of packet `i`, a PATH_RESPONSE that validated `q` (and only `q`).
    pub(super) proof fn lemma_frame_validated(a: Connection, b: Connection, q: PathId, cx: RxCx, i: int, j: int, ok: bool, d: [u8; 8])
        requires
            Connection::stays(a, b, cx),
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            cx.packets[i].frames[j] is PathResponse,
            crate::api_spec::path_heard::paths_step(a.paths, b.paths, crate::api_spec::path_heard::PathWhy::Response(d), cx.now, cx.rand),
            cx.packets[i].frames[j] == SpecFrame::PathResponse(d@),
            rec_step_validated(a.rs_view()->0, b.rs_view()->0, path_slot(q)),
            crate::api_spec::ld_heard::did_one(a.ld_run(), b.ld_run(), crate::api_spec::ld_run::LdAct::Reset { q: path_slot(q) }),
            Connection::rx_owes_base(a, b, cx.path),
            b.paths.active_spec() == a.paths.active_spec(),
            forall|q2: PathId| #[trigger] Connection::newly_validated(a, b, q2) ==> q2 == q,
            Connection::newly_validated(a, b, q),
            a.paths.wf(),
            b.paths.wf(),
            crate::api_spec::path_heard::answered_since(a.paths, b.paths, q, d),
        ensures
            Connection::rx_frame_work(a, b, seq![RxRecEv::Validated(q, i as nat, j as nat)], cx, i, j, ok),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_frame_work);
        reveal(Connection::rx_work);
        Connection::lemma_came_same(a, b, cx.packets);
        lemma_crypto_of_one(cx.packets[i].frames[j]);
        Connection::lemma_got_same(a, b, cx.packets[i].kind, seq![cx.packets[i].frames[j]]);
        let e = RxRecEv::Validated(q, i as nat, j as nat);
        assert(rx_frame(cx.packets, i as nat, j as nat) == Some(SpecFrame::PathResponse(d@)));
        crate::api_spec::path_heard::lemma_heard_validated(a.paths, b.paths, q, a.hs_path, cx, i as nat, j as nat, d);
        crate::api_spec::path_by::lemma_by_step(a.paths, b.paths, a.hs_path, crate::api_spec::path_heard::PathWhy::Response(d), cx.now, cx.rand, cx.packets[i], iset![cx.packets[i]]);
        assert(seq![e][0] == e);
        Connection::lemma_answer_traced(a.paths, b.paths, q, cx, i as nat, j as nat, d);
        assert(crate::api_spec::path_reset::resets_traced(a.paths, b.paths, seq![e], cx.packets));
        lemma_sound_one(a.rec_st(), b.rec_st(), e, cx);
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
        &&& crate::api_spec::path_by::paths_by(a.paths, b.paths, a.hs_path, iset![cx.packets[i]])
        &&& Connection::rx_work(a, b, evs, cx)
        &&& forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(cx.packets, #[trigger] evs[x]).0 == i
            && rx_ev_pos(cx.packets, evs[x]).1 < n
        &&& forall|j: int| 0 <= j < n ==> rx_frame_has(evs, #[trigger] cx.packets[i].frames[j], i as nat, j as nat)
        &&& b.got(a, cx.packets[i].kind, cx.packets[i].frames.take(n))
        &&& crate::api_spec::ld_frames::ld_frames(a.ld_run(), b.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames.take(n)), cx.now, cx.tp)
    }

    /// Packet `i`'s first frames, however many, are what recovery did.
    pub(super) open(super) spec fn ld_cut(a: Connection, b: Connection, cx: RxCx, i: int) -> bool {
        crate::api_spec::ld_frames::ld_upto(a.ld_run(), b.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames), cx.now, cx.tp)
    }

    /// Packet `i`'s frames' work: every event at one of its frames; when they all ran (`ok` and still open), each ACK
    /// has its event.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_frames_work(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx, i: int, ok: bool) -> bool {
        &&& crate::api_spec::path_by::paths_by(a.paths, b.paths, a.hs_path, iset![cx.packets[i]])
        &&& Connection::rx_work(a, b, evs, cx)
        &&& forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(cx.packets, #[trigger] evs[x]).0 == i
            && rx_ev_pos(cx.packets, evs[x]).1 < cx.packets[i].frames.len()
        &&& Connection::ld_cut(a, b, cx, i)
        &&& ok && b.phase_spec() is Open ==> rx_acks_in(evs, cx.packets, i) && b.got(a, cx.packets[i].kind, cx.packets[i].frames)
            && crate::api_spec::ld_frames::ld_frames(a.ld_run(), b.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames), cx.now, cx.tp)
    }

    /// Frame `j` of packet `i`, taken: what recovery and the paths did (`api_spec::ld_resp::frame_moved`).
    pub(super) proof fn lemma_frame_moved(a: Connection, b: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int, j: int)
        requires
            Connection::rx_frame_work(a, b, e, cx, i, j, true),
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            b.paths.ids() == a.paths.ids(),
            a.paths.wf(),
            b.paths.wf(),
            paths_took(a.paths, b.paths, a.hs_path, cx.path, seq![cx.packets[i].frames[j]]),
            cx.packets[i].frames[j] matches SpecFrame::PathResponse(y) ==> crate::api_spec::ld_resp::resp_step(a.ld_run(), b.ld_run(), a.paths, b.paths, y),
            crate::path::stays_home(a.paths, b.paths),
        ensures
            crate::api_spec::ld_resp::frame_moved(a.ld_run(), b.ld_run(), a.paths, b.paths, a.hs_path, cx.path, (cx.packets[i].kind, cx.packets[i].frames[j]), cx.now, cx.tp),
    {
        reveal(Connection::rx_frame_work);
        reveal(Connection::rx_work);
        crate::api_spec::ld_frames::lemma_frame_did(a.rec_st(), b.rec_st(), e, cx, i, j);
        crate::api_spec::path_reset::lemma_heard_grew(a.paths, b.paths, e, a.hs_path, cx, false);
        crate::api_spec::ld_resp::lemma_stays_validated(a.paths, b.paths);
    }

    pub(super) proof fn lemma_upto_nil(a: Connection, cx: RxCx, i: int)
        ensures
            Connection::rx_frames_upto(a, a, Seq::<RxRecEv>::empty(), cx, i, 0),
    {
        reveal(Connection::rx_frames_upto);
        crate::api_spec::path_by::lemma_by_same(a.paths, a.paths, a.hs_path, iset![cx.packets[i]]);
        Connection::lemma_still_struct(a, a, cx.path);
        Connection::lemma_work_still(a, a, cx);
        assert(cx.packets[i].frames.take(0) =~= Seq::<SpecFrame>::empty());
        Connection::lemma_got_same(a, a, cx.packets[i].kind, cx.packets[i].frames.take(0));
        crate::api_spec::ld_frames::lemma_idle_refl(a.ld_run());
        crate::api_spec::ld_frames::lemma_frames_nil(a.ld_run(), a.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames.take(0)), cx.now, cx.tp);
    }

    pub(super) proof fn lemma_upto_step(a: Connection, b: Connection, c: Connection, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, cx: RxCx, i: int, j: int, ok: bool)
        requires
            Connection::rx_frames_upto(a, b, e1, cx, i, j),
            Connection::rx_frame_work(b, c, e2, cx, i, j, ok),
            b.amp_grew(a),
            b.hs_path == a.hs_path,
            0 <= i < cx.packets.len(),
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
        crate::api_spec::path_by::lemma_by_cat(a.paths, b.paths, c.paths, a.hs_path, iset![cx.packets[i]], iset![cx.packets[i]], iset![cx.packets[i]]);
        lemma_contains_cat(e1, e2);
        Connection::lemma_cut_step(a, b, c, e2, cx, i, j, ok);
        assert forall|x: int| 0 <= x < e.len() implies rx_ev_pos(cx.packets, #[trigger] e[x]).0 == i
            && rx_ev_pos(cx.packets, e[x]).1 < j + 1 by {
            if x < e1.len() {
                assert(e[x] == e1[x]);
            } else {
                assert(e[x] == e2[x - e1.len()]);
            }
        }
        if ok {
            let fs = cx.packets[i].frames;
            Connection::lemma_got_cat(a, b, c, cx.packets[i].kind, fs.take(j), seq![fs[j]]);
            assert(fs.take(j) + seq![fs[j]] =~= fs.take(j + 1));
            Connection::lemma_upto_ran(a, b, c, e2, cx, i, j);
            assert forall|j2: int| 0 <= j2 < j + 1 implies rx_frame_has(e, #[trigger] cx.packets[i].frames[j2], i as nat, j2 as nat) by {
                if j2 < j {
                    assert(rx_frame_has(e1, cx.packets[i].frames[j2], i as nat, j2 as nat));
                }
            }
        }
    }

    /// Frame `j`, which may have failed: the first `j` frames did what recovery did, or the first `j + 1`.
    proof fn lemma_cut_step(a: Connection, b: Connection, c: Connection, e2: Seq<RxRecEv>, cx: RxCx, i: int, j: int, ok: bool)
        requires
            Connection::rx_frame_work(b, c, e2, cx, i, j, ok),
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            crate::api_spec::ld_frames::ld_frames(a.ld_run(), b.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames.take(j)), cx.now, cx.tp),
        ensures
            Connection::ld_cut(a, c, cx, i),
    {
        reveal(Connection::rx_frame_work);
        reveal(Connection::rx_work);
        let (k, fs) = (cx.packets[i].kind, cx.packets[i].frames);
        let (x, y, all) = (crate::api_spec::ld_frames::of_kind(k, fs.take(j)), seq![(k, fs[j])], crate::api_spec::ld_frames::of_kind(k, fs));
        crate::api_spec::ld_frames::lemma_frame_cut(b.rec_st(), c.rec_st(), e2, cx, i, j);
        assert(x =~= all.take(j));
        if c.ld_run() == b.ld_run() {
            crate::api_spec::ld_frames::lemma_upto_first(a.ld_run(), c.ld_run(), all, j, cx.now, cx.tp);
        } else {
            crate::api_spec::ld_frames::lemma_frames_one(b.ld_run(), c.ld_run(), (k, fs[j]), cx.now, cx.tp);
            crate::api_spec::ld_frames::lemma_frames_cat(a.ld_run(), b.ld_run(), c.ld_run(), x, y, cx.now, cx.tp);
            assert(x + y =~= all.take(j + 1));
            crate::api_spec::ld_frames::lemma_upto_first(a.ld_run(), c.ld_run(), all, j + 1, cx.now, cx.tp);
        }
    }

    /// Frame `j`, and what the recovery did for it (`ld_frames`).
    proof fn lemma_upto_ran(a: Connection, b: Connection, c: Connection, e2: Seq<RxRecEv>, cx: RxCx, i: int, j: int)
        requires
            Connection::rx_frame_work(b, c, e2, cx, i, j, true),
            0 <= i < cx.packets.len(),
            0 <= j < cx.packets[i].frames.len(),
            crate::api_spec::ld_frames::ld_frames(a.ld_run(), b.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames.take(j)), cx.now, cx.tp),
        ensures
            crate::api_spec::ld_frames::ld_frames(a.ld_run(), c.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames.take(j + 1)), cx.now, cx.tp),
    {
        reveal(Connection::rx_frame_work);
        reveal(Connection::rx_work);
        let (k, fs) = (cx.packets[i].kind, cx.packets[i].frames);
        crate::api_spec::ld_frames::lemma_frame_did(b.rec_st(), c.rec_st(), e2, cx, i, j);
        crate::api_spec::ld_frames::lemma_frames_one(b.ld_run(), c.ld_run(), (k, fs[j]), cx.now, cx.tp);
        let (x, y) = (crate::api_spec::ld_frames::of_kind(k, fs.take(j)), seq![(k, fs[j])]);
        crate::api_spec::ld_frames::lemma_frames_cat(a.ld_run(), b.ld_run(), c.ld_run(), x, y, cx.now, cx.tp);
        assert(x + y =~= crate::api_spec::ld_frames::of_kind(k, fs.take(j + 1)));
    }

    pub(super) proof fn lemma_upto_fin(a: Connection, b: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int, ok: bool)
        requires
            Connection::rx_frames_upto(a, b, e, cx, i, cx.packets[i].frames.len() as int),
        ensures
            Connection::rx_frames_work(a, b, e, cx, i, ok),
    {
        reveal(Connection::rx_frames_upto);
        reveal(Connection::rx_frames_work);
        assert(cx.packets[i].frames.take(cx.packets[i].frames.len() as int) =~= cx.packets[i].frames);
        crate::api_spec::ld_frames::lemma_upto_all(a.ld_run(), b.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames), cx.now, cx.tp);
    }

    /// The frames that ran, when they did not all.
    pub(super) proof fn lemma_frames_end(a: Connection, b: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int, ok: bool)
        requires
            Connection::rx_frames_work(a, b, e, cx, i, ok),
        ensures
            Connection::rx_frames_work(a, b, e, cx, i, false),
    {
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

    /// What follows packet `i`'s frames: at most the Initial discard, then its record (the only one, and new) and the burst
    /// allowance it opens (RFC 9002 §7.7), both at the packet's end.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_after_work(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx, i: int) -> bool {
        let req = b.rx_rec_req(a, cx.path);
        &&& crate::api_spec::path_by::paths_by(a.paths, b.paths, a.hs_path, iset![cx.packets[i]])
        &&& rx_sound(a.rec_st(), b.rec_st(), evs, cx)
        &&& Connection::rx_grew(a, b)
        &&& b.frames_same(a)
        &&& rx_evs_in_order(cx.packets, evs)
        &&& forall|x: int| 0 <= x < evs.len() ==> #[trigger] evs[x] == RxRecEv::Burst(i as nat) || evs[x] == RxRecEv::DiscardInitial(i as nat)
            || evs[x] == RxRecEv::Moved(i as nat, (rx_frames_len(cx.packets, i as nat) + 2) as nat)
        &&& evs.contains(RxRecEv::Burst(i as nat))
        &&& !req.new_path
        &&& a.paths.has(cx.path) ==> b.paths.has(cx.path)
        &&& req.discarded ==> evs.contains(RxRecEv::DiscardInitial(i as nat))
        &&& forall|q: PathId| !#[trigger] (req.validated)(q)
        &&& forall|x: (PacketKind, u64)| #[trigger] (req.recorded)(x) <==> x == (cx.packets[i].kind, cx.packets[i].pn)
        &&& crate::api_spec::path_heard::paths_heard(a.paths, b.paths, evs, a.hs_path, cx, false)
        &&& Connection::stays(a, b, cx)
    }

    /// No move among the events: a record's.
    pub(super) open(super) spec fn rx_unmoved(evs: Seq<RxRecEv>) -> bool {
        forall|x: int| 0 <= x < evs.len() ==> !(#[trigger] evs[x] is Moved)
    }

    /// Packet `i`'s record, not one of the space's before, and its new allowance. `d` is `a` past the Initial discard that
    /// goes with the first Handshake packet (`validate_hs_path_b`, RFC 9001 §4.9.1).
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_after_record(a: Connection, d: Connection, b: Connection, cx: RxCx, i: int)
        requires
            Connection::stays(a, b, cx),
            0 <= i < cx.packets.len(),
            d == a || Connection::hs_validated(a, d) && cx.packets[i].kind is Handshake,
            d.paths.ids() == a.paths.ids(),
            d.paths.active_spec() == a.paths.active_spec(),
            forall|q: PathId| q != a.hs_path ==> #[trigger] d.paths.state_spec(q) == a.paths.state_spec(q),
            rec_step_burst_reset(d.rs_view()->0, b.rs_view()->0),
            crate::api_spec::ld_heard::did_one(d.ld_run(), b.ld_run(), crate::api_spec::ld_run::LdAct::Burst),
            !a.recv(cx.packets[i].kind).received_pns().contains(cx.packets[i].pn),
            forall|j: PacketKind| #[trigger] b.recv(j).received_pns() == if j == cx.packets[i].kind {
                a.recv(j).received_pns().insert(cx.packets[i].pn)
            } else {
                a.recv(j).received_pns()
            },
            b.paths == d.paths,
            b.frames_same(a),
            b.live(PacketKind::Initial) == d.live(PacketKind::Initial),
            b.phase_spec() is Open ==> a.phase_spec() is Open,
        ensures
            exists|e: Seq<RxRecEv>| #[trigger] Connection::rx_after_work(a, b, e, cx, i) && Connection::rx_unmoved(e),
    {
        reveal(Connection::rx_after_work);
        let e = RxRecEv::Burst(i as nat);
        let g = RxRecEv::DiscardInitial(i as nat);
        let req = b.rx_rec_req(a, cx.path);
        assert forall|x: (PacketKind, u64)| #[trigger] (req.recorded)(x) <==> x == (cx.packets[i].kind, cx.packets[i].pn) by {
            assert(b.recv(x.0).received_pns() == if x.0 == cx.packets[i].kind {
                a.recv(x.0).received_pns().insert(cx.packets[i].pn)
            } else {
                a.recv(x.0).received_pns()
            });
        }
        assert(b.paths.has(cx.path) == a.paths.has(cx.path));
        assert forall|q: PathId| !#[trigger] (req.validated)(q) by {
            if (req.validated)(q) {
                assert(d.paths.state_spec(q) == a.paths.state_spec(q));
            }
        }
        lemma_sound_one(d.rec_st(), b.rec_st(), e, cx);
        let es = if a.live(PacketKind::Initial) && !d.live(PacketKind::Initial) { seq![g, e] } else { seq![e] };
        if a.live(PacketKind::Initial) && !d.live(PacketKind::Initial) {
            assert(rx_rec_ev_ok(a.rec_st(), d.rec_st(), g, cx.path, cx.packets, cx.now, cx.tp, cx.at));
            lemma_sound_one(a.rec_st(), d.rec_st(), g, cx);
            lemma_sound_cat(a.rec_st(), d.rec_st(), b.rec_st(), seq![g], seq![e], cx);
            assert(seq![g] + seq![e] =~= es);
            assert(es[0] == g && es[1] == e);
        } else {
            lemma_rx_ev_pos_one(cx.packets, es);
            assert(es[0] == e);
        }
        assert(es.contains(e));
        crate::api_spec::path_heard::lemma_tr_refl(a.paths);
        crate::api_spec::path_heard::lemma_heard_same(a.paths, a.paths, es, a.hs_path, cx, false);
        crate::api_spec::path_by::lemma_by_same(a.paths, a.paths, a.hs_path, iset![cx.packets[i]]);
        if d != a {
            assert(iset![cx.packets[i]].contains(cx.packets[i]));
            assert(es.contains(RxRecEv::Burst(i as nat)));
            assert(crate::api_spec::path_heard::handshake_done(es, i as nat));
            crate::api_spec::path_by::lemma_by_one(a.paths, d.paths, a.hs_path, AmpEv::Validated, a.hs_path, iset![cx.packets[i]]);
            crate::api_spec::path_heard::lemma_heard_then(a.paths, a.paths, d.paths, a.hs_path, AmpEv::Validated, es, a.hs_path, cx, false);
        }
        assert(Connection::rx_after_work(a, b, es, cx, i));
        assert(Connection::rx_unmoved(es));
    }

    /// The first Handshake packet from the peer (RFC 9000 §8.1, RFC 9001 §4.9.1): the handshake's path is validated and the
    /// Initial space, if live, discarded.
    pub(super) open(super) spec fn hs_validated(a: Connection, d: Connection) -> bool {
        let k = PacketKind::Initial;
        &&& !d.live(k)
        &&& d.paths.active_spec() == a.paths.active_spec()
        &&& a.live(k) ==> rec_step_discard(a.rs_view()->0, d.rs_view()->0, k, a.rs.store(k).ents().len())
            && crate::api_spec::ld_heard::did_one(a.ld_run(), d.ld_run(), crate::api_spec::ld_run::LdAct::Discard { k })
        &&& !a.live(k) ==> d.rs == a.rs
        &&& a.paths.has(a.hs_path) && d.paths.has(a.hs_path)
        &&& d.paths.amp_trace(a.hs_path) == a.paths.amp_trace(a.hs_path).push(AmpEv::Validated)
        &&& forall|q: PathId| #[trigger] d.paths.ever(q) == a.paths.ever(q)
        &&& forall|q: PathId| q != a.hs_path ==> #[trigger] d.paths.path(q) == a.paths.path(q)
        &&& crate::api_spec::path_heard::claims_kept(a.paths, d.paths)
    }

    /// The move past packet `i`'s record (`rx_moved_ok`).
    pub(super) open(super) spec fn rx_late_move(cx: RxCx, i: int) -> RxRecEv {
        RxRecEv::Moved(i as nat, (rx_frames_len(cx.packets, i as nat) + 2) as nat)
    }

    /// A record's events, with at most the move past it.
    pub(super) open(super) spec fn rx_late(evs: Seq<RxRecEv>, cx: RxCx, i: int) -> bool {
        Connection::rx_unmoved(evs) || evs.len() > 0 && evs.last() == Connection::rx_late_move(cx, i) && Connection::rx_unmoved(evs.drop_last())
    }

    /// The ID of ours that the packet came under (`note_peer_used`), after its record; the split it makes may move the
    /// connection (§9.5).
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_after_used(a: Connection, b: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            Connection::stays(b, c, cx),
            0 <= i < cx.packets.len(),
            Connection::rx_after_work(a, b, e, cx, i),
            Connection::rx_unmoved(e),
            Connection::rx_hush(b, c),
            c.frames_kept_g(b, 0),
            crate::api_spec::path_heard::used_on(b.paths, c.paths, cx.path, cx.packets[i].dcid),
            b.paths.has(cx.path),
            b.amp_grew(a),
        ensures
            exists|e2: Seq<RxRecEv>| #[trigger] Connection::rx_after_work(a, c, e2, cx, i) && Connection::rx_late(e2, cx, i),
    {
        let still = c.paths.active_spec() == b.paths.active_spec();
        Connection::lemma_calm_parts(b, c, cx.path, 0);
        crate::api_spec::path_heard::lemma_heard_used(b.paths, c.paths, a.hs_path, cx, i);
        crate::api_spec::path_by::lemma_by_used(b.paths, c.paths, cx.path, cx.packets[i], a.hs_path, iset![cx.packets[i]]);
        if still {
            Connection::lemma_after_quiet(a, b, c, e, cx, i);
        } else {
            Connection::lemma_after_late(a, b, c, e, cx, i);
        }
    }

    /// Past packet `i`'s record the connection moved (`rx_late_move`).
    #[verifier::spinoff_prover]
    proof fn lemma_after_late(a: Connection, b: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            0 <= i < cx.packets.len(),
            Connection::stays(b, c, cx),
            Connection::rx_after_work(a, b, e, cx, i),
            Connection::rx_unmoved(e),
            c.rs == b.rs,
            Connection::rx_owes_base(b, c, cx.path),
            Connection::rx_no_validated(b, c),
            crate::api_spec::path_heard::paths_heard(b.paths, c.paths, Seq::empty(), a.hs_path, cx, false),
            crate::api_spec::path_by::paths_by(b.paths, c.paths, a.hs_path, iset![cx.packets[i]]),
            b.amp_grew(a),
            // RFC 9000 §12.4: the connection moved, so the datagram has a 1-RTT packet (`stays`).
            has_short(cx.packets),
        ensures
            Connection::rx_after_work(a, c, e.push(Connection::rx_late_move(cx, i)), cx, i),
    {
        let g = Connection::rx_late_move(cx, i);
        let e2 = e.push(g);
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
        assert(rx_rec_ev_ok(b.rec_st(), c.rec_st(), g, cx.path, cx.packets, cx.now, cx.tp, cx.at));
        lemma_sound_one(b.rec_st(), c.rec_st(), g, cx);
        lemma_sound_cat(a.rec_st(), b.rec_st(), c.rec_st(), e, seq![g], cx);
        assert(e + seq![g] =~= e2);
        assert forall|x: int, y: int| 0 <= x < y < e2.len() implies pos_lt(rx_ev_pos(cx.packets, #[trigger] e2[x]), rx_ev_pos(cx.packets, #[trigger] e2[y])) by {
            if y < e.len() {
                assert(e2[x] == e[x] && e2[y] == e[y]);
            } else {
                assert(e2[x] == e[x] && e2[y] == g);
                assert(!(e[x] is Moved));
            }
        }
        assert forall|x: int| 0 <= x < e2.len() implies #[trigger] e2[x] == RxRecEv::Burst(i as nat) || e2[x] == RxRecEv::DiscardInitial(i as nat) || e2[x] == g by {
            if x < e.len() {
                assert(e2[x] == e[x]);
            }
        }
        lemma_contains_cat(e, seq![g]);
        crate::api_spec::path_heard::lemma_heard_cat(a.paths, b.paths, c.paths, e, Seq::empty(), a.hs_path, cx, false);
        assert(e + Seq::<RxRecEv>::empty() =~= e);
        crate::api_spec::path_heard::lemma_heard_moved(a.paths, c.paths, e, g, a.hs_path, cx, false);
        crate::api_spec::path_by::lemma_by_cat(a.paths, b.paths, c.paths, a.hs_path, iset![cx.packets[i]], iset![cx.packets[i]], iset![cx.packets[i]]);
        assert(r.new_path ==> r1.new_path);
        assert(r.discarded == r1.discarded);
    }

    /// The move past the record was made already (the split's): the connection is on `c`'s path by that one event.
    #[verifier::spinoff_prover]
    proof fn lemma_after_late_again(a: Connection, b: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            0 <= i < cx.packets.len(),
            Connection::stays(b, c, cx),
            Connection::rx_after_work(a, b, e, cx, i),
            e.len() > 0,
            e.last() == Connection::rx_late_move(cx, i),
            c.rs == b.rs,
            Connection::rx_owes_base(b, c, cx.path),
            Connection::rx_no_validated(b, c),
            crate::api_spec::path_heard::paths_heard(b.paths, c.paths, Seq::empty(), a.hs_path, cx, false),
            crate::api_spec::path_by::paths_by(b.paths, c.paths, a.hs_path, iset![cx.packets[i]]),
            b.amp_grew(a),
        ensures
            Connection::rx_after_work(a, c, e, cx, i),
    {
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
        let t = choose|t: Seq<RecSt>| #[trigger] rx_sound_t(a.rec_st(), b.rec_st(), e, t, cx);
        let n = e.len() as int - 1;
        let t2 = t.update(n + 1, c.rec_st());
        assert forall|x: int| 0 <= x < e.len() implies rx_rec_ev_ok(t2[x], t2[x + 1], #[trigger] e[x], cx.path, cx.packets, cx.now, cx.tp, cx.at) by {
            assert(rx_rec_ev_ok(t[x], t[x + 1], e[x], cx.path, cx.packets, cx.now, cx.tp, cx.at));
        }
        assert(rx_sound_t(a.rec_st(), c.rec_st(), e, t2, cx));
        crate::api_spec::path_heard::lemma_heard_cat(a.paths, b.paths, c.paths, e, Seq::empty(), a.hs_path, cx, false);
        assert(e + Seq::<RxRecEv>::empty() =~= e);
        crate::api_spec::path_by::lemma_by_cat(a.paths, b.paths, c.paths, a.hs_path, iset![cx.packets[i]], iset![cx.packets[i]], iset![cx.packets[i]]);
        assert(r.new_path ==> r1.new_path);
        assert(r.discarded == r1.discarded);
    }

    /// The validations a packet starts after its record, and the move to its path, if it makes one.
    pub(super) proof fn lemma_after_moved(a: Connection, b: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            Connection::stays(b, c, cx),
            0 <= i < cx.packets.len(),
            Connection::rx_after_work(a, b, e, cx, i),
            Connection::rx_late(e, cx, i),
            c.rs == b.rs,
            Connection::rx_owes_base(b, c, cx.path),
            Connection::rx_no_validated(b, c),
            crate::api_spec::path_heard::paths_heard(b.paths, c.paths, Seq::empty(), a.hs_path, cx, false),
            crate::api_spec::path_by::paths_by(b.paths, c.paths, a.hs_path, iset![cx.packets[i]]),
            b.amp_grew(a),
            c.paths.active_spec() != b.paths.active_spec() ==> c.paths.active_spec() == cx.path && rx_moves(cx.packets[i]),
        ensures
            exists|e2: Seq<RxRecEv>| #[trigger] Connection::rx_after_work(a, c, e2, cx, i),
    {
        if c.paths.active_spec() == b.paths.active_spec() {
            Connection::lemma_after_quiet(a, b, c, e, cx, i);
        } else if Connection::rx_unmoved(e) {
            Connection::lemma_after_late(a, b, c, e, cx, i);
        } else {
            Connection::lemma_after_late_again(a, b, c, e, cx, i);
        }
    }

    /// The validations a packet starts, after its record, the connection staying where it is.
    pub(super) proof fn lemma_after_quiet(a: Connection, b: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            Connection::rx_after_work(a, b, e, cx, i),
            c.rs == b.rs,
            c.paths.active_spec() == b.paths.active_spec(),
            Connection::rx_owes_base(b, c, cx.path),
            Connection::rx_no_validated(b, c),
            crate::api_spec::path_heard::paths_heard(b.paths, c.paths, Seq::empty(), a.hs_path, cx, false),
            crate::api_spec::path_by::paths_by(b.paths, c.paths, a.hs_path, iset![cx.packets[i]]),
            b.amp_grew(a),
        ensures
            Connection::rx_after_work(a, c, e, cx, i),
    {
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
        crate::api_spec::path_heard::lemma_heard_cat(a.paths, b.paths, c.paths, e, Seq::empty(), a.hs_path, cx, false);
        assert(e + Seq::<RxRecEv>::empty() =~= e);
        crate::api_spec::path_by::lemma_by_cat(a.paths, b.paths, c.paths, a.hs_path, iset![cx.packets[i]], iset![cx.packets[i]], iset![cx.packets[i]]);
        assert(r.new_path ==> r1.new_path);
        assert(r.discarded == r1.discarded);
    }

    /// The validations a datagram starts, after its packets.
    pub(super) proof fn lemma_work_asked(a: Connection, b: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx)
        requires
            Connection::stays(b, c, cx),
            Connection::rx_work(a, b, e, cx),
            c.rs == b.rs,
            c.paths.active_spec() == b.paths.active_spec(),
            Connection::rx_owes_base(b, c, cx.path),
            Connection::rx_no_validated(b, c),
            crate::api_spec::path_heard::paths_heard(b.paths, c.paths, Seq::empty(), a.hs_path, cx, false),
            b.amp_grew(a),
        ensures
            Connection::rx_work(a, c, e, cx),
    {
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_work);
        let (r1, r) = (b.rx_rec_req(a, cx.path), c.rx_rec_req(a, cx.path));
        assert forall|x: (PacketKind, u64)| #[trigger] (r.recorded)(x) <==> (r1.recorded)(x) by {
            assert(c.recv(x.0).received_pns() == b.recv(x.0).received_pns());
        }
        assert forall|q: PathId| #[trigger] (r.validated)(q) implies (r1.validated)(q) by {
            assert(b.paths.has(q));
        }
        crate::api_spec::path_heard::lemma_heard_cat(a.paths, b.paths, c.paths, e, Seq::empty(), a.hs_path, cx, false);
        assert(e + Seq::<RxRecEv>::empty() =~= e);
        Connection::lemma_came_same(b, c, cx.packets);
        Connection::lemma_came_trans(a, b, c, cx.packets);
        crate::api_spec::path_reset::lemma_heard_grew(b.paths, c.paths, Seq::empty(), a.hs_path, cx, false);
        crate::api_spec::path_reset::lemma_resets_later(a.paths, b.paths, c.paths, e, Seq::empty(), cx.packets);
    }

    // ---- A packet (`on_packet_b`).

    /// Packet `i`'s work: every event at packet `i`.
    #[verifier::opaque]
    pub(super) open(super) spec fn rx_packet_work(a: Connection, b: Connection, evs: Seq<RxRecEv>, cx: RxCx, i: int) -> bool {
        &&& crate::api_spec::path_by::paths_by(a.paths, b.paths, a.hs_path, iset![cx.packets[i]])
        &&& Connection::rx_work(a, b, evs, cx)
        &&& forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(cx.packets, #[trigger] evs[x]).0 == i
        &&& Connection::ld_cut(a, b, cx, i)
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

    /// The packet's record is no frame's.
    proof fn lemma_after_ran(a: Connection, b: Connection, c: Connection, e2: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            Connection::rx_after_work(b, c, e2, cx, i),
            crate::api_spec::ld_frames::ld_frames(a.ld_run(), b.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames), cx.now, cx.tp),
        ensures
            crate::api_spec::ld_frames::ld_frames(a.ld_run(), c.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames), cx.now, cx.tp),
    {
        reveal(Connection::rx_after_work);
        let (x, e) = (crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames), Seq::<(PacketKind, SpecFrame)>::empty());
        crate::api_spec::ld_frames::lemma_idle_did(b.rec_st(), c.rec_st(), e2, cx);
        crate::api_spec::ld_frames::lemma_frames_nil(b.ld_run(), c.ld_run(), e, cx.now, cx.tp);
        crate::api_spec::ld_frames::lemma_frames_cat(a.ld_run(), b.ld_run(), c.ld_run(), x, e, cx.now, cx.tp);
        assert(x + e =~= x);
    }

    /// The frames moved frame by frame, then the record: `ld_resp::pkt_moved` of the whole.
    pub(super) proof fn lemma_after_pkt(a: Connection, b: Connection, c: Connection, path: PathId, e2: Seq<RxRecEv>, cx: RxCx, i: int, fs: Seq<SpecFrame>, now: u64)
        requires
            Connection::rx_after_work(b, c, e2, cx, i),
            crate::api_spec::ld_resp::frames_moved(a.ld_run(), b.ld_run(), a.paths, b.paths, a.hs_path, path, cx.packets[i].kind, fs, now, a.peer_ack_tp_spec()),
            paths_took(b.paths, c.paths, b.hs_path, path, Seq::empty()),
            b.hs_path == a.hs_path,
            c.paths.ids() == b.paths.ids(),
            c.paths.wf(),
            crate::api_spec::ld_resp::homed(b.paths, c.paths, path, cx.packets[i].kind, fs),
        ensures
            crate::api_spec::ld_resp::pkt_moved(a.ld_run(), c.ld_run(), a.paths, c.paths, a.hs_path, path, cx.packets[i].kind, fs, now, a.peer_ack_tp_spec()),
    {
        reveal(Connection::rx_after_work);
        crate::api_spec::ld_frames::lemma_idle_did(b.rec_st(), c.rec_st(), e2, cx);
        crate::api_spec::ld_resp::lemma_pkt_moved(a.ld_run(), b.ld_run(), c.ld_run(), a.paths, b.paths, c.paths, a.hs_path, path, cx.packets[i].kind, fs, now, a.peer_ack_tp_spec());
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
            c.got(a, cx.packets[i].kind, cx.packets[i].frames),
            crate::api_spec::ld_frames::ld_frames(a.ld_run(), c.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames), cx.now, cx.tp),
    {
        reveal(Connection::rx_frames_work);
        let none = Seq::<SpecFrame>::empty();
        assert(b.got(a, cx.packets[i].kind, cx.packets[i].frames));
        assert(c.frames_same(b)) by { reveal(Connection::rx_after_work); }
        Connection::lemma_got_same(b, c, cx.packets[i].kind, none);
        Connection::lemma_got_cat(a, b, c, cx.packets[i].kind, cx.packets[i].frames, none);
        assert(cx.packets[i].frames + none =~= cx.packets[i].frames);
        Connection::lemma_after_ran(a, b, c, e2, cx, i);
        crate::api_spec::ld_frames::lemma_upto_all(a.ld_run(), c.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames), cx.now, cx.tp);
        reveal(Connection::rx_after_work);
        reveal(Connection::rx_packet_work);
        reveal(Connection::rx_work);
        Connection::lemma_came_same(b, c, cx.packets);
        Connection::lemma_came_trans(a, b, c, cx.packets);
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
        crate::api_spec::path_by::lemma_by_cat(a.paths, b.paths, c.paths, a.hs_path, iset![cx.packets[i]], iset![cx.packets[i]], iset![cx.packets[i]]);
        lemma_contains_cat(e1, e2);
        assert(rx_evs_before(cx.packets, e1, e2));
        lemma_sound_cat(a.rec_st(), b.rec_st(), c.rec_st(), e1, e2, cx);
        lemma_order_cat(cx.packets, e1, e2);
        crate::api_spec::path_heard::lemma_heard_cat(a.paths, b.paths, c.paths, e1, e2, a.hs_path, cx, false);
        // The record of packet `i` is owed its ACK frames' events, which the frames had, and its allowance, the record's.
        assert forall|k: PacketKind, pn: u64| #[trigger] (r.recorded)((k, pn)) implies exists|i2: int|
            {
                &&& 0 <= i2 < cx.packets.len()
                &&& #[trigger] cx.packets[i2].kind == k
                &&& cx.packets[i2].pn == pn
                &&& forall|j: int| 0 <= j < cx.packets[i2].frames.len() ==> rx_frame_has(e, #[trigger] cx.packets[i2].frames[j], i2 as nat, j as nat)
                &&& e.contains(RxRecEv::Burst(i2 as nat))
            } by {
            if (r1.recorded)((k, pn)) {
                let i2 = choose|i2: int|
                    {
                        &&& 0 <= i2 < cx.packets.len()
                        &&& #[trigger] cx.packets[i2].kind == k
                        &&& cx.packets[i2].pn == pn
                        &&& forall|j: int| 0 <= j < cx.packets[i2].frames.len() ==> rx_frame_has(e1, #[trigger] cx.packets[i2].frames[j], i2 as nat, j as nat)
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
        assert(crate::api_spec::path_reset::resets_traced(a.paths, c.paths, e, cx.packets)) by {
            reveal(Connection::rx_work);
            crate::api_spec::path_reset::lemma_heard_grew(b.paths, c.paths, e2, a.hs_path, cx, false);
            crate::api_spec::path_reset::lemma_resets_later(a.paths, b.paths, c.paths, e1, e2, cx.packets);
        }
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
        &&& crate::api_spec::path_by::paths_by(a.paths, b.paths, a.hs_path, ISet::empty())
        &&& Connection::rx_work(a, b, evs, cx)
        &&& evs.len() <= 1
        &&& forall|x: int| 0 <= x < evs.len() ==> #[trigger] evs[x] == RxRecEv::AddPath(cx.path) && !a.paths.has(cx.path)
        &&& !b.paths.has(cx.path) ==> evs.len() == 0
        &&& crate::api_spec::ld_frames::ld_idle(a.ld_run(), b.ld_run())
    }

    pub(super) proof fn lemma_add_still(a: Connection, b: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx)
        requires
            Connection::stays(b, c, cx),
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
        crate::api_spec::path_by::lemma_by_same(b.paths, c.paths, a.hs_path, ISet::empty());
        crate::api_spec::path_by::lemma_by_cat(a.paths, b.paths, c.paths, a.hs_path, ISet::empty(), ISet::empty(), ISet::empty());
        assert(e + Seq::<RxRecEv>::empty() =~= e);
    }

    /// A path's admission validates nothing.
    pub(super) proof fn lemma_add_by(a: Connection, b: Connection, e: Seq<RxRecEv>, cx: RxCx)
        requires
            Connection::rx_add_work(a, b, e, cx),
        ensures
            crate::api_spec::path_by::paths_by(a.paths, b.paths, cx.path, ISet::empty()),
    {
        reveal(Connection::rx_add_work);
        crate::api_spec::path_by::lemma_by_on(a.paths, b.paths, a.hs_path, cx.path, ISet::empty());
    }

    pub(super) proof fn lemma_add_nil(a: Connection, cx: RxCx)
        ensures
            Connection::rx_add_work(a, a, Seq::<RxRecEv>::empty(), cx),
    {
        reveal(Connection::rx_add_work);
        crate::api_spec::ld_frames::lemma_idle_refl(a.ld_run());
        crate::api_spec::path_by::lemma_by_same(a.paths, a.paths, a.hs_path, ISet::empty());
        Connection::lemma_still_struct(a, a, cx.path);
        Connection::lemma_work_still(a, a, cx);
    }

    /// `ensure_path` added the path (`b`), and `count_recv` counted the datagram on it (`c`).
    pub(super) proof fn lemma_add_path(a: Connection, b: Connection, c: Connection, cx: RxCx)
        requires
            Connection::stays(a, c, cx),
            !a.paths.has(cx.path),
            b.paths.has(cx.path),
            rec_path_in(a.rs_view()->0, b.rs_view()->0, cx.path),
            crate::api_spec::ld_heard::did_one(a.ld_run(), b.ld_run(), crate::api_spec::ld_run::LdAct::Path { q: path_slot(cx.path) }),
            b == (Connection { paths: b.paths, rs: b.rs, ..a }),
            b.paths.active_spec() == a.paths.active_spec(),
            c.paths.active_spec() == b.paths.active_spec(),
            forall|q: PathId| q != cx.path ==> #[trigger] b.paths.path(q) == a.paths.path(q),
            c == (Connection { paths: c.paths, ..b }),
            c.paths.ids() == b.paths.ids(),
            forall|q: PathId| #[trigger] c.paths.state_spec(q) == b.paths.state_spec(q),
            !a.paths.ever(cx.path),
            forall|q: PathId| q != cx.path ==> #[trigger] c.paths.ever(q) == a.paths.ever(q),
            b.paths.amp_trace(cx.path) == Seq::<AmpEv>::empty(),
            Connection::counted(b.paths, c.paths, cx.path, cx.len),
            c.paths.amp_trace(cx.path) == b.paths.amp_trace(cx.path).push(AmpEv::Recv(cx.len)),
            crate::api_spec::path_heard::claims_kept(a.paths, c.paths),
        ensures
            Connection::rx_add_work(a, c, seq![RxRecEv::AddPath(cx.path)], cx),
    {
        reveal(Connection::rx_add_work);
        crate::api_spec::ld_frames::lemma_idle_one(a.ld_run(), b.ld_run(), crate::api_spec::ld_run::LdAct::Path { q: path_slot(cx.path) });
        let e = RxRecEv::AddPath(cx.path);
        assert(seq![e][0] == e);
        assert(c.paths.has(cx.path));
        assert forall|k: PacketKind| #[trigger] c.recv(k).received_pns() == a.recv(k).received_pns() by {
            assert(c.recv(k) == a.recv(k));
        }
        assert(c.live(PacketKind::Initial) == a.live(PacketKind::Initial));
        reveal(Connection::rx_work);
        Connection::lemma_came_same(a, c, cx.packets);
        lemma_sound_one(a.rec_st(), c.rec_st(), e, cx);
        crate::api_spec::path_heard::lemma_ev_chals_none(seq![e], cx.packets);
        crate::api_spec::path_heard::lemma_heard_one(a.paths, c.paths, cx.path, AmpEv::Recv(cx.len), seq![e], a.hs_path, cx, false);
        crate::api_spec::path_by::lemma_by_one(a.paths, c.paths, cx.path, AmpEv::Recv(cx.len), a.hs_path, ISet::empty());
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
        &&& crate::api_spec::path_by::paths_by(a.paths, b.paths, a.hs_path, iset![cx.packets[i]])
        &&& Connection::rx_work(a, b, evs, cx)
        &&& forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(cx.packets, #[trigger] evs[x]).0 == i
            || (evs[x] == RxRecEv::AddPath(cx.path) && !a.paths.has(cx.path))
        &&& !b.paths.has(cx.path) ==> evs.len() == 0
        &&& Connection::ld_cut(a, b, cx, i)
    }

    pub(super) proof fn lemma_one_still(a: Connection, b: Connection, cx: RxCx, i: int)
        requires
            Connection::stays(a, b, cx),
            Connection::rx_still(a, b, cx.path),
        ensures
            Connection::rx_one_work(a, b, Seq::<RxRecEv>::empty(), cx, i),
    {
        reveal(Connection::rx_still);
        reveal(Connection::rx_owes_base);
        reveal(Connection::rx_no_validated);
        reveal(Connection::rx_one_work);
        crate::api_spec::path_by::lemma_by_same(a.paths, b.paths, a.hs_path, iset![cx.packets[i]]);
        Connection::lemma_work_still(a, b, cx);
        crate::api_spec::ld_frames::lemma_idle_refl(a.ld_run());
        crate::api_spec::ld_frames::lemma_upto_none(a.ld_run(), b.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames), cx.now, cx.tp);
    }

    /// The validations of a packet processed are its own.
    pub(super) proof fn lemma_one_by(a: Connection, b: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            Connection::rx_one_work(a, b, e, cx, i),
        ensures
            crate::api_spec::path_by::paths_by(a.paths, b.paths, a.hs_path, crate::api_spec::path_by::one_if(cx.packets[i], true)),
            crate::api_spec::chals_by::chals_by(a.paths, b.paths, cx.path, seq![cx.packets[i]], seq![true]),
    {
        reveal(Connection::rx_one_work);
        reveal(Connection::rx_work);
        crate::api_spec::chals_by::lemma_chals_one(a.paths, b.paths, e, a.hs_path, cx, i);
        assert(crate::api_spec::path_by::one_if(cx.packets[i], true) =~= iset![cx.packets[i]]);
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
        crate::api_spec::ld_frames::lemma_idle_refl(c.ld_run());
        crate::api_spec::ld_frames::lemma_upto_idle(a.ld_run(), b.ld_run(), c.ld_run(), c.ld_run(), crate::api_spec::ld_frames::of_kind(cx.packets[i].kind, cx.packets[i].frames), cx.now, cx.tp);
        crate::api_spec::path_by::lemma_by_cat(a.paths, b.paths, c.paths, a.hs_path, ISet::empty(), iset![cx.packets[i]], iset![cx.packets[i]]);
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
            Connection::stays(b, c, cx),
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
        crate::api_spec::path_by::lemma_by_same(b.paths, c.paths, a.hs_path, iset![cx.packets[i]]);
        crate::api_spec::path_by::lemma_by_cat(a.paths, b.paths, c.paths, a.hs_path, iset![cx.packets[i]], iset![cx.packets[i]], iset![cx.packets[i]]);
        assert(e + Seq::<RxRecEv>::empty() =~= e);
    }

    /// What a packet processed made the recovery do is by its own ACK frames.
    pub(super) proof fn lemma_one_from(a: Connection, b: Connection, e: Seq<RxRecEv>, cx: RxCx, i: int)
        requires
            Connection::rx_one_work(a, b, e, cx, i),
        ensures
            crate::api_spec::ld_from::ld_from(a.ld_run(), b.ld_run(), crate::api_spec::ld_from::took_if(cx.packets[i], true)),
            Connection::ld_cut(a, b, cx, i),
    {
        reveal(Connection::rx_one_work);
        reveal(Connection::rx_work);
        assert forall|x: int| 0 <= x < e.len() implies crate::api_spec::ld_from::ev_of(#[trigger] e[x], i) by {
            assert(rx_ev_pos(cx.packets, e[x]).0 == i || e[x] == RxRecEv::AddPath(cx.path));
        }
        crate::api_spec::ld_from::lemma_from_evs(a.rec_st(), b.rec_st(), e, cx, i, crate::api_spec::ld_from::took_if(cx.packets[i], true));
    }

    /// A path's admission takes no ACK frame.
    pub(super) proof fn lemma_add_from(a: Connection, b: Connection, e: Seq<RxRecEv>, cx: RxCx)
        requires
            Connection::rx_add_work(a, b, e, cx),
        ensures
            crate::api_spec::ld_from::ld_from(a.ld_run(), b.ld_run(), ISet::empty()),
            crate::api_spec::ld_frames::ld_idle(a.ld_run(), b.ld_run()),
    {
        reveal(Connection::rx_add_work);
        reveal(Connection::rx_work);
        crate::api_spec::ld_from::lemma_from_evs(a.rec_st(), b.rec_st(), e, cx, 0, ISet::empty());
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
            Connection::stays(a, b, cx),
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

    /// `paths_within` over the packets done and what comes after them: no path id is forgotten.
    pub(super) proof fn lemma_within_upto(a: Connection, b: Connection, c: Connection, e: Seq<RxRecEv>, cx: RxCx, n: int)
        requires
            Connection::rx_dgram_upto(a, b, e, cx, n),
            Connection::paths_within(a, b, cx.path),
            Connection::paths_within(b, c, cx.path),
        ensures
            Connection::paths_within(a, c, cx.path),
    {
        reveal(Connection::rx_dgram_upto);
        reveal(Connection::rx_work);
        reveal(crate::api_spec::path_heard::paths_heard);
        assert forall|q: PathId| #[trigger] c.paths.has(q) implies a.paths.has(q) || !a.paths.ever(q) by {
            assert(b.paths.has(q) || !b.paths.ever(q));
            assert(a.paths.ever(q) ==> b.paths.ever(q));
        }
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
