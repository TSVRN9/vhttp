//! Transmit: building datagrams (data, path) and `poll_transmit`.

use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{lemma_sized, m_c_transmit, m_closing, m_frames, m_packet, m_path, m_record, measure, packet_list, path_list, sized};
#[cfg(verus_keep_ghost)]
use crate::api::recovery::{cc_room_spec, sp, MAX_RECORDS};
#[cfg(verus_keep_ghost)]
use super::tx_record::{elic, lemma_n_elic_same, rec_pushed};
#[cfg(verus_keep_ghost)]
use super::sizes::built_sizes;
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_run::{clamped, numbered, sents, LdAct};
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_sent::{lemma_more_none, lemma_more_step, on_path, path_alone, sent_more};
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_held::told_held;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_marks::{marks_got, marks_out};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_held::held;
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_reported::{dgram_anew, poll_anew};
#[cfg(verus_keep_ghost)]
use crate::api_spec::p6::has_response;

verus! {

/// The packets `xs`, then `v`.
pub open spec fn and_one(xs: Seq<SpecOutPacket>, v: SpecOutPacket) -> Seq<SpecOutPacket> {
    xs.push(v)
}

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed};

/// A path datagram's one packet `s[0]`, numbered from `r0` to `r1` and recorded in `r2`.
proof fn lemma_one_sent(r0: RecSpaces, r1: RecSpaces, r2: RecSpaces, s: Seq<SpecOutPacket>, q: PathId, t: u64)
    requires
        s.len() == 1,
        elic(s[0]),
        sents(r1.ld().steps) == sents(r0.ld().steps),
        rec_pushed(r1, r2, s[0].kind, s[0]),
        r2.store(s[0].kind).ents().last().1.path == q,
        r2.store(s[0].kind).ents().last().1.time == t,
        r2.store(s[0].kind).ents().last().1.path_datagram == on_path(s[0]),
        path_alone(s[0]),
    ensures
        sent_more(sents(r0.ld().steps), sents(r2.ld().steps), s, q, t),
{
    let a = sents(r0.ld().steps);
    lemma_more_none(a, q, t);
    assert(s.take(0) =~= Seq::<SpecOutPacket>::empty());
    lemma_more_step(a, a, sents(r2.ld().steps), s, 0, q, t);
    assert(s.take(1) =~= s);
}

impl Connection {
    /// A poll makes and takes no streams, and sends 1-RTT packets only once they are there.
    pub open(super) spec fn streams_first(m: Connection, n: Connection, r: Option<OutDatagram>) -> bool {
        n.phase_spec() is Open ==> {
            &&& (n.streams is Some) == (m.streams is Some)
            &&& super::streams_tidy(m.streams, n.streams)
            &&& r matches Some(d) ==> forall|i: int| 0 <= i < d@.packets.len() && (#[trigger] d@.packets[i]).kind is OneRtt ==> n.streams is Some
        }
    }

    proof fn lemma_streams_first(m: Connection, n: Connection, r: Option<OutDatagram>)
        requires
            m.wf(),
            n.wf(),
            Connection::tx_frame(Connection { now: n.now, polled: Ghost(Seq::empty()), ..m }, n),
            n.phase_spec() is Open ==> m.phase_spec() is Open,
            m.tx_open() ==> n.tx_open(),
            r matches Some(d) ==> transmit_ok(m, n, d@),
            Connection::streams_tx(Connection::unpolled(m), n),
        ensures
            Connection::streams_first(m, n, r),
    {
        reveal(Connection::tx_frame);
        reveal(Connection::tx_keyed);
        reveal(parts::wf_parts);
        reveal(parts::wf_streams);
        reveal(super::polled_credits);
        reveal(crate::streams::credits_sent);
    }

    /// `poll_transmit_b`'s history, from `o`: a record's room made (`m`), the poll (`n`), and the window's use known (`f`).
    proof fn lemma_poll_ld(o: Connection, m: Connection, n: Connection, f: Connection, r: Option<OutDatagram>)
        requires
            o.rs.wf(),
            Connection::freed_frame(o, m),
            super::rec_room::rs_freed(o.rs, m.rs),
            Connection::tx_frame(Connection { now: n.now, polled: Ghost(Seq::empty()), ..m }, n),
            Connection::sent_counted(m, n, r),
            if r is None { Connection::marked(n, f) } else { f == n },
            r is None ==> m.rs == o.rs,
            m.rs.wf(),
            n.rs.wf(),
            n.phase_spec() is Open ==> m.phase_spec() is Open,
            r is None ==> n.polled().len() == 0,
            r matches Some(d) ==> done_sent(m.hs_done, n.hs_done, d@) && forall|i: int| 0 <= i < d@.packets.len() ==> crate::payload::frames_sendable(
                (#[trigger] d@.packets[i]).frames, d@.packets[i].kind),
            Connection::streams_first(m, n, r),
            n.phase_spec() is Open ==> dues_sent(m.dues(), n.dues(), match r { Some(d) => Some(d@), None => None }),
            r matches Some(d) ==> transmit_ok(m, n, d@),
        ensures
            held(o.view_spec()) ==> poll_anew(f.view_spec(), match r { Some(d) => Some(d@), None => None }),
            conn_ld_sent(o.view_spec(), f.view_spec(), r is None),
            crate::api_spec::ld_sent::conn_sent_counted(o.view_spec(), f.view_spec(), match r { Some(d) => Some(d@), None => None }),
            held(o.view_spec()) ==> held(f.view_spec()),
    {
        broadcast use {crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

        reveal(Connection::tx_frame);
        super::bridge::lemma_bridge_peer_mad_spec();
        super::bridge::lemma_bridge_phase_spec();
        o.rs.lemma_wf();
        o.rs.lemma_ld_state();
        let mad = o.peer_mad_spec();
        let m2 = Connection { now: n.now, polled: Ghost(Seq::empty()), ..m };
        assert(m2.peer_mad_spec() == mad);
        assert(crate::api_spec::ld_run::ld_room(o.rs.ld(), m.rs.ld(), mad));
        assert(crate::api_spec::ld_run::ld_dry(m.rs.ld(), n.rs.ld()));
        if r is None {
            crate::api_spec::ld_run::lemma_polled_none(o.rs.ld(), m.rs.ld(), n.rs.ld(), f.rs.ld(), mad);
        } else {
            crate::api_spec::ld_run::lemma_polled_some(o.rs.ld(), m.rs.ld(), n.rs.ld(), mad, false);
        }
        assert(o.rs.ld().now_state().clock == o.rs.clock());
        assert(f.now == n.now);
        if f.phase_spec() is Open && held(o.view_spec()) {
            assert(crate::api_spec::ld_run::ld_dry(m.rs.ld(), n.rs.ld()));
            Connection::lemma_poll_held(m, n, r);
            if r is None {
                Connection::lemma_mark_held(n, f);
            } else {
                Connection::lemma_poll_anew(m, n, (r->0)@);
                assert(crate::api_spec::ld_caught::all_low(n.rs.ld())) by {
                    reveal(crate::api_spec::ld_caught::caught);
                }
            }
        }
    }

    /// RFC 9000 §13.3: no STREAM frame begins with what a report said is acknowledged.
    #[verifier::spinoff_prover]
    proof fn lemma_poll_anew(m: Connection, n: Connection, d: SpecOutDatagram)
        requires
            n.rs.wf(),
            crate::api_spec::ld_caught::caught(m.rs.ld(), m.streams),
            crate::api_spec::ld_run::ld_dry(m.rs.ld(), n.rs.ld()),
            transmit_ok(m, n, d),
        ensures
            dgram_anew(n.rs.ld(), d),
    {
        n.rs.lemma_wf();
        crate::api_spec::ld_reported::lemma_dgram_anew(m.rs.ld(), n.rs.ld(), m.streams, d);
    }

    /// RFC 9000 §13.3: what a datagram carries has its record.
    proof fn lemma_poll_held(m: Connection, n: Connection, r: Option<OutDatagram>)
        requires
            m.rs.wf(),
            m.phase_spec() is Open,
            n.phase_spec() is Open,
            Connection::marked_held(m),
            dues_sent(m.dues(), n.dues(), match r { Some(d) => Some(d@), None => None }),
            crate::api_spec::ld_run::ld_dry(m.rs.ld(), n.rs.ld()),
            Connection::sent_counted(m, n, r),
            n.hs_done == m.hs_done || m.hs_done is Pending && n.hs_done is Sent && n.polled().contains(SpecFrame::HandshakeDone),
            r is None ==> n.polled().len() == 0,
            r matches Some(d) ==> done_sent(m.hs_done, n.hs_done, d@) && forall|i: int| 0 <= i < d@.packets.len() ==> crate::payload::frames_sendable(
                (#[trigger] d@.packets[i]).frames, d@.packets[i].kind),
            Connection::streams_first(m, n, r),
            n.rs.wf(),
            r matches Some(d) ==> one_a_level(d@.packets) && forall|i: int, j: int| 0 <= i < d@.packets.len() && 0 <= j < d@.packets[i].frames.len()
                && #[trigger] d@.packets[i].frames[j] is HandshakeDone ==> n.complete,
            n.complete == m.complete,
        ensures
            Connection::marked_held(n),
    {
        m.rs.lemma_wf();
        n.rs.lemma_wf();
        n.rs.lemma_ld_state();
        assert(n.rs.ld().grew(m.rs.ld())) by {
            reveal(crate::api_spec::ld_run::ld_dry);
            reveal(crate::api_spec::ld_run::ld_unloaded);
        }
        crate::api_spec::ld_held::lemma_gen_prefix(m.rs.ld(), n.rs.ld());
        let (o1, g1) = (marks_out(m.streams, m.local_cids, m.peer_cids), marks_got(m.streams, m.local_cids, m.peer_cids));
        let (o2, g2) = (marks_out(n.streams, n.local_cids, n.peer_cids), marks_got(n.streams, n.local_cids, n.peer_cids));
        let ps = match r { Some(d) => d@.packets, None => Seq::empty() };
        assert(sent_frames(Seq::<SpecOutPacket>::empty()) =~= Seq::<SpecFrame>::empty());
        lemma_dues_marks(m.dues(), n.dues(), ps, o1, g1, o2, g2);
        if let (Some(s0), Some(s1)) = (m.streams, n.streams) {
            crate::streams::lemma_tidy_on(s0, s1);
        }
        match r {
            None => {
                crate::api_spec::ld_held::lemma_told_unsent(m.rs.ld(), n.rs.ld(), m.hs_done);
                crate::api_spec::ld_set::lemma_set_unsent(m.rs.ld(), n.rs.ld(), o1, g1, o2, g2);
                reveal(crate::api_spec::ld_run::ld_dry);
                reveal(crate::api_spec::ld_run::ld_unloaded);
                crate::api_spec::ld_set::lemma_waits_on(m.rs.ld(), n.rs.ld(), m.peer_cids.retire_unacked_spec(), n.peer_cids.retire_unacked_spec());
                crate::api_spec::ld_caught::lemma_caught_unsent(m.rs.ld(), n.rs.ld(), m.streams, n.streams);
            },
            Some(d) => {
                let ps = d@.packets;
                crate::api_spec::ld_held::lemma_told_sent(m.rs.ld(), n.rs.ld(), ps, path_slot(d@.path), clamped(n.now, m.rs.clock()), m.hs_done, n.hs_done);
                crate::api_spec::ld_set::lemma_set_sent(m.rs.ld(), n.rs.ld(), ps, path_slot(d@.path), clamped(n.now, m.rs.clock()), o1, g1, o2, g2);
                crate::api_spec::ld_set::lemma_waits_sent(m.rs.ld(), n.rs.ld(), ps, path_slot(d@.path), clamped(n.now, m.rs.clock()),
                    m.peer_cids.retire_unacked_spec(), n.peer_cids.retire_unacked_spec());
                crate::api_spec::ld_caught::lemma_caught_sent(m.rs.ld(), n.rs.ld(), ps, path_slot(d@.path), clamped(n.now, m.rs.clock()), m.streams, n.streams);
            },
        }
    }

    /// The mark of the window's use moves no packet.
    proof fn lemma_mark_held(n: Connection, f: Connection)
        requires
            n.rs.wf(),
            Connection::marked_held(n),
            Connection::marked(n, f),
        ensures
            Connection::marked_held(f),
    {
        n.rs.lemma_wf();
        n.rs.lemma_ld_state();
        reveal(crate::api_spec::ld_run::ld_marked);
        assert(f.rs.ld().grew(n.rs.ld()));
        if f.rs.ld().now_state().v.space_gen[2] == 0 {
            crate::api_spec::ld_held::lemma_gen_prefix(n.rs.ld(), f.rs.ld());
        }
        crate::api_spec::ld_held::lemma_told_on(n.rs.ld(), f.rs.ld(), n.hs_done, f.hs_done);
        let (o1, g1) = (marks_out(n.streams, n.local_cids, n.peer_cids), marks_got(n.streams, n.local_cids, n.peer_cids));
        crate::api_spec::ld_set::lemma_set_on(n.rs.ld(), f.rs.ld(), o1, g1, o1, g1);
        crate::api_spec::ld_set::lemma_waits_on(n.rs.ld(), f.rs.ld(), n.peer_cids.retire_unacked_spec(), f.peer_cids.retire_unacked_spec());
        crate::api_spec::ld_caught::lemma_caught_on(n.rs.ld(), f.rs.ld(), n.streams, f.streams);
    }

    pub fn is_live(&self, k: PacketKind) -> (r: bool)
        ensures
            r == self.live(k),
    {
        match k {
            PacketKind::Initial => self.live_i,
            PacketKind::Handshake => self.live_h,
            PacketKind::OneRtt => self.complete,
        }
    }

    /// Pads the packets built so far to 1200 bytes: packet 0, the ack-eliciting Initial, grows by the gap (ruling
    /// P6F3-R1); recorded after (`record_built_b`).
    #[verifier::spinoff_prover]
    pub(super) fn pad_built(&self, d: &mut OutDatagram, Ghost(o): Ghost<Connection>, Tracked(bud): Tracked<&mut Budget>)
        requires
            self.built_ok(o, old(d)@.packets),
            1 <= old(d)@.packets.len() <= 3,
            out_datagram_sized(old(d)@),
            out_datagram_len(old(d)@) <= MIN_INITIAL_DATAGRAM,
            polled_placed(self.polled@, old(d)@),
            has_eliciting_initial(old(d)@.packets),
            init_first(old(d)@.packets),
            self.unrec(old(d)@.packets),
        ensures
            final(bud).asked() == old(bud).asked() + measure(),
            final(bud).n() == old(bud).n(),
            final(d)@.path == old(d)@.path,
            final(d)@.packets.len() == old(d)@.packets.len(),
            self.unrec(final(d)@.packets),
            self.built_ok(o, final(d)@.packets),
            out_datagram_sized(final(d)@),
            out_datagram_len(final(d)@) == MIN_INITIAL_DATAGRAM,
            polled_placed(self.polled@, final(d)@),
            sent_frames(final(d)@.packets) == sent_frames(old(d)@.packets),
            has_eliciting_initial(final(d)@.packets) == has_eliciting_initial(old(d)@.packets),
            n_elic(final(d)@.packets) == n_elic(old(d)@.packets),
    {
        let ghost s = d@.packets;
        proof {
            reveal(init_first);
        }
        proof { Budget::ask(bud, measure()); }
        let x = pad_first(d, MIN_INITIAL_DATAGRAM);
        proof {
            let s2 = d@.packets;
            assert(s2[0] == padded(s[0], x as nat));
            assert forall|m: int, la: Option<u64>|
                #![trigger out_packet_wf(s2[m], la)]
                0 <= m < s.len() && out_packet_wf(s[m], la) implies out_packet_wf(s2[m], la) by {
                if m != 0 {
                    assert(s2[m] == s[m]);
                }
            }
            self.lemma_built_padded(o, s, s2, 0, x as nat);
            self.lemma_unrec_padded(s, s2, x as nat);
            assert forall|j: int| 0 <= j < s.len() implies #[trigger] elic(s[j]) == elic(s2[j]) by {
                assert(s2[j].frames == s[j].frames);
            }
            lemma_n_elic_same(s, s2);
            lemma_packets_frames_same(s2, s);
            assert forall|m: int| 0 <= m < s2.len() - 1 implies plain_frames((#[trigger] s2[m]).frames) by {
                assert(s2[m].frames == s[m].frames);
            }
            assert(s2[s2.len() - 1].frames == s[s.len() - 1].frames);
        }
    }

    /// The length of the 1-RTT packet of PATH frames owed on `q`, with packet number length `n`.
    pub open(super) spec fn path_packet_len(&self, q: PathId, n: nat) -> nat {
        let p = self.paths.path(q);
        (1 + p.dcid->0.len() + n + 9 * n_path_frames(p) + AEAD_TAG_LEN) as nat
    }

    /// The bytes `path_packet_len` or 1200 (`padded`) fit path `q`'s window and the burst limit (RFC 9002 §7, §7.7), with
    /// a record slot left and the 1-RTT space live.
    pub(super) open(super) spec fn path_room(&self, q: PathId, padded: bool, n: nat) -> bool {
        let v = self.rs.view();
        &&& v.space_gen[sp(PacketKind::OneRtt)] == 0
        &&& v.records_total < MAX_RECORDS
        &&& (if padded { MIN_INITIAL_DATAGRAM as nat } else { self.path_packet_len(q, n) }) <= cc_room_spec(v, path_slot(q))
    }

    /// A datagram of every PATH frame owed on `q` fits: a DCID to send it under, a record slot, the 1-RTT space, and 1200
    /// bytes, or where §8.1's budget is less the packet's own (at the longest packet number), within the budget, the
    /// congestion window and the burst limit. A path that failed its MTU check takes only the 1200 (§14.2), and so does one
    /// something was sent on: its first datagram alone may be less (docs/rca/2026-12-28-late-path-response.md).
    pub open(super) spec fn path_fits(&self, q: PathId) -> bool {
        match self.rs_view() {
            Some(v) => {
                let room = crate::api::recovery::cc_room_spec(v, crate::api_spec::evict::path_slot(q));
                &&& self.paths.path(q).dcid is Some
                &&& v.space_gen[crate::api::recovery::sp(PacketKind::OneRtt)] == 0
                &&& v.records_total < crate::api::recovery::MAX_RECORDS
                &&& if self.paths.budget_spec(q) >= 1200 {
                    room >= 1200
                } else {
                    &&& !self.paths.mtu_failed_spec(q)
                    &&& crate::amp::sent_sum(self.paths.amp_trace(q)) == 0
                    &&& self.path_packet_len(q, 4) <= self.paths.budget_spec(q)
                    &&& self.path_packet_len(q, 4) <= room
                }
            },
            None => false,
        }
    }

    /// Path `q` is owed a PATH_RESPONSE or a PATH_CHALLENGE.
    pub open(super) spec fn path_owes(&self, q: PathId) -> bool {
        self.paths.has(q) && (self.paths.path(q).owed || self.paths.path(q).responses.len() > 0)
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.3
    //# In response to an apparent migration, endpoints MUST validate the
    //# previously active path using a PATH_CHALLENGE frame.
    /// A `poll_transmit` that sends nothing leaves no PATH_CHALLENGE and no PATH_RESPONSE that fits: the challenges a move
    /// started (`ask_moved`) went out, unless the budget, the window or a missing connection ID holds them.
    pub open(super) spec fn paths_out(&self) -> bool {
        self.lc.phase_spec() is Open && self.complete ==> forall|q: PathId| #[trigger] self.path_owes(q) ==> !self.path_fits(q)
    }

    /// The first path in table order with a PATH frame owed, a DCID to send it under, and room for all it is owed in
    /// its §8.1 budget, its congestion window and the burst limit:
    /// the path, whether to expand to 1200, and the packet number length, which is None if the next
    /// packet number cannot be encoded. Skipped paths keep what they are owed.
    #[verifier::spinoff_prover]
    pub(super) fn choose_path(&self, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<(PathId, bool, Option<u8>)>)
        requires
            self.wf(),
            old(bud).n() >= c_paths(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            r matches Some((_, _, None)) ==> self.pn_spent(PacketKind::OneRtt),
            r is None ==> forall|q: PathId| #[trigger] self.path_owes(q) ==> !self.path_fits(q),
            r matches Some((q, padded, Some(n))) ==> {
                &&& self.paths.has(q)
                &&& self.paths.path(q).dcid is Some
                &&& self.paths.path(q).responses.len() > 0 || self.paths.path(q).owed
                &&& self.sent(PacketKind::OneRtt).next_pn_spec() < PN_MAX
                &&& min_pn_len(
                    self.sent(PacketKind::OneRtt).next_pn_spec(),
                    self.sent(PacketKind::OneRtt).largest_acked_spec(),
                    n as nat,
                )
                &&& padded == (self.paths.budget_spec(q) >= 1200)
                &&& !padded ==> self.path_packet_len(q, n as nat) <= self.paths.budget_spec(q)
                &&& self.paths.mtu_failed_spec(q) ==> padded
                &&& !padded ==> self.sent_at(q) == 0
                &&& self.path_room(q, padded, n as nat)
            },
            old(bud).n() - final(bud).n() <= c_paths(),
            r matches Some((_, _, None)) ==> self.no_pn(PacketKind::OneRtt),
    {
        proof {
            reveal(parts::wf_parts);
            self.paths.lemma_wf();
        }
        let n = self.paths.len();
        let mut i: usize = 0;
        while i < n
            invariant
                self.wf(),
                n == self.paths.ids().len(),
                i <= n <= MAX_PATHS,
                forall|j: int| 0 <= j < i ==> (self.path_owes(#[trigger] self.paths.ids()[j]) ==> !self.path_fits(self.paths.ids()[j])),
                old(bud).n() >= c_paths(),
                old(bud).n() - bud.n() <= i * crate::api::cost::x_rec(0),
                bud.asked() <= old(bud).asked(),
            decreases n - i,
        {
            proof {
                reveal(parts::wf_parts);
                reveal(parts::wf_pn);
                self.rs.lemma_wf();
                let x = crate::api::cost::x_rec(0) as int;
                assert(i * x + x == (i + 1) * x && (i + 1) * x <= MAX_PATHS * x) by (nonlinear_arith)
                    requires
                        i + 1 <= MAX_PATHS,
                        x >= 0,
                ;
            }
            let q = self.path_at(i);
            i += 1;
            let resp = MAX_RESPONSES - self.paths.response_room(q);
            let chal = self.paths.challenge_owed(q);
            // §9.5: no DCID, nothing sent; there is no fallback to another CID.
            let dlen = match self.paths.dcid(q) {
                Some(c) => c.len(),
                None => continue,
            };
            if resp == 0 && !chal {
                continue;
            }
            let pn_len = match self.next_pn_len(PacketKind::OneRtt) {
                Some(l) => l,
                None => return Some((q, false, None)),
            };
            proof {
                self.paths.lemma_wf();
                assert(path_ok(self.paths.path(q)));
            }
            let b = self.paths.budget(q);
            //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
            //# An endpoint MUST expand datagrams that contain a PATH_CHALLENGE frame
            //# to at least the smallest allowed maximum datagram size of 1200 bytes,
            //# unless the anti-amplification limit for the path does not permit
            //# sending a datagram of this size.
            //
            //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
            //# An endpoint MUST expand datagrams that contain a PATH_RESPONSE frame
            //# to at least the smallest allowed maximum datagram size of 1200 bytes.
            //
            //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
            //# However, an endpoint MUST NOT expand the
            //# datagram containing the PATH_RESPONSE if the resulting data exceeds
            //# the anti-amplification limit.
            let padded = b >= MIN_INITIAL_DATAGRAM as u64;
            let frames: usize = resp + (if chal { 1 } else { 0 });
            let len = 1 + dlen + pn_len as usize + 9 * frames + AEAD_TAG_LEN;
            // Only the path's first datagram may be less than 1200 bytes: the client may have answered a challenge that went there
            // too late for us, and count the address as validated (docs/rca/2026-12-28-late-path-response.md).
            // P17: a failed path is Validated, so `padded` holds there short of 2^64 bytes sent. Nothing
            // in `wf` says so, hence the guard.
            if !padded && (len as u64 > b || self.paths.mtu_failed(q) || !self.paths.unsent(q)) {
                continue;
            }
            proof {
                assert(self.paths.has(q));
                assert(self.paths.ids().contains(q));
                crate::api_spec::evict::lemma_slots(self.paths.ids());
                assert(self.rs.view().cc.contains_key(path_slot(q)));
            }
            // Outside the window (RFC 9002 §7) the frames wait, as §8.2.2 lets a PATH_RESPONSE.
            let need = if padded { MIN_INITIAL_DATAGRAM } else { len };
            if self.rs.space_live(PacketKind::OneRtt) && need as u64 <= self.rs.rec().cc_room(slot_of(q), Tracked(bud)) {
                return Some((q, padded, Some(pn_len)));
            }
        }
        proof {
            assert forall|q: PathId| #[trigger] self.path_owes(q) implies !self.path_fits(q) by {
                assert(self.paths.ids().contains(q));
                let j = choose|j: int| 0 <= j < self.paths.ids().len() && self.paths.ids()[j] == q;
                assert(self.path_owes(self.paths.ids()[j]));
            }
            assert(i * crate::api::cost::x_rec(0) <= MAX_PATHS * crate::api::cost::x_rec(0)) by (nonlinear_arith)
                requires
                    i <= MAX_PATHS,
            ;
        }
        None
    }

    /// Path `q`'s owed responses, all taken, as PATH_RESPONSE frames.
    #[verifier::spinoff_prover]
    fn take_responses(paths: &mut Paths, q: PathId, Tracked(bud): Tracked<&mut Budget>) -> (r: Vec<Frame>)
        requires
            old(paths).wf(),
            old(paths).has(q),
        ensures
            final(bud).asked() == old(bud).asked() + path_list(),
            final(bud).n() == old(bud).n(),
            final(paths).wf(),
            kept(*old(paths), *final(paths), q),
            ({
                let a = old(paths).path(q);
                &&& final(paths).path(q) == (SpecPath {
                    responses: Seq::empty(),
                    responses_taken: a.responses_taken + a.responses,
                    amp_trace: a.amp_trace + a.responses.map_values(|x: [u8; 8]| AmpEv::Echoed(x)),
                    ..a
                })
                &&& frames_view(r@) == resp_frames(a.responses)
                &&& path_frames_ok(frames_view(r@))
            }),
    {
        let ghost p0 = *paths;
        let ghost a = p0.path(q);
        let ghost mut n: int = 0;
        // At most `MAX_RESPONSES` and a challenge: the reservation never grows.
        proof { Budget::ask(bud, path_list()); }
        let mut fs: Vec<Frame> = Vec::with_capacity(MAX_RESPONSES + 1);
        proof {
            assert(frames_view(fs@) =~= resp_frames(a.responses.take(0)));
            assert(path_frames_ok(frames_view(fs@)));
            assert(a.responses.skip(0) =~= a.responses);
            assert(a.responses_taken + a.responses.take(0) =~= a.responses_taken);
            assert(a.amp_trace + a.responses.take(0).map_values(|x: [u8; 8]| AmpEv::Echoed(x)) =~= a.amp_trace);
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
        //# On receiving a PATH_CHALLENGE frame, an endpoint MUST respond by
        //# echoing the data contained in the PATH_CHALLENGE frame in a
        //# PATH_RESPONSE frame.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
        //# An endpoint MUST NOT send more than one PATH_RESPONSE frame in
        //# response to one PATH_CHALLENGE frame; see Section 13.3.
        while let Some(x) = paths.take_response(q)
            invariant
                paths.wf(),
                paths.has(q),
                a == p0.path(q),
                kept(p0, *paths, q),
                0 <= n <= a.responses.len(),
                paths.path(q) == (SpecPath {
                    responses: a.responses.skip(n),
                    responses_taken: a.responses_taken + a.responses.take(n),
                    amp_trace: a.amp_trace + a.responses.take(n).map_values(|x: [u8; 8]| AmpEv::Echoed(x)),
                    ..a
                }),
                frames_view(fs@) == resp_frames(a.responses.take(n)),
                path_frames_ok(frames_view(fs@)),
            ensures
                n == a.responses.len(),
            decreases a.responses.len() - n,
        {
            let f = Frame::PathResponse(x);
            let ghost g = f@;
            let ghost v = frames_view(fs@);
            fs.push(f);
            proof {
                assert(a.responses.skip(n).drop_first() =~= a.responses.skip(n + 1));
                assert(a.responses.take(n).push(a.responses[n]) =~= a.responses.take(n + 1));
                assert((a.responses_taken + a.responses.take(n)).push(a.responses[n]) =~= a.responses_taken
                    + a.responses.take(n + 1));
                assert(frames_view(fs@) =~= v.push(g));
                assert((a.amp_trace + a.responses.take(n).map_values(|x: [u8; 8]| AmpEv::Echoed(x))).push(AmpEv::Echoed(a.responses[n]))
                    =~= a.amp_trace + a.responses.take(n + 1).map_values(|x: [u8; 8]| AmpEv::Echoed(x)));
                lemma_path_frame_push(v, g);
                assert(v.push(g) =~= resp_frames(a.responses.take(n + 1)));
                n = n + 1;
            }
        }
        proof {
            assert(a.responses.take(n) =~= a.responses);
            assert(a.responses.skip(n) =~= Seq::empty());
        }
        fs
    }

    /// The frames owed on `q`: its responses, oldest first, and its owed challenge, taken.
    #[verifier::spinoff_prover]
    pub(super) fn take_path_frames(&mut self, q: PathId, padded: bool, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Vec<Frame>)
        requires
            old(self).wf(),
            old(self).paths.has(q),
            old(self).paths.path(q).state is Validated ==> padded,
        ensures
            final(self).peer_cids == old(self).peer_cids,
            final(bud).asked() == old(bud).asked() + path_list(),
            final(bud).n() == old(bud).n(),
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).pend == old(self).pend,
            *final(self) == (Connection { paths: final(self).paths, ..*old(self) }),
            kept(old(self).paths, final(self).paths, q),
            ({
                let a = old(self).paths.path(q);
                let b = final(self).paths.path(q);
                &&& b.dcid == a.dcid
                &&& b.peer_used == a.peer_used
                &&& b.dcids == a.dcids
                &&& b.budget == a.budget
                &&& b.amp_trace == a.amp_trace + crate::api_spec::path_heard::owed_evs(a, padded, now, old(self).chal_pto_spec(q))
                &&& b.responses.len() == 0
                &&& b.responses_taken == a.responses_taken + a.responses
                &&& a.owed ==> b.challenge is Some && b.challenge.unwrap().2 == padded
                &&& r@.len() == n_path_frames(a)
                &&& path_frames_ok(frames_view(r@))
                &&& frames_view(r@) == path_frames_of(a)
            }),
            final(self).tx_timers(*old(self), now),
    {
        // The DCID and frame facts are the lemmas'.
        broadcast use crate::api_spec::ld_run::group_ld_grew;
        proof { reveal(Connection::tx_frame); }
        let ghost s0 = *self;
        proof {
            Connection::lemma_parts_facts(s0);
        }
        // §8.2.4: by the round trips held as the challenge goes out.
        let pto = self.chal_pto(q);
        let mut fs = Connection::take_responses(&mut self.paths, q, Tracked(bud));
        let ghost v1 = frames_view(fs@);
        let ghost p1 = self.paths;
        proof {
            assert(p1.ids() == s0.paths.ids()) by {
                reveal(kept);
            }
        }
        proof {
            assert(p1.path(q).state == s0.paths.path(q).state) by {
                reveal(kept);
            }
            p1.lemma_wf();
            assert(p1.has(q)) by {
                reveal(kept);
            }
            assert(path_ok(p1.path(q)));
            crate::api_spec::home_ids::lemma_proven(p1.path(q));
        }
        if let Some(y) = self.paths.take_challenge(q, padded, now, pto) {
            let f = Frame::PathChallenge(y);
            let ghost g = f@;
            fs.push(f);
            proof {
                assert(frames_view(fs@) =~= v1.push(g));
                lemma_path_frame_push(v1, g);
            }
        }
        proof {
            assert(frames_view(fs@) =~= path_frames_of(s0.paths.path(q)));
            let a0 = s0.paths.path(q);
            assert(self.paths.path(q).amp_trace =~= a0.amp_trace + crate::api_spec::path_heard::owed_evs(a0, padded, now, pto));
            lemma_kept_steps(s0.paths, p1, self.paths, q);
            lemma_kept_chals(s0.paths, self.paths, q);
            assert(self.paths.ids() == s0.paths.ids() && self.paths.retired_spec() == s0.paths.retired_spec()) by {
                reveal(kept);
            }
            crate::api_spec::path_heard::lemma_owed_unsent(a0.amp_trace, a0, padded, now, pto);
            self.lemma_path_edit(s0, q);
            assert(self.paths.has(self.hs_path)) by {
                reveal(kept);
            }
            Connection::paths_edit_preserves_wf_parts(s0, *self);
            super::hist::lemma_proof_on(s0.paths, self.paths, q, crate::api_spec::path_heard::owed_evs(a0, padded, now, pto), s0.hs_path);
            self.lemma_dcids_same(s0, q);
            self.lemma_path_timers(s0, q, now, pto);
        }
        fs
    }

    /// `take_path_frames`'s timers: only path `q`'s challenge moved, to `now` (split from
    /// `take_path_frames` for the rlimit).
    pub(super) proof fn lemma_path_timers(&self, s0: Connection, q: PathId, now: u64, pto: u64)
        requires
            *self == (Connection { paths: self.paths, ..s0 }),
            kept(s0.paths, self.paths, q),
            s0.paths.has(q),
            pto > 0,
            s0.paths.path(q).owed ==> self.paths.path(q).challenge is Some && self.paths.path(q).challenge.unwrap().1 == crate::lifecycle::spec_sat_add(
                now,
                crate::lifecycle::spec_sat3(pto),
            ),
            !s0.paths.path(q).owed ==> self.paths.path(q).challenge == s0.paths.path(q).challenge && self.paths.path(q).owed == s0.paths.path(q).owed,
            self.paths.path(q).state == s0.paths.path(q).state,
            self.paths.path(q).budget == s0.paths.path(q).budget,
            self.paths.path(q).dcid == s0.paths.path(q).dcid,
        ensures
            self.tx_timers(s0, now),
    {
        reveal(Connection::tx_timers);
        let a = s0.paths.active_spec();
        if a != q {
            assert(self.paths.path(a) == s0.paths.path(a));
        }
        self.lemma_blocked_less(s0);
        assert forall|r: PathId|
            #[trigger] self.paths.has(r) && timed(self.paths.path(r)) implies s0.paths.has(r) && (self.paths.path(r).challenge
                == s0.paths.path(r).challenge && timed(s0.paths.path(r)) || now < self.paths.path(r).challenge.unwrap().1 || self.paths.path(r).challenge.unwrap().1 == u64::MAX) by {
            if r != q {
                assert(self.paths.path(r) == s0.paths.path(r));
            }
        }
    }

    /// The 1-RTT packet of `fs` on `q`, under `q`'s DCID. Its packet number is not taken yet.
    pub(super) fn path_packet(&self, q: PathId, fs: Vec<Frame>, pn_len: u8, Tracked(bud): Tracked<&mut Budget>) -> (p: OutPacket)
        requires
            self.wf(),
            self.paths.has(q),
            self.paths.path(q).dcid is Some,
            1 <= fs@.len() <= MAX_RESPONSES + 1,
            path_frames_ok(frames_view(fs@)),
            min_pn_len(self.sent(PacketKind::OneRtt).next_pn_spec(), self.sent(PacketKind::OneRtt).largest_acked_spec(), pn_len as nat),
        ensures
            final(bud).asked() == old(bud).asked() + crate::ask::m_cid(),
            final(bud).n() == old(bud).n(),
            p@.kind is OneRtt,
            p@.pn == self.sent(PacketKind::OneRtt).next_pn_spec(),
            Some(p@.dcid) == self.paths.path(q).dcid,
            p@.spin == spin_for(self.spin, p@.dcid),
            p@.frames == frames_view(fs@),
            p@.pn_len == pn_len,
            p@.padding == 0,
            out_packet_wf(p@, self.sent(PacketKind::OneRtt).largest_acked_spec()),
            out_packet_len(p@) == 1 + p@.dcid.len() + pn_len + 9 * fs@.len() + AEAD_TAG_LEN,
    {
        proof { reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
            assert(path_ok(self.paths.path(q)));
        }
        let dcid = match self.paths.dcid(q) {
            Some(d) => byteq::room::copy_in(d, Tracked(byteq::budget::Budget::room(bud, crate::ask::m_cid()))),
            None => {
                proof {
                    assert(false);
                }
                Vec::new()
            },
        };
        let ghost frames = frames_view(fs@);
        let spin = spin_of(self.spin, dcid.as_slice());
        let p = OutPacket {
            kind: PacketKind::OneRtt,
            dcid,
            scid: Vec::new(),
            pn: self.sent_next_pn(PacketKind::OneRtt),
            pn_len,
            frames: fs,
            padding: 0,
            spin,
        };
        proof {
            assert(p@.frames == frames);
        }
        p
    }

    /// The one packet `p` of `d`, numbered `o`'s next, is fresh once `self` has taken its number.
    pub(super) proof fn lemma_one_fresh(&self, o: Connection, d: SpecOutDatagram, p: SpecOutPacket)
        requires
            o.wf(),
            d.packets == seq![p],
            p.kind is OneRtt,
            p.pn == o.sent(PacketKind::OneRtt).next_pn_spec(),
            self.sent(PacketKind::OneRtt).next_pn_spec() == p.pn + 1,
            self.out_log@ == o.out_log@,
        ensures
            forall|k: PacketKind|
                #[trigger] pns_fresh(log_pns(self.out_log@, k), packets_pns(d.packets, k), self.sent(k).next_pn_spec()),
    {
        reveal(Connection::sent);
        reveal(parts::wf_pn);
        let s = d.packets;
        assert(o.wf_pn());
        assert forall|k: PacketKind|
            #[trigger] pns_fresh(log_pns(self.out_log@, k), packets_pns(s, k), self.sent(k).next_pn_spec()) by {
            let l = log_pns(self.out_log@, k);
            let b = packets_pns(s, k);
            lemma_one_packet(p, k);
            if k is OneRtt {
                assert(pns_ok(l, o.sent(PacketKind::OneRtt).next_pn_spec()));
                assert forall|i: int, j: int| 0 <= i < l.len() && 0 <= j < b.len() implies #[trigger] l[i] < #[trigger] b[j] by {
                    assert(b[j] == p.pn);
                    assert(l[i] < o.sent(PacketKind::OneRtt).next_pn_spec());
                }
            }
        }
    }

    /// `transmit_ok` and the shape of a one-packet datagram of PATH frames.
    pub(super) proof fn lemma_one_sent(&self, o: Connection, d: SpecOutDatagram, p: SpecOutPacket)
        requires
            d.packets == seq![p],
            out_datagram_len(d) <= MAX_DATAGRAM,
            p.kind is OneRtt,
            o.complete,
            p.pn == o.sent(PacketKind::OneRtt).next_pn_spec(),
            o.tx_open(),
            out_packet_wf(p, o.sent(PacketKind::OneRtt).largest_acked_spec()),
            forall|j: int|
                0 <= j < p.frames.len() ==> #[trigger] p.frames[j] is PathResponse || p.frames[j] is PathChallenge,
            self.sent(PacketKind::OneRtt).next_pn_spec() == p.pn + 1,
            forall|k: PacketKind| !(k is OneRtt) ==> #[trigger] self.sent(k).next_pn_spec() == o.sent(k).next_pn_spec(),
            self.sent(PacketKind::OneRtt).largest_acked_spec() == o.sent(PacketKind::OneRtt).largest_acked_spec(),
            p.frames.len() > 0,
            forall|k: PacketKind| #[trigger] self.recv(k) == o.recv(k),
        ensures
            transmit_ok(o, *self, d),
            same_dcid(d),
            initial_padded(d),
    {
        reveal(Connection::sent);
        assert(self.packet_said(o, p)) by {
            reveal(frames_timed);
            reveal(frames_retire);
            reveal(retires_other);
        }
        let s = d.packets;
        assert(one_a_level(s)) by {
            reveal(one_a_level);
        }
        assert(forall|i: int| 0 <= i < s.len() ==> i == 0 && #[trigger] s[i] == p);
        assert forall|k: PacketKind| #[trigger] acks_told(o.recv(k), self.recv(k), k, s) by {
            assert(!(p.frames[0] is Ack) && !(p.frames[0] is Padding));
            lemma_told_same(o.recv(k), k, s);
        }
        assert forall|k: PacketKind| #[trigger] pns_ok(packets_pns(s, k), self.sent(k).next_pn_spec()) by {
            lemma_one_packet(p, k);
        }
        assert forall|k: PacketKind| pns_built(#[trigger] packets_pns(s, k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()) by {
            lemma_one_packet(p, k);
        }
        reveal(Connection::tx_keyed);
        if has_eliciting_initial(s) {
            let (a, b) = choose|a: int, b: int|
                0 <= a < s.len() && s[a].kind is Initial && 0 <= b < s[a].frames.len() && ack_eliciting(
                    spec_frame_type(#[trigger] s[a].frames[b]),
                );
            assert(s[a] == p);
        }
    }

    /// P12-P14's frame rules for a one-packet datagram of `q`'s owed PATH frames (split from
    /// `send_path_datagram` for the rlimit).
    pub(super) proof fn lemma_path_frames_rules(&self, o: Connection, d: SpecOutDatagram, w: SpecOutPacket, q: PathId)
        requires
            d.packets == seq![w],
            d.path == q,
            w.kind is OneRtt,
            w.frames == path_frames_of(o.paths.path(q)),
            path_ok(o.paths.path(q)),
            self.paths.path(q).responses.len() == 0,
            self.paths.path(q).responses_taken == o.paths.path(q).responses_taken + o.paths.path(q).responses,
            self.dcid_held(q, w.dcid),
            w.spin == spin_for(self.spin, w.dcid),
        ensures
            only_path_frames(d),
            o.challenges_recorded(d),
            self.responses_echoed(o, d),
            self.dcid_unshared(d),
    {
        let sf = path_frames_of(o.paths.path(q));
        lemma_path_frames_of(o.paths.path(q));
        assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies #[trigger] d.packets[i].frames[j]
            is PathResponse || d.packets[i].frames[j] is PathChallenge by {
            assert(d.packets[i] == w);
            assert(w.frames[j] == sf[j]);
        }
        assert(o.challenges_recorded(d)) by {
            assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies (#[trigger] d.packets[i].frames[j] matches SpecFrame::PathChallenge(
                y,
            ) ==> {
                let a = o.paths.path(d.path);
                &&& a.owed
                &&& a.challenge is Some
                &&& y == a.challenge.unwrap().0@
            }) by {
                assert(d.packets[i] == w);
                assert(w.frames[j] == sf[j]);
            }
        }
        assert(d.packets[0] == w);
        assert(self.dcid_unshared(d)) by {
            assert forall|i: int| 0 <= i < d.packets.len() && #[trigger] d.packets[i].kind is OneRtt implies self.dcid_held(
                d.path,
                d.packets[i].dcid,
            ) && d.packets[i].spin == spin_for(self.spin, d.packets[i].dcid) by {
                assert(d.packets[i] == w);
            }
        }
    }

    /// The one packet `w` of the path datagram `d`, about to take its number from `self` (`send_path_packet`): the
    /// facts the record and the log need of it.
    pub(super) proof fn lemma_path_fits(&self, c: Connection, d: SpecOutDatagram, w: SpecOutPacket)
        requires
            numbered(c.rs.ld().steps, PacketKind::OneRtt),
            self.wf(),
            c.wf(),
            self.settled(),
            d.packets == seq![w],
            w.kind is OneRtt,
            w.pn == self.sent(PacketKind::OneRtt).next_pn_spec(),
            c.sent(PacketKind::OneRtt).next_pn_spec() == w.pn + 1,
            forall|i: int| 0 <= i < c.rs.store(PacketKind::OneRtt).ents().len() ==> (#[trigger] c.rs.store(
                PacketKind::OneRtt,
            ).ents()[i]).0 < w.pn,
            c.out_log@ == self.out_log@,
            c.pend == self.pend,
            c.paths == self.paths,
            c.complete,
            c.rs.view() == self.rs.view(),
            self.paths.has(d.path),
            forall|j: int| 0 <= j < w.frames.len() ==> #[trigger] w.frames[j] is PathResponse || w.frames[j] is PathChallenge,
            0 < w.frames.len() <= MAX_REC_FRAMES,
            out_packet_sized(w),
            out_datagram_len(d) <= MAX_DATAGRAM,
            out_datagram_len(d) <= cc_room_spec(self.rs.view(), path_slot(d.path)),
            self.rs.view().space_gen[sp(PacketKind::OneRtt)] == 0,
            self.rs.view().records_total < MAX_RECORDS,
        ensures
            c.unrec_fits(w, d.path, true),
            built_sizes(c.rs, d.packets),
            frame_pieces(w.frames) == Multiset::<PieceKey>::empty(),
            out_packet_len(w) == out_datagram_len(d),
    {
        hide(out_packet_sized);
        assert(elic(w)) by {
            assert(ack_eliciting(spec_frame_type(w.frames[0])));
        }
        lemma_one_packet(w, w.kind);
        lemma_frame_pieces_none(w.frames);
        Connection::lemma_log_below(*self, PacketKind::OneRtt);
        reveal(Connection::sent);
        super::sizes::lemma_built_empty(c.rs);
        super::sizes::lemma_built_new(c.rs, Seq::<SpecOutPacket>::empty(), w);
        assert(d.packets =~= Seq::<SpecOutPacket>::empty().push(w));
    }

    /// `send_path_datagram`'s promises about `d` from its steps' (split for the rlimit): `s0` before, `s1` with the owed
    /// frames taken, `self` with `d` sent.
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_path_sent(&self, o: Connection, s0: Connection, s1: Connection, d: SpecOutDatagram, w: SpecOutPacket)
        requires
            o.wf(),
            s0.wf(),
            s1.wf(),
            self.wf(),
            s0.tx_kept(o),
            s0.complete,
            s0.paths.has(d.path),
            kept(s0.paths, s1.paths, d.path),
            s1 == (Connection { paths: s1.paths, ..s0 }),
            s0.tx_open(),
            s1.paths.path(d.path).responses.len() == 0,
            s1.paths.path(d.path).responses_taken == s0.paths.path(d.path).responses_taken + s0.paths.path(d.path).responses,
            self.paths_charged(s1, d.path, out_datagram_len(d)),
            Some(w.dcid) == s1.paths.path(d.path).dcid,
            w.spin == spin_for(self.spin, w.dcid),
            d.packets == seq![w],
            w.kind is OneRtt,
            w.pn == s0.sent(PacketKind::OneRtt).next_pn_spec(),
            w.frames.len() > 0,
            forall|k: PacketKind| #[trigger] self.recv(k) == s0.recv(k),
            w.frames == path_frames_of(s0.paths.path(d.path)),
            out_packet_wf(w, s0.sent(PacketKind::OneRtt).largest_acked_spec()),
            out_datagram_len(d) <= MAX_DATAGRAM,
            s0.paths.budget_spec(d.path) >= 1200 ==> out_datagram_len(d) == 1200,
            s0.paths.budget_spec(d.path) >= 1200 || s0.sent_at(d.path) == 0,
            self.sent(PacketKind::OneRtt).next_pn_spec() == w.pn + 1,
            forall|k: PacketKind| !(k is OneRtt) ==> #[trigger] self.sent(k).next_pn_spec() == s0.sent(k).next_pn_spec(),
            self.sent(PacketKind::OneRtt).largest_acked_spec() == s0.sent(PacketKind::OneRtt).largest_acked_spec(),
            !self.closed_spec(),
        ensures
            transmit_ok(o, *self, d),
            initial_padded(d),
            same_dcid(d),
            self.path_rules(o, d),
            only_path_frames(d),
            s0.paths.budget_spec(d.path) >= 1200 ==> mtu_failed_frames(d),
    {
        let q = d.path;
        reveal(Connection::path_rules);
        Connection::lemma_parts_facts(s0);
        Connection::lemma_parts_facts(s1);
        s0.paths.lemma_wf();
        s1.paths.lemma_wf();
        assert(path_ok(s0.paths.path(q)));
        lemma_path_frames_of(s0.paths.path(q));
        s0.lemma_tx_kept(o);
        self.lemma_one_sent(o, d, w);
        self.lemma_held(q, w.dcid);
        self.lemma_path_frames_rules(o, d, w, q);
    }

    /// A path that owed a response may still send it once its frames are taken.
    proof fn lemma_owed_slack(&self, s0: Connection, q: PathId, padded: bool, now: u64)
        requires
            s0.wf(),
            s0.paths.has(q),
            s0.paths.path(q).responses.len() > 0,
            *self == (Connection { paths: self.paths, ..s0 }),
            self.paths.path(q).amp_trace == s0.paths.path(q).amp_trace + crate::api_spec::path_heard::owed_evs(s0.paths.path(q), padded, now, s0.chal_pto_spec(q)),
        ensures
            self.slack(q),
    {
        s0.lemma_due_slack(q);
        reveal(crate::api_spec::p6::resp_slack);
        crate::api_spec::p6::lemma_recv_count_grew(s0.paths.path(q).amp_trace, self.paths.path(q).amp_trace);
    }

    /// ... said of the datagram `d` that holds what `q` owed: its one packet is `w`.
    proof fn lemma_response_slack(&self, s0: Connection, q: PathId, padded: bool, now: u64, d: SpecOutDatagram, w: SpecOutPacket)
        requires
            s0.wf(),
            s0.paths.has(q),
            *self == (Connection { paths: self.paths, ..s0 }),
            self.paths.path(q).amp_trace == s0.paths.path(q).amp_trace + crate::api_spec::path_heard::owed_evs(s0.paths.path(q), padded, now, s0.chal_pto_spec(q)),
            d.packets == seq![w],
            w.frames == path_frames_of(s0.paths.path(q)),
        ensures
            path_frames_of(s0.paths.path(q)).len() == n_path_frames(s0.paths.path(q)),
            has_response(d) ==> self.slack(q),
    {
        lemma_path_frames_of(s0.paths.path(q));
        if has_response(d) {
            let (i, j) = choose|i: int, j: int|
                0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() && #[trigger] d.packets[i].frames[j] is PathResponse;
            assert(d.packets[i] == w);
            assert(j < s0.paths.path(q).responses.len());
            self.lemma_owed_slack(s0, q, padded, now);
        }
    }

    /// `send_path_datagram`'s events on its path (`path_heard::paths_sent`), split for the rlimit.
    proof fn lemma_path_heard(&self, s0: Connection, s1: Connection, d: SpecOutDatagram, w: SpecOutPacket, padded: bool, now: u64)
        requires
            s0.paths.has(d.path),
            kept(s0.paths, s1.paths, d.path),
            s1.paths.path(d.path).amp_trace == s0.paths.path(d.path).amp_trace + crate::api_spec::path_heard::owed_evs(s0.paths.path(d.path), padded, now, s0.chal_pto_spec(d.path)),
            self.paths_charged(s1, d.path, out_datagram_len(d)),
            s0.paths.path(d.path).responses.len() > 0 || s0.paths.path(d.path).owed,
            padded == (out_datagram_len(d) == 1200),
            d.packets == seq![w],
            w.frames == path_frames_of(s0.paths.path(d.path)),
        ensures
            crate::api_spec::path_heard::paths_sent(s0.paths, self.paths, Some(d), now),
            Connection::asks_timed(s0, *self, Some(d)),
    {
        crate::api_spec::path_heard::lemma_sent_owed(s0.paths, s1.paths, self.paths, d, padded, now, s0.chal_pto_spec(d.path));
        assert(self.paths.amp_trace(d.path) == s0.paths.amp_trace(d.path) + crate::api_spec::path_heard::owed_evs(s0.paths.path(d.path), padded, now, s0.chal_pto_spec(d.path))
            + seq![crate::amp::AmpEv::Sent(out_datagram_len(d))]);
        assert(crate::api_spec::path_heard::tr(s0.paths, d.path) == s0.paths.amp_trace(d.path)
            && crate::api_spec::path_heard::tr(self.paths, d.path) == self.paths.amp_trace(d.path)) by {
            reveal(crate::api_spec::path_heard::paths_sent);
        }
        crate::api_spec::path_heard::lemma_asked_owed(s0.paths, self.paths, d.path, s0.paths.path(d.path), padded, now, s0.chal_pto_spec(d.path), out_datagram_len(d));
    }

    /// The path datagram `d`, one final 1-RTT packet of PATH frames, sent: its number taken, its record made (RFC 9002
    /// A.5), the datagram logged and charged to its path's §8.1 budget.
    #[verifier::spinoff_prover]
    pub(super) fn send_path_packet(&mut self, d: &OutDatagram, now: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).live(PacketKind::OneRtt),
            old(self).paths.has(d@.path),
            d@.packets.len() == 1,
            ({
                let w = d@.packets[0];
                &&& w.kind is OneRtt
                &&& w.pn == old(self).sent(PacketKind::OneRtt).next_pn_spec()
                &&& w.pn < PN_MAX
                &&& w.spin == spin_for(old(self).spin, w.dcid)
                &&& 0 < w.frames.len() <= MAX_REC_FRAMES
                &&& out_packet_sized(w)
                &&& forall|j: int|
                    0 <= j < w.frames.len() ==> #[trigger] w.frames[j] is PathResponse || w.frames[j] is PathChallenge
            }),
            out_datagram_len(d@) <= MAX_DATAGRAM,
            out_datagram_len(d@) <= old(self).paths.budget_spec(d@.path),
            out_datagram_len(d@) <= cc_room_spec(old(self).rs.view(), path_slot(d@.path)),
            has_response(d@) ==> old(self).paths.path(d@.path).responses.len() == 0 && old(self).slack(d@.path),
            old(self).rs.view().space_gen[sp(PacketKind::OneRtt)] == 0,
            old(self).rs.view().records_total < MAX_RECORDS,
            super::hist::dgram_held(old(self).paths, d@),
            old(bud).n() >= c_tx_com(),
        ensures
            final(self).dues() == old(self).dues(),
            final(self).peer_cids == old(self).peer_cids,
            sized() ==> final(bud).asked() <= old(bud).asked() + m_record() + measure(),
            final(self).hs_done == old(self).hs_done,
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            forall|j: PacketKind| #[trigger] final(self).recv(j) == old(self).recv(j),
            final(self).lc == old(self).lc,
            final(self).settled(),
            final(self).polled == old(self).polled,
            final(self).out_log() == old(self).out_log().push(d@),
            Connection::path_counted(*old(self), *final(self), d@, now),
            final(self).poll_left() < old(self).poll_left(),
            final(self).paths_charged(*old(self), d@.path, out_datagram_len(d@)),
            final(self).lc == old(self).lc,
            forall|k: PacketKind| !(k is OneRtt) ==> #[trigger] final(self).sent(k).next_pn_spec() == old(self).sent(k).next_pn_spec(),
            final(self).sent(PacketKind::OneRtt).next_pn_spec() == d@.packets[0].pn + 1,
            final(self).sent(PacketKind::OneRtt).largest_acked_spec() == old(self).sent(PacketKind::OneRtt).largest_acked_spec(),
            final(self).tx_timers(*old(self), now),
            Connection::streams_cut(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= c_tx_com(),
    {
        let q = d.path;
        let ghost s0 = *self;
        let ghost w = d@.packets[0];
        proof {
            assert(d.packets@[0]@ == w);
            assert(d@.packets =~= seq![w]);
        }
        self.commit_pn(PacketKind::OneRtt);
        let ghost c = *self;
        proof {
            s0.lemma_path_fits(c, d@, w);
            self.lemma_tx_same(s0, now);
        }
        self.commit_record_b(&d.packets[0], q, true, now, Tracked(bud));
        let ghost c1 = *self;
        proof {
            assert(crate::api_spec::crypto_log::dgram_done(d@, c1.complete)) by {
                reveal(crate::api_spec::crypto_log::dgram_done);
            }
            super::tx_record::lemma_built_push_rec(c.rs, c1.rs, d@.packets, 0);
            assert(on_path(w)) by { assert(w.frames[0] is PathResponse || w.frames[0] is PathChallenge); }
            lemma_one_sent(s0.rs, c.rs, c1.rs, d@.packets, path_slot(q), clamped(now, s0.rs.clock()));
            Connection::lemma_pns_sent(c1, c);
            c1.lemma_one_fresh(s0, d@, w);
            c1.lemma_tx_trans(c, s0, now);
            Connection::lemma_tx_frame_trans(s0, c, c1);
            assert(c1.pend@ == pend_empty());
            Connection::lemma_tx_levels(s0, c1);
            assert(c1.spin == s0.spin) by { reveal(Connection::tx_frame); }
        }
        self.commit_datagram(q, d, Tracked(bud));
        proof {
            assert forall|j: PacketKind| #[trigger] self.recv(j) == s0.recv(j) by {
                assert(c1.recv(j) == s0.recv(j));
                match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
            self.lemma_only_logged(c1);
            assert(self.tx_timers(c1, now));
            self.lemma_tx_trans(c1, s0, now);
            Connection::lemma_left_kept(s0, c);
            Connection::lemma_left_kept(c, c1);
            Connection::lemma_left_kept(c1, *self);
            Connection::lemma_tx_frame_trans(s0, c1, *self);
            Connection::lemma_tx_levels(s0, *self);
        }
    }

    /// Takes the frames owed on `q`, builds their packet and sends it. `q`'s budget and window were checked by
    /// `choose_path`, before anything was taken.
    #[verifier::spinoff_prover]
    pub(super) fn send_path_datagram(
        &mut self,
        q: PathId,
        expand: bool,
        pn_len: u8,
        now: u64,
        Ghost(o): Ghost<Connection>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (d: OutDatagram)
        requires
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).live(PacketKind::OneRtt),
            old(self).polled@.len() == 0,
            old(self).tx_kept(o),
            old(self).paths.has(q),
            old(self).paths.path(q).dcid is Some,
            !old(self).closed_spec(),
            old(self).paths.path(q).responses.len() > 0 || old(self).paths.path(q).owed,
            old(self).sent(PacketKind::OneRtt).next_pn_spec() < PN_MAX,
            min_pn_len(
                old(self).sent(PacketKind::OneRtt).next_pn_spec(),
                old(self).sent(PacketKind::OneRtt).largest_acked_spec(),
                pn_len as nat,
            ),
            expand == (old(self).paths.budget_spec(q) >= 1200),
            !expand ==> old(self).path_packet_len(q, pn_len as nat) <= old(self).paths.budget_spec(q),
            old(self).paths.mtu_failed_spec(q) ==> expand,
            !expand ==> old(self).sent_at(q) == 0,
            old(self).path_room(q, expand, pn_len as nat),
            old(bud).n() >= c_tx_com(),
        ensures
            final(self).dues() == old(self).dues(),
            final(self).peer_cids == old(self).peer_cids,
            sized() ==> final(bud).asked() <= old(bud).asked() + m_path(),
            final(self).lc == old(self).lc,
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).polled@.len() == 0,
            final(self).out_log() == old(self).out_log().push(d@),
            d@.path == q,
            transmit_ok(o, *final(self), d@),
            initial_padded(d@),
            same_dcid(d@),
            o.mtu_failed_at(q) ==> mtu_failed_frames(d@) && out_datagram_len(d@) == 1200,
            final(self).path_rules(o, d@),
            only_path_frames(d@),
            crate::api_spec::path_heard::paths_sent(old(self).paths, final(self).paths, Some(d@), now),
            Connection::asks_timed(*old(self), *final(self), Some(d@)),
            Connection::path_counted(*old(self), *final(self), d@, now),
            final(self).poll_left() < old(self).poll_left(),
            final(self).lc == old(self).lc,
            final(self).tx_timers(*old(self), now),
            // §8.2.3: only a sent challenge's real size can validate the MTU.
            o.paths.path(q).owed ==> final(self).paths.path(q).challenge is Some
                && final(self).paths.path(q).challenge.unwrap().2 == (out_datagram_len(d@) == 1200),
            Connection::streams_cut(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= c_tx_com(),
    {
        proof {
            if sized() {
                lemma_sized();
            }
        }
        let ghost s0 = *self;
        proof {
            Connection::lemma_parts_facts(s0);
            s0.paths.lemma_wf();
            assert(path_ok(s0.paths.path(q)));
        }
        proof {
            if s0.paths.path(q).state is Validated {
                s0.paths.lemma_budget_valid(q);
            }
        }
        let fs = self.take_path_frames(q, expand, now, Tracked(bud));
        let ghost sf = frames_view(fs@);
        let ghost s1 = *self;
        let p = self.path_packet(q, fs, pn_len, Tracked(bud));
        let ghost v = p@;
        proof { Budget::ask(bud, packet_list()); }
        let mut ps: Vec<OutPacket> = Vec::with_capacity(1);
        ps.push(p);
        let mut d = OutDatagram { path: q, packets: ps };
        proof {
            assert(d@.packets =~= seq![v]);
            lemma_one_packet(v, v.kind);
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.3
        //# However, the endpoint MUST initiate
        //# another path validation with an expanded datagram to verify that the
        //# path supports the required MTU.
        if expand {
            proof { Budget::ask(bud, measure()); }
            pad_datagram(&mut d, MIN_INITIAL_DATAGRAM);
        }
        let ghost w = d@.packets[0];
        proof {
            assert(d@.packets =~= seq![w]);
            let la = s1.sent(PacketKind::OneRtt).largest_acked_spec();
            if expand {
                let i = choose|i: int|
                    #![trigger d@.packets[i]]
                    0 <= i < seq![v].len() && d@.packets == seq![v].update(
                        i,
                        padded(seq![v][i], (d@.packets[i].padding - seq![v][i].padding) as nat),
                    ) && d@.packets[i].padding >= seq![v][i].padding;
                assert(i == 0);
                assert(seq![v][0] == v);
                assert(out_packet_wf(seq![v][0], la));
                assert(out_packet_wf(d@.packets[0], la));
            }
        }
        proof {
            s1.lemma_response_slack(s0, q, expand, now, d@, w);
        }
        proof {
            s0.lemma_tx_held();
            assert(super::hist::dgram_held(self.paths, d@)) by {
                assert(s0.paths.has(q) && self.paths.has(q));
            }
        }
        proof {
            assert(self.complete == s0.complete && self.settled()) by {
                reveal(Connection::tx_frame);
            }
        }
        let ghost s1b = *self;
        self.send_path_packet(&d, now, Tracked(bud));
        proof {
            assert(self.spin == s0.spin) by {
                reveal(Connection::tx_frame);
            }
            Connection::lemma_tx_frame_trans(s0, s1, *self);
            assert(s1.poll_left() == s0.poll_left());
            self.lemma_tx_trans(s1, s0, now);
            assert forall|k: PacketKind| #[trigger] self.recv(k) == s0.recv(k) by {
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                assert(self.recv(k) == s1b.recv(k));
            }
            self.lemma_path_sent(o, s0, s1, d@, w);
            self.lemma_path_heard(s0, s1, d@, w, expand, now);
            // The rest of the contract, a fact at a time (7.1M in one query at the end).
            assert(Connection::path_counted(s0, *self, d@, now));
            assert(Connection::streams_cut(s0, *self));
            assert(o.paths.path(q).owed ==> self.paths.path(q).challenge is Some && self.paths.path(q).challenge.unwrap().2 == (out_datagram_len(d@)
                == 1200));
        }
        d
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
    //# An endpoint MUST NOT delay transmission of a
    //# packet containing a PATH_RESPONSE frame unless constrained by
    //# congestion control.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
    //# A PATH_RESPONSE frame MUST be sent on the network path where the
    //# PATH_CHALLENGE frame was received.
    /// PATH_RESPONSE and PATH_CHALLENGE datagrams, ahead of data: one 1-RTT packet of everything the path is owed,
    /// recorded and within the path's window (`path_counted`).
    /// A None with the connection still Open has left what `tx_kept` reads alone.
    #[verifier::spinoff_prover]
    pub(super) fn build_path_datagram(&mut self, now: u64, Ghost(o): Ghost<Connection>, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            old(self).tx_kept(o),
            old(bud).n() >= c_tx_one(),
        ensures
            final(self).peer_cids == old(self).peer_cids,
            final(self).phase_spec() is Open ==> final(self).dues() == old(self).dues(),
            r matches Some(d) ==> d@.packets.len() <= 3,
            sized() ==> final(bud).asked() <= old(bud).asked() + m_path(),
            final(self).hs_done == old(self).hs_done,
            Connection::tx_frame(*old(self), *final(self)),
            r is None ==> final(self).now == old(self).now,
            r is None ==> sents(final(self).rs.ld().steps) == sents(old(self).rs.ld().steps),
            final(self).wf(),
            final(self).settled(),
            final(self).polled@.len() == 0,
            final(self).out_log() == match r {
                Some(d) => old(self).out_log().push(d@),
                None => old(self).out_log(),
            },
            r is None && final(self).phase_spec() is Open ==> final(self).tx_kept(o),
            r is None ==> final(self).paths_out(),
            !(final(self).phase_spec() is Open) ==> final(self).phase_spec() is Closed && r is None && old(self).no_pn_left(),
            r matches Some(d) ==> {
                &&& transmit_ok(o, *final(self), d@)
                &&& initial_padded(d@)
                &&& same_dcid(d@)
                &&& o.mtu_failed_at(d@.path) ==> mtu_failed_frames(d@) && out_datagram_len(d@) == 1200
                &&& final(self).path_rules(o, d@)
                &&& only_path_frames(d@)
                &&& Connection::path_counted(*old(self), *final(self), d@, now)
                &&& final(self).poll_left() < old(self).poll_left()
                &&& o.paths.path(d@.path).owed ==> final(self).paths.path(d@.path).challenge is Some
                    && final(self).paths.path(d@.path).challenge.unwrap().2 == (out_datagram_len(d@) == 1200)
            },
            final(self).tx_timers(*old(self), now),
            crate::api_spec::path_heard::paths_sent(old(self).paths, final(self).paths, match r { Some(d) => Some(d@), None => None }, now),
            Connection::asks_timed(*old(self), *final(self), match r { Some(d) => Some(d@), None => None }),
            Connection::streams_cut(*old(self), *final(self)),
            Connection::tx_ended(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= if r is Some { c_tx_one() } else { c_paths() },
    {
        proof { reveal(parts::wf_dcids); }
        broadcast use crate::api_spec::ld_run::group_ld_grew;

        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost s0 = *self;
        proof {
            self.lemma_tx_same(s0, now);
        }
        proof { crate::api_spec::path_heard::lemma_sent_none(s0.paths, now); }
        // PATH frames arrive only in 1-RTT.
        if !self.complete {
            return None;
        }
        match self.choose_path(Tracked(bud)) {
            None => None,
            Some((_, _, None)) => {
                assert(s0.tx_live(PacketKind::OneRtt) && s0.no_pn(PacketKind::OneRtt));
                // an open connection has sent no close
                proof { self.lc.lemma_close_owed(); }
                self.lc.close_silently();
                let ghost cs = *self;
                self.bury_streams();
                proof {
                    Connection::lemma_streams_conn(cs, *self);
                }
                proof {
                    self.lemma_tx_closed(s0, now);
                    assert(self.live(PacketKind::OneRtt) && self.sent(PacketKind::OneRtt) == s0.sent(PacketKind::OneRtt));
                    self.lemma_spent_ground(PacketKind::OneRtt);
                }
                None
            },
            Some((q, padded, Some(pn_len))) => Some(self.send_path_datagram(q, padded, pn_len, now, Ghost(o), Tracked(bud))),
        }
    }

    /// Test support (3d2 preflight M9): `sent(k)` jumps to packet number `next`, as if the numbers
    /// below it were used. `wf_pn` holds because `next` only grows.
    #[doc(hidden)]
    pub fn skip_pns_for_test(&mut self, k: PacketKind, next: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).sent(k).next_pn_spec() <= next <= pn_end(k),
            old(self).tx_live(k),
        ensures
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).sent(k).next_pn_spec() == next,
    {
        proof {
            reveal(parts::wf_pn);
            reveal(Connection::sent);
            assert(old(self).wf_pn());
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
        self.skip_rs(k, next);
        proof {
            Connection::lemma_skip_conn(*old(self), *self, k, next);
            reveal(Connection::sent);
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
    }

    /// `skip_pns_for_test`'s parts: `rs`'s store `k` moved to `next`, nothing else changed.
    pub(super) proof fn lemma_skip_conn(o: Connection, c: Connection, k: PacketKind, next: u64)
        requires
            o.wf(),
            o.sent(k).next_pn_spec() <= next <= pn_end(k),
            o.tx_live(k),
            c == (Connection { rs: c.rs, ..o }),
            ({
                let r = c.rs;
                &&& r.wf()
                &&& r.view() == o.rs.view()
                &&& r.others_same(o.rs, k)
                &&& r.store(k).next_pn_spec() == next
                &&& r.store(k).ents() == o.rs.store(k).ents()
                &&& r.store(k).largest_acked_spec() == o.rs.store(k).largest_acked_spec()
                &&& forall|j: PacketKind| #[trigger] r.pieces(j) == o.rs.pieces(j)
            }),
        ensures
            c.wf(),
            o.settled() ==> c.settled(),
    {
        reveal(parts::wf_pn);
        reveal(parts::wf_parts);
        reveal(parts::wf_pieces);
        reveal(rs_pend_of);
        reveal(Connection::sent);
        assert(o.wf_pn() && o.wf_pieces());
        assert(rs_pend_of(c.rs) == rs_pend_of(o.rs));
        // QC6CUT6-R7: `take_pn_at` keeps the view, so `wf_epoch`.
        Connection::lemma_epoch_view(o, c);
    }

    /// `skip_pns_for_test`'s store: `rs`'s store `k` moves to `next` (`take_pn_at`); nothing else changes.
    pub(super) fn skip_rs(&mut self, k: PacketKind, next: u64)
        requires
            old(self).rs.wf(),
            old(self).rs.store(k).next_pn_spec() <= next <= pn_end(k),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            *final(self) == (Connection { rs: final(self).rs, ..*old(self) }),
            ({
                let r = final(self).rs;
                &&& r.wf()
                &&& forall|j: PacketKind| #[trigger] numbered(r.ld().steps, j) == (numbered(old(self).rs.ld().steps, j) || sp(j) == sp(k) && old(self).rs.store(k).next_pn_spec() < next)
                &&& r.view() == old(self).rs.view()
                &&& sents(r.ld().steps) == sents(old(self).rs.ld().steps)
                &&& r.others_same(old(self).rs, k)
                &&& r.store(k).next_pn_spec() == next
                &&& r.store(k).ents() == old(self).rs.store(k).ents()
                &&& r.store(k).largest_acked_spec() == old(self).rs.store(k).largest_acked_spec()
                &&& forall|j: PacketKind| #[trigger] r.pieces(j) == old(self).rs.pieces(j)
                &&& r.clock() == old(self).rs.clock()
                &&& crate::api_spec::ld_run::ld_dry(old(self).rs.ld(), r.ld())
                &&& forall|i: int| 0 <= i < r.store(k).ents().len() ==> (#[trigger] r.store(k).ents()[i]).0
                    < old(self).rs.store(k).next_pn_spec()
            }),
    {
        broadcast use {crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

        proof { reveal(Connection::tx_frame); }
        proof {
            old(self).rs.lemma_wf();
            old(self).rs.store(k).lemma_wf();
        }
        let n0 = self.rs.next_pn_core(k);
        if n0 < next {
            self.rs.take_pn_at(k, next - 1);
            proof {
                self.rs.lemma_did_facts(old(self).rs, LdAct::Number { k, n: (next - 1) as u64 });
                lemma_crypt_ran(self.ctx_i, self.ctx_h, old(self).rs.ld(), self.rs.ld());
            }
        }
    }

    /// `poll_transmit_b`'s postcondition: from `o`, the free rounds and the level opened (`m`), the datagram (`n`), and for a
    /// poll that sent nothing the mark that the window was not the limit (`c`).
    #[verifier::spinoff_prover]
    proof fn lemma_polled(o: Connection, m: Connection, n: Connection, c: Connection, now: u64, r: Option<OutDatagram>)
        requires
            o.wf(),
            m.wf(),
            n.wf(),
            c.wf(),
            c.settled(),
            Connection::freed_frame(o, m),
            !(o.phase_spec() is Open) ==> m == o,
            Connection::streams_quiet(o, m),
            super::rec_room::rs_freed(o.rs, m.rs),
            Connection::poll_transmit_ensures(m, n, now, r),
            Connection::streams_tx(Connection::unpolled(m), n),
            Connection::tx_ended(m, n),
            Connection::close_tx(m, r),
            n.half_opened(o),
            c.half_opened(o),
            r is Some ==> c == n,
            r is None ==> Connection::marked(n, c),
            c.paths.ids() == o.paths.ids(),
            c.paths.retired_spec() == o.paths.retired_spec(),
        ensures
            Connection::poll_transmit_ensures(o, c, now, r),
            close_tx_ok(o.view_spec(), match r { Some(d) => Some(d@), None => None }),
            Connection::streams_tx(Connection::unpolled(o), c),
            conn_peer_step(o.view_spec(), c.view_spec()),
            conn_hist_sent(o.view_spec(), c.view_spec(), ISet::empty(), None, frame_set(c.polled())),
            conn_turn(o.view_spec(), c.view_spec()),
            frames_held(c.streams_view(), c.polled()),
            conn_credits_sent(o.view_spec(), c.view_spec()),
            conn_tx_ended(o.view_spec(), c.view_spec()),
            conn_chals_sent(o.view_spec(), match r { Some(d) => Some(d@), None => None }),
            conn_sent_held(o.view_spec(), match r { Some(d) => Some(d@), None => None }),
    {
        if r is None {
            Connection::lemma_unpolled_ended(m, n);
            Connection::lemma_marked_tx(m, n, c, now);
            Connection::lemma_unpolled_ended(m, c);
        }
        Connection::lemma_freed_tx(o, m, c, now, r);
        Connection::lemma_conn_tx(o, c);
        Connection::lemma_conn_tx_ended(o, c);
        Connection::lemma_close_tx_view(o, m, r);
        if r is Some {
            Connection::lemma_sent_held(o, c, r->Some_0@);
            o.lemma_chals_sent(r->Some_0@);
        }
    }

    /// The history's last state is where recovery is.
    proof fn lemma_now_state(&self)
        requires
            self.wf(),
        ensures
            self.rs.ld().now_state().v == self.rs.view(),
    {
        reveal(parts::wf_pn);
        self.rs.lemma_wf();
        self.rs.lemma_ld_state();
    }

    /// `lemma_polled`'s frame half: what a poll leaves of the view, and the window's mark.
    proof fn lemma_polled_frame(o: Connection, m: Connection, n: Connection, c: Connection, r: Option<OutDatagram>)
        requires
            Connection::freed_frame(o, m),
            Connection::tx_frame(Connection { now: n.now, polled: Ghost(Seq::empty()), ..m }, n),
            m.half_opened(o),
            m.tx_open() ==> n.tx_open(),
            m.phase_spec() is Open && m.flight_sent() ==> m.tx_open(),
            n.phase_spec() is Open ==> m.phase_spec() is Open,
            r is Some ==> c == n,
            r is None ==> Connection::marked(n, c),
            r is None && c.phase_spec() is Open ==> crate::api::recovery::rec_limited(c.rs.view(), path_slot(c.paths.active_spec())),
            r is None && c.phase_spec() is Open ==> crate::api_spec::conn_paths::others_limited(c.rs.view(), path_slot(c.paths.active_spec())),
            c.rs.ld().now_state().v == c.rs.view(),
        ensures
            crate::api_spec::conn_step::frame_poll_transmit(o.view_spec(), c.view_spec()),
            conn_paths_kept(o.view_spec(), c.view_spec()),
            conn_limited(c.view_spec(), match r { Some(d) => Some(d@), None => None }),
            c.paths.ids() == o.paths.ids(),
            c.paths.retired_spec() == o.paths.retired_spec(),
    {
        reveal(Connection::tx_frame);
    }

    /// A dry closing connection (`dry_quiet`) is left so by the steps around the run: they leave the numbers and the phase.
    proof fn lemma_poll_dry(o: Connection, m: Connection, n: Connection, c: Connection, r: Option<OutDatagram>)
        requires
            !(o.phase_spec() is Open) ==> m == o,
            Connection::dry_quiet(m, n, r),
            r is Some ==> c == n,
            r is None ==> Connection::marked(n, c),
        ensures
            Connection::dry_quiet(o, c, r),
    {
        if o.phase_spec() is Closing && o.pn_out() {
            assert forall|k: PacketKind| #![trigger c.tx_live(k)] #![trigger n.tx_live(k)] c.tx_live(k) == n.tx_live(k) && c.sent(k) == n.sent(k) by {}
            Connection::lemma_pn_out_same(n, c);
        }
    }

    /// `poll_transmit_b`'s postcondition from what its three calls state.
    #[verifier::spinoff_prover]
    proof fn lemma_poll_done(o: Connection, m: Connection, n: Connection, c: Connection, now: u64, r: Option<OutDatagram>)
        requires
            o.wf(),
            m.wf(),
            n.wf(),
            c.wf(),
            c.settled(),
            Connection::freed_frame(o, m),
            !(o.phase_spec() is Open) ==> m == o,
            Connection::streams_quiet(o, m),
            super::rec_room::rs_freed(o.rs, m.rs),
            m.phase_spec() is Open && m.flight_sent() ==> m.tx_open(),
            m.half_opened(o),
            Connection::tx_frame(Connection { now: n.now, polled: Ghost(Seq::empty()), ..m }, n),
            Connection::poll_transmit_ensures(m, n, now, r),
            Connection::close_tx(m, r),
            Connection::streams_tx(Connection::unpolled(m), n),
            Connection::tx_ended(m, n),
            m.tx_open() ==> n.tx_open(),
            n.phase_spec() is Open ==> m.phase_spec() is Open,
            r is Some ==> c == n,
            r is None ==> Connection::marked(n, c),
            r is None && c.phase_spec() is Open ==> crate::api::recovery::rec_limited(c.rs.view(), path_slot(c.paths.active_spec())),
            r is None && c.phase_spec() is Open ==> crate::api_spec::conn_paths::others_limited(c.rs.view(), path_slot(c.paths.active_spec())),
            n.local_cids.sent_spec() == m.local_cids.sent_spec() + match r {
                Some(d) => ids_of(sent_frames(d@.packets)),
                None => Seq::empty(),
            },
            n.phase_spec() is Open ==> dues_sent(m.dues(), n.dues(), match r { Some(d) => Some(d@), None => None }),
        ensures
            conn_ids_sent(o.view_spec(), c.view_spec(), match r { Some(d) => Some(d@), None => None }),
            Connection::poll_transmit_ensures(o, c, now, r),
            close_tx_ok(o.view_spec(), match r { Some(d) => Some(d@), None => None }),
            Connection::streams_tx(Connection::unpolled(o), c),
            conn_peer_step(o.view_spec(), c.view_spec()),
            conn_hist_sent(o.view_spec(), c.view_spec(), ISet::empty(), None, frame_set(c.polled())),
            conn_turn(o.view_spec(), c.view_spec()),
            frames_held(c.streams_view(), c.polled()),
            conn_credits_sent(o.view_spec(), c.view_spec()),
            conn_tx_ended(o.view_spec(), c.view_spec()),
            conn_chals_sent(o.view_spec(), match r { Some(d) => Some(d@), None => None }),
            crate::api_spec::conn_step::frame_poll_transmit(o.view_spec(), c.view_spec()),
            conn_paths_kept(o.view_spec(), c.view_spec()),
            conn_sent_held(o.view_spec(), match r { Some(d) => Some(d@), None => None }),
            conn_limited(c.view_spec(), match r { Some(d) => Some(d@), None => None }),
    {
        c.lemma_now_state();
        Connection::lemma_polled_frame(o, m, n, c, r);
        Connection::lemma_polled(o, m, n, c, now, r);
        assert(conn_ids_sent(o.view_spec(), c.view_spec(), match r { Some(d) => Some(d@), None => None })) by {
            reveal(Connection::tx_frame);
            crate::cid::lemma_stay_same(o.local_cids, c.local_cids);
            if c.phase_spec() is Open {
                lemma_dues_polled(o.dues(), m.dues(), n.dues(), c.dues(), match r { Some(d) => Some(d@), None => None });
            }
        }
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    /// `poll_transmit_b` up to marking the ID its datagram went under (split from it for the rlimit).
    #[verifier::spinoff_prover]
    fn poll_marked(&mut self, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_tx(),
        ensures
            // One packet a space at most: what its seal asks for (`mem_ask::m_seal`) has a constant bound.
            r matches Some(d) ==> d@.packets.len() <= 3,
            sized() ==> final(bud).asked() <= old(bud).asked() + m_c_transmit(),
            // RFC 9000 §19.16: the connection IDs a client may retire are those sent.
            conn_ids_sent(old(self).view_spec(), final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            Self::poll_transmit_ensures(*old(self), *final(self), now, r),
            // Rule 6 (RFC 9000 §10.2.3): a closing connection's datagram carries its close.
            close_tx_ok(old(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            old(bud).n() - final(bud).n() <= c_tx(),
            // At most one packet a number space.
            Connection::streams_tx(Connection::unpolled(*old(self)), *final(self)),
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            // The frames the streams gave (`polled_placed` puts them in the datagram) are what moved their most sent.
            conn_hist_sent(old(self).view_spec(), final(self).view_spec(), ISet::empty(), None, frame_set(final(self).polled())),
            conn_turn(old(self).view_spec(), final(self).view_spec()),
            frames_held(final(self).streams_view(), final(self).polled()),
            // T4: the limits enforced on the peer are the ones the stream frames sent advertise.
            conn_credits_sent(old(self).view_spec(), final(self).view_spec()),
            Connection::dry_quiet(*old(self), *final(self), r),
            conn_tx_ended(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2).
            crate::api_spec::conn_step::frame_poll_transmit(old(self).view_spec(), final(self).view_spec()),
            conn_ld_sent(old(self).view_spec(), final(self).view_spec(), r is None),
            // RFC 9000 §13.3: a HANDSHAKE_DONE that counts as sent is in a packet in flight, or acknowledged.
            held(old(self).view_spec()) ==> held(final(self).view_spec()),
            // RFC 9000 §12.3: one that sent nothing leaves an open connection a number, and an ended one as out of them as it was.
            r is None && final(self).phase_spec() is Open ==> !final(self).pn_out(),
            r is None && !(old(self).phase_spec() is Open) ==> final(self).pn_out() == old(self).pn_out(),
            // A poll that sent nothing leaves the active path.
            r is None ==> final(self).view_spec().paths.paths.active_spec() == old(self).view_spec().paths.paths.active_spec(),
            // A poll that sent nothing fills no table.
            r is None && final(self).view_spec().v_phase_spec() is Open ==> old(self).view_spec().v_phase_spec() is Open
                && (view_full(final(self).view_spec()) ==> view_full(old(self).view_spec()) && (crate::conn::done_owed(final(self).view_spec())
                ==> crate::conn::done_owed(old(self).view_spec()))),
            // ... and no STREAM frame begins with what the client is known to have.
            held(old(self).view_spec()) ==> poll_anew(final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            crate::api_spec::ld_sent::conn_sent_counted(old(self).view_spec(), final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // RFC 9000 §8, §9: what the send did to the paths.
            crate::api_spec::conn_paths::conn_paths_sent(old(self).view_spec(), final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // N7 (COORD-R3): the paths kept, and a datagram only on one of them.
            conn_paths_kept(old(self).view_spec(), final(self).view_spec()),
            conn_chals_sent(old(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // RFC 9001 §4.9: a send neither ends the handshake nor processes a packet.
            crate::api_spec::crypto_log::hs_same(old(self).view_spec(), final(self).view_spec()),
            conn_sent_held(old(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // RFC 9002 §7.8: nothing more to send, so the window's use is known.
            conn_limited(final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // RFC 9000 §10.3.1: the reset token of the ID it went under counts from now on.
            r is None ==> sent_marked(final(self).view_spec(), None),
            // A send gives up a packet only when nothing waits, and takes it in at once: it leaves recovery's queue empty.
            !super::rec_view::v_has_records(old(self).view_spec()) ==> !super::rec_view::v_has_records(final(self).view_spec()),
            // What `mark_went` takes.
            final(self).wf(),
            final(self).settled(),
            r matches Some(d) ==> d@.packets.len() > 0,
            r matches Some(d) ==> final(self).out_log().len() > 0 && final(self).out_log().last() == d@,
            r matches Some(d) ==> old(bud).n() - final(bud).n() + crate::cid::c_pc_walk() <= c_tx(),
    {
        hide(Connection::streams_tx);  // `lemma_streams_first` says it (rlimit)
        broadcast use {crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

        self.poll_ready(Tracked(bud));
        let ghost m = *self;
        let r = self.poll_run(now, Tracked(bud));
        let ghost n = *self;
        if r.is_none() {
            self.mark_limited_b(Tracked(bud));
        }
        proof {
            assert(old(self).rs.wf() && m.rs.wf() && n.rs.wf()) by { reveal(parts::wf_pn); }
            Connection::lemma_streams_first(m, n, r);
            Connection::lemma_poll_ld(*old(self), m, n, *self, r);
            Connection::lemma_poll_done(*old(self), m, n, *self, now, r);
            Connection::lemma_poll_counted(*old(self), m, n, *self);
            // The wait of each challenge sent is by what `old(self)` had: the steps around the run leave the paths and the round trips.
            assert(match &r { Some(d) => old(self).paths.has(d@.path), None => true });
            Connection::lemma_timed_kept(*old(self), m, n, *self, match &r { Some(d) => Some(d@), None => None });
        }
        proof {
            Connection::lemma_poll_dry(*old(self), m, n, *self, r);
            super::bridge::lemma_bridge_phase_spec();
            if r is None {
                Connection::lemma_active_kept(m, n, *self);
                if self.phase_spec() is Open && old(self).pn_out() {
                    Connection::lemma_freed_numbers(*old(self), m);
                }
                if n.tx_pns_same(m) {
                    Connection::lemma_unsent_numbers(m, n, *self);
                }
            }
            if r is None && self.phase_spec() is Open {
                Connection::lemma_unsent_full(*old(self), m, n, *self, n.now);
            }
        }
        proof { crate::api::cost::lemma_rec_cost_values(); }
        r
    }

    /// `poll_transmit` on the budget (the transmit budget, FD-7 lane conn): an Initial and a Handshake CRYPTO chunk and
    /// a 1-RTT stream poll at most (`c_tx()`).
    #[verifier::spinoff_prover]
    pub fn poll_transmit_b(&mut self, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_tx(),
        ensures
            // One packet a space at most: what its seal asks for (`mem_ask::m_seal`) has a constant bound.
            r matches Some(d) ==> d@.packets.len() <= 3,
            sized() ==> final(bud).asked() <= old(bud).asked() + m_c_transmit(),
            // RFC 9000 §19.16: the connection IDs a client may retire are those sent.
            conn_ids_sent(old(self).view_spec(), final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            Self::poll_transmit_ensures(*old(self), *final(self), now, r),
            // Rule 6 (RFC 9000 §10.2.3): a closing connection's datagram carries its close.
            close_tx_ok(old(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            old(bud).n() - final(bud).n() <= c_tx(),
            // At most one packet a number space.
            Connection::streams_tx(Connection::unpolled(*old(self)), *final(self)),
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            // The frames the streams gave (`polled_placed` puts them in the datagram) are what moved their most sent.
            conn_hist_sent(old(self).view_spec(), final(self).view_spec(), ISet::empty(), None, frame_set(final(self).polled())),
            conn_turn(old(self).view_spec(), final(self).view_spec()),
            frames_held(final(self).streams_view(), final(self).polled()),
            // T4: the limits enforced on the peer are the ones the stream frames sent advertise.
            conn_credits_sent(old(self).view_spec(), final(self).view_spec()),
            Connection::dry_quiet(*old(self), *final(self), r),
            conn_tx_ended(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2).
            crate::api_spec::conn_step::frame_poll_transmit(old(self).view_spec(), final(self).view_spec()),
            conn_ld_sent(old(self).view_spec(), final(self).view_spec(), r is None),
            // RFC 9000 §13.3: a HANDSHAKE_DONE that counts as sent is in a packet in flight, or acknowledged.
            held(old(self).view_spec()) ==> held(final(self).view_spec()),
            // RFC 9000 §12.3: one that sent nothing leaves an open connection a number, and an ended one as out of them as it was.
            r is None && final(self).phase_spec() is Open ==> !final(self).pn_out(),
            r is None && !(old(self).phase_spec() is Open) ==> final(self).pn_out() == old(self).pn_out(),
            // A poll that sent nothing leaves the active path.
            r is None ==> final(self).view_spec().paths.paths.active_spec() == old(self).view_spec().paths.paths.active_spec(),
            // A poll that sent nothing fills no table.
            r is None && final(self).view_spec().v_phase_spec() is Open ==> old(self).view_spec().v_phase_spec() is Open
                && (view_full(final(self).view_spec()) ==> view_full(old(self).view_spec()) && (crate::conn::done_owed(final(self).view_spec())
                ==> crate::conn::done_owed(old(self).view_spec()))),
            // ... and no STREAM frame begins with what the client is known to have.
            held(old(self).view_spec()) ==> poll_anew(final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            crate::api_spec::ld_sent::conn_sent_counted(old(self).view_spec(), final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // RFC 9000 §8, §9: what the send did to the paths.
            crate::api_spec::conn_paths::conn_paths_sent(old(self).view_spec(), final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // N7 (COORD-R3): the paths kept, and a datagram only on one of them.
            conn_paths_kept(old(self).view_spec(), final(self).view_spec()),
            conn_chals_sent(old(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // RFC 9001 §4.9: a send neither ends the handshake nor processes a packet.
            crate::api_spec::crypto_log::hs_same(old(self).view_spec(), final(self).view_spec()),
            conn_sent_held(old(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // RFC 9002 §7.8: nothing more to send, so the window's use is known.
            conn_limited(final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // RFC 9000 §10.3.1: the reset token of the ID it went under counts from now on.
            sent_marked(final(self).view_spec(), match r { Some(d) => Some(d@), None => None }),
            // A send gives up a packet only when nothing waits, and takes it in at once: it leaves recovery's queue empty.
            !super::rec_view::v_has_records(old(self).view_spec()) ==> !super::rec_view::v_has_records(final(self).view_spec()),
    {
        let r = self.poll_marked(now, Tracked(bud));
        if let Some(d) = &r {
            proof { crate::api::cost::lemma_rec_cost_values(); }
            let ghost c = *self;
            self.mark_went(d, Tracked(bud));
            proof {
                Connection::lemma_went_done(*old(self), c, *self, now, *d);
                Connection::lemma_went_held(c, *self, d@.packets[0].dcid, d@.path);
                Connection::lemma_went_counted(*old(self), c, *self);
            }
        }
        r
    }

    /// Nothing waits in recovery's queue after a send, if nothing did before it: the rounds give up a packet only then and
    /// take it in at once, and the datagram's packets touch no queue.
    #[verifier::spinoff_prover]
    proof fn lemma_poll_counted(o: Connection, m: Connection, n: Connection, f: Connection)
        requires
            o.rs.wf(),
            m.rs.wf(),
            n.rs.wf(),
            !crate::api::recovery::rec_has_backlog(o.rs.view()) ==> !crate::api::recovery::rec_has_backlog(m.rs.view()),
            Connection::tx_frame(Connection { now: n.now, polled: Ghost(Seq::empty()), ..m }, n),
            f.rs.view().backlog == n.rs.view().backlog,
            f.rs.view().teardown == n.rs.view().teardown,
        ensures
            !super::rec_view::v_has_records(o.view_spec()) ==> !super::rec_view::v_has_records(f.view_spec()),
    {
        reveal(Connection::tx_frame);
        m.rs.lemma_wf();
        n.rs.lemma_wf();
        crate::api_spec::ld_run::lemma_dry_backlog(m.rs.ld(), n.rs.ld());
    }

    proof fn lemma_went_counted(o: Connection, a: Connection, b: Connection)
        requires
            a.rs == b.rs,
            !super::rec_view::v_has_records(o.view_spec()) ==> !super::rec_view::v_has_records(a.view_spec()),
        ensures
            !super::rec_view::v_has_records(o.view_spec()) ==> !super::rec_view::v_has_records(b.view_spec()),
    {
    }

    /// `asks_timed` of the run is that of the poll around it.
    #[verifier::spinoff_prover]
    proof fn lemma_timed_kept(o: Connection, m: Connection, n: Connection, c: Connection, r: Option<SpecOutDatagram>)
        requires
            Connection::freed_frame(o, m),
            super::rec_room::rs_freed(o.rs, m.rs),
            r is Some ==> c == n,
            Connection::asks_timed(m, n, r),
            o.wf(),
            r matches Some(d) ==> o.paths.has(d.path),
        ensures
            Connection::asks_timed(o, c, r),
            r matches Some(d) ==> crate::api_spec::path_heard::asked_pto(o.paths, c.paths, d.path, crate::api_spec::conn_paths::conn_chal_pto(o.view_spec(), d.path)),
    {
        if let Some(d) = r {
            super::bridge::lemma_bridge_peer_mad_spec();
            assert(o.paths == m.paths);
            assert(o.wf_pn() && o.wf_parts()) by {
                reveal(parts::wf_pn);
                reveal(parts::wf_parts);
            }
            assert(o.rs.wf()) by {
                reveal(parts::wf_pn);
            }
            assert(o.paths.wf()) by {
                reveal(parts::wf_parts);
            }
            o.rs.lemma_wf();
            o.paths.lemma_wf();
            // The round trips of the current path's slot and `d.path`'s are kept.
            assert forall|q: PathId| o.paths.has(q) implies #[trigger] o.rs.view().rtt.contains_key(path_slot(q)) && m.rs.view().rtt.contains_key(path_slot(q))
                && m.rs.view().rtt[path_slot(q)].smoothed == o.rs.view().rtt[path_slot(q)].smoothed
                && m.rs.view().rtt[path_slot(q)].var == o.rs.view().rtt[path_slot(q)].var by {
                let i = o.paths.ids().index_of(q);
                assert(crate::api_spec::evict::slots(o.paths.ids())[i] == path_slot(q));
                reveal(parts::wf_pn);
                assert(o.wf_pn());
                assert(o.paths.ids().contains(q));
                assert(crate::api_spec::evict::slots(o.paths.ids()).contains(path_slot(q)));
                assert(o.rs.view().cc.contains_key(path_slot(q)));
            }
            assert(o.peer_mad_spec() == m.peer_mad_spec());
            assert(o.paths.has(o.paths.active_spec()));
            assert(o.rs.view().rtt.contains_key(path_slot(d.path)));
            assert(o.rs.view().rtt.contains_key(path_slot(o.paths.active_spec())));
            assert(o.chal_pto_spec(d.path) == m.chal_pto_spec(d.path));
            assert(o.chal_pto_spec(d.path) == crate::api_spec::conn_paths::conn_chal_pto(o.view_spec(), d.path));
        }
    }

    /// `poll_transmit_b` up to its datagram: the send-only level opened once our flight is out, and record slots freed.
    fn poll_ready(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_free(),
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + 0x3F00,
            final(self).wf(),
            final(self).settled(),
            Connection::freed_frame(*old(self), *final(self)),
            !(old(self).phase_spec() is Open) ==> *final(self) == *old(self),
            Connection::streams_quiet(*old(self), *final(self)),
            super::rec_room::rs_freed(old(self).rs, final(self).rs),
            !final(self).room_short(),
            !old(self).room_short() ==> final(self).rs == old(self).rs,
            old(self).probe_due() ==> final(self).probe_due(),
            final(self).phase_spec() is Open && final(self).flight_sent() ==> final(self).tx_open(),
            final(self).half_opened(*old(self)),
            !crate::api::recovery::rec_has_backlog(old(self).rs.view()) ==> !crate::api::recovery::rec_has_backlog(final(self).rs.view()),
            final(self).rs.view().records_total >= MAX_RECORDS ==> final(self).rs == old(self).rs && (final(self).hs_done is Pending
                ==> old(self).hs_done is Pending) && final(self).complete == old(self).complete,
            old(bud).n() - final(bud).n() <= c_free(),
    {
        proof {
            if sized() {
                lemma_sized();
            }
        }
        let ghost s0 = *self;
        self.open_half_rtt();
        let ghost e = *self;
        proof { Connection::lemma_half_due(s0, e); }
        // QC6CUT5-R4: a probe owed has its record slots before the datagram is built.
        self.free_room_b(Tracked(bud));
        let ghost f = *self;
        // The free rounds report losses to the flight's CRYPTO stream, so the level is looked at once more.
        self.open_half_rtt();
        proof {
            Connection::lemma_half_due(f, *self);
            Connection::lemma_half_freed(*old(self), e, f, *self);
        }
    }

    /// What a poll says of the levels and of HANDSHAKE_DONE, read off its frame.
    proof fn lemma_run_levels(o: Connection, c: Connection, r: Option<OutDatagram>)
        requires
            Connection::tx_frame(Connection { now: c.now, polled: Ghost(Seq::empty()), ..o }, c),
            c.polled().len() > 0 ==> r is Some,
            r matches Some(d) ==> polled_placed(c.polled(), d@),
            o.phase_spec() is Open && o.flight_sent() ==> o.tx_open(),
        ensures
            o.tx_open() ==> c.tx_open(),
            c.half_opened(o),
            r matches Some(d) ==> done_sent(o.done_state(), c.done_state(), d@),
            r is None ==> done_kept(o.done_state(), c.done_state()),
            r matches Some(d) ==> done_polled(o.rs_view(), o.done_state(), c.done_state(), d@),
            r is None ==> done_moved(o.rs_view(), o.done_state(), c.done_state()),
            rets_acked(o.rs_view(), o.peer_cids, c.peer_cids),
    {
        reveal(Connection::tx_frame);
        lemma_rets_acked_same(o.rs_view(), o.peer_cids, c.peer_cids);
    }

    /// `poll_transmit_body_b`, its ensures under their name, from what `poll_ready` leaves.
    #[verifier::spinoff_prover]
    fn poll_run(&mut self, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            old(self).wf(),
            old(self).settled(),
            !old(self).room_short(),
            old(self).phase_spec() is Open && old(self).flight_sent() ==> old(self).tx_open(),
            old(bud).n() >= c_tx_one(),
        ensures
            Connection::dry_quiet(*old(self), *final(self), r),
            // RFC 9000 §12.3: a connection that stays open had a number left.
            final(self).phase_spec() is Open ==> !old(self).pn_out(),
            r matches Some(d) ==> d@.packets.len() <= 3,
            sized() ==> final(bud).asked() <= old(bud).asked() + 0x1_F000,
            final(self).wf(),
            final(self).settled(),
            Connection::tx_frame(Connection { now: final(self).now, polled: Ghost(Seq::empty()), ..*old(self) }, *final(self)),
            final(self).now == clamped(now, old(self).now),
            Connection::poll_transmit_ensures(*old(self), *final(self), now, r),
            Connection::close_tx(*old(self), r),
            // RFC 9002 §6.2.4: a probe that is to go goes.
            old(self).probe_due() ==> r is Some,
            Connection::streams_tx(Connection::unpolled(*old(self)), *final(self)),
            Connection::tx_ended(*old(self), *final(self)),
            old(self).tx_open() ==> final(self).tx_open(),
            final(self).phase_spec() is Open ==> old(self).phase_spec() is Open,
            crate::api_spec::path_heard::paths_sent(old(self).paths, final(self).paths, match r { Some(d) => Some(d@), None => None }, final(self).now),
            Connection::asks_timed(*old(self), *final(self), match r { Some(d) => Some(d@), None => None }),
            Connection::sent_counted(*old(self), *final(self), r),
            // RFC 9000 §19.16: the NEW_CONNECTION_IDs sent grow by the datagram's.
            final(self).local_cids.sent_spec() == old(self).local_cids.sent_spec() + match r {
                Some(d) => ids_of(sent_frames(d@.packets)),
                None => Seq::empty(),
            },
            final(self).phase_spec() is Open ==> dues_sent(old(self).dues(), final(self).dues(), match r { Some(d) => Some(d@), None => None }),
            old(bud).n() - final(bud).n() <= c_tx_one(),
    {
        proof { lemma_dues_none(self.dues()); }
        let r = self.poll_transmit_body_b(now, Tracked(bud));
        proof {
            Connection::lemma_unpolled_ended(*old(self), *self);
            Connection::lemma_run_levels(*old(self), *self, r);
        }
        r
    }

    #[verifier::spinoff_prover]
    pub(super) fn add_space_packet_b(
        &mut self,
        k: PacketKind,
        budget: usize,
        can_pad: bool,
        now: u64,
        d: &mut OutDatagram,
        pad: &mut bool,
        n: &mut u64,
        Ghost(o): Ghost<Connection>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            o.wf(),
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            polled_placed(old(self).polled@, old(d)@),
            old(self).tx_live(k) ==> old(self).sent(k).next_pn_spec() < pn_end(k),
            now == old(self).now,
            old(self).built_ok(o, old(d)@.packets),
            old(d)@.packets.len() <= 2,
            out_datagram_sized(old(d)@),
            budget <= MAX_DATAGRAM,
            out_datagram_len(old(d)@) <= budget,
            *old(pad) == has_eliciting_initial(old(d)@.packets),
            *old(pad) ==> can_pad,
            old(bud).n() >= c_tx_col(k),
            // Ruling P6F3-R1: an Initial is built first, into a datagram of the full 1200.
            k is Initial ==> old(d)@.packets.len() == 0,
            // COORD-CT121: the packets so far wait for their records, `n` of them.
            old(self).unrec(old(d)@.packets),
            kinds_to(old(d)@.packets, crate::api::recovery::sp(k)),
            *old(n) == n_elic(old(d)@.packets),
            init_first(old(d)@.packets),
            k is Initial && can_pad ==> budget >= MIN_INITIAL_DATAGRAM,
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + m_packet(k),
            Connection::tx_frame(*old(self), *final(self)),
            ids_out(old(self).local_cids.sent_spec(), sent_frames(old(d)@.packets), final(self).local_cids.sent_spec(), sent_frames(final(d)@.packets)),
            final(self).phase_spec() is Open ==> dues_out(old(self).dues(), sent_frames(old(d)@.packets), final(self).dues(), sent_frames(final(d)@.packets)),
            !(k is OneRtt) ==> final(self).local_cids.sent_spec() == old(self).local_cids.sent_spec(),
            !(final(self).phase_spec() is Open) ==> final(self).local_cids.sent_spec() == old(self).local_cids.sent_spec(),
            final(self).wf(),
            final(self).unrec(final(d)@.packets),
            kinds_to(final(d)@.packets, crate::api::recovery::sp(k) + 1),
            *final(n) == n_elic(final(d)@.packets),
            // A packet that elicits nothing is an owed ACK.
            *final(n) >= *old(n),
            final(d)@.packets.len() > old(d)@.packets.len() && *final(n) == *old(n) ==> final(self).acks_due() < old(self).acks_due(),
            final(d)@.packets.len() <= old(d)@.packets.len() + 1,
            final(self).rs_view() == old(self).rs_view(),
            sents(final(self).rs.ld().steps) == sents(old(self).rs.ld().steps),
            final(self).rs.clock() == old(self).rs.clock(),
            final(self).paths == old(self).paths,
            !(final(self).phase_spec() is Open) ==> final(self).phase_spec() is Closed && old(self).tx_live(k) && old(self).no_pn(k),
            final(self).out_log() == old(self).out_log(),
            !(k is OneRtt) ==> final(self).polled@.len() == 0,
            !(final(self).phase_spec() is Open) ==> final(self).polled@.len() == 0,
            final(d)@.path == old(d)@.path,
            final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).now == old(self).now,
            final(self).tx_timers(*old(self), now),
            final(self).phase_spec() is Open && old(d)@.packets.len() == 0 && final(d)@.packets.len() == 0
                && budget == old(self).left_for_ack() ==> later(final(self).ack_term(k), now),
            // QC6CUT5-R1: an empty datagram at the active path's budget leaves no ready probe of `k`.
            final(self).phase_spec() is Open && old(d)@.packets.len() == 0 && final(d)@.packets.len() == 0
                && budget == old(self).left_for_ack() && (k is Initial ==> can_pad) ==> !old(self).probe_ready(k),
            // ruling POLLC-R1: an empty datagram at the active path's budget leaves no owed stream frame that fits.
            final(self).phase_spec() is Open && k is OneRtt && old(d)@.packets.len() == 0 && final(d)@.packets.len() == 0
                && budget == old(self).left_for_ack() && old(self).stream_fits() ==> final(self).owed_clear(),
            // An empty datagram at the active path's budget leaves no CRYPTO byte due that fits (`crypto_out`).
            final(self).phase_spec() is Open && final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).ctxs_same(*old(self)),
            final(self).phase_spec() is Open && old(d)@.packets.len() == 0 && final(d)@.packets.len() == 0
                && budget == old(self).left_for_ack() && (k is Initial ==> can_pad) && old(self).crypto_fits(k) ==> !final(self).crypto_due(k),
            final(self).phase_spec() is Open && final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).tx_kept(*old(self)),
            final(self).phase_spec() is Open ==> final(d)@.packets.len() >= old(d)@.packets.len(),
            final(self).phase_spec() is Open ==> {
                &&& final(self).built_ok(o, final(d)@.packets)
                &&& final(d)@.packets.len() <= old(d)@.packets.len() + 1
                &&& out_datagram_sized(final(d)@)
                &&& out_datagram_len(final(d)@) <= budget
                &&& *final(pad) == has_eliciting_initial(final(d)@.packets)
                &&& *final(pad) ==> can_pad
                &&& init_first(final(d)@.packets)
                &&& polled_placed(final(self).polled@, final(d)@)
                &&& forall|j: PacketKind| j != k ==> #[trigger] final(self).sent(j).next_pn_spec()
                    == old(self).sent(j).next_pn_spec()
            },
            old(bud).n() - final(bud).n() <= c_tx_col(k),
            Connection::streams_tx(*old(self), *final(self)),
    {
        broadcast use crate::api_spec::ld_run::group_ld_grew;
        proof { reveal(ids_stepped); reveal(Connection::space_done); reveal(Connection::none_left); }
        // The streams' relation passes through unopened (rlimit).
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_parts); }
        let ghost s = d@.packets;
        proof {
            assert(polled_placed(self.polled@, d@));
            self.lemma_tx_same(*old(self), now);
            assert(self.tx_kept(*old(self)));
        }
        // A 1-RTT packet before the handshake completes goes alone (P6).
        if !self.is_tx_live(k) || (matches!(k, PacketKind::OneRtt) && !self.complete && d.packets.len() > 0) {
            proof {
                Connection::lemma_stx_cut(*old(self), *self);
                lemma_ids_out_refl(self.local_cids.sent_spec(), sent_frames(d@.packets));
                lemma_dues_more(self.dues(), sent_frames(d@.packets), self.dues(), sent_frames(d@.packets));
            }
            return;
        }
        // No packet without keys to seal it (RFC 9001 §4): nothing waits at the Handshake level before TLS gives its keys.
        if matches!(k, PacketKind::Handshake) && !self.is_hs_keyed() {
            proof {
                Connection::lemma_stx_cut(*old(self), *self);
                lemma_ids_out_refl(self.local_cids.sent_spec(), sent_frames(d@.packets));
                lemma_dues_more(self.dues(), sent_frames(d@.packets), self.dues(), sent_frames(d@.packets));
                self.lemma_unkeyed_idle();
            }
            return;
        }
        proof { reveal(Connection::tx_keyed); }
        proof { Budget::ask(bud, measure()); }
        let left = budget - datagram_len(d);
        let room = match self.room_for(k, left) {
            Some(r) => r,
            None => {
                proof {
                    Connection::lemma_stx_cut(*old(self), *self);
                    lemma_ids_out_refl(self.local_cids.sent_spec(), sent_frames(d@.packets));
                    lemma_dues_more(self.dues(), sent_frames(d@.packets), self.dues(), sent_frames(d@.packets));
                    if s.len() == 0 {
                        assert(out_datagram_len(d@) == 0);
                    }
                }
                return;
            },
        };
        proof {
            if k is Initial {
                assert(out_datagram_len(d@) == 0);
            }
        }
        self.add_built_b(k, budget, left, room, can_pad, now, d, pad, n, Ghost(o), Tracked(bud));
    }

    /// Ruling P6F3-R1: a full 1200 bytes leave an Initial room for its Length padding.
    proof fn lemma_init_room(&self, k: PacketKind, left: nat, room: nat)
        requires
            self.room_spec(k, left) == Some(room),
            left >= MIN_INITIAL_DATAGRAM,
        ensures
            room + self.header_bytes_spec(k) + 1 + AEAD_TAG_LEN + 3 >= 114,
    {
    }

    /// The datagram `d` once space `k` had its turn, `n` of its packets ack-eliciting and `pad` if it needs padding: what
    /// the next space and the sender need of it.
    #[verifier::opaque]
    spec fn space_done(&self, o: Connection, d: SpecOutDatagram, k: PacketKind, budget: usize, pad: bool, can_pad: bool, n: int) -> bool {
        &&& self.unrec(d.packets)
        &&& kinds_to(d.packets, sp(k) + 1)
        &&& n == n_elic(d.packets)
        &&& polled_placed(self.polled@, d)
        &&& self.phase_spec() is Open ==> {
            &&& self.built_ok(o, d.packets)
            &&& out_datagram_sized(d)
            &&& out_datagram_len(d) <= budget
            &&& pad == has_eliciting_initial(d.packets)
            &&& pad ==> can_pad
            &&& init_first(d.packets)
        }
    }

    /// Space `k` had its turn from `c` and the datagram `d` is still empty, at the active path's budget: no ACK of `k` is due,
    /// no probe of it is ready, and no stream frame or CRYPTO byte that fits is owed.
    #[verifier::opaque]
    spec fn none_left(&self, c: Connection, d: SpecOutDatagram, k: PacketKind, budget: usize, can_pad: bool, now: u64) -> bool {
        self.phase_spec() is Open && d.packets.len() == 0 && budget == c.left_for_ack() ==> {
            &&& later(self.ack_term(k), now)
            &&& (k is Initial ==> can_pad) ==> !c.probe_ready(k)
            &&& k is OneRtt && c.stream_fits() ==> self.owed_clear()
            &&& (k is Initial ==> can_pad) && c.crypto_fits(k) ==> !self.crypto_due(k)
        }
    }

    /// `lemma_added`'s connection: `self` is `o` with the packets of `d` built, `v` among them.
    #[verifier::spinoff_prover]
    proof fn lemma_added_built(
        &self,
        c: Connection,
        o: Connection,
        d0: SpecOutDatagram,
        v: SpecOutPacket,
        d: SpecOutDatagram,
        k: PacketKind,
        left: usize,
        room: usize,
        can_pad: bool,
        budget: usize,
        pad0: bool,
        pad1: bool,
        eliciting: bool,
        n: int,
        now: u64,
    )
        requires
            // Before the packet: `c`, with `d0` built.
            c.wf(),
            c.polled@.len() == 0,
            polled_placed(c.polled@, d0),
            c.phase_spec() is Open,
            c.tx_live(k),
            c.tx_keyed(k),
            k is OneRtt ==> c.complete || d0.packets.len() == 0,
            c.built_ok(o, d0.packets),
            c.unrec(d0.packets),
            kinds_to(d0.packets, sp(k)),
            init_first(d0.packets),
            k is Initial ==> d0.packets.len() == 0,
            d0.packets.len() <= 2,
            out_datagram_sized(d0),
            pad0 == has_eliciting_initial(d0.packets),
            forall|n: nat| #[trigger] min_pn_len(c.sent(k).next_pn_spec(), c.sent(k).largest_acked_spec(), n)
                ==> room + c.header_bytes_spec(k) + n + AEAD_TAG_LEN + 3 <= left,
            left as int == budget - out_datagram_len(d0),
            budget <= MAX_DATAGRAM,
            // What `build_space_packet_b` gave.
            Connection::packet_added(c, *self, k, room as nat, can_pad, n_elic(d0.packets), v, eliciting),
            writes_kept(c.streams, self.streams),
            self.out_log() == c.out_log(),
            // The datagram and the flag after the push.
            d.packets == and_one(d0.packets, v),
            pad1 == (pad0 || (k is Initial && eliciting)),
            forall|i: int, j: int|
                0 <= i < d0.packets.len() && 0 <= j < d0.packets[i].frames.len() ==> !tx_data(#[trigger] d0.packets[i].frames[j]),
            pad0 ==> can_pad,
            n == n_elic(d0.packets) + if eliciting { 1int } else { 0 },
            // `lemma_added_dgram`'s.
            packets_len(d.packets) <= MAX_DATAGRAM,
        ensures
            self.built_ok(o, d.packets),
            self.unrec(d.packets),
    {
        reveal(Connection::packet_added);
        let s = d0.packets;
        assert(!c.pend@.stranding) by { reveal(Connection::unrec); }
        self.lemma_built_push(c, o, s, v);
        assert(d.packets.drop_last() =~= s);
        assert(eliciting == elic(v));
        assert forall|m: int| 0 <= m < s.len() implies plain_frames((#[trigger] s[m]).frames) by {
            assert(m < s.len() - 1 || m == s.len() - 1);
        }
        self.lemma_built_unrec_push(c, s, v, k);
    }

    /// `lemma_added`'s part on the datagram alone (split from it: out of rlimit on one of five seeds, 1.7M on the others).
    #[verifier::spinoff_prover]
    proof fn lemma_added_dgram(
        &self,
        c: Connection,
        d0: SpecOutDatagram,
        v: SpecOutPacket,
        d: SpecOutDatagram,
        k: PacketKind,
        left: usize,
        room: usize,
        can_pad: bool,
        budget: usize,
        pad0: bool,
        pad1: bool,
        eliciting: bool,
        n: int,
    )
        requires
            polled_placed(c.polled@, d0),
            kinds_to(d0.packets, sp(k)),
            init_first(d0.packets),
            k is Initial ==> d0.packets.len() == 0,
            d0.packets.len() <= 2,
            out_datagram_sized(d0),
            pad0 == has_eliciting_initial(d0.packets),
            forall|n: nat| #[trigger] min_pn_len(c.sent(k).next_pn_spec(), c.sent(k).largest_acked_spec(), n)
                ==> room + c.header_bytes_spec(k) + n + AEAD_TAG_LEN + 3 <= left,
            left as int == budget - out_datagram_len(d0),
            budget <= MAX_DATAGRAM,
            Connection::packet_added(c, *self, k, room as nat, can_pad, n_elic(d0.packets), v, eliciting),
            d.packets == and_one(d0.packets, v),
            pad1 == (pad0 || (k is Initial && eliciting)),
            forall|i: int, j: int|
                0 <= i < d0.packets.len() && 0 <= j < d0.packets[i].frames.len() ==> !tx_data(#[trigger] d0.packets[i].frames[j]),
            pad0 ==> can_pad,
            n == n_elic(d0.packets) + if eliciting { 1int } else { 0 },
        ensures
            kinds_to(d.packets, sp(k) + 1),
            n == n_elic(d.packets),
            polled_placed(self.polled@, d),
            out_datagram_sized(d),
            out_datagram_len(d) <= budget,
            pad1 == has_eliciting_initial(d.packets),
            pad1 ==> can_pad,
            init_first(d.packets),
    {
        reveal(Connection::packet_added);
        let s = d0.packets;
        assert(eliciting == elic(v));
        assert(d.packets.drop_last() =~= s);
        assert(d.packets.last() == v);
        // `room_for`'s reservation, at the length `collect_frames` chose.
        assert(min_pn_len(c.sent(k).next_pn_spec(), c.sent(k).largest_acked_spec(), v.pn_len as nat));
        assert forall|m: int| 0 <= m < s.len() implies plain_frames((#[trigger] s[m]).frames) by {
            assert(m < s.len() - 1 || m == s.len() - 1);
        }
        lemma_space_pushed(s, v, d, self.polled@, pad0, pad1, k, eliciting);
        lemma_init_first_push(s, v, k, eliciting);
        lemma_n_elic_push(s, v);
    }

    /// `add_built_b`'s packet `v` of space `k` joined `d0` (split from it for the rlimit): `d` stays within `budget` and
    /// keeps what the next space needs.
    #[verifier::spinoff_prover]
    proof fn lemma_added(
        &self,
        c: Connection,
        o: Connection,
        d0: SpecOutDatagram,
        v: SpecOutPacket,
        d: SpecOutDatagram,
        k: PacketKind,
        left: usize,
        room: usize,
        can_pad: bool,
        budget: usize,
        pad0: bool,
        pad1: bool,
        eliciting: bool,
        n: int,
        now: u64,
    )
        requires
            // Before the packet: `c`, with `d0` built.
            c.wf(),
            c.polled@.len() == 0,
            polled_placed(c.polled@, d0),
            c.phase_spec() is Open,
            c.tx_live(k),
            c.tx_keyed(k),
            k is OneRtt ==> c.complete || d0.packets.len() == 0,
            c.built_ok(o, d0.packets),
            c.unrec(d0.packets),
            kinds_to(d0.packets, sp(k)),
            init_first(d0.packets),
            k is Initial ==> d0.packets.len() == 0,
            d0.packets.len() <= 2,
            out_datagram_sized(d0),
            pad0 == has_eliciting_initial(d0.packets),
            forall|n: nat| #[trigger] min_pn_len(c.sent(k).next_pn_spec(), c.sent(k).largest_acked_spec(), n)
                ==> room + c.header_bytes_spec(k) + n + AEAD_TAG_LEN + 3 <= left,
            left as int == budget - out_datagram_len(d0),
            budget <= MAX_DATAGRAM,
            // What `build_space_packet_b` gave.
            Connection::packet_added(c, *self, k, room as nat, can_pad, n_elic(d0.packets), v, eliciting),
            writes_kept(c.streams, self.streams),
            self.out_log() == c.out_log(),
            // The datagram and the flag after the push.
            d.packets == and_one(d0.packets, v),
            pad1 == (pad0 || (k is Initial && eliciting)),
            forall|i: int, j: int|
                0 <= i < d0.packets.len() && 0 <= j < d0.packets[i].frames.len() ==> !tx_data(#[trigger] d0.packets[i].frames[j]),
            pad0 ==> can_pad,
            n == n_elic(d0.packets) + if eliciting { 1int } else { 0 },
        ensures
            self.phase_spec() is Open,
            self.rs_view() == c.rs_view(),
            sents(self.rs.ld().steps) == sents(c.rs.ld().steps),
            self.rs.clock() == c.rs.clock(),
            self.space_done(o, d, k, budget, pad1, can_pad, n),
            self.none_left(c, d, k, budget, can_pad, now),
            !eliciting ==> self.acks_due() < c.acks_due(),
            forall|j: PacketKind| j != k ==> #[trigger] self.sent(j).next_pn_spec() == c.sent(j).next_pn_spec(),
    {
        assert(self.none_left(c, d, k, budget, can_pad, now)) by {
            reveal(Connection::none_left);
        }
        self.lemma_added_dgram(c, d0, v, d, k, left, room, can_pad, budget, pad0, pad1, eliciting, n);
        self.lemma_added_built(c, o, d0, v, d, k, left, room, can_pad, budget, pad0, pad1, eliciting, n, now);
        assert(self.space_done(o, d, k, budget, pad1, can_pad, n)) by {
            reveal(Connection::space_done);
        }
        reveal(Connection::packet_added);
    }

    /// `add_built_b` built no packet of space `k` (split from it for the rlimit): `d` stands, and a fresh datagram at the
    /// active path's budget owes no ACK, probe or fitting stream frame of `k`.
    #[verifier::spinoff_prover]
    proof fn lemma_none_added(
        &self,
        c: Connection,
        o: Connection,
        d: SpecOutDatagram,
        k: PacketKind,
        budget: usize,
        left: usize,
        room: usize,
        can_pad: bool,
        n: u64,
        now: u64,
        pad: bool,
    )
        requires
            c.wf(),
            c.tx_live(k),
            self.live_i == c.live_i && self.live_h == c.live_h && self.complete == c.complete && self.tx_open() == c.tx_open(),
            c.polled@.len() == 0,
            polled_placed(c.polled@, d),
            c.built_ok(o, d.packets),
            c.unrec(d.packets),
            n == n_elic(d.packets),
            kinds_to(d.packets, sp(k)),
            d.packets.len() == 0 ==> now == c.now,
            out_datagram_sized(d),
            out_datagram_len(d) <= budget,
            pad == has_eliciting_initial(d.packets),
            pad ==> can_pad,
            init_first(d.packets),
            left as int == budget - out_datagram_len(d),
            c.room_spec(k, left as nat) == Some(room as nat),
            // What `build_space_packet_b` gave.
            self.polled@.len() == 0,
            self.pend@ == c.pend@,
            self.rs == c.rs,
            self.out_log() == c.out_log(),
            self.paths == c.paths,
            self.now == c.now,
            self.phase_spec() is Open ==> self.tx_kept(c),
            self.phase_spec() is Open && c.recv(k).has_new_spec() && c.recv(k).full_ack_fits(
                now,
                c.local_tp.ack_delay_exponent,
                room as int,
            ) ==> !ack_is_due(c.recv(k), spec_ms_to_us(c.local_tp.max_ack_delay), now),
            !(self.phase_spec() is Open && c.live(k) && c.probe_owed_spec(k) && c.rs_view()->0.records_total + n < MAX_RECORDS && room >= 1
                && (k is Initial ==> can_pad)),
            self.phase_spec() is Open && k is OneRtt && c.room_after(k, n as nat) && room >= FULL_ACK_LEN + 1
                + crate::streams::POLL_MIN ==> self.owed_clear(),
            forall|i: int, j: int|
                0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> !tx_data(#[trigger] d.packets[i].frames[j]),
            self.phase_spec() is Open && !(k is OneRtt) && c.room_after(k, n as nat) && (k is Initial ==> can_pad) && room
                >= FULL_ACK_LEN + 1 + crate::streams::POLL_MIN ==> !self.crypto_due(k),
        ensures
            self.rs_view() == c.rs_view(),
            self.space_done(o, d, k, budget, pad, can_pad, n as int),
            self.none_left(c, d, k, budget, can_pad, now),
            self.phase_spec() is Open ==> forall|j: PacketKind| #[trigger] self.sent(j).next_pn_spec()
                == c.sent(j).next_pn_spec(),
    {
        reveal(Connection::space_done);
        reveal(Connection::none_left);
        let s = d.packets;
        reveal(parts::wf_parts);
        self.lemma_unrec_kept(c, s);
        assert(self.polled@ =~= c.polled@);
        if self.phase_spec() is Open {
            c.recv(k).lemma_owed_has_new();
            self.lemma_ack_term_kept(c, k);
            if s.len() == 0 && budget == c.left_for_ack() && c.ack_fits(k) && c.recv(k).eliciting_since_ack() > 0 {
                assert(c.recv(k).full_ack_fits(now, c.local_tp.ack_delay_exponent, room as int));
                assert(!ack_is_due(c.recv(k), spec_ms_to_us(c.local_tp.max_ack_delay), now));
            }
            self.lemma_built_kept(c, o, s);
            self.lemma_tx_kept(c);
        }
    }

    /// `add_built_b`'s packet `p` of space `k` joins the datagram, counted in `n` if ack-eliciting and flagged in `pad` if
    /// that in an Initial (split from it for the rlimit).
    fn push_built(k: PacketKind, p: OutPacket, eliciting: bool, d: &mut OutDatagram, pad: &mut bool, n: &mut u64)
        requires
            *old(n) < u64::MAX,
        ensures
            final(d)@.path == old(d)@.path,
            final(d)@.packets == old(d)@.packets.push(p@),
            *final(pad) == (*old(pad) || (k is Initial && eliciting)),
            *final(n) == *old(n) + if eliciting { 1int } else { 0 },
    {
        let ghost v = p@;
        d.packets.push(p);
        if eliciting {
            *n += 1;
            if matches!(k, PacketKind::Initial) {
                *pad = true;
            }
        }
        proof {
            assert(d@.packets =~= old(d)@.packets.push(v));
        }
    }

    proof fn lemma_frame_live(o: Connection, c: Connection)
        requires
            Connection::tx_frame(o, c),
        ensures
            c.live_i == o.live_i && c.live_h == o.live_h && c.complete == o.complete,
    {
        reveal(Connection::tx_frame);
    }

    /// What `build_space_packet_b` requires of a datagram so far, in `add_built_b` (split from it: 8.3M on one of five seeds).
    proof fn lemma_build_pre(&self, d: SpecOutDatagram, k: PacketKind, budget: usize, left: usize, room: usize, can_pad: bool, n: u64)
        requires
            self.wf(),
            self.phase_spec() is Open,
            self.tx_live(k),
            d.packets.len() <= 2,
            budget <= MAX_DATAGRAM,
            self.unrec(d.packets),
            kinds_to(d.packets, crate::api::recovery::sp(k)),
            n == n_elic(d.packets),
            left as int == budget - out_datagram_len(d),
            forall|n: nat| #[trigger] min_pn_len(self.sent(k).next_pn_spec(), self.sent(k).largest_acked_spec(), n)
                ==> room + self.header_bytes_spec(k) + n + AEAD_TAG_LEN + 3 <= left,
            self.room_spec(k, left as nat) == Some(room as nat),
            k is Initial && can_pad ==> left >= MIN_INITIAL_DATAGRAM,
        ensures
            pend_of(self.pend@, k) == Multiset::<PieceKey>::empty(),
            n <= 3,
            forall|n: nat|
                #[trigger] min_pn_len(self.sent(k).next_pn_spec(), self.sent(k).largest_acked_spec(), n) ==> room
                    + self.header_bytes_spec(k) + n + AEAD_TAG_LEN + 3 <= MAX_DATAGRAM,
            k is Initial && can_pad ==> room + self.header_bytes_spec(k) + 1 + AEAD_TAG_LEN + 3 >= 114,
    {
        if k is Initial && can_pad {
            self.lemma_init_room(k, left as nat, room as nat);
        }
        self.lemma_unrec_none(d.packets, k);
        lemma_n_elic_le(d.packets);
    }

    /// `add_built_b`'s premises on the connection `self` before the packet and the datagram `d` so far, as one fact: `add_built_in`
    /// hands it on and sees none of it.
    #[verifier::opaque]
    spec fn built_pre(&self, o: Connection, d: SpecOutDatagram, k: PacketKind, budget: usize, left: usize, room: usize, can_pad: bool, pad: bool, n: u64) -> bool {
        &&& o.wf()
        &&& self.wf()
        &&& self.phase_spec() is Open
        &&& self.polled@.len() == 0
        &&& polled_placed(self.polled@, d)
        &&& self.built_ok(o, d.packets)
        &&& d.packets.len() <= 2
        &&& out_datagram_sized(d)
        &&& budget <= MAX_DATAGRAM
        &&& out_datagram_len(d) <= budget
        &&& pad == has_eliciting_initial(d.packets)
        &&& pad ==> can_pad
        &&& k is Initial ==> d.packets.len() == 0
        &&& self.unrec(d.packets)
        &&& kinds_to(d.packets, crate::api::recovery::sp(k))
        &&& n == n_elic(d.packets)
        &&& init_first(d.packets)
        &&& self.tx_live(k)
        &&& self.tx_keyed(k)
        &&& k is OneRtt ==> self.complete || d.packets.len() == 0
        &&& left as int == budget - out_datagram_len(d)
        &&& room <= MAX_DATAGRAM
        &&& forall|n: nat| #[trigger] min_pn_len(self.sent(k).next_pn_spec(), self.sent(k).largest_acked_spec(), n)
            ==> room + self.header_bytes_spec(k) + n + AEAD_TAG_LEN + 3 <= left
        &&& self.room_spec(k, left as nat) == Some(room as nat)
        &&& k is Initial && can_pad ==> left >= MIN_INITIAL_DATAGRAM
    }

    /// `lemma_none_added` from `built_pre`.
    #[verifier::spinoff_prover]
    proof fn lemma_none_from(&self, c: Connection, o: Connection, d: SpecOutDatagram, k: PacketKind, budget: usize, left: usize, room: usize, can_pad: bool, pad: bool, n: u64, now: u64)
        requires
            c.built_pre(o, d, k, budget, left, room, can_pad, pad, n),
            Connection::tx_frame(c, *self),
            now == c.now,
            self.polled@.len() == 0,
            self.pend@ == c.pend@,
            self.rs == c.rs,
            self.out_log() == c.out_log(),
            self.paths == c.paths,
            self.now == c.now,
            self.phase_spec() is Open ==> self.tx_kept(c),
            self.phase_spec() is Open && c.recv(k).has_new_spec() && c.recv(k).full_ack_fits(
                now,
                c.local_tp.ack_delay_exponent,
                room as int,
            ) ==> !ack_is_due(c.recv(k), spec_ms_to_us(c.local_tp.max_ack_delay), now),
            !(self.phase_spec() is Open && c.live(k) && c.probe_owed_spec(k) && c.rs_view()->0.records_total + n < MAX_RECORDS && room >= 1
                && (k is Initial ==> can_pad)),
            self.phase_spec() is Open && k is OneRtt && c.room_after(k, n as nat) && room >= FULL_ACK_LEN + 1
                + crate::streams::POLL_MIN ==> self.owed_clear(),
            self.phase_spec() is Open && !(k is OneRtt) && c.room_after(k, n as nat) && (k is Initial ==> can_pad) && room
                >= FULL_ACK_LEN + 1 + crate::streams::POLL_MIN ==> !self.crypto_due(k),
        ensures
            self.rs_view() == c.rs_view(),
            self.space_done(o, d, k, budget, pad, can_pad, n as int),
            self.none_left(c, d, k, budget, can_pad, now),
            self.phase_spec() is Open ==> forall|j: PacketKind| #[trigger] self.sent(j).next_pn_spec()
                == c.sent(j).next_pn_spec(),
    {
        reveal(Connection::built_pre);
        Connection::lemma_tx_levels(c, *self);
        Connection::lemma_frame_live(c, *self);
        self.lemma_none_added(c, o, d, k, budget, left, room, can_pad, n, now, pad);
    }

    /// `lemma_added` from `built_pre`.
    #[verifier::spinoff_prover]
    proof fn lemma_added_from(&self, c: Connection, o: Connection, d0: SpecOutDatagram, v: SpecOutPacket, d: SpecOutDatagram, k: PacketKind,
        budget: usize, left: usize, room: usize, can_pad: bool, pad0: bool, pad1: bool, eliciting: bool, n0: u64, n: int, now: u64)
        requires
            c.built_pre(o, d0, k, budget, left, room, can_pad, pad0, n0),
            Connection::packet_added(c, *self, k, room as nat, can_pad, n0 as nat, v, eliciting),
            Connection::streams_tx(c, *self),
            self.out_log() == c.out_log(),
            d.packets == and_one(d0.packets, v),
            pad1 == (pad0 || (k is Initial && eliciting)),
            n == n0 + if eliciting { 1int } else { 0 },
        ensures
            self.phase_spec() is Open,
            self.rs_view() == c.rs_view(),
            sents(self.rs.ld().steps) == sents(c.rs.ld().steps),
            self.rs.clock() == c.rs.clock(),
            self.space_done(o, d, k, budget, pad1, can_pad, n),
            self.none_left(c, d, k, budget, can_pad, now),
            !eliciting ==> self.acks_due() < c.acks_due(),
            forall|j: PacketKind| j != k ==> #[trigger] self.sent(j).next_pn_spec() == c.sent(j).next_pn_spec(),
    {
        hide(Connection::wf);
        hide(Connection::built_ok);
        reveal(Connection::built_pre);
        assert(writes_kept(c.streams, self.streams)) by {
            Connection::lemma_stx_writes(c, *self);
        }
        self.lemma_added(c, o, d0, v, d, k, left, room, can_pad, budget, pad0, pad1, eliciting, n, now);
    }

    /// `add_built_b`'s packet, its premises on the datagram so far behind `built_pre` (split from it: 8.3M on one of five seeds).
    fn add_built_in(
        &mut self,
        k: PacketKind,
        budget: usize,
        left: usize,
        room: usize,
        can_pad: bool,
        now: u64,
        d: &mut OutDatagram,
        pad: &mut bool,
        n: &mut u64,
        Ghost(o): Ghost<Connection>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).built_pre(o, old(d)@, k, budget, left, room, can_pad, *old(pad), *old(n)),
            // `build_space_packet_b`'s.
            now == old(self).now,
            pend_of(old(self).pend@, k) == Multiset::<PieceKey>::empty(),
            *old(n) <= 3,
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).tx_live(k),
            old(self).tx_keyed(k),
            old(self).polled@.len() == 0,
            old(self).sent(k).next_pn_spec() < pn_end(k),
            room <= MAX_DATAGRAM,
            forall|n: nat|
                #[trigger] min_pn_len(old(self).sent(k).next_pn_spec(), old(self).sent(k).largest_acked_spec(), n) ==> room
                    + old(self).header_bytes_spec(k) + n + AEAD_TAG_LEN + 3 <= MAX_DATAGRAM,
            old(bud).n() >= c_tx_col(k),
            k is Initial && can_pad ==> room + old(self).header_bytes_spec(k) + 1 + AEAD_TAG_LEN + 3 >= 114,
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + m_frames(k) + 0x2C00,
            Connection::tx_frame(*old(self), *final(self)),
            ids_stepped(k is OneRtt && final(self).phase_spec() is Open, old(self).local_cids.sent_spec(), old(d)@.packets,
                final(self).local_cids.sent_spec(), final(d)@.packets),
            final(self).phase_spec() is Open ==> dues_out(old(self).dues(), sent_frames(old(d)@.packets), final(self).dues(), sent_frames(final(d)@.packets)),
            final(self).wf(),
            final(self).space_done(o, final(d)@, k, budget, *final(pad), can_pad, *final(n) as int),
            // A packet that elicits nothing is an owed ACK.
            *final(n) >= *old(n),
            final(d)@.packets.len() > old(d)@.packets.len() && *final(n) == *old(n) ==> final(self).acks_due() < old(self).acks_due(),
            final(d)@.packets.len() <= old(d)@.packets.len() + 1,
            final(self).rs_view() == old(self).rs_view(),
            sents(final(self).rs.ld().steps) == sents(old(self).rs.ld().steps),
            final(self).rs.clock() == old(self).rs.clock(),
            final(self).paths == old(self).paths,
            !(final(self).phase_spec() is Open) ==> final(self).phase_spec() is Closed && old(self).no_pn(k),
            final(self).out_log() == old(self).out_log(),
            !(k is OneRtt) ==> final(self).polled@.len() == 0,
            !(final(self).phase_spec() is Open) ==> final(self).polled@.len() == 0,
            final(d)@.path == old(d)@.path,
            final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).now == old(self).now,
            final(self).tx_timers(*old(self), now),
            final(self).none_left(*old(self), final(d)@, k, budget, can_pad, now),
            final(self).phase_spec() is Open && final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).ctxs_same(*old(self)),
            final(self).phase_spec() is Open && final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).tx_kept(*old(self)),
            final(self).phase_spec() is Open ==> final(d)@.packets.len() >= old(d)@.packets.len(),
            final(self).phase_spec() is Open ==> {
                &&& forall|j: PacketKind| j != k ==> #[trigger] final(self).sent(j).next_pn_spec()
                    == old(self).sent(j).next_pn_spec()
            },
            old(bud).n() - final(bud).n() <= c_tx_col(k),
            Connection::streams_tx(*old(self), *final(self)),
    {
        proof { Connection::lemma_tx_frame_refl(*old(self)); }
        let (p, eliciting, _) = match self.build_space_packet_b(k, room, can_pad, *n, now, Tracked(bud)) {
            Some(x) => x,
            None => {
                proof {
                    lemma_added_none(k, old(self).local_cids.sent_spec(), self.local_cids.sent_spec(), d@.packets);
                    if self.phase_spec() is Open {
                        lemma_dues_idle(old(self).dues(), self.dues(), sent_frames(d@.packets));
                    }
                    self.lemma_none_from(*old(self), o, d@, k, budget, left, room, can_pad, *pad, *n, now);
                }
                return;
            },
        };
        let ghost d0 = d@;
        let ghost v = p@;
        proof { Budget::ask(bud, packet_list()); }
        Self::push_built(k, p, eliciting, d, pad, n);
        proof {
            lemma_added_some(k, old(self).local_cids.sent_spec(), self.local_cids.sent_spec(), d0.packets, v);
            lemma_dues_packet(old(self).dues(), self.dues(), d0.packets, v);
            self.lemma_added_from(*old(self), o, d0, v, d@, k, budget, left, room, can_pad, *old(pad), *pad, eliciting, *old(n), *n as int, now);
        }
    }

    /// `add_space_packet_b` once the space is live and has room (split out for the rlimit): the packet, if one is built.
    #[verifier::spinoff_prover]
    fn add_built_b(
        &mut self,
        k: PacketKind,
        budget: usize,
        left: usize,
        room: usize,
        can_pad: bool,
        now: u64,
        d: &mut OutDatagram,
        pad: &mut bool,
        n: &mut u64,
        Ghost(o): Ghost<Connection>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            o.wf(),
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            polled_placed(old(self).polled@, old(d)@),
            old(self).tx_live(k) ==> old(self).sent(k).next_pn_spec() < pn_end(k),
            now == old(self).now,
            old(self).built_ok(o, old(d)@.packets),
            old(d)@.packets.len() <= 2,
            out_datagram_sized(old(d)@),
            budget <= MAX_DATAGRAM,
            out_datagram_len(old(d)@) <= budget,
            *old(pad) == has_eliciting_initial(old(d)@.packets),
            *old(pad) ==> can_pad,
            old(bud).n() >= c_tx_col(k),
            // Ruling P6F3-R1: an Initial is built first, into a datagram of the full 1200.
            k is Initial ==> old(d)@.packets.len() == 0,
            // COORD-CT121: the packets so far wait for their records, `n` of them.
            old(self).unrec(old(d)@.packets),
            kinds_to(old(d)@.packets, crate::api::recovery::sp(k)),
            *old(n) == n_elic(old(d)@.packets),
            init_first(old(d)@.packets),
            // `add_space_packet_b`'s checks: the space is live, with keys, and `room_for(k, left)` gave `room`.
            old(self).tx_live(k),
            old(self).tx_keyed(k),
            k is OneRtt ==> old(self).complete || old(d)@.packets.len() == 0,
            left as int == budget - out_datagram_len(old(d)@),
            room <= MAX_DATAGRAM,
            forall|n: nat| #[trigger] min_pn_len(old(self).sent(k).next_pn_spec(), old(self).sent(k).largest_acked_spec(), n)
                ==> room + old(self).header_bytes_spec(k) + n + AEAD_TAG_LEN + 3 <= left,
            old(self).room_spec(k, left as nat) == Some(room as nat),
            k is Initial && can_pad ==> left >= MIN_INITIAL_DATAGRAM,
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + m_frames(k) + 0x2C00,
            Connection::tx_frame(*old(self), *final(self)),
            ids_stepped(k is OneRtt && final(self).phase_spec() is Open, old(self).local_cids.sent_spec(), old(d)@.packets,
                final(self).local_cids.sent_spec(), final(d)@.packets),
            final(self).phase_spec() is Open ==> dues_out(old(self).dues(), sent_frames(old(d)@.packets), final(self).dues(), sent_frames(final(d)@.packets)),
            final(self).wf(),
            final(self).space_done(o, final(d)@, k, budget, *final(pad), can_pad, *final(n) as int),
            // A packet that elicits nothing is an owed ACK.
            *final(n) >= *old(n),
            final(d)@.packets.len() > old(d)@.packets.len() && *final(n) == *old(n) ==> final(self).acks_due() < old(self).acks_due(),
            final(d)@.packets.len() <= old(d)@.packets.len() + 1,
            final(self).rs_view() == old(self).rs_view(),
            sents(final(self).rs.ld().steps) == sents(old(self).rs.ld().steps),
            final(self).rs.clock() == old(self).rs.clock(),
            final(self).paths == old(self).paths,
            !(final(self).phase_spec() is Open) ==> final(self).phase_spec() is Closed && old(self).no_pn(k),
            final(self).out_log() == old(self).out_log(),
            !(k is OneRtt) ==> final(self).polled@.len() == 0,
            !(final(self).phase_spec() is Open) ==> final(self).polled@.len() == 0,
            final(d)@.path == old(d)@.path,
            final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).now == old(self).now,
            final(self).tx_timers(*old(self), now),
            final(self).none_left(*old(self), final(d)@, k, budget, can_pad, now),
            final(self).phase_spec() is Open && final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).ctxs_same(*old(self)),
            final(self).phase_spec() is Open && final(d)@.packets.len() == old(d)@.packets.len() ==> final(self).tx_kept(*old(self)),
            final(self).phase_spec() is Open ==> final(d)@.packets.len() >= old(d)@.packets.len(),
            final(self).phase_spec() is Open ==> {
                &&& forall|j: PacketKind| j != k ==> #[trigger] final(self).sent(j).next_pn_spec()
                    == old(self).sent(j).next_pn_spec()
            },
            old(bud).n() - final(bud).n() <= c_tx_col(k),
            Connection::streams_tx(*old(self), *final(self)),
    {
        proof {
            self.lemma_build_pre(d@, k, budget, left, room, can_pad, *n);
            assert(self.built_pre(o, d@, k, budget, left, room, can_pad, *pad, *n)) by {
                reveal(Connection::built_pre);
            }
        }
        self.add_built_in(k, budget, left, room, can_pad, now, d, pad, n, Ghost(o), Tracked(bud))
    }

    /// `add_spaces_b`'s end when no space (Initial to `s01`, Handshake to `s02`, 1-RTT to `self`) added a packet: nothing was ready.
    proof fn lemma_nothing_added(&self, s00: Connection, s01: Connection, s02: Connection, budget: usize, can_pad: bool, now: u64)
        requires
            budget == s00.left_for_ack(),
            Connection::long_none(s00, s01, s02, budget, can_pad, now),
            self.tx_kept(s02),
            self.now == s02.now,
            self.ctxs_same(s02),
            budget == s02.left_for_ack() ==> later(self.ack_term(PacketKind::OneRtt), now),
            budget == s02.left_for_ack() ==> !s02.probe_ready(PacketKind::OneRtt),
            budget == s02.left_for_ack() && s02.stream_fits() ==> self.owed_clear(),
            budget == s02.left_for_ack() && s02.crypto_fits(PacketKind::OneRtt) ==> !self.crypto_due(PacketKind::OneRtt),
        ensures
            self.acks_later(now),
            self.tx_kept(s00),
            s00.stream_fits() ==> self.owed_clear(),
            (budget >= MIN_INITIAL_DATAGRAM ==> can_pad) ==> forall|k: PacketKind| !#[trigger] s00.probe_ready(k),
            (budget >= MIN_INITIAL_DATAGRAM ==> can_pad) ==> forall|k: PacketKind| #[trigger] s00.crypto_fits(k) ==> !self.crypto_due(k),
    {
        reveal(Connection::long_none);
        s01.lemma_probe_kept(s00);
        s02.lemma_probe_kept(s01);
        self.lemma_no_packet_acks(s01, s02, now);
        Connection::lemma_tx_kept_trans(s00, s01, s02);
        Connection::lemma_tx_kept_trans(s00, s02, *self);
        s02.lemma_stream_fits_kept(s00);
        s01.lemma_crypto_fits_kept(s00);
        s02.lemma_crypto_fits_kept(s00);
        if budget >= MIN_INITIAL_DATAGRAM ==> can_pad {
            assert forall|k: PacketKind| #[trigger] s00.crypto_fits(k) implies !self.crypto_due(k) by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => assert(s01.crypto_fits(k)),
                    PacketKind::OneRtt => {},
                }
            }
        }
        s02.lemma_probe_kept(s00);
        if budget >= MIN_INITIAL_DATAGRAM ==> can_pad {
            assert(s00.probe_ready(PacketKind::Initial) ==> can_pad);
            assert forall|k: PacketKind| !#[trigger] s00.probe_ready(k) by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
        }
    }

    /// What two steps of `add_spaces_b` leave between them (split for the rlimit).
    proof fn lemma_two_added(a: Connection, da: Seq<SpecOutPacket>, b: Connection, db: Seq<SpecOutPacket>, c: Connection, dc: Seq<SpecOutPacket>, now: u64)
        requires
            Connection::streams_tx(a, b),
            Connection::streams_tx(b, c),
            ids_out(a.local_cids.sent_spec(), sent_frames(da), b.local_cids.sent_spec(), sent_frames(db)),
            ids_out(b.local_cids.sent_spec(), sent_frames(db), c.local_cids.sent_spec(), sent_frames(dc)),
            Connection::tx_frame(a, b),
            Connection::tx_frame(b, c),
            b.tx_timers(a, now),
            c.tx_timers(b, now),
        ensures
            Connection::streams_tx(a, c),
            ids_out(a.local_cids.sent_spec(), sent_frames(da), c.local_cids.sent_spec(), sent_frames(dc)),
            Connection::tx_frame(a, c),
            c.tx_timers(a, now),
    {
        Connection::lemma_stx_trans(a, b, c);
        lemma_ids_out_trans(a.local_cids.sent_spec(), sent_frames(da), b.local_cids.sent_spec(), sent_frames(db), c.local_cids.sent_spec(), sent_frames(dc));
        Connection::lemma_tx_frame_trans(a, b, c);
        c.lemma_tx_trans(b, a, now);
    }

    /// The steps of `add_spaces_b` before the 1-RTT one, `s1` between them, added no packet: what `lemma_nothing_added` reads of them.
    #[verifier::opaque]
    spec fn long_none(s0: Connection, s1: Connection, s2: Connection, budget: usize, can_pad: bool, now: u64) -> bool {
        &&& s1.tx_kept(s0) && s2.tx_kept(s1)
        &&& s2.now == s1.now
        // A poll that built no packet sent no HANDSHAKE_DONE.
        &&& s1.hs_done == s0.hs_done && s2.hs_done == s1.hs_done
        &&& s1.ctxs_same(s0) && s2.ctxs_same(s1)
        &&& later(s1.ack_term(PacketKind::Initial), now)
        &&& budget == s1.left_for_ack() ==> later(s2.ack_term(PacketKind::Handshake), now)
        &&& can_pad ==> !s0.probe_ready(PacketKind::Initial)
        &&& budget == s1.left_for_ack() ==> !s1.probe_ready(PacketKind::Handshake)
        &&& can_pad && s0.crypto_fits(PacketKind::Initial) ==> !s1.crypto_due(PacketKind::Initial)
        &&& budget == s1.left_for_ack() && s1.crypto_fits(PacketKind::Handshake) ==> !s2.crypto_due(PacketKind::Handshake)
    }

    /// `add_spaces_b`'s Initial and Handshake steps; the connection between them is returned (split for the rlimit).
    #[verifier::spinoff_prover]
    fn add_long_spaces_b(
        &mut self,
        budget: usize,
        can_pad: bool,
        now: u64,
        d: &mut OutDatagram,
        pad: &mut bool,
        n: &mut u64,
        Ghost(o): Ghost<Connection>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Ghost<Connection>)
        requires
            now == old(self).now,
            o.wf(),
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            forall|k: PacketKind| #[trigger] old(self).tx_live(k) ==> old(self).sent(k).next_pn_spec() < pn_end(k),
            old(self).built_ok(o, old(d)@.packets),
            old(d)@.packets == Seq::<SpecOutPacket>::empty(),
            out_datagram_sized(old(d)@),
            out_datagram_len(old(d)@) <= budget <= MAX_DATAGRAM,
            budget == old(self).left_for_ack(),
            !*old(pad) && !has_eliciting_initial(old(d)@.packets),
            *old(n) == 0 && n_elic(old(d)@.packets) == 0,
            init_first(old(d)@.packets),
            polled_placed(old(self).polled@, old(d)@),
            old(self).unrec(old(d)@.packets),
            kinds_to(old(d)@.packets, 0),
            old(self).tx_timers(*old(self), now),
            old(bud).n() >= c_tx_col(PacketKind::Initial) + c_tx_col(PacketKind::Handshake),
            can_pad ==> budget >= MIN_INITIAL_DATAGRAM,
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + 2 * m_packet(PacketKind::Initial),
            Connection::tx_frame(*old(self), *final(self)),
            Connection::streams_tx(*old(self), *final(self)),
            ids_out(old(self).local_cids.sent_spec(), sent_frames(old(d)@.packets), final(self).local_cids.sent_spec(), sent_frames(final(d)@.packets)),
            final(self).local_cids.sent_spec() == old(self).local_cids.sent_spec(),
            final(self).phase_spec() is Open ==> dues_out(old(self).dues(), sent_frames(old(d)@.packets), final(self).dues(), sent_frames(final(d)@.packets)),
            final(self).tx_timers(*old(self), now),
            final(self).wf(),
            final(self).unrec(final(d)@.packets),
            final(d)@.packets.len() <= 2,
            *final(n) == n_elic(final(d)@.packets),
            final(self).rs_view() == old(self).rs_view(),
            sents(final(self).rs.ld().steps) == sents(old(self).rs.ld().steps),
            final(self).rs.clock() == old(self).rs.clock(),
            final(self).paths == old(self).paths,
            final(self).out_log() == old(self).out_log(),
            final(self).polled@.len() == 0,
            final(d)@.path == old(d)@.path,
            !(final(self).phase_spec() is Open) ==> final(self).phase_spec() is Closed && old(self).no_pn_left(),
            final(self).phase_spec() is Open ==> {
                &&& kinds_to(final(d)@.packets, 2)
                &&& final(self).acks_due() <= old(self).acks_due()
                &&& final(self).now == old(self).now
                &&& final(self).tx_live(PacketKind::OneRtt) == old(self).tx_live(PacketKind::OneRtt)
                &&& final(self).sent(PacketKind::OneRtt).next_pn_spec() == old(self).sent(PacketKind::OneRtt).next_pn_spec()
                &&& final(self).built_ok(o, final(d)@.packets)
                &&& out_datagram_sized(final(d)@)
                &&& out_datagram_len(final(d)@) <= budget
                &&& *final(pad) == has_eliciting_initial(final(d)@.packets)
                &&& *final(pad) ==> can_pad
                &&& init_first(final(d)@.packets)
                &&& polled_placed(final(self).polled@, final(d)@)
                &&& final(d)@.packets.len() > 0 && *final(n) == 0 ==> final(self).acks_due() < old(self).acks_due()
                &&& final(d)@.packets.len() == 0 ==> Connection::long_none(*old(self), r@, *final(self), budget, can_pad, now)
            },
            old(bud).n() - final(bud).n() <= c_tx_col(PacketKind::Initial) + c_tx_col(PacketKind::Handshake),
    {
        let ghost (s00, d00) = (*self, d@.packets);
        proof {
            assert(self.tx_live(PacketKind::Initial) ==> self.sent(PacketKind::Initial).next_pn_spec() < pn_end(PacketKind::Initial));
            assert(self.tx_live(PacketKind::Handshake) ==> self.sent(PacketKind::Handshake).next_pn_spec() < pn_end(PacketKind::Handshake));
        }
        self.add_space_packet_b(PacketKind::Initial, budget, can_pad, now, d, pad, n, Ghost(o), Tracked(bud));
        if !matches!(self.lc.phase(), Phase::Open) {
            assert(s00.tx_live(PacketKind::Initial) && s00.no_pn(PacketKind::Initial));
            return Ghost(*self);
        }
        let ghost (s01, d01) = (*self, d@.packets);
        proof {
            Connection::lemma_left_kept(s00, s01);
            Connection::lemma_tx_levels(s00, s01);
        }
        self.add_space_packet_b(PacketKind::Handshake, budget, can_pad, now, d, pad, n, Ghost(o), Tracked(bud));
        proof {
            Connection::lemma_two_added(s00, d00, s01, d01, *self, d@.packets, now);
            Connection::lemma_left_kept(s01, *self);
            Connection::lemma_tx_levels(s01, *self);
        }
        if !matches!(self.lc.phase(), Phase::Open) {
            proof {
                s01.lemma_no_pn_kept(s00, o, d01, Seq::empty(), PacketKind::Handshake);
                assert(s00.tx_live(PacketKind::Handshake) && s00.no_pn(PacketKind::Handshake));
            }
            return Ghost(s01);
        }
        proof {
            lemma_dues_trans(s00.dues(), sent_frames(d00), s01.dues(), sent_frames(d01), self.dues(), sent_frames(d@.packets));
            assert(d@.packets.len() > 0 && *n == 0 ==> self.acks_due() < s00.acks_due());
        }
        proof {
            // An Initial or Handshake step polls nothing, so it leaves HANDSHAKE_DONE where it was (`done_tx`).
            assert(s01.hs_done == s00.hs_done && self.hs_done == s01.hs_done) by { reveal(Connection::tx_frame); }
            assert(d@.packets.len() == 0 ==> Connection::long_none(s00, s01, *self, budget, can_pad, now)) by { reveal(Connection::long_none); }
        }
        Ghost(s01)
    }

    #[verifier::spinoff_prover]
    pub(super) fn add_spaces_b(
        &mut self,
        budget: usize,
        can_pad: bool,
        now: u64,
        d: &mut OutDatagram,
        pad: &mut bool,
        n: &mut u64,
        Ghost(o): Ghost<Connection>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            now == old(self).now,
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            forall|k: PacketKind| #[trigger] old(self).tx_live(k) ==> old(self).sent(k).next_pn_spec() < pn_end(k),
            old(self).built_ok(o, old(d)@.packets),
            old(d)@.packets.len() == 0,
            out_datagram_sized(old(d)@),
            budget <= MAX_DATAGRAM,
            budget == old(self).left_for_ack(),
            !*old(pad),
            *old(n) == 0,
            old(bud).n() >= c_tx_cols(),
            can_pad ==> budget >= MIN_INITIAL_DATAGRAM,
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + 2 * m_packet(PacketKind::Initial) + m_packet(PacketKind::OneRtt),
            Connection::tx_frame(*old(self), *final(self)),
            ids_out(old(self).local_cids.sent_spec(), sent_frames(old(d)@.packets), final(self).local_cids.sent_spec(), sent_frames(final(d)@.packets)),
            final(self).phase_spec() is Open ==> dues_out(old(self).dues(), sent_frames(old(d)@.packets), final(self).dues(), sent_frames(final(d)@.packets)),
            !(final(self).phase_spec() is Open) ==> final(self).local_cids.sent_spec() == old(self).local_cids.sent_spec(),
            final(self).wf(),
            // COORD-CT121: built, padded and recorded later (`record_built_b`).
            final(self).unrec(final(d)@.packets),
            final(d)@.packets.len() <= 3,
            *final(n) == n_elic(final(d)@.packets),
            final(self).phase_spec() is Open && final(d)@.packets.len() > 0 && *final(n) == 0 ==> final(self).acks_due() < old(self).acks_due(),
            final(self).rs_view() == old(self).rs_view(),
            sents(final(self).rs.ld().steps) == sents(old(self).rs.ld().steps),
            final(self).rs.clock() == old(self).rs.clock(),
            final(self).paths == old(self).paths,
            final(self).out_log() == old(self).out_log(),
            !(final(self).phase_spec() is Open) ==> final(self).polled@.len() == 0,
            final(d)@.path == old(d)@.path,
            final(self).tx_timers(*old(self), now),
            !(final(self).phase_spec() is Open) ==> final(self).phase_spec() is Closed && old(self).no_pn_left(),
            final(self).phase_spec() is Open ==> {
                &&& final(self).built_ok(o, final(d)@.packets)
                &&& out_datagram_sized(final(d)@)
                &&& out_datagram_len(final(d)@) <= budget
                &&& *final(pad) == has_eliciting_initial(final(d)@.packets)
                &&& *final(pad) ==> can_pad
                &&& init_first(final(d)@.packets)
                &&& polled_placed(final(self).polled@, final(d)@)
                &&& final(d)@.packets.len() == 0 ==> final(self).acks_later(now)
            },
            // QC6CUT5-R1: an empty datagram keeps the sending state and leaves no ready probe.
            final(self).phase_spec() is Open && final(d)@.packets.len() == 0 ==> final(self).tx_kept(*old(self)),
            final(self).phase_spec() is Open && final(d)@.packets.len() == 0 && (budget >= MIN_INITIAL_DATAGRAM
                ==> can_pad) ==> forall|k: PacketKind| !#[trigger] old(self).probe_ready(k),
            // ruling POLLC-R1: an empty datagram leaves no owed stream frame that fits.
            final(self).phase_spec() is Open && final(d)@.packets.len() == 0 && old(self).stream_fits() ==> final(self).owed_clear(),
            // An empty datagram leaves no CRYPTO byte due that fits (`crypto_out`).
            final(self).phase_spec() is Open && final(d)@.packets.len() == 0 && (budget >= MIN_INITIAL_DATAGRAM
                ==> can_pad) ==> forall|k: PacketKind| #[trigger] old(self).crypto_fits(k) ==> !final(self).crypto_due(k),
            old(bud).n() - final(bud).n() <= c_tx_cols(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        hide(Connection::packet_built);
        proof {
            self.lemma_tx_refl(now);
            assert(has_eliciting_initial(d@.packets) == *pad);
            lemma_init_first_empty();
            assert(d@.packets =~= Seq::<SpecOutPacket>::empty());
            self.lemma_unrec_empty();
            lemma_placed_none(self.polled@, d@);
            assert(out_datagram_len(d@) == 0) by { reveal(packets_len); }
            assert(n_elic(d@.packets) == 0) by { reveal(n_elic); }
            assert(polled_placed(self.polled@, d@)) by { reveal(polled_placed); }
            assert(self.tx_live(PacketKind::Initial) ==> self.sent(PacketKind::Initial).next_pn_spec() < pn_end(PacketKind::Initial));
            assert(self.tx_live(PacketKind::Handshake) ==> self.sent(PacketKind::Handshake).next_pn_spec() < pn_end(PacketKind::Handshake));
            assert(self.tx_live(PacketKind::OneRtt) ==> self.sent(PacketKind::OneRtt).next_pn_spec() < PN_MAX);
        }
        let ghost (s00, d00) = (*self, d@.packets);
        // A packet number that cannot be encoded closes silently (`collect_frames`). An earlier space's
        // packet is then recorded and unsent (`data_datagram_b`), harmless once Closed; OneRtt runs last, so no polled
        // frame is at risk.
        let s1 = self.add_long_spaces_b(budget, can_pad, now, d, pad, n, Ghost(o), Tracked(bud));
        if !matches!(self.lc.phase(), Phase::Open) {
            return;
        }
        let ghost s01 = s1@;
        let ghost (s02, d02) = (*self, d@.packets);
        self.add_space_packet_b(PacketKind::OneRtt, budget, can_pad, now, d, pad, n, Ghost(o), Tracked(bud));
        proof {
            Connection::lemma_two_added(s00, d00, s02, d02, *self, d@.packets, now);
        }
        if !matches!(self.lc.phase(), Phase::Open) {
            proof {
                s02.lemma_no_pn_kept(s00, o, d02, Seq::empty(), PacketKind::OneRtt);
                assert(s00.tx_live(PacketKind::OneRtt) && s00.no_pn(PacketKind::OneRtt));
            }
            return;
        }
        proof {
            lemma_dues_trans(s00.dues(), sent_frames(d00), s02.dues(), sent_frames(d02), self.dues(), sent_frames(d@.packets));
            if d@.packets.len() == 0 {
                assert(d02.len() == 0);
                self.lemma_nothing_added(s00, s01, s02, budget, can_pad, now);
            }
        }
    }

    /// `data_datagram_b`'s datagram once built: `d` padded if `pad`, its packets recorded, its bytes charged and logged
    /// (split for the rlimit). `s00` is the connection the pass began from.
    #[verifier::spinoff_prover]
    fn send_built_b(
        &mut self,
        q: PathId,
        d: OutDatagram,
        pad: bool,
        now: u64,
        Ghost(o): Ghost<Connection>,
        Ghost(s00): Ghost<Connection>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: OutDatagram)
        requires
            o.wf(),
            s00.wf(),
            s00.settled(),
            s00.paths == o.paths,
            s00.out_log() == old(self).out_log(),
            old(self).wf(),
            old(self).initial_done(),
            old(self).phase_spec() is Open,
            !o.closed_spec(),
            old(self).paths == o.paths,
            old(self).rs_view() == s00.rs_view(),
            sents(old(self).rs.ld().steps) == sents(s00.rs.ld().steps),
            old(self).rs.clock() == s00.rs.clock(),
            old(self).unrec(d@.packets),
            old(self).built_ok(o, d@.packets),
            1 <= d@.packets.len() <= 3,
            n_elic(d@.packets) == 0 ==> old(self).acks_due() < s00.acks_due(),
            d@.path == q,
            q == o.paths.active_spec(),
            o.paths.has(q),
            !o.mtu_failed_at(q),
            out_datagram_sized(d@),
            out_datagram_len(d@) <= MAX_DATAGRAM,
            out_datagram_len(d@) <= o.paths.budget_spec(q),
            pad == has_eliciting_initial(d@.packets),
            pad ==> MIN_INITIAL_DATAGRAM <= o.paths.budget_spec(q),
            init_first(d@.packets),
            polled_placed(old(self).polled@, d@),
            Connection::tx_frame(s00, *old(self)),
            Connection::streams_tx(s00, *old(self)),
            old(self).tx_timers(s00, now),
            old(bud).n() >= 3 * c_tx_com(),
        ensures
            r@.packets.len() == d@.packets.len(),
            sized() ==> final(bud).asked() <= old(bud).asked() + 2 * measure() + 3 * m_record(),
            r@.packets.len() <= 3,
            final(self).dues() == old(self).dues(),
            // The padding issues no connection ID, nor does the record.
            final(self).local_cids.sent_spec() == old(self).local_cids.sent_spec(),
            final(self).peer_cids == old(self).peer_cids,
            sent_frames(r@.packets) == sent_frames(d@.packets),
            final(self).phase_spec() is Open,
            Connection::tx_frame(s00, *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == s00.out_log().push(r@),
            transmit_ok(o, *final(self), r@),
            polled_placed(final(self).polled(), r@),
            initial_padded(r@),
            same_dcid(r@),
            !o.mtu_failed_at(r@.path),
            final(self).path_rules(o, r@),
            Connection::flight_counted(s00, *final(self), r@.packets, now),
            r@.path == q,
            crate::api_spec::path_heard::paths_sent(old(self).paths, final(self).paths, Some(r@), now),
            // It has no PATH frame, so it asks nothing, whatever the PTO.
            forall|pto: u64| #[trigger] crate::api_spec::path_heard::asked_pto(old(self).paths, final(self).paths, r@.path, pto),
            final(self).poll_left() < s00.poll_left(),
            final(self).tx_timers(s00, now),
            old(bud).n() - final(bud).n() <= 3 * c_tx_com(),
            Connection::streams_tx(s00, *final(self)),
    {
        let mut d = d;
        //= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
        //# Similarly, a server MUST expand the payload of all UDP
        //# datagrams carrying ack-eliciting Initial packets to at least the
        //# smallest allowed maximum datagram size of 1200 bytes.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
        //= type=exception
        //= reason=client-only
        //# A client MUST expand the payload of all UDP datagrams carrying
        //# Initial packets to at least the smallest allowed maximum datagram
        //# size of 1200 bytes by adding PADDING frames to the Initial packet or
        //# by coalescing the Initial packet; see Section 12.2.
        if pad {
            self.pad_built(&mut d, Ghost(o), Tracked(bud));
        }
        let ghost b0 = *self;
        self.record_built_b(&d, now, Tracked(bud));
        proof {
            self.lemma_built_recorded(b0, o, d@.packets, now);
            self.lemma_built_fresh(o, d@.packets);
            assert(self.paths == o.paths);
            Connection::lemma_tx_frame_trans(s00, b0, *self);
            Connection::lemma_stx_in_trans(s00, b0, *self);
            self.lemma_tx_trans(b0, s00, now);
        }
        let ghost c = *self;
        proof {
            self.lemma_built_no_response(o, d@);
            self.lemma_built_crypto(o, d@);
            self.lemma_built_held(o, d@);
            assert(self.paths.has(q)) by {
                reveal(parts::wf_parts);
                self.paths.lemma_wf();
            }
        }
        self.commit_datagram(q, &d, Tracked(bud));
        proof {
            Connection::lemma_tx_frame_trans(s00, c, *self);
            Connection::lemma_stx_cut(c, *self);
            Connection::lemma_stx_trans(s00, c, *self);
            self.lemma_only_logged(c);
            Connection::lemma_tx_levels(c, *self);
            Connection::lemma_tx_levels(s00, *self);
            assert(self.ids == c.ids && self.spin == c.spin) by {
                reveal(Connection::tx_frame);
            }
            self.lemma_built_sent(c, o, d@);
            c.lemma_built_plain(o, d@.packets);
            crate::api_spec::path_heard::lemma_sent_plain(c.paths, self.paths, d@, now);
            assert forall|pto: u64| #[trigger] crate::api_spec::path_heard::asked_pto(c.paths, self.paths, d@.path, pto) by {
                crate::api_spec::path_heard::lemma_asked_plain(c.paths, self.paths, d@, now, pto);
            }
            Connection::lemma_left_kept(s00, b0);
            Connection::lemma_left_kept(b0, c);
            Connection::lemma_left_kept(c, *self);
            assert(self.tx_timers(c, now));
            self.lemma_tx_trans(c, s00, now);
        }
        d
    }

    #[verifier::spinoff_prover]
    pub(super) fn data_datagram_b(&mut self, now: u64, Ghost(o): Ghost<Connection>, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            now == old(self).now,
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            old(self).tx_kept(o),
            forall|k: PacketKind| #[trigger] old(self).tx_live(k) ==> old(self).sent(k).next_pn_spec() < pn_end(k),
            old(self).nums_left(),
            old(bud).n() >= c_tx_pkts(),
        ensures
            r matches Some(d) ==> d@.packets.len() <= 3,
            sized() ==> final(bud).asked() <= old(bud).asked() + 0x1_A800,
            final(self).local_cids.sent_spec() == old(self).local_cids.sent_spec() + match r {
                Some(d) => ids_of(sent_frames(d@.packets)),
                None => Seq::empty(),
            },
            final(self).phase_spec() is Open ==> dues_sent(old(self).dues(), final(self).dues(), match r { Some(d) => Some(d@), None => None }),
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == match r {
                Some(d) => old(self).out_log().push(d@),
                None => old(self).out_log(),
            },
            final(self).polled().len() > 0 ==> r is Some,
            !(final(self).phase_spec() is Open) ==> final(self).phase_spec() is Closed && r is None && old(self).no_pn_left(),
            r is None && final(self).phase_spec() is Open ==> final(self).tx_pns_same(o),
            r matches Some(d) ==> {
                &&& transmit_ok(o, *final(self), d@)
                &&& polled_placed(final(self).polled(), d@)
                &&& initial_padded(d@)
                &&& same_dcid(d@)
                &&& !o.mtu_failed_at(d@.path)
                &&& final(self).path_rules(o, d@)
                // COORD-CT121: no packet in flight unrecorded, and the padding counted (RFC 9002 §2, §7, §7.7).
                &&& Connection::flight_counted(*old(self), *final(self), d@.packets, now)
                &&& d@.path == old(self).paths.active_spec()
                &&& final(self).poll_left() < old(self).poll_left()
            },
            final(self).tx_timers(*old(self), now),
            r is None ==> final(self).acks_later(now),
            r is None && final(self).phase_spec() is Open ==> final(self).tx_kept(*old(self)),
            r is None && final(self).phase_spec() is Open ==> sents(final(self).rs.ld().steps) == sents(old(self).rs.ld().steps),
            // QC6CUT5-R1.
            r is None && !old(self).room_short() ==> final(self).probes_out(),
            // RFC 9002 §6.2.4: a probe that is to go goes, so a record given up for it is followed by a datagram.
            old(self).probe_due() && !old(self).room_short() ==> r is Some,
            // ruling POLLC-R1: every owed stream frame that fits went out.
            r is None ==> final(self).streams_out(),
            // Every CRYPTO byte due that fits went out.
            r is None ==> final(self).crypto_out(),
            crate::api_spec::path_heard::paths_sent(old(self).paths, final(self).paths, match r { Some(d) => Some(d@), None => None }, now),
            Connection::asks_timed(*old(self), *final(self), match r { Some(d) => Some(d@), None => None }),
            old(bud).n() - final(bud).n() <= c_tx_pkts(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        hide(polled_placed);
        proof { lemma_dues_none(self.dues()); }
        proof { reveal(parts::wf_parts); }
        let ghost s00 = *self;
        proof { Connection::lemma_tx_frame_refl(s00); }
        proof {
            self.lemma_tx_same(s00, now);
        }
        proof { crate::api_spec::path_heard::lemma_sent_none(s00.paths, now); }
        // One datagram per call (the shell loops), one CRYPTO frame per space per packet.
        let q = self.paths.active();
        proof {
            self.paths.lemma_wf();
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
        //# If a QUIC endpoint determines that the PMTU between any pair of local
        //# and remote IP addresses cannot support the smallest allowed maximum
        //# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
        //# packets, except for those in PMTU probes or those containing
        //# CONNECTION_CLOSE frames, on the affected path.
        // P17: the send gate, local to this body.
        if self.paths.mtu_failed(q) {
            proof {
                assert forall|k: PacketKind| later(#[trigger] self.ack_term(k), now) by {
                    assert(!self.ack_fits(k));
                }
                assert forall|k: PacketKind| !#[trigger] self.probe_fits(k) by {}
                assert(!self.probe_due());
                Connection::lemma_stx_cut(*old(self), *self);
                assert(!self.stream_fits());
                assert forall|k: PacketKind| !#[trigger] self.crypto_fits(k) by {}
            }
            return None;
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
        //# The server MUST also limit the number of bytes it sends before
        //# validating the address of the client; see Section 8.
        let b = self.paths.budget(q);
        let budget = if b > MAX_DATAGRAM as u64 {
            MAX_DATAGRAM
        } else {
            b as usize
        };
        let can_pad = budget >= MIN_INITIAL_DATAGRAM;
        let mut d = OutDatagram { path: q, packets: Vec::new() };
        let mut pad = false;
        let mut n: u64 = 0;
        proof {
            self.lemma_built_empty(o);
            assert(self.local_cids.sent_spec() + Seq::<(u64, Seq<u8>)>::empty() =~= self.local_cids.sent_spec());
            assert(d@.packets =~= Seq::<SpecOutPacket>::empty());
            assert(self.tx_live(PacketKind::Initial) ==> self.sent(PacketKind::Initial).next_pn_spec() < pn_end(PacketKind::Initial));
            assert(self.tx_live(PacketKind::Handshake) ==> self.sent(PacketKind::Handshake).next_pn_spec() < pn_end(PacketKind::Handshake));
            assert(self.tx_live(PacketKind::OneRtt) ==> self.sent(PacketKind::OneRtt).next_pn_spec() < PN_MAX);
        }
        self.add_spaces_b(budget, can_pad, now, &mut d, &mut pad, &mut n, Ghost(o), Tracked(bud));
        let ghost b0 = *self;
        proof {
            assert(sent_frames(Seq::empty()) =~= Seq::<SpecFrame>::empty());
            lemma_ids_out_from(s00.local_cids.sent_spec(), sent_frames(Seq::empty()), self.local_cids.sent_spec(), sent_frames(d@.packets));
        }
        proof { Connection::lemma_tx_levels(s00, b0); }
        if !matches!(self.lc.phase(), Phase::Open) {
            proof { s00.lemma_nums_no_out(); }
            self.record_built_b(&d, now, Tracked(bud));
            proof {
                Connection::lemma_tx_frame_trans(s00, b0, *self);
                Connection::lemma_stx_in_trans(*old(self), b0, *self);
                self.lemma_tx_trans(b0, s00, now);
            }
            return None;
        }
        if d.packets.len() == 0 {
            proof {
                assert(d@.packets =~= Seq::<SpecOutPacket>::empty());
                self.lemma_unrec_empty();
                if self.polled@.len() > 0 {
                    reveal(polled_placed);
                    assert(frame_in_datagram(d@, self.polled@[0]));
                }
                self.lemma_built_none_pns(o);
                if !old(self).room_short() {
                    Connection::lemma_probes_out(*self, s00);
                    s00.lemma_due_ready();
                }
                // With no packet nothing was polled, so HANDSHAKE_DONE is where it was (`done_tx`).
                assert(self.hs_done == s00.hs_done) by { reveal(Connection::tx_frame); }
                self.lemma_stream_fits_kept(s00);
                self.lemma_crypto_fits_kept(s00);
            }
            return None;
        }
        Some(self.send_built_b(q, d, pad, now, Ghost(o), Ghost(s00), Tracked(bud)))
    }

    /// `poll_open_b`'s postconditions of a PATH datagram, from `build_path_datagram`'s: `s0` before it, `f` after. Split for
    /// the rlimit.
    #[verifier::spinoff_prover]
    proof fn lemma_open_path(s0: Connection, f: Connection, o: Connection, n0: u64, d: OutDatagram)
        requires
            o.wf(),
            s0.wf(),
            s0.settled(),
            s0.phase_spec() is Open,
            s0.polled@.len() == 0,
            s0.tx_kept(o),
            o.now <= s0.now,
            n0 <= s0.now,
            forall|k: PacketKind| #[trigger] o.tx_live(k) ==> o.sent(k).next_pn_spec() < pn_end(k),
            f.phase_spec() is Open,
            f.peer_cids == s0.peer_cids,
            f.dues() == s0.dues(),
            d@.packets.len() <= 3,
            f.hs_done == s0.hs_done,
            Connection::tx_frame(s0, f),
            f.wf(),
            f.settled(),
            f.polled@.len() == 0,
            f.out_log() == s0.out_log().push(d@),
            transmit_ok(o, f, d@),
            initial_padded(d@),
            same_dcid(d@),
            o.mtu_failed_at(d@.path) ==> mtu_failed_frames(d@) && out_datagram_len(d@) == 1200,
            f.path_rules(o, d@),
            only_path_frames(d@),
            Connection::path_counted(s0, f, d@, s0.now),
            f.poll_left() < s0.poll_left(),
            o.paths.path(d@.path).owed ==> f.paths.path(d@.path).challenge is Some
                && f.paths.path(d@.path).challenge.unwrap().2 == (out_datagram_len(d@) == 1200),
            f.tx_timers(s0, s0.now),
            crate::api_spec::path_heard::paths_sent(s0.paths, f.paths, Some(d@), s0.now),
            Connection::asks_timed(s0, f, Some(d@)),
            Connection::streams_cut(s0, f),
            Connection::tx_ended(s0, f),
        ensures
            f.local_cids.sent_spec() == s0.local_cids.sent_spec() + ids_of(sent_frames(d@.packets)),
            dues_sent(s0.dues(), f.dues(), Some(d@)),
            f.out_log() == o.out_log().push(d@),
            f.send_ends(o, true),
            polled_placed(f.polled(), d@),
            path_expanded(d@, o.budget_at(d@.path), o.sent_at(d@.path)),
            f.responses_echoed(o, d@),
            o.challenges_recorded(d@),
            f.dcid_unshared(d@),
            n0 < u64::MAX && o.timers_later(n0) ==> f.timers_later(n0),
            n0 <= f.now_spec(),
            Connection::burst_kept(o, f),
            Connection::sent_counted(s0, f, Some(d)),
            forall|i: int| 0 <= i < d@.packets.len() ==> (#[trigger] d@.packets[i]).pn < pn_end(d@.packets[i].kind),
            f.crypto_kept(o),
            drained_kept(f, o),
            Connection::streams_tx(s0, f),
    {
        hide(Connection::streams_tx);
        reveal(Connection::path_rules);
        reveal(Connection::tx_frame);
        let now = s0.now;
        lemma_dues_none(s0.dues());
        s0.lemma_tx_kept_timers(o, now);
        assert(f.polled@ =~= s0.polled@);
        Connection::lemma_stx_cut(s0, f);
        f.lemma_tx_trans(s0, o, now);
        f.lemma_tx_idle(s0, now, Some(d), path_slot(d@.path), clamped(now, s0.rs.clock()));
        f.lemma_tx_crypto(o, now);
        f.lemma_tx_burst(o, now);
        if n0 < u64::MAX && o.timers_later(n0) {
            f.lemma_tx_later(o, now, n0);
        }
        lemma_placed_own(f.polled@, d@);
        lemma_own_no_id(d@);
        assert(ids_of(sent_frames(d@.packets)) =~= Seq::empty());
        assert(no_tx_from(sent_frames(d@.packets), 0)) by {
            lemma_packets_no_tx(d@.packets);
        }
        lemma_packets_no_hd(d@.packets);
        lemma_dues_more(s0.dues(), Seq::empty(), f.dues(), sent_frames(d@.packets));
        assert(f.local_cids.sent_spec() + Seq::<(u64, Seq<u8>)>::empty() =~= s0.local_cids.sent_spec());
        lemma_transmit_pn_max(o, f, d@);
    }

    #[verifier::spinoff_prover]
    pub(super) fn poll_open_b(&mut self, Ghost(n0): Ghost<u64>, Ghost(o): Ghost<Connection>, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            o.wf(),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            old(self).tx_kept(o),
            o.now <= old(self).now,
            n0 <= old(self).now,
            forall|k: PacketKind| #[trigger] o.tx_live(k) ==> o.sent(k).next_pn_spec() < pn_end(k),
            old(self).nums_left(),
            old(bud).n() >= c_tx_one(),
        ensures
            r matches Some(d) ==> d@.packets.len() <= 3,
            sized() ==> final(bud).asked() <= old(bud).asked() + 0x1_F000,
            final(self).local_cids.sent_spec() == old(self).local_cids.sent_spec() + match r {
                Some(d) => ids_of(sent_frames(d@.packets)),
                None => Seq::empty(),
            },
            final(self).phase_spec() is Open ==> dues_sent(old(self).dues(), final(self).dues(), match r { Some(d) => Some(d@), None => None }),
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == match r {
                Some(d) => o.out_log().push(d@),
                None => o.out_log(),
            },
            r matches Some(d) ==> transmit_ok(o, *final(self), d@),
            final(self).polled().len() > 0 ==> r is Some,
            final(self).send_ends(o, r is Some),
            r matches Some(d) ==> polled_placed(final(self).polled(), d@),
            r matches Some(d) ==> initial_padded(d@),
            r matches Some(d) ==> same_dcid(d@),
            r matches Some(d) ==> (o.mtu_failed_at(d@.path) ==> mtu_failed_frames(d@)),
            r matches Some(d) ==> final(self).responses_echoed(o, d@),
            r matches Some(d) ==> o.challenges_recorded(d@),
            r matches Some(d) ==> path_expanded(d@, o.budget_at(d@.path), o.sent_at(d@.path)),
            r matches Some(d) ==> final(self).dcid_unshared(d@),
            n0 < u64::MAX && o.timers_later(n0) ==> final(self).timers_later(n0),
            final(self).phase_spec() is Open ==> n0 <= final(self).now_spec(),
            r is None ==> final(self).acks_later(n0),
            r is None && final(self).phase_spec() is Open ==> forall|k: PacketKind| #[trigger] final(self).recv(k) == o.recv(k),
            // QC6CUT5-R1.
            Connection::burst_kept(o, *final(self)),
            r is None && !o.room_short() ==> final(self).probes_out(),
            old(self).probe_due() && !old(self).room_short() ==> r is Some,
            // ruling POLLC-R1: every owed stream frame that fits went out.
            r is None ==> final(self).streams_out(),
            // Every CRYPTO byte due that fits went out.
            r is None ==> final(self).crypto_out(),
            // RFC 9000 §8.2, §9.3.3: every PATH frame owed that fits went out.
            r is None ==> final(self).paths_out(),
            r is Some ==> final(self).poll_left() < old(self).poll_left(),
            crate::api_spec::path_heard::paths_sent(old(self).paths, final(self).paths, match r { Some(d) => Some(d@), None => None }, old(self).now),
            Connection::asks_timed(*old(self), *final(self), match r { Some(d) => Some(d@), None => None }),
            Connection::sent_counted(*old(self), *final(self), r),
            r matches Some(d) ==> forall|i: int|
                0 <= i < d@.packets.len() ==> (#[trigger] d@.packets[i]).pn < pn_end(d@.packets[i].kind),
            final(self).crypto_kept(o),
            drained_kept(*final(self), o),
            old(bud).n() - final(bud).n() <= c_tx_one(),
            Connection::streams_tx(*old(self), *final(self)),
    {
        hide(Connection::streams_tx);
        proof { lemma_dues_none(self.dues()); }
        proof {
            reveal(Connection::path_rules);
            reveal(Connection::tx_frame);
        }
        let now = self.now;
        let ghost s0 = *self;
        proof {
            s0.lemma_tx_kept_timers(o, now);
        }
        if let Some(d) = self.build_path_datagram(now, Ghost(o), Tracked(bud)) {
            proof { Connection::lemma_open_path(s0, *self, o, n0, d); }
            return Some(d);
        }
        assert(self.polled@ =~= s0.polled@);
        if !matches!(self.lc.phase(), Phase::Open) {
            proof {
                assert(self.polled@ =~= s0.polled@);
                assert(self.local_cids.sent_spec() + Seq::<(u64, Seq<u8>)>::empty() =~= s0.local_cids.sent_spec());
                s0.lemma_nums_no_out();
                s0.lemma_no_pn_left_kept(o);
                Connection::lemma_stx_cut(s0, *self);
                self.lemma_tx_phase(s0, now);
                self.lemma_tx_trans(s0, o, now);
                self.lemma_tx_crypto(o, now);
                self.lemma_tx_burst(o, now);
            }
            return None;
        }
        let ghost s1 = *self;
        proof {
            self.lemma_tx_kept_timers(o, now);
            self.lemma_tx_kept(o);
            assert forall|k: PacketKind| #[trigger] self.tx_live(k) implies self.sent(k).next_pn_spec() < pn_end(k) by {
                assert(o.tx_live(k));
                assert(self.sent(k) == o.sent(k));
            }
            self.lemma_probe_kept(o);
            s0.lemma_probe_kept(o);
        }
        let r = self.data_datagram_b(now, Ghost(o), Tracked(bud));
        proof {
            if !(self.phase_spec() is Open) {
                s1.lemma_no_pn_left_kept(o);
            }
            assert(self.send_ends(o, r is Some));
            Connection::lemma_tx_frame_trans(s0, s1, *self);
            Connection::lemma_left_kept(s0, s1);
            assert(s1.polled@ =~= s0.polled@);
            Connection::lemma_stx_cut(s0, s1);
            Connection::lemma_stx_trans(s0, s1, *self);
            self.lemma_tx_trans(s1, o, now);
            if r is Some || self.lc.phase_spec() is Open {
                self.lemma_tx_idle(s1, now, r, path_slot(s0.paths.active_spec()), clamped(now, s0.rs.clock()));
            }
            self.lemma_tx_crypto(o, now);
            self.lemma_tx_burst(o, now);
            if n0 < u64::MAX && o.timers_later(n0) {
                self.lemma_tx_later(o, now, n0);
            }
            if r is None && self.lc.phase_spec() is Open {
                self.lemma_paths_out_kept(s1);
                assert forall|k: PacketKind| later(#[trigger] self.ack_term(k), n0) by {
                    assert(later(self.ack_term(k), now));
                }
            }
            if r is Some {
                lemma_transmit_pn_max(o, *self, r->0@);
            }
        }
        r
    }

    proof fn lemma_paths_out_kept(&self, o: Connection)
        requires
            self.tx_kept(o),
            o.paths_out(),
        ensures
            self.paths_out(),
    {
        self.lemma_tx_kept(o);
        assert(self.rs.view() == o.rs.view());
        assert forall|q: PathId| #[trigger] self.path_owes(q) && self.lc.phase_spec() is Open && self.complete implies !self.path_fits(q) by {
            assert(o.path_owes(q));
            assert(self.path_packet_len(q, 4) == o.path_packet_len(q, 4));
        }
    }

    /// The close moves no connection ID (split off `poll_closing_b` for the rlimit).
    proof fn lemma_closing_ids(o: Connection, c: Connection, r: Option<OutDatagram>)
        requires
            c.peer_cids == o.peer_cids,
            c.local_cids.sent_spec() == o.local_cids.sent_spec(),
            r matches Some(d) ==> only_close(d@),
        ensures
            c.local_cids.sent_spec() == o.local_cids.sent_spec() + match r {
                Some(d) => ids_of(sent_frames(d@.packets)),
                None => Seq::empty(),
            },
            rets_sent(o.peer_cids, c.peer_cids, match r { Some(d) => Some(d@), None => None }),
            rets_acked(o.rs_view(), o.peer_cids, c.peer_cids),
    {
        lemma_ids_idle(o.rs_view(), o.peer_cids, o.local_cids, match r { Some(d) => Some(d@), None => None });
        if let Some(d) = r {
            lemma_only_close(d@);
            lemma_own_no_id(d@);
            assert(ids_of(sent_frames(d@.packets)) =~= Seq::empty());
        }
        assert(o.local_cids.sent_spec() + Seq::<(u64, Seq<u8>)>::empty() =~= o.local_cids.sent_spec());
    }

    /// What a poll of `o`, a connection that is Closing, makes of it: `r` is its CONNECTION_CLOSE, if one is due.
    pub(super) open(super) spec fn closing_polled(o: Connection, m: Connection, now: u64, r: Option<OutDatagram>) -> bool {
        &&& m.local_cids.sent_spec() == o.local_cids.sent_spec() + match r {
            Some(d) => ids_of(sent_frames(d@.packets)),
            None => Seq::empty(),
        }
        &&& (m.phase_spec() is Open ==> dues_sent(o.dues(), m.dues(), match r { Some(d) => Some(d@), None => None }))
        &&& Connection::tx_frame(Connection { now: m.now, polled: Ghost(Seq::empty()), ..o }, m)
        &&& m.now == clamped(now, o.now)
        &&& Connection::poll_transmit_ensures(o, m, now, r)
        &&& crate::api_spec::path_heard::paths_sent(o.paths, m.paths, match r { Some(d) => Some(d@), None => None }, m.now)
        &&& Connection::asks_timed(o, m, match r { Some(d) => Some(d@), None => None })
        &&& Connection::sent_counted(o, m, r)
        &&& Connection::close_tx(o, r)
        &&& Connection::streams_tx(Connection::unpolled(o), m)
    }

    /// What `build_close` leaves is what `poll_closing_b` says (split off it for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_closing_done(o: Connection, c: Connection, m: Connection, now: u64, r: Option<OutDatagram>)
        requires
            o.wf(),
            o.settled(),
            o.phase_spec() is Closing,
            c == (Connection { now: c.now, polled: Ghost(Seq::empty()), ..o }),
            c.now == clamped(now, o.now),
            Connection::close_step(o, c, m, r),
            Connection::dry_quiet(o, m, r),
        ensures
            Connection::closing_polled(o, m, now, r),
    {
        reveal(Connection::path_rules);
        reveal(Connection::tx_frame);
        Connection::lemma_close_tx_from(o, c, r);
        Connection::lemma_stx_start(o, m);
        Connection::lemma_probes_out_shut(m);
        Connection::lemma_closing_ids(o, m, r);
        assert(!(m.phase_spec() is Open));
        if r is Some {
            lemma_only_close(r->0@);
            lemma_placed_own(m.polled@, r->0@);
            lemma_transmit_pn_max(o, m, r->0@);
        }
        if now < u64::MAX && o.timers_later(now) {
            assert(o.lc.wf()) by {
                reveal(parts::wf_parts);
            }
            o.lc.lemma_close_owed();
            Connection::lemma_closing_later(o, m, now);
        }
    }

    /// `poll_transmit_body_b` from Closing (split for the rlimit): the CONNECTION_CLOSE datagram, when one is due
    /// (RFC 9000 §10.2.1), and nothing else.
    fn poll_closing_b(&mut self, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Closing,
        ensures
            Connection::closing_polled(*old(self), *final(self), now, r),
            Connection::dry_quiet(*old(self), *final(self), r),
            r matches Some(d) ==> d@.packets.len() <= 3,
            sized() ==> final(bud).asked() <= old(bud).asked() + m_closing(),
            final(bud).n() == old(bud).n(),
    {
        hide(Connection::closing_polled);
        let ghost o = *old(self);
        self.closing_clock(now);
        let ghost c = *self;
        let r = self.build_close(Ghost(o), Tracked(bud));
        proof {
            Connection::lemma_pn_out_clock(o, c);
            Connection::lemma_closing_done(o, c, *self, now, r);
        }
        r
    }

    /// The clock moved and nothing polled yet (split from `poll_closing_b` for the rlimit).
    fn closing_clock(&mut self, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Closing,
        ensures
            *final(self) == (Connection { now: final(self).now, polled: Ghost(Seq::empty()), ..*old(self) }),
            final(self).now == clamped(now, old(self).now),
            final(self).wf(),
            final(self).settled(),
            final(self).tx_kept(*old(self)),
            final(self).phase_spec() is Closing,
            final(self).polled@.len() == 0,
    {
        proof {
            reveal(parts::wf_streams);
            reveal(parts::wf_parts);
        }
        if now > self.now {
            self.now = now;
        }
        self.polled = Ghost(Seq::empty());
    }

    /// A close moves no timer to `n` or before (split from `poll_closing_b` for the rlimit).
    proof fn lemma_closing_later(o: Connection, c: Connection, n: u64)
        requires
            o.phase_spec() is Closing,
            o.timers_later(n),
            c.lc.phase_spec() is Closed || (c.lc.phase_spec() is Closing && (c.lc.deadline_spec() == o.lc.deadline_spec()
                || (o.lc.deadline_spec() matches Some(d) && c.lc.deadline_spec() matches Some(x) && d <= x))),
            c.expiries_kept(o),
            Connection::tx_frame(Connection { now: c.now, polled: Ghost(Seq::empty()), ..o }, c),
        ensures
            c.timers_later(n),
    {
        reveal(Connection::tx_frame);
        if !(c.lc.phase_spec() is Closed) {
            assert(c.pto_spec() == o.pto_spec());
            assert forall|q: PathId| #[trigger] c.paths.has(q) && timed(c.paths.path(q)) implies n < expiry(c.paths.path(q)) by {
                assert(c.paths.path(q).challenge == o.paths.path(q).challenge);
                assert(o.paths.has(q) && timed(o.paths.path(q)));
            }
        }
    }

    /// `poll_transmit_body_b` once the connection ended: closing, its close again when that is due; draining or closed, nothing.
    #[verifier::spinoff_prover]
    fn poll_shut_b(&mut self, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            old(self).wf(),
            old(self).settled(),
            !(old(self).phase_spec() is Open),
        ensures
            Connection::dry_quiet(*old(self), *final(self), r),
            r matches Some(d) ==> d@.packets.len() <= 3,
            sized() ==> final(bud).asked() <= old(bud).asked() + m_closing(),
            final(bud).n() == old(bud).n(),
            final(self).local_cids.sent_spec() == old(self).local_cids.sent_spec() + match r {
                Some(d) => ids_of(sent_frames(d@.packets)),
                None => Seq::empty(),
            },
            Connection::tx_frame(Connection { now: final(self).now, polled: Ghost(Seq::empty()), ..*old(self) }, *final(self)),
            final(self).now == clamped(now, old(self).now),
            Self::poll_transmit_ensures(*old(self), *final(self), now, r),
            crate::api_spec::path_heard::paths_sent(old(self).paths, final(self).paths, match r { Some(d) => Some(d@), None => None }, final(self).now),
            Connection::asks_timed(*old(self), *final(self), match r { Some(d) => Some(d@), None => None }),
            Connection::sent_counted(*old(self), *final(self), r),
            Connection::close_tx(*old(self), r),
            Connection::streams_tx(Connection::unpolled(*old(self)), *final(self)),
    {
        if matches!(self.lc.phase(), Phase::Closing) {
            return self.poll_closing_b(now, Tracked(bud));
        }
        let ghost o = *old(self);
        if now > self.now {
            self.now = now;
        }
        self.polled = Ghost(Seq::empty());
        //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.2
        //# While otherwise identical to the closing state, an
        //# endpoint in the draining state MUST NOT send any packets.
        proof {
            crate::api_spec::path_heard::lemma_sent_none(self.paths, self.now);
            lemma_dues_none(self.dues());
            lemma_rets_acked_same(o.rs_view(), o.peer_ids(), self.peer_ids());
            Connection::lemma_poll_ended(o, *self);
            assert(self.local_cids.sent_spec() + Seq::<(u64, Seq<u8>)>::empty() =~= o.local_cids.sent_spec());
        }
        None
    }

    /// Every space a packet may go in can number one more: its numbers are not used up (RFC 9000 §12.3; below 1-RTT the key's
    /// limit, RFC 9001 §6.6), and four bytes tell the next one (RFC 9000 §17.1).
    pub(super) fn pns_left(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r ==> self.nums_left(),
            !r ==> !self.nums_left(),
            !r ==> exists|k: PacketKind| #[trigger] self.tx_live(k) && self.pn_spent(k),
    {
        let ghost (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
        proof {
            assert(self.tx_live(i) == self.live_i && self.tx_live(h) == self.live_h);
        }
        if self.live_i && self.next_pn_len(PacketKind::Initial).is_none() {
            proof {
                assert(self.tx_live(i) && self.pn_spent(i));
                assert(self.no_pn(i)) by { reveal(Connection::no_pn); }
            }
            return false;
        }
        if self.live_h && self.next_pn_len(PacketKind::Handshake).is_none() {
            proof {
                assert(self.tx_live(h) && self.pn_spent(h));
                assert(self.no_pn(h)) by { reveal(Connection::no_pn); }
            }
            return false;
        }
        if self.is_tx_live(PacketKind::OneRtt) && self.next_pn_len(PacketKind::OneRtt).is_none() {
            proof {
                assert(self.tx_live(o) && self.pn_spent(o));
                assert(self.no_pn(o)) by { reveal(Connection::no_pn); }
            }
            return false;
        }
        proof {
            reveal(Connection::no_pn);
            if !self.tx_live(o) {
                // no 1-RTT packet was ever numbered
                reveal(parts::wf_parts);
                reveal(parts::wf_pn);
                assert(self.wf_pn());
                assert(self.sent(o).next_pn_spec() == 0);
                vstd::arithmetic::power2::lemma2_to64();
            }
            assert forall|k: PacketKind| #[trigger] self.no_pn(k) implies !self.live(k) && !(k is OneRtt) by {
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
        }
        true
    }

    /// `poll_transmit_body_b` when a live space has no packet number left (`pns_left`): closed without a word. `o` is
    /// the connection as the poll found it.
    #[verifier::spinoff_prover]
    fn poll_exhausted(&mut self, Ghost(o): Ghost<Connection>)
        requires
            o.wf(),
            o.settled(),
            o.phase_spec() is Open,
            exists|k: PacketKind| #[trigger] old(self).tx_live(k) && old(self).pn_spent(k),
            *old(self) == (Connection { now: old(self).now, polled: Ghost(Seq::empty()), ..o }),
            o.now_spec() <= old(self).now_spec(),
        ensures
            Connection::tx_frame(Connection { now: old(self).now, polled: Ghost(Seq::empty()), ..o }, *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).phase_spec() is Closed,
            final(self).send_ends(o, false),
            final(self).local_cids == o.local_cids,
            final(self).out_log() == o.out_log(),
            final(self).polled().len() == 0,
            final(self).now == old(self).now,
            final(self).paths == o.paths,
            Connection::close_tx(o, None),
            Connection::burst_kept(o, *final(self)),
            final(self).probes_out(),
            final(self).crypto_kept(o),
            drained_kept(*final(self), o),
            forall|now: u64| #![trigger final(self).timers_later(now)] now < u64::MAX && o.timers_later(now) ==> final(self).timers_later(now),
            forall|now: u64| #[trigger] final(self).acks_later(now),
            Connection::streams_tx(Connection::unpolled(o), *final(self)),
    {
        proof { reveal(parts::wf_dcids); }
        broadcast use crate::api_spec::ld_run::group_ld_grew;

        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); reveal(Connection::tx_frame); }
        proof { self.lc.lemma_close_owed(); }
        self.lc.close_silently();
        let ghost cs = *self;
        self.bury_streams();
        proof {
            Connection::lemma_streams_conn(cs, *self);
            let k = choose|k: PacketKind| #[trigger] old(self).tx_live(k) && old(self).pn_spent(k);
            assert(self.tx_live(k) && self.sent(k) == old(self).sent(k));
            self.lemma_spent_ground(k);
            Connection::lemma_stx_start(o, *self);
            assert(o.tx_live(k) && o.no_pn(k)) by { reveal(Connection::no_pn); }
            Connection::lemma_probes_out_shut(*self);
        }
    }

    /// `poll_transmit_body_b` on a connection draining or closed: nothing moves but the clock. `o` is the connection as
    /// the poll found it.
    proof fn lemma_poll_ended(o: Connection, c: Connection)
        requires
            o.wf(),
            o.settled(),
            o.phase_spec() is Draining || o.phase_spec() is Closed,
            c == (Connection { now: c.now, polled: Ghost(Seq::empty()), ..o }),
            o.now_spec() <= c.now_spec(),
        ensures
            Connection::tx_frame(Connection { now: c.now, polled: Ghost(Seq::empty()), ..o }, c),
            c.wf(),
            c.settled(),
            c.out_log() == o.out_log(),
            c.polled().len() == 0,
            Connection::close_tx(o, None),
            Connection::burst_kept(o, c),
            c.probes_out(),
            c.streams_out(),
            c.crypto_kept(o),
            drained_kept(c, o),
            forall|now: u64| #![trigger c.timers_later(now)] now < u64::MAX && o.timers_later(now) ==> c.timers_later(now),
            forall|now: u64| #[trigger] c.acks_later(now),
            Connection::streams_tx(Connection::unpolled(o), c),
    {
        broadcast use crate::api_spec::ld_run::group_ld_grew;

        reveal(parts::wf_streams);
        reveal(parts::wf_parts);
        reveal(Connection::tx_frame);
        reveal(Connection::path_rules);
        Connection::lemma_retired_same(o, c);
        assert forall|k: PacketKind| #[trigger] c.crypto_held(k) == o.crypto_held(k) by {}
        Connection::lemma_ended_same(o, c);
        Connection::lemma_stx_start(o, c);
        Connection::lemma_probes_out_shut(c);
    }

    /// `poll_transmit_body_b`'s start on an open connection: the clock and `polled` alone moved.
    proof fn lemma_poll_start(o: Connection, c: Connection)
        requires
            o.wf(),
            o.settled(),
            o.phase_spec() is Open,
            c == (Connection { now: c.now, polled: Ghost(Seq::empty()), ..o }),
            o.now_spec() <= c.now_spec(),
        ensures
            c.wf(),
            c.settled(),
            c.phase_spec() is Open,
            c.tx_kept(o),
            c.out_log() == o.out_log(),
            c.poll_left() == o.poll_left(),
            forall|k: PacketKind| #[trigger] o.live(k) ==> o.sent(k) == c.sent(k) && c.live(k),
            forall|k: PacketKind| #[trigger] o.tx_live(k) ==> o.sent(k) == c.sent(k) && c.tx_live(k),
            Connection::streams_tx(Connection::unpolled(o), c),
    {
        reveal(parts::wf_streams);
        reveal(parts::wf_parts);
        Connection::lemma_ended_same(o, c);
        Connection::lemma_stx_start(o, c);
    }

    /// What `poll_open_b` did from `c`, read from the connection `o` as the poll found it.
    proof fn lemma_poll_from(o: Connection, c: Connection, n: Connection)
        requires
            c == (Connection { now: c.now, polled: Ghost(Seq::empty()), ..o }),
            o.now_spec() <= c.now_spec(),
            Connection::tx_frame(c, n),
            Connection::streams_tx(Connection::unpolled(o), c),
            Connection::streams_tx(c, n),
        ensures
            Connection::tx_frame(Connection { now: n.now, polled: Ghost(Seq::empty()), ..o }, n),
            n.now == c.now,
            Connection::streams_tx(Connection::unpolled(o), n),
    {
        reveal(Connection::tx_frame);
        Connection::lemma_stx_trans(Connection::unpolled(o), c, n);
    }

    #[verifier::spinoff_prover]
    pub(super) fn poll_transmit_body_b(&mut self, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_tx_one(),
        ensures
            Connection::dry_quiet(*old(self), *final(self), r),
            old(self).phase_spec() is Open && final(self).phase_spec() is Open ==> !old(self).pn_out(),
            r matches Some(d) ==> d@.packets.len() <= 3,
            sized() ==> final(bud).asked() <= old(bud).asked() + 0x1_F000,
            // `polled` starts empty.
            Connection::tx_frame(Connection { now: final(self).now, polled: Ghost(Seq::empty()), ..*old(self) }, *final(self)),
            final(self).now == clamped(now, old(self).now),
            final(self).local_cids.sent_spec() == old(self).local_cids.sent_spec() + match r {
                Some(d) => ids_of(sent_frames(d@.packets)),
                None => Seq::empty(),
            },
            final(self).phase_spec() is Open ==> dues_sent(old(self).dues(), final(self).dues(), match r { Some(d) => Some(d@), None => None }),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == match r {
                Some(d) => old(self).out_log().push(d@),
                None => old(self).out_log(),
            },
            r matches Some(d) ==> transmit_ok(*old(self), *final(self), d@),
            final(self).polled().len() > 0 ==> r is Some,
            r matches Some(d) ==> polled_placed(final(self).polled(), d@),
            // P2.
            r matches Some(d) ==> initial_padded(d@),
            // P3.
            old(self).phase_spec() is Draining || old(self).phase_spec() is Closed ==> r is None,
            r matches Some(d) ==> (old(self).phase_spec() is Closing ==> only_close(d@) && final(self).close_sent(
                *old(self),
                out_datagram_len(d@),
            )),
            Connection::close_tx(*old(self), r),
            // P6.
            r matches Some(d) ==> same_dcid(d@),
            // P17.
            r matches Some(d) ==> (old(self).mtu_failed_at(d@.path) ==> mtu_failed_frames(d@)),
            // P12.
            r matches Some(d) ==> final(self).responses_echoed(*old(self), d@),
            // §8.2.1: challenge data is what was drawn for the path.
            r matches Some(d) ==> old(self).challenges_recorded(d@),
            // P13.
            r matches Some(d) ==> path_expanded(d@, old(self).budget_at(d@.path), old(self).sent_at(d@.path)),
            // P14.
            r matches Some(d) ==> final(self).dcid_unshared(d@),
            // MC-18: silent, but for want of a packet number.
            old(self).phase_spec() is Open ==> final(self).send_ends(*old(self), r is Some),
            // §12.3.
            old(self).phase_spec() is Open ==> forall|k: PacketKind|
                #[trigger] old(self).live(k) && old(self).sent(k).next_pn_spec() == pn_end(k) ==> r is None
                    && final(self).phase_spec() is Closed,
            old(self).phase_spec() is Closed ==> final(self).phase_spec() is Closed,
            // A send moves no timer to `now` or before.
            now < u64::MAX && old(self).timers_later(now) ==> final(self).timers_later(now),
            final(self).phase_spec() is Open ==> now <= final(self).now_spec(),
            // §13.2.1: nothing more to send, so no ACK that could go is due.
            r is None ==> final(self).acks_later(now),
            r is None && final(self).phase_spec() is Open ==> forall|k: PacketKind| #[trigger] final(self).recv(k) == old(self).recv(k),
            // QC6CUT5-R1: every owed probe that fits went out (`free_room_b` kept a record slot).
            Connection::burst_kept(*old(self), *final(self)),
            r is None && !old(self).room_short() ==> final(self).probes_out(),
            old(self).probe_due() && !old(self).room_short() ==> r is Some,
            // ruling POLLC-R1: every owed stream frame that fits went out.
            r is None ==> final(self).streams_out(),
            // Every CRYPTO byte due that fits went out.
            r is None ==> final(self).crypto_out(),
            // RFC 9000 §8.2, §9.3.3: every PATH frame owed that fits went out.
            r is None ==> final(self).paths_out(),
            // RFC 9000 §10.2: an owed CONNECTION_CLOSE that fits went out.
            r is None ==> final(self).close_out(),
            r is None && old(self).phase_spec() is Closing ==> final(self).closes() == old(self).closes(),
            final(self).close_restarted(*old(self)),
            r is None ==> final(self).owed_kept(*old(self)),
            r is None && !(old(self).phase_spec() is Open) ==> final(self).tx_pns_same(*old(self)),
            r is Some ==> !(final(self).phase_spec() is Closed),
            final(self).phase_spec() is Draining ==> old(self).phase_spec() is Draining,
            // Every datagram lowers `poll_left`.
            r is Some ==> final(self).poll_left() < old(self).poll_left(),
            crate::api_spec::path_heard::paths_sent(old(self).paths, final(self).paths, match r { Some(d) => Some(d@), None => None }, final(self).now),
            Connection::asks_timed(*old(self), *final(self), match r { Some(d) => Some(d@), None => None }),
            Connection::sent_counted(*old(self), *final(self), r),
            // The nonce's domain (3e `protect_ok`): every packet number is below 2^62 - 1.
            r matches Some(d) ==> forall|i: int|
                0 <= i < d@.packets.len() ==> (#[trigger] d@.packets[i]).pn < pn_end(d@.packets[i].kind),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            old(bud).n() - final(bud).n() <= c_tx_one(),
            Connection::streams_tx(Connection::unpolled(*old(self)), *final(self)),
    {
        proof { lemma_dues_none(self.dues()); }

        let ghost o = *old(self);
        let ghost n0 = now;
        if !matches!(self.lc.phase(), Phase::Open) {
            return self.poll_shut_b(now, Tracked(bud));
        }
        if now > self.now {
            self.now = now;
        }
        self.polled = Ghost(Seq::empty());
        proof { crate::api_spec::path_heard::lemma_sent_none(self.paths, self.now); }
        proof {
            Connection::lemma_poll_start(o, *self);
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
        //# If the packet number for sending
        //# reaches 2^62-1, the sender MUST close the connection without sending
        //# a CONNECTION_CLOSE frame or any further packets; an endpoint MAY send
        //# a Stateless Reset (Section 10.3) in response to further packets that
        //# it receives.
        //
        //= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
        //# If a key update is not possible or
        //# integrity limits are reached, the endpoint MUST stop using the
        //# connection and only send stateless resets in response to receiving
        //# packets.
        // Checked for every space a packet may go in before anything is polled.
        if !self.pns_left() {
            self.poll_exhausted(Ghost(o));
            proof { assert(self.local_cids.sent_spec() + Seq::<(u64, Seq<u8>)>::empty() =~= o.local_cids.sent_spec()); }
            return None;
        }
        proof {
            self.lemma_numbers_in();
            Connection::lemma_pn_out_clock(o, *self);
            reveal(Connection::no_pn);
            assert forall|k: PacketKind| #[trigger] o.no_pn(k) implies !o.live(k) && !(k is OneRtt) by {
                assert(self.sent(k) == o.sent(k) && self.no_pn(k));
            }
            assert forall|k: PacketKind| #[trigger] o.live(k) implies o.sent(k).next_pn_spec() < pn_end(k) by {
                assert(!o.no_pn(k));
            }
            assert forall|k: PacketKind| #[trigger] o.tx_live(k) implies o.sent(k).next_pn_spec() < pn_end(k) by {
                assert(k is OneRtt || o.live(k));
                assert(!o.no_pn(k));
            }
        }
        let ghost c = *self;
        proof { Connection::lemma_clock_due(o, c); }
        let r = self.poll_open_b(Ghost(n0), Ghost(o), Tracked(bud));
        proof { Connection::lemma_poll_from(o, c, *self); }
        r
    }
}

} // verus!
