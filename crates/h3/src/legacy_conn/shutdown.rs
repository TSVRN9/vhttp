//! GOAWAY and graceful shutdown.
use super::*;
use byteq::budget::{tick, Budget};

verus! {

impl LegacyH3Conn {

    pub open spec fn shutdown_ensures(old: LegacyH3Conn, new: LegacyH3Conn, old_out: Vec<Output>, new_out: Vec<Output>) -> bool {
        &&& step(old, new, old_out@, new_out@)
        &&& new.closed() == old.closed()
        &&& frame(old, new, None::<u64>)
        &&& new.peer_max_field_section() == old.peer_max_field_section()
        &&& !old.closed() && goaway_id(old.highest_accepted(), old.goaways())
            <= VARINT_MAX ==> new.goaways() == old.goaways().push(
            goaway_id(old.highest_accepted(), old.goaways()) as u64,
        )
        &&& !old.closed() ==> new.ctrl_bytes().len() > 0
        &&& added(old_out@, new_out@) == shutdown_outs(old)
        &&& new.highest_accepted() == old.highest_accepted()
        &&& new.uni_seen() == old.uni_seen()
    }

    pub fn shutdown(&mut self, out: &mut Vec<Output>)
        requires
            old(self).wf(),
        ensures
            Self::shutdown_ensures(*old(self), *final(self), *old(out), *final(out)),
    {
        self.shutdown_body(out)
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
    //# Endpoints initiate the graceful shutdown of an HTTP/3 connection by
    //# sending a GOAWAY frame.
    //= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
    //# Requests or pushes with the indicated identifier or greater are
    //# rejected (Section 4.1.1) by the sender of the GOAWAY.  This
    //# identifier MAY be zero if no requests or pushes were processed.
    /// Sends GOAWAY with `goaway_id`: one past the highest request accepted (0 if none), never
    /// more than an earlier GOAWAY. Opens the control stream first if needed, so SETTINGS stays
    /// its first frame.
    // No cost return, and `out` grows through `start` and `send_goaway` (`Vec::new` plus `push`): an application-API
    // entry point, carryover cat-C15-9b4 (9b4).
    fn shutdown_body(&mut self, out: &mut Vec<Output>)
        requires
            old(self).wf(),
        ensures
            step(*old(self), *final(self), old(out)@, final(out)@),
            final(self).closed() == old(self).closed(),
            frame(*old(self), *final(self), None::<u64>),
            final(self).peer_max_field_section() == old(self).peer_max_field_section(),
            !old(self).closed() && goaway_id(old(self).highest_accepted(), old(self).goaways())
                <= VARINT_MAX ==> final(self).goaways() == old(self).goaways().push(
                goaway_id(old(self).highest_accepted(), old(self).goaways()) as u64,
            ),
            !old(self).closed() ==> final(self).ctrl_bytes().len() > 0,
            added(old(out)@, final(out)@) == shutdown_outs(*old(self)),
            final(self).highest_accepted() == old(self).highest_accepted(),
            final(self).uni_seen() == old(self).uni_seen(),
    {
        if self.closed {
            proof {
                Self::lemma_shutdown_closed(*self, out@);
            }
            return;
        }
        let ghost c0 = *self;
        let ghost o0 = out@;
        self.start_body(out);
        let ghost c1 = *self;
        let ghost o1 = out@;
        proof {
            Self::lemma_started(c0, *self, o0, o1);
        }
        match self.goaway_target() {
            Some(id) => {
                self.send_goaway(id, out);
                proof {
                    Self::lemma_shutdown_sent(c0, c1, *self, o0, o1, out@, id);
                }
            },
            None => {
                proof {
                    Self::lemma_shutdown_none(c0, c1, o0, o1);
                }
            },
        }
    }

    /// `shutdown_ensures` over the one fresh output buffer `shutdown_b` returns (its old outputs are empty).
    pub open spec fn shutdown_ensures_b(old: LegacyH3Conn, new: LegacyH3Conn, new_out: Seq<Output>) -> bool {
        &&& step(old, new, Seq::<Output>::empty(), new_out)
        &&& new.closed() == old.closed()
        &&& frame(old, new, None::<u64>)
        &&& new.peer_max_field_section() == old.peer_max_field_section()
        &&& !old.closed() && goaway_id(old.highest_accepted(), old.goaways())
            <= VARINT_MAX ==> new.goaways() == old.goaways().push(
            goaway_id(old.highest_accepted(), old.goaways()) as u64,
        )
        &&& !old.closed() ==> new.ctrl_bytes().len() > 0
        &&& added(Seq::<Output>::empty(), new_out) == shutdown_outs(old)
        &&& new.highest_accepted() == old.highest_accepted()
        &&& new.uni_seen() == old.uni_seen()
    }

    /// `shutdown` on the Budget API: its outputs by move, in a buffer of two slots (the most `shutdown` writes).
    pub fn shutdown_b(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<Output>)
        requires
            old(self).wf(),
            old(b).n() >= 0x200,
        ensures
            r.wf(),
            r@.len() <= r.cap(),
            Self::shutdown_ensures_b(*old(self), *final(self), r@),
            old(b).n() - final(b).n() <= 0x200,
    {
        tick(Tracked(b), 1);
        tick(Tracked(b), 2);
        let mut out: CapVec<Output> = CapVec::new(2);
        self.shutdown_into_b(&mut out, Tracked(b));
        out
    }

    /// `shutdown_body` on the Budget API, into a buffer with room for its two outputs.
    fn shutdown_into_b(&mut self, out: &mut CapVec<Output>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + 2 <= old(out).cap(),
            old(b).n() >= 200,
        ensures
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            step(*old(self), *final(self), old(out)@, final(out)@),
            final(self).closed() == old(self).closed(),
            frame(*old(self), *final(self), None::<u64>),
            final(self).peer_max_field_section() == old(self).peer_max_field_section(),
            !old(self).closed() && goaway_id(old(self).highest_accepted(), old(self).goaways())
                <= VARINT_MAX ==> final(self).goaways() == old(self).goaways().push(
                goaway_id(old(self).highest_accepted(), old(self).goaways()) as u64,
            ),
            !old(self).closed() ==> final(self).ctrl_bytes().len() > 0,
            added(old(out)@, final(out)@) == shutdown_outs(*old(self)),
            final(self).highest_accepted() == old(self).highest_accepted(),
            final(self).uni_seen() == old(self).uni_seen(),
            old(b).n() - final(b).n() <= 200,
    {
        if self.closed {
            proof {
                Self::lemma_shutdown_closed(*self, out@);
            }
            return;
        }
        let ghost c0 = *self;
        let ghost o0 = out@;
        self.start_into_b(out, Tracked(b));
        let ghost c1 = *self;
        let ghost o1 = out@;
        proof {
            Self::lemma_started(c0, *self, o0, o1);
        }
        match self.goaway_target() {
            Some(id) => {
                self.send_goaway_b(id, out, Tracked(b));
                proof {
                    Self::lemma_shutdown_sent(c0, c1, *self, o0, o1, out@, id);
                }
            },
            None => {
                proof {
                    Self::lemma_shutdown_none(c0, c1, o0, o1);
                }
            },
        }
    }

    /// `send_goaway` on the Budget API, into a buffer with room for its one output.
    fn send_goaway_b(&mut self, id: u64, out: &mut CapVec<Output>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !old(self).closed,
            old(self).started,
            id <= VARINT_MAX,
            old(self).goaways@.len() > 0 ==> id <= old(self).goaways@.last(),
            old(self).highest is Some ==> old(self).highest->0 < id,
            id % 4 == 0,
            old(out).wf(),
            old(out)@.len() + 1 <= old(out).cap(),
            old(b).n() >= 80,
        ensures
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            step(*old(self), *final(self), old(out)@, final(out)@),
            !final(self).closed,
            final(self).goaways@ == old(self).goaways@.push(id),
            frame(*old(self), *final(self), None::<u64>),
            final(self).peer_max == old(self).peer_max,
            final(self).highest == old(self).highest,
            final(self).seen == old(self).seen,
            added(old(out)@, final(out)@) == seq![
                SpecOutput::StreamWrite {
                    stream_id: 3,
                    data: spec_frame_bytes(FRAME_GOAWAY, spec_varint(id)),
                    fin: false,
                },
            ],
            old(b).n() - final(b).n() <= 80,
    {
        let ghost o0 = out@;
        let g = new_goaway_c(id, Tracked(b));
        let data = g.into_vec();
        let w = Output::StreamWrite { stream_id: 3, data, fin: false };
        tick(Tracked(b), 1);
        out.push(w);
        proof {
            lemma_added_refl(o0);
            lemma_added_push(o0, o0, w);
            assert(added(o0, out@) =~= seq![w@]);
            lemma_writes_one(w@, 3);
            let g0 = self.goaways@;
            let g1 = g0.push(id);
            assert(g1.drop_last() =~= g0);
            assert(goaway_frames(g1) == goaway_frames(g0) + data@);
            assert(ctrl_preamble() + goaway_frames(g0) + data@ =~= ctrl_preamble() + goaway_frames(g1));
            assert forall|i: int, j: int| 0 <= i < j < g1.len() implies g1[j] <= g1[i] by {
                if j < g0.len() {
                    assert(g0[j] <= g0[i]);
                } else if i < g0.len() - 1 {
                    assert(g0[g0.len() - 1] <= g0[i]);
                }
            }
            assert(g1.take(g0.len() as int) =~= g0);
        }
        self.goaway = Some(id);
        self.goaways = Ghost(self.goaways@.push(id));
        self.ctrl = Ghost(self.ctrl@ + data@);
    }

    /// The ID `shutdown` sends, `goaway_id`, if it is encodable (split out of `shutdown` for the rlimit).
    pub(super) fn goaway_target(&self) -> (r: Option<u64>)
        requires
            self.wf(),
            !self.closed,
            self.started,
        ensures
            r matches Some(id) ==> id == goaway_id(self.highest_accepted(), self.goaways()) && id <= VARINT_MAX
                && (self.goaways@.len() > 0 ==> id <= self.goaways@.last()) && (self.highest is Some
                ==> self.highest->0 < id) && id % 4 == 0,
            r is None ==> goaway_id(self.highest_accepted(), self.goaways()) > VARINT_MAX,
    {
        let target: u64 = match self.highest {
            None => 0,
            Some(h) => if h <= VARINT_MAX - 4 {
                h + 4
            } else {
                // Stream 2^62 - 4, the last client stream ID, was accepted: no ID above it is
                // encodable, and no later stream can exist. Repeat the last GOAWAY, if any.
                match self.goaway {
                    Some(g) => g,
                    None => return None,
                }
            },
        };
        let id = match self.goaway {
            Some(g) => if g < target {
                g
            } else {
                target
            },
            None => target,
        };
        proof {
            if self.goaways@.len() > 0 {
                assert(self.goaways@[self.goaways@.len() - 1] <= VARINT_MAX);
                assert(self.goaways@[self.goaways@.len() - 1] % 4 == 0);
            }
        }
        Some(id)
    }

    /// `shutdown`'s ensures once `start` and `send_goaway(id)` ran.
    pub(super) proof fn lemma_shutdown_sent(c0: LegacyH3Conn, c1: LegacyH3Conn, c2: LegacyH3Conn, o0: Seq<Output>, o1: Seq<Output>, o2: Seq<Output>, id: u64)
        requires
            c0.wf(),
            !c0.closed,
            step(c0, c1, o0, o1),
            c1.closed() == c0.closed(),
            c1.goaways() == c0.goaways(),
            c1.highest_accepted() == c0.highest_accepted(),
            frame(c0, c1, None::<u64>),
            c1.peer_max_field_section() == c0.peer_max_field_section(),
            added(o0, o1) == start_outs(c0),
            c1.uni_seen() == c0.uni_seen(),
            step(c1, c2, o1, o2),
            !c2.closed,
            c2.goaways@ == c1.goaways@.push(id),
            frame(c1, c2, None::<u64>),
            c2.peer_max == c1.peer_max,
            c2.highest == c1.highest,
            c2.seen == c1.seen,
            added(o1, o2) == seq![
                SpecOutput::StreamWrite {
                    stream_id: 3,
                    data: spec_frame_bytes(FRAME_GOAWAY, spec_varint(id)),
                    fin: false,
                },
            ],
            id == goaway_id(c0.highest_accepted(), c0.goaways()),
            id <= VARINT_MAX,
        ensures
            step(c0, c2, o0, o2),
            c2.closed() == c0.closed(),
            frame(c0, c2, None::<u64>),
            c2.peer_max_field_section() == c0.peer_max_field_section(),
            c2.goaways() == c0.goaways().push(goaway_id(c0.highest_accepted(), c0.goaways()) as u64),
            c2.ctrl_bytes().len() > 0,
            added(o0, o2) == shutdown_outs(c0),
            c2.highest_accepted() == c0.highest_accepted(),
            c2.uni_seen() == c0.uni_seen(),
    {
        Self::lemma_step_trans(c0, c1, c2, o0, o1, o2);
        lemma_added_trans(o0, o1, o2);
        assert(added(o0, o2) =~= shutdown_outs(c0));
        assert(c2.ctrl_bytes() == ctrl_preamble() + goaway_frames(c2.goaways()));
        assert(ctrl_preamble().len() > 0);
    }

    /// After `start` on an open connection: the invariant, and our control stream open.
    pub(super) proof fn lemma_started(c0: LegacyH3Conn, c1: LegacyH3Conn, o0: Seq<Output>, o1: Seq<Output>)
        requires
            step(c0, c1, o0, o1),
            !c1.closed(),
            c1.ctrl_bytes().len() > 0,
        ensures
            c1.wf(),
            !c1.closed,
            c1.started,
    {
    }

    /// `shutdown`'s ensures on a closed connection.
    pub(super) proof fn lemma_shutdown_closed(c: LegacyH3Conn, o: Seq<Output>)
        requires
            c.wf(),
            c.closed,
        ensures
            step(c, c, o, o),
            frame(c, c, None::<u64>),
            added(o, o) == shutdown_outs(c),
    {
        Self::lemma_idle(c, o);
    }

    /// `shutdown`'s ensures once `start` ran and `goaway_id` is not encodable.
    pub(super) proof fn lemma_shutdown_none(c0: LegacyH3Conn, c1: LegacyH3Conn, o0: Seq<Output>, o1: Seq<Output>)
        requires
            c0.wf(),
            !c0.closed,
            step(c0, c1, o0, o1),
            c1.closed() == c0.closed(),
            c1.goaways() == c0.goaways(),
            c1.highest_accepted() == c0.highest_accepted(),
            frame(c0, c1, None::<u64>),
            c1.peer_max_field_section() == c0.peer_max_field_section(),
            c1.ctrl_bytes().len() > 0,
            added(o0, o1) == start_outs(c0),
            c1.uni_seen() == c0.uni_seen(),
            goaway_id(c0.highest_accepted(), c0.goaways()) > VARINT_MAX,
        ensures
            added(o0, o1) == shutdown_outs(c0),
    {
    }

    /// Writes GOAWAY(`id`) on our (open) control stream.
    pub(super) fn send_goaway(&mut self, id: u64, out: &mut Vec<Output>)
        requires
            old(self).wf(),
            !old(self).closed,
            old(self).started,
            id <= VARINT_MAX,
            old(self).goaways@.len() > 0 ==> id <= old(self).goaways@.last(),
            old(self).highest is Some ==> old(self).highest->0 < id,
            id % 4 == 0,
        ensures
            step(*old(self), *final(self), old(out)@, final(out)@),
            !final(self).closed,
            final(self).goaways@ == old(self).goaways@.push(id),
            frame(*old(self), *final(self), None::<u64>),
            final(self).peer_max == old(self).peer_max,
            final(self).highest == old(self).highest,
            final(self).seen == old(self).seen,
            added(old(out)@, final(out)@) == seq![
                SpecOutput::StreamWrite {
                    stream_id: 3,
                    data: spec_frame_bytes(FRAME_GOAWAY, spec_varint(id)),
                    fin: false,
                },
            ],
    {
        let ghost o0 = out@;
        let mut data: Vec<u8> = Vec::new();
        serialize_goaway(id, &mut data);
        proof {
            assert(data@ =~= spec_frame_bytes(FRAME_GOAWAY, spec_varint(id)));
        }
        let w = Output::StreamWrite { stream_id: 3, data, fin: false };
        out.push(w);
        proof {
            lemma_added_refl(o0);
            lemma_added_push(o0, o0, w);
            assert(added(o0, out@) =~= seq![w@]);
            lemma_writes_one(w@, 3);
            let g0 = self.goaways@;
            let g1 = g0.push(id);
            assert(g1.drop_last() =~= g0);
            assert(goaway_frames(g1) == goaway_frames(g0) + data@);
            assert(ctrl_preamble() + goaway_frames(g0) + data@ =~= ctrl_preamble() + goaway_frames(g1));
            assert forall|i: int, j: int| 0 <= i < j < g1.len() implies g1[j] <= g1[i] by {
                if j < g0.len() {
                    assert(g0[j] <= g0[i]);
                } else if i < g0.len() - 1 {
                    assert(g0[g0.len() - 1] <= g0[i]);
                }
            }
            assert(g1.take(g0.len() as int) =~= g0);
        }
        self.goaway = Some(id);
        self.goaways = Ghost(self.goaways@.push(id));
        self.ctrl = Ghost(self.ctrl@ + data@);
    }

    /// Two calls in a row that leave the connection open compose.
    pub(super) proof fn lemma_step_trans(c0: LegacyH3Conn, c1: LegacyH3Conn, c2: LegacyH3Conn, o0: Seq<Output>, o1: Seq<Output>, o2: Seq<Output>)
        requires
            step(c0, c1, o0, o1),
            step(c1, c2, o1, o2),
            !c2.closed(),
        ensures
            step(c0, c2, o0, o2),
    {
        lemma_added_trans(o0, o1, o2);
        let a = added(o0, o1);
        let b = added(o1, o2);
        lemma_writes_append(a, b, 3);
        assert(c0.ctrl_bytes() + writes_on(a, 3) + writes_on(b, 3) =~= c0.ctrl_bytes() + (writes_on(a, 3) + writes_on(b, 3)));
        let c = a + b;
        assert forall|i: int| 0 <= i < c.len() implies stop_ok(#[trigger] c[i]) && ctrl_open(c[i]) && body_ok(c[i]) && !(c[i] is CloseConnection) by {
            if i < a.len() {
                assert(c[i] == a[i]);
            } else {
                assert(c[i] == b[i - a.len()]);
            }
        }
        assert(c2.goaways().take(c0.goaways().len() as int) =~= c2.goaways().take(c1.goaways().len() as int).take(c0.goaways().len() as int));
    }

}

} // verus!
